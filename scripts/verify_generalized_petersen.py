#!/usr/bin/env python3
"""verify_alt.py -- independent re-verification from the .tex definitions (García-Marco & Knauer,
"Beyond symmetry in generalized Petersen graphs", arXiv:2202.06785 / J. Algebraic Combin. 59 (2024)).

Self-contained (no Lean, no imports from notes/).  Run:  math-py verify_alt.py   (target < 30 s)

(a) CONJECTURE 3.18:  G(n,k) is the underlying simple graph of a right Cayley digraph Cay(M,C) of a
    monoid M with |C| = 2   <=>   (n,k) in {(5,2),(10,3)}  or  k^2 = 1  or  k^2 = +-k  (mod n).
    * all 0 < k < n/2, 3 <= n <= 16: exhaustive SAT over full multiplication tables (every SAT table is
      re-checked by brute force: associativity, identity, |C| = 2, underlying graph == G(n,k));
    * the paper's explicit constructions are built and checked by brute force, incl. G(5,2) (Table 1),
      G(6,2) (Thm 3.11 orthogroup) and G(10,3) (Prop. 3.8, a NON-generated 20-element monoid).
    The only non-definitional input of the search is Lemma 3.14 (some g in C is a unit of order >= 3,
    so lambda_g is an automorphism tau of G(n,k) with tau(e) ~ e); all such tau are enumerated.
(b) CONJECTURE 4.1: for every non-bipartite G(n,k), 5 <= n <= 16, the image of every endomorphism is a
    retract (all images are enumerated by SAT up to the dihedral symmetry);  and the bipartite
    Moebius-Kantor graph G(8,3) has an endomorphism image that is NOT a retract.
"""
import sys, time, itertools
from math import gcd
from pysat.solvers import Solver

T0 = time.time()


# ----------------------------------------------------------------------------------------- graphs
def gp_adj(n, k):
    """G(n,k): u_i = i, v_i = n+i; edges u_i u_{i+1}, v_i v_{i+k}, u_i v_i."""
    adj = [set() for _ in range(2 * n)]
    for i in range(n):
        for a, b in ((i, (i + 1) % n), (n + i, n + (i + k) % n), (i, n + i)):
            assert a != b
            adj[a].add(b)
            adj[b].add(a)
    assert all(len(a) == 3 for a in adj)
    return adj


def rhs318(n, k):
    return (n, k) in ((5, 2), (10, 3)) or (k * k) % n == 1 % n or (k * k) % n == k % n or (k * k + k) % n == 0


def isomorphisms(adjA, adjB, first_only=False):
    """All graph isomorphisms A -> B (simple backtracking along a BFS order of A)."""
    N = len(adjA)
    if len(adjB) != N:
        return []
    order, parent = [0], {0: None}
    for x in order:
        for y in sorted(adjA[x]):
            if y not in parent:
                parent[y] = x
                order.append(y)
    if len(order) != N:
        return []
    res, img, used = [], [-1] * N, [False] * N

    def rec(i):
        if i == N:
            res.append(tuple(img))
            return True
        x = order[i]
        cands = range(N) if parent[x] is None else sorted(adjB[img[parent[x]]])
        for c in cands:
            if used[c] or len(adjB[c]) != len(adjA[x]):
                continue
            if all((y in adjA[x]) == (img[y] in adjB[c]) for y in order[:i]):
                img[x], used[c] = c, True
                if rec(i + 1) and first_only:
                    return True
                used[c], img[x] = False, -1
        return False

    rec(0)
    return res


def perm_order(p):
    q, o = list(range(len(p))), 0
    while True:
        q = [p[x] for x in q]
        o += 1
        if all(q[i] == i for i in range(len(p))):
            return o


def inv(p):
    q = [0] * len(p)
    for i, x in enumerate(p):
        q[x] = i
    return tuple(q)


# --------------------------------------------------------------------------- monoid table checking
def cayley_adj(T, C):
    N = len(T)
    adj = [set() for _ in range(N)]
    for x in range(N):
        for c in C:
            y = T[x][c]
            if y != x:
                adj[x].add(y)
                adj[y].add(x)
    return adj


def is_monoid(T, e):
    N = len(T)
    if any(T[e][x] != x or T[x][e] != x for x in range(N)):
        return False
    return all(T[T[x][y]][z] == T[x][T[y][z]] for x in range(N) for y in range(N) for z in range(N))


# ------------------------------------------------------------- (a) exhaustive SAT search (Conj 3.18)
class Inst:
    """One-hot SAT model of a monoid table T on V(G(n,k)) with identity e, C = {g,h}, lambda_g = tau.
    Rows are shared along <tau>-orbits (T[tau x][y] = tau(T[x][y])); associativity (x,y,z) is imposed for
    x a row representative and y a row representative or g (this implies full associativity)."""

    def __init__(self, n, k, e, g, h, tau):
        self.n, self.N = n, 2 * n
        N = self.N
        self.adj, self.e, self.g, self.h = gp_adj(n, k), e, g, h
        ell = perm_order(tau)
        pw = [tuple(range(N))]
        for _ in range(1, ell):
            pw.append(tuple(tau[x] for x in pw[-1]))
        self.pw, self.ipw, self.ell = pw, [inv(p) for p in pw], ell
        self.rb = [None] * N
        for x0 in [e] + [x for x in range(N) if x != e]:
            if self.rb[x0] is None:
                for i in range(ell):
                    if self.rb[pw[i][x0]] is None:
                        self.rb[pw[i][x0]] = (x0, i)
        self.bases = sorted({b for b, _ in self.rb})
        dist = []
        for s in range(N):
            d = {s: 0}
            q = [s]
            for x in q:
                for y in self.adj[x]:
                    if y not in d:
                        d[y] = d[x] + 1
                        q.append(y)
            dist.append(d)
        self.D = {}
        self.bad = False
        for x0 in self.bases:
            for y in range(N):
                S = set(range(N))
                for i in range(ell):
                    x = pw[i][x0]
                    if self.rb[x][0] != x0:
                        continue
                    Si = set(range(N))
                    if x == e:
                        Si &= {y}
                    if y == e:
                        Si &= {x}
                    if y in (g, h):
                        Si &= self.adj[x] | {x}
                    if self.rb[x][0] == e:
                        Si &= {pw[self.rb[x][1]][y]}
                    # left translations are weak graph endomorphisms: dist(x*y, x) <= dist(y, e)
                    Si &= {v for v in range(N) if dist[x][v] <= dist[e][y]}
                    S &= {self.ipw[i][v] for v in Si}
                    if i > 0 and x == x0:
                        S &= {v for v in range(N) if pw[i][v] == v}
                self.D[(x0, y)] = S
                self.bad |= not S
        self.nv, self.var = 0, {}

    def dom(self, x, y):
        x0, i = self.rb[x]
        return self.D[(x0, y)] if i == 0 else {self.pw[i][v] for v in self.D[(x0, y)]}

    def lit(self, x, y, v):
        x0, i = self.rb[x]
        return self.var.get((x0, y, self.ipw[i][v]))

    def new(self):
        self.nv += 1
        return self.nv

    def encode(self, add):
        N = self.N
        for x0 in self.bases:
            for y in range(N):
                lits = []
                for v in sorted(self.D[(x0, y)]):
                    self.var[(x0, y, v)] = self.new()
                    lits.append(self.nv)
                add(lits)
                for a, b in itertools.combinations(lits, 2):
                    add([-a, -b])
        for x in range(N):
            for y in self.adj[x]:
                if x < y:
                    cl = [l for c in (self.g, self.h) for l in (self.lit(x, c, y), self.lit(y, c, x)) if l]
                    add(cl)
        rows = [x for x in self.bases if x != self.e]
        mids = sorted(set(rows) | {self.g})
        for x in rows:
            for y in mids:
                A = sorted(self.dom(x, y))
                for z in range(N):
                    B = sorted(self.dom(y, z))
                    W1 = set().union(*[self.dom(a, z) for a in A])
                    W2 = set().union(*[self.dom(x, b) for b in B])
                    P = {v: self.new() for v in sorted(W1 & W2)}   # P_v <=> (xy)z = x(yz) = v
                    for a in A:
                        la, Da = -self.lit(x, y, a), self.dom(a, z)
                        for v in Da:
                            add([la, -self.lit(a, z, v)] + ([P[v]] if v in P else []))
                        for v, pv in P.items():
                            add([la, -pv] + ([self.lit(a, z, v)] if v in Da else []))
                    for b in B:
                        lb, Db = -self.lit(y, z, b), self.dom(x, b)
                        for v in Db:
                            add([lb, -self.lit(x, b, v)] + ([P[v]] if v in P else []))
                        for v, pv in P.items():
                            add([lb, -pv] + ([self.lit(x, b, v)] if v in Db else []))

    def decode(self, model):
        pos = set(l for l in model if l > 0)
        N = self.N
        return [[next(v for v in self.dom(x, y) if self.lit(x, y, v) in pos) for y in range(N)]
                for x in range(N)]


def search_monoid(n, k):
    """Exhaustive: returns a verified (T, e, C) or None."""
    adj = gp_adj(n, k)
    N = 2 * n
    auts = isomorphisms(adj, adj)
    for e in (0, n):                      # rotation is an automorphism: e = u_0 or v_0 w.l.o.g.
        stab = [a for a in auts if a[e] == e]
        seen = set()
        for tau in auts:
            if tau[e] not in adj[e] or perm_order(tau) < 3:
                continue
            orb, x = {e}, tau[e]
            while x != e:
                orb.add(x)
                x = tau[x]
            if len(orb) != perm_order(tau):
                continue
            canon = min(tuple(s[tau[inv(s)[x]]] for x in range(N)) for s in stab)
            if canon in seen:
                continue
            seen.add(canon)
            tau = canon
            g = tau[e]
            (h,) = adj[e] - {g, inv(tau)[e]}
            inst = Inst(n, k, e, g, h, tau)
            if inst.bad:
                continue
            with Solver(name='cadical195') as S:
                inst.encode(S.add_clause)
                if S.solve():
                    T = inst.decode(S.get_model())
                    assert is_monoid(T, e) and g != h and cayley_adj(T, (g, h)) == adj, "bad SAT model"
                    return T, e, (g, h)
    return None


# ----------------------------------------------------------------- the paper's explicit constructions
PETERSEN_M = [  # Table 1 (monoid M = Z_6 u N_[6,9]), C = {1, 6}, identity 0
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9], [1, 2, 3, 4, 5, 0, 7, 8, 6, 9], [2, 3, 4, 5, 0, 1, 8, 6, 7, 9],
    [3, 4, 5, 0, 1, 2, 6, 7, 8, 9], [4, 5, 0, 1, 2, 3, 7, 8, 6, 9], [5, 0, 1, 2, 3, 4, 8, 6, 7, 9],
    [6, 6, 6, 6, 6, 6, 9, 9, 9, 9], [7, 7, 7, 7, 7, 7, 9, 9, 9, 9], [8, 8, 8, 8, 8, 8, 9, 9, 9, 9],
    [9, 9, 9, 9, 9, 9, 9, 9, 9, 9]]


def desargues_monoid():
    """Prop. 3.8 via Lemma 3.7: M x Z_2 with (t,i)(r,j) = (tr, i+j) for units t, (s,i)(r,j) = (sr, i)
    for non-units s; C = {(1,1), (6,0)} (does NOT generate)."""
    idx = lambda r, i: 2 * r + i
    T = [[0] * 20 for _ in range(20)]
    for r in range(10):
        for i in range(2):
            for r2 in range(10):
                for j in range(2):
                    T[idx(r, i)][idx(r2, j)] = idx(PETERSEN_M[r][r2], (i + j) % 2 if r < 6 else i)
    return T, idx(0, 0), (idx(1, 1), idx(6, 0))


def group_monoid(n, k):
    """Cor. 3.15: H = <alpha, gamma | alpha^n = gamma^2 = 1, gamma alpha gamma = alpha^k>, C = {alpha, gamma}."""
    idx = lambda i, j: 2 * (i % n) + j
    T = [[0] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        for j in range(2):
            for i2 in range(n):
                for j2 in range(2):
                    T[idx(i, j)][idx(i2, j2)] = idx(i + (k if j else 1) * i2, (j + j2) % 2)
    return T, idx(0, 0), (idx(1, 0), idx(0, 1))


def orthogroup_monoid(n, k):
    """Thm 3.11: S = Z_n u (Z_m x L_d), d = gcd(n,k), m = n/d; C = {1, (1, l_0)}."""
    d = gcd(n, k)
    m = n // d
    inner = lambda i, j: n + (i % m) * d + (j % d)
    T = [[0] * (2 * n) for _ in range(2 * n)]
    for x in range(n):
        for y in range(n):
            T[x][y] = (x + y) % n
        for i in range(m):
            for j in range(d):
                T[x][inner(i, j)] = inner(x + i, x + j)
                T[inner(i, j)][x] = inner(x + i, j)
                for i2 in range(m):
                    for j2 in range(d):
                        T[inner(i, j)][inner(i2, j2)] = inner(i + i2, j)
    return T, 0, (1, inner(1, 0))


def check_construction(name, n, k, T, e, C):
    adj = gp_adj(n, k)
    ok = len(set(C)) == 2 and is_monoid(T, e) and bool(isomorphisms(cayley_adj(T, C), adj, first_only=True))
    assert ok, "construction %s fails for G(%d,%d)" % (name, n, k)
    return ok


def part_a(nmax=16):
    nsat = nunsat = ncons = 0
    for n in range(3, nmax + 1):
        for k in range(1, (n - 1) // 2 + 1):
            pred = rhs318(n, k)
            found = search_monoid(n, k)
            assert (found is not None) == pred, "Conjecture 3.18 MISMATCH at G(%d,%d): search=%s predicted=%s" % (
                n, k, found is not None, pred)
            nsat += pred
            nunsat += not pred
            if (k * k) % n == 1 % n:
                ncons += check_construction("group", n, k, *group_monoid(n, k))
            if (k * k) % n == k % n or (k * k + k) % n == 0:
                ncons += check_construction("orthogroup", n, k, *orthogroup_monoid(n, k))
    ncons += check_construction("Petersen Table 1", 5, 2, PETERSEN_M, 0, (1, 6))
    ncons += check_construction("Desargues Prop 3.8", 10, 3, *desargues_monoid())
    ncons += check_construction("Duerer G(6,2)", 6, 2, *orthogroup_monoid(6, 2))
    # the Desargues monoid is not generated by C (so Theorem 3.13 does not apply to it)
    T, e, C = desargues_monoid()
    gen, stack = {e}, [e]
    while stack:
        x = stack.pop()
        for c in C:
            if T[x][c] not in gen:
                gen.add(T[x][c])
                stack.append(T[x][c])
    assert len(gen) < 20
    print("(a) Conjecture 3.18: exact match on all %d graphs G(n,k), 3 <= n <= %d (%d monoid graphs, %d not);"
          " %d explicit constructions verified (incl. G(5,2), G(6,2), G(10,3)); Desargues monoid generated part = %d/20"
          % (nsat + nunsat, nmax, nsat, nunsat, ncons, len(gen)), flush=True)


# ------------------------------------------------------------------- (b) Conjecture 4.1 (retracts)
def endo_solver(adj, fixed=None, into=None):
    """SAT model of graph endomorphisms phi; X[v][w] <=> phi(v) = w; Y[w] <=> w in Im(phi)."""
    N = len(adj)
    X = [[v * N + w + 1 for w in range(N)] for v in range(N)]
    Y = [N * N + w + 1 for w in range(N)]
    S = Solver(name='cadical195')
    for v in range(N):
        S.add_clause(X[v])
        for a, b in itertools.combinations(X[v], 2):
            S.add_clause([-a, -b])
        for a in range(N):
            for u in adj[v]:
                S.add_clause([-X[v][a]] + [X[u][b] for b in adj[a]])
            S.add_clause([-X[v][a], Y[a]])
    for w in range(N):
        S.add_clause([-Y[w]] + [X[v][w] for v in range(N)])
    for v, w in (fixed or {}).items():
        S.add_clause([X[v][w]])
    if into is not None:
        for w in range(N):
            if w not in into:
                S.add_clause([-Y[w]])
    return S, X, Y


def is_retract(adj, Sset):
    S, X, Y = endo_solver(adj, fixed={s: s for s in Sset}, into=Sset)
    ok = S.solve()
    S.delete()
    return ok


def images_up_to_symmetry(n, k):
    """All endomorphism images of G(n,k), one representative per orbit of the dihedral group <alpha, beta>."""
    adj = gp_adj(n, k)
    N = 2 * n
    sym = []
    for s in range(n):
        sym.append(tuple([(i + s) % n for i in range(n)] + [n + (i + s) % n for i in range(n)]))
        sym.append(tuple([(s - i) % n for i in range(n)] + [n + (s - i) % n for i in range(n)]))
    S, X, Y = endo_solver(adj)
    reps = []
    while S.solve():
        m = set(l for l in S.get_model() if l > 0)
        img = frozenset(w for w in range(N) if Y[w] in m)
        reps.append(img)
        for p in sym:
            im2 = {p[w] for w in img}
            S.add_clause([-Y[w] if w in im2 else Y[w] for w in range(N)])
    S.delete()
    return adj, reps


def part_b(nmin=5, nmax=16):
    ngraphs = nimg = ncore = 0
    for n in range(nmin, nmax + 1):
        for k in range(1, (n - 1) // 2 + 1):
            if n % 2 == 0 and k % 2 == 1:
                continue                        # bipartite
            adj, reps = images_up_to_symmetry(n, k)
            ngraphs += 1
            nimg += len(reps)
            ncore += (len(reps) == 1 and len(reps[0]) == 2 * n)
            for img in reps:
                assert is_retract(adj, img), "Conjecture 4.1 FAILS: G(%d,%d), image %s" % (n, k, sorted(img))
    adj, reps = images_up_to_symmetry(8, 3)
    bad = [img for img in reps if not is_retract(adj, img)]
    assert bad, "expected a non-retract endomorphism image in the bipartite Moebius-Kantor graph G(8,3)"
    print("(b) Conjecture 4.1: all %d endomorphism images (up to dihedral symmetry) of the %d non-bipartite "
          "G(n,k), %d <= n <= %d, are retracts (%d of these graphs are cores); bipartite G(8,3) has %d/%d "
          "non-retract image classes (e.g. size %d)" % (nimg, ngraphs, nmin, nmax, ncore, len(bad), len(reps),
                                                         len(bad[0])), flush=True)


if __name__ == '__main__':
    part_a()
    ta = time.time() - T0
    part_b()
    print("timing: (a) %.1fs, (b) %.1fs, total %.1fs" % (ta, time.time() - T0 - ta, time.time() - T0))
    print("VERIFY_GP PASS")

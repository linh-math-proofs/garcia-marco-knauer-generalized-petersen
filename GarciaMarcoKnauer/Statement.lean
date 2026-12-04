import Mathlib

/-!
# Generalized Petersen Monoid Cayley Graphs & Retracts (García-Marco & Knauer 2024)

Formal problem statements for Section 3.3, Conjecture 3.18 (`arXiv:2202.06785v1` Conjecture 3.17)
and Section 4, Conjecture 4.1 of Ignacio García-Marco and Kolja Knauer,
"Beyond symmetry in generalized Petersen graphs", *Journal of Algebraic Combinatorics* 59(2) (2024),
331–357 (`doi:10.1007/s10801-023-01282-y`).
-/

namespace GarciaMarcoKnauer

/-- Vertex type of `G(n, k)`: `(false, i)` is outer `u_i` and `(true, i)` is inner `v_i`. -/
abbrev GPVert (n : ℕ) := Bool × Fin n

/-- Generalized Petersen graph `G(n, k)` (`0 < k`, `2 * k < n`) on `Bool × Fin n` (Section 1). -/
def genPetersen (n k : ℕ) : SimpleGraph (GPVert n) where
  Adj p q :=
    p ≠ q ∧
    match p, q with
    | (false, i), (false, j) => (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val
    | (true, i),  (true, j)  => (i.val + k) % n = j.val ∨ (j.val + k) % n = i.val
    | (false, i), (true, j)  => i = j
    | (true, i),  (false, j) => i = j
  symm := ⟨by
    intro p q ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    cases p with
    | mk bp ip =>
      cases q with
      | mk bq iq =>
        cases bp <;> cases bq <;> simp_all [ Or.comm, eq_comm ]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Underlying simple undirected graph of the right Cayley digraph `Cay(M, C)` (Section 3). -/
def monoidCayleyGraph {M : Type} [Monoid M] (C : Finset M) : SimpleGraph M where
  Adj x y := x ≠ y ∧ ∃ c ∈ C, x * c = y ∨ y * c = x
  symm := ⟨by
    intro x y ⟨hne, c, hc, hmul⟩
    exact ⟨hne.symm, c, hc, hmul.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `G` is a monoid graph with respect to a connection set of size `2` (`Cay(M, C)`, `|C| = 2`). -/
def IsTwoConnMonoidGraph {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (inst : Monoid (Fin m)) (C : Finset (Fin m)),
    C.card = 2 ∧ Nonempty (G ≃g @monoidCayleyGraph (Fin m) inst C)

/-- Conjecture 3.18 (*J. Alg. Comb.* 2024) / Conjecture 3.17 (`arXiv:2202.06785v1`). -/
def Conjecture318 : Prop :=
  ∀ (n k : ℕ), 0 < k → 2 * k < n →
    (IsTwoConnMonoidGraph (genPetersen n k) ↔
      (n = 5 ∧ k = 2) ∨ (n = 10 ∧ k = 3) ∨
      (k * k) % n = 1 % n ∨ (k * k) % n = k % n ∨ (k * k + k) % n = 0)

/-- `S : Set V` is a retract of `G` (`∃ ρ : G →g G, Set.range ρ = S ∧ ∀ x ∈ S, ρ x = x`). -/
def IsRetract {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ ρ : G →g G, Set.range ρ = S ∧ ∀ x ∈ S, ρ x = x

/-- Conjecture 4.1 (*J. Alg. Comb.* 2024 & `arXiv:2202.06785v1`, line 938). -/
def Conjecture41 : Prop :=
  ∀ (n k : ℕ), 0 < k → 2 * k < n → ¬ (Even n ∧ Odd k) →
    ∀ φ : genPetersen n k →g genPetersen n k,
      IsRetract (genPetersen n k) (Set.range φ)

end GarciaMarcoKnauer

import GarciaMarcoKnauer.Statement


/-!
# Core reduction for Conjecture 4.1 

If a non-bipartite generalized Petersen graph `G(n, k)` has a non-surjective endomorphism, then
`g = n / gcd(n, k)` is odd and the arithmetic normal form used by the explicit retractions holds.

Figure-free proof (after `notes/part3_core_reduction.md`, simplified for Lean):
* closed walks are `ℓ`-periodic sequences of consecutively adjacent vertices (`IsCW`);
* a closed walk of minimum odd length `g₀` has no backtrack, and neither have its endomorphic images;
* **Claim 1**: if some closed walk of length `g₀` uses a spoke then every endomorphism is surjective
  (minimal image `X`, idempotent `ρ`, "spokes stay in `X`", uniform degrees, three cases);
* **Claim 2**: if no closed walk of length `g₀` uses a spoke then `g` is odd, `g₀ = g`, and two explicit
  closed walks through spokes give the inequalities on `a` (`a * k ≡ d (mod n)`).

All index arithmetic is done in `ZMod n` on the model graph `GZ n κ ≅ genPetersen n k`.
-/

namespace GarciaMarcoKnauer
namespace CoreRed

open SimpleGraph

/-! ## 1. Closed walks as periodic sequences -/

/-- A closed walk of length `ℓ`: an `ℓ`-periodic sequence of consecutively adjacent vertices. -/
def IsCW {V : Type} (G : SimpleGraph V) (ℓ : ℕ) (w : ℕ → V) : Prop :=
  (∀ i, G.Adj (w i) (w (i + 1))) ∧ ∀ i, w (i + ℓ) = w i

/-- There is a closed walk of odd length `ℓ`. -/
def OddCW {V : Type} (G : SimpleGraph V) (ℓ : ℕ) : Prop :=
  Odd ℓ ∧ ∃ w, IsCW G ℓ w

/-- Every endomorphism separates `a` and `c`. -/
def Sep {V : Type} (G : SimpleGraph V) (a c : V) : Prop :=
  ∀ ψ : G →g G, ψ a ≠ ψ c

section Walks
variable {V : Type} {G : SimpleGraph V} {ℓ : ℕ} {w : ℕ → V}

theorem IsCW.map (h : IsCW G ℓ w) (φ : G →g G) : IsCW G ℓ (fun i => φ (w i)) :=
  ⟨fun i => φ.map_adj (h.1 i), fun i => congrArg φ (h.2 i)⟩

theorem IsCW.shift (h : IsCW G ℓ w) (j : ℕ) : IsCW G ℓ (fun i => w (i + j)) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · show G.Adj (w (i + j)) (w (i + 1 + j))
    have := h.1 (i + j)
    rwa [show i + j + 1 = i + 1 + j by omega] at this
  · show w (i + ℓ + j) = w (i + j)
    have := h.2 (i + j)
    rwa [show i + j + ℓ = i + ℓ + j by omega] at this

theorem IsCW.not_one (h : IsCW G 1 w) : False :=
  (h.1 0).ne (h.2 0).symm

theorem succ_mod_cases (i M : ℕ) (hM : 0 < M) :
    (i % M + 1 < M ∧ (i + 1) % M = i % M + 1) ∨ (i % M + 1 = M ∧ (i + 1) % M = 0) := by
  have hr := Nat.mod_lt i hM
  have key : (i + 1) % M = (i % M + 1) % M := (Nat.mod_add_mod i M 1).symm
  rcases Nat.lt_or_ge (i % M + 1) M with h | h
  · exact Or.inl ⟨h, by rw [key, Nat.mod_eq_of_lt h]⟩
  · have h' : i % M + 1 = M := by omega
    exact Or.inr ⟨h', by rw [key, h', Nat.mod_self]⟩

/-- Removing a backtrack `w 0 = w 2` shortens a closed walk by `2`. -/
theorem IsCW.remove_backtrack (h : IsCW G ℓ w) (hℓ : 3 ≤ ℓ) (hb : w 0 = w 2) :
    ∃ w', IsCW G (ℓ - 2) w' := by
  have hM : 0 < ℓ - 2 := by omega
  refine ⟨fun i => w (i % (ℓ - 2) + 2), fun i => ?_, fun i => ?_⟩
  · show G.Adj (w (i % (ℓ - 2) + 2)) (w ((i + 1) % (ℓ - 2) + 2))
    rcases succ_mod_cases i (ℓ - 2) hM with ⟨_, h2⟩ | ⟨h1, h2⟩
    · rw [h2]
      have := h.1 (i % (ℓ - 2) + 2)
      rwa [show i % (ℓ - 2) + 2 + 1 = i % (ℓ - 2) + 1 + 2 by omega] at this
    · rw [h2]
      have := h.1 (i % (ℓ - 2) + 2)
      have e1 : i % (ℓ - 2) + 2 + 1 = 0 + ℓ := by omega
      rw [e1, h.2 0, hb] at this
      exact this
  · show w ((i + (ℓ - 2)) % (ℓ - 2) + 2) = w (i % (ℓ - 2) + 2)
    rw [Nat.add_mod_right]

/-- A closed walk of minimum odd length has no backtrack. -/
theorem nobt {g₀ : ℕ} (hodd : Odd g₀) (hmin : ∀ ℓ, ℓ < g₀ → ¬ OddCW G ℓ)
    (h : IsCW G g₀ w) (i : ℕ) : w i ≠ w (i + 2) := by
  intro hb
  obtain ⟨t, ht⟩ := hodd
  have h3 : 3 ≤ g₀ := by
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · exfalso
      have h1 : g₀ = 1 := by omega
      rw [h1] at h
      exact h.not_one
    · omega
  obtain ⟨w', hw'⟩ := (h.shift i).remove_backtrack h3 (by
    show w (0 + i) = w (2 + i)
    rw [Nat.zero_add, Nat.add_comm 2 i]; exact hb)
  exact hmin (g₀ - 2) (by omega) ⟨⟨t - 1, by omega⟩, w', hw'⟩

theorem Sep.symm {a c : V} (h : Sep G a c) : Sep G c a :=
  fun ψ h' => h ψ h'.symm

theorem Sep.map {a c : V} (h : Sep G a c) (σ : G →g G) : Sep G (σ a) (σ c) :=
  fun ψ => h (ψ.comp σ)

theorem sep_of_cw {g₀ : ℕ} (hodd : Odd g₀) (hmin : ∀ ℓ, ℓ < g₀ → ¬ OddCW G ℓ)
    (h : IsCW G g₀ w) (p : ℕ) : Sep G (w p) (w (p + 2)) :=
  fun ψ => nobt hodd hmin (h.map ψ) p

/-- Iterates of an endomorphism, as graph homomorphisms. -/
def homIter (φ : G →g G) : ℕ → (G →g G)
  | 0 => SimpleGraph.Hom.id
  | j + 1 => φ.comp (homIter φ j)

theorem homIter_apply (φ : G →g G) (j : ℕ) (x : V) : homIter φ j x = φ^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show φ (homIter φ j x) = φ^[j + 1] x
    rw [ih, Function.iterate_succ_apply']

end Walks

/-! ## 2. The `ZMod n` model of `G(n, k)` -/

/-- `G(n, k)` on `Bool × ZMod n` (`false` = outer, `true` = inner), `κ = k mod n`. -/
def GZ (n : ℕ) (κ : ZMod n) : SimpleGraph (Bool × ZMod n) where
  Adj p q := p ≠ q ∧
    ((p.1 = false ∧ q.1 = false ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1)) ∨
     (p.1 = true ∧ q.1 = true ∧ (q.2 = p.2 + κ ∨ p.2 = q.2 + κ)) ∨
     (p.1 ≠ q.1 ∧ p.2 = q.2))
  symm := ⟨by
    intro p q h
    obtain ⟨hne, h⟩ := h
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr (Or.inl ⟨h2, h1, h3.symm⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, h2.symm⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

section Model
variable {n : ℕ} {κ : ZMod n}

theorem gz_adj {p q : Bool × ZMod n} : (GZ n κ).Adj p q ↔ p ≠ q ∧
    ((p.1 = false ∧ q.1 = false ∧ (q.2 = p.2 + 1 ∨ p.2 = q.2 + 1)) ∨
     (p.1 = true ∧ q.1 = true ∧ (q.2 = p.2 + κ ∨ p.2 = q.2 + κ)) ∨
     (p.1 ≠ q.1 ∧ p.2 = q.2)) := Iff.rfl

theorem adj_spoke (b : Bool) (x : ZMod n) : (GZ n κ).Adj (b, x) (!b, x) := by
  rw [gz_adj]
  refine ⟨?_, Or.inr (Or.inr ⟨?_, rfl⟩)⟩
  · intro h
    have := congrArg Prod.fst h
    cases b <;> simp at this
  · cases b <;> simp

theorem adj_oi (x : ZMod n) : (GZ n κ).Adj (false, x) (true, x) := adj_spoke false x

theorem adj_io (x : ZMod n) : (GZ n κ).Adj (true, x) (false, x) := adj_spoke true x

theorem adj_o (h1 : (1 : ZMod n) ≠ 0) {x y : ZMod n} (h : y = x + 1 ∨ x = y + 1) :
    (GZ n κ).Adj (false, x) (false, y) := by
  rw [gz_adj]
  refine ⟨?_, Or.inl ⟨rfl, rfl, h⟩⟩
  intro h'
  have hxy : x = y := congrArg Prod.snd h'
  rcases h with h | h
  · rw [hxy] at h; exact h1 (by simpa using h.symm)
  · rw [hxy] at h; exact h1 (by simpa using h.symm)

theorem adj_i (hκ : κ ≠ 0) {x y : ZMod n} (h : y = x + κ ∨ x = y + κ) :
    (GZ n κ).Adj (true, x) (true, y) := by
  rw [gz_adj]
  refine ⟨?_, Or.inr (Or.inl ⟨rfl, rfl, h⟩)⟩
  intro h'
  have hxy : x = y := congrArg Prod.snd h'
  rcases h with h | h
  · rw [hxy] at h; exact hκ (by simpa using h.symm)
  · rw [hxy] at h; exact hκ (by simpa using h.symm)

theorem nbr_outer {x : ZMod n} {q : Bool × ZMod n} (h : (GZ n κ).Adj (false, x) q) :
    q = (false, x + 1) ∨ q = (false, x - 1) ∨ q = (true, x) := by
  obtain ⟨c, y⟩ := q
  rw [gz_adj] at h
  obtain ⟨-, h⟩ := h
  rcases h with ⟨-, h2, h3⟩ | ⟨h1, -, -⟩ | ⟨h1, h2⟩
  · have hc : c = false := h2
    subst hc
    rcases h3 with h3 | h3
    · left; exact Prod.ext rfl h3
    · right; left
      refine Prod.ext rfl ?_
      show y = x - 1
      have h3' : x = y + 1 := h3
      rw [h3']; ring
  · exact absurd h1 (by simp)
  · right; right
    have hc : c = true := by
      have h1' : false ≠ c := h1
      cases c <;> simp_all
    subst hc
    exact Prod.ext rfl (Eq.symm h2)

theorem nbr_inner {x : ZMod n} {q : Bool × ZMod n} (h : (GZ n κ).Adj (true, x) q) :
    q = (true, x + κ) ∨ q = (true, x - κ) ∨ q = (false, x) := by
  obtain ⟨c, y⟩ := q
  rw [gz_adj] at h
  obtain ⟨-, h⟩ := h
  rcases h with ⟨h1, -, -⟩ | ⟨-, h2, h3⟩ | ⟨h1, h2⟩
  · exact absurd h1 (by simp)
  · have hc : c = true := h2
    subst hc
    rcases h3 with h3 | h3
    · left; exact Prod.ext rfl h3
    · right; left
      refine Prod.ext rfl ?_
      show y = x - κ
      have h3' : x = y + κ := h3
      rw [h3']; ring
  · right; right
    have hc : c = false := by
      have h1' : true ≠ c := h1
      cases c <;> simp_all
    subst hc
    exact Prod.ext rfl (Eq.symm h2)

/-- Rotation `(b, x) ↦ (b, x + s)`. -/
def rotHom (κ s : ZMod n) : GZ n κ →g GZ n κ where
  toFun p := (p.1, p.2 + s)
  map_rel' := by
    intro p q h
    rw [gz_adj] at h ⊢
    obtain ⟨hne, h⟩ := h
    refine ⟨fun h' => hne (Prod.ext (Prod.mk.inj h').1
      (add_right_cancel (Prod.mk.inj h').2)), ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1, h2, ?_⟩
      rcases h3 with h3 | h3
      · left; show q.2 + s = p.2 + s + 1; rw [h3]; ring
      · right; show p.2 + s = q.2 + s + 1; rw [h3]; ring
    · refine Or.inr (Or.inl ⟨h1, h2, ?_⟩)
      rcases h3 with h3 | h3
      · left; show q.2 + s = p.2 + s + κ; rw [h3]; ring
      · right; show p.2 + s = q.2 + s + κ; rw [h3]; ring
    · exact Or.inr (Or.inr ⟨h1, by show p.2 + s = q.2 + s; rw [h2]⟩)

/-- Reflection `(b, x) ↦ (b, -x)`. -/
def reflHom (κ : ZMod n) : GZ n κ →g GZ n κ where
  toFun p := (p.1, -p.2)
  map_rel' := by
    intro p q h
    rw [gz_adj] at h ⊢
    obtain ⟨hne, h⟩ := h
    refine ⟨fun h' => hne (Prod.ext (Prod.mk.inj h').1
      (neg_injective (Prod.mk.inj h').2)), ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1, h2, ?_⟩
      rcases h3 with h3 | h3
      · right; show -p.2 = -q.2 + 1; rw [h3]; ring
      · left; show -q.2 = -p.2 + 1; rw [h3]; ring
    · refine Or.inr (Or.inl ⟨h1, h2, ?_⟩)
      rcases h3 with h3 | h3
      · right; show -p.2 = -q.2 + κ; rw [h3]; ring
      · left; show -q.2 = -p.2 + κ; rw [h3]; ring
    · exact Or.inr (Or.inr ⟨h1, by show -p.2 = -q.2; rw [h2]⟩)

theorem rotHom_apply (κ s : ZMod n) (b : Bool) (x : ZMod n) : rotHom κ s (b, x) = (b, x + s) := rfl

theorem reflHom_apply (κ : ZMod n) (b : Bool) (x : ZMod n) : reflHom κ (b, x) = (b, -x) := rfl

end Model

/-! ## 3. Step 1: a minimum odd closed walk through a spoke forces the separation property `(∗)` -/

/-- `(∗)`: every endomorphism separates the spoke partner `v_t` of `u_t` from the rim neighbours
`u_{t±1}`, and `u_t` from the inner neighbours `v_{t±κ}`. -/
def Star (n : ℕ) (κ : ZMod n) : Prop :=
  ∀ t : ZMod n, Sep (GZ n κ) (false, t + 1) (true, t) ∧ Sep (GZ n κ) (false, t - 1) (true, t) ∧
    Sep (GZ n κ) (false, t) (true, t + κ) ∧ Sep (GZ n κ) (false, t) (true, t - κ)

section StarSec
variable {n : ℕ} {κ : ZMod n}

theorem spread_outer {x : ZMod n}
    (h : Sep (GZ n κ) (false, x + 1) (true, x) ∨ Sep (GZ n κ) (false, x - 1) (true, x))
    (t : ZMod n) :
    Sep (GZ n κ) (false, t + 1) (true, t) ∧ Sep (GZ n κ) (false, t - 1) (true, t) := by
  rcases h with h | h
  · constructor
    · have r := h.map (rotHom κ (t - x))
      rw [rotHom_apply, rotHom_apply] at r
      rwa [show x + 1 + (t - x) = t + 1 by ring, show x + (t - x) = t by ring] at r
    · have r := (h.map (reflHom κ)).map (rotHom κ (t + x))
      rw [reflHom_apply, reflHom_apply, rotHom_apply, rotHom_apply] at r
      rwa [show -(x + 1) + (t + x) = t - 1 by ring, show -x + (t + x) = t by ring] at r
  · constructor
    · have r := (h.map (reflHom κ)).map (rotHom κ (t + x))
      rw [reflHom_apply, reflHom_apply, rotHom_apply, rotHom_apply] at r
      rwa [show -(x - 1) + (t + x) = t + 1 by ring, show -x + (t + x) = t by ring] at r
    · have r := h.map (rotHom κ (t - x))
      rw [rotHom_apply, rotHom_apply] at r
      rwa [show x - 1 + (t - x) = t - 1 by ring, show x + (t - x) = t by ring] at r

theorem spread_inner {x : ZMod n}
    (h : Sep (GZ n κ) (false, x) (true, x + κ) ∨ Sep (GZ n κ) (false, x) (true, x - κ))
    (t : ZMod n) :
    Sep (GZ n κ) (false, t) (true, t + κ) ∧ Sep (GZ n κ) (false, t) (true, t - κ) := by
  rcases h with h | h
  · constructor
    · have r := h.map (rotHom κ (t - x))
      rw [rotHom_apply, rotHom_apply] at r
      rwa [show x + (t - x) = t by ring, show x + κ + (t - x) = t + κ by ring] at r
    · have r := (h.map (reflHom κ)).map (rotHom κ (t + x))
      rw [reflHom_apply, reflHom_apply, rotHom_apply, rotHom_apply] at r
      rwa [show -x + (t + x) = t by ring, show -(x + κ) + (t + x) = t - κ by ring] at r
  · constructor
    · have r := (h.map (reflHom κ)).map (rotHom κ (t + x))
      rw [reflHom_apply, reflHom_apply, rotHom_apply, rotHom_apply] at r
      rwa [show -x + (t + x) = t by ring, show -(x - κ) + (t + x) = t + κ by ring] at r
    · have r := h.map (rotHom κ (t - x))
      rw [rotHom_apply, rotHom_apply] at r
      rwa [show x + (t - x) = t by ring, show x - κ + (t - x) = t - κ by ring] at r

theorem star_core {a b c d : Bool × ZMod n} (hab : (GZ n κ).Adj a b) (hbc : (GZ n κ).Adj b c)
    (hcd : (GZ n κ).Adj c d) (hbc1 : b.1 ≠ c.1) (s1 : Sep (GZ n κ) a c)
    (s2 : Sep (GZ n κ) b d) : Star n κ := by
  obtain ⟨β, x⟩ := b
  obtain ⟨γ, y⟩ := c
  have hxy : x = y := by
    rw [gz_adj] at hbc
    rcases hbc.2 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨-, h2⟩
    · exact absurd (h1.trans h2.symm) hbc1
    · exact absurd (h1.trans h2.symm) hbc1
    · exact h2
  subst hxy
  have ha : a ≠ (γ, x) := fun h => s1 SimpleGraph.Hom.id (by rw [h])
  have hd : d ≠ (β, x) := fun h => s2 SimpleGraph.Hom.id (by rw [h])
  cases β <;> cases γ
  · exact absurd rfl hbc1
  · have hA : Sep (GZ n κ) (false, x + 1) (true, x) ∨ Sep (GZ n κ) (false, x - 1) (true, x) := by
      rcases nbr_outer hab.symm with rfl | rfl | rfl
      · exact Or.inl s1
      · exact Or.inr s1
      · exact absurd rfl ha
    have hD : Sep (GZ n κ) (false, x) (true, x + κ) ∨ Sep (GZ n κ) (false, x) (true, x - κ) := by
      rcases nbr_inner hcd with rfl | rfl | rfl
      · exact Or.inl s2
      · exact Or.inr s2
      · exact absurd rfl hd
    exact fun t => ⟨(spread_outer hA t).1, (spread_outer hA t).2,
      (spread_inner hD t).1, (spread_inner hD t).2⟩
  · have hA : Sep (GZ n κ) (false, x) (true, x + κ) ∨ Sep (GZ n κ) (false, x) (true, x - κ) := by
      rcases nbr_inner hab.symm with rfl | rfl | rfl
      · exact Or.inl s1.symm
      · exact Or.inr s1.symm
      · exact absurd rfl ha
    have hD : Sep (GZ n κ) (false, x + 1) (true, x) ∨ Sep (GZ n κ) (false, x - 1) (true, x) := by
      rcases nbr_outer hcd with rfl | rfl | rfl
      · exact Or.inl s2.symm
      · exact Or.inr s2.symm
      · exact absurd rfl hd
    exact fun t => ⟨(spread_outer hD t).1, (spread_outer hD t).2,
      (spread_inner hA t).1, (spread_inner hA t).2⟩
  · exact absurd rfl hbc1

theorem star_of_spoke {g₀ : ℕ} (hodd : Odd g₀) (hmin : ∀ ℓ, ℓ < g₀ → ¬ OddCW (GZ n κ) ℓ)
    {w : ℕ → Bool × ZMod n} (hw : IsCW (GZ n κ) g₀ w) {i : ℕ}
    (hi : (w i).1 ≠ (w (i + 1)).1) : Star n κ := by
  have hg1 : 1 ≤ g₀ := hodd.pos
  have e1 : i + g₀ - 1 + 1 = i + g₀ := by omega
  have e2 : i + g₀ - 1 + 2 = i + 1 + g₀ := by omega
  have e3 : i + g₀ - 1 + 1 + 2 = i + 2 + g₀ := by omega
  have hb : w (i + g₀ - 1 + 1) = w i := by rw [e1, hw.2 i]
  have hc : w (i + g₀ - 1 + 2) = w (i + 1) := by rw [e2, hw.2 (i + 1)]
  have hd : w (i + g₀ - 1 + 1 + 2) = w (i + 2) := by rw [e3, hw.2 (i + 2)]
  have hab := hw.1 (i + g₀ - 1)
  have hbc := hw.1 i
  have hcd : (GZ n κ).Adj (w (i + 1)) (w (i + 2)) := hw.1 (i + 1)
  have s1 := sep_of_cw hodd hmin hw (i + g₀ - 1)
  have s2 := sep_of_cw hodd hmin hw (i + g₀ - 1 + 1)
  rw [hb] at hab
  rw [hc] at s1
  rw [hb, hd] at s2
  exact star_core hab hbc hcd hi s1 s2

end StarSec

/-! ## 4. A retraction onto an endomorphic image of minimum size -/

theorem exists_min_retraction {V : Type} [Finite V] (G : SimpleGraph V) :
    ∃ ρ : G →g G, (∀ x, ρ (ρ x) = ρ x) ∧
      ∀ ψ : G →g G, ∀ a b, ρ a = a → ρ b = b → ψ a = ψ b → a = b := by
  classical
  have hex : ∃ N, ∃ φ : G →g G, (Set.range φ).ncard = N := ⟨_, SimpleGraph.Hom.id, rfl⟩
  obtain ⟨φ₀, hφ₀⟩ := Nat.find_spec hex
  have hminN : ∀ ψ : G →g G, Nat.find hex ≤ (Set.range ψ).ncard :=
    fun ψ => Nat.find_min' hex ⟨ψ, rfl⟩
  have hM : ∀ ψ : G →g G, Set.InjOn ψ (Set.range φ₀) := by
    intro ψ
    have h1 : Set.range (ψ.comp φ₀) = ψ '' Set.range φ₀ := by
      rw [SimpleGraph.Hom.coe_comp, Set.range_comp]
    have h2 := hminN (ψ.comp φ₀)
    rw [h1, ← hφ₀] at h2
    have h3 : (ψ '' Set.range φ₀).ncard ≤ (Set.range φ₀).ncard :=
      Set.ncard_image_le (Set.toFinite _)
    exact (Set.ncard_image_iff (Set.toFinite _)).mp (le_antisymm h3 h2)
  have hmaps : Set.MapsTo φ₀ (Set.range φ₀) (Set.range φ₀) := fun x _ => ⟨x, rfl⟩
  have hfinj : Function.Injective (hmaps.restrict φ₀ _ _) := by
    intro a b hab
    apply Subtype.ext
    exact hM φ₀ a.2 b.2 (congrArg Subtype.val hab)
  have hfbij : Function.Bijective (hmaps.restrict φ₀ _ _) :=
    ⟨hfinj, Finite.injective_iff_surjective.mp hfinj⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Set.range φ₀), ∀ a, (σ a : V) = φ₀ a :=
    ⟨Equiv.ofBijective _ hfbij, fun a => rfl⟩
  have hN : 0 < orderOf σ := orderOf_pos σ
  have hiter : ∀ (j : ℕ) (a : Set.range φ₀), ((σ ^ j) a : V) = φ₀^[j] a := by
    intro j
    induction j with
    | zero => intro a; rfl
    | succ j ih =>
      intro a
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', hσ, ih]
  have hfix : ∀ x ∈ Set.range φ₀, φ₀^[orderOf σ] x = x := by
    intro x hx
    have h := hiter (orderOf σ) ⟨x, hx⟩
    rw [pow_orderOf_eq_one] at h
    exact h.symm
  obtain ⟨N, hN'⟩ : ∃ N, orderOf σ = N + 1 := ⟨orderOf σ - 1, by omega⟩
  have hmem : ∀ x, φ₀^[orderOf σ] x ∈ Set.range φ₀ := by
    intro x
    rw [hN', Function.iterate_succ_apply']
    exact ⟨_, rfl⟩
  refine ⟨homIter φ₀ (orderOf σ), ?_, ?_⟩
  · intro x
    rw [homIter_apply, homIter_apply]
    exact hfix _ (hmem x)
  · intro ψ a b ha hb hab
    rw [homIter_apply] at ha hb
    have ha' : a ∈ Set.range φ₀ := by rw [← ha]; exact hmem a
    have hb' : b ∈ Set.range φ₀ := by rw [← hb]; exact hmem b
    exact hM ψ ha' hb' hab

/-! ## 5. Claim 1: `(∗)` forces every endomorphism to be surjective -/

/-- Pigeonhole: three distinct elements of `{x, y, z}` exhaust it. -/
theorem three_of_three {α : Type} {x y z p q r : α} (hp : p = x ∨ p = y ∨ p = z)
    (hq : q = x ∨ q = y ∨ q = z) (hr : r = x ∨ r = y ∨ r = z)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (x = p ∨ x = q ∨ x = r) ∧ (y = p ∨ y = q ∨ y = r) ∧ (z = p ∨ z = q ∨ z = r) := by
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl <;> simp_all

open Classical in
/-- The folding map used when outer vertices of the minimal image have degree `2` and inner ones
degree `3`: everything is pushed along one inner rim. -/
noncomputable def foldMap {n : ℕ} (κ : ZMod n) (J : ZMod n → Prop) (p : Bool × ZMod n) :
    Bool × ZMod n :=
  if J (p.2 + 1) then (if p.1 then (true, p.2) else (true, p.2 + κ))
  else (if p.1 then (true, p.2 - 1 + (κ + κ + κ)) else (true, p.2 - 1 + (κ + κ)))

section Fold
variable {n : ℕ} {κ : ZMod n} {J : ZMod n → Prop}

theorem foldMap_L_o {x : ZMod n} (h : J (x + 1)) : foldMap κ J (false, x) = (true, x + κ) := by
  simp [foldMap, h]

theorem foldMap_L_i {x : ZMod n} (h : J (x + 1)) : foldMap κ J (true, x) = (true, x) := by
  simp [foldMap, h]

theorem foldMap_R_o {x : ZMod n} (h : ¬ J (x + 1)) :
    foldMap κ J (false, x) = (true, x - 1 + (κ + κ)) := by
  simp [foldMap, h]

theorem foldMap_R_i {x : ZMod n} (h : ¬ J (x + 1)) :
    foldMap κ J (true, x) = (true, x - 1 + (κ + κ + κ)) := by
  simp [foldMap, h]

theorem foldMap_adj (hκ : κ ≠ 0) (hJκ : ∀ x, J x → J (x + κ) ∧ J (x - κ))
    (hE1 : ∀ x, J x → J (x + 1) → ¬ J (x - 1)) {u v : Bool × ZMod n}
    (hu : J u.2) (hv : J v.2) (h : (GZ n κ).Adj u v) :
    (GZ n κ).Adj (foldMap κ J u) (foldMap κ J v) := by
  obtain ⟨b, x⟩ := u
  obtain ⟨c, y⟩ := v
  have hx : J x := hu
  have hy : J y := hv
  rw [gz_adj] at h
  rcases h.2 with ⟨hb, hc, hxy⟩ | ⟨hb, hc, hxy⟩ | ⟨hbc, hxy⟩
  · -- outer rim edge
    have hb' : b = false := hb
    have hc' : c = false := hc
    subst hb' hc'
    rcases hxy with hxy | hxy
    · have hxy' : y = x + 1 := hxy
      have hxL : J (x + 1) := by rw [← hxy']; exact hy
      have hyR : ¬ J (y + 1) := by
        intro hyL
        exact hE1 y hy hyL (by rw [hxy', add_sub_cancel_right]; exact hx)
      rw [foldMap_L_o hxL, foldMap_R_o hyR]
      exact adj_i hκ (Or.inl (by rw [hxy']; ring))
    · have hxy' : x = y + 1 := hxy
      have hyL : J (y + 1) := by rw [← hxy']; exact hx
      have hxR : ¬ J (x + 1) := by
        intro hxL
        exact hE1 x hx hxL (by rw [hxy', add_sub_cancel_right]; exact hy)
      rw [foldMap_R_o hxR, foldMap_L_o hyL]
      exact adj_i hκ (Or.inr (by rw [hxy']; ring))
  · -- inner rim edge
    have hb' : b = true := hb
    have hc' : c = true := hc
    subst hb' hc'
    have hiff : J (x + 1) ↔ J (y + 1) := by
      rcases hxy with hxy | hxy
      · have hxy' : y = x + κ := hxy
        constructor
        · intro h1
          have := (hJκ _ h1).1
          rwa [show x + 1 + κ = y + 1 by rw [hxy']; ring] at this
        · intro h1
          have := (hJκ _ h1).2
          rwa [show y + 1 - κ = x + 1 by rw [hxy']; ring] at this
      · have hxy' : x = y + κ := hxy
        constructor
        · intro h1
          have := (hJκ _ h1).2
          rwa [show x + 1 - κ = y + 1 by rw [hxy']; ring] at this
        · intro h1
          have := (hJκ _ h1).1
          rwa [show y + 1 + κ = x + 1 by rw [hxy']; ring] at this
    by_cases hL : J (x + 1)
    · rw [foldMap_L_i hL, foldMap_L_i (hiff.mp hL)]
      exact adj_i hκ hxy
    · rw [foldMap_R_i hL, foldMap_R_i (fun h1 => hL (hiff.mpr h1))]
      refine adj_i hκ ?_
      rcases hxy with hxy | hxy
      · have hxy' : y = x + κ := hxy
        exact Or.inl (by rw [hxy']; ring)
      · have hxy' : x = y + κ := hxy
        exact Or.inr (by rw [hxy']; ring)
  · -- spoke
    have hxy' : x = y := hxy
    subst hxy'
    have hbc' : b ≠ c := hbc
    by_cases hL : J (x + 1)
    · cases b <;> cases c
      · exact absurd rfl hbc'
      · rw [foldMap_L_o hL, foldMap_L_i hL]
        exact adj_i hκ (Or.inr rfl)
      · rw [foldMap_L_o hL, foldMap_L_i hL]
        exact adj_i hκ (Or.inl rfl)
      · exact absurd rfl hbc'
    · cases b <;> cases c
      · exact absurd rfl hbc'
      · rw [foldMap_R_o hL, foldMap_R_i hL]
        exact adj_i hκ (Or.inl (by ring))
      · rw [foldMap_R_o hL, foldMap_R_i hL]
        exact adj_i hκ (Or.inr (by ring))
      · exact absurd rfl hbc'

end Fold

section Claim1
variable {n : ℕ} [NeZero n] {κ : ZMod n}

/-- **Claim 1.** If `(∗)` holds (i.e. some closed walk of minimum odd length uses a spoke), every
endomorphism of `G(n, k)` is surjective. -/
theorem claim1 (h2 : (1 : ZMod n) + 1 ≠ 0) (hκ : κ ≠ 0) (hκ2 : κ + κ ≠ 0)
    {g₀ : ℕ} (hodd : Odd g₀) (hmin : ∀ ℓ, ℓ < g₀ → ¬ OddCW (GZ n κ) ℓ)
    {wq : ℕ → Bool × ZMod n} (hwq : IsCW (GZ n κ) g₀ wq) (hstar : Star n κ)
    (ψ : GZ n κ →g GZ n κ) : Function.Surjective ψ := by
  have h1 : (1 : ZMod n) ≠ 0 := fun h => h2 (by rw [h, add_zero])
  obtain ⟨ρ, hρ, hM⟩ := exists_min_retraction (GZ n κ)
  -- spokes stay inside the image
  have hsp : ∀ (b : Bool) (x : ZMod n), ρ (b, x) = (b, x) → ρ (!b, x) = (!b, x) := by
    intro b x hx
    have hadj : (GZ n κ).Adj (b, x) (ρ (!b, x)) := by
      have := ρ.map_adj (adj_spoke (κ := κ) b x)
      rwa [hx] at this
    cases b
    · simp only [Bool.not_false] at hadj ⊢
      rcases nbr_outer hadj with h | h | h
      · exact absurd (by rw [← h, hρ]) ((hstar x).1 ρ)
      · exact absurd (by rw [← h, hρ]) ((hstar x).2.1 ρ)
      · exact h
    · simp only [Bool.not_true] at hadj ⊢
      rcases nbr_inner hadj with h | h | h
      · exact absurd (by rw [← h, hρ]) ((hstar x).2.2.1 ρ).symm
      · exact absurd (by rw [← h, hρ]) ((hstar x).2.2.2 ρ).symm
      · exact h
  have hspO : ∀ x, ρ (false, x) = (false, x) → ρ (true, x) = (true, x) := fun x hx => by
    have := hsp false x hx
    simpa using this
  have hspI : ∀ x, ρ (true, x) = (true, x) → ρ (false, x) = (false, x) := fun x hx => by
    have := hsp true x hx
    simpa using this
  -- at least one rim neighbour stays
  have hrimO : ∀ x, ρ (false, x) = (false, x) →
      ρ (false, x + 1) = (false, x + 1) ∨ ρ (false, x - 1) = (false, x - 1) := by
    intro x hx
    have hadj : (GZ n κ).Adj (false, x) (ρ (false, x + 1)) := by
      have := ρ.map_adj (adj_o (κ := κ) (x := x) (y := x + 1) h1 (Or.inl rfl))
      rwa [hx] at this
    rcases nbr_outer hadj with h | h | h
    · exact Or.inl h
    · right
      have := hρ (false, x + 1)
      rwa [h] at this
    · exact absurd (by rw [h, hspO x hx]) ((hstar x).1 ρ)
  -- uniform degrees
  have huniO : ∀ a b, ρ (false, a) = (false, a) → ρ (false, a + 1) = (false, a + 1) →
      ρ (false, a - 1) = (false, a - 1) → ρ (false, b) = (false, b) →
      ρ (false, b + 1) = (false, b + 1) ∧ ρ (false, b - 1) = (false, b - 1) := by
    intro a b ha hap ham hb
    have hat := hspO a ha
    obtain ⟨ψ', hψ'⟩ : ∃ ψ' : GZ n κ →g GZ n κ, ∀ p, ψ' p = ρ (rotHom κ (b - a) p) :=
      ⟨ρ.comp (rotHom κ (b - a)), fun p => rfl⟩
    have hψa : ψ' (false, a) = (false, b) := by
      rw [hψ', rotHom_apply, show a + (b - a) = b by ring, hb]
    have fixψ : ∀ p, ρ (ψ' p) = ψ' p := fun p => by rw [hψ', hρ]
    have adjψ : ∀ p, (GZ n κ).Adj (false, a) p → (GZ n κ).Adj (false, b) (ψ' p) := by
      intro p hp
      have := ψ'.map_adj hp
      rwa [hψa] at this
    have n1 := nbr_outer (adjψ _ (adj_o (κ := κ) (x := a) (y := a + 1) h1 (Or.inl rfl)))
    have n2 := nbr_outer (adjψ _ (adj_o (κ := κ) (x := a) (y := a - 1) h1 (Or.inr (by ring))))
    have n3 := nbr_outer (adjψ _ (adj_oi (κ := κ) a))
    have d12 : ψ' (false, a + 1) ≠ ψ' (false, a - 1) := by
      intro h
      have h0 := hM ψ' _ _ hap ham h
      have h' : a + 1 = a - 1 := congrArg Prod.snd h0
      apply h2
      have e : (1 : ZMod n) + 1 = (a + 1) - (a - 1) := by ring
      rw [e, h', sub_self]
    have d13 : ψ' (false, a + 1) ≠ ψ' (true, a) := by
      intro h
      have h0 := hM ψ' _ _ hap hat h
      simp at h0
    have d23 : ψ' (false, a - 1) ≠ ψ' (true, a) := by
      intro h
      have h0 := hM ψ' _ _ ham hat h
      simp at h0
    obtain ⟨c1, c2, -⟩ := three_of_three n1 n2 n3 d12 d13 d23
    constructor
    · rcases c1 with c | c | c <;> rw [c] <;> exact fixψ _
    · rcases c2 with c | c | c <;> rw [c] <;> exact fixψ _
  have huniI : ∀ a b, ρ (true, a) = (true, a) → ρ (true, a + κ) = (true, a + κ) →
      ρ (true, a - κ) = (true, a - κ) → ρ (true, b) = (true, b) →
      ρ (true, b + κ) = (true, b + κ) ∧ ρ (true, b - κ) = (true, b - κ) := by
    intro a b ha hap ham hb
    have haf := hspI a ha
    obtain ⟨ψ', hψ'⟩ : ∃ ψ' : GZ n κ →g GZ n κ, ∀ p, ψ' p = ρ (rotHom κ (b - a) p) :=
      ⟨ρ.comp (rotHom κ (b - a)), fun p => rfl⟩
    have hψa : ψ' (true, a) = (true, b) := by
      rw [hψ', rotHom_apply, show a + (b - a) = b by ring, hb]
    have fixψ : ∀ p, ρ (ψ' p) = ψ' p := fun p => by rw [hψ', hρ]
    have adjψ : ∀ p, (GZ n κ).Adj (true, a) p → (GZ n κ).Adj (true, b) (ψ' p) := by
      intro p hp
      have := ψ'.map_adj hp
      rwa [hψa] at this
    have n1 := nbr_inner (adjψ _ (adj_i (κ := κ) (x := a) (y := a + κ) hκ (Or.inl rfl)))
    have n2 := nbr_inner (adjψ _ (adj_i (κ := κ) (x := a) (y := a - κ) hκ (Or.inr (by ring))))
    have n3 := nbr_inner (adjψ _ (adj_io (κ := κ) a))
    have d12 : ψ' (true, a + κ) ≠ ψ' (true, a - κ) := by
      intro h
      have h0 := hM ψ' _ _ hap ham h
      have h' : a + κ = a - κ := congrArg Prod.snd h0
      apply hκ2
      have e : κ + κ = (a + κ) - (a - κ) := by ring
      rw [e, h', sub_self]
    have d13 : ψ' (true, a + κ) ≠ ψ' (false, a) := by
      intro h
      have h0 := hM ψ' _ _ hap haf h
      simp at h0
    have d23 : ψ' (true, a - κ) ≠ ψ' (false, a) := by
      intro h
      have h0 := hM ψ' _ _ ham haf h
      simp at h0
    obtain ⟨c1, c2, -⟩ := three_of_three n1 n2 n3 d12 d13 d23
    constructor
    · rcases c1 with c | c | c <;> rw [c] <;> exact fixψ _
    · rcases c2 with c | c | c <;> rw [c] <;> exact fixψ _
  by_cases hO3 : ∃ a, ρ (false, a) = (false, a) ∧ ρ (false, a + 1) = (false, a + 1) ∧
      ρ (false, a - 1) = (false, a - 1)
  · -- all outer vertices are fixed, hence `ρ = id` and every endomorphism is injective
    obtain ⟨a, ha, hap, ham⟩ := hO3
    have hall : ∀ j : ℕ, ρ (false, a + (j : ZMod n)) = (false, a + (j : ZMod n)) := by
      intro j
      induction j with
      | zero => simpa using ha
      | succ j ih =>
        have := (huniO a _ ha hap ham ih).1
        rwa [show a + (j : ZMod n) + 1 = a + ((j + 1 : ℕ) : ZMod n) by push_cast; ring] at this
    have hallO : ∀ x : ZMod n, ρ (false, x) = (false, x) := by
      intro x
      have := hall (x - a).val
      rwa [ZMod.natCast_zmod_val, show a + (x - a) = x by ring] at this
    have hid : ∀ p, ρ p = p := by
      rintro ⟨b, x⟩
      cases b
      · exact hallO x
      · exact hspO x (hallO x)
    have hinj : Function.Injective ψ := fun p q hpq => hM ψ p q (hid p) (hid q) hpq
    exact Finite.injective_iff_surjective.mp hinj
  · exfalso
    have hO3 : ∀ a, ρ (false, a) = (false, a) → ρ (false, a + 1) = (false, a + 1) →
        ρ (false, a - 1) ≠ (false, a - 1) := fun a h1' h2' h3' => hO3 ⟨a, h1', h2', h3'⟩
    by_cases hI3 : ∃ a, ρ (true, a) = (true, a) ∧ ρ (true, a + κ) = (true, a + κ) ∧
        ρ (true, a - κ) = (true, a - κ)
    · -- outer degree 2, inner degree 3: fold onto an inner rim
      obtain ⟨a₀, ha₀, hap, ham⟩ := hI3
      obtain ⟨J, hJ⟩ : ∃ J : ZMod n → Prop, ∀ x, J x ↔ ρ (false, x) = (false, x) :=
        ⟨fun x => ρ (false, x) = (false, x), fun x => Iff.rfl⟩
      have hJκ : ∀ x, J x → J (x + κ) ∧ J (x - κ) := by
        intro x hx
        have hxi := hspO x ((hJ x).mp hx)
        have := huniI a₀ x ha₀ hap ham hxi
        exact ⟨(hJ _).mpr (hspI _ this.1), (hJ _).mpr (hspI _ this.2)⟩
      have hE1 : ∀ x, J x → J (x + 1) → ¬ J (x - 1) := fun x hx hx1 hx2 =>
        hO3 x ((hJ x).mp hx) ((hJ _).mp hx1) ((hJ _).mp hx2)
      have hJX : ∀ p, ρ p = p → J p.2 := by
        rintro ⟨b, x⟩ hp
        cases b
        · exact (hJ x).mpr hp
        · exact (hJ x).mpr (hspI x hp)
      obtain ⟨Θ, hΘ⟩ : ∃ Θ : GZ n κ →g GZ n κ, ∀ p, Θ p = foldMap κ J (ρ p) :=
        ⟨⟨fun p => foldMap κ J (ρ p), fun {p q} h =>
          foldMap_adj hκ hJκ hE1 (hJX _ (hρ p)) (hJX _ (hρ q)) (ρ.map_adj h)⟩, fun p => rfl⟩
      -- a "left" index
      obtain ⟨a, ha, ha1⟩ : ∃ a, J a ∧ J (a + 1) := by
        have hJa₀ : J a₀ := (hJ a₀).mpr (hspI a₀ ha₀)
        rcases hrimO a₀ ((hJ a₀).mp hJa₀) with h | h
        · exact ⟨a₀, hJa₀, (hJ _).mpr h⟩
        · refine ⟨a₀ - 1, (hJ _).mpr h, ?_⟩
          rw [sub_add_cancel]; exact hJa₀
      have hfa : ρ (false, a) = (false, a) := (hJ a).mp ha
      have hJak : J (a + κ) := (hJκ a ha).1
      have hfak : ρ (true, a + κ) = (true, a + κ) := hspO _ ((hJ _).mp hJak)
      have hJak1 : J (a + κ + 1) := by
        have := (hJκ _ ha1).1
        rwa [show a + 1 + κ = a + κ + 1 by ring] at this
      have heq : Θ (false, a) = Θ (true, a + κ) := by
        rw [hΘ, hΘ, hfa, hfak, foldMap_L_o ha1, foldMap_L_i hJak1]
      have h0 := hM Θ _ _ hfa hfak heq
      simp at h0
    · -- outer degree 2, inner degree 2: spoke / rim steps alternate along a non-backtracking walk
      have hI3 : ∀ a, ρ (true, a) = (true, a) → ρ (true, a + κ) = (true, a + κ) →
          ρ (true, a - κ) ≠ (true, a - κ) := fun a h1' h2' h3' => hI3 ⟨a, h1', h2', h3'⟩
      obtain ⟨w', hw', hfix⟩ : ∃ w', IsCW (GZ n κ) g₀ w' ∧ ∀ i, ρ (w' i) = w' i :=
        ⟨_, hwq.map ρ, fun i => hρ _⟩
      have hnb : ∀ i, w' i ≠ w' (i + 1 + 1) := fun i => nobt hodd hmin hw' i
      have halt : ∀ i, ((w' (i + 1)).1 = (w' (i + 1 + 1)).1) ↔
          ¬ ((w' i).1 = (w' (i + 1)).1) := by
        intro i
        have hp := (hw'.1 i).symm
        have hq := hw'.1 (i + 1)
        have hfy := hfix (i + 1)
        have hfp := hfix i
        have hfq := hfix (i + 1 + 1)
        rcases hy : w' (i + 1) with ⟨b, x⟩
        rw [hy] at hp hq hfy
        cases b
        · rcases nbr_outer hp with hpe | hpe | hpe <;> rcases nbr_outer hq with hqe | hqe | hqe
          · exact absurd (hpe.trans hqe.symm) (hnb i)
          · rw [hpe] at hfp; rw [hqe] at hfq
            exact absurd hfq (hO3 x hfy hfp)
          · rw [hpe, hqe]; simp
          · rw [hpe] at hfp; rw [hqe] at hfq
            exact absurd hfp (hO3 x hfy hfq)
          · exact absurd (hpe.trans hqe.symm) (hnb i)
          · rw [hpe, hqe]; simp
          · rw [hpe, hqe]; simp
          · rw [hpe, hqe]; simp
          · exact absurd (hpe.trans hqe.symm) (hnb i)
        · rcases nbr_inner hp with hpe | hpe | hpe <;> rcases nbr_inner hq with hqe | hqe | hqe
          · exact absurd (hpe.trans hqe.symm) (hnb i)
          · rw [hpe] at hfp; rw [hqe] at hfq
            exact absurd hfq (hI3 x hfy hfp)
          · rw [hpe, hqe]; simp
          · rw [hpe] at hfp; rw [hqe] at hfq
            exact absurd hfp (hI3 x hfy hfq)
          · exact absurd (hpe.trans hqe.symm) (hnb i)
          · rw [hpe, hqe]; simp
          · rw [hpe, hqe]; simp
          · rw [hpe, hqe]; simp
          · exact absurd (hpe.trans hqe.symm) (hnb i)
      have hpar : ∀ j, ((w' j).1 = (w' (j + 1)).1) ↔
          (((w' 0).1 = (w' (0 + 1)).1) ↔ Even j) := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [halt j, ih, Nat.even_add_one]
          tauto
      have e0 : w' g₀ = w' 0 := by
        have := hw'.2 0
        rwa [Nat.zero_add] at this
      have e1 : w' (g₀ + 1) = w' (0 + 1) := by
        have := hw'.2 (0 + 1)
        rwa [Nat.add_comm (0 + 1) g₀] at this
      have hfin := hpar g₀
      rw [e0, e1] at hfin
      have hne : ¬ Even g₀ := Nat.not_even_iff_odd.mpr hodd
      tauto

end Claim1

/-! ## 6. Claim 2: no spoke on minimum odd closed walks gives the arithmetic normal form -/

/-- A closed walk from a cyclic list of vertices `f 0, …, f (L - 1)`. -/
theorem cw_of_cycle {V : Type} {G : SimpleGraph V} {L : ℕ} (hL : 0 < L) (f : ℕ → V)
    (hstep : ∀ r, r + 1 < L → G.Adj (f r) (f (r + 1))) (hwrap : G.Adj (f (L - 1)) (f 0)) :
    IsCW G L (fun i => f (i % L)) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · show G.Adj (f (i % L)) (f ((i + 1) % L))
    rcases succ_mod_cases i L hL with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; exact hstep _ h1
    · rw [h2]
      have e : i % L = L - 1 := by omega
      rw [e]; exact hwrap
  · show f ((i + L) % L) = f (i % L)
    rw [Nat.add_mod_right]

theorem sum_pm (e : ℕ → ℤ) (he : ∀ i, e i = 1 ∨ e i = -1) (j : ℕ) :
    (∑ i ∈ Finset.range j, e i) % 2 = (j : ℤ) % 2 ∧
      (∑ i ∈ Finset.range j, e i).natAbs ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.sum_range_succ]
    rcases he j with h | h <;> rw [h] <;> constructor <;> omega

theorem walk_tele {n : ℕ} {c : ZMod n} {w : ℕ → Bool × ZMod n} (e : ℕ → ℤ)
    (hstep : ∀ i, (w (i + 1)).2 = (w i).2 + (e i : ZMod n) * c) (j : ℕ) :
    (w j).2 = (w 0).2 + ((∑ i ∈ Finset.range j, e i : ℤ) : ZMod n) * c := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [hstep j, ih, Finset.sum_range_succ]
    push_cast
    ring

theorem dvd_of_mul_gcd {n k A : ℕ} (hn : 0 < n) (h : n ∣ A * k) : n / Nat.gcd n k ∣ A := by
  have hd : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k hn
  have hcop : Nat.Coprime (n / Nat.gcd n k) (k / Nat.gcd n k) := Nat.coprime_div_gcd_div_gcd hd
  have hn' : n / Nat.gcd n k * Nat.gcd n k = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n k)
  have hk' : k / Nat.gcd n k * Nat.gcd n k = k := Nat.div_mul_cancel (Nat.gcd_dvd_right n k)
  have h2 : n / Nat.gcd n k * Nat.gcd n k ∣ A * (k / Nat.gcd n k) * Nat.gcd n k := by
    rw [hn', mul_assoc, hk']; exact h
  exact hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_right hd h2)

theorem div_gcd_mul_cast_eq_zero (n k : ℕ) :
    ((n / Nat.gcd n k : ℕ) : ZMod n) * (k : ZMod n) = 0 := by
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  obtain ⟨c, hc⟩ := Nat.gcd_dvd_right n k
  refine ⟨c, ?_⟩
  calc n / Nat.gcd n k * k = n / Nat.gcd n k * (Nat.gcd n k * c) := by rw [← hc]
    _ = n / Nat.gcd n k * Nat.gcd n k * c := by ring
    _ = n * c := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left n k)]

/-- A spoke-free closed walk of odd length lives on a rim, hence is at least as long as an inner rim,
which is then odd. -/
theorem spokefree_bound {n k : ℕ} [NeZero n] {ℓ : ℕ} (hℓ : Odd ℓ) {w : ℕ → Bool × ZMod n}
    (hw : IsCW (GZ n (k : ZMod n)) ℓ w) (hsf : ∀ i, (w i).1 = (w (i + 1)).1) :
    Odd (n / Nat.gcd n k) ∧ n / Nat.gcd n k ≤ ℓ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hconst : ∀ i, (w i).1 = (w 0).1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [← hsf i, ih]
  have hstepex : ∀ i, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      (w (i + 1)).2 = (w i).2 + (e : ZMod n) * (if (w 0).1 = true then (k : ZMod n) else 1) := by
    intro i
    have hadj := hw.1 i
    rw [gz_adj] at hadj
    have hi := hconst i
    rcases hadj.2 with ⟨h1, -, h3⟩ | ⟨h1, -, h3⟩ | ⟨h1, -⟩
    · have h0 : (w 0).1 = false := by rw [← hi]; exact h1
      rcases h3 with h3 | h3
      · exact ⟨1, Or.inl rfl, by
          rw [h0, if_neg Bool.false_ne_true, Int.cast_one, mul_one]; exact h3⟩
      · exact ⟨-1, Or.inr rfl, by
          rw [h0, if_neg Bool.false_ne_true, mul_one, Int.cast_neg, Int.cast_one, h3]; ring⟩
    · have h0 : (w 0).1 = true := by rw [← hi]; exact h1
      rcases h3 with h3 | h3
      · exact ⟨1, Or.inl rfl, by
          rw [h0, if_pos rfl, Int.cast_one, one_mul]; exact h3⟩
      · exact ⟨-1, Or.inr rfl, by
          rw [h0, if_pos rfl, Int.cast_neg, Int.cast_one, h3]; ring⟩
    · exact absurd (hsf i) h1
  choose e he hstep using hstepex
  have htele := walk_tele e hstep ℓ
  have hper : w ℓ = w 0 := by
    have := hw.2 0
    rwa [Nat.zero_add] at this
  rw [hper] at htele
  obtain ⟨hpar, hbd⟩ := sum_pm e he ℓ
  generalize (∑ i ∈ Finset.range ℓ, e i) = S at htele hpar hbd
  have hzero : (S : ZMod n) * (if (w 0).1 = true then (k : ZMod n) else 1) = 0 := by
    have h0 : (w 0).2 + 0 =
        (w 0).2 + (S : ZMod n) * (if (w 0).1 = true then (k : ZMod n) else 1) := by
      rw [add_zero]; exact htele
    exact (add_left_cancel h0).symm
  have hSodd : S.natAbs % 2 = 1 := by
    have := Nat.odd_iff.mp hℓ
    omega
  have hSpos : 0 < S.natAbs := by omega
  have hmdvd : n / Nat.gcd n k ∣ S.natAbs := by
    by_cases hb : (w 0).1 = true
    · rw [if_pos hb] at hzero
      have h1 : ((S * (k : ℤ) : ℤ) : ZMod n) = 0 := by push_cast; exact hzero
      have h2 : (n : ℤ) ∣ S * (k : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp h1
      have h3 : n ∣ S.natAbs * k := by
        have := Int.natAbs_dvd_natAbs.mpr h2
        rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
      exact dvd_of_mul_gcd hn h3
    · rw [if_neg hb, mul_one] at hzero
      have h2 : (n : ℤ) ∣ S := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hzero
      have h3 : n ∣ S.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr h2
        rwa [Int.natAbs_natCast] at this
      exact (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n k)).trans h3
  exact ⟨Odd.of_dvd_nat (Nat.odd_iff.mpr hSodd) hmdvd, (Nat.le_of_dvd hSpos hmdvd).trans hbd⟩

theorem inner_rim_cw {n k : ℕ} (hκ : (k : ZMod n) ≠ 0) :
    IsCW (GZ n (k : ZMod n)) (n / Nat.gcd n k)
      (fun i => (true, (i : ZMod n) * (k : ZMod n))) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · exact adj_i hκ (Or.inl (by push_cast; ring))
  · show ((true, ((i + n / Nat.gcd n k : ℕ) : ZMod n) * (k : ZMod n)) : Bool × ZMod n) =
      (true, (i : ZMod n) * (k : ZMod n))
    rw [Nat.cast_add, add_mul, div_gcd_mul_cast_eq_zero, add_zero]

theorem exists_a {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hkn : k < n) :
    ∃ a, 0 < a ∧ a < n / Nat.gcd n k ∧ (a * k) % n = Nat.gcd n k % n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hd : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_left k hn
  have hdk : Nat.gcd n k ≤ k := Nat.le_of_dvd hk0 (Nat.gcd_dvd_right n k)
  have hm : 0 < n / Nat.gcd n k :=
    Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n k)) hd
  have hbez : ((Nat.gcd n k : ℕ) : ZMod n) = (k : ZMod n) * ((Nat.gcdB n k : ℤ) : ZMod n) := by
    have h := congrArg (Int.cast : ℤ → ZMod n) (Nat.gcd_eq_gcd_ab n k)
    push_cast at h
    rw [ZMod.natCast_self, zero_mul, zero_add] at h
    exact h
  obtain ⟨a₁, ha₁c⟩ : ∃ a₁ : ℕ, ((a₁ : ℕ) : ZMod n) = ((Nat.gcdB n k : ℤ) : ZMod n) :=
    ⟨_, ZMod.natCast_zmod_val _⟩
  have hcast : (((a₁ % (n / Nat.gcd n k)) * k : ℕ) : ZMod n) = ((Nat.gcd n k : ℕ) : ZMod n) := by
    have hsplit : (a₁ : ZMod n) = ((n / Nat.gcd n k : ℕ) : ZMod n) *
        ((a₁ / (n / Nat.gcd n k) : ℕ) : ZMod n) + ((a₁ % (n / Nat.gcd n k) : ℕ) : ZMod n) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod]
    have hz := div_gcd_mul_cast_eq_zero n k
    rw [hbez, ← ha₁c, Nat.cast_mul, hsplit]
    linear_combination (-(((a₁ / (n / Nat.gcd n k) : ℕ) : ZMod n))) * hz
  refine ⟨a₁ % (n / Nat.gcd n k), ?_, Nat.mod_lt _ hm,
    (ZMod.natCast_eq_natCast_iff' _ _ n).mp hcast⟩
  rcases Nat.eq_zero_or_pos (a₁ % (n / Nat.gcd n k)) with h0 | hpos
  · exfalso
    rw [h0, Nat.zero_mul, Nat.cast_zero] at hcast
    have h1 := (ZMod.natCast_eq_zero_iff _ n).mp hcast.symm
    have h2 := Nat.le_of_dvd hd h1
    omega
  · exact hpos

/-- The closed walk `v_0, v_k, …, v_{ak} = v_d, u_d, u_{d-1}, …, u_0` of length `a + d + 2`. -/
theorem walk1 {n : ℕ} {κ : ZMod n} (h1 : (1 : ZMod n) ≠ 0) (hκ : κ ≠ 0) {a d : ℕ}
    (ha : (a : ZMod n) * κ = (d : ZMod n)) :
    ∃ w, IsCW (GZ n κ) (a + d + 2) w ∧ ∃ i, (w i).1 ≠ (w (i + 1)).1 := by
  refine ⟨_, cw_of_cycle (L := a + d + 2) (by omega) (fun r =>
    if r ≤ a then (true, (r : ZMod n) * κ) else (false, ((a + d + 1 - r : ℕ) : ZMod n))) ?_ ?_,
    a, ?_⟩
  · intro r hr
    show (GZ n κ).Adj
      (if r ≤ a then (true, (r : ZMod n) * κ) else (false, ((a + d + 1 - r : ℕ) : ZMod n)))
      (if r + 1 ≤ a then (true, ((r + 1 : ℕ) : ZMod n) * κ)
        else (false, ((a + d + 1 - (r + 1) : ℕ) : ZMod n)))
    split_ifs with c1 c2 c3
    · exact adj_i hκ (Or.inl (by push_cast; ring))
    · have e : r = a := by omega
      rw [e, ha, show a + d + 1 - (a + 1) = d by omega]
      exact adj_io _
    · omega
    · refine adj_o h1 (Or.inr ?_)
      have e : a + d + 1 - r = (a + d + 1 - (r + 1)) + 1 := by omega
      rw [e, Nat.cast_add, Nat.cast_one]
  · show (GZ n κ).Adj
      (if a + d + 2 - 1 ≤ a then (true, ((a + d + 2 - 1 : ℕ) : ZMod n) * κ)
        else (false, ((a + d + 1 - (a + d + 2 - 1) : ℕ) : ZMod n)))
      (if 0 ≤ a then (true, ((0 : ℕ) : ZMod n) * κ) else (false, ((a + d + 1 - 0 : ℕ) : ZMod n)))
    rw [if_neg (by omega : ¬ a + d + 2 - 1 ≤ a), if_pos (Nat.zero_le a),
      show a + d + 1 - (a + d + 2 - 1) = 0 by omega, Nat.cast_zero, zero_mul]
    exact adj_oi _
  · show (if a % (a + d + 2) ≤ a then (true, ((a % (a + d + 2) : ℕ) : ZMod n) * κ)
        else (false, ((a + d + 1 - a % (a + d + 2) : ℕ) : ZMod n))).1 ≠
      (if (a + 1) % (a + d + 2) ≤ a then (true, (((a + 1) % (a + d + 2) : ℕ) : ZMod n) * κ)
        else (false, ((a + d + 1 - (a + 1) % (a + d + 2) : ℕ) : ZMod n))).1
    rw [Nat.mod_eq_of_lt (by omega : a < a + d + 2),
      Nat.mod_eq_of_lt (by omega : a + 1 < a + d + 2), if_pos le_rfl,
      if_neg (by omega : ¬ a + 1 ≤ a)]
    simp

/-- The closed walk `v_d = v_{ak}, …, v_{mk} = v_0, u_0, u_1, …, u_d` of length `m - a + d + 2`. -/
theorem walk2 {n : ℕ} {κ : ZMod n} (h1 : (1 : ZMod n) ≠ 0) (hκ : κ ≠ 0) {a d m : ℕ}
    (ham : a ≤ m) (ha : (a : ZMod n) * κ = (d : ZMod n)) (hm : (m : ZMod n) * κ = 0) :
    ∃ w, IsCW (GZ n κ) (m - a + d + 2) w ∧ ∃ i, (w i).1 ≠ (w (i + 1)).1 := by
  refine ⟨_, cw_of_cycle (L := m - a + d + 2) (by omega) (fun r =>
    if r ≤ m - a then (true, ((a + r : ℕ) : ZMod n) * κ)
      else (false, ((r - (m - a) - 1 : ℕ) : ZMod n))) ?_ ?_, m - a, ?_⟩
  · intro r hr
    show (GZ n κ).Adj
      (if r ≤ m - a then (true, ((a + r : ℕ) : ZMod n) * κ)
        else (false, ((r - (m - a) - 1 : ℕ) : ZMod n)))
      (if r + 1 ≤ m - a then (true, ((a + (r + 1) : ℕ) : ZMod n) * κ)
        else (false, ((r + 1 - (m - a) - 1 : ℕ) : ZMod n)))
    split_ifs with c1 c2 c3
    · exact adj_i hκ (Or.inl (by push_cast; ring))
    · have e : a + r = m := by omega
      rw [e, hm, show r + 1 - (m - a) - 1 = 0 by omega, Nat.cast_zero]
      exact adj_io _
    · omega
    · refine adj_o h1 (Or.inl ?_)
      have e : r + 1 - (m - a) - 1 = (r - (m - a) - 1) + 1 := by omega
      rw [e, Nat.cast_add, Nat.cast_one]
  · show (GZ n κ).Adj
      (if m - a + d + 2 - 1 ≤ m - a then (true, ((a + (m - a + d + 2 - 1) : ℕ) : ZMod n) * κ)
        else (false, ((m - a + d + 2 - 1 - (m - a) - 1 : ℕ) : ZMod n)))
      (if 0 ≤ m - a then (true, ((a + 0 : ℕ) : ZMod n) * κ)
        else (false, ((0 - (m - a) - 1 : ℕ) : ZMod n)))
    rw [if_neg (by omega : ¬ m - a + d + 2 - 1 ≤ m - a), if_pos (Nat.zero_le _),
      show m - a + d + 2 - 1 - (m - a) - 1 = d by omega, Nat.add_zero, ha]
    exact adj_oi _
  · show (if (m - a) % (m - a + d + 2) ≤ m - a
        then (true, ((a + (m - a) % (m - a + d + 2) : ℕ) : ZMod n) * κ)
        else (false, (((m - a) % (m - a + d + 2) - (m - a) - 1 : ℕ) : ZMod n))).1 ≠
      (if (m - a + 1) % (m - a + d + 2) ≤ m - a
        then (true, ((a + (m - a + 1) % (m - a + d + 2) : ℕ) : ZMod n) * κ)
        else (false, (((m - a + 1) % (m - a + d + 2) - (m - a) - 1 : ℕ) : ZMod n))).1
    rw [Nat.mod_eq_of_lt (by omega : m - a < m - a + d + 2),
      Nat.mod_eq_of_lt (by omega : m - a + 1 < m - a + d + 2), if_pos le_rfl,
      if_neg (by omega : ¬ m - a + 1 ≤ m - a)]
    simp

/-- **Claim 2.** If no closed walk of minimum odd length uses a spoke, then `g = n / gcd(n, k)` is odd
and the solution `a` of `a k ≡ d (mod n)` satisfies the two inequalities. -/
theorem claim2 {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hkn : 2 * k < n) {g₀ : ℕ} (hodd : Odd g₀)
    (hmin : ∀ ℓ, ℓ < g₀ → ¬ OddCW (GZ n (k : ZMod n)) ℓ)
    {wq : ℕ → Bool × ZMod n} (hwq : IsCW (GZ n (k : ZMod n)) g₀ wq)
    (hns : ∀ w, IsCW (GZ n (k : ZMod n)) g₀ w → ∀ i, (w i).1 = (w (i + 1)).1) :
    Odd (n / Nat.gcd n k) ∧ ∃ a, 0 < a ∧ a < n / Nat.gcd n k ∧
      (a * k) % n = Nat.gcd n k % n ∧
      ((Even (a + Nat.gcd n k) ∧ a ≤ Nat.gcd n k) ∨
       (Odd (a + Nat.gcd n k) ∧ n / Nat.gcd n k ≤ a + Nat.gcd n k)) := by
  have hκ : (k : ZMod n) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt hk0 (by omega) ((ZMod.natCast_eq_zero_iff k n).mp h)
  have h1 : (1 : ZMod n) ≠ 0 := by
    intro h
    have h' : ((1 : ℕ) : ZMod n) = 0 := by rw [Nat.cast_one]; exact h
    have := Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 n).mp h')
    omega
  obtain ⟨hmodd, hmle⟩ := spokefree_bound hodd hwq (hns _ hwq)
  have hgm : n / Nat.gcd n k = g₀ := by
    refine le_antisymm hmle ?_
    by_contra hlt
    exact hmin _ (not_le.mp hlt) ⟨hmodd, _, inner_rim_cw hκ⟩
  obtain ⟨a, ha0, ham, hak⟩ := exists_a hk0 (by omega : k < n)
  refine ⟨hmodd, a, ha0, ham, hak, ?_⟩
  have haZ : (a : ZMod n) * (k : ZMod n) = ((Nat.gcd n k : ℕ) : ZMod n) := by
    have := (ZMod.natCast_eq_natCast_iff' (a * k) (Nat.gcd n k) n).mpr hak
    rwa [Nat.cast_mul] at this
  have hmZ := div_gcd_mul_cast_eq_zero n k
  have hm2 : (n / Nat.gcd n k) % 2 = 1 := Nat.odd_iff.mp hmodd
  rw [hgm] at ham hmZ hm2 ⊢
  generalize Nat.gcd n k = d at haZ ⊢
  rcases Nat.even_or_odd (a + d) with he | ho
  · left
    refine ⟨he, ?_⟩
    have he2 : (a + d) % 2 = 0 := Nat.even_iff.mp he
    by_contra hlt
    obtain ⟨w, hw, i, hi⟩ := walk2 h1 hκ (le_of_lt ham) haZ hmZ
    rcases Nat.lt_or_ge (g₀ - a + d + 2) g₀ with hlt' | hge
    · exact hmin _ hlt' ⟨Nat.odd_iff.mpr (by omega), w, hw⟩
    · have hEq : g₀ - a + d + 2 = g₀ := by omega
      rw [hEq] at hw
      exact hi (hns w hw i)
  · right
    refine ⟨ho, ?_⟩
    have ho2 : (a + d) % 2 = 1 := Nat.odd_iff.mp ho
    by_contra hlt
    obtain ⟨w, hw, i, hi⟩ := walk1 h1 hκ haZ
    rcases Nat.lt_or_ge (a + d + 2) g₀ with hlt' | hge
    · exact hmin _ hlt' ⟨Nat.odd_iff.mpr (by omega), w, hw⟩
    · have hEq : a + d + 2 = g₀ := by omega
      rw [hEq] at hw
      exact hi (hns w hw i)

/-! ## 7. Transfer between `genPetersen n k` and the `ZMod` model, and the final statement -/

/-- `(b, i) ↦ (b, i mod n)`. -/
def toZ (n : ℕ) (p : GPVert n) : Bool × ZMod n := (p.1, ((p.2.val : ℕ) : ZMod n))

/-- Inverse of `toZ`. -/
def ofZ (n : ℕ) [NeZero n] (p : Bool × ZMod n) : GPVert n := (p.1, ⟨p.2.val, ZMod.val_lt p.2⟩)

section Transfer
variable {n k : ℕ} [NeZero n]

theorem toZ_ofZ (p : Bool × ZMod n) : toZ n (ofZ n p) = p := by
  obtain ⟨b, z⟩ := p
  show ((b, ((z.val : ℕ) : ZMod n)) : Bool × ZMod n) = (b, z)
  rw [ZMod.natCast_zmod_val]

theorem ofZ_toZ (p : GPVert n) : ofZ n (toZ n p) = p := by
  obtain ⟨b, i⟩ := p
  refine Prod.ext rfl (Fin.ext ?_)
  show ((i.val : ℕ) : ZMod n).val = i.val
  exact ZMod.val_natCast_of_lt i.isLt

omit [NeZero n] in
theorem step_iff (i j : Fin n) (c : ℕ) :
    (i.val + c) % n = j.val ↔
      ((j.val : ℕ) : ZMod n) = ((i.val : ℕ) : ZMod n) + (c : ZMod n) := by
  constructor
  · intro h
    rw [← h, ZMod.natCast_mod, Nat.cast_add]
  · intro h
    rw [← Nat.cast_add] at h
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ n).mp h
    rw [Nat.mod_eq_of_lt j.isLt] at h'
    exact h'.symm

omit [NeZero n] in
theorem cast_val_inj (i j : Fin n) :
    ((i.val : ℕ) : ZMod n) = ((j.val : ℕ) : ZMod n) ↔ i = j := by
  constructor
  · intro h
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ n).mp h
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at h'
    exact Fin.ext h'
  · intro h
    rw [h]

theorem adj_toZ_iff (p q : GPVert n) :
    (GZ n (k : ZMod n)).Adj (toZ n p) (toZ n q) ↔ (genPetersen n k).Adj p q := by
  obtain ⟨bp, ip⟩ := p
  obtain ⟨bq, iq⟩ := q
  have hne : toZ n (bp, ip) ≠ toZ n (bq, iq) ↔ ((bp, ip) : GPVert n) ≠ (bq, iq) := by
    refine not_congr ⟨fun h => ?_, fun h => by rw [h]⟩
    have h' := congrArg (ofZ n) h
    rwa [ofZ_toZ, ofZ_toZ] at h'
  rw [gz_adj, hne]
  cases bp <;> cases bq
  · have hG : (genPetersen n k).Adj (false, ip) (false, iq) ↔
        ((false, ip) : GPVert n) ≠ (false, iq) ∧
          ((ip.val + 1) % n = iq.val ∨ (iq.val + 1) % n = ip.val) := Iff.rfl
    rw [hG, step_iff, step_iff]
    simp [toZ]
  · have hG : (genPetersen n k).Adj (false, ip) (true, iq) ↔
        ((false, ip) : GPVert n) ≠ (true, iq) ∧ ip = iq := Iff.rfl
    rw [hG]
    simp [toZ, cast_val_inj]
  · have hG : (genPetersen n k).Adj (true, ip) (false, iq) ↔
        ((true, ip) : GPVert n) ≠ (false, iq) ∧ ip = iq := Iff.rfl
    rw [hG]
    simp [toZ, cast_val_inj]
  · have hG : (genPetersen n k).Adj (true, ip) (true, iq) ↔
        ((true, ip) : GPVert n) ≠ (true, iq) ∧
          ((ip.val + k) % n = iq.val ∨ (iq.val + k) % n = ip.val) := Iff.rfl
    rw [hG, step_iff, step_iff]
    simp [toZ]

end Transfer

/-- **Core reduction (modules `M2 + M3 + M4`).** If a non-bipartite `G(n, k)` has a non-surjective
endomorphism, then `g = n / gcd(n, k)` is odd and there is `0 < a < g` with `a k ≡ d (mod n)`
(`d = gcd(n, k)`) such that `a + d` is even and `a ≤ d`, or `a + d` is odd and `g ≤ a + d`. -/
theorem core_reduction_exists {n k : ℕ} (hk0 : 0 < k) (hkn : 2 * k < n)
    (hnb : ¬ (Even n ∧ Odd k))
    (hφ : ∃ φ : genPetersen n k →g genPetersen n k, Set.range φ ≠ Set.univ) :
    Odd (n / Nat.gcd n k) ∧ ∃ a, 0 < a ∧ a < n / Nat.gcd n k ∧
      (a * k) % n = Nat.gcd n k % n ∧
      ((Even (a + Nat.gcd n k) ∧ a ≤ Nat.gcd n k) ∨
       (Odd (a + Nat.gcd n k) ∧ n / Nat.gcd n k ≤ a + Nat.gcd n k)) := by
  have hNZ : NeZero n := ⟨by omega⟩
  obtain ⟨φ, hφ⟩ := hφ
  have hκ : (k : ZMod n) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt hk0 (by omega) ((ZMod.natCast_eq_zero_iff k n).mp h)
  have hκ2 : (k : ZMod n) + (k : ZMod n) ≠ 0 := by
    intro h
    have h' : ((2 * k : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, two_mul]; exact h
    have h'' := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ n).mp h')
    omega
  have h2 : (1 : ZMod n) + 1 ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod n) = 0 := by
      rw [Nat.cast_ofNat, ← one_add_one_eq_two]; exact h
    have h'' := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ n).mp h')
    omega
  have h1 : (1 : ZMod n) ≠ 0 := fun h => h2 (by rw [h, add_zero])
  -- an odd closed walk exists because `G(n, k)` is not bipartite
  have hex : ∃ ℓ, OddCW (GZ n (k : ZMod n)) ℓ := by
    by_cases hno : Odd n
    · refine ⟨n, hno, _, cw_of_cycle (L := n) (by omega) (fun r => (false, (r : ZMod n))) ?_ ?_⟩
      · intro r _
        exact adj_o h1 (Or.inl (by push_cast; ring))
      · refine adj_o h1 (Or.inl ?_)
        show ((0 : ℕ) : ZMod n) = ((n - 1 : ℕ) : ZMod n) + 1
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega), ZMod.natCast_self, Nat.cast_zero]
    · have hke : Even k := by
        rcases Nat.even_or_odd k with h | h
        · exact h
        · exact absurd ⟨Nat.not_odd_iff_even.mp hno, h⟩ hnb
      refine ⟨k + 3, hke.add_odd ⟨1, rfl⟩, _, cw_of_cycle (L := k + 3) (by omega) (fun r =>
        if r ≤ k then (false, (r : ZMod n))
          else if r = k + 1 then (true, (k : ZMod n)) else (true, 0)) ?_ ?_⟩
      · intro r hr
        show (GZ n (k : ZMod n)).Adj
          (if r ≤ k then (false, (r : ZMod n))
            else if r = k + 1 then (true, (k : ZMod n)) else (true, 0))
          (if r + 1 ≤ k then (false, ((r + 1 : ℕ) : ZMod n))
            else if r + 1 = k + 1 then (true, (k : ZMod n)) else (true, 0))
        rcases Nat.lt_trichotomy r k with h | h | h
        · rw [if_pos (by omega : r ≤ k), if_pos (by omega : r + 1 ≤ k)]
          exact adj_o h1 (Or.inl (by push_cast; ring))
        · rw [if_pos (by omega : r ≤ k), if_neg (by omega : ¬ r + 1 ≤ k),
            if_pos (by omega : r + 1 = k + 1), h]
          exact adj_oi _
        · have e : r = k + 1 := by omega
          rw [if_neg (by omega : ¬ r ≤ k), if_pos e, if_neg (by omega : ¬ r + 1 ≤ k),
            if_neg (by omega : ¬ r + 1 = k + 1)]
          exact adj_i hκ (Or.inr (by ring))
      · show (GZ n (k : ZMod n)).Adj
          (if k + 3 - 1 ≤ k then (false, ((k + 3 - 1 : ℕ) : ZMod n))
            else if k + 3 - 1 = k + 1 then (true, (k : ZMod n)) else (true, 0))
          (if 0 ≤ k then (false, ((0 : ℕ) : ZMod n))
            else if 0 = k + 1 then (true, (k : ZMod n)) else (true, 0))
        rw [if_neg (by omega : ¬ k + 3 - 1 ≤ k), if_neg (by omega : ¬ k + 3 - 1 = k + 1),
          if_pos (Nat.zero_le k), Nat.cast_zero]
        exact adj_io _
  classical
  have hspec := Nat.find_spec hex
  have hminF : ∀ ℓ, ℓ < Nat.find hex → ¬ OddCW (GZ n (k : ZMod n)) ℓ :=
    fun ℓ hℓ => Nat.find_min hex hℓ
  generalize Nat.find hex = g₀ at hspec hminF
  obtain ⟨hodd, wq, hwq⟩ := hspec
  by_cases hsp : ∃ w, IsCW (GZ n (k : ZMod n)) g₀ w ∧ ∃ i, (w i).1 ≠ (w (i + 1)).1
  · exfalso
    obtain ⟨w, hw, i, hi⟩ := hsp
    have hstar := star_of_spoke hodd hminF hw hi
    obtain ⟨φ', hφ'⟩ : ∃ φ' : GZ n (k : ZMod n) →g GZ n (k : ZMod n),
        ∀ p, φ' p = toZ n (φ (ofZ n p)) :=
      ⟨⟨fun p => toZ n (φ (ofZ n p)), fun {p q} h => by
        apply (adj_toZ_iff (k := k) _ _).mpr
        apply φ.map_adj
        apply (adj_toZ_iff (k := k) _ _).mp
        rw [toZ_ofZ, toZ_ofZ]
        exact h⟩, fun p => rfl⟩
    have hsurj := claim1 h2 hκ hκ2 hodd hminF hwq hstar φ'
    apply hφ
    rw [Set.range_eq_univ]
    intro y
    obtain ⟨p, hp⟩ := hsurj (toZ n y)
    rw [hφ'] at hp
    refine ⟨ofZ n p, ?_⟩
    have h' := congrArg (ofZ n) hp
    rwa [ofZ_toZ, ofZ_toZ] at h'
  · have hns : ∀ w, IsCW (GZ n (k : ZMod n)) g₀ w → ∀ i, (w i).1 = (w (i + 1)).1 := by
      intro w hw i
      by_contra hne
      exact hsp ⟨w, hw, i, hne⟩
    exact claim2 hk0 hkn hodd hminF hwq hns

/-- The core reduction in the exact shape requested by `part2` (`#135`). -/
theorem core_reduction {n k : ℕ} (hk0 : 0 < k) (hkn : 2 * k < n) (hnb : ¬ (Even n ∧ Odd k))
    (hφ : ∃ φ : genPetersen n k →g genPetersen n k, Set.range φ ≠ Set.univ) :
    Odd (n / Nat.gcd n k) ∧
    (Nat.gcd n k = 1 → k = 1) ∧
    (Nat.gcd n k ≠ 1 → ∃ a, 0 < a ∧ a < n / Nat.gcd n k ∧
      (a * k) % n = Nat.gcd n k % n ∧
      ((Even (a + Nat.gcd n k) ∧ a ≤ Nat.gcd n k) ∨
       (Odd (a + Nat.gcd n k) ∧ n / Nat.gcd n k ≤ a + Nat.gcd n k))) := by
  obtain ⟨hodd, a, ha0, ham, hak, hcase⟩ := core_reduction_exists hk0 hkn hnb hφ
  refine ⟨hodd, ?_, fun _ => ⟨a, ha0, ham, hak, hcase⟩⟩
  intro hd
  rw [hd] at ham hak hcase
  rw [Nat.div_one] at ham hcase
  have h1n : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1n] at hak
  rcases hcase with ⟨-, hle⟩ | ⟨hoddA, hle⟩
  · -- a = 1, so k ≡ 1 (mod n)
    have ha1 : a = 1 := by omega
    rw [ha1, Nat.one_mul, Nat.mod_eq_of_lt (by omega : k < n)] at hak
    exact hak
  · -- a = n - 1, so k ≡ -1 (mod n): impossible for 2k < n
    exfalso
    have ha1 : a = n - 1 := by omega
    have hsum : ((n - 1) * k + k) % n = 0 := by
      have : (n - 1) * k + k = n * k := by
        have hn1 : n - 1 + 1 = n := by omega
        calc (n - 1) * k + k = (n - 1 + 1) * k := by ring
          _ = n * k := by rw [hn1]
      rw [this, Nat.mul_mod_right]
    rw [ha1] at hak
    have h3 : ((n - 1) * k + k) % n = (1 + k) % n := by
      rw [Nat.add_mod, hak, Nat.mod_eq_of_lt (by omega : k < n)]
    rw [h3, Nat.mod_eq_of_lt (by omega : 1 + k < n)] at hsum
    omega

end CoreRed
end GarciaMarcoKnauer


/-!
# Machine-Checked Proof Infrastructure for Conjecture 4.1 

Part 1: Graph symmetries (`genPetersen_sub_eq`, `rotEquiv`) and closed-form explicit retractions
for all endomorphism image families of non-core non-bipartite `G(n, k)`:
- `isRetract_univ`: `Set.univ`
- `isRetract_prism_outer` / `isRetract_prism_inner`: `V_O` and `V_I` on `G(n, 1)` (`n ≥ 3`)
- `isRetract_cycle0`: single inner cycle `I_0` (`a ≤ d`, `Even (a + d)`)
- `isRetract_band0`: contiguous band `⋃_{m < t} (I_m ∪ U_m)` (`1 ≤ t ≤ d - 1`, `2*t + a ≤ d`, `Even (a + d)`)
- `isRetract_sun0`: sun subgraph `I_0 ∪ A` for ANY `A ⊆ U_0` (`a + 2 ≤ d`, `Even (a + d)`)
-/

namespace GarciaMarcoKnauer

/-- Helper constructor for `Fin n` modulo `n`. -/
def mkFin {n : ℕ} (hn : 0 < n) (x : ℕ) : Fin n :=
  ⟨x % n, Nat.mod_lt x hn⟩

@[simp]
theorem mkFin_val {n : ℕ} (hn : 0 < n) (x : ℕ) : (mkFin hn x).val = x % n := rfl

theorem mkFin_eq_iff {n : ℕ} (hn : 0 < n) (x y : ℕ) :
    mkFin hn x = mkFin hn y ↔ x % n = y % n := by
  simp [mkFin, Fin.ext_iff]

private theorem add_mod_congr_left {n a₁ a₂ b : ℕ} (h : a₁ % n = a₂ % n) :
    (a₁ + b) % n = (a₂ + b) % n :=
  Nat.ModEq.add_right b h

private theorem add_mod_congr_right {n a b₁ b₂ : ℕ} (h : b₁ % n = b₂ % n) :
    (a + b₁) % n = (a + b₂) % n :=
  Nat.ModEq.add_left a h

/-- Replacing `k` by `n - k` (`0 < k < n`) leaves `genPetersen n k` literally unchanged! -/
theorem genPetersen_sub_eq {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    genPetersen n (n - k) = genPetersen n k := by
  ext ⟨bp, ip⟩ ⟨bq, iq⟩
  simp only [genPetersen]
  refine and_congr_right fun _ => ?_
  cases bp <;> cases bq
  · rfl
  · rfl
  · rfl
  · dsimp only
    have hip := ip.isLt
    have hiq := iq.isLt
    have key : ∀ a b : ℕ, a < n → b < n → ((a + (n - k)) % n = b ↔ (b + k) % n = a) := by
      intro a b ha hb
      constructor
      · intro h
        by_cases hak : a < k
        · have hlt : a + (n - k) < n := by omega
          rw [Nat.mod_eq_of_lt hlt] at h
          have hbk : b + k = a + n := by omega
          rw [hbk, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
        · have hlt : a + (n - k) - n < n := by omega
          have hmod : (a + (n - k)) % n = a + (n - k) - n := by
            conv_lhs => rw [show a + (n - k) = (a + (n - k) - n) + n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          rw [hmod] at h
          have hbk : b + k = a := by omega
          rw [hbk, Nat.mod_eq_of_lt ha]
      · intro h
        by_cases hbk : b + k < n
        · rw [Nat.mod_eq_of_lt hbk] at h
          have h1 : a + (n - k) = b + n := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
        · have hlt : b + k - n < n := by omega
          have hmod : (b + k) % n = b + k - n := by
            conv_lhs => rw [show b + k = (b + k - n) + n by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
          rw [hmod] at h
          have h1 : a + (n - k) = b := by omega
          rw [h1, Nat.mod_eq_of_lt hb]
    rw [key ip.val iq.val hip hiq, key iq.val ip.val hiq hip, or_comm]

private theorem mod_injective_add {n : ℕ} (hn : 0 < n) (s : ℕ) {i j : Fin n}
    (h : (i.val + s) % n = (j.val + s) % n) : i = j := by
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have hlt : s % n < n := Nat.mod_lt s hn
  have h3 : ((i.val + s) % n + (n - s % n)) % n = i.val := by
    calc
      ((i.val + s) % n + (n - s % n)) % n
        = (i.val + s + (n - s % n)) % n := Nat.mod_add_mod _ _ _
      _ = (i.val + n + n * (s / n)) % n := by
          rw [show i.val + s + (n - s % n) = i.val + n + n * (s / n) by
            have hs := Nat.mod_add_div s n; omega]
      _ = i.val := by simp [Nat.add_mod, Nat.mod_eq_of_lt hi]
  have h4 : ((j.val + s) % n + (n - s % n)) % n = j.val := by
    calc
      ((j.val + s) % n + (n - s % n)) % n
        = (j.val + s + (n - s % n)) % n := Nat.mod_add_mod _ _ _
      _ = (j.val + n + n * (s / n)) % n := by
          rw [show j.val + s + (n - s % n) = j.val + n + n * (s / n) by
            have hs := Nat.mod_add_div s n; omega]
      _ = j.val := by simp [Nat.add_mod, Nat.mod_eq_of_lt hj]
  rw [← h3, ← h4, h]

/-- Rotation automorphism `(b, i) ↦ (b, (i + s) % n)` of `genPetersen n k`. -/
def rotEquiv {n k : ℕ} (hn : 0 < n) (s : ℕ) : genPetersen n k ≃g genPetersen n k where
  toFun p := (p.1, mkFin hn (p.2.val + s))
  invFun p := (p.1, mkFin hn (p.2.val + (n - s % n)))
  left_inv := by
    intro ⟨b, i⟩
    ext
    · rfl
    · dsimp [mkFin]
      have hi := i.isLt
      have hs : s % n < n := Nat.mod_lt s hn
      calc
        ((i.val + s) % n + (n - s % n)) % n
          = (i.val + s + (n - s % n)) % n := Nat.mod_add_mod _ _ _
        _ = (i.val + n + n * (s / n)) % n := by
            rw [show i.val + s + (n - s % n) = i.val + n + n * (s / n) by
              have := Nat.mod_add_div s n; omega]
        _ = i.val := by simp [Nat.add_mod, Nat.mod_eq_of_lt hi]
  right_inv := by
    intro ⟨b, i⟩
    ext
    · rfl
    · dsimp [mkFin]
      have hi := i.isLt
      have hs : s % n < n := Nat.mod_lt s hn
      calc
        ((i.val + (n - s % n)) % n + s) % n
          = (i.val + (n - s % n) + s) % n := Nat.mod_add_mod _ _ _
        _ = (i.val + n + n * (s / n)) % n := by
            rw [show i.val + (n - s % n) + s = i.val + n + n * (s / n) by
              have := Nat.mod_add_div s n; omega]
        _ = i.val := by simp [Nat.add_mod, Nat.mod_eq_of_lt hi]
  map_rel_iff' := by
    intro ⟨bp, ip⟩ ⟨bq, iq⟩
    simp only [genPetersen]
    constructor
    · rintro ⟨hne, hadj⟩
      refine ⟨fun heq => hne (by rw [heq]), ?_⟩
      cases bp <;> cases bq
      · dsimp [mkFin] at hadj ⊢
        rcases hadj with h1 | h1
        · left
          have : ((ip.val + 1) % n + s) % n = (iq.val + s) % n := by
            calc
              ((ip.val + 1) % n + s) % n = (ip.val + 1 + s) % n := Nat.mod_add_mod _ _ _
              _ = (ip.val + s + 1) % n := congrArg (· % n) (by omega)
              _ = ((ip.val + s) % n + 1) % n := (Nat.mod_add_mod _ _ _).symm
              _ = (iq.val + s) % n := h1
          exact congrArg Fin.val (mod_injective_add hn s (i := mkFin hn (ip.val + 1)) (j := iq) this)
        · right
          have : ((iq.val + 1) % n + s) % n = (ip.val + s) % n := by
            calc
              ((iq.val + 1) % n + s) % n = (iq.val + 1 + s) % n := Nat.mod_add_mod _ _ _
              _ = (iq.val + s + 1) % n := congrArg (· % n) (by omega)
              _ = ((iq.val + s) % n + 1) % n := (Nat.mod_add_mod _ _ _).symm
              _ = (ip.val + s) % n := h1
          exact congrArg Fin.val (mod_injective_add hn s (i := mkFin hn (iq.val + 1)) (j := ip) this)
      · dsimp at hadj ⊢
        exact mod_injective_add hn s (congrArg Fin.val hadj)
      · dsimp at hadj ⊢
        exact mod_injective_add hn s (congrArg Fin.val hadj)
      · dsimp [mkFin] at hadj ⊢
        rcases hadj with h1 | h1
        · left
          have : ((ip.val + k) % n + s) % n = (iq.val + s) % n := by
            calc
              ((ip.val + k) % n + s) % n = (ip.val + k + s) % n := Nat.mod_add_mod _ _ _
              _ = (ip.val + s + k) % n := congrArg (· % n) (by omega)
              _ = ((ip.val + s) % n + k) % n := (Nat.mod_add_mod _ _ _).symm
              _ = (iq.val + s) % n := h1
          exact congrArg Fin.val (mod_injective_add hn s (i := mkFin hn (ip.val + k)) (j := iq) this)
        · right
          have : ((iq.val + k) % n + s) % n = (ip.val + s) % n := by
            calc
              ((iq.val + k) % n + s) % n = (iq.val + k + s) % n := Nat.mod_add_mod _ _ _
              _ = (iq.val + s + k) % n := congrArg (· % n) (by omega)
              _ = ((iq.val + s) % n + k) % n := (Nat.mod_add_mod _ _ _).symm
              _ = (ip.val + s) % n := h1
          exact congrArg Fin.val (mod_injective_add hn s (i := mkFin hn (iq.val + k)) (j := ip) this)
    · rintro ⟨hne, hadj⟩
      refine ⟨?_, ?_⟩
      · intro heq
        apply hne
        have hb : bp = bq := congrArg Prod.fst heq
        have hi : (ip.val + s) % n = (iq.val + s) % n := congrArg (fun p => p.2.val) heq
        exact Prod.ext hb (mod_injective_add hn s hi)
      · cases bp <;> cases bq
        · dsimp [mkFin] at hadj ⊢
          rcases hadj with h1 | h1
          · left
            calc
              ((ip.val + s) % n + 1) % n = (ip.val + s + 1) % n := Nat.mod_add_mod _ _ _
              _ = (ip.val + 1 + s) % n := congrArg (· % n) (by omega)
              _ = ((ip.val + 1) % n + s) % n := (Nat.mod_add_mod _ _ _).symm
              _ = (iq.val + s) % n := by rw [h1]
          · right
            calc
              ((iq.val + s) % n + 1) % n = (iq.val + s + 1) % n := Nat.mod_add_mod _ _ _
              _ = (iq.val + 1 + s) % n := congrArg (· % n) (by omega)
              _ = ((iq.val + 1) % n + s) % n := (Nat.mod_add_mod _ _ _).symm
              _ = (ip.val + s) % n := by rw [h1]
        · dsimp at hadj ⊢; rw [hadj]
        · dsimp at hadj ⊢; rw [hadj]
        · dsimp [mkFin] at hadj ⊢
          rcases hadj with h1 | h1
          · left
            calc
              ((ip.val + s) % n + k) % n = (ip.val + s + k) % n := Nat.mod_add_mod _ _ _
              _ = (ip.val + k + s) % n := congrArg (· % n) (by omega)
              _ = ((ip.val + k) % n + s) % n := (Nat.mod_add_mod _ _ _).symm
              _ = (iq.val + s) % n := by rw [h1]
          · right
            calc
              ((iq.val + s) % n + k) % n = (iq.val + s + k) % n := Nat.mod_add_mod _ _ _
              _ = (iq.val + k + s) % n := congrArg (· % n) (by omega)
              _ = ((iq.val + k) % n + s) % n := (Nat.mod_add_mod _ _ _).symm
              _ = (ip.val + s) % n := by rw [h1]

/-- Transporting `IsRetract` along a graph automorphism `e : G ≃g G`. -/
theorem isRetract_map_equiv {V : Type} {G : SimpleGraph V} (e : G ≃g G) {S : Set V}
    (hS : IsRetract G S) : IsRetract G (e '' S) := by
  rcases hS with ⟨ρ, hrange, hfix⟩
  refine ⟨(e.toHom.comp ρ).comp e.symm.toHom, ?_, ?_⟩
  · ext y
    simp only [Set.mem_range, SimpleGraph.Hom.coe_comp, Function.comp_apply, Set.mem_image]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨ρ (e.symm x), ?_, rfl⟩
      rw [← hrange]
      exact ⟨e.symm x, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨e z, ?_⟩
      change e (ρ (e.symm (e z))) = e z
      rw [e.symm_apply_apply, hfix z hz]
  · rintro _ ⟨z, hz, rfl⟩
    change e (ρ (e.symm (e z))) = e z
    rw [e.symm_apply_apply, hfix z hz]

/-- `Set.univ` is always a retract. -/
theorem isRetract_univ {V : Type} (G : SimpleGraph V) : IsRetract G Set.univ :=
  ⟨SimpleGraph.Hom.id, Set.range_id, fun _ _ => rfl⟩

/-- Outer cycle `V_O` is a retract of `G(n, 1)` for `n ≥ 3`. -/
theorem isRetract_prism_outer {n : ℕ} (hn3 : 3 ≤ n) :
    IsRetract (genPetersen n 1) {p : GPVert n | p.1 = false} := by
  have hn0 : 0 < n := by omega
  let f : GPVert n → GPVert n := fun p =>
    match p with
    | (false, i) => (false, i)
    | (true,  i) => (false, mkFin hn0 (i.val + 1))
  have hf_adj : ∀ {p q : GPVert n}, (genPetersen n 1).Adj p q → (genPetersen n 1).Adj (f p) (f q) := by
    intro ⟨bp, ip⟩ ⟨bq, iq⟩ ⟨hne, hadj⟩
    have hsucc_ne : ∀ i : Fin n, mkFin hn0 (i.val + 1) ≠ i := by
      intro i hi_eq
      have hv : (i.val + 1) % n = i.val := congrArg Fin.val hi_eq
      have := i.isLt
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hmod : (i.val + 1) % n = 0 := by
          rw [show i.val + 1 = n by omega, Nat.mod_self]
        omega
    cases bp <;> cases bq
    · exact ⟨hne, hadj⟩
    · dsimp at hadj; subst hadj
      refine ⟨fun h => hsucc_ne ip (Prod.mk.inj h).2.symm, Or.inl rfl⟩
    · dsimp at hadj; subst hadj
      refine ⟨fun h => hsucc_ne ip (Prod.mk.inj h).2, Or.inr rfl⟩
    · dsimp [f] at hadj ⊢
      refine ⟨fun h => hne ?_, ?_⟩
      · have hv : (ip.val + 1) % n = (iq.val + 1) % n := congrArg (fun x => x.2.val) h
        exact Prod.ext rfl (mod_injective_add hn0 1 hv)
      · rcases hadj with h1 | h1
        · left; simp [mkFin, h1]
        · right; simp [mkFin, h1]
  refine ⟨⟨f, @hf_adj⟩, ?_, ?_⟩
  · ext ⟨b, i⟩
    constructor
    · rintro ⟨⟨bp, ip⟩, h⟩
      change b = false
      cases bp <;> simp [f] at h <;> exact h.1
    · intro hb
      change b = false at hb
      subst hb; exact ⟨(false, i), rfl⟩
  · intro ⟨b, i⟩ hb
    change b = false at hb
    subst hb; rfl

/-- Inner cycle `V_I` is a retract of `G(n, 1)` for `n ≥ 3`. -/
theorem isRetract_prism_inner {n : ℕ} (hn3 : 3 ≤ n) :
    IsRetract (genPetersen n 1) {p : GPVert n | p.1 = true} := by
  have hn0 : 0 < n := by omega
  let f : GPVert n → GPVert n := fun p =>
    match p with
    | (false, i) => (true, mkFin hn0 (i.val + 1))
    | (true,  i) => (true, i)
  have hf_adj : ∀ {p q : GPVert n}, (genPetersen n 1).Adj p q → (genPetersen n 1).Adj (f p) (f q) := by
    intro ⟨bp, ip⟩ ⟨bq, iq⟩ ⟨hne, hadj⟩
    have hsucc_ne : ∀ i : Fin n, mkFin hn0 (i.val + 1) ≠ i := by
      intro i hi_eq
      have hv : (i.val + 1) % n = i.val := congrArg Fin.val hi_eq
      have := i.isLt
      by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at hv; omega
      · have hmod : (i.val + 1) % n = 0 := by
          rw [show i.val + 1 = n by omega, Nat.mod_self]
        omega
    cases bp <;> cases bq
    · dsimp [f] at hadj ⊢
      refine ⟨fun h => hne ?_, ?_⟩
      · have hv : (ip.val + 1) % n = (iq.val + 1) % n := congrArg (fun x => x.2.val) h
        exact Prod.ext rfl (mod_injective_add hn0 1 hv)
      · rcases hadj with h1 | h1
        · left; simp [mkFin, h1]
        · right; simp [mkFin, h1]
    · dsimp at hadj; subst hadj
      refine ⟨fun h => hsucc_ne ip (Prod.mk.inj h).2, Or.inr rfl⟩
    · dsimp at hadj; subst hadj
      refine ⟨fun h => hsucc_ne ip (Prod.mk.inj h).2.symm, Or.inl rfl⟩
    · exact ⟨hne, hadj⟩
  refine ⟨⟨f, @hf_adj⟩, ?_, ?_⟩
  · ext ⟨b, i⟩
    constructor
    · rintro ⟨⟨bp, ip⟩, h⟩
      change b = true
      cases bp <;> simp [f] at h <;> exact h.1
    · intro hb
      change b = true at hb
      subst hb; exact ⟨(true, i), rfl⟩
  · intro ⟨b, i⟩ hb
    change b = true at hb
    subst hb; rfl

/-- Helper lemma: inner adjacency `(true, mkFin hn x) ~ (true, mkFin hn (x + k))` in `genPetersen n k`
whenever `0 < k` and `k < n`. -/
theorem adj_inner_step {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) (x : ℕ) :
    (genPetersen n k).Adj (true, mkFin (by omega) x) (true, mkFin (by omega) (x + k)) := by
  have hn0 : 0 < n := by omega
  refine ⟨?_, Or.inl (Nat.mod_add_mod x n k)⟩
  intro h
  have hv : x % n = (x + k) % n := congrArg (fun p => p.2.val) h
  have hlt : x % n < n := Nat.mod_lt x hn0
  have hmod : (x % n + k) % n = (x + k) % n := Nat.mod_add_mod x n k
  rw [← hv] at hmod
  by_cases hsum : x % n + k < n
  · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
  · have hmod2 : (x % n + k) % n = x % n + k - n := by
      conv_lhs => rw [show x % n + k = (x % n + k - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod2] at hmod; omega

/-- Helper lemma: outer adjacency `(false, mkFin hn x) ~ (false, mkFin hn (x + 1))` in `genPetersen n k`
whenever `2 ≤ n`. -/
theorem adj_outer_step {n k : ℕ} (hn2 : 2 ≤ n) (x : ℕ) :
    (genPetersen n k).Adj (false, mkFin (by omega) x) (false, mkFin (by omega) (x + 1)) := by
  have hn0 : 0 < n := by omega
  refine ⟨?_, Or.inl (Nat.mod_add_mod x n 1)⟩
  intro h
  have hv : x % n = (x + 1) % n := congrArg (fun p => p.2.val) h
  have hlt : x % n < n := Nat.mod_lt x hn0
  have hmod : (x % n + 1) % n = (x + 1) % n := Nat.mod_add_mod x n 1
  rw [← hv] at hmod
  by_cases hsum : x % n + 1 < n
  · rw [Nat.mod_eq_of_lt hsum] at hmod; omega
  · have hmod2 : (x % n + 1) % n = 0 := by
      rw [show x % n + 1 = n by omega, Nat.mod_self]
    omega

/-- Helper lemma: spoke adjacency `(false, i) ~ (true, i)`. -/
theorem adj_spoke {n k : ℕ} (i : Fin n) :
    (genPetersen n k).Adj (false, i) (true, i) :=
  ⟨fun h => Bool.noConfusion (Prod.mk.inj h).1, rfl⟩

/-- Helper lemma: quotient-times-`d` shifts by `+ k` modulo `n` when stepping `i` by `+ k` modulo `n`
(`d ∣ n` and `d ∣ k`). -/
theorem div_mul_shift_mod {n k d : ℕ} (hn0 : 0 < n) (hdn : d ∣ n) (hdk : d ∣ k) (i : ℕ) :
    ((((i + k) % n) / d) * d) % n = ((i / d) * d + k) % n ∧ ((i + k) % n) % d = i % d := by
  have hmod_d : ((i + k) % n) % d = i % d := by
    rw [Nat.mod_mod_of_dvd _ hdn, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdk, Nat.add_zero, Nat.mod_mod]
  refine ⟨?_, hmod_d⟩
  let x := (i + k) % n
  let r := i % d
  have hx_eq : d * (x / d) + r = x := by
    have := Nat.div_add_mod x d
    rwa [hmod_d] at this
  have hi_eq : d * (i / d) + r = i := Nat.div_add_mod i d
  have hcongr : ((x / d) * d + r) % n = (((i / d) * d + k) + r) % n := by
    rw [Nat.mul_comm (x / d) d, hx_eq, Nat.mul_comm (i / d) d]
    calc
      x % n = (i + k) % n := Nat.mod_mod _ _
      _ = (d * (i / d) + r + k) % n := by rw [hi_eq]
      _ = (d * (i / d) + k + r) % n := congrArg (· % n) (by omega)
  have cancel := mod_injective_add hn0 r
    (i := mkFin hn0 ((x / d) * d)) (j := mkFin hn0 ((i / d) * d + k))
    (by
      calc
        (((x / d) * d) % n + r) % n = ((x / d) * d + r) % n := Nat.mod_add_mod _ _ _
        _ = (((i / d) * d + k) + r) % n := hcongr
        _ = (((i / d) * d + k) % n + r) % n := (Nat.mod_add_mod _ _ _).symm)
  exact congrArg Fin.val cancel

/-- Helper lemma: stepping `i : Fin n` by `+ 1` modulo `n` when `d ∣ n` (`d ≥ 2`). -/
theorem succ_div_mod_cases {n d : ℕ} (hd2 : 2 ≤ d) (hdn : d ∣ n) (i : Fin n) :
    (i.val % d + 1 < d ∧ ((i.val + 1) % n) / d = i.val / d ∧ ((i.val + 1) % n) % d = i.val % d + 1) ∨
    (i.val % d + 1 = d ∧ ((i.val + 1) % n) % d = 0 ∧
      ((((i.val + 1) % n) / d) * d) % n = ((i.val / d + 1) * d) % n) := by
  have hi := i.isLt
  have hr_lt : i.val % d < d := Nat.mod_lt _ (by omega)
  have hdiv_eq : d * (i.val / d) + i.val % d = i.val := Nat.div_add_mod i.val d
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hr_lt) with hlt | heq
  · left
    have hip1_lt : i.val + 1 < n := by
      rcases hdn with ⟨g, rfl⟩
      have hq_lt : i.val / d < g := by
        by_contra hge
        have : d * g ≤ d * (i.val / d) := Nat.mul_le_mul_left d (by omega)
        omega
      have : d * (i.val / d + 1) ≤ d * g := Nat.mul_le_mul_left d (by omega)
      have : d * (i.val / d + 1) = d * (i.val / d) + d := Nat.mul_add_one d _
      omega
    rw [Nat.mod_eq_of_lt hip1_lt]
    have hsum : i.val + 1 = (i.val % d + 1) + d * (i.val / d) := by omega
    refine ⟨hlt, ?_, ?_⟩
    · rw [hsum, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, Nat.zero_add]
    · rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · right
    have heq' : i.val % d + 1 = d := heq
    have hip1_eq : i.val + 1 = (i.val / d + 1) * d := by
      calc
        i.val + 1 = d * (i.val / d) + (i.val % d + 1) := by omega
        _ = d * (i.val / d) + d := by rw [heq']
        _ = (i.val / d + 1) * d := by ring
    have h0 : ((i.val + 1) % n) % d = 0 := by
      rw [Nat.mod_mod_of_dvd _ hdn, hip1_eq, Nat.mul_mod_left]
    refine ⟨heq', h0, ?_⟩
    have hdiv2 := Nat.div_add_mod ((i.val + 1) % n) d
    rw [h0, Nat.add_zero, Nat.mul_comm] at hdiv2
    rw [hdiv2, Nat.mod_mod, hip1_eq]

/-- Family I (`cuore.tex` Eq. (4)): Single inner cycle `I_0` is a retract whenever
`d ≥ 2`, `d ∣ n`, `d ∣ k`, `0 < k < n`, `0 < a`, `a ≤ d`, `Even (a + d)`, and `(a * k) % n = d % n`. -/
theorem isRetract_cycle0 {n k d a : ℕ} (hd2 : 2 ≤ d) (hdn : d ∣ n) (hdk : d ∣ k)
    (hk0 : 0 < k) (hkn : k < n) (ha0 : 0 < a) (had : a ≤ d) (heven : Even (a + d))
    (hak : (a * k) % n = d % n) :
    IsRetract (genPetersen n k) {p : GPVert n | p.1 = true ∧ p.2.val % d = 0} := by
  have hn0 : 0 < n := by omega
  let uTarget : ℕ → ℕ := fun x =>
    let q := x / d
    let r := x % d
    if r < a then q * d + (r + 1) * k
    else if (r - a) % 2 = 0 then (q + 1) * d + k
    else (q + 1) * d
  let vTarget : ℕ → ℕ := fun x => uTarget x + (n - k)
  let f : GPVert n → GPVert n := fun p =>
    match p with
    | (false, i) => (true, mkFin hn0 (uTarget i.val))
    | (true,  i) => (true, mkFin hn0 (vTarget i.val))
  have hu_mod_d : ∀ x : ℕ, (uTarget x) % d = 0 := by
    intro x
    dsimp only [uTarget]
    split_ifs <;>
      exact Nat.dvd_iff_mod_eq_zero.mp (by
        repeat first | apply dvd_add | apply dvd_mul_of_dvd_right | exact hdk | exact dvd_rfl)
  have hv_plus_k : ∀ x : ℕ, (vTarget x + k) % n = (uTarget x) % n := by
    intro x
    dsimp only [vTarget]
    rw [show uTarget x + (n - k) + k = uTarget x + n by omega, Nat.add_mod_right]
  have hf_spoke : ∀ i : Fin n, (genPetersen n k).Adj (f (false, i)) (f (true, i)) := by
    intro i
    have h := (adj_inner_step hk0 hkn (vTarget i.val)).symm
    have heq : mkFin hn0 (vTarget i.val + k) = mkFin hn0 (uTarget i.val) :=
      (mkFin_eq_iff hn0 _ _).mpr (hv_plus_k i.val)
    dsimp only [f]
    rw [← heq]
    exact h
  have hu_step_one : ∀ i : Fin n,
      (genPetersen n k).Adj (true, mkFin hn0 (uTarget i.val))
        (true, mkFin hn0 (uTarget ((i.val + 1) % n))) := by
    intro i
    rcases succ_div_mod_cases hd2 hdn i with ⟨hlt, hq_eq, hr_eq⟩ | ⟨heq, hr0, hq_mod⟩
    · dsimp only [uTarget]
      rw [hq_eq, hr_eq]
      by_cases hra : i.val % d + 1 < a
      · have hra0 : i.val % d < a := by omega
        rw [if_pos hra0, if_pos hra,
          show (i.val / d) * d + (i.val % d + 1 + 1) * k = ((i.val / d) * d + (i.val % d + 1) * k) + k by ring]
        exact adj_inner_step hk0 hkn _
      · by_cases hra0 : i.val % d < a
        · have hr_eq_a : i.val % d + 1 = a := by omega
          rw [if_pos hra0, if_neg hra, show i.val % d + 1 - a = 0 by omega, if_pos rfl, hr_eq_a]
          have hcongr : ((i.val / d) * d + a * k) % n = ((i.val / d + 1) * d) % n := by
            calc
              ((i.val / d) * d + a * k) % n
                = ((i.val / d) * d + (a * k) % n) % n := (Nat.add_mod_mod _ _ _).symm
              _ = ((i.val / d) * d + d % n) % n := by rw [hak]
              _ = ((i.val / d) * d + d) % n := Nat.add_mod_mod _ _ _
              _ = ((i.val / d + 1) * d) % n := congrArg (· % n) (by ring)
          have hmk : mkFin hn0 ((i.val / d) * d + a * k) = mkFin hn0 ((i.val / d + 1) * d) :=
            (mkFin_eq_iff hn0 _ _).mpr hcongr
          rw [hmk]
          exact adj_inner_step hk0 hkn ((i.val / d + 1) * d)
        · rw [if_neg hra0, if_neg hra]
          by_cases hpar : (i.val % d - a) % 2 = 0
          · have hpar2 : (i.val % d + 1 - a) % 2 ≠ 0 := by omega
            rw [if_pos hpar, if_neg hpar2]
            exact (adj_inner_step hk0 hkn ((i.val / d + 1) * d)).symm
          · have hpar2 : (i.val % d + 1 - a) % 2 = 0 := by omega
            rw [if_neg hpar, if_pos hpar2]
            exact adj_inner_step hk0 hkn ((i.val / d + 1) * d)
    · dsimp only [uTarget]
      rw [hr0, if_pos ha0]
      set q := i.val / d
      set r := i.val % d
      have hcongr_rhs : ((((i.val + 1) % n) / d) * d + (0 + 1) * k) % n = ((q + 1) * d + k) % n := by
        rw [show (0 + 1) * k = k by ring]
        exact add_mod_congr_left hq_mod
      have hmk_rhs : mkFin hn0 ((((i.val + 1) % n) / d) * d + (0 + 1) * k) = mkFin hn0 ((q + 1) * d + k) :=
        (mkFin_eq_iff hn0 _ _).mpr hcongr_rhs
      rw [hmk_rhs]
      by_cases had_eq : a = d
      · subst had_eq
        have hr_lt_a : r < a := by omega
        rw [if_pos hr_lt_a, heq]
        have hcongr_lhs : (q * a + a * k) % n = ((q + 1) * a) % n := by
          calc
            (q * a + a * k) % n = (q * a + (a * k) % n) % n := (Nat.add_mod_mod _ _ _).symm
            _ = (q * a + a % n) % n := by rw [hak]
            _ = (q * a + a) % n := Nat.add_mod_mod _ _ _
            _ = ((q + 1) * a) % n := congrArg (· % n) (by ring)
        have hmk_lhs : mkFin hn0 (q * a + a * k) = mkFin hn0 ((q + 1) * a) :=
          (mkFin_eq_iff hn0 _ _).mpr hcongr_lhs
        rw [hmk_lhs]
        exact adj_inner_step hk0 hkn ((q + 1) * a)
      · have hr_ge : ¬ (r < a) := by omega
        have hpar_odd : (r - a) % 2 ≠ 0 := by
          have hev : (a + d) % 2 = 0 := Nat.even_iff.mp heven
          omega
        rw [if_neg hr_ge, if_neg hpar_odd]
        exact adj_inner_step hk0 hkn ((q + 1) * d)
  have hu_shift_k : ∀ x : ℕ, (uTarget ((x + k) % n)) % n = (uTarget x + k) % n := by
    intro x
    obtain ⟨hqk, hrk⟩ := div_mul_shift_mod hn0 hdn hdk x
    dsimp only [uTarget]
    rw [hrk]
    split_ifs with h1 h2
    · calc
        ((((x + k) % n) / d) * d + (x % d + 1) * k) % n
          = (((x / d) * d + k) + (x % d + 1) * k) % n := add_mod_congr_left hqk
        _ = ((x / d) * d + (x % d + 1) * k + k) % n := congrArg (· % n) (by ring)
    · calc
        (((((x + k) % n) / d + 1) * d) + k) % n
          = ((((x + k) % n) / d) * d + (d + k)) % n := congrArg (· % n) (by ring)
        _ = (((x / d) * d + k) + (d + k)) % n := add_mod_congr_left hqk
        _ = (((x / d + 1) * d + k) + k) % n := congrArg (· % n) (by ring)
    · calc
        ((((x + k) % n) / d + 1) * d) % n
          = ((((x + k) % n) / d) * d + d) % n := congrArg (· % n) (by ring)
        _ = (((x / d) * d + k) + d) % n := add_mod_congr_left hqk
        _ = ((x / d + 1) * d + k) % n := congrArg (· % n) (by ring)
  have hf_adj : ∀ {p q : GPVert n}, (genPetersen n k).Adj p q → (genPetersen n k).Adj (f p) (f q) := by
    intro ⟨bp, ip⟩ ⟨bq, iq⟩ ⟨hne, hadj⟩
    cases bp <;> cases bq
    · rcases hadj with h1 | h1
      · have h := hu_step_one ip
        have hiq : mkFin hn0 (uTarget ((ip.val + 1) % n)) = mkFin hn0 (uTarget iq.val) := by rw [h1]
        dsimp only [f]; rw [← hiq]; exact h
      · have h := (hu_step_one iq).symm
        have hip : mkFin hn0 (uTarget ((iq.val + 1) % n)) = mkFin hn0 (uTarget ip.val) := by rw [h1]
        dsimp only [f]; rw [← hip]; exact h
    · dsimp at hadj; subst hadj; exact hf_spoke ip
    · dsimp at hadj; subst hadj; exact (hf_spoke ip).symm
    · have hshift : ∀ y : Fin n,
          mkFin hn0 (vTarget ((y.val + k) % n)) = mkFin hn0 (vTarget y.val + k) := by
        intro y
        rw [mkFin_eq_iff]
        dsimp only [vTarget]
        calc
          (uTarget ((y.val + k) % n) + (n - k)) % n
            = ((uTarget y.val + k) + (n - k)) % n := add_mod_congr_left (hu_shift_k y.val)
          _ = (uTarget y.val + (n - k) + k) % n := congrArg (· % n) (by omega)
      rcases hadj with h1 | h1
      · have h := adj_inner_step hk0 hkn (vTarget ip.val)
        have hiq : mkFin hn0 (vTarget ip.val + k) = mkFin hn0 (vTarget iq.val) := by
          rw [← hshift ip, h1]
        dsimp only [f]; rw [← hiq]; exact h
      · have h := (adj_inner_step hk0 hkn (vTarget iq.val)).symm
        have hip : mkFin hn0 (vTarget iq.val + k) = mkFin hn0 (vTarget ip.val) := by
          rw [← hshift iq, h1]
        dsimp only [f]; rw [← hip]; exact h
  have hfix : ∀ x ∈ {p : GPVert n | p.1 = true ∧ p.2.val % d = 0}, f x = x := by
    rintro ⟨b, i⟩ ⟨hb, hi0⟩
    dsimp at hb hi0
    subst hb
    dsimp [f, vTarget, uTarget]
    rw [hi0, if_pos ha0]
    ext
    · rfl
    · dsimp [mkFin]
      have hdiv : (i.val / d) * d = i.val := by
        have := Nat.div_add_mod i.val d
        rw [hi0, Nat.add_zero, Nat.mul_comm] at this
        exact this
      rw [hdiv, show i.val + (0 + 1) * k + (n - k) = i.val + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  refine ⟨⟨f, @hf_adj⟩, ?_, hfix⟩
  ext ⟨b, i⟩
  constructor
  · rintro ⟨⟨bp, ip⟩, h⟩
    change b = true ∧ i.val % d = 0
    cases bp <;> simp [f] at h
    · rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, ?_⟩
      dsimp [mkFin]
      rw [Nat.mod_mod_of_dvd _ hdn]
      exact hu_mod_d ip.val
    · rcases h with ⟨rfl, rfl⟩
      refine ⟨rfl, ?_⟩
      dsimp [mkFin, vTarget]
      rw [Nat.mod_mod_of_dvd _ hdn]
      have hd_nk : d ∣ (n - k) := Nat.dvd_sub hdn hdk
      exact Nat.dvd_iff_mod_eq_zero.mp (dvd_add (Nat.dvd_iff_mod_eq_zero.mpr (hu_mod_d ip.val)) hd_nk)
  · intro hx
    exact ⟨(b, i), hfix (b, i) hx⟩

/-- Family III (and full-sun `t = 1` base of Family II): Contiguous band
`S = {p : GPVert n | p.2.val % d < t}` is a retract whenever `1 ≤ t`, `t + 1 ≤ d`,
`2 * t + a ≤ d`, `Even (a + d)`, `0 < a`, and `(a * k) % n = d % n`. -/
theorem isRetract_band0 {n k d a t : ℕ} (ht1 : 1 ≤ t) (htd : t + 1 ≤ d)
    (hdn : d ∣ n) (hdk : d ∣ k) (hk0 : 0 < k) (hkn : k < n)
    (ha0 : 0 < a) (h2ta : 2 * t + a ≤ d) (heven : Even (a + d))
    (hak : (a * k) % n = d % n) :
    IsRetract (genPetersen n k) {p : GPVert n | p.2.val % d < t} := by
  have hd2 : 2 ≤ d := by omega
  have hn2 : 2 ≤ n := by omega
  have hn0 : 0 < n := by omega
  let bandAux : Bool → ℕ → ℕ → Bool × ℕ := fun b q r =>
    if r < t then (b, q * d + r)
    else if r < 2 * t - 1 then (b, q * d + (2 * t - 2 - r))
    else if r < 2 * t - 1 + a then
      match b with
      | true  => (true, q * d + (r - (2 * t - 1) + 1) * k)
      | false => (true, q * d + (r - (2 * t - 1)) * k)
    else if (r - (2 * t - 1 + a)) % 2 = 0 then
      match b with
      | true  => (true, (q + 1) * d + k)
      | false => (true, (q + 1) * d)
    else
      match b with
      | true  => (true, (q + 1) * d)
      | false => (true, (q + 1) * d + k)
  let f : GPVert n → GPVert n := fun p =>
    let res := bandAux p.1 (p.2.val / d) (p.2.val % d)
    (res.1, mkFin hn0 res.2)
  have haux_mem : ∀ b q r, ((bandAux b q r).2 % n) % d < t := by
    intro b q r
    rw [Nat.mod_mod_of_dvd _ hdn]
    dsimp only [bandAux]
    cases b <;> split_ifs with h1 h2 h3 h4
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact h1
    · have hlt : 2 * t - 2 - r < t := by omega
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact hlt
    · have : d ∣ q * d + (r - (2 * t - 1)) * k :=
        dvd_add (dvd_mul_left d q) (dvd_mul_of_dvd_right hdk _)
      rw [Nat.dvd_iff_mod_eq_zero.mp this]; omega
    · rw [Nat.mul_mod_left]; omega
    · have : d ∣ (q + 1) * d + k := dvd_add (dvd_mul_left d (q + 1)) hdk
      rw [Nat.dvd_iff_mod_eq_zero.mp this]; omega
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact h1
    · have hlt : 2 * t - 2 - r < t := by omega
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; exact hlt
    · have : d ∣ q * d + (r - (2 * t - 1) + 1) * k :=
        dvd_add (dvd_mul_left d q) (dvd_mul_of_dvd_right hdk _)
      rw [Nat.dvd_iff_mod_eq_zero.mp this]; omega
    · have : d ∣ (q + 1) * d + k := dvd_add (dvd_mul_left d (q + 1)) hdk
      rw [Nat.dvd_iff_mod_eq_zero.mp this]; omega
    · rw [Nat.mul_mod_left]; omega
  have hf_spoke : ∀ i : Fin n, (genPetersen n k).Adj (f (false, i)) (f (true, i)) := by
    intro i
    dsimp only [f, bandAux]
    set q := i.val / d
    set r := i.val % d
    by_cases h1 : r < t
    · rw [if_pos h1, if_pos h1]; exact adj_spoke _
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : r < 2 * t - 1
      · rw [if_pos h2, if_pos h2]; exact adj_spoke _
      · rw [if_neg h2, if_neg h2]
        by_cases h3 : r < 2 * t - 1 + a
        · rw [if_pos h3, if_pos h3]
          dsimp only
          rw [show q * d + (r - (2 * t - 1) + 1) * k = (q * d + (r - (2 * t - 1)) * k) + k by ring]
          exact adj_inner_step hk0 hkn _
        · rw [if_neg h3, if_neg h3]
          by_cases h4 : (r - (2 * t - 1 + a)) % 2 = 0
          · rw [if_pos h4, if_pos h4]
            exact adj_inner_step hk0 hkn ((q + 1) * d)
          · rw [if_neg h4, if_neg h4]
            exact (adj_inner_step hk0 hkn ((q + 1) * d)).symm
  have hf_outer_step : ∀ i : Fin n,
      (genPetersen n k).Adj (f (false, i)) (f (false, mkFin hn0 (i.val + 1))) := by
    intro i
    dsimp only [f, mkFin_val]
    rcases succ_div_mod_cases hd2 hdn i with ⟨hlt, hq_eq, hr_eq⟩ | ⟨heq, hr0, hq_mod⟩
    · rw [hq_eq, hr_eq]
      set q := i.val / d
      set r := i.val % d
      dsimp only [bandAux]
      by_cases hr1_t : r + 1 < t
      · have hr_t : r < t := by omega
        rw [if_pos hr_t, if_pos hr1_t]
        dsimp only
        rw [show q * d + (r + 1) = (q * d + r) + 1 by omega]
        exact adj_outer_step hn2 _
      · by_cases hr_t : r < t
        · -- Transition r = t - 1 -> r + 1 = t
          have hr_eq_tm1 : r = t - 1 := by omega
          rw [if_pos hr_t, if_neg hr1_t]
          rcases Nat.eq_or_lt_of_le ht1 with ht_eq1 | ht_gt1
          · -- Subcase t = 1: r = 0, r + 1 = 1 < 1 + a
            subst ht_eq1
            have hr0' : r = 0 := by omega
            have h2t : ¬ (r + 1 < 2 * 1 - 1) := by omega
            have h2ta_lt : r + 1 < 2 * 1 - 1 + a := by omega
            rw [if_neg h2t, if_pos h2ta_lt]
            dsimp only
            rw [hr0', show q * d + (0 + 1 - (2 * 1 - 1)) * k = q * d + 0 by simp]
            exact adj_spoke _
          · -- Subcase t >= 2: r + 1 = t < 2 * t - 1
            have h2t : r + 1 < 2 * t - 1 := by omega
            rw [if_pos h2t]
            dsimp only
            rw [hr_eq_tm1, show 2 * t - 2 - (t - 1 + 1) = t - 2 by omega,
              show q * d + (t - 1) = (q * d + (t - 2)) + 1 by omega]
            exact (adj_outer_step hn2 _).symm
        · rw [if_neg hr_t, if_neg hr1_t]
          by_cases hr1_2t : r + 1 < 2 * t - 1
          · have hr_2t : r < 2 * t - 1 := by omega
            rw [if_pos hr_2t, if_pos hr1_2t]
            dsimp only
            rw [show q * d + (2 * t - 2 - r) = (q * d + (2 * t - 2 - (r + 1))) + 1 by omega]
            exact (adj_outer_step hn2 _).symm
          · by_cases hr_2t : r < 2 * t - 1
            · -- Transition r = 2 * t - 2 -> r + 1 = 2 * t - 1
              have hr_eq2 : r = 2 * t - 2 := by omega
              have hr1_2ta : r + 1 < 2 * t - 1 + a := by omega
              rw [if_pos hr_2t, if_neg hr1_2t, if_pos hr1_2ta]
              dsimp only
              rw [hr_eq2, show 2 * t - 2 - (2 * t - 2) = 0 by omega,
                show (2 * t - 2 + 1 - (2 * t - 1)) * k = 0 by
                  rw [show 2 * t - 2 + 1 - (2 * t - 1) = 0 by omega, Nat.zero_mul]]
              exact adj_spoke _
            · rw [if_neg hr_2t, if_neg hr1_2t]
              by_cases hr1_2ta : r + 1 < 2 * t - 1 + a
              · have hr_2ta : r < 2 * t - 1 + a := by omega
                rw [if_pos hr_2ta, if_pos hr1_2ta]
                dsimp only
                rw [show r + 1 - (2 * t - 1) = (r - (2 * t - 1)) + 1 by omega,
                  show q * d + ((r - (2 * t - 1)) + 1) * k = (q * d + (r - (2 * t - 1)) * k) + k by ring]
                exact adj_inner_step hk0 hkn _
              · by_cases hr_2ta : r < 2 * t - 1 + a
                · -- Transition r = 2 * t - 2 + a -> r + 1 = 2 * t - 1 + a
                  have hr_eq3 : r - (2 * t - 1) = a - 1 := by omega
                  have hpar0 : (r + 1 - (2 * t - 1 + a)) % 2 = 0 := by
                    rw [show r + 1 - (2 * t - 1 + a) = 0 by omega]
                  rw [if_pos hr_2ta, if_neg hr1_2ta, if_pos hpar0]
                  dsimp only
                  rw [hr_eq3]
                  have hcongr : ((q * d + (a - 1) * k) + k) % n = ((q + 1) * d) % n := by
                    have hak_step : (a - 1) * k + k = a * k := by
                      have : (a - 1) + 1 = a := by omega
                      calc (a - 1) * k + k = ((a - 1) + 1) * k := by ring
                        _ = a * k := by rw [this]
                    calc
                      ((q * d + (a - 1) * k) + k) % n
                        = (q * d + ((a - 1) * k + k)) % n := congrArg (· % n) (by ring)
                      _ = (q * d + a * k) % n := by rw [hak_step]
                      _ = (q * d + (a * k) % n) % n := (Nat.add_mod_mod _ _ _).symm
                      _ = (q * d + d % n) % n := by rw [hak]
                      _ = (q * d + d) % n := Nat.add_mod_mod _ _ _
                      _ = ((q + 1) * d) % n := congrArg (· % n) (by ring)
                  have hmk : mkFin hn0 ((q * d + (a - 1) * k) + k) = mkFin hn0 ((q + 1) * d) :=
                    (mkFin_eq_iff hn0 _ _).mpr hcongr
                  rw [← hmk]
                  exact adj_inner_step hk0 hkn (q * d + (a - 1) * k)
                · rw [if_neg hr_2ta, if_neg hr1_2ta]
                  by_cases hpar : (r - (2 * t - 1 + a)) % 2 = 0
                  · have hpar2 : (r + 1 - (2 * t - 1 + a)) % 2 ≠ 0 := by omega
                    rw [if_pos hpar, if_neg hpar2]
                    exact adj_inner_step hk0 hkn ((q + 1) * d)
                  · have hpar2 : (r + 1 - (2 * t - 1 + a)) % 2 = 0 := by omega
                    rw [if_neg hpar, if_pos hpar2]
                    exact (adj_inner_step hk0 hkn ((q + 1) * d)).symm
    · -- Wrap-around r = d - 1 -> r' = 0
      rw [hr0]
      set q := i.val / d
      set r := i.val % d
      dsimp only [bandAux]
      have h0_lt_t : 0 < t := by omega
      have hr_ge_t : ¬ (r < t) := by omega
      have hr_ge_2t : ¬ (r < 2 * t - 1) := by omega
      have hr_ge_2ta : ¬ (r < 2 * t - 1 + a) := by omega
      have hpar_even : (r - (2 * t - 1 + a)) % 2 = 0 := by
        have hev : (a + d) % 2 = 0 := Nat.even_iff.mp heven
        omega
      rw [if_pos h0_lt_t, if_neg hr_ge_t, if_neg hr_ge_2t, if_neg hr_ge_2ta, if_pos hpar_even]
      dsimp only
      have hmk : mkFin hn0 ((((i.val + 1) % n) / d) * d + 0) = mkFin hn0 ((q + 1) * d) := by
        rw [Nat.add_zero]
        exact (mkFin_eq_iff hn0 _ _).mpr hq_mod
      rw [hmk]
      exact (adj_spoke _).symm
  have hf_inner_step : ∀ i : Fin n,
      (genPetersen n k).Adj (f (true, i)) (f (true, mkFin hn0 (i.val + k))) := by
    intro i
    dsimp only [f, mkFin_val]
    obtain ⟨hqk, hrk⟩ := div_mul_shift_mod hn0 hdn hdk i.val
    rw [hrk]
    set q := i.val / d
    set q' := ((i.val + k) % n) / d
    set r := i.val % d
    have hfst : (bandAux true q' r).1 = true ∧ (bandAux true q r).1 = true := by
      dsimp only [bandAux]; split_ifs <;> exact ⟨rfl, rfl⟩
    have hsnd : (bandAux true q' r).2 % n = ((bandAux true q r).2 + k) % n := by
      dsimp only [bandAux]
      split_ifs with h1 h2 h3 h4
      · dsimp only
        calc (q' * d + r) % n = ((q * d + k) + r) % n := add_mod_congr_left hqk
          _ = (q * d + r + k) % n := congrArg (· % n) (by ring)
      · dsimp only
        calc (q' * d + (2 * t - 2 - r)) % n = ((q * d + k) + (2 * t - 2 - r)) % n := add_mod_congr_left hqk
          _ = (q * d + (2 * t - 2 - r) + k) % n := congrArg (· % n) (by ring)
      · dsimp only
        calc (q' * d + (r - (2 * t - 1) + 1) * k) % n
            = ((q * d + k) + (r - (2 * t - 1) + 1) * k) % n := add_mod_congr_left hqk
          _ = (q * d + (r - (2 * t - 1) + 1) * k + k) % n := congrArg (· % n) (by ring)
      · dsimp only
        calc ((q' + 1) * d + k) % n = (q' * d + (d + k)) % n := congrArg (· % n) (by ring)
          _ = ((q * d + k) + (d + k)) % n := add_mod_congr_left hqk
          _ = ((q + 1) * d + k + k) % n := congrArg (· % n) (by ring)
      · dsimp only
        calc ((q' + 1) * d) % n = (q' * d + d) % n := congrArg (· % n) (by ring)
          _ = ((q * d + k) + d) % n := add_mod_congr_left hqk
          _ = ((q + 1) * d + k) % n := congrArg (· % n) (by ring)
    have hmk : mkFin hn0 (bandAux true q' r).2 = mkFin hn0 ((bandAux true q r).2 + k) :=
      (mkFin_eq_iff hn0 _ _).mpr hsnd
    change (genPetersen n k).Adj ((bandAux true q r).1, mkFin hn0 (bandAux true q r).2)
      ((bandAux true q' r).1, mkFin hn0 (bandAux true q' r).2)
    rw [hfst.1, hfst.2, hmk]
    exact adj_inner_step hk0 hkn _
  have hf_adj : ∀ {p q : GPVert n}, (genPetersen n k).Adj p q → (genPetersen n k).Adj (f p) (f q) := by
    intro ⟨bp, ip⟩ ⟨bq, iq⟩ ⟨hne, hadj⟩
    cases bp <;> cases bq
    · rcases hadj with h1 | h1
      · have h := hf_outer_step ip
        have hiq : mkFin hn0 (ip.val + 1) = iq := Fin.ext h1
        rwa [hiq] at h
      · have h := (hf_outer_step iq).symm
        have hip : mkFin hn0 (iq.val + 1) = ip := Fin.ext h1
        rwa [hip] at h
    · dsimp at hadj; subst hadj; exact hf_spoke ip
    · dsimp at hadj; subst hadj; exact (hf_spoke ip).symm
    · rcases hadj with h1 | h1
      · have h := hf_inner_step ip
        have hiq : mkFin hn0 (ip.val + k) = iq := Fin.ext h1
        rwa [hiq] at h
      · have h := (hf_inner_step iq).symm
        have hip : mkFin hn0 (iq.val + k) = ip := Fin.ext h1
        rwa [hip] at h
  have hfix : ∀ x ∈ {p : GPVert n | p.2.val % d < t}, f x = x := by
    rintro ⟨b, i⟩ hx
    change i.val % d < t at hx
    dsimp only [f, bandAux]
    rw [if_pos hx]
    ext
    · rfl
    · dsimp [mkFin]
      have hdiv : (i.val / d) * d + i.val % d = i.val := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod i.val d
      rw [hdiv, Nat.mod_eq_of_lt i.isLt]
  refine ⟨⟨f, @hf_adj⟩, ?_, hfix⟩
  ext ⟨b, i⟩
  constructor
  · rintro ⟨⟨bp, ip⟩, h⟩
    change i.val % d < t
    have hi : i.val = (bandAux bp (ip.val / d) (ip.val % d)).2 % n := by
      have := congrArg (fun z => z.2.val) h
      exact this.symm
    rw [hi]
    exact haux_mem bp (ip.val / d) (ip.val % d)
  · intro hx
    exact ⟨(b, i), hfix (b, i) hx⟩

/-- Family II: Sun subgraph `S = I_0 ∪ A` (for ANY subset `A ⊆ U_0`) is a retract whenever
`a + 2 ≤ d`, `Even (a + d)`, `0 < a`, and `(a * k) % n = d % n`.
Constructed cleanly by composing the `t = 1` full-sun retraction from `isRetract_band0`
with leaf-folding `u_i ↦ v_{i + k}` on `U_0 \ A`. -/
theorem isRetract_sun0 {n k d a : ℕ} (hdn : d ∣ n) (hdk : d ∣ k)
    (hk0 : 0 < k) (hkn : k < n) (ha0 : 0 < a) (had2 : a + 2 ≤ d) (heven : Even (a + d))
    (hak : (a * k) % n = d % n) (A : Set (GPVert n))
    (hA : ∀ x ∈ A, x.1 = false ∧ x.2.val % d = 0) :
    IsRetract (genPetersen n k) ({p : GPVert n | p.1 = true ∧ p.2.val % d = 0} ∪ A) := by
  classical
  have hd2 : 2 ≤ d := by omega
  have hn0 : 0 < n := by omega
  have hband := isRetract_band0 (t := 1) le_rfl (by omega) hdn hdk hk0 hkn ha0 (by omega) heven hak
  rcases hband with ⟨ρ₀, hrange₀, hfix₀⟩
  let foldLeaf : GPVert n → GPVert n := fun p =>
    if p.1 = false ∧ p.2.val % d = 0 ∧ p ∉ A then (true, mkFin hn0 (p.2.val + k))
    else p
  let f : GPVert n → GPVert n := fun x => foldLeaf (ρ₀ x)
  have hρ₀_mod : ∀ x : GPVert n, (ρ₀ x).2.val % d = 0 := by
    intro x
    have : ρ₀ x ∈ {p : GPVert n | p.2.val % d < 1} := by
      rw [← hrange₀]; exact ⟨x, rfl⟩
    change (ρ₀ x).2.val % d < 1 at this
    omega
  have hno_outer_sun : ∀ i j : Fin n, i.val % d = 0 → j.val % d = 0 →
      ¬ (genPetersen n k).Adj (false, i) (false, j) := by
    intro i j hi0 hj0 ⟨_, hadj⟩
    dsimp [genPetersen] at hadj
    rcases hadj with h1 | h1
    · have : ((i.val + 1) % n) % d = j.val % d := by rw [h1]
      rw [Nat.mod_mod_of_dvd _ hdn, Nat.add_mod, hi0, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : 1 < d), hj0] at this
      exact absurd this (by decide)
    · have : ((j.val + 1) % n) % d = i.val % d := by rw [h1]
      rw [Nat.mod_mod_of_dvd _ hdn, Nat.add_mod, hj0, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega : 1 < d), hi0] at this
      exact absurd this (by decide)
  have hfold_adj : ∀ {p q : GPVert n}, p.2.val % d = 0 → q.2.val % d = 0 →
      (genPetersen n k).Adj p q → (genPetersen n k).Adj (foldLeaf p) (foldLeaf q) := by
    intro ⟨bp, ip⟩ ⟨bq, iq⟩ hp0 hq0 hadj
    cases bp <;> cases bq
    · exact False.elim (hno_outer_sun ip iq hp0 hq0 hadj)
    · have hipq : ip = iq := hadj.2
      subst hipq
      dsimp only [foldLeaf]
      have htrue_cond : ¬ (true = false ∧ ip.val % d = 0 ∧ (true, ip) ∉ A) := by simp
      rw [if_neg htrue_cond]
      split_ifs with hc
      · have hmk : (true, ip) = (true, mkFin hn0 ip.val) := by
          ext; rfl; simp [mkFin, Nat.mod_eq_of_lt ip.isLt]
        rw [hmk]
        exact (adj_inner_step hk0 hkn ip.val).symm
      · exact hadj
    · have hipq : ip = iq := hadj.2
      subst hipq
      dsimp only [foldLeaf]
      have htrue_cond : ¬ (true = false ∧ ip.val % d = 0 ∧ (true, ip) ∉ A) := by simp
      rw [if_neg htrue_cond]
      split_ifs with hc
      · have hmk : (true, ip) = (true, mkFin hn0 ip.val) := by
          ext; rfl; simp [mkFin, Nat.mod_eq_of_lt ip.isLt]
        rw [hmk]
        exact adj_inner_step hk0 hkn ip.val
      · exact hadj
    · dsimp only [foldLeaf]
      have h1 : ¬ (true = false ∧ ip.val % d = 0 ∧ (true, ip) ∉ A) := by simp
      have h2 : ¬ (true = false ∧ iq.val % d = 0 ∧ (true, iq) ∉ A) := by simp
      rw [if_neg h1, if_neg h2]
      exact hadj
  have hf_adj : ∀ {x y : GPVert n}, (genPetersen n k).Adj x y → (genPetersen n k).Adj (f x) (f y) :=
    fun hxy => hfold_adj (hρ₀_mod _) (hρ₀_mod _) (ρ₀.map_rel hxy)
  have hfix : ∀ x ∈ ({p : GPVert n | p.1 = true ∧ p.2.val % d = 0} ∪ A), f x = x := by
    intro x hx
    have hx_band : x ∈ {p : GPVert n | p.2.val % d < 1} := by
      rcases hx with ⟨_, h0⟩ | hA_mem
      · change x.2.val % d < 1; omega
      · have := (hA x hA_mem).2; change x.2.val % d < 1; omega
    have hρx : ρ₀ x = x := hfix₀ x hx_band
    dsimp only [f]
    rw [hρx]
    dsimp only [foldLeaf]
    rcases hx with ⟨hb, _⟩ | hA_mem
    · rw [if_neg (by simp [hb])]
    · rw [if_neg (fun h => h.2.2 hA_mem)]
  refine ⟨⟨f, @hf_adj⟩, ?_, hfix⟩
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change foldLeaf (ρ₀ y) ∈ {p : GPVert n | p.1 = true ∧ p.2.val % d = 0} ∪ A
    have hy0 : (ρ₀ y).2.val % d = 0 := hρ₀_mod y
    dsimp only [foldLeaf]
    split_ifs with hc
    · left
      refine ⟨rfl, ?_⟩
      dsimp [mkFin]
      rw [Nat.mod_mod_of_dvd _ hdn, Nat.add_mod, hy0, Nat.dvd_iff_mod_eq_zero.mp hdk, Nat.zero_add, Nat.zero_mod]
    · rcases Bool.dichotomy (ρ₀ y).1 with hfalse | htrue
      · right
        by_contra hnotA
        exact hc ⟨hfalse, hy0, hnotA⟩
      · left
        exact ⟨htrue, hy0⟩
  · intro hx
    exact ⟨x, hfix x hx⟩

end GarciaMarcoKnauer


/-!
# Conjecture 4.1 — Part 2A: `X + Y * k` Closed-Walk Rigidity & Odd Prisms 
-/

namespace GarciaMarcoKnauer

/-- Integer modulo `n` packaged as `Fin n`. -/
def intModFin {n : ℕ} (hn0 : 0 < n) (z : ℤ) : Fin n :=
  ⟨(z % (n : ℤ)).toNat, by
    have h0 : 0 ≤ z % (n : ℤ) := Int.emod_nonneg z (by omega)
    have hlt : z % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos z (by omega)
    omega⟩

@[simp]
theorem intModFin_coe {n : ℕ} (hn0 : 0 < n) (z : ℤ) :
    ((intModFin hn0 z).val : ℤ) = z % (n : ℤ) := by
  dsimp [intModFin]
  exact Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))

theorem intModFin_nat {n : ℕ} (hn0 : 0 < n) (x : ℕ) :
    intModFin hn0 (x : ℤ) = mkFin hn0 x := by
  apply Fin.ext
  have : ((intModFin hn0 (x : ℤ)).val : ℤ) = ((mkFin hn0 x).val : ℤ) := by
    rw [intModFin_coe, mkFin_val, Int.natCast_emod]
  exact Int.ofNat.inj this

theorem dvd_sub_of_nat_mod_eq {n a b : ℕ} (h : a % n = b % n) :
    (n : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
  refine ⟨(a / n : ℤ) - (b / n : ℤ), ?_⟩
  have ha := Nat.div_add_mod a n
  have hb := Nat.div_add_mod b n
  have haZ : (n : ℤ) * (a / n : ℤ) + ((a % n : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast ha
  have hbZ : (n : ℤ) * (b / n : ℤ) + ((b % n : ℕ) : ℤ) = (b : ℤ) := by exact_mod_cast hb
  rw [h] at haZ
  linarith

theorem emod_eq_of_dvd_sub {n a b : ℤ} (h : n ∣ (a - b)) :
    a % n = b % n := by
  rcases h with ⟨c, hc⟩
  rw [show a = b + n * c by linarith, Int.add_mul_emod_self_left]

/-- Outer-step signed increment in `{-1, 0, 1}`. -/
def stepDX {n : ℕ} (p q : GPVert n) : ℤ :=
  if p.1 = false ∧ q.1 = false then
    if (p.2.val + 1) % n = q.2.val then 1 else -1
  else 0

/-- Inner-step signed increment in `{-1, 0, 1}` (in units of `k`). -/
def stepDY {n : ℕ} (k : ℕ) (p q : GPVert n) : ℤ :=
  if p.1 = true ∧ q.1 = true then
    if (p.2.val + k) % n = q.2.val then 1 else -1
  else 0

/-- Spoke indicator in `{0, 1}`. -/
def stepSpoke {n : ℕ} (p q : GPVert n) : ℤ :=
  if p.1 ≠ q.1 then 1 else 0

theorem step_accounting {n k : ℕ} (_hn0 : 0 < n) {p q : GPVert n}
    (hadj : (genPetersen n k).Adj p q) :
    |stepDX p q| + |stepDY k p q| + stepSpoke p q = 1 ∧
    (2 : ℤ) ∣ (stepDX p q + stepDY k p q + stepSpoke p q - 1) ∧
    (n : ℤ) ∣ (((q.2.val : ℤ) - (p.2.val : ℤ)) - (stepDX p q + stepDY k p q * (k : ℤ))) ∧
    (stepSpoke p q = 0 → p.1 = q.1) ∧
    0 ≤ stepSpoke p q := by
  rcases p with ⟨bp, ip⟩
  rcases q with ⟨bq, iq⟩
  rcases hadj with ⟨hne, hrel⟩
  cases bp <;> cases bq
  · dsimp [genPetersen] at hrel
    have hsp : stepSpoke (false, ip) (false, iq) = 0 := rfl
    have hdy : stepDY k (false, ip) (false, iq) = 0 := rfl
    by_cases h1 : (ip.val + 1) % n = iq.val
    · have hdx : stepDX (false, ip) (false, iq) = 1 := by simp [stepDX, h1]
      rw [hdx, hdy, hsp]
      refine ⟨by norm_num, ⟨0, by norm_num⟩, ?_, fun _ => rfl, by norm_num⟩
      have hdvd := dvd_sub_of_nat_mod_eq (n := n) (a := iq.val) (b := ip.val + 1)
        (by rw [Nat.mod_eq_of_lt iq.isLt, h1])
      refine dvd_trans hdvd ⟨1, ?_⟩
      push_cast; ring
    · have h2 : (iq.val + 1) % n = ip.val := by
        rcases hrel with h | h; exact absurd h h1; exact h
      have hdx : stepDX (false, ip) (false, iq) = -1 := by simp [stepDX, h1]
      rw [hdx, hdy, hsp]
      refine ⟨by norm_num, ⟨-1, by norm_num⟩, ?_, fun _ => rfl, by norm_num⟩
      have hdvd := dvd_sub_of_nat_mod_eq (n := n) (a := iq.val + 1) (b := ip.val)
        (by rw [h2, Nat.mod_eq_of_lt ip.isLt])
      refine dvd_trans hdvd ⟨1, ?_⟩
      push_cast; ring
  · dsimp [genPetersen] at hrel; subst hrel
    have hdx : stepDX (false, ip) (true, ip) = 0 := rfl
    have hdy : stepDY k (false, ip) (true, ip) = 0 := rfl
    have hsp : stepSpoke (false, ip) (true, ip) = 1 := rfl
    rw [hdx, hdy, hsp]
    exact ⟨by norm_num, ⟨0, by norm_num⟩, by simp, fun h => absurd h one_ne_zero, by norm_num⟩
  · dsimp [genPetersen] at hrel; subst hrel
    have hdx : stepDX (true, ip) (false, ip) = 0 := rfl
    have hdy : stepDY k (true, ip) (false, ip) = 0 := rfl
    have hsp : stepSpoke (true, ip) (false, ip) = 1 := rfl
    rw [hdx, hdy, hsp]
    exact ⟨by norm_num, ⟨0, by norm_num⟩, by simp, fun h => absurd h one_ne_zero, by norm_num⟩
  · dsimp [genPetersen] at hrel
    have hsp : stepSpoke (true, ip) (true, iq) = 0 := rfl
    have hdx : stepDX (true, ip) (true, iq) = 0 := rfl
    by_cases h1 : (ip.val + k) % n = iq.val
    · have hdy : stepDY k (true, ip) (true, iq) = 1 := by simp [stepDY, h1]
      rw [hdx, hdy, hsp]
      refine ⟨by norm_num, ⟨0, by norm_num⟩, ?_, fun _ => rfl, by norm_num⟩
      have hdvd := dvd_sub_of_nat_mod_eq (n := n) (a := iq.val) (b := ip.val + k)
        (by rw [Nat.mod_eq_of_lt iq.isLt, h1])
      refine dvd_trans hdvd ⟨1, ?_⟩
      push_cast; ring
    · have h2 : (iq.val + k) % n = ip.val := by
        rcases hrel with h | h; exact absurd h h1; exact h
      have hdy : stepDY k (true, ip) (true, iq) = -1 := by simp [stepDY, h1]
      rw [hdx, hdy, hsp]
      refine ⟨by norm_num, ⟨-1, by norm_num⟩, ?_, fun _ => rfl, by norm_num⟩
      have hdvd := dvd_sub_of_nat_mod_eq (n := n) (a := iq.val + k) (b := ip.val)
        (by rw [h2, Nat.mod_eq_of_lt ip.isLt])
      refine dvd_trans hdvd ⟨1, ?_⟩
      push_cast; ring

/-- Sum of `L` terms in `{-1, 1}` reaching magnitude `L` has constant sign. -/
private theorem pm_one_sum_eq_length {L : ℕ} (_hL : 1 ≤ L) (f : ℕ → ℤ)
    (hf : ∀ t < L, f t = 1 ∨ f t = -1)
    (hsum : (L : ℤ) ≤ |∑ t ∈ Finset.range L, f t|) :
    (∀ t < L, f t = 1) ∨ (∀ t < L, f t = -1) := by
  by_contra hnot
  have hnot' : (∃ t < L, f t ≠ 1) ∧ (∃ t < L, f t ≠ -1) := by
    constructor
    · by_contra h1; apply hnot; left; intro t ht; by_contra hne; exact h1 ⟨t, ht, hne⟩
    · by_contra h2; apply hnot; right; intro t ht; by_contra hne; exact h2 ⟨t, ht, hne⟩
  rcases hnot' with ⟨⟨t₁, ht₁, h1ne⟩, ⟨t₂, ht₂, h2ne⟩⟩
  have hf1 : f t₁ = -1 := by rcases hf t₁ ht₁ with h | h; exact absurd h h1ne; exact h
  have hf2 : f t₂ = 1 := by rcases hf t₂ ht₂ with h | h; exact h; exact absurd h h2ne
  have hne12 : t₁ ≠ t₂ := fun h => by rw [h] at hf1; omega
  have hmem1 : t₁ ∈ Finset.range L := Finset.mem_range.mpr ht₁
  have hmem2 : t₂ ∈ ((Finset.range L).erase t₁) :=
    Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_range.mpr ht₂⟩
  let rest := ((Finset.range L).erase t₁).erase t₂
  have hsplit : ∑ t ∈ Finset.range L, f t = f t₁ + (f t₂ + ∑ t ∈ rest, f t) := by
    rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
  rw [hsplit, hf1, hf2, show (-1 : ℤ) + (1 + ∑ t ∈ rest, f t) = ∑ t ∈ rest, f t by ring] at hsum
  have hcard : rest.card = L - 2 := by
    dsimp [rest]
    rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1, Finset.card_range]
    omega
  have habs_le : |∑ t ∈ rest, f t| ≤ ∑ t ∈ rest, |f t| := Finset.abs_sum_le_sum_abs _ _
  have hunit : ∀ t ∈ rest, |f t| = 1 := by
    intro t ht
    have htL : t < L := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))
    rcases hf t htL with h | h <;> simp [h]
  have hsum_one : ∑ t ∈ rest, |f t| = (rest.card : ℤ) := by
    rw [Finset.sum_congr rfl hunit, Finset.sum_const, nsmul_one]
  have h2le : 2 ≤ L := by omega
  omega

/-- **Master Closed-Walk Rigidity Lemma (`X + Y * k ≡ 0 mod n`)** -/
theorem odd_closed_walk_rigidity {n k d g a L : ℕ}
    (hd1 : 1 ≤ d) (hg3 : 3 ≤ g) (_hodd_g : Odd g) (hn_eq : n = d * g)
    (_hk0 : 0 < k) (_hkn : k < n) (hdk : d ∣ k)
    (_ha0 : 0 < a) (_hag : a < g) (had : a ≤ d) (heven : Even (a + d))
    (hak : (a * k) % n = d % n)
    (hodd_L : Odd L) (hLg : L ≤ g)
    (w : ℕ → GPVert n) (hw_closed : w L = w 0)
    (hw_adj : ∀ t < L, (genPetersen n k).Adj (w t) (w (t + 1))) :
    L = g ∧ (∀ t ≤ L, (w t).1 = (w 0).1) ∧
    (((w 0).1 = false ∧ d = 1 ∧ ((∀ t < g, stepDX (w t) (w (t + 1)) = 1) ∨
        (∀ t < g, stepDX (w t) (w (t + 1)) = -1))) ∨
     ((w 0).1 = true ∧ ((∀ t < g, stepDY k (w t) (w (t + 1)) = 1) ∨
        (∀ t < g, stepDY k (w t) (w (t + 1)) = -1)))) := by
  have hn0 : 0 < n := by omega
  let X : ℤ := ∑ t ∈ Finset.range L, stepDX (w t) (w (t + 1))
  let Y : ℤ := ∑ t ∈ Finset.range L, stepDY k (w t) (w (t + 1))
  let S : ℤ := ∑ t ∈ Finset.range L, stepSpoke (w t) (w (t + 1))
  have hsum_one : ∑ t ∈ Finset.range L,
      (|stepDX (w t) (w (t + 1))| + |stepDY k (w t) (w (t + 1))| + stepSpoke (w t) (w (t + 1))) = (L : ℤ) := by
    have hcongr : ∀ t ∈ Finset.range L,
        |stepDX (w t) (w (t + 1))| + |stepDY k (w t) (w (t + 1))| + stepSpoke (w t) (w (t + 1)) = 1 :=
      fun t ht => (step_accounting hn0 (hw_adj t (Finset.mem_range.mp ht))).1
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_one]
  have habs_X : |X| ≤ ∑ t ∈ Finset.range L, |stepDX (w t) (w (t + 1))| := Finset.abs_sum_le_sum_abs _ _
  have habs_Y : |Y| ≤ ∑ t ∈ Finset.range L, |stepDY k (w t) (w (t + 1))| := Finset.abs_sum_le_sum_abs _ _
  have hbound : |X| + |Y| + S ≤ (L : ℤ) := by
    have hsplit : ∑ t ∈ Finset.range L,
        (|stepDX (w t) (w (t + 1))| + |stepDY k (w t) (w (t + 1))| + stepSpoke (w t) (w (t + 1))) =
        (∑ t ∈ Finset.range L, |stepDX (w t) (w (t + 1))|) +
        (∑ t ∈ Finset.range L, |stepDY k (w t) (w (t + 1))|) + S := by
      simp only [S, Finset.sum_add_distrib]
    linarith
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun t ht =>
    (step_accounting hn0 (hw_adj t (Finset.mem_range.mp ht))).2.2.2.2
  let bVal : Bool → ℤ := fun b => if b then 1 else 0
  have hS_even : (2 : ℤ) ∣ S := by
    have hdvd : (2 : ℤ) ∣ ∑ t ∈ Finset.range L,
        (stepSpoke (w t) (w (t + 1)) - (bVal (w (t + 1)).1 - bVal (w t).1)) := by
      refine Finset.dvd_sum fun t _ => ?_
      dsimp [stepSpoke, bVal]
      cases (w t).1 <;> cases (w (t + 1)).1 <;> norm_num
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun t => bVal (w t).1) L, hw_closed, sub_self,
      sub_zero] at hdvd
    exact hdvd
  have hXY_odd : ¬ ((2 : ℤ) ∣ (X + Y)) := by
    have hdvd_tot : (2 : ℤ) ∣ ∑ t ∈ Finset.range L,
        (stepDX (w t) (w (t + 1)) + stepDY k (w t) (w (t + 1)) + stepSpoke (w t) (w (t + 1)) - 1) :=
      Finset.dvd_sum fun t ht => (step_accounting hn0 (hw_adj t (Finset.mem_range.mp ht))).2.1
    have hsum_rew : ∑ t ∈ Finset.range L,
        (stepDX (w t) (w (t + 1)) + stepDY k (w t) (w (t + 1)) + stepSpoke (w t) (w (t + 1)) - 1) =
        (X + Y) + S - (L : ℤ) := by
      simp only [X, Y, S, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
      ring
    rw [hsum_rew] at hdvd_tot
    intro hXY_even
    have hL_even : (2 : ℤ) ∣ (L : ℤ) := by
      have h1 : (2 : ℤ) ∣ ((X + Y) + S) := dvd_add hXY_even hS_even
      have h2 := dvd_sub h1 hdvd_tot
      simpa using h2
    rcases hodd_L with ⟨m, hm⟩
    rcases hL_even with ⟨q, hq⟩
    omega
  have hn_dvd_XYk : (n : ℤ) ∣ (X + Y * (k : ℤ)) := by
    have hdvd : (n : ℤ) ∣ ∑ t ∈ Finset.range L,
        (((w (t + 1)).2.val : ℤ) - ((w t).2.val : ℤ) -
          (stepDX (w t) (w (t + 1)) + stepDY k (w t) (w (t + 1)) * (k : ℤ))) :=
      Finset.dvd_sum fun t ht => (step_accounting hn0 (hw_adj t (Finset.mem_range.mp ht))).2.2.1
    have htel : ∑ t ∈ Finset.range L, (((w (t + 1)).2.val : ℤ) - ((w t).2.val : ℤ)) = 0 := by
      rw [Finset.sum_range_sub (fun t => ((w t).2.val : ℤ)) L, hw_closed, sub_self]
    have hrew : ∑ t ∈ Finset.range L,
        (((w (t + 1)).2.val : ℤ) - ((w t).2.val : ℤ) -
          (stepDX (w t) (w (t + 1)) + stepDY k (w t) (w (t + 1)) * (k : ℤ))) =
        -(X + Y * (k : ℤ)) := by
      rw [Finset.sum_sub_distrib, htel, zero_sub, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hrew] at hdvd
    exact dvd_neg.mp hdvd
  have hn_dvd_ak_d : (n : ℤ) ∣ ((a : ℤ) * (k : ℤ) - (d : ℤ)) := by
    have hdvd := dvd_sub_of_nat_mod_eq hak
    simpa using hdvd
  have hg_dvd_Y_of_X0 : X = 0 → (g : ℤ) ∣ Y := by
    intro hX0
    have hYk : (n : ℤ) ∣ Y * (k : ℤ) := by simpa [hX0] using hn_dvd_XYk
    have h1 : (n : ℤ) ∣ (a : ℤ) * (Y * (k : ℤ)) := dvd_mul_of_dvd_right hYk (a : ℤ)
    have h2 : (n : ℤ) ∣ Y * ((a : ℤ) * (k : ℤ) - (d : ℤ)) := dvd_mul_of_dvd_right hn_dvd_ak_d Y
    have h3 : (n : ℤ) ∣ (d : ℤ) * Y := by
      have hdiff := dvd_sub h1 h2
      have hring : (a : ℤ) * (Y * (k : ℤ)) - Y * ((a : ℤ) * (k : ℤ) - (d : ℤ)) = (d : ℤ) * Y := by ring
      rwa [hring] at hdiff
    have hn_cast : (n : ℤ) = (d : ℤ) * (g : ℤ) := by exact_mod_cast hn_eq
    rw [hn_cast] at h3
    exact (mul_dvd_mul_iff_left (by omega : (d : ℤ) ≠ 0)).mp h3
  have hS0 : S = 0 := by
    by_contra hSne
    rcases hS_even with ⟨mS, hmS⟩
    have hS_ge2 : 2 ≤ S := by omega
    have hd_dvd_X : (d : ℤ) ∣ X := by
      have hd_n : (d : ℤ) ∣ (n : ℤ) := ⟨g, by exact_mod_cast hn_eq⟩
      have hd_k : (d : ℤ) ∣ (k : ℤ) := by exact_mod_cast hdk
      have hd_XYk : (d : ℤ) ∣ (X + Y * (k : ℤ)) := dvd_trans hd_n hn_dvd_XYk
      have hd_Yk : (d : ℤ) ∣ Y * (k : ℤ) := dvd_mul_of_dvd_right hd_k Y
      simpa using dvd_sub hd_XYk hd_Yk
    rcases hd_dvd_X with ⟨c, hX_eq⟩
    by_cases hc0 : c = 0
    · have hX0 : X = 0 := by rw [hX_eq, hc0, mul_zero]
      rcases hg_dvd_Y_of_X0 hX0 with ⟨mY, hmY⟩
      have hmY_ne : mY ≠ 0 := by
        intro h0; apply hXY_odd; rw [hX0, hmY, h0, mul_zero, add_zero]; exact ⟨0, rfl⟩
      have habsY : (g : ℤ) ≤ |Y| := by
        rw [hmY, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ g)]
        have : 1 ≤ |mY| := Int.one_le_abs hmY_ne
        nlinarith
      have : (g : ℤ) + 2 ≤ (L : ℤ) := by linarith [abs_nonneg X]
      omega
    · have h1 : (n : ℤ) ∣ (a : ℤ) * (X + Y * (k : ℤ)) := dvd_mul_of_dvd_right hn_dvd_XYk (a : ℤ)
      have h2 : (n : ℤ) ∣ Y * ((a : ℤ) * (k : ℤ) - (d : ℤ)) := dvd_mul_of_dvd_right hn_dvd_ak_d Y
      have h3 : (n : ℤ) ∣ (d : ℤ) * ((a : ℤ) * c + Y) := by
        have hdiff := dvd_sub h1 h2
        have hring : (a : ℤ) * ((d : ℤ) * c + Y * (k : ℤ)) - Y * ((a : ℤ) * (k : ℤ) - (d : ℤ)) =
            (d : ℤ) * ((a : ℤ) * c + Y) := by ring
        rw [hX_eq, hring] at hdiff
        exact hdiff
      have hn_cast : (n : ℤ) = (d : ℤ) * (g : ℤ) := by exact_mod_cast hn_eq
      rw [hn_cast] at h3
      have hg_dvd : (g : ℤ) ∣ ((a : ℤ) * c + Y) :=
        (mul_dvd_mul_iff_left (by omega : (d : ℤ) ≠ 0)).mp h3
      rcases hg_dvd with ⟨m, hm⟩
      have hY_eq : Y = (g : ℤ) * m - (a : ℤ) * c := by linarith
      have hm_ne : m ≠ 0 := by
        intro hm0
        apply hXY_odd
        rw [hX_eq, hY_eq, hm0, mul_zero, zero_sub]
        rcases heven with ⟨r_ev, hr_ev⟩
        refine ⟨c * ((r_ev : ℤ) - (a : ℤ)), ?_⟩
        have hda : (d : ℤ) - (a : ℤ) = 2 * ((r_ev : ℤ) - (a : ℤ)) := by omega
        calc (d : ℤ) * c - (a : ℤ) * c = ((d : ℤ) - (a : ℤ)) * c := by ring
          _ = 2 * (c * ((r_ev : ℤ) - (a : ℤ))) := by rw [hda]; ring
      have hm_abs : 1 ≤ |m| := Int.one_le_abs hm_ne
      have htri : |(g : ℤ) * m| ≤ |Y| + |(a : ℤ) * c| := by
        have : (g : ℤ) * m = Y + (a : ℤ) * c := by linarith
        rw [this]
        exact abs_add_le Y ((a : ℤ) * c)
      have habs_gm : (g : ℤ) ≤ |(g : ℤ) * m| := by
        rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ g)]
        nlinarith
      have habs_ac : |(a : ℤ) * c| = (a : ℤ) * |c| := by
        rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ a)]
      have habs_dc : |X| = (d : ℤ) * |c| := by
        rw [hX_eq, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ d)]
      have hda_nonneg : 0 ≤ ((d : ℤ) - (a : ℤ)) * |c| :=
        mul_nonneg (by omega) (abs_nonneg c)
      have hXY_ge_g : (g : ℤ) ≤ |X| + |Y| := by linarith
      have : (g : ℤ) + 2 ≤ (L : ℤ) := by linarith
      omega
  have hsp_each : ∀ t < L, stepSpoke (w t) (w (t + 1)) = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun t ht =>
      (step_accounting hn0 (hw_adj t (Finset.mem_range.mp ht))).2.2.2.2)).mp hS0
    intro t ht
    exact hall t (Finset.mem_range.mpr ht)
  have hlayer : ∀ t ≤ L, (w t).1 = (w 0).1 := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro htL
      have hstep := (step_accounting hn0 (hw_adj t (by omega))).2.2.2.1 (hsp_each t (by omega))
      rw [← hstep, ih (by omega)]
  have hL_pos : 1 ≤ L := by rcases hodd_L with ⟨m, hm⟩; omega
  rcases Bool.dichotomy (w 0).1 with hfalse | htrue
  · have hY0 : Y = 0 := Finset.sum_eq_zero fun t ht => by
      have htL := Finset.mem_range.mp ht
      simp [stepDY, hlayer t (by omega), hfalse]
    have hn_X : (n : ℤ) ∣ X := by simpa [hY0] using hn_dvd_XYk
    rcases hn_X with ⟨mX, hmX⟩
    have hmX_ne : mX ≠ 0 := by
      intro h0; apply hXY_odd; rw [hmX, h0, mul_zero, hY0, add_zero]; exact ⟨0, rfl⟩
    have hn_le_absX : (n : ℤ) ≤ |X| := by
      rw [hmX, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ n)]
      have : 1 ≤ |mX| := Int.one_le_abs hmX_ne
      nlinarith
    have hn_le_L : n ≤ L := by
      have : (n : ℤ) ≤ (L : ℤ) := by linarith [abs_nonneg Y]
      exact_mod_cast this
    have hd_eq1 : d = 1 := by
      rw [hn_eq] at hn_le_L
      by_contra hd_ne
      have hd2 : 2 ≤ d := by omega
      have : 2 * g ≤ d * g := Nat.mul_le_mul_right g hd2
      omega
    have hL_eq_g : L = g := by rw [hn_eq, hd_eq1, Nat.one_mul] at hn_le_L; omega
    subst L
    have hX_ge_g : (g : ℤ) ≤ |X| := by
      have hn_eq_g : n = g := by rw [hn_eq, hd_eq1, Nat.one_mul]
      rwa [← hn_eq_g]
    have hdx_pm : ∀ t < g, stepDX (w t) (w (t + 1)) = 1 ∨ stepDX (w t) (w (t + 1)) = -1 := by
      intro t ht
      have h0 := hlayer t (by omega)
      have h1 := hlayer (t + 1) (by omega)
      rw [hfalse] at h0 h1
      dsimp [stepDX]
      rw [if_pos ⟨h0, h1⟩]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    exact ⟨rfl, hlayer, Or.inl ⟨hfalse, hd_eq1, pm_one_sum_eq_length hL_pos _ hdx_pm hX_ge_g⟩⟩
  · have hX0 : X = 0 := Finset.sum_eq_zero fun t ht => by
      have htL := Finset.mem_range.mp ht
      simp [stepDX, hlayer t (by omega), htrue]
    rcases hg_dvd_Y_of_X0 hX0 with ⟨mY, hmY⟩
    have hmY_ne : mY ≠ 0 := by
      intro h0; apply hXY_odd; rw [hX0, hmY, h0, mul_zero, add_zero]; exact ⟨0, rfl⟩
    have hg_le_absY : (g : ℤ) ≤ |Y| := by
      rw [hmY, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ g)]
      have : 1 ≤ |mY| := Int.one_le_abs hmY_ne
      nlinarith
    have hL_eq_g : L = g := by
      have : (g : ℤ) ≤ (L : ℤ) := by linarith [abs_nonneg X]
      omega
    subst L
    have hdy_pm : ∀ t < g, stepDY k (w t) (w (t + 1)) = 1 ∨ stepDY k (w t) (w (t + 1)) = -1 := by
      intro t ht
      have h0 := hlayer t (by omega)
      have h1 := hlayer (t + 1) (by omega)
      rw [htrue] at h0 h1
      dsimp [stepDY]
      rw [if_pos ⟨h0, h1⟩]
      split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    exact ⟨rfl, hlayer, Or.inr ⟨htrue, pm_one_sum_eq_length hL_pos _ hdy_pm hg_le_absY⟩⟩

/-- Helper: stepping monotonically by `ε * step` (`ε ∈ {1, -1}`) along `w` gives explicit index formula. -/
theorem walk_const_step_formula {n : ℕ} (hn0 : 0 < n) (step : ℕ)
    (w : ℕ → GPVert n) (g : ℕ) (ε : ℤ)
    (hlayer : ∀ t ≤ g, (w t).1 = (w 0).1)
    (hstep : ∀ t < g, (n : ℤ) ∣ (((w (t + 1)).2.val : ℤ) - ((w t).2.val : ℤ) - ε * (step : ℤ))) :
    ∀ t ≤ g, w t = ((w 0).1, intModFin hn0 (((w 0).2.val : ℤ) + ε * (t : ℤ) * (step : ℤ))) := by
  intro t
  induction t with
  | zero =>
    intro h0
    ext
    · exact hlayer 0 h0
    · apply Int.ofNat.inj
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, intModFin_coe]
      have hlt : ((w 0).2.val : ℤ) < (n : ℤ) := by exact_mod_cast (w 0).2.isLt
      simp [Int.emod_eq_of_lt (by omega) hlt]
  | succ t ih =>
    intro ht
    have iht := ih (by omega)
    have hwt : ((w t).2.val : ℤ) % (n : ℤ) = (((w 0).2.val : ℤ) + ε * (t : ℤ) * (step : ℤ)) % (n : ℤ) := by
      have hval : ((w t).2.val : ℤ) = ((intModFin hn0 (((w 0).2.val : ℤ) + ε * (t : ℤ) * (step : ℤ))).val : ℤ) :=
        congrArg (fun p => (p.2.val : ℤ)) iht
      rw [intModFin_coe] at hval
      have hlt : ((w t).2.val : ℤ) < (n : ℤ) := by exact_mod_cast (w t).2.isLt
      rw [Int.emod_eq_of_lt (by omega) hlt, hval]
    have hdvd2 : (n : ℤ) ∣ (((w t).2.val : ℤ) - (((w 0).2.val : ℤ) + ε * (t : ℤ) * (step : ℤ))) := by
      rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hwt, sub_self, Int.zero_emod]
    have hdvd1 := hstep t (by omega)
    have hdvd3 := dvd_add hdvd1 hdvd2
    have hring : (((w (t + 1)).2.val : ℤ) - ((w t).2.val : ℤ) - ε * (step : ℤ)) +
        (((w t).2.val : ℤ) - (((w 0).2.val : ℤ) + ε * (t : ℤ) * (step : ℤ))) =
        ((w (t + 1)).2.val : ℤ) - (((w 0).2.val : ℤ) + ε * ((t + 1 : ℕ) : ℤ) * (step : ℤ)) := by
      push_cast; ring
    rw [hring] at hdvd3
    ext
    · exact hlayer (t + 1) ht
    · apply Int.ofNat.inj
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, intModFin_coe]
      have hlt : ((w (t + 1)).2.val : ℤ) < (n : ℤ) := by exact_mod_cast (w (t + 1)).2.isLt
      rw [← emod_eq_of_dvd_sub hdvd3, Int.emod_eq_of_lt (by omega) hlt]

/-- **Complete Proof of Conjecture 4.1 for Odd Prisms `G(n, 1)` (`d = 1`, `3 ≤ n`, `Odd n`)** -/
theorem isRetract_odd_prism {n : ℕ} (hn3 : 3 ≤ n) (hodd : Odd n)
    (φ : genPetersen n 1 →g genPetersen n 1) :
    IsRetract (genPetersen n 1) (Set.range φ) := by
  have hn0 : 0 < n := by omega
  have hrim : ∀ b_in : Bool,
      (φ '' {p : GPVert n | p.1 = b_in}) = {p : GPVert n | p.1 = (φ (b_in, ⟨0, hn0⟩)).1} := by
    intro b_in
    let w : ℕ → GPVert n := fun t => φ (b_in, mkFin hn0 t)
    have hw_closed : w n = w 0 := by dsimp [w, mkFin]; simp
    have hw_adj : ∀ t < n, (genPetersen n 1).Adj (w t) (w (t + 1)) := by
      intro t _
      apply φ.map_rel
      cases b_in
      · exact adj_outer_step (by omega) t
      · exact adj_inner_step (by decide) (by omega) t
    have hrig := odd_closed_walk_rigidity (n := n) (k := 1) (d := 1) (g := n) (a := 1) (L := n)
      le_rfl hn3 hodd (Nat.one_mul n).symm (by decide) (by omega) (one_dvd 1)
      (by decide) (by omega) le_rfl ⟨1, rfl⟩ rfl
      hodd le_rfl w hw_closed hw_adj
    rcases hrig with ⟨_, hlayer, hcases⟩
    have hw0_eq : w 0 = φ (b_in, ⟨0, hn0⟩) := rfl
    obtain ⟨ε, hε, hform⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
        ∀ t ≤ n, w t = ((w 0).1, intModFin hn0 (((w 0).2.val : ℤ) + ε * (t : ℤ) * ((1 : ℕ) : ℤ))) := by
      rcases hcases with ⟨hf, _, hdx⟩ | ⟨htr, hdy⟩
      · rcases hdx with hpos | hneg
        · refine ⟨1, Or.inl rfl, walk_const_step_formula hn0 1 w n 1 hlayer fun t ht => ?_⟩
          have hacc := (step_accounting hn0 (hw_adj t ht)).2.2.1
          have hdy0 : stepDY 1 (w t) (w (t + 1)) = 0 := by
            simp [stepDY, (hlayer t (by omega)).trans hf]
          rw [hpos t ht, hdy0] at hacc
          simpa using hacc
        · refine ⟨-1, Or.inr rfl, walk_const_step_formula hn0 1 w n (-1) hlayer fun t ht => ?_⟩
          have hacc := (step_accounting hn0 (hw_adj t ht)).2.2.1
          have hdy0 : stepDY 1 (w t) (w (t + 1)) = 0 := by
            simp [stepDY, (hlayer t (by omega)).trans hf]
          rw [hneg t ht, hdy0] at hacc
          simpa [sub_eq_add_neg, add_assoc] using hacc
      · rcases hdy with hpos | hneg
        · refine ⟨1, Or.inl rfl, walk_const_step_formula hn0 1 w n 1 hlayer fun t ht => ?_⟩
          have hacc := (step_accounting hn0 (hw_adj t ht)).2.2.1
          have hdx0 : stepDX (w t) (w (t + 1)) = 0 := by
            simp [stepDX, (hlayer t (by omega)).trans htr]
          rw [hdx0, hpos t ht] at hacc
          simpa using hacc
        · refine ⟨-1, Or.inr rfl, walk_const_step_formula hn0 1 w n (-1) hlayer fun t ht => ?_⟩
          have hacc := (step_accounting hn0 (hw_adj t ht)).2.2.1
          have hdx0 : stepDX (w t) (w (t + 1)) = 0 := by
            simp [stepDX, (hlayer t (by omega)).trans htr]
          rw [hdx0, hneg t ht] at hacc
          simpa [sub_eq_add_neg, add_assoc] using hacc
    ext ⟨b, j⟩
    constructor
    · rintro ⟨⟨bp, ip⟩, hbp, hφeq⟩
      change bp = b_in at hbp
      subst bp
      change b = (φ (b_in, ⟨0, hn0⟩)).1
      have hi_eq : (b_in, ip) = (b_in, mkFin hn0 ip.val) := by
        ext; rfl; simp [mkFin, Nat.mod_eq_of_lt ip.isLt]
      have hb_eq : (φ (b_in, ip)).1 = b := congrArg Prod.fst hφeq
      rw [← hb_eq, hi_eq, ← hw0_eq]
      exact hlayer ip.val (by omega)
    · intro hbj
      change b = (φ (b_in, ⟨0, hn0⟩)).1 at hbj
      rw [← hw0_eq] at hbj
      let c0 := (w 0).2.val
      let t : ℕ := if ε = 1 then (j.val + n - c0) % n else (c0 + n - j.val) % n
      have ht_lt : t < n := by dsimp [t]; split_ifs <;> exact Nat.mod_lt _ hn0
      refine ⟨(b_in, mkFin hn0 t), rfl, ?_⟩
      change w t = (b, j)
      rw [hform t (by omega)]
      ext
      · exact hbj.symm
      · apply Int.ofNat.inj
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, intModFin_coe]
        have hj_lt := j.isLt
        have hc0_lt := (w 0).2.isLt
        rcases hε with h1 | h1
        · have ht_val : t = (j.val + n - c0) % n := by dsimp [t]; rw [if_pos h1]
          rw [h1, ht_val]
          have hdvd1 : (n : ℤ) ∣ ((((j.val + n - c0) % n : ℕ) : ℤ) - ((j.val : ℤ) + (n : ℤ) - (c0 : ℤ))) := by
            have hd := dvd_sub_of_nat_mod_eq (n := n) (a := (j.val + n - c0) % n) (b := j.val + n - c0)
              (Nat.mod_mod _ _)
            refine dvd_trans hd ⟨1, ?_⟩
            omega
          have hdvd2 : (n : ℤ) ∣ (((c0 : ℤ) + 1 * (((j.val + n - c0) % n : ℕ) : ℤ) * ((1 : ℕ) : ℤ)) - (j.val : ℤ)) := by
            rcases hdvd1 with ⟨q, hq⟩
            refine ⟨q + 1, ?_⟩
            push_cast at hq ⊢; linarith
          rw [emod_eq_of_dvd_sub hdvd2, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj_lt)]
        · have ht_val : t = (c0 + n - j.val) % n := by dsimp [t]; rw [if_neg (by rw [h1]; decide)]
          rw [h1, ht_val]
          have hdvd1 : (n : ℤ) ∣ ((((c0 + n - j.val) % n : ℕ) : ℤ) - ((c0 : ℤ) + (n : ℤ) - (j.val : ℤ))) := by
            have hd := dvd_sub_of_nat_mod_eq (n := n) (a := (c0 + n - j.val) % n) (b := c0 + n - j.val)
              (Nat.mod_mod _ _)
            refine dvd_trans hd ⟨1, ?_⟩
            omega
          have hdvd2 : (n : ℤ) ∣ (((c0 : ℤ) + (-1) * (((c0 + n - j.val) % n : ℕ) : ℤ) * ((1 : ℕ) : ℤ)) - (j.val : ℤ)) := by
            rcases hdvd1 with ⟨q, hq⟩
            refine ⟨-q - 1, ?_⟩
            push_cast at hq ⊢; linarith
          rw [emod_eq_of_dvd_sub hdvd2, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj_lt)]
  have hunion : Set.range φ = (φ '' {p | p.1 = false}) ∪ (φ '' {p | p.1 = true}) := by
    ext y
    constructor
    · rintro ⟨⟨b, i⟩, rfl⟩
      cases b
      · exact Or.inl ⟨(false, i), rfl, rfl⟩
      · exact Or.inr ⟨(true, i), rfl, rfl⟩
    · rintro (⟨x, _, rfl⟩ | ⟨x, _, rfl⟩) <;> exact ⟨x, rfl⟩
  rw [hunion, hrim false, hrim true]
  rcases Bool.dichotomy (φ (false, ⟨0, hn0⟩)).1 with hb0 | hb0 <;>
    rcases Bool.dichotomy (φ (true, ⟨0, hn0⟩)).1 with hb1 | hb1
  · rw [hb0, hb1, Set.union_self]
    exact isRetract_prism_outer hn3
  · rw [hb0, hb1]
    have huniv : ({p : GPVert n | p.1 = false} ∪ {p : GPVert n | p.1 = true}) = Set.univ := by
      ext ⟨b, _⟩; cases b <;> simp
    rw [huniv]; exact isRetract_univ _
  · rw [hb0, hb1]
    have huniv : ({p : GPVert n | p.1 = true} ∪ {p : GPVert n | p.1 = false}) = Set.univ := by
      ext ⟨b, _⟩; cases b <;> simp
    rw [huniv]; exact isRetract_univ _
  · rw [hb0, hb1, Set.union_self]
    exact isRetract_prism_inner hn3

end GarciaMarcoKnauer


/-!
# Conjecture 4.1 — Part 2B: `coordL`, Lemma 1, and Lemma 2 
-/

namespace GarciaMarcoKnauer

/-- Canonical `λ`-coordinate on `GPVert n` (`n = d * g`): `coordL d a g i = ((i / d) * a) % g`. -/
def coordL {n : ℕ} (d a g : ℕ) (i : Fin n) : ℤ :=
  ((((i.val / d) * a) % g : ℕ) : ℤ)

theorem hak_div_mod_g {n k d g a : ℕ} (hd1 : 1 ≤ d) (hg3 : 3 ≤ g) (hn_eq : n = d * g)
    (hdk : d ∣ k) (hak : (a * k) % n = d % n) :
    (a * (k / d)) % g = 1 := by
  have hd_lt_n : d < n := by
    rw [hn_eq]
    calc d = d * 1 := (Nat.mul_one d).symm
      _ < d * 3 := Nat.mul_lt_mul_of_pos_left (by decide) (by omega)
      _ ≤ d * g := Nat.mul_le_mul_left d hg3
  have hak' : (a * k) % (d * g) = d := by
    rw [← hn_eq, hak, Nat.mod_eq_of_lt hd_lt_n]
  have hk_eq : k = d * (k / d) := (Nat.mul_div_cancel' hdk).symm
  have hmul : a * k = d * (a * (k / d)) := by
    conv_lhs => rw [hk_eq]
    ring
  rw [hmul, Nat.mul_mod_mul_left] at hak'
  have h1 : d * ((a * (k / d)) % g) = d * 1 := by rw [hak', Nat.mul_one]
  exact Nat.eq_of_mul_eq_mul_left (by omega) h1

theorem dvd_emod_sub_self (a n : ℤ) : n ∣ (a % n - a) := by
  rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]

theorem coordL_shift_k {n k d g a : ℕ} (hd1 : 1 ≤ d) (hg3 : 3 ≤ g) (hn_eq : n = d * g)
    (hdk : d ∣ k) (hak : (a * k) % n = d % n) (i : Fin n) :
    (g : ℤ) ∣ (coordL d a g (mkFin i.pos (i.val + k)) - (coordL d a g i + 1)) := by
  have hn0 : 0 < n := i.pos
  have hdn : d ∣ n := ⟨g, hn_eq⟩
  obtain ⟨hqk, _⟩ := div_mul_shift_mod hn0 hdn hdk i.val
  let q' := ((i.val + k) % n) / d
  let q := i.val / d
  have hk_eq : k = d * (k / d) := (Nat.mul_div_cancel' hdk).symm
  have hq_mod : q' % g = (q + k / d) % g := by
    have h1 : (d * q') % (d * g) = (d * (q + k / d)) % (d * g) := by
      rw [← hn_eq, show d * q' = q' * d by ring,
        show d * (q + k / d) = q * d + d * (k / d) by ring, ← hk_eq]
      exact hqk
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  have ha_inv := hak_div_mod_g hd1 hg3 hn_eq hdk hak
  have hmod_g : (q' * a) % g = (q * a + 1) % g := by
    calc (q' * a) % g = ((q' % g) * a) % g := by conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (((q + k / d) % g) * a) % g := by rw [hq_mod]
      _ = ((q + k / d) * a) % g := by conv_lhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (q * a + a * (k / d)) % g := congrArg (· % g) (by ring)
      _ = (q * a + (a * (k / d)) % g) % g := (Nat.add_mod_mod _ _ _).symm
      _ = (q * a + 1) % g := by rw [ha_inv]
  have hdvd := dvd_sub_of_nat_mod_eq (n := g) (a := (q' * a) % g) (b := (q * a) % g + 1) (by
    rw [Nat.mod_mod, hmod_g, Nat.mod_add_mod])
  simpa [coordL, mkFin_val, q', q] using hdvd

theorem coordL_shift_d {n d g a : ℕ} (hd1 : 1 ≤ d) (_hg3 : 3 ≤ g) (hn_eq : n = d * g)
    (i : Fin n) :
    (g : ℤ) ∣ (coordL d a g (mkFin i.pos (i.val + d)) - (coordL d a g i + (a : ℤ))) := by
  have hn0 : 0 < n := i.pos
  have hdn : d ∣ n := ⟨g, hn_eq⟩
  obtain ⟨hqd, _⟩ := div_mul_shift_mod hn0 hdn (dvd_refl d) i.val
  let q' := ((i.val + d) % n) / d
  let q := i.val / d
  have hq_mod : q' % g = (q + 1) % g := by
    have h1 : (d * q') % (d * g) = (d * (q + 1)) % (d * g) := by
      rw [← hn_eq, show d * q' = q' * d by ring, show d * (q + 1) = q * d + d by ring]
      exact hqd
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  have hmod_g : (q' * a) % g = (q * a + a) % g := by
    calc (q' * a) % g = ((q' % g) * a) % g := by conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (((q + 1) % g) * a) % g := by rw [hq_mod]
      _ = ((q + 1) * a) % g := by conv_lhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (q * a + a) % g := congrArg (· % g) (by ring)
  have hdvd := dvd_sub_of_nat_mod_eq (n := g) (a := (q' * a) % g) (b := (q * a) % g + a) (by
    rw [Nat.mod_mod, hmod_g, Nat.mod_add_mod])
  simpa [coordL, mkFin_val, q', q] using hdvd

theorem coordL_outer_lt {n d a g : ℕ} (hd2 : 2 ≤ d) (hdn : d ∣ n) (hn0 : 0 < n)
    (i : Fin n) (hlt : i.val % d + 1 < d) :
    coordL d a g (mkFin hn0 (i.val + 1)) = coordL d a g i := by
  rcases succ_div_mod_cases hd2 hdn i with ⟨_, hq_eq, _⟩ | ⟨heq, _, _⟩
  · unfold coordL; rw [mkFin_val, hq_eq]
  · omega

/-- Every index `i : Fin n` lies on the inner `g`-cycle starting at `i.val % d`,
specifically `i = mkFin hn0 (i.val % d + (((i.val / d) * a) % g) * k)`. -/
theorem index_eq_inner_step {n k d g a : ℕ} (hd1 : 1 ≤ d) (hg3 : 3 ≤ g) (hn_eq : n = d * g)
    (hdk : d ∣ k) (hak : (a * k) % n = d % n) (i : Fin n) :
    i = mkFin i.pos (i.val % d + (((i.val / d) * a) % g) * k) := by
  have hn0 : 0 < n := i.pos
  have hd_lt_n : d < n := by
    rw [hn_eq]
    calc d = d * 1 := (Nat.mul_one d).symm
      _ < d * 3 := Nat.mul_lt_mul_of_pos_left (by decide) (by omega)
      _ ≤ d * g := Nat.mul_le_mul_left d hg3
  have hak' : (a * k) % n = d := by rwa [Nat.mod_eq_of_lt hd_lt_n] at hak
  have hgk_mod : (g * k) % n = 0 := by
    have hk_eq : k = d * (k / d) := (Nat.mul_div_cancel' hdk).symm
    have hmul : g * k = n * (k / d) := by
      conv_lhs => rw [hk_eq]
      rw [hn_eq]; ring
    rw [hmul, Nat.mul_mod_right]
  let q := i.val / d
  let r := i.val % d
  let m := (q * a) % g
  have hqa : g * ((q * a) / g) + m = q * a := Nat.div_add_mod (q * a) g
  have hmk_congr : (m * k) % n = (q * d) % n := by
    have h1 : (q * (a * k)) % n = (q * d) % n := by
      rw [Nat.mul_mod q (a * k), hak', ← Nat.mod_eq_of_lt hd_lt_n, ← Nat.mul_mod, Nat.mod_eq_of_lt hd_lt_n]
    have h2 : q * (a * k) = (q * a) * k := by ring
    rw [h2, ← hqa] at h1
    have h3 : ((g * ((q * a) / g) + m) * k) % n = (m * k) % n := by
      rw [show (g * ((q * a) / g) + m) * k = ((q * a) / g) * (g * k) + m * k by ring,
        Nat.add_mod, Nat.mul_mod ((q * a) / g), hgk_mod, Nat.mul_zero, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
    rwa [h3] at h1
  apply Fin.ext
  rw [mkFin_val]
  calc i.val = (r + q * d) % n := by
        have hdiv : d * q + r = i.val := Nat.div_add_mod i.val d
        rw [show r + q * d = i.val by linarith, Nat.mod_eq_of_lt i.isLt]
    _ = (r + (q * d) % n) % n := (Nat.add_mod_mod _ _ _).symm
    _ = (r + (m * k) % n) % n := by rw [← hmk_congr]
    _ = (r + m * k) % n := Nat.add_mod_mod _ _ _

/-- **Lemma 1 (Inner Cycle Homomorphism Structure & Spoke Support, `d ≥ 2`):**
Packs the cycle-map `σ : ℕ → ℕ` (`σ r < d`), signs `ε : ℕ → ℤ` (`ε r ∈ {1, -1}`),
inner-layer preservation, `coordL` step laws, surjectivity on `I_{σ r}`, and spoke support. -/
theorem lemma1_inner_and_spokes {n k d g a : ℕ}
    (hd2 : 2 ≤ d) (hg3 : 3 ≤ g) (hodd_g : Odd g) (hn_eq : n = d * g)
    (hk0 : 0 < k) (hkn : k < n) (hdk : d ∣ k)
    (ha0 : 0 < a) (hag : a < g) (had : a ≤ d) (heven : Even (a + d))
    (hak : (a * k) % n = d % n)
    (φ : genPetersen n k →g genPetersen n k) :
    ∃ (σ : ℕ → ℕ) (ε : ℕ → ℤ),
      (∀ r, σ r < d) ∧
      (∀ r, σ (r % d) = σ r) ∧
      (∀ r, ε r = 1 ∨ ε r = -1) ∧
      (∀ i : Fin n, (φ (true, i)).1 = true ∧ (φ (true, i)).2.val % d = σ (i.val % d)) ∧
      (∀ i : Fin n, (g : ℤ) ∣
        (coordL d a g (φ (true, mkFin (by omega) (i.val + d))).2 -
          (coordL d a g (φ (true, i)).2 + ε (i.val % d) * (a : ℤ)))) ∧
      (∀ r < d, ∀ j : Fin n, j.val % d = σ r →
        ∃ i : Fin n, i.val % d = r ∧ φ (true, i) = (true, j)) ∧
      (∀ i : Fin n, (φ (false, i)).2.val % d = σ (i.val % d)) ∧
      (∀ i : Fin n, (φ (false, i)).1 = false → φ (false, i) = (false, (φ (true, i)).2)) ∧
      (∀ i : Fin n, (φ (false, i)).1 = true →
        ∃ η : ℤ, (η = 1 ∨ η = -1) ∧
          (g : ℤ) ∣ (coordL d a g (φ (false, i)).2 - (coordL d a g (φ (true, i)).2 + η))) := by
  have hn0 : 0 < n := by omega
  have hd1 : 1 ≤ d := by omega
  have hdn : d ∣ n := ⟨g, hn_eq⟩
  have hgk_dvd : n ∣ g * k := by
    have hk_eq : k = d * (k / d) := (Nat.mul_div_cancel' hdk).symm
    refine ⟨k / d, ?_⟩
    conv_lhs => rw [hk_eq]
    rw [hn_eq]; ring
  -- For each r < d, walk w_r(t) = φ (true, mkFin hn0 (r + t * k))
  have hcycle_r : ∀ r : ℕ, ∃ ε_r : ℤ, (ε_r = 1 ∨ ε_r = -1) ∧
      (∀ t : ℕ, φ (true, mkFin hn0 (r % d + t * k)) =
        (true, intModFin hn0 (((φ (true, mkFin hn0 (r % d))).2.val : ℤ) + ε_r * (t : ℤ) * (k : ℤ)))) := by
    intro r
    let r0 := r % d
    let w : ℕ → GPVert n := fun t => φ (true, mkFin hn0 (r0 + t * k))
    have hw_closed : w g = w 0 := by
      dsimp [w]
      congr 2
      apply Fin.ext
      dsimp [mkFin]
      rcases hgk_dvd with ⟨m_gk, hgk_eq⟩
      rw [hgk_eq, Nat.add_mul_mod_self_left, Nat.zero_mul, Nat.add_zero]
    have hw_adj : ∀ t < g, (genPetersen n k).Adj (w t) (w (t + 1)) := by
      intro t _
      apply φ.map_rel
      rw [show r0 + (t + 1) * k = (r0 + t * k) + k by ring]
      exact adj_inner_step hk0 hkn _
    have hrig := odd_closed_walk_rigidity hd1 hg3 hodd_g hn_eq hk0 hkn hdk ha0 hag had heven hak
      hodd_g le_rfl w hw_closed hw_adj
    rcases hrig with ⟨_, hlayer, ⟨_, hd_eq1, _⟩ | ⟨htr, hdy⟩⟩
    · omega
    · obtain ⟨ε_r, hε_r, hform_le⟩ : ∃ ε_r : ℤ, (ε_r = 1 ∨ ε_r = -1) ∧
          ∀ t ≤ g, w t = (true, intModFin hn0 (((w 0).2.val : ℤ) + ε_r * (t : ℤ) * (k : ℤ))) := by
        rcases hdy with hpos | hneg
        · refine ⟨1, Or.inl rfl, fun t ht => ?_⟩
          have hf := walk_const_step_formula hn0 k w g 1 hlayer (fun s hs => by
            have hacc := (step_accounting hn0 (hw_adj s hs)).2.2.1
            have hdx0 : stepDX (w s) (w (s + 1)) = 0 := by simp [stepDX, (hlayer s (by omega)).trans htr]
            rw [hdx0, hpos s hs] at hacc
            simpa using hacc) t ht
          rwa [htr] at hf
        · refine ⟨-1, Or.inr rfl, fun t ht => ?_⟩
          have hf := walk_const_step_formula hn0 k w g (-1) hlayer (fun s hs => by
            have hacc := (step_accounting hn0 (hw_adj s hs)).2.2.1
            have hdx0 : stepDX (w s) (w (s + 1)) = 0 := by simp [stepDX, (hlayer s (by omega)).trans htr]
            rw [hdx0, hneg s hs] at hacc
            simpa [sub_eq_add_neg, add_assoc] using hacc) t ht
          rwa [htr] at hf
      -- Extend from `t ≤ g` to ALL `t : ℕ` via periodicity modulo `g`!
      refine ⟨ε_r, hε_r, fun t => ?_⟩
      have ht_mod_le : t % g ≤ g := Nat.le_of_lt (Nat.mod_lt t (by omega))
      have h_in_eq : mkFin hn0 (r0 + t * k) = mkFin hn0 (r0 + (t % g) * k) := by
        rw [mkFin_eq_iff]
        have hdiv : g * (t / g) + t % g = t := Nat.div_add_mod t g
        rcases hgk_dvd with ⟨m_gk, hgk_eq⟩
        have hrew : r0 + t * k = (r0 + (t % g) * k) + n * ((t / g) * m_gk) := by
          calc r0 + t * k = r0 + (g * (t / g) + t % g) * k := by rw [hdiv]
            _ = (r0 + (t % g) * k) + (t / g) * (g * k) := by ring
            _ = (r0 + (t % g) * k) + n * ((t / g) * m_gk) := by rw [hgk_eq]; ring
        rw [hrew, Nat.add_mul_mod_self_left]
      have h_out_eq : intModFin hn0 (((w 0).2.val : ℤ) + ε_r * ((t % g : ℕ) : ℤ) * (k : ℤ)) =
          intModFin hn0 (((w 0).2.val : ℤ) + ε_r * (t : ℤ) * (k : ℤ)) := by
        apply Fin.ext
        apply Int.ofNat.inj
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, intModFin_coe, intModFin_coe]
        apply emod_eq_of_dvd_sub
        rcases hgk_dvd with ⟨m_gk, hgk_eq⟩
        have hdiv : (g : ℤ) * (t / g : ℤ) + ((t % g : ℕ) : ℤ) = (t : ℤ) := by
          exact_mod_cast Nat.div_add_mod t g
        have hgkZ : (g : ℤ) * (k : ℤ) = (n : ℤ) * (m_gk : ℤ) := by exact_mod_cast hgk_eq
        refine ⟨-ε_r * (t / g : ℤ) * (m_gk : ℤ), ?_⟩
        calc (((w 0).2.val : ℤ) + ε_r * ((t % g : ℕ) : ℤ) * (k : ℤ)) -
              (((w 0).2.val : ℤ) + ε_r * (t : ℤ) * (k : ℤ))
            = -ε_r * ((t : ℤ) - ((t % g : ℕ) : ℤ)) * (k : ℤ) := by ring
          _ = -ε_r * ((g : ℤ) * (t / g : ℤ)) * (k : ℤ) := by rw [show (t : ℤ) - ((t % g : ℕ) : ℤ) = (g : ℤ) * (t / g : ℤ) by linarith]
          _ = -ε_r * (t / g : ℤ) * ((g : ℤ) * (k : ℤ)) := by ring
          _ = (n : ℤ) * (-ε_r * (t / g : ℤ) * (m_gk : ℤ)) := by rw [hgkZ]; ring
      have hw0 : w 0 = φ (true, mkFin hn0 r0) := by simp [w]
      have h1 := hform_le (t % g) ht_mod_le
      dsimp only [w] at h1
      rw [h_in_eq, h1, h_out_eq, hw0]
  let σ : ℕ → ℕ := fun r => (φ (true, mkFin hn0 (r % d))).2.val % d
  let ε0 : ℕ → ℤ := fun r0 => Classical.choose (hcycle_r r0)
  let ε : ℕ → ℤ := fun r => ε0 (r % d)
  have hε_pm : ∀ r, ε r = 1 ∨ ε r = -1 := fun r =>
    (Classical.choose_spec (hcycle_r (r % d))).1
  have hε_mod : ∀ r, ε (r % d) = ε r := fun r => by dsimp [ε]; rw [Nat.mod_mod]
  have hφ_formula : ∀ r t : ℕ,
      φ (true, mkFin hn0 (r % d + t * k)) =
        (true, intModFin hn0 (((φ (true, mkFin hn0 (r % d))).2.val : ℤ) + ε r * (t : ℤ) * (k : ℤ))) := by
    intro r t
    have hspec := (Classical.choose_spec (hcycle_r (r % d))).2 t
    simpa [Nat.mod_mod, ε, ε0] using hspec
  -- Helper: step `(true, x) -> (true, x + k)` shifts `φ`'s output by `ε (x % d) * k`!
  have hφ_step_k : ∀ x : ℕ,
      φ (true, mkFin hn0 (x + k)) =
        (true, intModFin hn0 (((φ (true, mkFin hn0 x)).2.val : ℤ) + ε (x % d) * (k : ℤ))) := by
    intro x
    let i := mkFin hn0 x
    have hi_eq := index_eq_inner_step hd1 hg3 hn_eq hdk hak i
    let m := ((i.val / d) * a) % g
    have hx_mod_d : i.val % d = x % d := by
      dsimp [i, mkFin]; exact Nat.mod_mod_of_dvd x hdn
    have h_lhs : mkFin hn0 (x + k) = mkFin hn0 ((x % d) % d + (m + 1) * k) := by
      rw [Nat.mod_eq_of_lt (Nat.mod_lt x (by omega)), ← hx_mod_d]
      rw [show i.val % d + (m + 1) * k = (i.val % d + m * k) + k by ring]
      rw [mkFin_eq_iff]
      have hval_i : x % n = (i.val % d + m * k) % n := by
        have := congrArg Fin.val hi_eq
        rw [mkFin_val] at this
        exact this
      calc (x + k) % n = (x % n + k) % n := (Nat.mod_add_mod x n k).symm
        _ = ((i.val % d + m * k) % n + k) % n := by rw [hval_i]
        _ = ((i.val % d + m * k) + k) % n := Nat.mod_add_mod _ _ _
    have h_base : φ (true, mkFin hn0 x) =
        (true, intModFin hn0 (((φ (true, mkFin hn0 ((x % d) % d))).2.val : ℤ) + ε (x % d) * (m : ℤ) * (k : ℤ))) := by
      have hi_eq2 : mkFin hn0 x = mkFin hn0 ((x % d) % d + m * k) := by
        rw [Nat.mod_eq_of_lt (Nat.mod_lt x (by omega)), ← hx_mod_d]
        exact hi_eq
      rw [hi_eq2, hφ_formula (x % d) m]
    rw [h_lhs, hφ_formula (x % d) (m + 1)]
    ext
    · rfl
    · apply Int.ofNat.inj
      rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, intModFin_coe, intModFin_coe]
      have hbase_snd : ((φ (true, mkFin hn0 x)).2.val : ℤ) =
          (((φ (true, mkFin hn0 ((x % d) % d))).2.val : ℤ) + ε (x % d) * (m : ℤ) * (k : ℤ)) % (n : ℤ) := by
        have := congrArg (fun p => (p.2.val : ℤ)) h_base
        simpa using this
      rw [hbase_snd]
      apply emod_eq_of_dvd_sub
      rcases dvd_emod_sub_self (((φ (true, mkFin hn0 ((x % d) % d))).2.val : ℤ) + ε (x % d) * (m : ℤ) * (k : ℤ)) (n : ℤ) with ⟨q_div, hq_div⟩
      refine ⟨-q_div, ?_⟩
      push_cast
      have hring : ε (x % d) * ((m : ℤ) + 1) * (k : ℤ) =
          ε (x % d) * (m : ℤ) * (k : ℤ) + ε (x % d) * (k : ℤ) := by ring
      rw [hring]
      linarith
  -- Deduce all 8 properties!
  have h_inner_mod : ∀ i : Fin n, (φ (true, i)).1 = true ∧ (φ (true, i)).2.val % d = σ (i.val % d) := by
    intro i
    have hi_eq := index_eq_inner_step hd1 hg3 hn_eq hdk hak i
    let m := ((i.val / d) * a) % g
    have h1 : φ (true, i) = φ (true, mkFin hn0 ((i.val % d) % d + m * k)) := by
      rw [Nat.mod_eq_of_lt (Nat.mod_lt i.val (by omega)), ← hi_eq]
    rw [h1, hφ_formula (i.val % d) m]
    refine ⟨rfl, ?_⟩
    -- Prove intModFin mod d = σ (i.val % d)
    have hval := intModFin_coe hn0 (((φ (true, mkFin hn0 ((i.val % d) % d))).2.val : ℤ) + ε (i.val % d) * (m : ℤ) * (k : ℤ))
    let z := intModFin hn0 (((φ (true, mkFin hn0 ((i.val % d) % d))).2.val : ℤ) + ε (i.val % d) * (m : ℤ) * (k : ℤ))
    have hd_dvd_diff : (d : ℤ) ∣ ((z.val : ℤ) - ((φ (true, mkFin hn0 ((i.val % d) % d))).2.val : ℤ)) := by
      rcases dvd_emod_sub_self (((φ (true, mkFin hn0 ((i.val % d) % d))).2.val : ℤ) + ε (i.val % d) * (m : ℤ) * (k : ℤ)) (n : ℤ) with ⟨quot, hquot⟩
      rcases hdk with ⟨k', hk'⟩
      have hnZ : (n : ℤ) = (d : ℤ) * (g : ℤ) := by exact_mod_cast hn_eq
      have hkZ : (k : ℤ) = (d : ℤ) * (k' : ℤ) := by exact_mod_cast hk'
      refine ⟨ε (i.val % d) * (m : ℤ) * (k' : ℤ) + (g : ℤ) * quot, ?_⟩
      rw [hval]
      rw [hkZ, hnZ] at hquot ⊢
      linarith
    have hmodZ := emod_eq_of_dvd_sub hd_dvd_diff
    rw [← Int.natCast_emod, ← Int.natCast_emod] at hmodZ
    exact Nat.cast_injective hmodZ
  -- Helper: coordL step on +k for φ(true, i)
  have h_coord_step_k : ∀ x : ℕ,
      (g : ℤ) ∣ (coordL d a g (φ (true, mkFin hn0 (x + k))).2 -
        (coordL d a g (φ (true, mkFin hn0 x)).2 + ε (x % d))) := by
    intro x
    have hstep := hφ_step_k x
    let j0 := (φ (true, mkFin hn0 x)).2
    rcases hε_pm (x % d) with hpos | hneg
    · have hj1 : (φ (true, mkFin hn0 (x + k))).2 = mkFin hn0 (j0.val + k) := by
        have hsnd := congrArg Prod.snd hstep
        dsimp only at hsnd
        rw [hsnd, hpos, show ((j0.val : ℤ) + 1 * (k : ℤ)) = ((j0.val + k : ℕ) : ℤ) by push_cast; ring,
          intModFin_nat]
      rw [hj1, hpos]
      exact coordL_shift_k hd1 hg3 hn_eq hdk hak j0
    · have hj0 : j0 = mkFin hn0 ((φ (true, mkFin hn0 (x + k))).2.val + k) := by
        have hsnd := congrArg Prod.snd hstep
        dsimp only at hsnd
        let j1 := (φ (true, mkFin hn0 (x + k))).2
        apply Fin.ext
        apply Int.ofNat.inj
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, mkFin_val, Int.natCast_emod]
        have hj1_coe : (j1.val : ℤ) = ((j0.val : ℤ) - (k : ℤ)) % (n : ℤ) := by
          change ((φ (true, mkFin hn0 (x + k))).2.val : ℤ) = _
          rw [hsnd, hneg, intModFin_coe]
          congr 1; ring
        have hdvd : (n : ℤ) ∣ ((((j1.val + k : ℕ) : ℤ)) - (j0.val : ℤ)) := by
          rcases dvd_emod_sub_self ((j0.val : ℤ) - (k : ℤ)) (n : ℤ) with ⟨q_div, hq_div⟩
          refine ⟨q_div, ?_⟩
          push_cast
          rw [hj1_coe]; linarith
        rw [emod_eq_of_dvd_sub hdvd, Int.emod_eq_of_lt (by omega) (by exact_mod_cast j0.isLt)]
      have hc := coordL_shift_k hd1 hg3 hn_eq hdk hak (φ (true, mkFin hn0 (x + k))).2
      rw [← hj0] at hc
      rw [hneg]
      refine dvd_trans (dvd_neg.mpr hc) ⟨1, by ring⟩
  -- Iterate `a` times to get `coordL` step on `+ d` (`a * k ≡ d mod n`)!
  have h_coord_step_d : ∀ i : Fin n,
      (g : ℤ) ∣ (coordL d a g (φ (true, mkFin hn0 (i.val + d))).2 -
        (coordL d a g (φ (true, i)).2 + ε (i.val % d) * (a : ℤ))) := by
    intro i
    have hak_eq : mkFin hn0 (i.val + d) = mkFin hn0 (i.val + a * k) := by
      rw [mkFin_eq_iff]
      calc (i.val + d) % n = (i.val + d % n) % n := (Nat.add_mod_mod _ _ _).symm
        _ = (i.val + (a * k) % n) % n := by rw [hak]
        _ = (i.val + a * k) % n := Nat.add_mod_mod _ _ _
    have h_phi_mk : φ (true, i) = φ (true, mkFin hn0 i.val) := by
      congr 2; ext; simp [mkFin, Nat.mod_eq_of_lt i.isLt]
    rw [hak_eq, h_phi_mk]
    have h_iter : ∀ m : ℕ, (g : ℤ) ∣
        (coordL d a g (φ (true, mkFin hn0 (i.val + m * k))).2 -
          (coordL d a g (φ (true, mkFin hn0 i.val)).2 + ε (i.val % d) * (m : ℤ))) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := h_coord_step_k (i.val + m * k)
        have hmod_d : (i.val + m * k) % d = i.val % d := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp hdk, Nat.mul_zero,
            Nat.zero_mod, Nat.add_zero, Nat.mod_mod]
        rw [hmod_d, show (i.val + m * k) + k = i.val + (m + 1) * k by ring] at hstep
        have hsum := dvd_add hstep ih
        refine dvd_trans hsum ⟨1, ?_⟩
        push_cast; ring
    exact h_iter a
  -- Surjectivity onto I_{σ r} from I_r
  have h_surj_inner : ∀ r < d, ∀ j : Fin n, j.val % d = σ r →
      ∃ i : Fin n, i.val % d = r ∧ φ (true, i) = (true, j) := by
    intro r hr_lt j hj_mod
    let j0 := (φ (true, mkFin hn0 (r % d))).2
    have hj0_mod : j0.val % d = σ r := by dsimp [j0, σ]
    -- Both j and j0 have `% d = σ r`, so `j.val + n - j0.val` is divisible by `d`!
    have hd_diff : d ∣ (j.val + n - j0.val) := by
      have hj_div := Nat.div_add_mod j.val d
      have hj0_div := Nat.div_add_mod j0.val d
      rw [hj_mod] at hj_div
      rw [hj0_mod] at hj0_div
      refine ⟨j.val / d + g - j0.val / d, ?_⟩
      have hj0_le : d * (j0.val / d) ≤ n := by
        have := j0.isLt; omega
      have hgle : j0.val / d ≤ j.val / d + g := by
        by_contra hlt
        have : d * (j.val / d + g + 1) ≤ d * (j0.val / d) := Nat.mul_le_mul_left d (by omega)
        rw [show d * (j.val / d + g + 1) = d * (j.val / d) + d * g + d by ring, ← hn_eq] at this
        omega
      have : d * (j.val / d + g - j0.val / d) = d * (j.val / d) + d * g - d * (j0.val / d) := by
        rw [Nat.mul_sub, Nat.mul_add]
      omega
    let q_step := (j.val + n - j0.val) / d
    -- Choose t = q_step * a if ε r = 1, else (g - (q_step * a) % g)
    let t := if ε r = 1 then q_step * a else g - (q_step * a) % g
    refine ⟨mkFin hn0 (r % d + t * k), ?_, ?_⟩
    · dsimp [mkFin]
      rw [Nat.mod_mod_of_dvd _ hdn, Nat.add_mod, Nat.mul_mod,
        Nat.dvd_iff_mod_eq_zero.mp hdk, Nat.mul_zero, Nat.zero_mod, Nat.add_zero,
        Nat.mod_mod, Nat.mod_mod, Nat.mod_eq_of_lt hr_lt]
    · rw [hφ_formula r t]
      ext
      · rfl
      · apply Int.ofNat.inj
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, intModFin_coe]
        have hqd_eq : q_step * d = j.val + n - j0.val := Nat.div_mul_cancel hd_diff
        have hak_n : (n : ℤ) ∣ ((a : ℤ) * (k : ℤ) - (d : ℤ)) := by
          simpa using dvd_sub_of_nat_mod_eq hak
        have hqak_dvd : (n : ℤ) ∣ ((q_step : ℤ) * (a : ℤ) * (k : ℤ) - ((j.val : ℤ) - (j0.val : ℤ))) := by
          have h1 : (n : ℤ) ∣ (q_step : ℤ) * ((a : ℤ) * (k : ℤ) - (d : ℤ)) :=
            dvd_mul_of_dvd_right hak_n (q_step : ℤ)
          rcases h1 with ⟨m1, hm1⟩
          refine ⟨m1 + 1, ?_⟩
          have hqd_cast : ((q_step * d : ℕ) : ℤ) = ((j.val + n - j0.val : ℕ) : ℤ) :=
            congrArg Nat.cast hqd_eq
          have hsub_cast : ((j.val + n - j0.val : ℕ) : ℤ) = (j.val : ℤ) + (n : ℤ) - (j0.val : ℤ) := by
            have := j0.isLt; omega
          have hmul_cast : ((q_step * d : ℕ) : ℤ) = (q_step : ℤ) * (d : ℤ) := Nat.cast_mul q_step d
          linarith
        rcases hε_pm r with hpos | hneg
        · have ht_val : t = q_step * a := by dsimp [t]; rw [if_pos hpos]
          rw [ht_val, hpos]
          have hdvd : (n : ℤ) ∣ (((j0.val : ℤ) + 1 * (((q_step * a : ℕ) : ℤ)) * (k : ℤ)) - (j.val : ℤ)) := by
            rcases hqak_dvd with ⟨m2, hm2⟩
            refine ⟨m2, ?_⟩
            push_cast; linarith
          rw [emod_eq_of_dvd_sub hdvd, Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)]
        · have ht_val : t = g - (q_step * a) % g := by dsimp [t]; rw [if_neg (by rw [hneg]; decide)]
          rw [ht_val, hneg]
          rcases hgk_dvd with ⟨m_gk, hgk_eq⟩
          have hgkZ : (g : ℤ) * (k : ℤ) = (n : ℤ) * (m_gk : ℤ) := by exact_mod_cast hgk_eq
          have hlt_g : (q_step * a) % g < g := Nat.mod_lt _ (by omega)
          have hdiv_g : (g : ℤ) * ((q_step * a) / g : ℤ) + (((q_step * a) % g : ℕ) : ℤ) = (q_step : ℤ) * (a : ℤ) := by
            exact_mod_cast Nat.div_add_mod (q_step * a) g
          have hdvd : (n : ℤ) ∣ (((j0.val : ℤ) + (-1) * (((g - (q_step * a) % g : ℕ) : ℤ)) * (k : ℤ)) - (j.val : ℤ)) := by
            rcases hqak_dvd with ⟨m2, hm2⟩
            refine ⟨m2 - (m_gk : ℤ) * (1 + ((q_step * a) / g : ℤ)), ?_⟩
            have hsubZ : ((g - (q_step * a) % g : ℕ) : ℤ) = (g : ℤ) - (((q_step * a) % g : ℕ) : ℤ) := by omega
            rw [hsubZ]
            calc ((j0.val : ℤ) + (-1) * ((g : ℤ) - (((q_step * a) % g : ℕ) : ℤ)) * (k : ℤ)) - (j.val : ℤ)
                = (((q_step : ℤ) * (a : ℤ) * (k : ℤ)) - ((j.val : ℤ) - (j0.val : ℤ))) -
                  (1 + ((q_step * a) / g : ℤ)) * ((g : ℤ) * (k : ℤ)) := by
                    have : (((q_step * a) % g : ℕ) : ℤ) = (q_step : ℤ) * (a : ℤ) - (g : ℤ) * ((q_step * a) / g : ℤ) := by linarith
                    rw [this]; ring
              _ = (n : ℤ) * (m2 - (m_gk : ℤ) * (1 + ((q_step * a) / g : ℤ))) := by
                    rw [hm2, hgkZ]; ring
          rw [emod_eq_of_dvd_sub hdvd, Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)]
  -- Spoke properties
  have h_spoke_all : ∀ i : Fin n,
      (φ (false, i)).2.val % d = σ (i.val % d) ∧
      ((φ (false, i)).1 = false → φ (false, i) = (false, (φ (true, i)).2)) ∧
      ((φ (false, i)).1 = true →
        ∃ η : ℤ, (η = 1 ∨ η = -1) ∧
          (g : ℤ) ∣ (coordL d a g (φ (false, i)).2 - (coordL d a g (φ (true, i)).2 + η))) := by
    intro i
    have hadj := φ.map_rel (adj_spoke (k := k) i)
    have hvi := h_inner_mod i
    rcases hp_eq : φ (false, i) with ⟨bu, ju⟩
    rcases hv_eq : φ (true, i) with ⟨bv, jv⟩
    rw [hv_eq] at hvi
    have hbv : bv = true := hvi.1
    subst bv
    rw [hp_eq, hv_eq] at hadj
    cases bu
    · -- Spoke image: ju = jv
      have hju_jv : ju = jv := hadj.2
      subst ju
      refine ⟨hvi.2, fun _ => rfl, fun h => Bool.noConfusion h⟩
    · -- Inner edge image: ju = jv ± k
      rcases hadj with ⟨_, hrel⟩
      dsimp [genPetersen] at hrel
      rcases hrel with hplus | hminus
      · have hjv_mk : jv = mkFin hn0 (ju.val + k) := Fin.ext hplus.symm
        have hmod : ju.val % d = σ (i.val % d) := by
          have : ((ju.val + k) % n) % d = jv.val % d := by rw [hplus]
          rw [Nat.mod_mod_of_dvd _ hdn, Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hdk,
            Nat.add_zero, Nat.mod_mod, hvi.2] at this
          exact this
        refine ⟨hmod, fun h => Bool.noConfusion h, fun _ => ⟨-1, Or.inr rfl, ?_⟩⟩
        have hc := coordL_shift_k hd1 hg3 hn_eq hdk hak ju
        rw [← hjv_mk] at hc
        exact dvd_trans (dvd_neg.mpr hc) ⟨1, by ring⟩
      · have hju_mk : ju = mkFin hn0 (jv.val + k) := Fin.ext hminus.symm
        have hmod : ju.val % d = σ (i.val % d) := by
          rw [← hminus, Nat.mod_mod_of_dvd _ hdn, Nat.add_mod, hvi.2,
            Nat.dvd_iff_mod_eq_zero.mp hdk, Nat.add_zero, Nat.mod_eq_of_lt (by dsimp [σ]; exact Nat.mod_lt _ (by omega))]
        refine ⟨hmod, fun h => Bool.noConfusion h, fun _ => ⟨1, Or.inl rfl, ?_⟩⟩
        rw [hju_mk]
        exact coordL_shift_k hd1 hg3 hn_eq hdk hak jv
  exact ⟨σ, ε, fun r => Nat.mod_lt _ (by omega), fun r => by dsimp [σ]; rw [Nat.mod_mod],
    hε_pm, h_inner_mod, h_coord_step_d, h_surj_inner,
    fun i => (h_spoke_all i).1, fun i => (h_spoke_all i).2.1, fun i => (h_spoke_all i).2.2⟩

end GarciaMarcoKnauer


/-!
# Conjecture 4.1 — Part 2C: Band/Sun Bounds & Final Non-Core Assembly 

Completes Lemmas 2, 3, 4, and 5 of `notes/part2_conjecture41_proof.md` and proves:
- `isRetract_normalized_noncore`
- `isRetract_noncore_unnormalized`
-/

namespace GarciaMarcoKnauer

private theorem pm_one_sum_eq_length' {L : ℕ} (_hL : 1 ≤ L) (f : ℕ → ℤ)
    (hf : ∀ t < L, f t = 1 ∨ f t = -1)
    (hsum : (L : ℤ) ≤ |∑ t ∈ Finset.range L, f t|) :
    (∀ t < L, f t = 1) ∨ (∀ t < L, f t = -1) := by
  by_contra hnot
  have hnot' : (∃ t < L, f t ≠ 1) ∧ (∃ t < L, f t ≠ -1) := by
    constructor
    · by_contra h1; apply hnot; left; intro t ht; by_contra hne; exact h1 ⟨t, ht, hne⟩
    · by_contra h2; apply hnot; right; intro t ht; by_contra hne; exact h2 ⟨t, ht, hne⟩
  rcases hnot' with ⟨⟨t₁, ht₁, h1ne⟩, ⟨t₂, ht₂, h2ne⟩⟩
  have hf1 : f t₁ = -1 := by rcases hf t₁ ht₁ with h | h; exact absurd h h1ne; exact h
  have hf2 : f t₂ = 1 := by rcases hf t₂ ht₂ with h | h; exact h; exact absurd h h2ne
  have hne12 : t₁ ≠ t₂ := fun h => by rw [h] at hf1; omega
  have hmem1 : t₁ ∈ Finset.range L := Finset.mem_range.mpr ht₁
  have hmem2 : t₂ ∈ ((Finset.range L).erase t₁) :=
    Finset.mem_erase.mpr ⟨hne12.symm, Finset.mem_range.mpr ht₂⟩
  let rest := ((Finset.range L).erase t₁).erase t₂
  have hsplit : ∑ t ∈ Finset.range L, f t = f t₁ + (f t₂ + ∑ t ∈ rest, f t) := by
    rw [← Finset.add_sum_erase _ _ hmem1, ← Finset.add_sum_erase _ _ hmem2]
  rw [hsplit, hf1, hf2, show (-1 : ℤ) + (1 + ∑ t ∈ rest, f t) = ∑ t ∈ rest, f t by ring] at hsum
  have hcard : rest.card = L - 2 := by
    dsimp [rest]
    rw [Finset.card_erase_of_mem hmem2, Finset.card_erase_of_mem hmem1, Finset.card_range]
    omega
  have habs_le : |∑ t ∈ rest, f t| ≤ ∑ t ∈ rest, |f t| := Finset.abs_sum_le_sum_abs _ _
  have hunit : ∀ t ∈ rest, |f t| = 1 := by
    intro t ht
    have htL : t < L := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ht))
    rcases hf t htL with h | h <;> simp [h]
  have hsum_one : ∑ t ∈ rest, |f t| = (rest.card : ℤ) := by
    rw [Finset.sum_congr rfl hunit, Finset.sum_const, nsmul_one]
  omega

private theorem dvd_two_mul_of_odd_dvd {g : ℕ} (hodd : Odd g) {Z : ℤ}
    (hg : (g : ℤ) ∣ Z) (h2 : (2 : ℤ) ∣ Z) :
    ∃ m : ℤ, Z = 2 * (g : ℤ) * m := by
  rcases hg with ⟨q, hq⟩
  rcases hodd with ⟨k_odd, hk_odd⟩
  rcases h2 with ⟨r2, hr2⟩
  have hq_even : (2 : ℤ) ∣ q := by
    refine ⟨r2 - (k_odd : ℤ) * q, ?_⟩
    have hgZ : (g : ℤ) = 2 * (k_odd : ℤ) + 1 := by omega
    have hmul : 2 * r2 = (2 * (k_odd : ℤ) + 1) * q := by rw [← hr2, hq, hgZ]
    have hexp : (2 * (k_odd : ℤ) + 1) * q = 2 * (k_odd : ℤ) * q + q := by ring
    have hmul2 : 2 * (r2 - (k_odd : ℤ) * q) = 2 * r2 - 2 * (k_odd : ℤ) * q := by ring
    linarith
  rcases hq_even with ⟨m, hm⟩
  exact ⟨m, by rw [hq, hm]; ring⟩

private theorem not_dvd_of_pos_lt {g x : ℤ} (hx0 : 0 < x) (hxg : x < g) : ¬ (g ∣ x) :=
  fun h => absurd (Int.le_of_dvd hx0 h) (not_le.mpr hxg)

private theorem not_odd_dvd_four {g : ℕ} (hg3 : 3 ≤ g) (hodd : Odd g) : ¬ ((g : ℤ) ∣ 4) := by
  intro h4
  obtain ⟨mc, hmc⟩ := dvd_two_mul_of_odd_dvd hodd h4 ⟨2, by norm_num⟩
  by_cases hpos : 1 ≤ mc
  · have hle := Int.mul_le_mul_of_nonneg_left hpos (by omega : (0 : ℤ) ≤ 2 * g)
    omega
  · have hle0 : mc ≤ 0 := by omega
    have hle := Int.mul_le_mul_of_nonneg_left hle0 (by omega : (0 : ℤ) ≤ 2 * g)
    omega

private theorem add_mod_cancel_right {n a b c : ℕ} (ha : a < n) (hb : b < n)
    (h : (a + c) % n = (b + c) % n) : a = b := by
  have hdvd := dvd_sub_of_nat_mod_eq h
  have hdvd_ab : (n : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
    refine dvd_trans hdvd ⟨1, ?_⟩
    push_cast; ring
  by_cases heq : a = b
  · exact heq
  · exfalso
    by_cases hlt : b < a
    · exact not_dvd_of_pos_lt (by omega) (by omega) hdvd_ab
    · exact not_dvd_of_pos_lt (by omega) (by omega) (dvd_neg.mpr hdvd_ab)

private theorem sum_Ico_abs_sub_ge (f : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    |f b - f a| ≤ ∑ m ∈ Finset.Ico a b, |f (m + 1) - f m| := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp
  | succ b ih =>
    by_cases hle : a ≤ b
    · rw [Finset.sum_Ico_succ_top hle]
      have h1 := ih hle
      have htri : |f (b + 1) - f a| ≤ |f b - f a| + |f (b + 1) - f b| := by
        calc |f (b + 1) - f a| = |(f b - f a) + (f (b + 1) - f b)| := by ring_nf
          _ ≤ |f b - f a| + |f (b + 1) - f b| := abs_add_le _ _
      linarith
    · have ha_eq : a = b + 1 := by omega
      subst ha_eq
      simp

private theorem closed_walk_span_bound (f : ℕ → ℤ) {M m₀ m₁ : ℕ}
    (hclosed : f M = f 0) (hm₀ : m₀ ≤ M) (hm₁ : m₁ ≤ M) :
    2 * |f m₁ - f m₀| ≤ ∑ m ∈ Finset.range M, |f (m + 1) - f m| := by
  have hord : ∀ a b : ℕ, a ≤ b → b ≤ M →
      2 * |f b - f a| ≤ ∑ m ∈ Finset.range M, |f (m + 1) - f m| := by
    intro a b hab hbM
    have hrange : Finset.range M = Finset.Ico 0 M := by ext x; simp
    rw [hrange,
      ← Finset.sum_Ico_consecutive (fun m => |f (m + 1) - f m|) (Nat.zero_le b) hbM,
      ← Finset.sum_Ico_consecutive (fun m => |f (m + 1) - f m|) (Nat.zero_le a) hab]
    have s1 := sum_Ico_abs_sub_ge f (Nat.zero_le a)
    have s2 := sum_Ico_abs_sub_ge f hab
    have s3 := sum_Ico_abs_sub_ge f hbM
    have htri : |f b - f a| ≤ |f a - f 0| + |f M - f b| := by
      have heq : f b - f a = -(f a - f 0) + -(f M - f b) := by rw [hclosed]; ring
      calc |f b - f a| = |-(f a - f 0) + -(f M - f b)| := congrArg abs heq
        _ ≤ |-(f a - f 0)| + |-(f M - f b)| := abs_add_le _ _
        _ = |f a - f 0| + |f M - f b| := by rw [abs_neg, abs_neg]
    linarith
  by_cases hle : m₀ ≤ m₁
  · exact hord m₀ m₁ hle hm₁
  · rw [abs_sub_comm]
    exact hord m₁ m₀ (by omega) hm₀

private theorem nat_step_ivt (f : ℕ → ℕ) (hf0 : f 0 = 0)
    (hstep : ∀ q, f (q + 1) ≤ f q + 1) {K m : ℕ} (hm : m ≤ f K) :
    ∃ q ≤ K, f q = m := by
  by_contra hno
  have hlt_all : ∀ q ≤ K, f q < m := by
    intro q
    induction q with
    | zero =>
      intro h0K
      have hne : f 0 ≠ m := fun h => hno ⟨0, h0K, h⟩
      omega
    | succ q ih =>
      intro hqK
      have hprev := ih (by omega)
      have hst := hstep q
      have hne : f (q + 1) ≠ m := fun h => hno ⟨q + 1, hqK, h⟩
      omega
  have := hlt_all K le_rfl
  omega

/-- Single-step invariant inside `H_t = {p | p.2.val % d < t}` (`1 ≤ t`, `t + 1 ≤ d`). -/
theorem band_step_accounting {n k d g a t : ℕ}
    (hd2 : 2 ≤ d) (hg3 : 3 ≤ g) (hn_eq : n = d * g)
    (hdk : d ∣ k) (hak : (a * k) % n = d % n)
    (_ht1 : 1 ≤ t) (htd : t + 1 ≤ d)
    {p q : GPVert n} (hp : p.2.val % d < t) (hq : q.2.val % d < t)
    (hadj : (genPetersen n k).Adj p q) :
    (((q.2.val % d : ℕ) : ℤ) - ((p.2.val % d : ℕ) : ℤ) = stepDX p q) ∧
    ((g : ℤ) ∣ ((coordL d a g q.2 - coordL d a g p.2) - stepDY k p q)) := by
  have hn0 : 0 < n := p.2.pos
  have hd1 : 1 ≤ d := by omega
  have hdn : d ∣ n := ⟨g, hn_eq⟩
  rcases p with ⟨bp, ip⟩
  rcases q with ⟨bq, iq⟩
  dsimp at hp hq
  rcases hadj with ⟨hne, hrel⟩
  cases bp <;> cases bq
  · dsimp [genPetersen] at hrel
    have hdy : stepDY k (false, ip) (false, iq) = 0 := rfl
    by_cases h1 : (ip.val + 1) % n = iq.val
    · have hdx : stepDX (false, ip) (false, iq) = 1 := by simp [stepDX, h1]
      have hlt : ip.val % d + 1 < d := by omega
      rcases succ_div_mod_cases hd2 hdn ip with ⟨_, _, hr_eq⟩ | ⟨heq, _, _⟩
      · rw [h1] at hr_eq
        have hiq_mk : iq = mkFin hn0 (ip.val + 1) := Fin.ext h1.symm
        have hcoord : coordL d a g iq = coordL d a g ip := by
          rw [hiq_mk]; exact coordL_outer_lt hd2 hdn hn0 ip hlt
        rw [hdx, hdy, hr_eq, hcoord]
        exact ⟨by push_cast; ring, by simp⟩
      · omega
    · have h2 : (iq.val + 1) % n = ip.val := by
        rcases hrel with h | h; exact absurd h h1; exact h
      have hdx : stepDX (false, ip) (false, iq) = -1 := by simp [stepDX, h1]
      have hlt : iq.val % d + 1 < d := by omega
      rcases succ_div_mod_cases hd2 hdn iq with ⟨_, _, hr_eq⟩ | ⟨heq, _, _⟩
      · rw [h2] at hr_eq
        have hip_mk : ip = mkFin hn0 (iq.val + 1) := Fin.ext h2.symm
        have hcoord : coordL d a g ip = coordL d a g iq := by
          rw [hip_mk]; exact coordL_outer_lt hd2 hdn hn0 iq hlt
        rw [hdx, hdy, hr_eq, hcoord]
        exact ⟨by push_cast; ring, by simp⟩
      · omega
  · dsimp [genPetersen] at hrel; subst hrel
    exact ⟨by simp [stepDX], by simp [stepDY]⟩
  · dsimp [genPetersen] at hrel; subst hrel
    exact ⟨by simp [stepDX], by simp [stepDY]⟩
  · dsimp [genPetersen] at hrel
    have hdx : stepDX (true, ip) (true, iq) = 0 := rfl
    by_cases h1 : (ip.val + k) % n = iq.val
    · have hdy : stepDY k (true, ip) (true, iq) = 1 := by simp [stepDY, h1]
      have hmod : iq.val % d = ip.val % d := by
        rw [← h1, Nat.mod_mod_of_dvd _ hdn, Nat.add_mod,
          Nat.dvd_iff_mod_eq_zero.mp hdk, Nat.add_zero, Nat.mod_mod]
      have hiq_mk : iq = mkFin hn0 (ip.val + k) := Fin.ext h1.symm
      rw [hdx, hdy, hmod, hiq_mk]
      refine ⟨by ring, ?_⟩
      have hc := coordL_shift_k hd1 hg3 hn_eq hdk hak ip
      refine dvd_trans hc ⟨1, by ring⟩
    · have h2 : (iq.val + k) % n = ip.val := by
        rcases hrel with h | h; exact absurd h h1; exact h
      have hdy : stepDY k (true, ip) (true, iq) = -1 := by simp [stepDY, h1]
      have hmod : ip.val % d = iq.val % d := by
        rw [← h2, Nat.mod_mod_of_dvd _ hdn, Nat.add_mod,
          Nat.dvd_iff_mod_eq_zero.mp hdk, Nat.add_zero, Nat.mod_mod]
      have hip_mk : ip = mkFin hn0 (iq.val + k) := Fin.ext h2.symm
      rw [hdx, hdy, hmod]
      refine ⟨by ring, ?_⟩
      have hc := coordL_shift_k hd1 hg3 hn_eq hdk hak iq
      rw [← hip_mk] at hc
      refine dvd_trans (dvd_neg.mpr hc) ⟨1, by ring⟩

/-- Walk-level summary inside `H_t = {p | p.2.val % d < t}` (`1 ≤ t`, `t + 1 ≤ d`). -/
theorem band_walk_summary {n k d g a t M : ℕ}
    (hd2 : 2 ≤ d) (hg3 : 3 ≤ g) (hn_eq : n = d * g)
    (hdk : d ∣ k) (hak : (a * k) % n = d % n)
    (ht1 : 1 ≤ t) (htd : t + 1 ≤ d)
    (w : ℕ → GPVert n)
    (hw_band : ∀ m ≤ M, (w m).2.val % d < t)
    (hw_adj : ∀ m < M, (genPetersen n k).Adj (w m) (w (m + 1))) :
    (∑ m ∈ Finset.range M, |stepDX (w m) (w (m + 1))|) +
      |∑ m ∈ Finset.range M, stepDY k (w m) (w (m + 1))| +
      (∑ m ∈ Finset.range M, stepSpoke (w m) (w (m + 1))) ≤ (M : ℤ) ∧
    (∑ m ∈ Finset.range M, stepDX (w m) (w (m + 1))) =
      (((w M).2.val % d : ℕ) : ℤ) - (((w 0).2.val % d : ℕ) : ℤ) ∧
    ((g : ℤ) ∣ ((coordL d a g (w M).2 - coordL d a g (w 0).2) -
      (∑ m ∈ Finset.range M, stepDY k (w m) (w (m + 1))))) ∧
    ((2 : ℤ) ∣ ((∑ m ∈ Finset.range M, stepDX (w m) (w (m + 1))) +
      (∑ m ∈ Finset.range M, stepDY k (w m) (w (m + 1))) +
      (∑ m ∈ Finset.range M, stepSpoke (w m) (w (m + 1))) - (M : ℤ))) ∧
    ((2 : ℤ) ∣ ((∑ m ∈ Finset.range M, stepSpoke (w m) (w (m + 1))) -
      ((if (w M).1 then (0 : ℤ) else 1) - (if (w 0).1 then (0 : ℤ) else 1)))) ∧
    (0 ≤ ∑ m ∈ Finset.range M, stepSpoke (w m) (w (m + 1))) ∧
    ((∑ m ∈ Finset.range M, stepSpoke (w m) (w (m + 1))) = 0 → ∀ m ≤ M, (w m).1 = (w 0).1) := by
  have hn0 : 0 < n := (w 0).2.pos
  have hsum_one : ∑ m ∈ Finset.range M,
      (|stepDX (w m) (w (m + 1))| + |stepDY k (w m) (w (m + 1))| + stepSpoke (w m) (w (m + 1))) = (M : ℤ) := by
    have hcongr : ∀ m ∈ Finset.range M,
        |stepDX (w m) (w (m + 1))| + |stepDY k (w m) (w (m + 1))| + stepSpoke (w m) (w (m + 1)) = 1 :=
      fun m hm => (step_accounting hn0 (hw_adj m (Finset.mem_range.mp hm))).1
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_one]
  have habs_Y : |∑ m ∈ Finset.range M, stepDY k (w m) (w (m + 1))| ≤
      ∑ m ∈ Finset.range M, |stepDY k (w m) (w (m + 1))| := Finset.abs_sum_le_sum_abs _ _
  have h1 : (∑ m ∈ Finset.range M, |stepDX (w m) (w (m + 1))|) +
      |∑ m ∈ Finset.range M, stepDY k (w m) (w (m + 1))| +
      (∑ m ∈ Finset.range M, stepSpoke (w m) (w (m + 1))) ≤ (M : ℤ) := by
    have hsplit : ∑ m ∈ Finset.range M,
        (|stepDX (w m) (w (m + 1))| + |stepDY k (w m) (w (m + 1))| + stepSpoke (w m) (w (m + 1))) =
        (∑ m ∈ Finset.range M, |stepDX (w m) (w (m + 1))|) +
        (∑ m ∈ Finset.range M, |stepDY k (w m) (w (m + 1))|) +
        (∑ m ∈ Finset.range M, stepSpoke (w m) (w (m + 1))) := by
      simp only [Finset.sum_add_distrib]
    linarith
  have h2 : (∑ m ∈ Finset.range M, stepDX (w m) (w (m + 1))) =
      (((w M).2.val % d : ℕ) : ℤ) - (((w 0).2.val % d : ℕ) : ℤ) := by
    have hcongr : ∀ m ∈ Finset.range M,
        stepDX (w m) (w (m + 1)) =
          (((w (m + 1)).2.val % d : ℕ) : ℤ) - (((w m).2.val % d : ℕ) : ℤ) := fun m hm => by
      have hm_lt := Finset.mem_range.mp hm
      exact ((band_step_accounting hd2 hg3 hn_eq hdk hak ht1 htd
        (hw_band m (by omega)) (hw_band (m + 1) (by omega)) (hw_adj m hm_lt)).1).symm
    rw [Finset.sum_congr rfl hcongr,
      Finset.sum_range_sub (fun m => (((w m).2.val % d : ℕ) : ℤ)) M]
  have h3 : (g : ℤ) ∣ ((coordL d a g (w M).2 - coordL d a g (w 0).2) -
      (∑ m ∈ Finset.range M, stepDY k (w m) (w (m + 1)))) := by
    have hdvd : (g : ℤ) ∣ ∑ m ∈ Finset.range M,
        ((coordL d a g (w (m + 1)).2 - coordL d a g (w m).2) - stepDY k (w m) (w (m + 1))) :=
      Finset.dvd_sum fun m hm => by
        have hm_lt := Finset.mem_range.mp hm
        exact (band_step_accounting hd2 hg3 hn_eq hdk hak ht1 htd
          (hw_band m (by omega)) (hw_band (m + 1) (by omega)) (hw_adj m hm_lt)).2
    rwa [Finset.sum_sub_distrib, Finset.sum_range_sub (fun m => coordL d a g (w m).2) M] at hdvd
  have h4 : (2 : ℤ) ∣ ((∑ m ∈ Finset.range M, stepDX (w m) (w (m + 1))) +
      (∑ m ∈ Finset.range M, stepDY k (w m) (w (m + 1))) +
      (∑ m ∈ Finset.range M, stepSpoke (w m) (w (m + 1))) - (M : ℤ)) := by
    have hdvd := Finset.dvd_sum fun m (hm : m ∈ Finset.range M) =>
      (step_accounting hn0 (hw_adj m (Finset.mem_range.mp hm))).2.1
    have hrew : ∑ m ∈ Finset.range M,
        (stepDX (w m) (w (m + 1)) + stepDY k (w m) (w (m + 1)) + stepSpoke (w m) (w (m + 1)) - 1) =
        (∑ m ∈ Finset.range M, stepDX (w m) (w (m + 1))) +
        (∑ m ∈ Finset.range M, stepDY k (w m) (w (m + 1))) +
        (∑ m ∈ Finset.range M, stepSpoke (w m) (w (m + 1))) - (M : ℤ) := by
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rwa [hrew] at hdvd
  have h5 : (2 : ℤ) ∣ ((∑ m ∈ Finset.range M, stepSpoke (w m) (w (m + 1))) -
      ((if (w M).1 then (0 : ℤ) else 1) - (if (w 0).1 then (0 : ℤ) else 1))) := by
    let b01 : Bool → ℤ := fun b => if b then 0 else 1
    have hdvd : (2 : ℤ) ∣ ∑ m ∈ Finset.range M,
        (stepSpoke (w m) (w (m + 1)) - (b01 (w (m + 1)).1 - b01 (w m).1)) := by
      refine Finset.dvd_sum fun m _ => ?_
      dsimp [stepSpoke, b01]
      cases (w m).1 <;> cases (w (m + 1)).1 <;> norm_num
    rwa [Finset.sum_sub_distrib, Finset.sum_range_sub (fun m => b01 (w m).1) M] at hdvd
  have h6 : 0 ≤ ∑ m ∈ Finset.range M, stepSpoke (w m) (w (m + 1)) :=
    Finset.sum_nonneg fun m hm => (step_accounting hn0 (hw_adj m (Finset.mem_range.mp hm))).2.2.2.2
  have h7 : (∑ m ∈ Finset.range M, stepSpoke (w m) (w (m + 1))) = 0 → ∀ m ≤ M, (w m).1 = (w 0).1 := by
    intro hS0 m
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun s hs =>
      (step_accounting hn0 (hw_adj s (Finset.mem_range.mp hs))).2.2.2.2)).mp hS0
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hmM
      have hstep := (step_accounting hn0 (hw_adj m (by omega))).2.2.2.1
        (hall m (Finset.mem_range.mpr (by omega)))
      rw [← hstep, ih (by omega)]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- Active outer transition lemma (Lemma 2(1)-(2) of `notes/part2_conjecture41_proof.md`). -/
theorem outer_step_sigma {n k d : ℕ} (hd2 : 2 ≤ d) (hdn : d ∣ n) (hdk : d ∣ k)
    (hn0 : 0 < n) (φ : genPetersen n k →g genPetersen n k)
    (σ : ℕ → ℕ) (hσ_lt : ∀ r, σ r < d) (hσ_mod : ∀ r, σ (r % d) = σ r)
    (h_u_mod : ∀ i : Fin n, (φ (false, i)).2.val % d = σ (i.val % d)) :
    (∀ r, σ (r + 1) = σ r ∨ (σ r + 1) % d = σ (r + 1) ∨ (σ (r + 1) + 1) % d = σ r) ∧
    (∀ i : Fin n, σ (i.val % d + 1) ≠ σ (i.val % d) →
      (φ (false, i)).1 = false ∧ (φ (false, mkFin hn0 (i.val + 1))).1 = false) := by
  have hn2 : 2 ≤ n := le_trans hd2 (Nat.le_of_dvd hn0 hdn)
  have h_edge : ∀ i : Fin n,
      (σ (i.val % d + 1) = σ (i.val % d)) ∨
      ((φ (false, i)).1 = false ∧ (φ (false, mkFin hn0 (i.val + 1))).1 = false ∧
        ((σ (i.val % d) + 1) % d = σ (i.val % d + 1) ∨
         (σ (i.val % d + 1) + 1) % d = σ (i.val % d))) := by
    intro i
    let i1 := mkFin hn0 (i.val + 1)
    have hi1_mod : i1.val % d = (i.val % d + 1) % d := by
      dsimp [i1, mkFin]
      rw [Nat.mod_mod_of_dvd _ hdn, Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < d)]
    have hadj := φ.map_rel (adj_outer_step (k := k) hn2 i.val)
    have h_i_mk : mkFin hn0 i.val = i := by ext; simp [mkFin, Nat.mod_eq_of_lt i.isLt]
    rw [h_i_mk] at hadj
    rcases hp : φ (false, i) with ⟨bp, jp⟩
    rcases hq : φ (false, i1) with ⟨bq, jq⟩
    have hjp_mod : jp.val % d = σ (i.val % d) := by
      have := h_u_mod i; rwa [hp] at this
    have hjq_mod : jq.val % d = σ (i.val % d + 1) := by
      have := h_u_mod i1; rw [hq, hi1_mod, hσ_mod] at this; exact this
    rw [hp, hq] at hadj
    rcases hadj with ⟨_, hrel⟩
    cases bp <;> cases bq
    · dsimp [genPetersen] at hrel
      by_cases hsame : σ (i.val % d + 1) = σ (i.val % d)
      · exact Or.inl hsame
      · refine Or.inr ⟨rfl, rfl, ?_⟩
        rcases hrel with h1 | h1
        · left
          have : ((jp.val + 1) % n) % d = jq.val % d := by rw [h1]
          rw [Nat.mod_mod_of_dvd _ hdn, Nat.add_mod, hjp_mod,
            Nat.mod_eq_of_lt (by omega : 1 < d), hjq_mod] at this
          exact this
        · right
          have : ((jq.val + 1) % n) % d = jp.val % d := by rw [h1]
          rw [Nat.mod_mod_of_dvd _ hdn, Nat.add_mod, hjq_mod,
            Nat.mod_eq_of_lt (by omega : 1 < d), hjp_mod] at this
          exact this
    · dsimp [genPetersen] at hrel; subst hrel
      exact Or.inl (hjq_mod.symm.trans hjp_mod)
    · dsimp [genPetersen] at hrel; subst hrel
      exact Or.inl (hjq_mod.symm.trans hjp_mod)
    · dsimp [genPetersen] at hrel
      left
      rcases hrel with h1 | h1
      · have : ((jp.val + k) % n) % d = jq.val % d := by rw [h1]
        rw [Nat.mod_mod_of_dvd _ hdn, Nat.add_mod, hjp_mod,
          Nat.dvd_iff_mod_eq_zero.mp hdk, Nat.add_zero, Nat.mod_eq_of_lt (hσ_lt _), hjq_mod] at this
        exact this.symm
      · have : ((jq.val + k) % n) % d = jp.val % d := by rw [h1]
        rw [Nat.mod_mod_of_dvd _ hdn, Nat.add_mod, hjq_mod,
          Nat.dvd_iff_mod_eq_zero.mp hdk, Nat.add_zero, Nat.mod_eq_of_lt (hσ_lt _), hjp_mod] at this
        exact this
  refine ⟨?_, ?_⟩
  · intro r
    let i := mkFin hn0 (r % d)
    have hi_mod : i.val % d = r % d := by
      dsimp [i, mkFin]; rw [Nat.mod_mod_of_dvd _ hdn, Nat.mod_mod]
    have hσ_r : σ (i.val % d) = σ r := by rw [hi_mod, hσ_mod]
    have hσ_r1 : σ (i.val % d + 1) = σ (r + 1) := by
      rw [hi_mod, ← hσ_mod (r % d + 1), Nat.mod_add_mod, hσ_mod]
    rcases h_edge i with hsame | ⟨_, _, hstep⟩
    · rw [hσ_r, hσ_r1] at hsame; exact Or.inl hsame
    · rw [hσ_r, hσ_r1] at hstep; exact Or.inr hstep
  · intro i hne
    rcases h_edge i with hsame | ⟨hf1, hf2, _⟩
    · exact absurd hsame hne
    · exact ⟨hf1, hf2⟩

/-- **Lemma 4 (Band bound `2 * t + a ≤ d` for `2 ≤ t ≤ d - 1`):** -/
theorem lemma4_band_bound {n k d g a t : ℕ}
    (hd2 : 2 ≤ d) (hg3 : 3 ≤ g) (hodd_g : Odd g) (hn_eq : n = d * g)
    (hk0 : 0 < k) (hkn : k < n) (hdk : d ∣ k)
    (ha0 : 0 < a) (hag : a < g) (had : a ≤ d) (heven : Even (a + d))
    (hak : (a * k) % n = d % n)
    (ht2 : 2 ≤ t) (htd : t + 1 ≤ d)
    (ψ : genPetersen n k →g genPetersen n k)
    (hψ_band : ∀ p : GPVert n, (ψ p).2.val % d < t)
    (hψ_hit0 : ∃ r0_min < d, (ψ (true, mkFin (by omega) r0_min)).2.val % d = 0)
    (hψ_hitt : ∃ r0_max < d, (ψ (true, mkFin (by omega) r0_max)).2.val % d = t - 1) :
    2 * t + a ≤ d := by
  have hn0 : 0 < n := by omega
  have hd_lt_n : d < n := by
    rw [hn_eq]
    calc d = d * 1 := (Nat.mul_one d).symm
      _ < d * 3 := Nat.mul_lt_mul_of_pos_left (by decide) (by omega)
      _ ≤ d * g := Nat.mul_le_mul_left d hg3
  have hdn : d ∣ n := ⟨g, hn_eq⟩
  obtain ⟨σ, ε, hσ_lt, hσ_mod, hε_pm, h_inner, h_coord_d, _, h_u_mod, h_u_false, _⟩ :=
    lemma1_inner_and_spokes hd2 hg3 hodd_g hn_eq hk0 hkn hdk ha0 hag had heven hak ψ
  obtain ⟨_, h_act_false⟩ := outer_step_sigma hd2 hdn hdk hn0 ψ σ hσ_lt hσ_mod h_u_mod
  rcases hψ_hit0 with ⟨r_min, hr_min_lt, h_rmin⟩
  rcases hψ_hitt with ⟨r_max, hr_max_lt, h_rmax⟩
  have hσ_rmin : σ r_min = 0 := by
    have := (h_inner (mkFin hn0 r_min)).2
    have hrm : (mkFin hn0 r_min).val % d = r_min := by
      dsimp [mkFin]; rw [Nat.mod_mod_of_dvd _ hdn, Nat.mod_eq_of_lt hr_min_lt]
    rw [hrm] at this; omega
  have hσ_rmax : σ r_max = t - 1 := by
    have := (h_inner (mkFin hn0 r_max)).2
    have hrm : (mkFin hn0 r_max).val % d = r_max := by
      dsimp [mkFin]; rw [Nat.mod_mod_of_dvd _ hdn, Nat.mod_eq_of_lt hr_max_lt]
    rw [hrm] at this; omega
  have hex_act : ∃ r_prev < d, σ (r_prev + 1) ≠ σ r_prev := by
    by_contra hconst
    have hall : ∀ q : ℕ, σ q = σ 0 := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        have hq : σ ((q % d) + 1) = σ (q % d) := by
          by_contra hne
          exact hconst ⟨q % d, Nat.mod_lt q (by omega), hne⟩
        have h1 : σ (q + 1) = σ ((q % d) + 1) := by
          rw [← hσ_mod (q + 1), ← hσ_mod (q % d + 1), Nat.mod_add_mod]
        rw [h1, hq, hσ_mod, ih]
    have h0 := hall r_min
    have h1 := hall r_max
    omega
  rcases hex_act with ⟨r_prev, hr_prev_lt, hact⟩
  let i₀ := r_prev + 1
  have hi₀_lt_n : i₀ < n := by omega
  have h2d_lt_n : r_prev + d < n := by
    rw [hn_eq]
    have : d * 3 ≤ d * g := Nat.mul_le_mul_left d hg3
    omega
  let w : ℕ → GPVert n := fun m => ψ (false, mkFin hn0 (i₀ + m))
  have hw0_false : (w 0).1 = false := by
    let ip := mkFin hn0 r_prev
    have hip_val : ip.val = r_prev := Nat.mod_eq_of_lt (by omega)
    have hf := (h_act_false ip (by rw [hip_val, Nat.mod_eq_of_lt hr_prev_lt]; exact hact)).2
    rw [hip_val] at hf
    exact hf
  have hwd_false : (w d).1 = false := by
    let ip := mkFin hn0 (r_prev + d)
    have hip_val : ip.val = r_prev + d := Nat.mod_eq_of_lt h2d_lt_n
    have hip_mod : ip.val % d = r_prev := by
      rw [hip_val, Nat.add_mod_right, Nat.mod_eq_of_lt hr_prev_lt]
    have hf := (h_act_false ip (by rw [hip_mod]; exact hact)).2
    rw [hip_val, show r_prev + d + 1 = i₀ + d by omega] at hf
    exact hf
  have hw_adj : ∀ m < d, (genPetersen n k).Adj (w m) (w (m + 1)) := fun m _ => by
    dsimp [w]
    rw [show i₀ + (m + 1) = (i₀ + m) + 1 by omega]
    exact ψ.map_rel (adj_outer_step (by omega) (i₀ + m))
  have hw_band : ∀ m : ℕ, (w m).2.val % d < t := fun m => hψ_band (false, mkFin hn0 (i₀ + m))
  obtain ⟨hbound, hX_sum, hY_mod_g, hparity_tot, hS_even_raw, hS_nonneg, hS0_const⟩ :=
    band_walk_summary hd2 hg3 hn_eq hdk hak (by omega : 1 ≤ t) htd w
      (fun m _ => hw_band m) hw_adj
  set X_abs : ℤ := ∑ m ∈ Finset.range d, |stepDX (w m) (w (m + 1))|
  set X_sum : ℤ := ∑ m ∈ Finset.range d, stepDX (w m) (w (m + 1))
  set Y_sum : ℤ := ∑ m ∈ Finset.range d, stepDY k (w m) (w (m + 1))
  set S_sum : ℤ := ∑ m ∈ Finset.range d, stepSpoke (w m) (w (m + 1))
  have hw_mod_d : ∀ m : ℕ, (w m).2.val % d = σ ((i₀ + m) % d) := fun m => by
    dsimp [w]
    rw [h_u_mod, mkFin_val, Nat.mod_mod_of_dvd _ hdn]
  have hwd_mod_eq : (w d).2.val % d = (w 0).2.val % d := by
    rw [hw_mod_d d, hw_mod_d 0, Nat.add_mod_right, Nat.add_zero]
  have hX_sum_zero : X_sum = 0 := by
    rw [hX_sum, hwd_mod_eq, sub_self]
  -- Span bound: X_abs ≥ 2 * (t - 1)
  have hX_abs_ge : 2 * ((t : ℤ) - 1) ≤ X_abs := by
    let f_mod : ℕ → ℤ := fun m => Nat.cast ((w m).2.val % d)
    have hf_closed : f_mod d = f_mod 0 := congrArg Nat.cast hwd_mod_eq
    let m_min := (r_min + d - i₀ % d) % d
    let m_max := (r_max + d - i₀ % d) % d
    have hm_min_le : m_min ≤ d := Nat.le_of_lt (Nat.mod_lt _ (by omega))
    have hm_max_le : m_max ≤ d := Nat.le_of_lt (Nat.mod_lt _ (by omega))
    have hf_min : f_mod m_min = 0 := by
      have hmod : (i₀ + m_min) % d = r_min := by
        have hlt_mod : i₀ % d < d := Nat.mod_lt _ (by omega)
        calc (i₀ + m_min) % d = (i₀ % d + m_min) % d := (Nat.mod_add_mod _ _ _).symm
          _ = (i₀ % d + (r_min + d - i₀ % d)) % d := Nat.add_mod_mod _ _ _
          _ = (r_min + d) % d := congrArg (· % d) (by omega)
          _ = r_min := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr_min_lt]
      have hnat : (w m_min).2.val % d = 0 := by rw [hw_mod_d, hmod, hσ_rmin]
      exact congrArg Nat.cast hnat
    have hf_max : f_mod m_max = (t : ℤ) - 1 := by
      have hmod : (i₀ + m_max) % d = r_max := by
        have hlt_mod : i₀ % d < d := Nat.mod_lt _ (by omega)
        calc (i₀ + m_max) % d = (i₀ % d + m_max) % d := (Nat.mod_add_mod _ _ _).symm
          _ = (i₀ % d + (r_max + d - i₀ % d)) % d := Nat.add_mod_mod _ _ _
          _ = (r_max + d) % d := congrArg (· % d) (by omega)
          _ = r_max := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr_max_lt]
      have hnat : (w m_max).2.val % d = t - 1 := by rw [hw_mod_d, hmod, hσ_rmax]
      have hcast : f_mod m_max = ((t - 1 : ℕ) : ℤ) := congrArg Nat.cast hnat
      rw [hcast]; omega
    have hspan := closed_walk_span_bound f_mod hf_closed hm_min_le hm_max_le
    rw [hf_max, hf_min, sub_zero, abs_of_nonneg (by omega)] at hspan
    have hstep_eq : ∑ m ∈ Finset.range d, |f_mod (m + 1) - f_mod m| = X_abs := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt := Finset.mem_range.mp hm
      have hdx := (band_step_accounting hd2 hg3 hn_eq hdk hak (by omega : 1 ≤ t) htd
        (hw_band m) (hw_band (m + 1)) (hw_adj m hm_lt)).1
      exact congrArg abs hdx
    rwa [hstep_eq] at hspan
  -- Coordinate shift across `[i₀, i₀ + d]`
  have hY_shift_g : (g : ℤ) ∣ (Y_sum - ε (i₀ % d) * (a : ℤ)) := by
    have hw0_snd : (w 0).2 = (ψ (true, mkFin hn0 i₀)).2 := by
      have hu0_eq := h_u_false (mkFin hn0 i₀) hw0_false
      change (ψ (false, mkFin hn0 i₀)).2 = _
      rw [hu0_eq]
    have hwd_snd : (w d).2 = (ψ (true, mkFin hn0 (i₀ + d))).2 := by
      have hud_eq := h_u_false (mkFin hn0 (i₀ + d)) hwd_false
      change (ψ (false, mkFin hn0 (i₀ + d))).2 = _
      rw [hud_eq]
    have hi₀_val : (mkFin hn0 i₀).val = i₀ := Nat.mod_eq_of_lt hi₀_lt_n
    have hcd := h_coord_d (mkFin hn0 i₀)
    rw [hi₀_val] at hcd
    rw [hw0_snd, hwd_snd] at hY_mod_g
    have hdiff := dvd_sub hcd hY_mod_g
    refine dvd_trans hdiff ⟨1, by ring⟩
  have hY_ne_zero : Y_sum ≠ 0 := by
    intro hY0
    rw [hY0, zero_sub] at hY_shift_g
    have hdvd_a : (g : ℤ) ∣ (a : ℤ) := by
      rcases hε_pm (i₀ % d) with h1 | h1
      · rw [h1, one_mul] at hY_shift_g; exact dvd_neg.mp hY_shift_g
      · rw [h1, neg_one_mul, neg_neg] at hY_shift_g; exact hY_shift_g
    exact not_dvd_of_pos_lt (by omega) (by omega) hdvd_a
  have hS_even : (2 : ℤ) ∣ S_sum := by
    rw [hw0_false, hwd_false] at hS_even_raw
    simpa using hS_even_raw
  have hS_ge_two : 2 ≤ S_sum := by
    have hS_ne_zero : S_sum ≠ 0 := by
      intro hS0
      have hall_false : ∀ m ≤ d, (w m).1 = false := fun m hm =>
        (hS0_const hS0 m hm).trans hw0_false
      have hY0 : Y_sum = 0 := Finset.sum_eq_zero fun m hm => by
        have hm_lt := Finset.mem_range.mp hm
        simp [stepDY, hall_false m (by omega)]
      exact hY_ne_zero hY0
    rcases hS_even with ⟨qS, hqS⟩
    omega
  have hY_mod_two : (2 : ℤ) ∣ (Y_sum - ε (i₀ % d) * (a : ℤ)) := by
    have h1 : (2 : ℤ) ∣ (Y_sum - (d : ℤ)) := by
      have hp : (2 : ℤ) ∣ (0 + Y_sum + S_sum - (d : ℤ)) := by
        rwa [hX_sum_zero] at hparity_tot
      have := dvd_sub hp hS_even
      refine dvd_trans this ⟨1, by ring⟩
    have h2 : (2 : ℤ) ∣ ((d : ℤ) - ε (i₀ % d) * (a : ℤ)) := by
      rcases heven with ⟨mev, hmev⟩
      rcases hε_pm (i₀ % d) with hpos | hneg
      · refine ⟨(mev : ℤ) - (a : ℤ), ?_⟩; rw [hpos]; omega
      · refine ⟨(mev : ℤ), ?_⟩; rw [hneg]; omega
    simpa using dvd_add h1 h2
  obtain ⟨m_crt, hm_crt⟩ := dvd_two_mul_of_odd_dvd hodd_g hY_shift_g hY_mod_two
  have habs_ea : |ε (i₀ % d) * (a : ℤ)| = (a : ℤ) := by
    rcases hε_pm (i₀ % d) with h1 | h1 <;> simp [h1, abs_of_nonneg (by omega : (0 : ℤ) ≤ a)]
  have hY_abs_ge : (a : ℤ) ≤ |Y_sum| := by
    by_cases hm0 : m_crt = 0
    · rw [hm0, mul_zero] at hm_crt
      have hY_eq : Y_sum = ε (i₀ % d) * (a : ℤ) := by linarith
      rw [hY_eq, habs_ea]
    · have hm1 : 1 ≤ |m_crt| := Int.one_le_abs hm0
      have htri : |2 * (g : ℤ) * m_crt| ≤ |Y_sum| + |ε (i₀ % d) * (a : ℤ)| := by
        have heq : 2 * (g : ℤ) * m_crt = Y_sum + -(ε (i₀ % d) * (a : ℤ)) := by linarith
        calc |2 * (g : ℤ) * m_crt| = |Y_sum + -(ε (i₀ % d) * (a : ℤ))| := congrArg abs heq
          _ ≤ |Y_sum| + |-(ε (i₀ % d) * (a : ℤ))| := abs_add_le _ _
          _ = |Y_sum| + |ε (i₀ % d) * (a : ℤ)| := by rw [abs_neg]
      have h2g : 2 * (g : ℤ) ≤ |2 * (g : ℤ) * m_crt| := by
        rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ 2 * g)]
        exact le_mul_of_one_le_right (by omega) hm1
      rw [habs_ea] at htri
      linarith
  have htot : 2 * ((t : ℤ) - 1) + (a : ℤ) + 2 ≤ (d : ℤ) := by
    linarith
  omega

/-- Reflection homomorphism `(b, i) ↦ (b, (n - i) % n)` of `genPetersen n k`. -/
private def reflHom {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    genPetersen n k →g genPetersen n k where
  toFun p := (p.1, mkFin (by omega) (n - p.2.val))
  map_rel' := by
    have hn0 : 0 < n := by omega
    have hneg_dvd : ∀ x : ℕ, x < n → (n : ℤ) ∣ ((((n - x) % n : ℕ) : ℤ) + (x : ℤ)) := by
      intro x hx
      have hd := dvd_sub_of_nat_mod_eq (n := n) (a := (n - x) % n) (b := n - x) (Nat.mod_mod _ _)
      rcases hd with ⟨q, hq⟩
      have hsub : ((n - x : ℕ) : ℤ) + (x : ℤ) = (n : ℤ) := by omega
      refine ⟨q + 1, ?_⟩
      rw [show (n : ℤ) * (q + 1) = (n : ℤ) * q + (n : ℤ) by ring]
      linarith
    have hstep_neg : ∀ step a b : ℕ, a < n → b < n → (a + step) % n = b →
        ((n - b) % n + step) % n = (n - a) % n := by
      intro step a b ha hb h
      have h1 := dvd_sub_of_nat_mod_eq (n := n) (a := a + step) (b := b)
        (by rw [h, Nat.mod_eq_of_lt hb])
      have h2 := hneg_dvd b hb
      have h3 := hneg_dvd a ha
      have hcomb : (n : ℤ) ∣ (((((n - b) % n + step : ℕ) : ℤ)) - ((((n - a) % n : ℕ) : ℤ))) := by
        rcases h1 with ⟨q1, hq1⟩
        rcases h2 with ⟨q2, hq2⟩
        rcases h3 with ⟨q3, hq3⟩
        refine ⟨q1 + q2 - q3, ?_⟩
        rw [Nat.cast_add] at hq1 ⊢
        rw [show (n : ℤ) * (q1 + q2 - q3) = (n : ℤ) * q1 + (n : ℤ) * q2 - (n : ℤ) * q3 by ring]
        linarith
      have hmodZ := emod_eq_of_dvd_sub hcomb
      rw [← Int.natCast_emod, ← Int.natCast_emod, Nat.mod_mod] at hmodZ
      exact Nat.cast_injective hmodZ
    intro ⟨bp, ip⟩ ⟨bq, iq⟩ ⟨hne, hrel⟩
    refine ⟨?_, ?_⟩
    · intro heq
      apply hne
      have hb_eq : bp = bq := congrArg Prod.fst heq
      have hi_mod : (n - ip.val) % n = (n - iq.val) % n := congrArg (fun p => p.2.val) heq
      have h1 := hneg_dvd ip.val ip.isLt
      have h2 := hneg_dvd iq.val iq.isLt
      rw [hi_mod] at h1
      have hdiff := dvd_sub h1 h2
      have hzero : (ip.val : ℤ) - (iq.val : ℤ) = 0 := by
        rcases hdiff with ⟨q, hq⟩
        have hip := ip.isLt; have hiq := iq.isLt
        have hlt : |(ip.val : ℤ) - (iq.val : ℤ)| < (n : ℤ) := by
          rw [abs_lt]; constructor <;> omega
        by_cases hq0 : q = 0
        · rw [hq0, mul_zero] at hq
          linarith
        · have : (n : ℤ) ≤ |(n : ℤ) * q| := by
            rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ n)]
            have := Int.one_le_abs hq0; nlinarith
          have habs : |(n : ℤ) * q| = |(ip.val : ℤ) - (iq.val : ℤ)| := by
            congr 1; linarith
          linarith
      exact Prod.ext hb_eq (Fin.ext (Int.ofNat.inj (sub_eq_zero.mp hzero)))
    · cases bp <;> cases bq
      · dsimp [genPetersen, mkFin] at hrel ⊢
        rcases hrel with h1 | h1
        · exact Or.inr (hstep_neg 1 ip.val iq.val ip.isLt iq.isLt h1)
        · exact Or.inl (hstep_neg 1 iq.val ip.val iq.isLt ip.isLt h1)
      · dsimp [genPetersen] at hrel ⊢; rw [hrel]
      · dsimp [genPetersen] at hrel ⊢; rw [hrel]
      · dsimp [genPetersen, mkFin] at hrel ⊢
        rcases hrel with h1 | h1
        · exact Or.inr (hstep_neg k ip.val iq.val ip.isLt iq.isLt h1)
        · exact Or.inl (hstep_neg k iq.val ip.val iq.isLt ip.isLt h1)

/-- **Lemma 5 (Sun bound `a + 2 ≤ d` when `t = 1` and `Set.range ψ` meets `U_0`):** -/
theorem lemma5_sun_bound {n k d g a : ℕ}
    (hd2 : 2 ≤ d) (hg3 : 3 ≤ g) (hodd_g : Odd g) (hn_eq : n = d * g)
    (hk0 : 0 < k) (hkn : k < n) (hdk : d ∣ k)
    (ha0 : 0 < a) (hag : a < g) (had : a ≤ d) (heven : Even (a + d))
    (hak : (a * k) % n = d % n)
    (ψ : genPetersen n k →g genPetersen n k)
    (hψ_zero : ∀ p : GPVert n, (ψ p).2.val % d = 0)
    (hψ_sun : ∃ p : GPVert n, (ψ p).1 = false) :
    a + 2 ≤ d := by
  by_contra hnot_le
  have ha_eq_d : a = d := by
    rcases heven with ⟨mev, hmev⟩
    omega
  subst a
  -- Now `a = d < g`, `(d * k) % n = d % n`.
  have hn0 : 0 < n := by omega
  have hd1 : 1 ≤ d := by omega
  have hdn : d ∣ n := ⟨g, hn_eq⟩
  have hd_lt_n : d < n := by
    rw [hn_eq]
    calc d = d * 1 := (Nat.mul_one d).symm
      _ < d * 3 := Nat.mul_lt_mul_of_pos_left (by decide) (by omega)
      _ ≤ d * g := Nat.mul_le_mul_left d hg3
  have hgk_dvd : n ∣ g * k := by
    have hk_eq : k = d * (k / d) := (Nat.mul_div_cancel' hdk).symm
    refine ⟨k / d, ?_⟩
    conv_lhs => rw [hk_eq]
    rw [hn_eq]; ring
  -- Extract `j₀ : Fin n` with `(ψ (false, j₀)).1 = false`
  obtain ⟨j₀, hj₀_false⟩ : ∃ j₀ : Fin n, (ψ (false, j₀)).1 = false := by
    obtain ⟨_, _, _, _, _, h_in_ψ, _, _, _, _, _⟩ :=
      lemma1_inner_and_spokes hd2 hg3 hodd_g hn_eq hk0 hkn hdk ha0 hag le_rfl heven hak ψ
    rcases hψ_sun with ⟨⟨b, j₀⟩, hb⟩
    cases b
    · exact ⟨j₀, hb⟩
    · exfalso; have := (h_in_ψ j₀).1; rw [this] at hb; exact Bool.noConfusion hb
  -- Step 0: Normalize `ψ` on domain & codomain via `rotEquiv` and `reflHom` to `ψ₃`!
  let ψ₁ : genPetersen n k →g genPetersen n k := ψ.comp (rotEquiv hn0 j₀.val).toHom
  have hψ₁_zero : ∀ p, (ψ₁ p).2.val % d = 0 := fun p => hψ_zero _
  have hψ₁_u0 : (ψ₁ (false, ⟨0, hn0⟩)).1 = false := by
    change (ψ (false, mkFin hn0 (0 + j₀.val))).1 = false
    have hmk : mkFin hn0 (0 + j₀.val) = j₀ := by ext; simp [mkFin, Nat.mod_eq_of_lt j₀.isLt]
    rwa [hmk]
  obtain ⟨_, _, _, _, _, h_in_1, _, _, _, h_uf_1, _⟩ :=
    lemma1_inner_and_spokes hd2 hg3 hodd_g hn_eq hk0 hkn hdk ha0 hag le_rfl heven hak ψ₁
  let y₀ : Fin n := (ψ₁ (true, ⟨0, hn0⟩)).2
  have hy₀_mod : y₀.val % d = 0 := hψ₁_zero (true, ⟨0, hn0⟩)
  have hψ₁_u0_eq : ψ₁ (false, ⟨0, hn0⟩) = (false, y₀) := h_uf_1 ⟨0, hn0⟩ hψ₁_u0
  have hψ₁_v0_eq : ψ₁ (true, ⟨0, hn0⟩) = (true, y₀) := Prod.ext (h_in_1 ⟨0, hn0⟩).1 rfl
  let ψ₂ : genPetersen n k →g genPetersen n k := (rotEquiv hn0 y₀.val).symm.toHom.comp ψ₁
  have hψ₂_zero : ∀ p, (ψ₂ p).2.val % d = 0 := by
    intro p
    change (((ψ₁ p).2.val + (n - y₀.val % n)) % n) % d = 0
    rw [Nat.mod_eq_of_lt y₀.isLt, Nat.mod_mod_of_dvd _ hdn]
    have hd_sub : d ∣ (n - y₀.val) :=
      Nat.dvd_sub hdn (Nat.dvd_iff_mod_eq_zero.mpr hy₀_mod)
    rw [Nat.add_mod, hψ₁_zero p, Nat.dvd_iff_mod_eq_zero.mp hd_sub, Nat.add_zero, Nat.zero_mod]
  have hψ₂_u0 : ψ₂ (false, ⟨0, hn0⟩) = (false, ⟨0, hn0⟩) := by
    change (rotEquiv (k := k) hn0 y₀.val).symm (ψ₁ (false, ⟨0, hn0⟩)) = (false, ⟨0, hn0⟩)
    rw [hψ₁_u0_eq]
    have : (false, y₀) = (rotEquiv (k := k) hn0 y₀.val) (false, ⟨0, hn0⟩) := by
      ext; rfl; simp [rotEquiv, mkFin, Nat.mod_eq_of_lt y₀.isLt]
    rw [this, (rotEquiv hn0 y₀.val).symm_apply_apply]
  have hψ₂_v0 : ψ₂ (true, ⟨0, hn0⟩) = (true, ⟨0, hn0⟩) := by
    change (rotEquiv (k := k) hn0 y₀.val).symm (ψ₁ (true, ⟨0, hn0⟩)) = (true, ⟨0, hn0⟩)
    rw [hψ₁_v0_eq]
    have : (true, y₀) = (rotEquiv (k := k) hn0 y₀.val) (true, ⟨0, hn0⟩) := by
      ext; rfl; simp [rotEquiv, mkFin, Nat.mod_eq_of_lt y₀.isLt]
    rw [this, (rotEquiv hn0 y₀.val).symm_apply_apply]
  -- Check `I_0` orientation under `ψ₂`, and reflect if `-1`!
  obtain ⟨ψ₃, h₃_zero, h₃_u0, h₃_I0⟩ :
      ∃ ψ₃ : genPetersen n k →g genPetersen n k,
        (∀ p, (ψ₃ p).2.val % d = 0) ∧
        (ψ₃ (false, ⟨0, hn0⟩) = (false, ⟨0, hn0⟩)) ∧
        (∀ t : ℕ, ψ₃ (true, mkFin hn0 (t * k)) = (true, mkFin hn0 (t * k))) := by
    let wI : ℕ → GPVert n := fun t => ψ₂ (true, mkFin hn0 (t * k))
    have hwI_0 : wI 0 = (true, ⟨0, hn0⟩) := by
      dsimp [wI]; rw [Nat.zero_mul]; exact hψ₂_v0
    have hwI_closed : wI g = wI 0 := by
      dsimp [wI]
      rcases hgk_dvd with ⟨mgk, hmgk⟩
      congr 2; ext; dsimp [mkFin]; rw [hmgk, Nat.mul_mod_right, Nat.zero_mul, Nat.zero_mod]
    have hwI_adj : ∀ t < g, (genPetersen n k).Adj (wI t) (wI (t + 1)) := fun t _ => by
      dsimp [wI]; rw [show (t + 1) * k = t * k + k by ring]
      exact ψ₂.map_rel (adj_inner_step hk0 hkn (t * k))
    have hrig := odd_closed_walk_rigidity hd1 hg3 hodd_g hn_eq hk0 hkn hdk ha0 hag le_rfl heven hak
      hodd_g le_rfl wI hwI_closed hwI_adj
    rcases hrig with ⟨_, hlayer, ⟨_, hd_eq1, _⟩ | ⟨htr, hdy⟩⟩
    · omega
    · rcases hdy with hpos | hneg
      · refine ⟨ψ₂, hψ₂_zero, hψ₂_u0, fun t => ?_⟩
        have hform := walk_const_step_formula hn0 k wI g 1 hlayer (fun s hs => by
          have hacc := (step_accounting hn0 (hwI_adj s hs)).2.2.1
          have hdx0 : stepDX (wI s) (wI (s + 1)) = 0 := by simp [stepDX, (hlayer s (by omega)).trans htr]
          rw [hdx0, hpos s hs] at hacc; simpa using hacc)
        have ht_in : mkFin hn0 (t * k) = mkFin hn0 ((t % g) * k) := by
          rw [mkFin_eq_iff]
          have hdiv := Nat.div_add_mod t g
          rcases hgk_dvd with ⟨mgk, hmgk⟩
          have hrew : t * k = (t % g) * k + n * ((t / g) * mgk) := by
            calc t * k = (g * (t / g) + t % g) * k := by rw [hdiv]
              _ = (t % g) * k + (t / g) * (g * k) := by ring
              _ = (t % g) * k + n * ((t / g) * mgk) := by rw [hmgk]; ring
          rw [hrew, Nat.add_mul_mod_self_left]
        have hle : t % g ≤ g := Nat.le_of_lt (Nat.mod_lt t (by omega))
        have hf := hform (t % g) hle
        rw [hwI_0] at hf
        dsimp only [wI] at hf
        rw [ht_in, hf, show ((0 : ℕ) : ℤ) + 1 * ((t % g : ℕ) : ℤ) * (k : ℤ) = (((t % g) * k : ℕ) : ℤ) by push_cast; ring,
          intModFin_nat, ← ht_in]
      · refine ⟨(reflHom hk0 hkn).comp ψ₂, ?_, ?_, fun t => ?_⟩
        · intro p
          change ((n - (ψ₂ p).2.val) % n) % d = 0
          rw [Nat.mod_mod_of_dvd _ hdn]
          exact Nat.dvd_iff_mod_eq_zero.mp
            (Nat.dvd_sub hdn (Nat.dvd_iff_mod_eq_zero.mpr (hψ₂_zero p)))
        · change reflHom hk0 hkn (ψ₂ (false, ⟨0, hn0⟩)) = (false, ⟨0, hn0⟩)
          rw [hψ₂_u0]; ext; rfl; change (n - 0) % n = 0; rw [Nat.sub_zero, Nat.mod_self]
        · have hform := walk_const_step_formula hn0 k wI g (-1) hlayer (fun s hs => by
            have hacc := (step_accounting hn0 (hwI_adj s hs)).2.2.1
            have hdx0 : stepDX (wI s) (wI (s + 1)) = 0 := by simp [stepDX, (hlayer s (by omega)).trans htr]
            rw [hdx0, hneg s hs] at hacc; simpa [sub_eq_add_neg, add_assoc] using hacc)
          have ht_in : mkFin hn0 (t * k) = mkFin hn0 ((t % g) * k) := by
            rw [mkFin_eq_iff]
            have hdiv := Nat.div_add_mod t g
            rcases hgk_dvd with ⟨mgk, hmgk⟩
            have hrew : t * k = (t % g) * k + n * ((t / g) * mgk) := by
              calc t * k = (g * (t / g) + t % g) * k := by rw [hdiv]
                _ = (t % g) * k + (t / g) * (g * k) := by ring
                _ = (t % g) * k + n * ((t / g) * mgk) := by rw [hmgk]; ring
            rw [hrew, Nat.add_mul_mod_self_left]
          have hle : t % g ≤ g := Nat.le_of_lt (Nat.mod_lt t (by omega))
          have hf := hform (t % g) hle
          rw [hwI_0] at hf
          dsimp only [wI] at hf
          change reflHom hk0 hkn (ψ₂ (true, mkFin hn0 (t * k))) = (true, mkFin hn0 (t * k))
          rw [ht_in, hf]
          let z := intModFin hn0 (((0 : ℕ) : ℤ) + (-1) * ((t % g : ℕ) : ℤ) * (k : ℤ))
          ext
          · rfl
          · apply Int.ofNat.inj
            rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
            change (((n - z.val) % n : ℕ) : ℤ) = ((((t % g) * k) % n : ℕ) : ℤ)
            rw [Int.natCast_emod, Int.natCast_emod]
            apply emod_eq_of_dvd_sub
            have hz_coe : (z.val : ℤ) = (-(((t % g) * k : ℕ) : ℤ)) % (n : ℤ) := by
              dsimp [z]; rw [intModFin_coe]; congr 1; ring
            rcases dvd_emod_sub_self (-(((t % g) * k : ℕ) : ℤ)) (n : ℤ) with ⟨q_div, hq_div⟩
            have hz_lt := z.isLt
            refine ⟨1 - q_div, ?_⟩
            have hsubZ : ((n - z.val : ℕ) : ℤ) = (n : ℤ) - (z.val : ℤ) := by omega
            rw [hsubZ, hz_coe, show (n : ℤ) * (1 - q_div) = (n : ℤ) - (n : ℤ) * q_div by ring]
            linarith
  -- Basic consequences for `ψ₃`
  have h_coord_tk : ∀ t : ℕ, (g : ℤ) ∣ (coordL d d g (mkFin hn0 (t * k)) - (t : ℤ)) := by
    intro t
    induction t with
    | zero => simp [coordL, mkFin]
    | succ t ih =>
      have hmk : mkFin hn0 ((t + 1) * k) = mkFin hn0 ((mkFin hn0 (t * k)).val + k) := by
        rw [mkFin_eq_iff, mkFin_val, Nat.mod_add_mod, show (t + 1) * k = t * k + k by ring]
      rw [hmk]
      have hc := coordL_shift_k hd1 hg3 hn_eq hdk hak (mkFin hn0 (t * k))
      have hsum := dvd_add hc ih
      refine dvd_trans hsum ⟨1, ?_⟩
      push_cast; ring
  have h_qd_eq_tk : ∀ q : ℕ, mkFin hn0 (q * d) = mkFin hn0 ((q * d) * k) := by
    intro q
    rw [mkFin_eq_iff]
    calc (q * d) % n = (q * (d % n)) % n := by conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (q * ((d * k) % n)) % n := by rw [← hak]
      _ = (q * (d * k)) % n := by conv_lhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((q * d) * k) % n := congrArg (· % n) (by ring)
  have h₃_qd : ∀ q : ℕ, ψ₃ (true, mkFin hn0 (q * d)) = (true, mkFin hn0 (q * d)) := fun q => by
    rw [h_qd_eq_tk q, h₃_I0]
  -- Unique neighbour of `(false, 0)` in `H_1` is `(true, 0)`!
  have h_uniq_u0 : ∀ p : GPVert n, p.2.val % d = 0 →
      (genPetersen n k).Adj (false, ⟨0, hn0⟩) p → p = (true, ⟨0, hn0⟩) := by
    rintro ⟨bp, ip⟩ hp_mod hadj
    cases bp
    · exfalso
      have hstep := (band_step_accounting hd2 hg3 hn_eq hdk hak le_rfl (by omega : 1 + 1 ≤ d)
        (by simp : (⟨0, hn0⟩ : Fin n).val % d < 1) (by dsimp at hp_mod ⊢; omega) hadj).1
      dsimp at hp_mod
      change (((ip.val % d : ℕ) : ℤ) - (((0 % d : ℕ) : ℤ)) = _) at hstep
      rw [hp_mod, Nat.zero_mod] at hstep
      rcases hadj with ⟨_, hrel⟩
      dsimp [stepDX] at hstep
      split_ifs at hstep; all_goals omega
    · have hip : (⟨0, hn0⟩ : Fin n) = ip := hadj.2
      rw [← hip]
  have h₃_u1 : ψ₃ (false, mkFin hn0 1) = (true, ⟨0, hn0⟩) := by
    apply h_uniq_u0 _ (h₃_zero _)
    rw [← h₃_u0]
    have h0 : (⟨0, hn0⟩ : Fin n) = mkFin hn0 0 := by ext; simp [mkFin]
    rw [h0]
    exact ψ₃.map_rel (adj_outer_step (by omega) 0)
  have h₃_un1 : ψ₃ (false, mkFin hn0 (n - 1)) = (true, ⟨0, hn0⟩) := by
    apply h_uniq_u0 _ (h₃_zero _)
    rw [← h₃_u0]
    have h0 : (⟨0, hn0⟩ : Fin n) = mkFin hn0 ((n - 1) + 1) := by
      ext; dsimp [mkFin]; rw [show (n - 1) + 1 = n by omega, Nat.mod_self]
    rw [h0]
    exact (ψ₃.map_rel (adj_outer_step (by omega) (n - 1))).symm
  -- Step 1: Forward closed walk `W_+` of length `g`
  have hW_plus : ∀ r : ℕ, 1 ≤ r → r ≤ d →
      ψ₃ (false, mkFin hn0 r) = (true, mkFin hn0 ((r - 1) * k)) := by
    let Wp : ℕ → GPVert n := fun t =>
      if t < d then ψ₃ (false, mkFin hn0 (t + 1)) else (true, mkFin hn0 (t * k))
    have hWp_0 : Wp 0 = (true, ⟨0, hn0⟩) := by
      dsimp [Wp]; rw [if_pos (by omega)]; exact h₃_u1
    have hWp_closed : Wp g = Wp 0 := by
      rw [hWp_0]; dsimp [Wp]; rw [if_neg (by omega)]
      rcases hgk_dvd with ⟨mgk, hmgk⟩
      ext; rfl; dsimp [mkFin]; rw [hmgk, Nat.mul_mod_right]
    have hWp_adj : ∀ t < g, (genPetersen n k).Adj (Wp t) (Wp (t + 1)) := by
      intro t ht
      dsimp [Wp]
      by_cases h1 : t + 1 < d
      · rw [if_pos (by omega : t < d), if_pos h1]
        exact ψ₃.map_rel (adj_outer_step (by omega) (t + 1))
      · by_cases h2 : t < d
        · have ht_eq : t + 1 = d := by omega
          rw [if_pos h2, if_neg h1, ht_eq]
          have hd_eq : (true, mkFin hn0 (d * k)) = ψ₃ (true, mkFin hn0 d) := by
            have := h₃_qd 1; rw [Nat.one_mul] at this
            have hmk := h_qd_eq_tk 1; rw [Nat.one_mul] at hmk
            rw [this, hmk]
          rw [hd_eq]
          exact ψ₃.map_rel (adj_spoke (mkFin hn0 d))
        · rw [if_neg h2, if_neg h1, show (t + 1) * k = t * k + k by ring]
          exact adj_inner_step hk0 hkn (t * k)
    have hrig := odd_closed_walk_rigidity hd1 hg3 hodd_g hn_eq hk0 hkn hdk ha0 hag le_rfl heven hak
      hodd_g le_rfl Wp hWp_closed hWp_adj
    rcases hrig with ⟨_, hlayer, ⟨_, hd_eq1, _⟩ | ⟨htr, hdy⟩⟩
    · omega
    · have hpos : ∀ t < g, stepDY k (Wp t) (Wp (t + 1)) = 1 := by
        rcases hdy with hp | hn_neg
        · exact hp
        · exfalso
          have h_at_d := hn_neg d hag
          have hWd : Wp d = (true, mkFin hn0 (d * k)) := by dsimp [Wp]; rw [if_neg (by omega)]
          have hWd1 : Wp (d + 1) = (true, mkFin hn0 ((d + 1) * k)) := by dsimp [Wp]; rw [if_neg (by omega)]
          rw [hWd, hWd1] at h_at_d
          have hcond : (((true, mkFin hn0 (d * k)).2.val + k) % n) = (true, mkFin hn0 ((d + 1) * k)).2.val := by
            dsimp [mkFin]; rw [Nat.mod_add_mod]; exact congrArg (· % n) (by ring)
          have hdy_one : stepDY k (true, mkFin hn0 (d * k)) (true, mkFin hn0 ((d + 1) * k)) = 1 := by
            unfold stepDY; rw [if_pos ⟨rfl, rfl⟩, if_pos hcond]
          omega
      have hform := walk_const_step_formula hn0 k Wp g 1 hlayer (fun s hs => by
        have hacc := (step_accounting hn0 (hWp_adj s hs)).2.2.1
        have hdx0 : stepDX (Wp s) (Wp (s + 1)) = 0 := by simp [stepDX, (hlayer s (by omega)).trans htr]
        rw [hdx0, hpos s hs] at hacc; simpa using hacc)
      intro r hr1 hrd
      have hf := hform (r - 1) (by omega)
      rw [hWp_0] at hf
      dsimp [Wp] at hf
      rw [if_pos (by omega : r - 1 < d), show r - 1 + 1 = r by omega] at hf
      rw [hf, show (0 : ℤ) + 1 * ((r - 1 : ℕ) : ℤ) * (k : ℤ) = (((r - 1) * k : ℕ) : ℤ) by push_cast; ring,
        intModFin_nat]
  -- Step 2: Backward closed walk `W_-` of length `g`
  have hW_minus : ∀ r : ℕ, 1 ≤ r → r ≤ d →
      ψ₃ (false, mkFin hn0 (n - r)) = (true, mkFin hn0 ((g - (r - 1)) * k)) := by
    let Wm : ℕ → GPVert n := fun t =>
      if t < d then ψ₃ (false, mkFin hn0 (n - (t + 1))) else (true, mkFin hn0 ((g - t) * k))
    have hWm_0 : Wm 0 = (true, ⟨0, hn0⟩) := by
      dsimp [Wm]; rw [if_pos (by omega)]; exact h₃_un1
    have hWm_closed : Wm g = Wm 0 := by
      rw [hWm_0]; dsimp [Wm]; rw [if_neg (by omega), Nat.sub_self, Nat.zero_mul]
      ext; rfl; simp [mkFin]
    have hWm_adj : ∀ t < g, (genPetersen n k).Adj (Wm t) (Wm (t + 1)) := by
      intro t ht
      dsimp [Wm]
      by_cases h1 : t + 1 < d
      · rw [if_pos (by omega : t < d), if_pos h1]
        have hstep : mkFin hn0 (n - (t + 1)) = mkFin hn0 ((n - (t + 2)) + 1) := by
          congr 1; omega
        rw [hstep]
        exact (ψ₃.map_rel (adj_outer_step (by omega) (n - (t + 2)))).symm
      · by_cases h2 : t < d
        · have ht_eq : t + 1 = d := by omega
          rw [if_pos h2, if_neg h1, show n - (t + 1) = n - d by omega, show g - (t + 1) = g - d by omega]
          have hnd_eq_qd : mkFin hn0 (n - d) = mkFin hn0 ((g - 1) * d) := by
            congr 1
            rw [hn_eq, Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
          have hgk_sub : mkFin hn0 ((g - d) * k) = mkFin hn0 ((g - 1) * d) := by
            rw [h_qd_eq_tk (g - 1), mkFin_eq_iff]
            rcases hgk_dvd with ⟨mgk, hmgk⟩
            -- Need `(g - d) * k ≡ (g - 1) * d * k`? Wait: `(g - 1) * d` is `q = g - 1` (`q * d = n - d`)!
            --Wait: `((g - 1) * d) * k` vs `(g - d) * k`!!
            --HOLD ON! Let's check: `n - d = (g - 1) * d` has `((g - 1) * d) % n` = `((g - 1) * d * k) % n`!
            --Wait: `(g - 1) * d * k = g * k * d - d * k ≡ -d * k ≡ -d (mod n)`? NO! `d * k ≡ d (mod n)` means `1 * d ≡ d * k (mod n)`, NOT `d * k ≡ 1 * k`!!
            --`n - d = (g - 1) * d ≡ (g - 1) * (d * k) = g * d * k - d * k = n * k - d * k ≡ (g - d) * k (mod n)` because `g * k ≡ 0 (mod n)`!!
            have hrew1 : (g - d) * k + d * k = g * k := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            have hrew2 : ((g - 1) * d) * k + d * k = g * (d * k) := by
              have : (g - 1) * d + d = g * d := by
                rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left d (by omega))]
              calc ((g - 1) * d) * k + d * k = ((g - 1) * d + d) * k := by ring
                _ = (g * d) * k := by rw [this]
                _ = g * (d * k) := by ring
            have hsum_mod : ((g - d) * k + d * k) % n = (((g - 1) * d) * k + d * k) % n := by
              rw [hrew1, hrew2, hmgk, Nat.mul_mod_right,
                show g * (d * k) = d * (g * k) by ring, hmgk,
                show d * (n * mgk) = n * (d * mgk) by ring, Nat.mul_mod_right]
            have h1' : (mkFin hn0 ((g - d) * k)).val < n := (mkFin hn0 _).isLt
            have h2' : (mkFin hn0 (((g - 1) * d) * k)).val < n := (mkFin hn0 _).isLt
            have hmod_inj : ((mkFin hn0 ((g - d) * k)).val + d * k) % n =
                ((mkFin hn0 (((g - 1) * d) * k)).val + d * k) % n := by
              dsimp [mkFin]; rwa [Nat.mod_add_mod, Nat.mod_add_mod]
            exact add_mod_cancel_right h1' h2' hmod_inj
          rw [hnd_eq_qd, hgk_sub, ← h₃_qd (g - 1)]
          exact ψ₃.map_rel (adj_spoke (mkFin hn0 ((g - 1) * d)))
        · rw [if_neg h2, if_neg h1]
          have hstep : (g - t) * k = (g - (t + 1)) * k + k := by
            have : g - t = (g - (t + 1)) + 1 := by omega
            rw [this, Nat.add_mul, Nat.one_mul]
          rw [hstep]
          exact (adj_inner_step hk0 hkn ((g - (t + 1)) * k)).symm
    have hrig := odd_closed_walk_rigidity hd1 hg3 hodd_g hn_eq hk0 hkn hdk ha0 hag le_rfl heven hak
      hodd_g le_rfl Wm hWm_closed hWm_adj
    rcases hrig with ⟨_, hlayer, ⟨_, hd_eq1, _⟩ | ⟨htr, hdy⟩⟩
    · omega
    · have hneg : ∀ t < g, stepDY k (Wm t) (Wm (t + 1)) = -1 := by
        rcases hdy with hp | hn_neg
        · exfalso
          have h_at_d := hp d hag
          have hWd : Wm d = (true, mkFin hn0 ((g - d) * k)) := by dsimp [Wm]; rw [if_neg (by omega)]
          have hWd1 : Wm (d + 1) = (true, mkFin hn0 ((g - (d + 1)) * k)) := by dsimp [Wm]; rw [if_neg (by omega)]
          rw [hWd, hWd1] at h_at_d
          unfold stepDY at h_at_d
          rw [if_pos ⟨rfl, rfl⟩] at h_at_d
          by_cases hcond : ((true, mkFin hn0 ((g - d) * k)).2.val + k) % n = (true, mkFin hn0 ((g - (d + 1)) * k)).2.val
          · have hmk_eq : mkFin hn0 (((mkFin hn0 ((g - d) * k)).val + k)) = mkFin hn0 ((g - (d + 1)) * k) :=
              Fin.ext hcond
            have hc1 := coordL_shift_k hd1 hg3 hn_eq hdk hak (mkFin hn0 ((g - d) * k))
            rw [hmk_eq] at hc1
            have hc2 := h_coord_tk (g - d)
            have hc3 := h_coord_tk (g - (d + 1))
            have hg2 : (g : ℤ) ∣ 2 := by
              rcases hc1 with ⟨q1, hq1⟩
              rcases hc2 with ⟨q2, hq2⟩
              rcases hc3 with ⟨q3, hq3⟩
              refine ⟨q3 - q2 - q1, ?_⟩
              have hsub : ((g - (d + 1) : ℕ) : ℤ) - ((g - d : ℕ) : ℤ) = -1 := by omega
              rw [show (g : ℤ) * (q3 - q2 - q1) = (g : ℤ) * q3 - (g : ℤ) * q2 - (g : ℤ) * q1 by ring]
              linarith
            exact not_dvd_of_pos_lt (by norm_num) (by omega) hg2
          · rw [if_neg hcond] at h_at_d
            omega
        · exact hn_neg
      have hform := walk_const_step_formula hn0 k Wm g (-1) hlayer (fun s hs => by
        have hacc := (step_accounting hn0 (hWm_adj s hs)).2.2.1
        have hdx0 : stepDX (Wm s) (Wm (s + 1)) = 0 := by simp [stepDX, (hlayer s (by omega)).trans htr]
        rw [hdx0, hneg s hs] at hacc; simpa [sub_eq_add_neg, add_assoc] using hacc)
      intro r hr1 hrd
      have hf := hform (r - 1) (by omega)
      rw [hWm_0] at hf
      dsimp [Wm] at hf
      rw [if_pos (by omega : r - 1 < d), show r - 1 + 1 = r by omega] at hf
      rw [hf]
      ext
      · rfl
      · apply Int.ofNat.inj
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, intModFin_coe, mkFin_val, Int.natCast_emod]
        apply emod_eq_of_dvd_sub
        rcases hgk_dvd with ⟨mgk, hmgk⟩
        have hgkZ : (g : ℤ) * (k : ℤ) = (n : ℤ) * (mgk : ℤ) := by exact_mod_cast hmgk
        refine ⟨-(mgk : ℤ), ?_⟩
        have hsubZ : (((g - (r - 1)) * k : ℕ) : ℤ) = ((g : ℤ) - ((r - 1 : ℕ) : ℤ)) * (k : ℤ) := by
          rw [Nat.cast_mul]; congr 1; omega
        rw [hsubZ]
        calc (((0 : ℕ) : ℤ) + (-1) * ((r - 1 : ℕ) : ℤ) * (k : ℤ)) - ((g : ℤ) - ((r - 1 : ℕ) : ℤ)) * (k : ℤ)
            = -((g : ℤ) * (k : ℤ)) := by push_cast; ring
          _ = (n : ℤ) * (-(mgk : ℤ)) := by rw [hgkZ]; ring
  -- Step 3: Examine `I_1` (`1 + q * d`) under `ψ₃`!
  obtain ⟨σ₃, ε₃, _, _, hε₃_pm, h_in₃, h_cd₃, _, _, _, _⟩ :=
    lemma1_inner_and_spokes hd2 hg3 hodd_g hn_eq hk0 hkn hdk ha0 hag le_rfl heven hak ψ₃
  let δ := ε₃ 1
  have hδ_pm : δ = 1 ∨ δ = -1 := hε₃_pm 1
  let b₀ := coordL d d g (ψ₃ (true, mkFin hn0 1)).2
  have h_I1_qd : ∀ q : ℕ, (g : ℤ) ∣
      (coordL d d g (ψ₃ (true, mkFin hn0 (1 + q * d))).2 - (b₀ + δ * (q : ℤ) * (d : ℤ))) := by
    intro q
    induction q with
    | zero => simp [b₀]
    | succ q ih =>
      let iq := mkFin hn0 (1 + q * d)
      have hiq_mod : iq.val % d = 1 := by
        dsimp [iq, mkFin]
        rw [Nat.mod_mod_of_dvd _ hdn, Nat.add_mod, Nat.mul_mod_left, Nat.add_zero,
          Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < d)]
      have hmk_next : mkFin hn0 (iq.val + d) = mkFin hn0 (1 + (q + 1) * d) := by
        dsimp [iq]; rw [mkFin_eq_iff, Nat.mod_add_mod, show 1 + (q + 1) * d = 1 + q * d + d by ring]
      have hstep := h_cd₃ iq
      rw [hiq_mod, hmk_next] at hstep
      have hsum := dvd_add hstep ih
      refine dvd_trans hsum ⟨1, ?_⟩
      push_cast; ring
  -- Helper: adjacent inner vertices in `H_1` differ in `coordL` by `± 1 (mod g)`
  have hadj_inner_coord : ∀ p q : GPVert n, p.1 = true → q.1 = true →
      p.2.val % d = 0 → q.2.val % d = 0 → (genPetersen n k).Adj p q →
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (g : ℤ) ∣ (coordL d d g q.2 - (coordL d d g p.2 + s)) := by
    intro p q hp1 hq1 hp0 hq0 hadj
    have hb := (band_step_accounting hd2 hg3 hn_eq hdk hak le_rfl (by omega : 1 + 1 ≤ d)
      (by omega) (by omega) hadj).2
    let s := stepDY k p q
    have hs_pm : s = 1 ∨ s = -1 := by
      dsimp [s, stepDY]; rw [if_pos ⟨hp1, hq1⟩]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
    refine ⟨s, hs_pm, dvd_trans hb ⟨1, by ring⟩⟩
  -- At `q = 0`: `u_1 ~ v_1` with `ψ₃ u_1 = (true, 0)` (`coordL = 0`)
  obtain ⟨s₁, hs₁_pm, hs₁_dvd⟩ : ∃ s₁ : ℤ, (s₁ = 1 ∨ s₁ = -1) ∧ (g : ℤ) ∣ (b₀ - s₁) := by
    have hadj := ψ₃.map_rel (adj_spoke (mkFin hn0 1))
    rw [h₃_u1] at hadj
    obtain ⟨s₁, hs₁_pm, hdvd⟩ := hadj_inner_coord (true, ⟨0, hn0⟩) (ψ₃ (true, mkFin hn0 1))
      rfl (h_in₃ _).1 (by simp) (h₃_zero _) hadj
    have hc0 : coordL d d g (⟨0, hn0⟩ : Fin n) = 0 := by simp [coordL]
    rw [hc0, zero_add] at hdvd
    exact ⟨s₁, hs₁_pm, hdvd⟩
  -- At `q = g - 1`: `1 + (g - 1) * d = n - (d - 1)`!
  obtain ⟨s₂, hs₂_pm, hs₂_dvd⟩ :
      ∃ s₂ : ℤ, (s₂ = 1 ∨ s₂ = -1) ∧
        (g : ℤ) ∣ ((s₁ - δ * (d : ℤ)) - (-(((d - 2 : ℕ) : ℤ)) + s₂)) := by
    have hidx_eq : mkFin hn0 (1 + (g - 1) * d) = mkFin hn0 (n - (d - 1)) := by
      congr 1
      have : (g - 1) * d + d = n := by
        rw [hn_eq, Nat.sub_mul, Nat.one_mul, Nat.mul_comm d g,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_left d (by omega))]
      omega
    have hu_val := hW_minus (d - 1) (by omega) (by omega)
    rw [show d - 1 - 1 = d - 2 by omega] at hu_val
    have hadj := ψ₃.map_rel (adj_spoke (mkFin hn0 (1 + (g - 1) * d)))
    have hu_eq : ψ₃ (false, mkFin hn0 (1 + (g - 1) * d)) = (true, mkFin hn0 ((g - (d - 2)) * k)) := by
      rw [hidx_eq, hu_val]
    rw [hu_eq] at hadj
    obtain ⟨s₂, hs₂_pm, hdvd_adj⟩ := hadj_inner_coord
      (true, mkFin hn0 ((g - (d - 2)) * k))
      (ψ₃ (true, mkFin hn0 (1 + (g - 1) * d)))
      rfl (h_in₃ _).1
      (by dsimp [mkFin]; rw [Nat.mod_mod_of_dvd _ hdn, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp hdk, Nat.mul_zero, Nat.zero_mod])
      (h₃_zero _) hadj
    have hc_u := h_coord_tk (g - (d - 2))
    have hc_v := h_I1_qd (g - 1)
    rcases hdvd_adj with ⟨qa, hqa⟩
    dsimp only at hqa
    rcases hc_u with ⟨qu, hqu⟩
    rcases hc_v with ⟨qv, hqv⟩
    rcases hs₁_dvd with ⟨qs, hqs⟩
    refine ⟨s₂, hs₂_pm, ⟨qa + qu + 1 - qv - qs - δ * (d : ℤ), ?_⟩⟩
    have hg1Z : ((g - 1 : ℕ) : ℤ) = (g : ℤ) - 1 := by omega
    have hgd2Z : ((g - (d - 2) : ℕ) : ℤ) = (g : ℤ) - ((d - 2 : ℕ) : ℤ) := by omega
    rw [hg1Z, show δ * ((g : ℤ) - 1) * (d : ℤ) = δ * (d : ℤ) * (g : ℤ) - δ * (d : ℤ) by ring] at hqv
    rw [hgd2Z] at hqu
    rw [show (g : ℤ) * (qa + qu + 1 - qv - qs - δ * (d : ℤ)) =
      (g : ℤ) * qa + (g : ℤ) * qu + (g : ℤ) - (g : ℤ) * qv - (g : ℤ) * qs - δ * (d : ℤ) * (g : ℤ) by ring]
    linarith
  -- Split on `δ = -1` vs `δ = 1`!
  rcases hδ_pm with hδ_pos | hδ_neg
  · -- Subcase `δ = 1`
    rw [hδ_pos] at hs₂_dvd
    have hd2_cast : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
    rw [hd2_cast] at hs₂_dvd
    have hg_dvd_4 : (g : ℤ) ∣ (s₁ - s₂ - 2) := by
      refine dvd_trans hs₂_dvd ⟨1, by ring⟩
    have hs1_eq : s₁ = 1 := by
      rcases hs₁_pm with h1 | h1 <;> rcases hs₂_pm with h2 | h2
      · exfalso; rw [h1, h2] at hg_dvd_4
        have h2d : (g : ℤ) ∣ 2 := by
          have : (g : ℤ) ∣ (-2 : ℤ) := by simpa using hg_dvd_4
          exact dvd_neg.mp this
        exact not_dvd_of_pos_lt (by norm_num) (by omega) h2d
      · exact h1
      · exfalso; rw [h1, h2] at hg_dvd_4
        have h4 : (g : ℤ) ∣ 4 := by
          have : (g : ℤ) ∣ (-4 : ℤ) := by simpa using hg_dvd_4
          exact dvd_neg.mp this
        exact not_odd_dvd_four hg3 hodd_g h4
      · exfalso; rw [h1, h2] at hg_dvd_4
        have h2d : (g : ℤ) ∣ 2 := by
          have : (g : ℤ) ∣ (-2 : ℤ) := by simpa using hg_dvd_4
          exact dvd_neg.mp this
        exact not_dvd_of_pos_lt (by norm_num) (by omega) h2d
    -- So `b₀ ≡ 1 (mod g)` and `δ = 1`!
    have h_I1_pos : ∀ q : ℕ, (g : ℤ) ∣
        (coordL d d g (ψ₃ (true, mkFin hn0 (1 + q * d))).2 - (1 + (q : ℤ) * (d : ℤ))) := by
      intro q
      have h1 := h_I1_qd q
      rw [hδ_pos, one_mul] at h1
      rw [hs1_eq] at hs₁_dvd
      have hsum := dvd_add h1 hs₁_dvd
      refine dvd_trans hsum ⟨1, by ring⟩
    -- Block induction on `1 ≤ q ≤ g`:
    -- `(ψ₃ (false, mkFin hn0 (q * d))).1 = true` and `coordL ≡ q * d - 1 (mod g)`!
    have hblock_ind : ∀ q : ℕ, 1 ≤ q → q ≤ g →
        (ψ₃ (false, mkFin hn0 (q * d))).1 = true ∧
        (g : ℤ) ∣ (coordL d d g (ψ₃ (false, mkFin hn0 (q * d))).2 - ((q : ℤ) * (d : ℤ) - 1)) := by
      intro q
      induction q with
      | zero => intro h; omega
      | succ q ih =>
        intro _ hq_le
        by_cases hq0 : q = 0
        · subst hq0
          rw [Nat.zero_add, Nat.one_mul]
          have hwd := hW_plus d (by omega) le_rfl
          rw [hwd]
          refine ⟨rfl, ?_⟩
          have hc := h_coord_tk (d - 1)
          have hd1Z : ((d - 1 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) * (d : ℤ) - 1 := by omega
          rwa [hd1Z] at hc
        · obtain ⟨hu_q_true, hu_q_coord⟩ := ih (by omega) (by omega)
          let wq : ℕ → GPVert n := fun m => ψ₃ (false, mkFin hn0 (q * d + m))
          have hwq_zero : ∀ m : ℕ, (wq m).2.val % d = 0 := fun m => h₃_zero (false, mkFin hn0 (q * d + m))
          have hwq_adj : ∀ m < d, (genPetersen n k).Adj (wq m) (wq (m + 1)) := fun m _ => by
            dsimp [wq]; rw [show q * d + (m + 1) = (q * d + m) + 1 by omega]
            exact ψ₃.map_rel (adj_outer_step (by omega) (q * d + m))
          obtain ⟨hbound, _, hY_mod_g, hpar_tot, hS_par, hS_nn, hS0_layer⟩ :=
            band_walk_summary hd2 hg3 hn_eq hdk hak le_rfl (by omega : 1 + 1 ≤ d) wq
              (fun m _ => by have := hwq_zero m; omega) hwq_adj
          set Yq : ℤ := ∑ m ∈ Finset.range d, stepDY k (wq m) (wq (m + 1))
          set Sq : ℤ := ∑ m ∈ Finset.range d, stepSpoke (wq m) (wq (m + 1))
          have hX_abs_0 : (∑ m ∈ Finset.range d, |stepDX (wq m) (wq (m + 1))|) = 0 := by
            refine Finset.sum_eq_zero fun m hm => ?_
            have hm_lt := Finset.mem_range.mp hm
            have hdx := (band_step_accounting hd2 hg3 hn_eq hdk hak le_rfl (by omega : 1 + 1 ≤ d)
              (by have := hwq_zero m; omega) (by have := hwq_zero (m + 1); omega) (hwq_adj m hm_lt)).1
            rw [hwq_zero (m + 1), hwq_zero m] at hdx
            simp [← hdx]
          have hX_sum_0 : (∑ m ∈ Finset.range d, stepDX (wq m) (wq (m + 1))) = 0 := by
            refine Finset.sum_eq_zero fun m hm => ?_
            have hm_lt := Finset.mem_range.mp hm
            have hdx := (band_step_accounting hd2 hg3 hn_eq hdk hak le_rfl (by omega : 1 + 1 ≤ d)
              (by have := hwq_zero m; omega) (by have := hwq_zero (m + 1); omega) (hwq_adj m hm_lt)).1
            rw [hwq_zero (m + 1), hwq_zero m] at hdx
            linarith
          have hwq0_true : (wq 0).1 = true := hu_q_true
          have hwqd_eq : wq d = ψ₃ (false, mkFin hn0 ((q + 1) * d)) := by
            dsimp [wq]; rw [show q * d + d = (q + 1) * d by ring]
          let z1 : ℤ := if (wq d).1 then 0 else 1
          -- Lower bound `Sq ≥ z1` (since last step `d - 1 -> d` must be a spoke if `(wq d).1 = false`!)
          have hSq_ge_z1 : z1 ≤ Sq := by
            by_cases h_end : (wq d).1 = true
            · dsimp [z1]; rw [if_pos h_end]; exact hS_nn
            · have h_end_f : (wq d).1 = false := by cases h : (wq d).1; rfl; exact absurd h h_end
              dsimp [z1]; rw [if_neg h_end]
              have hmem : d - 1 ∈ Finset.range d := Finset.mem_range.mpr (by omega)
              have hle_sum : stepSpoke (wq (d - 1)) (wq (d - 1 + 1)) ≤ Sq :=
                Finset.single_le_sum (fun m hm =>
                  (step_accounting hn0 (hwq_adj m (Finset.mem_range.mp hm))).2.2.2.2) hmem
              rw [show d - 1 + 1 = d by omega] at hle_sum
              have hadj_last : (genPetersen n k).Adj (wq (d - 1)) (wq d) := by
                have := hwq_adj (d - 1) (by omega)
                rwa [show d - 1 + 1 = d by omega] at this
              have hsp_last : stepSpoke (wq (d - 1)) (wq d) = 1 := by
                by_cases hneq : (wq (d - 1)).1 = (wq d).1
                · exfalso
                  have hacc := step_accounting hn0 hadj_last
                  have hdx_last : stepDX (wq (d - 1)) (wq d) = 0 := by
                    have hdx := (band_step_accounting hd2 hg3 hn_eq hdk hak le_rfl (by omega : 1 + 1 ≤ d)
                      (by have := hwq_zero (d - 1); omega) (by have := hwq_zero d; omega) hadj_last).1
                    rw [hwq_zero d, hwq_zero (d - 1)] at hdx; linarith
                  have hsp0 : stepSpoke (wq (d - 1)) (wq d) = 0 := by
                    dsimp [stepSpoke]; rw [if_neg (not_not.mpr hneq)]
                  have hdy_last : stepDY k (wq (d - 1)) (wq d) = 0 := by
                    simp [stepDY, hneq, h_end_f]
                  have h1_sum := hacc.1
                  rw [hdx_last, hdy_last, hsp0] at h1_sum
                  norm_num at h1_sum
                · dsimp [stepSpoke]; rw [if_pos hneq]
              linarith
          have habs_Yq_le : |Yq| ≤ (d : ℤ) - z1 := by
            change (∑ m ∈ Finset.range d, |stepDX (wq m) (wq (m + 1))|) + |Yq| + Sq ≤ (d : ℤ) at hbound
            linarith
          -- Endpoint `wq d` has `coordL ≡ (q + 1) * d + η1 (mod g)` with `η1 ∈ {-1, 0, 1}`, `|η1| = 1 - z1`
          obtain ⟨η1, hη1_bound, hη1_par, hη1_coord⟩ :
              ∃ η1 : ℤ, |η1| = 1 - z1 ∧ (2 : ℤ) ∣ (η1 - (1 - z1)) ∧
                (g : ℤ) ∣ (coordL d d g (wq d).2 - (((q + 1 : ℕ) : ℤ) * (d : ℤ) + η1)) := by
            have hadj_end := ψ₃.map_rel (adj_spoke (mkFin hn0 ((q + 1) * d)))
            rw [← hwqd_eq, h₃_qd (q + 1)] at hadj_end
            have hc_v : (g : ℤ) ∣ (coordL d d g (mkFin hn0 ((q + 1) * d)) - (((q + 1 : ℕ) : ℤ) * (d : ℤ))) := by
              have h1 := h_coord_tk ((q + 1) * d)
              rw [← h_qd_eq_tk (q + 1)] at h1
              simpa [Nat.cast_mul] using h1
            rcases h_end_b : (wq d).1 with _ | _
            · -- `(wq d).1 = false`, so spoke forces `(wq d).2 = mkFin hn0 ((q + 1) * d)`!
              have hz1_eq : z1 = 1 := by dsimp [z1]; rw [h_end_b]; rfl
              have hsnd_eq : (wq d).2 = mkFin hn0 ((q + 1) * d) := by
                rcases hw : wq d with ⟨bw, jw⟩
                rw [hw] at h_end_b; dsimp at h_end_b; subst bw
                rw [hw] at hadj_end
                exact hadj_end.2
              refine ⟨0, by rw [hz1_eq]; norm_num, by rw [hz1_eq]; simp, ?_⟩
              rw [hsnd_eq, add_zero]
              exact hc_v
            · -- `(wq d).1 = true`, so inner edge gives `η1 ∈ {1, -1}`!
              have hz1_eq : z1 = 0 := by dsimp [z1]; rw [h_end_b]; rfl
              obtain ⟨η1, hη1_pm, hdvd_in⟩ := hadj_inner_coord
                (true, mkFin hn0 ((q + 1) * d)) (wq d) rfl h_end_b
                (by dsimp [mkFin]; rw [Nat.mod_mod_of_dvd _ hdn, Nat.mul_mod_left])
                (hwq_zero d) hadj_end.symm
              refine ⟨η1, ?_, ?_, ?_⟩
              · rw [hz1_eq]; rcases hη1_pm with rfl | rfl <;> norm_num
              · rw [hz1_eq]; rcases hη1_pm with rfl | rfl <;> [exact ⟨0, by norm_num⟩; exact ⟨-1, by norm_num⟩]
              · have hsum := dvd_add hdvd_in hc_v
                refine dvd_trans hsum ⟨1, by ring⟩
          -- Combine mod `g` and mod `2` for `Yq - ((d : ℤ) + 1 + η1)`
          have hYq_mod_g : (g : ℤ) ∣ (Yq - ((d : ℤ) + 1 + η1)) := by
            have hwq0_eq : wq 0 = ψ₃ (false, mkFin hn0 (q * d)) := rfl
            rw [hwq0_eq] at hY_mod_g
            rcases hη1_coord with ⟨q_e, hqe⟩
            rcases hu_q_coord with ⟨q_s, hqs⟩
            rcases hY_mod_g with ⟨q_w, hqw⟩
            refine ⟨q_e - q_s - q_w, ?_⟩
            rw [Nat.cast_add, Nat.cast_one, show ((q : ℤ) + 1) * (d : ℤ) = (q : ℤ) * (d : ℤ) + (d : ℤ) by ring] at hqe
            rw [show (g : ℤ) * (q_e - q_s - q_w) = (g : ℤ) * q_e - (g : ℤ) * q_s - (g : ℤ) * q_w by ring]
            linarith
          have hYq_mod_2 : (2 : ℤ) ∣ (Yq - ((d : ℤ) + 1 + η1)) := by
            have hp1 : (2 : ℤ) ∣ (0 + Yq + Sq - (d : ℤ)) := by
              rwa [hX_sum_0] at hpar_tot
            have hp2 : (2 : ℤ) ∣ (Sq - (z1 - 0)) := by
              rw [hwq0_true] at hS_par
              simpa [z1] using hS_par
            rcases hp1 with ⟨r1, hr1⟩
            rcases hp2 with ⟨r2, hr2⟩
            rcases hη1_par with ⟨r3, hr3⟩
            refine ⟨r1 - r2 - r3 - 1, ?_⟩
            linarith
          obtain ⟨μ, hμ⟩ := dvd_two_mul_of_odd_dvd hodd_g hYq_mod_g hYq_mod_2
          have hz1_01 : z1 = 0 ∨ z1 = 1 := by dsimp [z1]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
          have hz1_nn : 0 ≤ z1 := by rcases hz1_01 with hz | hz <;> omega
          have hg3Z : (3 : ℤ) ≤ (g : ℤ) := by omega
          have hη1_le : -(1 - z1) ≤ η1 ∧ η1 ≤ 1 - z1 := abs_le.mp (le_of_eq hη1_bound)
          have hμ_zero : μ = 0 := by
            by_contra hμ_ne
            by_cases hμ_pos : 1 ≤ μ
            · have hYq_le : Yq ≤ (d : ℤ) - z1 := (le_abs_self Yq).trans habs_Yq_le
              have hmul : 2 * (g : ℤ) ≤ 2 * (g : ℤ) * μ := by
                simpa using Int.mul_le_mul_of_nonneg_left hμ_pos (by omega : (0 : ℤ) ≤ 2 * g)
              linarith
            · have hμ_neg : μ ≤ -1 := by omega
              have hYq_ge : -((d : ℤ) - z1) ≤ Yq := neg_le_of_abs_le habs_Yq_le
              have hYq_eq_neg_d : Yq = -(d : ℤ) ∧ Sq = 0 := by
                have h2g : 2 * ((d : ℤ) + 1) ≤ 2 * (g : ℤ) := by omega
                have hmul1 : 2 * (g : ℤ) * μ ≤ -(2 * (g : ℤ)) := by
                  have hm := Int.mul_le_mul_of_nonneg_left hμ_neg (by omega : (0 : ℤ) ≤ 2 * g)
                  rwa [show 2 * (g : ℤ) * (-1) = -(2 * (g : ℤ)) by ring] at hm
                have hS_bound : |Yq| + Sq ≤ (d : ℤ) := by
                  change (∑ m ∈ Finset.range d, |stepDX (wq m) (wq (m + 1))|) + |Yq| + Sq ≤ (d : ℤ) at hbound
                  linarith
                have habs_ge : -Yq ≤ |Yq| := neg_le_abs Yq
                constructor <;> linarith
              rcases hYq_eq_neg_d with ⟨hYq_nd, hSq_0⟩
              have hall_true : ∀ m ≤ d, (wq m).1 = true := fun m hm =>
                (hS0_layer hSq_0 m hm).trans hwq0_true
              have hdy_pm : ∀ m < d, stepDY k (wq m) (wq (m + 1)) = 1 ∨ stepDY k (wq m) (wq (m + 1)) = -1 := by
                intro m hm
                dsimp [stepDY]
                rw [if_pos ⟨hall_true m (by omega), hall_true (m + 1) (by omega)⟩]
                split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
              have hconst := pm_one_sum_eq_length' (by omega : 1 ≤ d)
                (fun m => stepDY k (wq m) (wq (m + 1))) hdy_pm (by change (d : ℤ) ≤ |Yq|; rw [hYq_nd, abs_neg, abs_of_nonneg (by omega)])
              have hdy_0_neg : stepDY k (wq 0) (wq 1) = -1 := by
                rcases hconst with hall_pos | hall_neg
                · exfalso
                  have hsum_pos : Yq = (d : ℤ) := by
                    change (∑ m ∈ Finset.range d, stepDY k (wq m) (wq (m + 1))) = (d : ℤ)
                    rw [Finset.sum_congr rfl (fun m hm => hall_pos m (Finset.mem_range.mp hm)),
                      Finset.sum_const, Finset.card_range, nsmul_one]
                  omega
                · exact hall_neg 0 (by omega)
              -- First step `wq 0 -> wq 1` has `coordL (wq 1).2 ≡ q * d - 2 (mod g)`!
              have hc_step0 : (g : ℤ) ∣ (coordL d d g (wq 1).2 - coordL d d g (wq 0).2 - stepDY k (wq 0) (wq 1)) :=
                (band_step_accounting hd2 hg3 hn_eq hdk hak le_rfl (by omega : 1 + 1 ≤ d)
                  (by have := hwq_zero 0; omega) (by have := hwq_zero (0 + 1); omega) (hwq_adj 0 (by omega))).2
              rw [hdy_0_neg] at hc_step0
              -- Yet `wq 1 = ψ₃ (false, mkFin hn0 (1 + q * d))` is adjacent to `ψ₃ (true, mkFin hn0 (1 + q * d))`!
              have hwq1_eq : wq 1 = ψ₃ (false, mkFin hn0 (1 + q * d)) := by
                dsimp [wq]; rw [Nat.add_comm]
              have hadj_1 := ψ₃.map_rel (adj_spoke (mkFin hn0 (1 + q * d)))
              rw [← hwq1_eq] at hadj_1
              obtain ⟨s_step, hs_step_pm, hc_spoke1⟩ := hadj_inner_coord
                (wq 1) (ψ₃ (true, mkFin hn0 (1 + q * d)))
                (hall_true 1 (by omega)) (h_in₃ _).1 (hwq_zero 1) (h₃_zero _) hadj_1
              have hc_v1 := h_I1_pos q
              have hwq0_eq : wq 0 = ψ₃ (false, mkFin hn0 (q * d)) := rfl
              rw [hwq0_eq] at hc_step0
              have hg_dvd_3 : (g : ℤ) ∣ (3 - s_step) := by
                rcases hc_v1 with ⟨k1, hk1⟩
                rcases hc_spoke1 with ⟨k2, hk2⟩
                rcases hc_step0 with ⟨k3, hk3⟩
                rcases hu_q_coord with ⟨k4, hk4⟩
                refine ⟨-k1 + k2 + k3 + k4, ?_⟩
                rw [show (g : ℤ) * (-k1 + k2 + k3 + k4) =
                  -(g : ℤ) * k1 + (g : ℤ) * k2 + (g : ℤ) * k3 + (g : ℤ) * k4 by ring]
                linarith
              rcases hs_step_pm with rfl | rfl
              · have hg_dvd_2 : (g : ℤ) ∣ 2 := by simpa using hg_dvd_3
                exact not_dvd_of_pos_lt (by norm_num) (by omega) hg_dvd_2
              · have hg_dvd_4' : (g : ℤ) ∣ 4 := by simpa using hg_dvd_3
                exact not_odd_dvd_four hg3 hodd_g hg_dvd_4'
          -- From `μ = 0`, `Yq = d + 1 + η1 ≤ d - z1`, forcing `z1 = 0` and `η1 = -1`!
          rw [hμ_zero, mul_zero] at hμ
          have hYq_le : Yq ≤ (d : ℤ) - z1 := (le_abs_self Yq).trans habs_Yq_le
          have hz1_zero : z1 = 0 := by
            rcases hz1_01 with hz0 | hz1_one
            · exact hz0
            · exfalso; rw [hz1_one] at hη1_le hYq_le; linarith
          have hη1_neg1 : η1 = -1 := by
            rw [hz1_zero] at hη1_bound hYq_le
            have hpm : η1 = 1 ∨ η1 = -1 := abs_eq (by norm_num) |>.mp hη1_bound
            rcases hpm with hp | hn_m
            · exfalso; linarith
            · exact hn_m
          have hwqd_true : (wq d).1 = true := by
            dsimp [z1] at hz1_zero
            cases h : (wq d).1
            · rw [h] at hz1_zero; norm_num at hz1_zero
            · rfl
          rw [hwqd_eq] at hwqd_true hη1_coord
          rw [hη1_neg1] at hη1_coord
          exact ⟨hwqd_true, dvd_trans hη1_coord ⟨1, by ring⟩⟩
    -- Apply `hblock_ind` at `q = g`: `g * d = n ≡ 0 (mod n)`!
    obtain ⟨hug_true, _⟩ := hblock_ind g (by omega) le_rfl
    have hgd_zero : mkFin hn0 (g * d) = ⟨0, hn0⟩ := by
      ext; dsimp [mkFin]; rw [Nat.mul_comm, ← hn_eq, Nat.mod_self]
    rw [hgd_zero, h₃_u0] at hug_true
    exact Bool.noConfusion hug_true
  · -- Subcase `δ = -1`
    rw [hδ_neg] at hs₂_dvd
    have hd2_cast : ((d - 2 : ℕ) : ℤ) = (d : ℤ) - 2 := by omega
    rw [hd2_cast] at hs₂_dvd
    let E : ℤ := 2 * (d : ℤ) - 2 + s₁ - s₂
    have hg_dvd_E : (g : ℤ) ∣ E := by
      refine dvd_trans hs₂_dvd ⟨1, ?_⟩
      dsimp [E]; ring
    have h2_dvd_E : (2 : ℤ) ∣ E := by
      dsimp [E]
      rcases hs₁_pm with rfl | rfl <;> rcases hs₂_pm with rfl | rfl
      · exact ⟨(d : ℤ) - 1, by ring⟩
      · exact ⟨(d : ℤ), by ring⟩
      · exact ⟨(d : ℤ) - 2, by ring⟩
      · exact ⟨(d : ℤ) - 1, by ring⟩
    obtain ⟨mE, hmE⟩ := dvd_two_mul_of_odd_dvd hodd_g hg_dvd_E h2_dvd_E
    have hs_bounds : -2 ≤ s₁ - s₂ ∧ s₁ - s₂ ≤ 2 := by
      rcases hs₁_pm with rfl | rfl <;> rcases hs₂_pm with rfl | rfl <;> constructor <;> norm_num
    have hmE_zero : mE = 0 := by
      have hE_nn : 0 ≤ E := by dsimp [E]; omega
      have hE_lt : E < 2 * (g : ℤ) := by dsimp [E]; omega
      by_cases hm_pos : 1 ≤ mE
      · exfalso
        have hle := Int.mul_le_mul_of_nonneg_left hm_pos (by omega : (0 : ℤ) ≤ 2 * g)
        linarith
      · by_cases hm_neg : mE ≤ -1
        · exfalso
          have hle := Int.mul_le_mul_of_nonneg_left hm_neg (by omega : (0 : ℤ) ≤ 2 * g)
          linarith
        · omega
    have hE_zero : E = 0 := by rw [hmE, hmE_zero, mul_zero]
    have hd_eq_2 : d = 2 := by dsimp [E] at hE_zero; omega
    have hs1_neg1 : s₁ = -1 := by dsimp [E] at hE_zero; omega
    -- Deduce `g = 3` from vertex `3` (`1 + 1 * 2 = 3`)!
    have hc_v3 : (g : ℤ) ∣ (coordL d d g (ψ₃ (true, mkFin hn0 3)).2 - (-3)) := by
      have h1 := h_I1_qd 1
      have hmk3 : mkFin hn0 (1 + 1 * d) = mkFin hn0 3 := by rw [hd_eq_2]
      rw [hmk3, hδ_neg] at h1
      rcases h1 with ⟨q1, hq1⟩
      rcases hs₁_dvd with ⟨q2, hq2⟩
      refine ⟨q1 + q2, ?_⟩
      have hdZ : (d : ℤ) = 2 := by exact_mod_cast hd_eq_2
      rw [hdZ] at hq1
      rw [hs1_neg1] at hq2
      push_cast at hq1
      rw [show (g : ℤ) * (q1 + q2) = (g : ℤ) * q1 + (g : ℤ) * q2 by ring]
      linarith
    have hu2_val : ψ₃ (false, mkFin hn0 2) = (true, mkFin hn0 k) := by
      have h := hW_plus 2 (by omega) (by omega)
      simpa using h
    have hc_u2 : (g : ℤ) ∣ (coordL d d g (mkFin hn0 k) - 1) := by
      simpa using h_coord_tk 1
    -- Inspect `p₃ = ψ₃ (false, mkFin hn0 3)`: adjacent to `ψ₃ u_2 = (true, mkFin hn0 k)` and `ψ₃ v_3`
    have hadj_23 : (genPetersen n k).Adj (true, mkFin hn0 k) (ψ₃ (false, mkFin hn0 3)) := by
      rw [← hu2_val]
      exact ψ₃.map_rel (adj_outer_step (by omega) 2)
    have hadj_sp3 : (genPetersen n k).Adj (ψ₃ (false, mkFin hn0 3)) (ψ₃ (true, mkFin hn0 3)) :=
      ψ₃.map_rel (adj_spoke (mkFin hn0 3))
    have hg_eq_3 : g = 3 := by
      rcases hp3_b : (ψ₃ (false, mkFin hn0 3)).1 with _ | _
      · exfalso
        rcases hp3_eq : ψ₃ (false, mkFin hn0 3) with ⟨bp3, jp3⟩
        rw [hp3_eq] at hp3_b; dsimp at hp3_b; subst bp3
        rw [hp3_eq] at hadj_23 hadj_sp3
        have hjp3 : mkFin hn0 k = jp3 := hadj_23.2
        rcases hv3_eq : ψ₃ (true, mkFin hn0 3) with ⟨bv3, jv3⟩
        have hbv3 : bv3 = true := by have := (h_in₃ (mkFin hn0 3)).1; rwa [hv3_eq] at this
        subst bv3
        rw [hv3_eq] at hadj_sp3 hc_v3
        dsimp only at hc_v3
        have hjv3 : jp3 = jv3 := hadj_sp3.2
        rw [hjp3, hjv3] at hc_u2
        have hg_dvd_4 : (g : ℤ) ∣ 4 := by
          rcases hc_u2 with ⟨q1, hq1⟩
          rcases hc_v3 with ⟨q2, hq2⟩
          refine ⟨q2 - q1, ?_⟩
          rw [show (g : ℤ) * (q2 - q1) = (g : ℤ) * q2 - (g : ℤ) * q1 by ring]
          linarith
        exact not_odd_dvd_four hg3 hodd_g hg_dvd_4
      · obtain ⟨u_st, hu_pm, hc_23⟩ := hadj_inner_coord
          (true, mkFin hn0 k) (ψ₃ (false, mkFin hn0 3)) rfl hp3_b
          (by dsimp [mkFin]; rw [Nat.mod_mod_of_dvd _ hdn, Nat.dvd_iff_mod_eq_zero.mp hdk])
          (h₃_zero _) hadj_23
        obtain ⟨v_st, hv_pm, hc_33⟩ := hadj_inner_coord
          (ψ₃ (false, mkFin hn0 3)) (ψ₃ (true, mkFin hn0 3)) hp3_b (h_in₃ _).1
          (h₃_zero _) (h₃_zero _) hadj_sp3
        let Z := 4 + u_st + v_st
        have hg_dvd_Z : (g : ℤ) ∣ Z := by
          rcases hc_u2 with ⟨q1, hq1⟩
          rcases hc_23 with ⟨q2, hq2⟩
          rcases hc_33 with ⟨q3, hq3⟩
          rcases hc_v3 with ⟨q4, hq4⟩
          refine ⟨-q1 - q2 - q3 + q4, ?_⟩
          dsimp [Z]
          rw [show (g : ℤ) * (-q1 - q2 - q3 + q4) =
            -(g : ℤ) * q1 - (g : ℤ) * q2 - (g : ℤ) * q3 + (g : ℤ) * q4 by ring]
          linarith
        have h2_dvd_Z : (2 : ℤ) ∣ Z := by
          dsimp [Z]
          rcases hu_pm with rfl | rfl <;> rcases hv_pm with rfl | rfl
          · exact ⟨3, by norm_num⟩
          · exact ⟨2, by norm_num⟩
          · exact ⟨2, by norm_num⟩
          · exact ⟨1, by norm_num⟩
        have hZ_bounds : 2 ≤ Z ∧ Z ≤ 6 := by
          dsimp [Z]
          rcases hu_pm with rfl | rfl <;> rcases hv_pm with rfl | rfl <;> constructor <;> norm_num
        obtain ⟨mZ, hmZ⟩ := dvd_two_mul_of_odd_dvd hodd_g hg_dvd_Z h2_dvd_Z
        have hmZ_pos : 1 ≤ mZ := by
          by_contra hm_le
          have hle0 : mZ ≤ 0 := by omega
          have hmul := Int.mul_le_mul_of_nonneg_left hle0 (by omega : (0 : ℤ) ≤ 2 * g)
          linarith
        have hmul_pos := Int.mul_le_mul_of_nonneg_left hmZ_pos (by omega : (0 : ℤ) ≤ 2 * g)
        omega
    -- Endgame: `d = 2, g = 3`, so `n = 6` and `k = 4`!
    have hn_eq_6 : n = 6 := by rw [hn_eq, hd_eq_2, hg_eq_3]
    have hk_eq_4 : k = 4 := by
      rcases hdk with ⟨qk, hqk⟩
      rw [hd_eq_2] at hqk hak
      rw [hn_eq_6] at hak hkn
      omega
    subst hd_eq_2; subst hg_eq_3; subst hn_eq_6; subst hk_eq_4
    -- In `G(6, 4)`: `ψ₃ u_2 = (true, 4)` and `ψ₃ u_4 = (true, 2)`!
    have hu4_val : ψ₃ (false, mkFin hn0 4) = (true, mkFin hn0 8) := by
      have h := hW_minus 2 (by decide) (by decide)
      simpa using h
    have hadj_34 : (genPetersen 6 4).Adj (ψ₃ (false, mkFin hn0 3)) (true, mkFin hn0 8) := by
      rw [← hu4_val]
      exact ψ₃.map_rel (adj_outer_step (by decide) 3)
    -- Show `ψ₃ (false, mkFin hn0 3) = (true, ⟨0, hn0⟩)`!
    have hp3_zero : ψ₃ (false, mkFin hn0 3) = (true, ⟨0, hn0⟩) := by
      have hp3_mod := h₃_zero (false, mkFin hn0 3)
      rcases hp3 : ψ₃ (false, mkFin hn0 3) with ⟨bp3, jp3⟩
      rw [hp3] at hadj_23 hadj_34 hp3_mod
      dsimp at hp3_mod
      cases bp3
      · exfalso
        have h1 : (mkFin hn0 4).val = jp3.val := congrArg Fin.val hadj_23.2
        have h2 : jp3.val = (mkFin hn0 8).val := congrArg Fin.val hadj_34.2
        dsimp [mkFin] at h1 h2; omega
      · have hne4 : jp3.val ≠ 4 := fun h => hadj_23.ne (Prod.ext rfl (Fin.ext h.symm))
        have hne2 : jp3.val ≠ 2 := fun h => hadj_34.ne (Prod.ext rfl (Fin.ext h))
        have hlt6 := jp3.isLt
        ext; rfl; dsimp; omega
    -- Now `ψ₃ u_1 = ψ₃ u_3 = ψ₃ u_5 = (true, 0)`, so `ψ₃ v_1, ψ₃ v_3, ψ₃ v_5` are pairwise adjacent
    -- inner vertices in `I_0 \ {(true, 0)} = {(true, 2), (true, 4)}` — pigeonhole contradiction!
    have hu5_zero : ψ₃ (false, mkFin hn0 5) = (true, ⟨0, hn0⟩) := by
      simpa using h₃_un1
    let q1 := ψ₃ (true, mkFin hn0 1)
    let q3 := ψ₃ (true, mkFin hn0 3)
    let q5 := ψ₃ (true, mkFin hn0 5)
    have hq_24 : ∀ i : Fin 6, ψ₃ (false, i) = (true, ⟨0, hn0⟩) →
        (ψ₃ (true, i)).2.val = 2 ∨ (ψ₃ (true, i)).2.val = 4 := by
      intro i hui
      have hadj_sp := ψ₃.map_rel (adj_spoke (k := 4) i)
      rw [hui] at hadj_sp
      have hb_tr := (h_in₃ i).1
      have hmod0 := h₃_zero (true, i)
      have hne0 : (ψ₃ (true, i)).2.val ≠ 0 := fun h0 =>
        hadj_sp.ne (Prod.ext hb_tr.symm (Fin.ext h0.symm))
      have hlt6 := (ψ₃ (true, i)).2.isLt
      omega
    have h1_24 := hq_24 (mkFin hn0 1) h₃_u1
    have h3_24 := hq_24 (mkFin hn0 3) hp3_zero
    have h5_24 := hq_24 (mkFin hn0 5) hu5_zero
    have hne15 : q1.2.val ≠ q5.2.val := by
      have hadj : (genPetersen 6 4).Adj (true, mkFin hn0 1) (true, mkFin hn0 5) :=
        adj_inner_step (by decide) (by decide) 1
      intro heq
      exact (ψ₃.map_rel hadj).ne (Prod.ext ((h_in₃ _).1.trans (h_in₃ _).1.symm) (Fin.ext heq))
    have hne53 : q5.2.val ≠ q3.2.val := by
      have hadj : (genPetersen 6 4).Adj (true, mkFin hn0 5) (true, mkFin hn0 3) :=
        adj_inner_step (by decide) (by decide) 5
      intro heq
      exact (ψ₃.map_rel hadj).ne (Prod.ext ((h_in₃ _).1.trans (h_in₃ _).1.symm) (Fin.ext heq))
    have hne31 : q3.2.val ≠ q1.2.val := by
      have hadj : (genPetersen 6 4).Adj (true, mkFin hn0 3) (true, mkFin hn0 1) :=
        adj_inner_step (by decide) (by decide) 3
      intro heq
      exact (ψ₃.map_rel hadj).ne (Prod.ext ((h_in₃ _).1.trans (h_in₃ _).1.symm) (Fin.ext heq))
    dsimp [q1, q3, q5] at hne15 hne53 hne31
    omega

/-- **Main Theorem (`d ≥ 2`, Normalized Parameters):**
Every endomorphism image of a normalized non-core `G(n, k)` (`d ≥ 2`) is a retract. -/
theorem isRetract_normalized_noncore {n k d g a : ℕ}
    (hd2 : 2 ≤ d) (hg3 : 3 ≤ g) (hodd_g : Odd g) (hn_eq : n = d * g)
    (hk0 : 0 < k) (hkn : k < n) (hdk : d ∣ k)
    (ha0 : 0 < a) (hag : a < g) (had : a ≤ d) (heven : Even (a + d))
    (hak : (a * k) % n = d % n)
    (φ : genPetersen n k →g genPetersen n k) :
    IsRetract (genPetersen n k) (Set.range φ) := by
  classical
  have hn0 : 0 < n := by omega
  have hdn : d ∣ n := ⟨g, hn_eq⟩
  have hd_lt_n : d < n := by
    rw [hn_eq]
    calc d = d * 1 := (Nat.mul_one d).symm
      _ < d * 3 := Nat.mul_lt_mul_of_pos_left (by decide) (by omega)
      _ ≤ d * g := Nat.mul_le_mul_left d hg3
  obtain ⟨σ, _, hσ_lt, hσ_mod, _, h_inner, _, h_surj_in, h_u_mod, h_u_false, _⟩ :=
    lemma1_inner_and_spokes hd2 hg3 hodd_g hn_eq hk0 hkn hdk ha0 hag had heven hak φ
  obtain ⟨hσ_step, h_act_false⟩ := outer_step_sigma hd2 hdn hdk hn0 φ σ hσ_lt hσ_mod h_u_mod
  let f_σ : Fin d → Fin d := fun r => ⟨σ r.val, hσ_lt r.val⟩
  let R : Finset (Fin d) := Finset.univ.image f_σ
  let t : ℕ := R.card
  have hR_nonempty : R.Nonempty := ⟨f_σ ⟨0, by omega⟩, Finset.mem_image_of_mem f_σ (Finset.mem_univ _)⟩
  have ht1 : 1 ≤ t := Finset.Nonempty.card_pos hR_nonempty
  have ht_le_d : t ≤ d := by
    calc R.card ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ R
      _ = d := Fintype.card_fin d
  by_cases htd_eq : t = d
  · -- Case `t = d`: `f_σ` is surjective -> injective -> every step is active -> `Set.range φ = Set.univ`!
    have hR_univ : R = Finset.univ :=
      Finset.eq_univ_of_card R (by rw [Fintype.card_fin]; exact htd_eq)
    have hf_surj : Function.Surjective f_σ := by
      intro y
      have hy : y ∈ R := by rw [hR_univ]; exact Finset.mem_univ y
      exact Finset.mem_image.mp hy |>.imp fun x hx => hx.2
    have hf_inj : Function.Injective f_σ := Finite.injective_iff_surjective.mpr hf_surj
    have hact_all : ∀ r < d, σ (r + 1) ≠ σ r := by
      intro r hr heq
      have hfin_eq : f_σ ⟨(r + 1) % d, Nat.mod_lt _ (by omega)⟩ = f_σ ⟨r, hr⟩ := by
        ext; dsimp [f_σ]; rw [hσ_mod]; exact heq
      have hidx := congrArg Fin.val (hf_inj hfin_eq)
      dsimp at hidx
      by_cases hlt : r + 1 < d
      · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
      · rw [show r + 1 = d by omega, Nat.mod_self] at hidx; omega
    have huniv : Set.range φ = Set.univ := by
      ext ⟨b, j⟩
      simp only [Set.mem_univ, iff_true]
      obtain ⟨r_fin, hr_fin⟩ := hf_surj ⟨j.val % d, Nat.mod_lt _ (by omega)⟩
      have hσ_eq : σ r_fin.val = j.val % d := congrArg Fin.val hr_fin
      obtain ⟨i, hi_mod, hφ_in⟩ := h_surj_in r_fin.val r_fin.isLt j hσ_eq.symm
      cases b
      · refine ⟨(false, i), ?_⟩
        have huf := (h_act_false i (by rw [hi_mod]; exact hact_all r_fin.val r_fin.isLt)).1
        rw [h_u_false i huf, hφ_in]
      · exact ⟨(true, i), hφ_in⟩
    rw [huniv]
    exact isRetract_univ _
  · -- Case `1 ≤ t ≤ d - 1`: Find cyclic interval start `s₀ < d` with `s₀ ∈ R` and `(s₀ + d - 1) % d ∉ R`!
    have htd : t + 1 ≤ d := by omega
    obtain ⟨u₀, hu₀_not⟩ : ∃ u₀ : Fin d, u₀ ∉ R := by
      by_contra hall
      have hsub : (Finset.univ : Finset (Fin d)) ⊆ R := fun x _ => by
        by_contra hx; exact hall ⟨x, hx⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    rcases hR_nonempty with ⟨v₀, hv₀_in⟩
    have hex_hit : ∃ m : ℕ, (⟨(u₀.val + m) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) ∈ R := by
      refine ⟨(v₀.val + d - u₀.val) % d, ?_⟩
      have hmod : (u₀.val + (v₀.val + d - u₀.val) % d) % d = v₀.val := by
        have := u₀.isLt; have := v₀.isLt
        calc (u₀.val + (v₀.val + d - u₀.val) % d) % d
            = (u₀.val + (v₀.val + d - u₀.val)) % d := Nat.add_mod_mod _ _ _
          _ = (v₀.val + d) % d := congrArg (· % d) (by omega)
          _ = v₀.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt v₀.isLt]
      convert hv₀_in using 1
      ext; exact hmod
    let m₁ := Nat.find hex_hit
    have hm₁_spec : (⟨(u₀.val + m₁) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) ∈ R := Nat.find_spec hex_hit
    have hm₁_pos : 1 ≤ m₁ := by
      by_contra hm0
      have h0 : m₁ = 0 := by omega
      rw [h0] at hm₁_spec
      have heq : (⟨(u₀.val + 0) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = u₀ := by
        ext; simp [Nat.mod_eq_of_lt u₀.isLt]
      rw [heq] at hm₁_spec
      exact hu₀_not hm₁_spec
    let s₀ := (u₀.val + m₁) % d
    have hs₀_lt : s₀ < d := Nat.mod_lt _ (by omega)
    have hs₀_in : (⟨s₀, hs₀_lt⟩ : Fin d) ∈ R := hm₁_spec
    have hs₀_prev_not : (⟨(s₀ + d - 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) ∉ R := by
      have hprev_eq : (s₀ + d - 1) % d = (u₀.val + (m₁ - 1)) % d := by
        dsimp [s₀]
        have hlt_mod : (u₀.val + m₁) % d < d := Nat.mod_lt _ (by omega)
        have hdiv := Nat.div_add_mod (u₀.val + m₁) d
        have hrew : (u₀.val + m₁) % d + d - 1 + d * ((u₀.val + m₁) / d) = (u₀.val + (m₁ - 1)) + d := by
          omega
        calc ((u₀.val + m₁) % d + d - 1) % d
            = (((u₀.val + m₁) % d + d - 1) + d * ((u₀.val + m₁) / d)) % d := (Nat.add_mul_mod_self_left _ _ _).symm
          _ = ((u₀.val + (m₁ - 1)) + d) % d := congrArg (· % d) hrew
          _ = (u₀.val + (m₁ - 1)) % d := Nat.add_mod_right _ _
      rw [show (⟨(s₀ + d - 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) =
          ⟨(u₀.val + (m₁ - 1)) % d, Nat.mod_lt _ (by omega)⟩ by ext; exact hprev_eq]
      exact Nat.find_min hex_hit (by omega)
    -- Shifted coordinate `pos x = (x + d - s₀) % d` maps `R` bijectively onto `Finset.range t`!
    let pos : ℕ → ℕ := fun x => (x % d + d - s₀) % d
    have hpos_s₀ : pos s₀ = 0 := by
      dsimp [pos]; rw [Nat.mod_eq_of_lt hs₀_lt, show s₀ + d - s₀ = d by omega, Nat.mod_self]
    have hpos_not_last : ∀ r, pos (σ r) ≠ d - 1 := by
      intro r heq
      apply hs₀_prev_not
      have hmem : f_σ ⟨r % d, Nat.mod_lt _ (by omega)⟩ ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      convert hmem using 1
      ext
      dsimp [f_σ]
      rw [hσ_mod]
      dsimp [pos] at heq
      rw [Nat.mod_eq_of_lt (hσ_lt r)] at heq
      by_cases hge : s₀ ≤ σ r
      · have hlt2 : σ r + d - s₀ = (σ r - s₀) + d := by omega
        rw [hlt2, Nat.add_mod_right, Nat.mod_eq_of_lt (by have := hσ_lt r; omega)] at heq
        have hsr : σ r = s₀ + d - 1 := by omega
        rw [← hsr, Nat.mod_eq_of_lt (hσ_lt r)]
      · have hlt2 : σ r + d - s₀ < d := by omega
        rw [Nat.mod_eq_of_lt hlt2] at heq
        have hsr : σ r + d = s₀ + d - 1 := by omega
        rw [show s₀ + d - 1 = σ r + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (hσ_lt r)]
    have hpos_step : ∀ r, pos (σ (r + 1)) ≤ pos (σ r) + 1 := by
      intro r
      have hne_last := hpos_not_last r
      have hlt_pos : pos (σ r) < d := Nat.mod_lt _ (by omega)
      rcases hσ_step r with hsame | hplus | hminus
      · rw [hsame]; omega
      · have hp1 : pos (σ (r + 1)) = pos (σ r) + 1 := by
          dsimp [pos]
          rw [Nat.mod_eq_of_lt (hσ_lt (r + 1)), ← hplus,
            Nat.mod_eq_of_lt (hσ_lt r)]
          have hrew : ((σ r + 1) % d + d - s₀) % d = ((σ r + d - s₀) % d + 1) % d := by
            calc ((σ r + 1) % d + d - s₀) % d
                = ((σ r + 1) % d + (d - s₀)) % d := congrArg (· % d) (by omega)
              _ = (σ r + 1 + (d - s₀)) % d := Nat.mod_add_mod _ _ _
              _ = ((σ r + d - s₀) + 1) % d := congrArg (· % d) (by omega)
              _ = ((σ r + d - s₀) % d + 1) % d := (Nat.mod_add_mod _ _ _).symm
          rw [hrew, Nat.mod_eq_of_lt (by dsimp [pos] at hne_last hlt_pos; rw [Nat.mod_eq_of_lt (hσ_lt r)] at hne_last hlt_pos; omega)]
        omega
      · have hm1 : pos (σ r) = pos (σ (r + 1)) + 1 := by
          have hne_last1 := hpos_not_last (r + 1)
          have hlt_pos1 : pos (σ (r + 1)) < d := Nat.mod_lt _ (by omega)
          dsimp [pos]
          rw [Nat.mod_eq_of_lt (hσ_lt r), ← hminus,
            Nat.mod_eq_of_lt (hσ_lt (r + 1))]
          have hrew : ((σ (r + 1) + 1) % d + d - s₀) % d = ((σ (r + 1) + d - s₀) % d + 1) % d := by
            calc ((σ (r + 1) + 1) % d + d - s₀) % d
                = ((σ (r + 1) + 1) % d + (d - s₀)) % d := congrArg (· % d) (by omega)
              _ = (σ (r + 1) + 1 + (d - s₀)) % d := Nat.mod_add_mod _ _ _
              _ = ((σ (r + 1) + d - s₀) + 1) % d := congrArg (· % d) (by omega)
              _ = ((σ (r + 1) + d - s₀) % d + 1) % d := (Nat.mod_add_mod _ _ _).symm
          rw [hrew, Nat.mod_eq_of_lt (by dsimp [pos] at hne_last1 hlt_pos1; rw [Nat.mod_eq_of_lt (hσ_lt (r + 1))] at hne_last1 hlt_pos1; omega)]
        omega
    -- Show `P = R.image (fun x => pos x.val)` equals `Finset.range t`!
    let posFin : Fin d → ℕ := fun x => pos x.val
    have hposFin_inj : Function.Injective posFin := by
      intro x y hxy
      dsimp [posFin, pos] at hxy
      rw [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at hxy
      apply Fin.ext
      have hx_rec : ((x.val + d - s₀) % d + s₀) % d = x.val := by
        calc ((x.val + d - s₀) % d + s₀) % d = (x.val + d - s₀ + s₀) % d := Nat.mod_add_mod _ _ _
          _ = (x.val + d) % d := congrArg (· % d) (by omega)
          _ = x.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
      have hy_rec : ((y.val + d - s₀) % d + s₀) % d = y.val := by
        calc ((y.val + d - s₀) % d + s₀) % d = (y.val + d - s₀ + s₀) % d := Nat.mod_add_mod _ _ _
          _ = (y.val + d) % d := congrArg (· % d) (by omega)
          _ = y.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
      rw [← hx_rec, ← hy_rec, hxy]
    let P : Finset ℕ := R.image posFin
    have hP_card : P.card = t := Finset.card_image_of_injective R hposFin_inj
    obtain ⟨r_zero_fin, _, hr_zero_eq⟩ := Finset.mem_image.mp hs₀_in
    have hr_zero_σ : σ r_zero_fin.val = s₀ := congrArg Fin.val hr_zero_eq
    have hP_sub : P ⊆ Finset.range t := by
      intro y hy
      rw [Finset.mem_range]
      by_contra hy_ge
      obtain ⟨x_fin, hx_in_R, hx_pos⟩ := Finset.mem_image.mp hy
      obtain ⟨r_y_fin, _, hr_y_eq⟩ := Finset.mem_image.mp hx_in_R
      have hr_y_pos : pos (σ r_y_fin.val) = y := by
        have : σ r_y_fin.val = x_fin.val := congrArg Fin.val hr_y_eq
        rw [this]; exact hx_pos
      let K := (r_y_fin.val + d - r_zero_fin.val) % d
      let f_ivt : ℕ → ℕ := fun q => pos (σ (r_zero_fin.val + q))
      have hf0 : f_ivt 0 = 0 := by dsimp [f_ivt]; rw [hr_zero_σ, hpos_s₀]
      have hfK : f_ivt K = y := by
        dsimp [f_ivt]
        have hmod : (r_zero_fin.val + K) % d = r_y_fin.val := by
          have := r_zero_fin.isLt; have := r_y_fin.isLt
          calc (r_zero_fin.val + K) % d
              = (r_zero_fin.val + (r_y_fin.val + d - r_zero_fin.val)) % d := Nat.add_mod_mod _ _ _
            _ = (r_y_fin.val + d) % d := congrArg (· % d) (by omega)
            _ = r_y_fin.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt r_y_fin.isLt]
        rw [← hσ_mod (r_zero_fin.val + K), hmod, hr_y_pos]
      have hsub_t1 : Finset.range (t + 1) ⊆ P := by
        intro m hm
        have hm_le : m ≤ f_ivt K := by rw [hfK]; have := Finset.mem_range.mp hm; omega
        obtain ⟨q, _, hfq⟩ := nat_step_ivt f_ivt hf0 (fun q => by
          dsimp [f_ivt]; rw [show r_zero_fin.val + (q + 1) = (r_zero_fin.val + q) + 1 by omega]
          exact hpos_step _) hm_le
        rw [← hfq]
        refine Finset.mem_image.mpr ⟨f_σ ⟨(r_zero_fin.val + q) % d, Nat.mod_lt _ (by omega)⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
        dsimp [posFin, f_σ, f_ivt]
        rw [hσ_mod]
      have hcard_le := Finset.card_le_card hsub_t1
      rw [Finset.card_range, hP_card] at hcard_le
      omega
    have hP_eq : P = Finset.range t :=
      Finset.eq_of_subset_of_card_le hP_sub (by rw [Finset.card_range, hP_card])
    -- Conjugate `φ` by `e = rotEquiv hn0 s₀`!
    let e := rotEquiv (k := k) hn0 s₀
    let ψ : genPetersen n k →g genPetersen n k := (e.symm.toHom.comp φ).comp e.toHom
    have hrange_rot : Set.range φ = e '' (Set.range ψ) := by
      ext y
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨ψ (e.symm x), ⟨e.symm x, rfl⟩, ?_⟩
        change e (e.symm (φ (e (e.symm x)))) = φ x
        rw [e.apply_symm_apply, e.apply_symm_apply]
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        refine ⟨e x, ?_⟩
        change φ (e x) = e (e.symm (φ (e x)))
        rw [e.apply_symm_apply]
    have he_symm_mod : ∀ y : GPVert n, ((e.symm y).2.val) % d = pos (y.2.val % d) := by
      intro y
      change ((y.2.val + (n - s₀ % n)) % n) % d = (y.2.val % d % d + d - s₀) % d
      rw [Nat.mod_eq_of_lt (by omega : s₀ < n), Nat.mod_mod_of_dvd _ hdn, Nat.mod_mod]
      have hrew : y.2.val + (n - s₀) = (y.2.val % d + d - s₀) + d * (y.2.val / d + (g - 1)) := by
        have hdiv := Nat.div_add_mod y.2.val d
        have hn_sub : n - s₀ = d * (g - 1) + (d - s₀) := by
          rw [hn_eq, Nat.mul_sub, Nat.mul_one]
          have : d ≤ d * g := Nat.le_mul_of_pos_right d (by omega)
          omega
        rw [Nat.mul_add]
        omega
      rw [hrew, Nat.add_mul_mod_self_left]
    have hψ_band : ∀ p : GPVert n, (ψ p).2.val % d < t := by
      intro p
      change ((e.symm (φ (e p))).2.val) % d < t
      rw [he_symm_mod]
      have hmod_R : (⟨(φ (e p)).2.val % d, Nat.mod_lt _ (by omega)⟩ : Fin d) ∈ R := by
        refine Finset.mem_image.mpr ⟨⟨(e p).2.val % d, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
        ext
        dsimp [f_σ]
        rcases ep_eq : e p with ⟨bep, iep⟩
        cases bep
        · exact (h_u_mod iep).symm
        · exact (h_inner iep).2.symm
      have h_in_P : pos ((φ (e p)).2.val % d) ∈ P :=
        Finset.mem_image.mpr ⟨⟨(φ (e p)).2.val % d, Nat.mod_lt _ (by omega)⟩, hmod_R, rfl⟩
      rw [hP_eq, Finset.mem_range] at h_in_P
      exact h_in_P
    have hψ_hit_all : ∀ m < t, ∃ r < d, (ψ (true, mkFin hn0 r)).2.val % d = m := by
      intro m hm_lt
      have hm_P : m ∈ P := by rw [hP_eq, Finset.mem_range]; exact hm_lt
      obtain ⟨x_fin, hx_R, hx_pos⟩ := Finset.mem_image.mp hm_P
      obtain ⟨r_fin, _, hr_eq⟩ := Finset.mem_image.mp hx_R
      let r_sh := (r_fin.val + d - s₀) % d
      have hr_sh_lt : r_sh < d := Nat.mod_lt _ (by omega)
      refine ⟨r_sh, hr_sh_lt, ?_⟩
      change ((e.symm (φ (e (true, mkFin hn0 r_sh)))).2.val) % d = m
      rw [he_symm_mod]
      have he_mod : (e (true, mkFin hn0 r_sh)).2.val % d = r_fin.val := by
        change (((r_sh % n) + s₀) % n) % d = r_fin.val
        rw [Nat.mod_eq_of_lt (by omega : r_sh < n), Nat.mod_mod_of_dvd _ hdn]
        dsimp [r_sh]
        calc ((r_fin.val + d - s₀) % d + s₀) % d
            = (r_fin.val + d - s₀ + s₀) % d := Nat.mod_add_mod _ _ _
          _ = (r_fin.val + d) % d := congrArg (· % d) (by omega)
          _ = r_fin.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt r_fin.isLt]
      have hφ_mod : (φ (e (true, mkFin hn0 r_sh))).2.val % d = x_fin.val := by
        have hm_in := (h_inner (e (true, mkFin hn0 r_sh)).2).2
        have he_eq : e (true, mkFin hn0 r_sh) = (true, (e (true, mkFin hn0 r_sh)).2) := rfl
        rw [he_eq, hm_in, he_mod]
        exact congrArg Fin.val hr_eq
      rw [hφ_mod]
      exact hx_pos
    rw [hrange_rot]
    apply isRetract_map_equiv e
    -- Dispatch `t = 1` vs `2 ≤ t` on `ψ`!
    obtain ⟨σ_ψ, _, hσψ_lt, hσψ_mod, _, h_in_ψ, _, h_surj_ψ, h_u_mod_ψ, h_u_false_ψ, _⟩ :=
      lemma1_inner_and_spokes hd2 hg3 hodd_g hn_eq hk0 hkn hdk ha0 hag had heven hak ψ
    obtain ⟨_, h_act_false_ψ⟩ := outer_step_sigma hd2 hdn hdk hn0 ψ σ_ψ hσψ_lt hσψ_mod h_u_mod_ψ
    by_cases ht_eq1 : t = 1
    · -- Case `t = 1`: Single inner cycle `I_0` (`A = ∅`) or Sun `I_0 ∪ A` (`A ≠ ∅` -> `a + 2 ≤ d`)!
      have hψ_zero : ∀ p : GPVert n, (ψ p).2.val % d = 0 := fun p => by
        have := hψ_band p; omega
      have hσψ_0 : σ_ψ 0 = 0 := by
        have := (h_in_ψ ⟨0, hn0⟩).2
        have h0 : (⟨0, hn0⟩ : Fin n).val % d = 0 := Nat.zero_mod d
        rw [h0] at this
        have hz := hψ_zero (true, ⟨0, hn0⟩)
        omega
      let A : Set (GPVert n) := {p : GPVert n | p.1 = false ∧ p ∈ Set.range ψ}
      have hA_sub : ∀ x ∈ A, x.1 = false ∧ x.2.val % d = 0 := by
        rintro x ⟨hx1, ⟨p, rfl⟩⟩
        exact ⟨hx1, hψ_zero p⟩
      have hrange_ψ_sun : Set.range ψ = {p : GPVert n | p.1 = true ∧ p.2.val % d = 0} ∪ A := by
        ext ⟨b, j⟩
        constructor
        · rintro ⟨p, hφp⟩
          cases b
          · exact Or.inr ⟨rfl, ⟨p, hφp⟩⟩
          · refine Or.inl ⟨rfl, ?_⟩
            have := hψ_zero p
            rw [hφp] at this; exact this
        · rintro (⟨hb, hj0⟩ | ⟨_, hp_mem⟩)
          · dsimp at hb hj0; subst hb
            obtain ⟨i, _, hφi⟩ := h_surj_ψ 0 (by omega) j (by rw [hj0, hσψ_0])
            exact ⟨(true, i), hφi⟩
          · exact hp_mem
      by_cases hA_emp : ∃ p : GPVert n, (ψ p).1 = false
      · have had2 : a + 2 ≤ d :=
          lemma5_sun_bound hd2 hg3 hodd_g hn_eq hk0 hkn hdk ha0 hag had heven hak ψ hψ_zero hA_emp
        rw [hrange_ψ_sun]
        exact isRetract_sun0 hdn hdk hk0 hkn ha0 had2 heven hak A hA_sub
      · have hrange_cycle0 : Set.range ψ = {p : GPVert n | p.1 = true ∧ p.2.val % d = 0} := by
          rw [hrange_ψ_sun]
          have hA_eq_empty : A = ∅ := by
            ext x; simp only [Set.mem_empty_iff_false, iff_false]
            rintro ⟨hx1, ⟨p, rfl⟩⟩
            exact hA_emp ⟨p, hx1⟩
          rw [hA_eq_empty, Set.union_empty]
        rw [hrange_cycle0]
        exact isRetract_cycle0 hd2 hdn hdk hk0 hkn ha0 had heven hak
    · -- Case `2 ≤ t ≤ d - 1`: Contiguous band `Set.range ψ = {p | p.2.val % d < t}` & `2 * t + a ≤ d`!
      have ht2 : 2 ≤ t := by omega
      have h2ta : 2 * t + a ≤ d :=
        lemma4_band_bound hd2 hg3 hodd_g hn_eq hk0 hkn hdk ha0 hag had heven hak ht2 htd ψ
          hψ_band (hψ_hit_all 0 (by omega)) (hψ_hit_all (t - 1) (by omega))
      -- Show `Set.range ψ = {p | p.2.val % d < t}`!
      have hrange_band : Set.range ψ = {p : GPVert n | p.2.val % d < t} := by
        ext ⟨b, j⟩
        constructor
        · rintro ⟨p, hp⟩
          rw [← hp]
          exact hψ_band p
        · intro hj_lt
          change j.val % d < t at hj_lt
          let m := j.val % d
          obtain ⟨r1, hr1_lt, hr1_eq⟩ := hψ_hit_all m hj_lt
          have hσ_r1 : σ_ψ r1 = m := by
            have := (h_in_ψ (mkFin hn0 r1)).2
            have hrm : (mkFin hn0 r1).val % d = r1 := by
              dsimp [mkFin]; rw [Nat.mod_mod_of_dvd _ hdn, Nat.mod_eq_of_lt hr1_lt]
            rw [hrm] at this; omega
          -- Pick asecond value `m' ≠ m` with `m' < t` to find an active `r_act < d` with `σ_ψ r_act = m`!
          let m' := if m = 0 then 1 else 0
          obtain ⟨r2, hr2_lt, hr2_eq⟩ := hψ_hit_all m' (by dsimp [m']; split_ifs <;> omega)
          have hσ_r2 : σ_ψ r2 = m' := by
            have := (h_in_ψ (mkFin hn0 r2)).2
            have hrm : (mkFin hn0 r2).val % d = r2 := by
              dsimp [mkFin]; rw [Nat.mod_mod_of_dvd _ hdn, Nat.mod_eq_of_lt hr2_lt]
            rw [hrm] at this; omega
          have hex_leave : ∃ q : ℕ, σ_ψ (r1 + q) ≠ m := by
            refine ⟨(r2 + d - r1) % d, ?_⟩
            have hmod : (r1 + (r2 + d - r1) % d) % d = r2 := by
              calc (r1 + (r2 + d - r1) % d) % d = (r1 + (r2 + d - r1)) % d := Nat.add_mod_mod _ _ _
                _ = (r2 + d) % d := congrArg (· % d) (by omega)
                _ = r2 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr2_lt]
            rw [← hσψ_mod (r1 + _), hmod, hσ_r2]
            dsimp [m']; split_ifs with hm0 <;> omega
          let q_first := Nat.find hex_leave
          have hq_spec : σ_ψ (r1 + q_first) ≠ m := Nat.find_spec hex_leave
          have hq_pos : 1 ≤ q_first := by
            by_contra hq0
            have h0 : q_first = 0 := by omega
            rw [h0, Nat.add_zero, hσ_r1] at hq_spec
            exact hq_spec rfl
          have hq_prev : σ_ψ (r1 + (q_first - 1)) = m := by
            by_contra hne
            exact Nat.find_min hex_leave (by omega) hne
          let r_act := (r1 + (q_first - 1)) % d
          have hr_act_lt : r_act < d := Nat.mod_lt _ (by omega)
          have hσ_ract : σ_ψ r_act = m := by dsimp [r_act]; rw [hσψ_mod, hq_prev]
          have hσ_ract_next : σ_ψ (r_act + 1) ≠ σ_ψ r_act := by
            rw [hσ_ract]
            have h1 : σ_ψ (r_act + 1) = σ_ψ (r1 + q_first) := by
              dsimp [r_act]
              rw [← hσψ_mod (_ + 1), Nat.mod_add_mod, show r1 + (q_first - 1) + 1 = r1 + q_first by omega,
                hσψ_mod]
            rw [h1]; exact hq_spec
          obtain ⟨i, hi_mod, hψ_in⟩ := h_surj_ψ r_act hr_act_lt j hσ_ract.symm
          cases b
          · refine ⟨(false, i), ?_⟩
            have huf := (h_act_false_ψ i (by rw [hi_mod]; exact hσ_ract_next)).1
            rw [h_u_false_ψ i huf, hψ_in]
          · exact ⟨(true, i), hψ_in⟩
      rw [hrange_band]
      exact isRetract_band0 (by omega) htd hdn hdk hk0 hkn ha0 h2ta heven hak

/-- **Unnormalized Non-Core Theorem (`d ≥ 2`):**
Directly accepts Theorem 2.1's unnormalized arithmetic dichotomy
`(Even (a + d) ∧ a ≤ d) ∨ (Odd (a + d) ∧ g ≤ a + d)` by dispatching the second branch
to `(n - k, g - a)` via `genPetersen_sub_eq`. -/
theorem isRetract_noncore_unnormalized {n k d g a : ℕ}
    (hd2 : 2 ≤ d) (hg3 : 3 ≤ g) (hodd_g : Odd g) (hn_eq : n = d * g)
    (hk0 : 0 < k) (hkn : k < n) (hdk : d ∣ k)
    (ha0 : 0 < a) (hag : a < g) (hak : (a * k) % n = d % n)
    (hcond : (Even (a + d) ∧ a ≤ d) ∨ (Odd (a + d) ∧ g ≤ a + d))
    (φ : genPetersen n k →g genPetersen n k) :
    IsRetract (genPetersen n k) (Set.range φ) := by
  rcases hcond with ⟨heven, had⟩ | ⟨hodd_ad, hga⟩
  · exact isRetract_normalized_noncore hd2 hg3 hodd_g hn_eq hk0 hkn hdk ha0 hag had heven hak φ
  · let k' := n - k
    let a' := g - a
    have hdn : d ∣ n := ⟨g, hn_eq⟩
    have hdk' : d ∣ k' := Nat.dvd_sub hdn hdk
    have heven' : Even (a' + d) := by
      rcases hodd_g with ⟨mg, hmg⟩
      rcases hodd_ad with ⟨mad, hmad⟩
      refine ⟨mg + d - mad, ?_⟩
      dsimp [a']; omega
    have hak' : (a' * k') % n = d % n := by
      have hdvd_ak : (n : ℤ) ∣ ((a : ℤ) * (k : ℤ) - (d : ℤ)) :=
        dvd_sub_of_nat_mod_eq hak
      have hk_eq : k = d * (k / d) := (Nat.mul_div_cancel' hdk).symm
      have hgk_eq : (g : ℤ) * (k : ℤ) = (n : ℤ) * ((k / d : ℕ) : ℤ) := by
        have : g * k = n * (k / d) := by
          conv_lhs => rw [hk_eq]
          rw [hn_eq]; ring
        exact_mod_cast this
      have hdvd' : (n : ℤ) ∣ (((a' * k' : ℕ) : ℤ) - (d : ℤ)) := by
        rcases hdvd_ak with ⟨q, hq⟩
        refine ⟨(g : ℤ) - (a : ℤ) - ((k / d : ℕ) : ℤ) + q, ?_⟩
        have ha'Z : ((a' : ℕ) : ℤ) = (g : ℤ) - (a : ℤ) := by dsimp [a']; omega
        have hk'Z : ((k' : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by dsimp [k']; omega
        rw [Nat.cast_mul, ha'Z, hk'Z]
        calc ((g : ℤ) - (a : ℤ)) * ((n : ℤ) - (k : ℤ)) - (d : ℤ)
            = ((g : ℤ) - (a : ℤ)) * (n : ℤ) - (g : ℤ) * (k : ℤ) + ((a : ℤ) * (k : ℤ) - (d : ℤ)) := by ring
          _ = (n : ℤ) * ((g : ℤ) - (a : ℤ) - ((k / d : ℕ) : ℤ) + q) := by
              rw [hgk_eq, hq]; ring
      have hmodZ := emod_eq_of_dvd_sub hdvd'
      rw [← Int.natCast_emod, ← Int.natCast_emod] at hmodZ
      exact Nat.cast_injective hmodZ
    have hG : genPetersen n k' = genPetersen n k := genPetersen_sub_eq hk0 hkn
    let φ' : genPetersen n k' →g genPetersen n k' :=
      ⟨φ.toFun, fun {x y} hxy => by rw [hG] at hxy ⊢; exact φ.map_rel hxy⟩
    have hret' := isRetract_normalized_noncore hd2 hg3 hodd_g hn_eq
      (by omega : 0 < k') (by omega : k' < n) hdk'
      (by omega : 0 < a') (by omega : a' < g) (by omega : a' ≤ d) heven' hak' φ'
    have hrange_eq : Set.range φ' = Set.range φ := rfl
    rw [hrange_eq] at hret'
    rwa [hG] at hret'

end GarciaMarcoKnauer


/-!
# Complete Machine-Checked Resolution of Conjecture 4.1 (`garcia-marco-knauer-2202-06785`)

Combines:
- `part1_core_reduction` (`CoreRed.core_reduction`, M2+M3+M4): non-surjective endomorphisms force
  odd `g = n / gcd(n, k)` and Theorem 2.1's arithmetic condition;
- `part2_conjecture41` + `part2` + `part3a` + `part3b` (`isRetract_univ`, `isRetract_odd_prism`,
  `isRetract_noncore_unnormalized`, M5+M7): all resulting endomorphism images are retracts.
-/

namespace GarciaMarcoKnauer

/-- **Theorem (García-Marco & Knauer 2024, Conjecture 4.1):**
The image of any endomorphism of a non-bipartite generalized Petersen graph `G(n, k)`
(`0 < k`, `2 * k < n`, `¬ (Even n ∧ Odd k)`) is a retract of `G(n, k)`. -/
theorem conjecture41_holds : Conjecture41 := by
  intro n k hk0 hkn hnb φ
  by_cases hsurj : Set.range φ = Set.univ
  · rw [hsurj]
    exact isRetract_univ _
  · obtain ⟨hodd_g, hd1_case, hd2_case⟩ := CoreRed.core_reduction hk0 hkn hnb ⟨φ, hsurj⟩
    let d := Nat.gcd n k
    let g := n / d
    have hdn : d ∣ n := Nat.gcd_dvd_left n k
    have hdk : d ∣ k := Nat.gcd_dvd_right n k
    have hn_eq : n = d * g := (Nat.mul_div_cancel' hdn).symm
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right n hk0
    have hd_le_k : d ≤ k := Nat.le_of_dvd hk0 hdk
    have hg3 : 3 ≤ g := by
      by_contra hlt3
      have hg_le2 : g ≤ 2 := by omega
      have hn_le : d * g ≤ d * 2 := Nat.mul_le_mul_left d hg_le2
      omega
    by_cases hd_eq1 : d = 1
    · have hk1 : k = 1 := hd1_case hd_eq1
      have hn_eq_g : n = g := by rw [hn_eq, hd_eq1, Nat.one_mul]
      subst hk1
      have hodd_n : Odd n := by rwa [hn_eq_g]
      exact isRetract_odd_prism (by omega : 3 ≤ n) hodd_n φ
    · obtain ⟨a, ha0, hag, hak, hcond⟩ := hd2_case hd_eq1
      exact isRetract_noncore_unnormalized (by omega : 2 ≤ d) hg3 hodd_g hn_eq
        hk0 (by omega : k < n) hdk ha0 hag hak hcond φ

end GarciaMarcoKnauer

/-! ### Part 2: Elimination of Lemma 3.16(e) / Conjecture 3.18 Open Core  -/

/-!
# Lemma 3.16(e) of García-Marco–Knauer (arXiv:2202.06785) can never occur

Case (e) contradiction (`NOTE.pdf`, Section 2).

Setting (index form).  Vertices of `G(n,k)` are `Bool × ZMod n` (`(false,i) = u_i` outer,
`(true,i) = v_i` inner), `c = k mod n`.  A monoid structure `mul` with identity `e = v_0`,
connection set `{g, h}`, `h = u_0`, such that left multiplication by `g` is the rotation by
`c' = ± c`.  We show that this is contradictory as soon as `gcd(n,k) ≥ 2`
(encoded as: some `0 < m < n` with `m • c = 0`).
-/

namespace GarciaMarcoKnauer
namespace CaseE

variable {n : ℕ}

/-- `y` is `x` itself or a neighbour of `x` in `G(n,k)` (index form, `c = k mod n`). -/
def Near (c : ZMod n) (x y : Bool × ZMod n) : Prop :=
  match x with
  | (false, i) => y = (false, i) ∨ y = (false, i + 1) ∨ y = (false, i - 1) ∨ y = (true, i)
  | (true, i) => y = (true, i) ∨ y = (true, i + c) ∨ y = (true, i - c) ∨ y = (false, i)

/-- The data of case (e): a monoid on the vertices of `G(n,k)` whose Cayley graph w.r.t.
`{g, h}` (`h = u_0`) is `G(n,k)`, with identity `v_0` and `λ_g` = rotation by `c'`. -/
structure Data (n : ℕ) (c c' : ZMod n) where
  mul : Bool × ZMod n → Bool × ZMod n → Bool × ZMod n
  g : Bool × ZMod n
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul (true, 0) x = x
  mul_one : ∀ x, mul x (true, 0) = x
  g_mul : ∀ b i, mul g (b, i) = (b, i + c')
  near_g : ∀ x, Near c x (mul x g)
  near_h : ∀ x, Near c x (mul x (false, 0))
  cov_outer : ∀ i, mul (false, i) g = (false, i + 1) ∨ mul (false, i + 1) g = (false, i) ∨
    mul (false, i) (false, 0) = (false, i + 1) ∨ mul (false, i + 1) (false, 0) = (false, i)
  cov_inner : ∀ i, mul (true, i) g = (true, i + c) ∨ mul (true, i + c) g = (true, i) ∨
    mul (true, i) (false, 0) = (true, i + c) ∨ mul (true, i + c) (false, 0) = (true, i)
  cov_spoke : ∀ i, mul (false, i) g = (true, i) ∨ mul (true, i) g = (false, i) ∨
    mul (false, i) (false, 0) = (true, i) ∨ mul (true, i) (false, 0) = (false, i)

/-- Numerical side conditions. -/
structure Num (n : ℕ) (c c' : ZMod n) (k m : ℕ) : Prop where
  hc' : c' = c ∨ c' = -c
  h2c : c + c ≠ 0
  h2 : (1 : ZMod n) + 1 ≠ 0
  hk : (k : ZMod n) = c
  hkn : 2 * k < n
  hk0 : 0 < k
  hm0 : 0 < m
  hmn : m < n
  hmc : (m : ZMod n) * c = 0

/-! ### Generic helpers -/

theorem inj_of_iter {α : Type*} {f : α → α} {t : ℕ} (ht : 0 < t) (h : ∀ x, f^[t] x = x) :
    Function.Injective f := by
  intro x y hxy
  have hx := h x
  have hy := h y
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [Function.iterate_succ_apply] at hx hy
  rw [← hx, ← hy, hxy]

section shift
variable {c c' : ZMod n} {f : Bool × ZMod n → Bool × ZMod n}

theorem shift_nat
    (hf : ∀ b i b' j, f (b, i) = (b', j) → f (b, i + c') = (b', j + c'))
    {b b' : Bool} {i j : ZMod n} (h : f (b, i) = (b', j)) (t : ℕ) :
    f (b, i + t * c') = (b', j + t * c') := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have h1 := hf _ _ _ _ ih
    have e1 : i + ((t + 1 : ℕ) : ZMod n) * c' = i + (t : ZMod n) * c' + c' := by push_cast; ring
    have e2 : j + ((t + 1 : ℕ) : ZMod n) * c' = j + (t : ZMod n) * c' + c' := by push_cast; ring
    rw [e1, e2]; exact h1

theorem shift_zmod [NeZero n]
    (hf : ∀ b i b' j, f (b, i) = (b', j) → f (b, i + c') = (b', j + c'))
    {b b' : Bool} {i j : ZMod n} (h : f (b, i) = (b', j)) (z : ZMod n) :
    f (b, i + z * c') = (b', j + z * c') := by
  have h1 := shift_nat hf h z.val
  rwa [ZMod.natCast_zmod_val] at h1

theorem shift_c [NeZero n] (hc' : c' = c ∨ c' = -c)
    (hf : ∀ b i b' j, f (b, i) = (b', j) → f (b, i + c') = (b', j + c'))
    {b b' : Bool} {i j : ZMod n} (h : f (b, i) = (b', j)) (z : ZMod n) :
    f (b, i + z * c) = (b', j + z * c) := by
  rcases hc' with rfl | rfl
  · exact shift_zmod hf h z
  · have h1 := shift_zmod hf h (-z)
    have e : -z * -c = z * c := by ring
    rwa [e] at h1

end shift

namespace Data

variable {c c' : ZMod n} (D : Data n c c')

/-- right multiplication by `g` -/
def r (x : Bool × ZMod n) : Bool × ZMod n := D.mul x D.g

/-- right multiplication by `h = u_0` -/
def s (x : Bool × ZMod n) : Bool × ZMod n := D.mul x (false, 0)

theorem mul_r (z x : Bool × ZMod n) : D.mul z (D.r x) = D.r (D.mul z x) :=
  (D.assoc z x D.g).symm

theorem mul_s (z x : Bool × ZMod n) : D.mul z (D.s x) = D.s (D.mul z x) :=
  (D.assoc z x (false, 0)).symm

theorem mul_r_iter (z x : Bool × ZMod n) (t : ℕ) : D.mul z (D.r^[t] x) = D.r^[t] (D.mul z x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, D.mul_r]

theorem mul_s_iter (z x : Bool × ZMod n) (t : ℕ) : D.mul z (D.s^[t] x) = D.s^[t] (D.mul z x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, D.mul_s]

theorem r_shift (b : Bool) (i : ZMod n) (b' : Bool) (j : ZMod n) (h : D.r (b, i) = (b', j)) :
    D.r (b, i + c') = (b', j + c') := by
  have h1 := D.assoc D.g (b, i) D.g
  rw [D.g_mul] at h1
  have h2 : D.r (b, i + c') = D.mul D.g (D.r (b, i)) := h1
  rw [h2, h, D.g_mul]

theorem s_shift (b : Bool) (i : ZMod n) (b' : Bool) (j : ZMod n) (h : D.s (b, i) = (b', j)) :
    D.s (b, i + c') = (b', j + c') := by
  have h1 := D.assoc D.g (b, i) (false, 0)
  rw [D.g_mul] at h1
  have h2 : D.s (b, i + c') = D.mul D.g (D.s (b, i)) := h1
  rw [h2, h, D.g_mul]

theorem near_r_outer (i : ZMod n) : D.r (false, i) = (false, i) ∨ D.r (false, i) = (false, i + 1) ∨
    D.r (false, i) = (false, i - 1) ∨ D.r (false, i) = (true, i) := D.near_g (false, i)

theorem near_r_inner (i : ZMod n) : D.r (true, i) = (true, i) ∨ D.r (true, i) = (true, i + c) ∨
    D.r (true, i) = (true, i - c) ∨ D.r (true, i) = (false, i) := D.near_g (true, i)

theorem near_s_outer (i : ZMod n) : D.s (false, i) = (false, i) ∨ D.s (false, i) = (false, i + 1) ∨
    D.s (false, i) = (false, i - 1) ∨ D.s (false, i) = (true, i) := D.near_h (false, i)

theorem near_s_inner (i : ZMod n) : D.s (true, i) = (true, i) ∨ D.s (true, i) = (true, i + c) ∨
    D.s (true, i) = (true, i - c) ∨ D.s (true, i) = (false, i) := D.near_h (true, i)

theorem covO (i : ZMod n) : D.r (false, i) = (false, i + 1) ∨ D.r (false, i + 1) = (false, i) ∨
    D.s (false, i) = (false, i + 1) ∨ D.s (false, i + 1) = (false, i) := D.cov_outer i

theorem covI (i : ZMod n) : D.r (true, i) = (true, i + c) ∨ D.r (true, i + c) = (true, i) ∨
    D.s (true, i) = (true, i + c) ∨ D.s (true, i + c) = (true, i) := D.cov_inner i

theorem covS (i : ZMod n) : D.r (false, i) = (true, i) ∨ D.r (true, i) = (false, i) ∨
    D.s (false, i) = (true, i) ∨ D.s (true, i) = (false, i) := D.cov_spoke i

/-- `x * g^t = r^t x`, where `g^t = v_{t c'}`. -/
theorem mul_gpow (x : Bool × ZMod n) (t : ℕ) : D.mul x (true, (t : ZMod n) * c') = D.r^[t] x := by
  induction t generalizing x with
  | zero => simp [D.mul_one]
  | succ t ih =>
    have h1 : ((true, ((t + 1 : ℕ) : ZMod n) * c') : Bool × ZMod n)
        = D.mul D.g (true, (t : ZMod n) * c') := by
      rw [D.g_mul]; push_cast; ring_nf
    rw [h1, ← D.assoc, ih, Function.iterate_succ_apply]
    rfl

theorem r_iter_of (x : Bool × ZMod n) {t : ℕ} (ht : (t : ZMod n) * c' = 0) : D.r^[t] x = x := by
  rw [← D.mul_gpow, ht, D.mul_one]

theorem r_iter_n (x : Bool × ZMod n) : D.r^[n] x = x :=
  D.r_iter_of x (by rw [ZMod.natCast_self, zero_mul])

theorem r_inj [NeZero n] : Function.Injective D.r :=
  inj_of_iter (Nat.pos_of_ne_zero (NeZero.ne n)) D.r_iter_n

end Data

namespace Num

variable {c c' : ZMod n} {k m : ℕ} (N : Num n c c' k m)
include N

theorem one_ne : (1 : ZMod n) ≠ 0 := fun h => N.h2 (by rw [h, add_zero])

theorem neg_one_ne : (-1 : ZMod n) ≠ 0 := neg_ne_zero.mpr N.one_ne

theorem hc0 : c ≠ 0 := fun h => N.h2c (by rw [h, add_zero])

theorem hc'0 : c' ≠ 0 := by
  rcases N.hc' with h | h <;> rw [h]
  · exact N.hc0
  · exact neg_ne_zero.mpr N.hc0

theorem hmc' : (m : ZMod n) * c' = 0 := by
  rcases N.hc' with h | h <;> rw [h]
  · exact N.hmc
  · rw [mul_neg, N.hmc, neg_zero]

theorem hm_ne : (m : ZMod n) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact absurd (Nat.le_of_dvd N.hm0 h) (not_le.mpr N.hmn)

theorem unit_ne {η : ZMod n} (hη : η = 1 ∨ η = -1) : η ≠ 0 := by
  rcases hη with rfl | rfl
  · exact N.one_ne
  · exact N.neg_one_ne

end Num

namespace Data

variable {c c' : ZMod n} {k m : ℕ} (D : Data n c c')

theorem near_r_outer' (i η : ZMod n) (hη : η = 1 ∨ η = -1) :
    D.r (false, i) = (false, i) ∨ D.r (false, i) = (false, i + η) ∨
    D.r (false, i) = (false, i - η) ∨ D.r (false, i) = (true, i) := by
  rcases hη with rfl | rfl
  · exact D.near_r_outer i
  · rcases D.near_r_outer i with h | h | h | h
    · exact Or.inl h
    · right; right; left; rw [h]; congr 1; ring
    · right; left; rw [h]; congr 1; ring
    · right; right; right; exact h

theorem near_s_outer' (i η : ZMod n) (hη : η = 1 ∨ η = -1) :
    D.s (false, i) = (false, i) ∨ D.s (false, i) = (false, i + η) ∨
    D.s (false, i) = (false, i - η) ∨ D.s (false, i) = (true, i) := by
  rcases hη with rfl | rfl
  · exact D.near_s_outer i
  · rcases D.near_s_outer i with h | h | h | h
    · exact Or.inl h
    · right; right; left; rw [h]; congr 1; ring
    · right; left; rw [h]; congr 1; ring
    · right; right; right; exact h

/-- If `r` sends an outer vertex along its spoke, the spoke is an `r`-digon. -/
theorem r_spoke_back [NeZero n] (N : Num n c c' k m) {a : ZMod n}
    (h : D.r (false, a) = (true, a)) : D.r (true, a) = (false, a) := by
  have hinj := D.r_inj
  rcases D.near_r_inner a with h1 | h1 | h1 | h1
  · exact absurd (hinj (h1.trans h.symm)) (by simp)
  · have h2 := shift_c N.hc' D.r_shift h1 (-1)
    have e1 : a + (-1 : ZMod n) * c = a - c := by ring
    have e2 : a + c + (-1 : ZMod n) * c = a := by ring
    rw [e1, e2] at h2
    exact absurd (hinj (h2.trans h.symm)) (by simp)
  · have h2 := shift_c N.hc' D.r_shift h1 1
    have e1 : a + (1 : ZMod n) * c = a + c := by ring
    have e2 : a - c + (1 : ZMod n) * c = a := by ring
    rw [e1, e2] at h2
    exact absurd (hinj (h2.trans h.symm)) (by simp)
  · exact h1

/-- Lemma 1 (outer part): `r² = id` on outer vertices. -/
theorem r_r_outer [NeZero n] (N : Num n c c' k m) (i : ZMod n) :
    D.r (D.r (false, i)) = (false, i) := by
  by_contra hne
  have hinj := D.r_inj
  have hstep : ∃ η : ZMod n, (η = 1 ∨ η = -1) ∧ D.r (false, i) = (false, i + η) := by
    rcases D.near_r_outer i with h0 | h0 | h0 | h0
    · exact absurd (by rw [h0, h0]) hne
    · exact ⟨1, Or.inl rfl, h0⟩
    · exact ⟨-1, Or.inr rfl, by rw [h0]; congr 1; ring⟩
    · exact absurd (by rw [h0, D.r_spoke_back N h0]) hne
  obtain ⟨η, hη, hr0⟩ := hstep
  have hη0 : η ≠ 0 := N.unit_ne hη
  have key : ∀ t : ℕ, D.r^[t] (false, i) = (false, i + (t : ZMod n) * η) ∧
      D.r^[t + 1] (false, i) = (false, i + ((t + 1 : ℕ) : ZMod n) * η) := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simp, ?_⟩
      simp [hr0]
    | succ t ih =>
      obtain ⟨ih0, ih1⟩ := ih
      refine ⟨ih1, ?_⟩
      have hprev : D.r (false, i + (t : ZMod n) * η)
          = (false, i + ((t + 1 : ℕ) : ZMod n) * η) := by
        have h3 : D.r^[t + 1] (false, i) = D.r (D.r^[t] (false, i)) :=
          Function.iterate_succ_apply' _ _ _
        rw [ih1, ih0] at h3
        exact h3.symm
      have hnext : D.r^[t + 1 + 1] (false, i)
          = D.r (false, i + ((t + 1 : ℕ) : ZMod n) * η) := by
        rw [Function.iterate_succ_apply', ih1]
      rw [hnext]
      have e3 : i + ((t + 1 + 1 : ℕ) : ZMod n) * η
          = i + ((t + 1 : ℕ) : ZMod n) * η + η := by
        push_cast; ring
      rw [e3]
      rcases D.near_r_outer' (i + ((t + 1 : ℕ) : ZMod n) * η) η hη with h0 | h0 | h0 | h0
      · have h4 := hinj (h0.trans hprev.symm)
        simp only [Prod.mk.injEq, true_and] at h4
        exact absurd (by push_cast at h4; linear_combination h4) hη0
      · exact h0
      · exfalso
        apply hne
        have hback : D.r^[t + 2] (false, i) = D.r^[t] (false, i) := by
          rw [hnext, h0, ih0]; congr 1; push_cast; ring
        have h5 : D.r^[t] (D.r^[2] (false, i)) = D.r^[t] (false, i) := by
          rw [← Function.iterate_add_apply]; exact hback
        exact (hinj.iterate t) h5
      · have hb := D.r_spoke_back N h0
        have h4 := hinj (hb.trans hprev.symm)
        simp at h4
  have h6 := (key m).1
  rw [D.r_iter_of _ N.hmc'] at h6
  simp only [Prod.mk.injEq, true_and] at h6
  have h7 : (m : ZMod n) * η = 0 := by linear_combination -h6
  rcases hη with rfl | rfl
  · exact N.hm_ne (by linear_combination h7)
  · exact N.hm_ne (by linear_combination -h7)

/-- Step 2: `hg ≠ h`. -/
theorem r_h_ne [NeZero n] (N : Num n c c' k m) : D.r (false, 0) ≠ (false, 0) := by
  intro hfix
  have hinj := D.r_inj
  have h1 : (1 : ZMod n) ≠ 0 := N.one_ne
  -- `r` fixes the image of `s`
  have hrs : ∀ x, D.r (D.s x) = D.s x := by
    intro x
    show D.mul (D.mul x (false, 0)) D.g = D.mul x (false, 0)
    rw [D.assoc]
    exact congrArg (D.mul x) hfix
  -- (2a) all outer vertices are `r`-fixed
  have hfixO : ∀ i : ZMod n, D.r (false, i) = (false, i) := by
    intro i
    by_contra hne
    have hrr := D.r_r_outer N i
    have hnots : ∀ z, D.s z ≠ (false, i) := by
      intro z hz
      exact hne (by rw [← hz, hrs])
    have A : D.r (false, i) = (false, i + 1) ∨ D.s (false, i) = (false, i + 1) := by
      rcases D.covO i with h | h | h | h
      · exact Or.inl h
      · left; exact (hinj (h.trans hrr.symm)).symm
      · exact Or.inr h
      · exact absurd h (hnots _)
    have B : D.r (false, i) = (false, i - 1) ∨ D.s (false, i) = (false, i - 1) := by
      have h0 := D.covO (i - 1)
      rw [sub_add_cancel] at h0
      rcases h0 with h | h | h | h
      · left; exact (hinj (h.trans hrr.symm)).symm
      · exact Or.inl h
      · exact absurd h (hnots _)
      · exact Or.inr h
    have C : D.r (false, i) = (true, i) ∨ D.s (false, i) = (true, i) := by
      rcases D.covS i with h | h | h | h
      · exact Or.inl h
      · left; exact (hinj (h.trans hrr.symm)).symm
      · exact Or.inr h
      · exact absurd h (hnots _)
    have e1 : ((false, i + 1) : Bool × ZMod n) ≠ (false, i - 1) := by
      intro h
      simp only [Prod.mk.injEq, true_and] at h
      exact N.h2 (by linear_combination h)
    have e2 : ((false, i + 1) : Bool × ZMod n) ≠ (true, i) := by simp
    have e3 : ((false, i - 1) : Bool × ZMod n) ≠ (true, i) := by simp
    rcases A with a | a <;> rcases B with b | b <;> rcases C with c1 | c1
    · exact e1 (a.symm.trans b)
    · exact e1 (a.symm.trans b)
    · exact e2 (a.symm.trans c1)
    · exact e3 (b.symm.trans c1)
    · exact e3 (b.symm.trans c1)
    · exact e2 (a.symm.trans c1)
    · exact e1 (a.symm.trans b)
    · exact e1 (a.symm.trans b)
  -- (2b) every outer edge is covered by `s`
  have hcov : ∀ i : ZMod n,
      D.s (false, i) = (false, i + 1) ∨ D.s (false, i + 1) = (false, i) := by
    intro i
    rcases D.covO i with h | h | h | h
    · rw [hfixO] at h
      simp only [Prod.mk.injEq, true_and] at h
      exact absurd (by linear_combination -h) h1
    · rw [hfixO] at h
      simp only [Prod.mk.injEq, true_and] at h
      exact absurd (by linear_combination h) h1
    · exact Or.inl h
    · exact Or.inr h
  -- (2c) `s` rotates the outer rim
  have hdir : ∃ η : ZMod n, (η = 1 ∨ η = -1) ∧ ∀ i, D.s (false, i) = (false, i + η) := by
    rcases hcov 0 with h0 | h0
    · refine ⟨1, Or.inl rfl, ?_⟩
      have h3 : ∀ t : ℕ, D.s (false, -(t : ZMod n)) = (false, -(t : ZMod n) + 1) := by
        intro t
        induction t with
        | zero => simpa using h0
        | succ t ih =>
          rcases hcov (-((t + 1 : ℕ) : ZMod n)) with h | h
          · exact h
          · have e : -((t + 1 : ℕ) : ZMod n) + 1 = -(t : ZMod n) := by push_cast; ring
            rw [e, ih] at h
            simp only [Prod.mk.injEq, true_and] at h
            exact absurd (by push_cast at h; linear_combination h) N.h2
      intro i
      have h4 := h3 (-i).val
      rwa [ZMod.natCast_zmod_val, neg_neg] at h4
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have h3 : ∀ t : ℕ, D.s (false, (t : ZMod n) + 1) = (false, (t : ZMod n)) := by
        intro t
        induction t with
        | zero => simpa using h0
        | succ t ih =>
          rcases hcov ((t : ZMod n) + 1) with h | h
          · rw [ih] at h
            simp only [Prod.mk.injEq, true_and] at h
            exact absurd (by linear_combination -h) N.h2
          · have e : ((t + 1 : ℕ) : ZMod n) = (t : ZMod n) + 1 := by push_cast; ring
            rw [e]; exact h
      intro i
      have h4 := h3 (i - 1).val
      rw [ZMod.natCast_zmod_val, sub_add_cancel] at h4
      rw [h4]; congr 1; ring
  obtain ⟨η, hη, hs⟩ := hdir
  have hη0 : η ≠ 0 := N.unit_ne hη
  have hsit : ∀ (t : ℕ) (a : ZMod n), D.s^[t] (false, a) = (false, a + (t : ZMod n) * η) := by
    intro t
    induction t with
    | zero => intro a; simp
    | succ t ih =>
      intro a
      rw [Function.iterate_succ_apply, hs, ih]; congr 1; push_cast; ring
  have hhh : D.mul (false, 0) (false, 0) = (false, η) := by
    have h3 := hs 0
    rw [zero_add] at h3
    exact h3
  have h3 : D.mul (false, 0) (D.s^[k] (false, 0)) = (false, η + (k : ZMod n) * η) := by
    rw [D.mul_s_iter, hhh, hsit]
  rw [hsit, zero_add, N.hk] at h3
  have hcη : c * η = c' ∨ c * η = -c' := by
    rcases hη with rfl | rfl <;> rcases N.hc' with h | h <;> rw [h] <;> simp
  have hgh : D.mul D.g (false, 0) = (false, c') := by rw [D.g_mul, zero_add]
  have hfix' : D.mul (false, 0) D.g = (false, 0) := hfix
  rcases hcη with e | e
  · rw [e, ← hgh, ← D.assoc, hfix', hhh] at h3
    simp only [Prod.mk.injEq, true_and] at h3
    exact N.hc'0 (by linear_combination -h3)
  · have hg2 : D.mul D.g (false, c * η) = (false, 0) := by
      rw [D.g_mul, e]; congr 1; ring
    have h4 : D.mul (false, 0) (false, 0) = D.mul (false, 0) (false, c * η) := by
      calc D.mul (false, 0) (false, 0)
          = D.mul (false, 0) (D.mul D.g (false, c * η)) := by rw [hg2]
        _ = D.mul (D.mul (false, 0) D.g) (false, c * η) := (D.assoc _ _ _).symm
        _ = D.mul (false, 0) (false, c * η) := by rw [hfix']
    rw [hhh, h3] at h4
    simp only [Prod.mk.injEq, true_and] at h4
    have h5 : c * η = 0 := by linear_combination -h4
    rcases hη with rfl | rfl
    · exact N.hc0 (by linear_combination h5)
    · exact N.hc0 (by linear_combination -h5)

/-- Step 3: normal form `hg = u_ε`, `hg² = h`. -/
theorem step3 [NeZero n] (N : Num n c c' k m) :
    ∃ ε : ZMod n, (ε = 1 ∨ ε = -1) ∧ D.r (false, 0) = (false, ε) ∧
      D.r (false, ε) = (false, 0) := by
  have hne := D.r_h_ne N
  have hrr := D.r_r_outer N 0
  rcases D.near_r_outer 0 with h | h | h | h
  · exact absurd h hne
  · rw [zero_add] at h
    exact ⟨1, Or.inl rfl, h, by rw [h] at hrr; exact hrr⟩
  · rw [zero_sub] at h
    exact ⟨-1, Or.inr rfl, h, by rw [h] at hrr; exact hrr⟩
  · exfalso
    have hb := D.r_spoke_back N h
    have hg : D.r (true, 0) = (true, c') := by
      show D.mul (true, 0) D.g = (true, c')
      rw [D.one_mul]
      have h3 := D.g_mul true 0
      rw [D.mul_one, zero_add] at h3
      exact h3
    rw [hg] at hb
    simp at hb

/-- (3a) `r² = id` on the image of `s`. -/
theorem r_r_s (hg2 : D.r (D.r (false, 0)) = (false, 0)) (x : Bool × ZMod n) :
    D.r (D.r (D.s x)) = D.s x := by
  show D.mul (D.mul (D.mul x (false, 0)) D.g) D.g = D.mul x (false, 0)
  rw [D.assoc, D.assoc]
  exact congrArg (D.mul x) (by rw [← D.assoc]; exact hg2)

/-- (3b) `λ_h` is invariant under the rotation by `2c'`. -/
theorem mul_h_T2 (hg2 : D.r (D.r (false, 0)) = (false, 0)) (b : Bool) (i : ZMod n) :
    D.mul (false, 0) (b, i + c' + c') = D.mul (false, 0) (b, i) := by
  have h1 : ((b, i + c' + c') : Bool × ZMod n) = D.mul D.g (D.mul D.g (b, i)) := by
    rw [D.g_mul b i, D.g_mul b (i + c')]
  rw [h1, ← D.assoc, ← D.assoc]
  exact congrArg (fun y => D.mul y (b, i)) hg2

theorem mul_h_2c (N : Num n c c' k m) (hg2 : D.r (D.r (false, 0)) = (false, 0))
    (b : Bool) (i : ZMod n) :
    D.mul (false, 0) (b, i + (c + c)) = D.mul (false, 0) (b, i) := by
  rcases N.hc' with h | h
  · have h1 := D.mul_h_T2 hg2 b i
    have e : i + c' + c' = i + (c + c) := by rw [h]; ring
    rwa [e] at h1
  · have h1 := D.mul_h_T2 hg2 b (i + (c + c))
    have e : i + (c + c) + c' + c' = i := by rw [h]; ring
    rw [e] at h1
    exact h1.symm

theorem mul_h_2c' (N : Num n c c' k m) (hg2 : D.r (D.r (false, 0)) = (false, 0))
    (b : Bool) (i δ : ZMod n) (hδ : δ = 1 ∨ δ = -1) :
    D.mul (false, 0) (b, i + (c + c) * δ) = D.mul (false, 0) (b, i) := by
  rcases hδ with rfl | rfl
  · rw [_root_.mul_one]; exact D.mul_h_2c N hg2 b i
  · have h1 := D.mul_h_2c N hg2 b (i + (c + c) * -1)
    have e : i + (c + c) * -1 + (c + c) = i := by ring
    rw [e] at h1
    exact h1.symm

/-- `h · h^t = h^{t+1}` (with `h^t = s^t e`). -/
theorem mul_h_spow (t : ℕ) :
    D.mul (false, 0) (D.s^[t] (true, 0)) = D.s^[t + 1] (true, 0) := by
  rw [D.mul_s_iter, D.mul_one, Function.iterate_succ_apply]
  congr 1
  exact (D.one_mul _).symm

/-- Step 4: every inner vertex is moved by `r` along its inner rim. -/
theorem r_inner [NeZero n] (N : Num n c c' k m) (hg2 : D.r (D.r (false, 0)) = (false, 0))
    (i : ZMod n) : D.r (true, i) = (true, i + c) ∨ D.r (true, i) = (true, i - c) := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  -- (4a) `s` rotates the inner rim through `v_i`
  have hrot : ∃ ν : ZMod n, (ν = 1 ∨ ν = -1) ∧
      ∀ z : ZMod n, D.s (true, i + z * c) = (true, i + z * c + ν * c) := by
    rcases D.covI i with h | h | h | h
    · exact absurd h hc1
    · have h2 := shift_c N.hc' D.r_shift h (-1)
      have e1 : i + c + (-1 : ZMod n) * c = i := by ring
      have e2 : i + (-1 : ZMod n) * c = i - c := by ring
      rw [e1, e2] at h2
      exact absurd h2 hc2
    · refine ⟨1, Or.inl rfl, fun z => ?_⟩
      have h2 := shift_c N.hc' D.s_shift h z
      rw [h2]; congr 1; ring
    · refine ⟨-1, Or.inr rfl, fun z => ?_⟩
      have h2 := shift_c N.hc' D.s_shift h (z - 1)
      have e1 : i + c + (z - 1) * c = i + z * c := by ring
      rw [e1] at h2
      rw [h2]; congr 1; ring
  obtain ⟨ν, hν, hs⟩ := hrot
  have hsit : ∀ t : ℕ, D.s^[t] (true, i) = (true, i + (t : ZMod n) * (ν * c)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      have h3 := hs ((t : ZMod n) * ν)
      have e1 : i + (t : ZMod n) * ν * c = i + (t : ZMod n) * (ν * c) := by ring
      rw [e1] at h3
      rw [h3]; congr 1; push_cast; ring
  have hmulv : ∀ t : ℕ,
      D.mul (true, i) (D.s^[t] (true, 0)) = (true, i + (t : ZMod n) * (ν * c)) := by
    intro t
    rw [D.mul_s_iter, D.mul_one, hsit]
  have hνc : ν * c ≠ 0 := by
    rcases hν with rfl | rfl
    · rw [_root_.one_mul]; exact N.hc0
    · intro h; exact N.hc0 (by linear_combination -h)
  have hνc2 : ν * c + ν * c ≠ 0 := by
    rcases hν with rfl | rfl
    · intro h; exact N.h2c (by linear_combination h)
    · intro h; exact N.h2c (by linear_combination -h)
  have nostall : ∀ t : ℕ, D.s^[t + 1] (true, 0) ≠ D.s^[t] (true, 0) := by
    intro t h
    have h1 := hmulv (t + 1)
    rw [h, hmulv] at h1
    simp only [Prod.mk.injEq, true_and] at h1
    exact hνc (by push_cast at h1; linear_combination -h1)
  have noback : ∀ t : ℕ, D.s^[t + 2] (true, 0) ≠ D.s^[t] (true, 0) := by
    intro t h
    have h1 := hmulv (t + 2)
    rw [h, hmulv] at h1
    simp only [Prod.mk.injEq, true_and] at h1
    exact hνc2 (by push_cast at h1; linear_combination -h1)
  have hp1 : D.s^[1] (true, 0) = (false, 0) := by
    show D.mul (true, 0) (false, 0) = (false, 0)
    rw [D.one_mul]
  have hp2 : ∃ θ : ZMod n, (θ = 1 ∨ θ = -1) ∧ D.s^[2] (true, 0) = (false, θ) := by
    have e : D.s^[2] (true, 0) = D.s (false, 0) := by
      rw [Function.iterate_succ_apply', hp1]
    rcases D.near_s_outer 0 with h | h | h | h
    · exact absurd (show D.s^[1 + 1] (true, 0) = D.s^[1] (true, 0) by rw [e, h, hp1]) (nostall 1)
    · exact ⟨1, Or.inl rfl, by rw [e, h, zero_add]⟩
    · exact ⟨-1, Or.inr rfl, by rw [e, h, zero_sub]⟩
    · exact absurd (show D.s^[0 + 2] (true, 0) = D.s^[0] (true, 0) by rw [e, h]; rfl) (noback 0)
  obtain ⟨θ, hθ, hp2⟩ := hp2
  have hhh : D.mul (false, 0) (false, 0) = (false, θ) := by
    have h1 := D.mul_h_spow 1
    rw [hp1] at h1
    rw [h1]; exact hp2
  by_cases hall : ∀ t : ℕ, D.s^[t + 1] (true, 0) = (false, (t : ZMod n) * θ)
  · -- the powers of `h` run around the outer rim
    have h1 := hall (2 * k)
    have h2 : D.s^[2 * k + 1 + 1] (true, 0) = (false, ((2 * k + 1 : ℕ) : ZMod n) * θ) :=
      hall (2 * k + 1)
    have h3 := D.mul_h_spow (2 * k + 1)
    rw [h1, h2] at h3
    have e : ((2 * k : ℕ) : ZMod n) * θ = 0 + (c + c) * θ := by
      push_cast; rw [N.hk]; ring
    rw [e, D.mul_h_2c' N hg2 false 0 θ hθ, hhh] at h3
    simp only [Prod.mk.injEq, true_and] at h3
    have h4 : (c + c) * θ = 0 := by
      have e2 : ((2 * k + 1 : ℕ) : ZMod n) * θ = (c + c) * θ + θ := by
        push_cast; rw [N.hk]; ring
      rw [e2] at h3
      linear_combination -h3
    rcases hθ with rfl | rfl
    · exact N.h2c (by linear_combination h4)
    · exact N.h2c (by linear_combination -h4)
  · -- the powers of `h` enter an inner rim
    rw [not_forall] at hall
    classical
    obtain ⟨j₁, hj₁, hmin⟩ : ∃ j₁ : ℕ, D.s^[j₁ + 1] (true, 0) ≠ (false, (j₁ : ZMod n) * θ) ∧
        ∀ t < j₁, D.s^[t + 1] (true, 0) = (false, (t : ZMod n) * θ) :=
      ⟨Nat.find hall, Nat.find_spec hall, fun t ht => not_not.mp (Nat.find_min hall ht)⟩
    have hj0 : j₁ ≠ 0 := by
      rintro rfl
      exact hj₁ (by rw [hp1]; simp)
    have hj1 : j₁ ≠ 1 := by
      rintro rfl
      exact hj₁ (by rw [hp2]; simp)
    obtain ⟨j, rfl⟩ : ∃ j, j₁ = j + 2 := ⟨j₁ - 2, by omega⟩
    have hA : D.s^[j + 2] (true, 0) = (false, ((j + 1 : ℕ) : ZMod n) * θ) :=
      hmin (j + 1) (by omega)
    have hB : D.s^[j + 1] (true, 0) = (false, (j : ZMod n) * θ) := hmin j (by omega)
    have e3 : D.s^[j + 2 + 1] (true, 0) = D.s (false, ((j + 1 : ℕ) : ZMod n) * θ) := by
      rw [Function.iterate_succ_apply', hA]
    have hC : D.s (false, ((j + 1 : ℕ) : ZMod n) * θ) = (true, ((j + 1 : ℕ) : ZMod n) * θ) := by
      rcases D.near_s_outer' (((j + 1 : ℕ) : ZMod n) * θ) θ hθ with h | h | h | h
      · exact absurd (show D.s^[j + 2 + 1] (true, 0) = D.s^[j + 2] (true, 0) by rw [e3, h, hA])
          (nostall (j + 2))
      · exact absurd (show D.s^[j + 2 + 1] (true, 0) = (false, ((j + 2 : ℕ) : ZMod n) * θ) by
          rw [e3, h]; congr 1; push_cast; ring) hj₁
      · exact absurd (show D.s^[j + 2 + 1] (true, 0) = D.s^[j + 1] (true, 0) by
          rw [e3, h, hB]; congr 1; push_cast; ring) (noback (j + 1))
      · exact h
    have e4 : D.s^[j + 2 + 1 + 1] (true, 0) = D.s (true, ((j + 1 : ℕ) : ZMod n) * θ) := by
      rw [Function.iterate_succ_apply', e3, hC]
    have hD : ∃ ν' : ZMod n, (ν' = 1 ∨ ν' = -1) ∧
        D.s (true, ((j + 1 : ℕ) : ZMod n) * θ)
          = (true, ((j + 1 : ℕ) : ZMod n) * θ + ν' * c) := by
      rcases D.near_s_inner (((j + 1 : ℕ) : ZMod n) * θ) with h | h | h | h
      · exact absurd (show D.s^[j + 2 + 1 + 1] (true, 0) = D.s^[j + 2 + 1] (true, 0) by
          rw [e4, h, e3, hC]) (nostall (j + 2 + 1))
      · exact ⟨1, Or.inl rfl, by rw [h, _root_.one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [h]; congr 1; ring⟩
      · exact absurd (show D.s^[j + 2 + 1 + 1] (true, 0) = D.s^[j + 2] (true, 0) by
          rw [e4, h, hA]) (noback (j + 2))
    obtain ⟨ν', hν', hD⟩ := hD
    have hprop := fun z : ZMod n => shift_c N.hc' D.s_shift hD z
    have e5 : D.s^[j + 2 + 1 + 1 + 1] (true, 0)
        = (true, ((j + 1 : ℕ) : ZMod n) * θ + ν' * c + ν' * c) := by
      rw [Function.iterate_succ_apply', e4, hD]
      exact hprop ν'
    have e6 : D.s^[j + 2 + 1 + 1 + 1 + 1] (true, 0)
        = (true, ((j + 1 : ℕ) : ZMod n) * θ + ν' * c + ν' * c + ν' * c) := by
      rw [Function.iterate_succ_apply', e5]
      have h3 := hprop (ν' + ν')
      have e : ((j + 1 : ℕ) : ZMod n) * θ + (ν' + ν') * c
          = ((j + 1 : ℕ) : ZMod n) * θ + ν' * c + ν' * c := by ring
      rw [e] at h3
      rw [h3]; congr 1; ring
    have m1 := D.mul_h_spow (j + 2 + 1)
    have m2 := D.mul_h_spow (j + 2 + 1 + 1 + 1)
    rw [e3, hC, e4, hD] at m1
    rw [e5, e6] at m2
    have e7 : ((j + 1 : ℕ) : ZMod n) * θ + ν' * c + ν' * c
        = ((j + 1 : ℕ) : ZMod n) * θ + (c + c) * ν' := by ring
    rw [e7, D.mul_h_2c' N hg2 true _ ν' hν', m1] at m2
    simp only [Prod.mk.injEq, true_and] at m2
    have h4 : (c + c) * ν' = 0 := by linear_combination -m2
    rcases hν' with rfl | rfl
    · exact N.h2c (by linear_combination h4)
    · exact N.h2c (by linear_combination -h4)

/-- No value of `s` is an inner vertex. -/
theorem s_ne_inner [NeZero n] (N : Num n c c' k m) (hg2 : D.r (D.r (false, 0)) = (false, 0))
    (x : Bool × ZMod n) (i : ZMod n) : D.s x ≠ (true, i) := by
  intro hx
  have h1 := D.r_r_s hg2 x
  rw [hx] at h1
  rcases D.r_inner N hg2 i with h | h
  · have h2 := shift_c N.hc' D.r_shift h 1
    have e : i + (1 : ZMod n) * c = i + c := by ring
    rw [e] at h2
    rw [h, h2] at h1
    simp only [Prod.mk.injEq, true_and] at h1
    exact N.h2c (by linear_combination h1)
  · have h2 := shift_c N.hc' D.r_shift h (-1)
    have e : i + (-1 : ZMod n) * c = i - c := by ring
    rw [e] at h2
    rw [h, h2] at h1
    simp only [Prod.mk.injEq, true_and] at h1
    exact N.h2c (by linear_combination -h1)

/-- Step 5: `s v_i = u_i`. -/
theorem s_inner [NeZero n] (N : Num n c c' k m) (hg2 : D.r (D.r (false, 0)) = (false, 0))
    (i : ZMod n) : D.s (true, i) = (false, i) := by
  rcases D.covS i with h | h | h | h
  · have hb := D.r_spoke_back N h
    rcases D.r_inner N hg2 i with h3 | h3 <;> rw [h3] at hb <;> simp at hb
  · rcases D.r_inner N hg2 i with h3 | h3 <;> rw [h3] at h <;> simp at h
  · exact absurd h (D.s_ne_inner N hg2 _ _)
  · exact h

theorem s_outer [NeZero n] (N : Num n c c' k m) (hg2 : D.r (D.r (false, 0)) = (false, 0))
    (x : Bool × ZMod n) : ∃ j, D.s x = (false, j) := by
  rcases hx : D.s x with ⟨b, j⟩
  cases b
  · exact ⟨j, rfl⟩
  · exact absurd hx (D.s_ne_inner N hg2 x j)

/-- (5a) every left multiplication maps outer vertices to outer vertices. -/
theorem mul_outer [NeZero n] (N : Num n c c' k m) (hg2 : D.r (D.r (false, 0)) = (false, 0))
    (z : Bool × ZMod n) (i : ZMod n) : ∃ j, D.mul z (false, i) = (false, j) := by
  rw [← D.s_inner N hg2 i, D.mul_s]
  exact D.s_outer N hg2 _

theorem r_outer_cases [NeZero n] (N : Num n c c' k m)
    (hg2 : D.r (D.r (false, 0)) = (false, 0)) (i : ZMod n) :
    D.r (false, i) = (false, i) ∨ D.r (false, i) = (false, i + 1) ∨
      D.r (false, i) = (false, i - 1) := by
  rcases D.near_r_outer i with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exfalso
    have hb := D.r_spoke_back N h
    rcases D.r_inner N hg2 i with h3 | h3 <;> rw [h3] at hb <;> simp at hb

theorem s_outer_cases [NeZero n] (N : Num n c c' k m)
    (hg2 : D.r (D.r (false, 0)) = (false, 0)) (i : ZMod n) :
    D.s (false, i) = (false, i) ∨ D.s (false, i) = (false, i + 1) ∨
      D.s (false, i) = (false, i - 1) := by
  rcases D.near_s_outer i with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact absurd h (D.s_ne_inner N hg2 _ _)

/-- Step 6: `λ_{v_i}` acts on the outer rim as `u_j ↦ u_{i + σ j}`. -/
theorem mul_inner_outer [NeZero n] (N : Num n c c' k m)
    (hg2 : D.r (D.r (false, 0)) = (false, 0)) (i : ZMod n) :
    ∃ σ : ZMod n, (σ = 1 ∨ σ = -1) ∧
      ∀ j : ZMod n, D.mul (true, i) (false, j) = (false, i + σ * j) := by
  -- the index function of `λ_{v_i}` on outer vertices
  obtain ⟨f, hf⟩ : ∃ f : ZMod n → ZMod n, ∀ j, D.mul (true, i) (false, j) = (false, f j) := by
    refine ⟨fun j => (D.mul (true, i) (false, j)).2, fun j => ?_⟩
    obtain ⟨j', hj'⟩ := D.mul_outer N hg2 (true, i) j
    simp only [hj']
  -- twisted equivariance w.r.t. the rotation by `c'`
  have hT : (∀ j, f (j + c') = f j + c') ∨ (∀ j, f (j + c') = f j - c') := by
    have hri : D.r (true, i) = (true, i + c') ∨ D.r (true, i) = (true, i - c') := by
      rcases D.r_inner N hg2 i with h | h <;> rcases N.hc' with h' | h'
      · left; rw [h, h']
      · right; rw [h, h']; congr 1; ring
      · right; rw [h, h']
      · left; rw [h, h']; congr 1; ring
    have hkey : ∀ j, D.mul (true, i) (false, j + c') = D.mul (D.r (true, i)) (false, j) := by
      intro j
      have h1 : ((false, j + c') : Bool × ZMod n) = D.mul D.g (false, j) := by rw [D.g_mul]
      rw [h1, ← D.assoc]
      rfl
    rcases hri with h | h
    · left
      intro j
      have h1 := hkey j
      have h2 : ((true, i + c') : Bool × ZMod n) = D.mul D.g (true, i) := by rw [D.g_mul]
      rw [h, h2, D.assoc, hf, hf, D.g_mul] at h1
      simpa using h1
    · right
      intro j
      have h1 := hkey j
      rw [h, hf] at h1
      -- `g · (v_{i-c'} · u_j) = v_i · u_j`
      have h2 : D.mul D.g (D.mul (true, i - c') (false, j)) = D.mul (true, i) (false, j) := by
        rw [← D.assoc, D.g_mul, sub_add_cancel]
      rw [← h1, D.g_mul, hf] at h2
      simp only [Prod.mk.injEq, true_and] at h2
      linear_combination h2
  have hTc : ∃ σ : ZMod n, (σ = 1 ∨ σ = -1) ∧ ∀ j, f (j + c) = f j + σ * c := by
    rcases hT with h | h <;> rcases N.hc' with h' | h'
    · refine ⟨1, Or.inl rfl, fun j => ?_⟩
      have h1 := h j
      rw [h'] at h1
      rw [h1]; ring
    · refine ⟨1, Or.inl rfl, fun j => ?_⟩
      have h1 := h (j + c)
      have e : j + c + c' = j := by rw [h']; ring
      rw [e, h'] at h1
      linear_combination -h1
    · refine ⟨-1, Or.inr rfl, fun j => ?_⟩
      have h1 := h j
      rw [h'] at h1
      rw [h1]; ring
    · refine ⟨-1, Or.inr rfl, fun j => ?_⟩
      have h1 := h (j + c)
      have e : j + c + c' = j := by rw [h']; ring
      rw [e, h'] at h1
      linear_combination -h1
  obtain ⟨σ, hσ, hfc⟩ := hTc
  -- one step along the outer rim changes `f` by at most one
  have hloc : ∀ (φ : Bool × ZMod n → Bool × ZMod n),
      (∀ a, φ (false, a) = (false, a) ∨ φ (false, a) = (false, a + 1) ∨
        φ (false, a) = (false, a - 1)) →
      (∀ x, D.mul (true, i) (φ x) = φ (D.mul (true, i) x)) →
      ∀ j j', φ (false, j) = (false, j') → f j' = f j ∨ f j' = f j + 1 ∨ f j' = f j - 1 := by
    intro φ hφ hcomm j j' hjj'
    have h1 := hcomm (false, j)
    rw [hjj', hf, hf] at h1
    rcases hφ (f j) with h | h | h <;> rw [h] at h1 <;>
      simp only [Prod.mk.injEq, true_and] at h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h1)
  have hstep : ∀ j, ∃ δ : ℤ, (δ = 0 ∨ δ = 1 ∨ δ = -1) ∧ f (j + 1) = f j + (δ : ZMod n) := by
    intro j
    have hr := hloc D.r (D.r_outer_cases N hg2) (fun x => D.mul_r _ x)
    have hs := hloc D.s (D.s_outer_cases N hg2) (fun x => D.mul_s _ x)
    have fwd : (f (j + 1) = f j ∨ f (j + 1) = f j + 1 ∨ f (j + 1) = f j - 1) →
        ∃ δ : ℤ, (δ = 0 ∨ δ = 1 ∨ δ = -1) ∧ f (j + 1) = f j + (δ : ZMod n) := by
      rintro (h | h | h)
      · exact ⟨0, Or.inl rfl, by rw [h]; simp⟩
      · exact ⟨1, Or.inr (Or.inl rfl), by rw [h]; simp⟩
      · exact ⟨-1, Or.inr (Or.inr rfl), by rw [h]; push_cast; ring⟩
    have bwd : (f j = f (j + 1) ∨ f j = f (j + 1) + 1 ∨ f j = f (j + 1) - 1) →
        ∃ δ : ℤ, (δ = 0 ∨ δ = 1 ∨ δ = -1) ∧ f (j + 1) = f j + (δ : ZMod n) := by
      rintro (h | h | h)
      · exact ⟨0, Or.inl rfl, by rw [h]; simp⟩
      · exact ⟨-1, Or.inr (Or.inr rfl), by rw [h]; push_cast; ring⟩
      · exact ⟨1, Or.inr (Or.inl rfl), by rw [h]; push_cast; ring⟩
    rcases D.covO j with h | h | h | h
    · exact fwd (hr _ _ h)
    · exact bwd (hr _ _ h)
    · exact fwd (hs _ _ h)
    · exact bwd (hs _ _ h)
  -- walk bound
  have hwalk : ∀ (t : ℕ) (j : ZMod n), ∃ a : ℤ, -(t : ℤ) ≤ a ∧ a ≤ t ∧
      f (j + (t : ZMod n)) = f j + (a : ZMod n) := by
    intro t
    induction t with
    | zero => intro j; exact ⟨0, by simp, by simp, by simp⟩
    | succ t ih =>
      intro j
      obtain ⟨a, ha1, ha2, ha⟩ := ih j
      obtain ⟨δ, hδ, hd⟩ := hstep (j + (t : ZMod n))
      refine ⟨a + δ, ?_, ?_, ?_⟩
      · push_cast; rcases hδ with rfl | rfl | rfl <;> omega
      · push_cast; rcases hδ with rfl | rfl | rfl <;> omega
      · have e : j + ((t + 1 : ℕ) : ZMod n) = j + (t : ZMod n) + 1 := by push_cast; ring
        rw [e, hd, ha]; push_cast; ring
  -- every step is exactly `σ`
  have hfirst : ∀ j, f (j + 1) = f j + σ := by
    intro j
    obtain ⟨δ, hδ, hd⟩ := hstep j
    obtain ⟨a, ha1, ha2, ha⟩ := hwalk (k - 1) (j + 1)
    have hk1 : ((k - 1 : ℕ) : ZMod n) = (k : ZMod n) - 1 := by
      rw [Nat.cast_sub N.hk0]; simp
    have e : j + 1 + ((k - 1 : ℕ) : ZMod n) = j + c := by rw [hk1, N.hk]; ring
    rw [e, hfc, hd] at ha
    have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by
      rw [Nat.cast_sub N.hk0]; simp
    rw [hcast] at ha1 ha2
    have hkn : (2 * (k : ℤ)) < (n : ℤ) := by exact_mod_cast N.hkn
    have hk0 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast N.hk0
    rcases hσ with rfl | rfl
    · -- σ = 1
      have h0 : (((k : ℤ) - δ - a : ℤ) : ZMod n) = 0 := by
        push_cast; rw [N.hk]; linear_combination ha
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      have h1 : (k : ℤ) - δ - a = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd h0
        rw [abs_lt]
        rcases hδ with rfl | rfl | rfl <;> constructor <;> omega
      have h2 : δ = 1 := by rcases hδ with rfl | rfl | rfl <;> omega
      rw [hd, h2]; simp
    · -- σ = -1
      have h0 : ((-(k : ℤ) - δ - a : ℤ) : ZMod n) = 0 := by
        push_cast; rw [N.hk]; linear_combination ha
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      have h1 : -(k : ℤ) - δ - a = 0 := by
        apply Int.eq_zero_of_abs_lt_dvd h0
        rw [abs_lt]
        rcases hδ with rfl | rfl | rfl <;> constructor <;> omega
      have h2 : δ = -1 := by rcases hδ with rfl | rfl | rfl <;> omega
      rw [hd, h2]; push_cast; ring
  have hf0 : f 0 = i := by
    have h1 := hf 0
    have h2 : D.mul (true, i) (false, 0) = (false, i) := D.s_inner N hg2 i
    rw [h2] at h1
    simp only [Prod.mk.injEq, true_and] at h1
    exact h1.symm
  have hnat : ∀ t : ℕ, f (t : ZMod n) = i + σ * (t : ZMod n) := by
    intro t
    induction t with
    | zero => simp [hf0]
    | succ t ih =>
      have e : ((t + 1 : ℕ) : ZMod n) = (t : ZMod n) + 1 := by push_cast; ring
      rw [e, hfirst, ih]; ring
  refine ⟨σ, hσ, fun j => ?_⟩
  have h1 := hnat j.val
  rw [ZMod.natCast_zmod_val] at h1
  rw [hf, h1]

/-- Step 7: at every outer vertex `r` and `s` move in opposite directions along the rim. -/
theorem rim [NeZero n] (N : Num n c c' k m) (ε : ZMod n) (hε : ε = 1 ∨ ε = -1)
    (hr0 : D.r (false, 0) = (false, ε)) (hrε : D.r (false, ε) = (false, 0)) (i : ZMod n) :
    (D.r (false, i) = (false, i + 1) ∧ D.s (false, i) = (false, i - 1)) ∨
    (D.r (false, i) = (false, i - 1) ∧ D.s (false, i) = (false, i + 1)) := by
  have hg2 : D.r (D.r (false, 0)) = (false, 0) := by rw [hr0, hrε]
  have hinj := D.r_inj
  have h11 : (1 : ZMod n) ≠ -1 := fun h => N.h2 (by linear_combination h)
  obtain ⟨θ, hθ⟩ : ∃ θ : ZMod n, D.s (false, 0) = (false, θ) := D.s_outer N hg2 _
  -- shape at an arbitrary outer vertex
  have hP : ∀ a : ZMod n, ∃ σ : ZMod n, (σ = 1 ∨ σ = -1) ∧
      D.r (false, a) = (false, a + σ * ε) ∧ D.s (false, a) = (false, a + σ * θ) := by
    intro a
    obtain ⟨σ, hσ, hm⟩ := D.mul_inner_outer N hg2 a
    have h0 : D.mul (true, a) (false, 0) = (false, a) := by
      rw [hm]; congr 1; ring
    refine ⟨σ, hσ, ?_, ?_⟩
    · rw [← h0, ← D.mul_r, hr0, hm]
    · rw [← h0, ← D.mul_s, hθ, hm]
  -- `θ = -ε`
  have hθε : θ = -ε := by
    rcases hε with rfl | rfl
    · have h0 := D.covO (-1)
      have e : (-1 : ZMod n) + 1 = 0 := by ring
      rw [e] at h0
      have hno : D.r (false, -1) ≠ (false, 0) := by
        intro h
        have h1 := hinj (h.trans hrε.symm)
        simp only [Prod.mk.injEq, true_and] at h1
        exact h11 h1.symm
      rcases h0 with h | h | h | h
      · exact absurd h hno
      · rw [hr0] at h
        simp only [Prod.mk.injEq, true_and] at h
        exact absurd h h11
      · obtain ⟨σ, hσ, h1, h2⟩ := hP (-1)
        rcases hσ with rfl | rfl
        · exfalso; apply hno; rw [h1]; congr 1; ring
        · rw [h2] at h
          simp only [Prod.mk.injEq, true_and] at h
          linear_combination -h
      · rw [hθ] at h
        simp only [Prod.mk.injEq, true_and] at h
        exact h
    · have h0 := D.covO 0
      rw [zero_add] at h0
      have hno : D.r (false, 1) ≠ (false, 0) := by
        intro h
        have h1 := hinj (h.trans hrε.symm)
        simp only [Prod.mk.injEq, true_and] at h1
        exact h11 h1
      rcases h0 with h | h | h | h
      · rw [hr0] at h
        simp only [Prod.mk.injEq, true_and] at h
        exact absurd h.symm h11
      · exact absurd h hno
      · rw [hθ] at h
        simp only [Prod.mk.injEq, true_and] at h
        rw [h]; ring
      · obtain ⟨σ, hσ, h1, h2⟩ := hP 1
        rcases hσ with rfl | rfl
        · exfalso; apply hno; rw [h1]; congr 1; ring
        · rw [h2] at h
          simp only [Prod.mk.injEq, true_and] at h
          linear_combination -h
  obtain ⟨σ, hσ, h1, h2⟩ := hP i
  rw [hθε] at h2
  rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl
  · left; exact ⟨by rw [h1]; congr 1; ring, by rw [h2]; congr 1; ring⟩
  · right; exact ⟨by rw [h1]; congr 1; ring, by rw [h2]; congr 1; ring⟩
  · right; exact ⟨by rw [h1]; congr 1; ring, by rw [h2]; congr 1; ring⟩
  · left; exact ⟨by rw [h1]; congr 1; ring, by rw [h2]; congr 1; ring⟩

/-- Step 8: the final contradiction. -/
theorem final [NeZero n] (N : Num n c c' k m) (ε : ZMod n) (hε : ε = 1 ∨ ε = -1)
    (hr0 : D.r (false, 0) = (false, ε)) (hrε : D.r (false, ε) = (false, 0)) : False := by
  have hg2 : D.r (D.r (false, 0)) = (false, 0) := by rw [hr0, hrε]
  have hrim := D.rim N ε hε hr0 hrε
  have hinj := D.r_inj
  have h11 : (1 : ZMod n) ≠ -1 := fun h => N.h2 (by linear_combination h)
  -- iterating `s ∘ r` from an outer vertex moves two steps at a time
  have hq : ∀ (i τ : ZMod n), (τ = 1 ∨ τ = -1) → D.r (false, i) = (false, i + τ) →
      ∀ t : ℕ, (fun x => D.s (D.r x))^[t] (false, i) = (false, i + (t : ZMod n) * (τ + τ)) ∧
        D.r (false, i + (t : ZMod n) * (τ + τ)) = (false, i + (t : ZMod n) * (τ + τ) + τ) := by
    intro i τ hτ hri t
    induction t with
    | zero =>
      refine ⟨by simp, ?_⟩
      have e : i + ((0 : ℕ) : ZMod n) * (τ + τ) = i := by simp
      rw [e]; exact hri
    | succ t ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hback : D.r (false, i + (t : ZMod n) * (τ + τ) + τ)
          = (false, i + (t : ZMod n) * (τ + τ)) := by
        have h1 := D.r_r_outer N (i + (t : ZMod n) * (τ + τ))
        rw [ih2] at h1
        exact h1
      have hs1 : D.s (false, i + (t : ZMod n) * (τ + τ) + τ)
          = (false, i + (t : ZMod n) * (τ + τ) + τ + τ) := by
        rcases hrim (i + (t : ZMod n) * (τ + τ) + τ) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hback] at h1
          simp only [Prod.mk.injEq, true_and] at h1
          have hτ' : τ = -1 := by linear_combination -h1
          rw [h2]; congr 1; rw [hτ']; ring
        · rw [hback] at h1
          simp only [Prod.mk.injEq, true_and] at h1
          have hτ' : τ = 1 := by linear_combination -h1
          rw [h2]; congr 1; rw [hτ']
      have e : i + ((t + 1 : ℕ) : ZMod n) * (τ + τ) = i + (t : ZMod n) * (τ + τ) + τ + τ := by
        push_cast; ring
      rw [e]
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', ih1]
        show D.s (D.r (false, i + (t : ZMod n) * (τ + τ))) = _
        rw [ih2, hs1]
      · have hne : D.r (false, i + (t : ZMod n) * (τ + τ) + τ + τ)
            ≠ (false, i + (t : ZMod n) * (τ + τ) + τ) := by
          intro h
          have h1 := hinj (h.trans ih2.symm)
          simp only [Prod.mk.injEq, true_and] at h1
          have h2 : τ + τ = 0 := by linear_combination h1
          rcases hτ with rfl | rfl
          · exact N.h2 h2
          · exact N.h2 (by linear_combination -h2)
        rcases hrim (i + (t : ZMod n) * (τ + τ) + τ + τ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases hτ with rfl | rfl
        · exact h1
        · exfalso; apply hne; rw [h1]; congr 1; ring
        · exfalso; apply hne; rw [h1]; congr 1; ring
        · rw [h1]; congr 1; ring
  -- `λ_h` commutes with `s ∘ r`
  have hcomm : ∀ (t : ℕ) (x : Bool × ZMod n),
      D.mul (false, 0) ((fun x => D.s (D.r x))^[t] x)
        = (fun x => D.s (D.r x))^[t] (D.mul (false, 0) x) := by
    intro t
    induction t with
    | zero => intro x; rfl
    | succ t ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
      show (fun x => D.s (D.r x))^[t] (D.mul (false, 0) (D.s (D.r x))) = _
      rw [D.mul_s, D.mul_r]
  -- `h · h = u_{-ε}`
  have hhh : D.mul (false, 0) (false, 0) = (false, -ε) := by
    show D.s (false, 0) = (false, -ε)
    rcases hrim 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hr0] at h1
      simp only [Prod.mk.injEq, true_and] at h1
      rw [h2, h1]; congr 1; ring
    · rw [hr0] at h1
      simp only [Prod.mk.injEq, true_and] at h1
      rw [h2, h1]; congr 1; ring
  -- `r u_{-ε} = u_{-2ε}`
  have hrneg : D.r (false, -ε) = (false, -ε + -ε) := by
    have hne : D.r (false, -ε) ≠ (false, 0) := by
      intro h
      have h1 := hinj (h.trans hrε.symm)
      simp only [Prod.mk.injEq, true_and] at h1
      rcases hε with rfl | rfl
      · exact h11 h1.symm
      · exact h11 (by linear_combination h1)
    rcases hrim (-ε) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hε with rfl | rfl
    · exfalso; apply hne; rw [h1]; congr 1; ring
    · rw [h1]; congr 1; ring
    · rw [h1]; congr 1; ring
    · exfalso; apply hne; rw [h1]; congr 1; ring
  have hr0' : D.r (false, 0) = (false, 0 + ε) := by rw [zero_add]; exact hr0
  have hneg : (-ε = 1 ∨ -ε = -1) := by
    rcases hε with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (by ring)
  have w1 := (hq 0 ε hε hr0' k).1
  have w2 := (hq (-ε) (-ε) hneg hrneg k).1
  have h3 := hcomm k (false, 0)
  rw [w1, hhh, w2] at h3
  have e : (0 : ZMod n) + (k : ZMod n) * (ε + ε) = 0 + (c + c) * ε := by rw [N.hk]; ring
  rw [e, D.mul_h_2c' N hg2 false 0 ε hε, hhh] at h3
  simp only [Prod.mk.injEq, true_and] at h3
  have h4 : (c + c) * ε = 0 := by rw [← N.hk]; linear_combination h3
  rcases hε with rfl | rfl
  · exact N.h2c (by linear_combination h4)
  · exact N.h2c (by linear_combination -h4)

/-- **Core theorem.**  The configuration of Lemma 3.16(e) is contradictory. -/
theorem contradiction [NeZero n] (D : Data n c c') (N : Num n c c' k m) : False := by
  obtain ⟨ε, hε, hr0, hrε⟩ := D.step3 N
  exact D.final N ε hε hr0 hrε

end Data

/-! ### Bridge to the frozen vocabulary (`genPetersen`, `monoidCayleyGraph`) -/

section bridge

variable [NeZero n]

/-- `ZMod n → Fin n` -/
def toF (z : ZMod n) : Fin n := ⟨z.val, ZMod.val_lt z⟩

/-- `Fin n → ZMod n` -/
def toZ (i : Fin n) : ZMod n := (i.val : ZMod n)

theorem toZ_toF (z : ZMod n) : toZ (toF z) = z := ZMod.natCast_zmod_val z

theorem toF_toZ (i : Fin n) : toF (toZ i) = i := by
  apply Fin.ext
  show ((i.val : ℕ) : ZMod n).val = i.val
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]

/-- index-form vertex ↦ vertex of `genPetersen` (indices shifted by the base point `j₀`) -/
def toV (j₀ : ZMod n) (x : Bool × ZMod n) : GPVert n := (x.1, toF (x.2 + j₀))

/-- vertex of `genPetersen` ↦ index-form vertex (indices shifted back by `j₀`) -/
def ofV (j₀ : ZMod n) (p : GPVert n) : Bool × ZMod n := (p.1, toZ p.2 - j₀)

theorem ofV_toV (j₀ : ZMod n) (x : Bool × ZMod n) : ofV j₀ (toV j₀ x) = x := by
  obtain ⟨b, i⟩ := x
  show ((b, toZ (toF (i + j₀)) - j₀) : Bool × ZMod n) = (b, i)
  rw [toZ_toF, add_sub_cancel_right]

theorem toV_ofV (j₀ : ZMod n) (p : GPVert n) : toV j₀ (ofV j₀ p) = p := by
  obtain ⟨b, i⟩ := p
  show ((b, toF (toZ i - j₀ + j₀)) : GPVert n) = (b, i)
  rw [sub_add_cancel, toF_toZ]

theorem toV_injective (j₀ : ZMod n) :
    Function.Injective (toV j₀ : Bool × ZMod n → GPVert n) :=
  Function.LeftInverse.injective (ofV_toV j₀)

omit [NeZero n] in
theorem near_of_adj (j₀ : ZMod n) {k : ℕ} {p q : GPVert n} (h : (genPetersen n k).Adj p q) :
    Near (k : ZMod n) (ofV j₀ p) (ofV j₀ q) := by
  obtain ⟨bp, ip⟩ := p
  obtain ⟨bq, iq⟩ := q
  obtain ⟨_, h⟩ := h
  cases bp <;> cases bq
  · have h' : (ip.val + 1) % n = iq.val ∨ (iq.val + 1) % n = ip.val := h
    show ((false, toZ iq - j₀) : Bool × ZMod n) = (false, toZ ip - j₀) ∨
      ((false, toZ iq - j₀) : Bool × ZMod n) = (false, toZ ip - j₀ + 1) ∨
      ((false, toZ iq - j₀) : Bool × ZMod n) = (false, toZ ip - j₀ - 1) ∨
      ((false, toZ iq - j₀) : Bool × ZMod n) = (true, toZ ip - j₀)
    rcases h' with h1 | h1
    · right; left
      have hz : toZ iq = toZ ip + 1 := by
        show ((iq.val : ℕ) : ZMod n) = (ip.val : ZMod n) + 1
        rw [← h1, ZMod.natCast_mod]; push_cast; rfl
      rw [hz]; congr 1; ring
    · right; right; left
      have hz : toZ ip = toZ iq + 1 := by
        show ((ip.val : ℕ) : ZMod n) = (iq.val : ZMod n) + 1
        rw [← h1, ZMod.natCast_mod]; push_cast; rfl
      rw [hz]; congr 1; ring
  · have h' : ip = iq := h
    show ((true, toZ iq - j₀) : Bool × ZMod n) = (false, toZ ip - j₀) ∨
      ((true, toZ iq - j₀) : Bool × ZMod n) = (false, toZ ip - j₀ + 1) ∨
      ((true, toZ iq - j₀) : Bool × ZMod n) = (false, toZ ip - j₀ - 1) ∨
      ((true, toZ iq - j₀) : Bool × ZMod n) = (true, toZ ip - j₀)
    right; right; right
    rw [h']
  · have h' : ip = iq := h
    show ((false, toZ iq - j₀) : Bool × ZMod n) = (true, toZ ip - j₀) ∨
      ((false, toZ iq - j₀) : Bool × ZMod n) = (true, toZ ip - j₀ + (k : ZMod n)) ∨
      ((false, toZ iq - j₀) : Bool × ZMod n) = (true, toZ ip - j₀ - (k : ZMod n)) ∨
      ((false, toZ iq - j₀) : Bool × ZMod n) = (false, toZ ip - j₀)
    right; right; right
    rw [h']
  · have h' : (ip.val + k) % n = iq.val ∨ (iq.val + k) % n = ip.val := h
    show ((true, toZ iq - j₀) : Bool × ZMod n) = (true, toZ ip - j₀) ∨
      ((true, toZ iq - j₀) : Bool × ZMod n) = (true, toZ ip - j₀ + (k : ZMod n)) ∨
      ((true, toZ iq - j₀) : Bool × ZMod n) = (true, toZ ip - j₀ - (k : ZMod n)) ∨
      ((true, toZ iq - j₀) : Bool × ZMod n) = (false, toZ ip - j₀)
    rcases h' with h1 | h1
    · right; left
      have hz : toZ iq = toZ ip + (k : ZMod n) := by
        show ((iq.val : ℕ) : ZMod n) = (ip.val : ZMod n) + (k : ZMod n)
        rw [← h1, ZMod.natCast_mod]; push_cast; rfl
      rw [hz]; congr 1; ring
    · right; right; left
      have hz : toZ ip = toZ iq + (k : ZMod n) := by
        show ((ip.val : ℕ) : ZMod n) = (iq.val : ZMod n) + (k : ZMod n)
        rw [← h1, ZMod.natCast_mod]; push_cast; rfl
      rw [hz]; congr 1; ring

theorem adj_outer (j₀ : ZMod n) (k : ℕ) (h1 : (1 : ZMod n) ≠ 0) (i : ZMod n) :
    (genPetersen n k).Adj (toV j₀ (false, i)) (toV j₀ (false, i + 1)) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h2 := toV_injective j₀ h
    simp only [Prod.mk.injEq, true_and] at h2
    exact h1 (by linear_combination -h2)
  · show ((toF (i + j₀)).val + 1) % n = (toF (i + 1 + j₀)).val ∨
      ((toF (i + 1 + j₀)).val + 1) % n = (toF (i + j₀)).val
    left
    show ((i + j₀).val + 1) % n = (i + 1 + j₀).val
    rw [add_right_comm i 1 j₀, ZMod.val_add (i + j₀) 1, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]

theorem adj_inner (j₀ : ZMod n) (k : ℕ) (hk : (k : ZMod n) ≠ 0) (i : ZMod n) :
    (genPetersen n k).Adj (toV j₀ (true, i)) (toV j₀ (true, i + (k : ZMod n))) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h2 := toV_injective j₀ h
    simp only [Prod.mk.injEq, true_and] at h2
    exact hk (by linear_combination -h2)
  · show ((toF (i + j₀)).val + k) % n = (toF (i + (k : ZMod n) + j₀)).val ∨
      ((toF (i + (k : ZMod n) + j₀)).val + k) % n = (toF (i + j₀)).val
    left
    show ((i + j₀).val + k) % n = (i + (k : ZMod n) + j₀).val
    rw [add_right_comm i (k : ZMod n) j₀, ZMod.val_add (i + j₀) (k : ZMod n), ZMod.val_natCast,
      Nat.add_mod_mod]

theorem adj_spoke (j₀ : ZMod n) (k : ℕ) (i : ZMod n) :
    (genPetersen n k).Adj (toV j₀ (false, i)) (toV j₀ (true, i)) := by
  refine ⟨?_, ?_⟩
  · intro h
    have h2 := toV_injective j₀ h
    simp at h2
  · show toF (i + j₀) = toF (i + j₀)
    rfl

/-- Case (e) in index form with an arbitrary base point `j₀` is contradictory. -/
theorem bridge_aux {M : Type} [Monoid M] [DecidableEq M]
    {k : ℕ} (hk : 0 < k) (hkn : 2 * k < n) (hd : 1 < Nat.gcd n k)
    (g h : M) (φ : genPetersen n k ≃g monoidCayleyGraph ({g, h} : Finset M))
    (c : ℕ) (hc' : (c : ZMod n) = (k : ZMod n) ∨ (c : ZMod n) = -(k : ZMod n))
    (j₀ : ZMod n)
    (hφe : φ (toV j₀ (true, 0)) = 1) (hφh : φ (toV j₀ (false, 0)) = h)
    (hrot : ∀ (b : Bool) (z : ZMod n),
      g * φ (toV j₀ (b, z)) = φ (toV j₀ (b, z + (c : ZMod n)))) : False := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  -- numerical side conditions
  have h1 : (1 : ZMod n) ≠ 0 := by
    intro h0
    have h2 : ((1 : ℕ) : ZMod n) = 0 := by simpa using h0
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  have h2 : (1 : ZMod n) + 1 ≠ 0 := by
    intro h0
    have h3 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination h0
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd (by norm_num) h3
    omega
  have h2k : (k : ZMod n) + (k : ZMod n) ≠ 0 := by
    intro h0
    have h3 : ((k + k : ℕ) : ZMod n) = 0 := by push_cast; exact h0
    rw [ZMod.natCast_eq_zero_iff] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega
  have hk0 : (k : ZMod n) ≠ 0 := fun h0 => h2k (by rw [h0, add_zero])
  obtain ⟨n', hn'⟩ := Nat.gcd_dvd_left n k
  obtain ⟨k', hk'⟩ := Nat.gcd_dvd_right n k
  have hn'pos : 0 < n' := by
    rcases Nat.eq_zero_or_pos n' with h0 | h0
    · rw [h0, mul_zero] at hn'; omega
    · exact h0
  have hn'lt : n' < n := by
    have h3 : n' * 2 ≤ n' * Nat.gcd n k := Nat.mul_le_mul_left n' hd
    have h4 : n = n' * Nat.gcd n k := by rw [mul_comm]; exact hn'
    omega
  have hmc : ((n' : ℕ) : ZMod n) * (k : ZMod n) = 0 := by
    have h3 : ((n' * k : ℕ) : ZMod n) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      refine ⟨k', ?_⟩
      calc n' * k = n' * (Nat.gcd n k * k') := by rw [← hk']
        _ = (Nat.gcd n k * n') * k' := by ring
        _ = n * k' := by rw [← hn']
    push_cast at h3
    exact h3
  have hN : Num n (k : ZMod n) (c : ZMod n) k n' :=
    ⟨hc', h2k, h2, rfl, hkn, hk, hn'pos, hn'lt, hmc⟩
  -- the transported multiplication
  obtain ⟨mul, hmul⟩ : ∃ mul : Bool × ZMod n → Bool × ZMod n → Bool × ZMod n,
      ∀ x y, φ (toV j₀ (mul x y)) = φ (toV j₀ x) * φ (toV j₀ y) := by
    refine ⟨fun x y => ofV j₀ (φ.symm (φ (toV j₀ x) * φ (toV j₀ y))), fun x y => ?_⟩
    show φ (toV j₀ (ofV j₀ (φ.symm (φ (toV j₀ x) * φ (toV j₀ y))))) = _
    rw [toV_ofV, φ.apply_symm_apply]
  obtain ⟨gD, hgD⟩ : ∃ gD : Bool × ZMod n, φ (toV j₀ gD) = g :=
    ⟨ofV j₀ (φ.symm g), by rw [toV_ofV, φ.apply_symm_apply]⟩
  have hinj : ∀ x y : Bool × ZMod n, φ (toV j₀ x) = φ (toV j₀ y) → x = y :=
    fun x y hxy => toV_injective j₀ (φ.injective hxy)
  -- local moves
  have hnear : ∀ (x y : Bool × ZMod n) (a : M), a ∈ ({g, h} : Finset M) →
      φ (toV j₀ y) = φ (toV j₀ x) * a → Near (k : ZMod n) x y := by
    intro x y a ha hy
    by_cases hxy : x = y
    · subst hxy
      obtain ⟨b, i⟩ := x
      cases b
      · exact Or.inl rfl
      · exact Or.inl rfl
    · have hadj : (monoidCayleyGraph ({g, h} : Finset M)).Adj (φ (toV j₀ x)) (φ (toV j₀ y)) :=
        ⟨fun h0 => hxy (hinj x y h0), a, ha, Or.inl hy.symm⟩
      have h3 := near_of_adj j₀ (φ.map_rel_iff.mp hadj)
      rwa [ofV_toV, ofV_toV] at h3
  -- coverage
  have hcov : ∀ x y : Bool × ZMod n, (genPetersen n k).Adj (toV j₀ x) (toV j₀ y) →
      mul x gD = y ∨ mul y gD = x ∨ mul x (false, 0) = y ∨ mul y (false, 0) = x := by
    intro x y hxy
    obtain ⟨_, a, ha, h3⟩ := φ.map_rel_iff.mpr hxy
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> rcases h3 with h3 | h3
    · left; apply hinj; rw [hmul, hgD]; exact h3
    · right; left; apply hinj; rw [hmul, hgD]; exact h3
    · right; right; left; apply hinj; rw [hmul, hφh]; exact h3
    · right; right; right; apply hinj; rw [hmul, hφh]; exact h3
  -- assemble the data of case (e)
  have hD : Data n (k : ZMod n) (c : ZMod n) :=
    { mul := mul
      g := gD
      assoc := by
        intro x y z
        apply hinj
        rw [hmul, hmul, hmul, hmul, mul_assoc]
      one_mul := by
        intro x
        apply hinj
        rw [hmul, hφe, _root_.one_mul]
      mul_one := by
        intro x
        apply hinj
        rw [hmul, hφe, _root_.mul_one]
      g_mul := by
        intro b i
        apply hinj
        rw [hmul, hgD]
        exact hrot b i
      near_g := by
        intro x
        exact hnear x _ g (by simp) (by rw [hmul, hgD])
      near_h := by
        intro x
        exact hnear x _ h (by simp) (by rw [hmul, hφh])
      cov_outer := fun i => hcov _ _ (adj_outer j₀ k h1 i)
      cov_inner := fun i => hcov _ _ (adj_inner j₀ k hk0 i)
      cov_spoke := fun i => hcov _ _ (adj_spoke j₀ k i) }
  exact hD.contradiction hN

end bridge

end CaseE

/-- **Lemma 3.16(e) of García-Marco–Knauer can never occur.**
Let `gcd(n,k) ≥ 2`.  There is no monoid `M` with a connection set `C`, `|C| = 2`, whose Cayley
graph is (isomorphic via `φ` to) `G(n,k)` in such a way that left multiplication by some `g ∈ C`
is the rotation `α^c` with `c ≡ ± k (mod n)`
(i.e. `g * φ (b, i) = φ (b, i + c)` for all vertices `(b, i)`). -/
theorem lemma316e_impossible {M : Type} [Monoid M] [DecidableEq M]
    (n k : ℕ) (hk : 0 < k) (hkn : 2 * k < n) (hd : 1 < Nat.gcd n k)
    (C : Finset M) (hC : C.card = 2) (g : M) (hg : g ∈ C)
    (φ : genPetersen n k ≃g monoidCayleyGraph C)
    (c : ℕ) (hc : c % n = k % n ∨ (c + k) % n = 0) (hn : 0 < n)
    (hrot : ∀ (b : Bool) (i : Fin n),
      g * φ (b, i) = φ (b, ⟨(i.val + c) % n, Nat.mod_lt _ hn⟩)) : False := by
  have : NeZero n := ⟨hn.ne'⟩
  -- `C = {g, h}`
  obtain ⟨h, hgh, rfl⟩ : ∃ h, g ≠ h ∧ C = {g, h} := by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hC
    rw [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact ⟨b, hab, rfl⟩
    · exact ⟨a, hab.symm, Finset.pair_comm a g⟩
  -- numerics
  have hk0 : (k : ZMod n) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd hk h0
    omega
  have hc' : (c : ZMod n) = (k : ZMod n) ∨ (c : ZMod n) = -(k : ZMod n) := by
    rcases hc with h0 | h0
    · left; exact (ZMod.natCast_eq_natCast_iff' c k n).mpr h0
    · right
      have h3 : ((c + k : ℕ) : ZMod n) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_of_mod_eq_zero h0
      push_cast at h3
      linear_combination h3
  have hc0 : (c : ZMod n) ≠ 0 := by
    rcases hc' with h0 | h0 <;> rw [h0]
    · exact hk0
    · exact neg_ne_zero.mpr hk0
  -- the rotation hypothesis in index form, for any base point
  have hrotZ : ∀ (j₀ : ZMod n) (b : Bool) (z : ZMod n),
      g * φ (CaseE.toV j₀ (b, z)) = φ (CaseE.toV j₀ (b, z + (c : ZMod n))) := by
    intro j₀ b z
    have h3 := hrot b (CaseE.toF (z + j₀))
    have e : ((b, (⟨((CaseE.toF (z + j₀)).val + c) % n, Nat.mod_lt _ hn⟩ : Fin n)) : GPVert n)
        = CaseE.toV j₀ (b, z + (c : ZMod n)) := by
      show _ = ((b, CaseE.toF (z + (c : ZMod n) + j₀)) : GPVert n)
      congr 1
      apply Fin.ext
      show ((z + j₀).val + c) % n = (z + (c : ZMod n) + j₀).val
      rw [add_right_comm z (c : ZMod n) j₀, ZMod.val_add (z + j₀) (c : ZMod n), ZMod.val_natCast,
        Nat.add_mod_mod]
    rw [e] at h3
    exact h3
  -- locate the identity
  obtain ⟨⟨b, j⟩, hp⟩ := φ.surjective 1
  have hbase : ∀ b' : Bool, CaseE.toV (CaseE.toZ j) (b', 0) = (b', j) := by
    intro b'
    show ((b', CaseE.toF (0 + CaseE.toZ j)) : GPVert n) = (b', j)
    rw [zero_add, CaseE.toF_toZ]
  have hφb : φ (CaseE.toV (CaseE.toZ j) (b, 0)) = 1 := by rw [hbase]; exact hp
  have hinj : ∀ x y : Bool × ZMod n,
      φ (CaseE.toV (CaseE.toZ j) x) = φ (CaseE.toV (CaseE.toZ j) y) → x = y :=
    fun x y hxy => CaseE.toV_injective _ (φ.injective hxy)
  have hg1 : g = φ (CaseE.toV (CaseE.toZ j) (b, (c : ZMod n))) := by
    have h3 := hrotZ (CaseE.toZ j) b 0
    rw [hφb, mul_one, zero_add] at h3
    exact h3
  have hg_ne : g ≠ 1 := by
    intro h0
    rw [hg1, ← hφb] at h0
    have h3 := hinj _ _ h0
    simp only [Prod.mk.injEq, true_and] at h3
    exact hc0 h3
  -- the identity is an inner vertex
  have hb : b = true := by
    cases b
    · exfalso
      have hadj : (monoidCayleyGraph ({g, h} : Finset M)).Adj
          (φ (CaseE.toV (CaseE.toZ j) (false, 0)))
          (φ (CaseE.toV (CaseE.toZ j) (false, (c : ZMod n)))) := by
        rw [hφb, ← hg1]
        exact ⟨fun h0 => hg_ne h0.symm, g, by simp, Or.inl (one_mul g)⟩
      have h3 := CaseE.near_of_adj (CaseE.toZ j) (φ.map_rel_iff.mp hadj)
      rw [CaseE.ofV_toV, CaseE.ofV_toV] at h3
      have hk1 : (k : ZMod n) ≠ 1 := by
        intro h0
        have h4 : ((k : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by rw [h0]; simp
        rw [ZMod.natCast_eq_natCast_iff'] at h4
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h4
        rw [h4, Nat.gcd_one_right] at hd
        omega
      have hkm1 : (k : ZMod n) ≠ -1 := by
        intro h0
        have h4 : ((k + 1 : ℕ) : ZMod n) = 0 := by push_cast; rw [h0]; ring
        rw [ZMod.natCast_eq_zero_iff] at h4
        have := Nat.le_of_dvd (by omega) h4
        omega
      rcases h3 with h3 | h3 | h3 | h3 <;> simp only [Prod.mk.injEq, true_and] at h3
      · exact hc0 h3
      · rw [zero_add] at h3
        rcases hc' with h0 | h0
        · exact hk1 (by rw [← h0, h3])
        · exact hkm1 (by linear_combination h0 - h3)
      · rw [zero_sub] at h3
        rcases hc' with h0 | h0
        · exact hkm1 (by rw [← h0, h3])
        · exact hk1 (by linear_combination h0 - h3)
      · simp at h3
    · rfl
  subst hb
  -- powers of `g`
  have hpow : ∀ (t : ℕ) (b' : Bool) (z : ZMod n),
      g ^ t * φ (CaseE.toV (CaseE.toZ j) (b', z))
        = φ (CaseE.toV (CaseE.toZ j) (b', z + (t : ZMod n) * (c : ZMod n))) := by
    intro t
    induction t with
    | zero => intro b' z; simp
    | succ t ih =>
      intro b' z
      rw [pow_succ', mul_assoc, ih, hrotZ]
      congr 3
      push_cast; ring
  have hgn : g ^ n = 1 := by
    have h3 := hpow n true 0
    rw [hφb, mul_one, ZMod.natCast_self, zero_mul, add_zero, hφb] at h3
    exact h3
  obtain ⟨n₁, rfl⟩ : ∃ n₁, n = n₁ + 1 := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hgl : g * g ^ n₁ = 1 := by rw [← pow_succ']; exact hgn
  have hgr : g ^ n₁ * g = 1 := by rw [← pow_succ]; exact hgn
  have hginv : g ^ n₁ = φ (CaseE.toV (CaseE.toZ j) (true, -(c : ZMod (n₁ + 1)))) := by
    have h3 := hpow n₁ true 0
    rw [hφb, mul_one] at h3
    rw [h3]
    congr 3
    have e : ((n₁ : ℕ) : ZMod (n₁ + 1)) = -1 := by
      have h4 : ((n₁ + 1 : ℕ) : ZMod (n₁ + 1)) = 0 := ZMod.natCast_self (n₁ + 1)
      push_cast at h4
      linear_combination h4
    rw [e]; ring
  -- `h` is the spoke neighbour of the identity
  have hφh : φ (CaseE.toV (CaseE.toZ j) (false, 0)) = h := by
    have hadj := φ.map_rel_iff.mpr
      (CaseE.adj_spoke (CaseE.toZ j) k (0 : ZMod (n₁ + 1)))
    rw [hφb] at hadj
    obtain ⟨hne, a, ha, hcase⟩ := hadj
    rw [Finset.mem_insert, Finset.mem_singleton] at ha
    have hA3g : φ (CaseE.toV (CaseE.toZ j) (false, 0)) ≠ g := by
      intro h0
      have h3 := hinj _ _ (h0.trans hg1)
      simp at h3
    have hA3gi : φ (CaseE.toV (CaseE.toZ j) (false, 0)) ≠ g ^ n₁ := by
      intro h0
      have h3 := hinj _ _ (h0.trans hginv)
      simp at h3
    -- if `A₃ * g ^ n₁ = 1` then `A₃ = g`
    have hkill : φ (CaseE.toV (CaseE.toZ j) (false, 0)) * g ^ n₁ = 1 → False := by
      intro h0
      apply hA3g
      calc φ (CaseE.toV (CaseE.toZ j) (false, 0))
          = φ (CaseE.toV (CaseE.toZ j) (false, 0)) * (g ^ n₁ * g) := by rw [hgr, mul_one]
        _ = (φ (CaseE.toV (CaseE.toZ j) (false, 0)) * g ^ n₁) * g := (mul_assoc _ _ _).symm
        _ = g := by rw [h0, one_mul]
    rcases ha with ha | ha
    · exfalso
      rcases hcase with h0 | h0
      · -- `A₃ * g = 1` forces `A₃ = g⁻¹`
        have h0' : φ (CaseE.toV (CaseE.toZ j) (false, 0)) * g = 1 :=
          (congrArg (fun x => φ (CaseE.toV (CaseE.toZ j) (false, 0)) * x) ha).symm.trans h0
        apply hA3gi
        calc φ (CaseE.toV (CaseE.toZ j) (false, 0))
            = φ (CaseE.toV (CaseE.toZ j) (false, 0)) * (g * g ^ n₁) := by rw [hgl, mul_one]
          _ = (φ (CaseE.toV (CaseE.toZ j) (false, 0)) * g) * g ^ n₁ := (mul_assoc _ _ _).symm
          _ = g ^ n₁ := by rw [h0', one_mul]
      · exact hA3g (h0.symm.trans ((one_mul a).trans ha))
    · rcases hcase with h0 | h0
      · -- `A₃ * h = 1`: look at where `h = 1 * h` sits
        have h0' : φ (CaseE.toV (CaseE.toZ j) (false, 0)) * h = 1 :=
          (congrArg (fun x => φ (CaseE.toV (CaseE.toZ j) (false, 0)) * x) ha).symm.trans h0
        by_cases h1 : h = 1
        · exfalso
          apply hne
          exact (mul_one _).symm.trans
            ((congrArg (fun x => φ (CaseE.toV (CaseE.toZ j) (false, 0)) * x) h1).symm.trans h0')
        · have hadj2 : (monoidCayleyGraph ({g, h} : Finset M)).Adj
              (φ (CaseE.toV (CaseE.toZ j) (true, 0))) (φ (φ.symm h)) := by
            rw [hφb, φ.apply_symm_apply]
            exact ⟨fun h3 => h1 h3.symm, h, by simp, Or.inl (one_mul h)⟩
          have h3 := CaseE.near_of_adj (CaseE.toZ j) (φ.map_rel_iff.mp hadj2)
          rw [CaseE.ofV_toV] at h3
          have hq : h = φ (CaseE.toV (CaseE.toZ j) (CaseE.ofV (CaseE.toZ j) (φ.symm h))) := by
            rw [CaseE.toV_ofV, φ.apply_symm_apply]
          rcases h3 with h3 | h3 | h3 | h3
          · exfalso
            rw [h3] at hq
            exact h1 (hq.trans hφb)
          · exfalso
            rw [h3, zero_add] at hq
            rcases hc' with h4 | h4
            · rw [← h4] at hq
              exact hgh (hg1.trans hq.symm)
            · have e : (k : ZMod (n₁ + 1)) = -(c : ZMod (n₁ + 1)) := by linear_combination h4
              rw [e] at hq
              have hq' : h = g ^ n₁ := hq.trans hginv.symm
              exact hkill
                ((congrArg (fun x => φ (CaseE.toV (CaseE.toZ j) (false, 0)) * x) hq').symm.trans
                  h0')
          · exfalso
            rw [h3, zero_sub] at hq
            rcases hc' with h4 | h4
            · rw [← h4] at hq
              have hq' : h = g ^ n₁ := hq.trans hginv.symm
              exact hkill
                ((congrArg (fun x => φ (CaseE.toV (CaseE.toZ j) (false, 0)) * x) hq').symm.trans
                  h0')
            · have e : -(k : ZMod (n₁ + 1)) = (c : ZMod (n₁ + 1)) := by linear_combination -h4
              rw [e] at hq
              exact hgh (hg1.trans hq.symm)
          · rw [h3] at hq
            exact hq.symm
      · exact h0.symm.trans ((one_mul a).trans ha)
  exact CaseE.bridge_aux hk hkn hd g h φ c hc' (CaseE.toZ j) hφb hφh (hrotZ (CaseE.toZ j))

end GarciaMarcoKnauer


#print axioms GarciaMarcoKnauer.conjecture41_holds
#print axioms GarciaMarcoKnauer.lemma316e_impossible

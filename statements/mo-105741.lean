import Mathlib
/-! # Automorphisms of Torsion Quadratic Forms
https://mathoverflow.net/questions/105741

`Disc` uses the unique representative of a dual-lattice coset in the half-open unit cube. `classVec` reads its coordinates modulo the integer lattice. `compute` instead uses a finite determinant grid. The final assertion gives a restriction on possible groups: negation is a central involution on every nontrivial odd discriminant form.
-/
namespace OMA.S_mo_105741
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
def denom {n} (K : Mat n) := K.det.natAbs - 1 + 1
abbrev Grid {n} (K : Mat n) := Fin n → Fin (denom K)
def coord {n} {K : Mat n} (u : Grid K) (i : Fin n) : ℚ := (u i).val / (denom K : ℚ)
def gram {n} (K : Mat n) (x : Fin n → ℚ) := (K.map (Int.cast : ℤ → ℚ)).mulVec x
def dual {n} (K : Mat n) (x : Fin n → ℚ) : Prop := ∀ i, (gram K x i).den = 1
instance {n} (K : Mat n) (x : Fin n → ℚ) : Decidable (dual K x) := inferInstanceAs (Decidable (∀ i, (gram K x i).den = 1))
abbrev Points {n} (K : Mat n) := {u : Grid K // dual K (coord u)}
abbrev Disc {n} (K : Mat n) := {x : Fin n → ℚ // dual K x ∧ ∀ i, 0 ≤ x i ∧ x i < 1}
abbrev T := AddCircle (1 : ℚ)
def classVec {n} {K : Mat n} (x : Disc K) : Fin n → T := fun i => (x.val i : T)
def quad {n} (K : Mat n) (x : Fin n → ℚ) := x ⬝ᵥ (gram K x) / 2
def sumTest {n} {K : Mat n} (a b c : Points K) : Prop := ∀ i, Int.fract (coord a.val i + coord b.val i) = Int.fract (coord c.val i)
instance {n} {K : Mat n} (a b c : Points K) : Decidable (sumTest a b c) := inferInstanceAs (Decidable (∀ i, Int.fract (coord a.val i + coord b.val i) = Int.fract (coord c.val i)))
def compute {n} (K : Mat n) : Finset (Equiv.Perm (Points K)) := Finset.univ.filter fun p => (∀ a b c, sumTest a b c → sumTest (p a) (p b) (p c)) ∧ ∀ a, Int.fract (quad K (coord (p a).val)) = Int.fract (quad K (coord a.val))
def IsIso {A : Type*} [AddCommGroup A] (q : A → T) (p : Equiv.Perm A) := (∀ a b, p (a+b) = p a + p b) ∧ ∀ a, q (p a) = q a
theorem main : (∀ (n : ℕ) (_ : 0 < n) (K : Mat n), K.IsSymm → (∀ i, Even (K i i)) → K.det ≠ 0 → Odd K.det →
  ∃ e : Points K ≃ Disc K, (∀ a, (e a).val = coord a.val) ∧ ∀ p : Equiv.Perm (Disc K), (e.trans (p.trans e.symm)) ∈ compute K ↔ (∀ a b c, classVec a + classVec b = classVec c → classVec (p a) + classVec (p b) = classVec (p c)) ∧ ∀ a, (quad K (p a).val : T) = (quad K a.val : T)) ∧
  ∀ (A : Type) [AddCommGroup A] [Finite A] [Nontrivial A] (q : A → T), Odd (Nat.card A) → (∀ a, q (-a) = q a) → ∃ z : Equiv.Perm A, IsIso q z ∧ z ≠ 1 ∧ z*z = 1 ∧ ∀ p, IsIso q p → z*p = p*z := by sorry
end OMA.S_mo_105741

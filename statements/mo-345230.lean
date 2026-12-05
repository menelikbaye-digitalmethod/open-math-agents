import Mathlib
namespace OMA.S_mo_345230
/-- Extension at zero, allowing either convention for the trivial character. -/
noncomputable def extendedChar {K R : Type*} [Field K] [Field R]
    (χ : MulChar K R) (ε : R) (x : K) : R := by
  classical
  exact if x = 0 then ε else χ x
/-- Canonical homogeneous representative of a projective point. -/
def normalized {K : Type*} [Field K] {n : ℕ} (x : Fin (n+1) → K) : Prop :=
  ∃ j, x j = 1 ∧ ∀ i < j, x i = 0
/--
Title: Variation of Gauss/Jacobi sums on a variety
Source: https://mathoverflow.net/questions/345230

The full cone sum equals its vertex contribution plus zero when the product
character is nontrivial, or plus q-1 times the projective character sum when
that product is trivial. The finite set X represents the rational cone points;
scalar stability suffices, without smoothness assumptions. Normalization
selects the unique representative with first nonzero coordinate equal to one.
Nontrivial characters are extended by zero; the trivial convention is arbitrary.
-/
theorem main :
    ∀ (K R : Type*) [Field K] [Fintype K] [Field R]
      (n : ℕ) (X : Finset (Fin (n+1) → K))
      (hX : ∀ (a : Kˣ) (x : Fin (n+1) → K), x ∈ X → (a : K) • x ∈ X)
      (χ : Fin (n+1) → MulChar K R) (ε : Fin (n+1) → R)
      (hε : ∀ i, χ i ≠ 1 → ε i = 0),
      letI := Classical.propDecidable
      (∑ x ∈ X, ∏ i, extendedChar (χ i) (ε i) (x i)) =
        (if 0 ∈ X then ∏ i, ε i else 0) +
        (if ∀ a : Kˣ, ∏ i, χ i (a : K) = 1 then
          ((Fintype.card K - 1 : ℕ) : R) *
            ∑ p ∈ X.filter normalized, ∏ i, extendedChar (χ i) (ε i) (p i)
         else 0) := by sorry
end OMA.S_mo_345230

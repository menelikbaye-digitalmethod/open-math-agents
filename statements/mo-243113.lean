import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# MathOverflow 243113: Inverse limit of Noetherian regular local rings

Source: https://mathoverflow.net/questions/243113
Credit: @scipher888

Question 2: Let `(R_i)_{i ∈ ℕ}` be a projective system of commutative Noetherian regular
local rings of finite Krull dimension with surjective ring homomorphisms
`φ_i : R_{i+1} ↠ R_i`, and let `R_∞ = lim← R_i`. For any prime ideal `Q` of `R_∞` of
finite height `ht(Q) < ∞`, is the localization `(R_∞)_Q` a Noetherian regular local ring
of Krull dimension `ht(Q)`?
-/

namespace OMA.S_mo_243113

/-- The inverse limit `R_∞ = lim← R_i` as a subring of `∀ i, R i`. -/
def projLimRing (R : ℕ → Type) [∀ i, CommRing (R i)]
    (φ : ∀ i : ℕ, R (i + 1) →+* R i) : Subring (∀ i : ℕ, R i) where
  carrier := {x | ∀ i : ℕ, φ i (x (i + 1)) = x i}
  mul_mem' hx hy i := by simp [map_mul, hx i, hy i]
  one_mem' i := by simp [map_one]
  add_mem' hx hy i := by simp [map_add, hx i, hy i]
  zero_mem' i := by simp [map_zero]
  neg_mem' hx i := by simp [map_neg, hx i]

theorem main :
    ∀ (R : ℕ → Type) [∀ i, CommRing (R i)] [∀ i, IsRegularLocalRing (R i)]
      (φ : ∀ i : ℕ, R (i + 1) →+* R i),
      (∀ i, ringKrullDim (R i) < ⊤) →
      (∀ i, Function.Surjective (φ i)) →
      ∀ (Q : Ideal (projLimRing R φ)) [Q.IsPrime],
        Q.height < ⊤ →
        IsRegularLocalRing (Localization.AtPrime Q) ∧
          ringKrullDim (Localization.AtPrime Q) = (Q.height : WithBot ℕ∞) := by
  sorry

end OMA.S_mo_243113

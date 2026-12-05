import Mathlib

/-!
# Typical dimension of the space of shifted partial derivatives

Source: https://mathoverflow.net/questions/112232
Credit: @strickvl

The coefficient array ranges over all complex homogeneous forms of degree d.
A column shifts a genuine order-k partial by a monomial of degree l. The
formula uses the maximum of finitely many explicitly specified matrix ranks.
Typical means outside the zero locus of a single nonzero coefficient polynomial.
-/

namespace OMA.S_mo_112232
open Finset MvPolynomial
noncomputable section
abbrev Exp (n d : ℕ) := ↥((univ : Finset (Fin n)).finsuppAntidiag d)

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℂ

abbrev Column (n k l : ℕ) := (Fin k → Fin n) × Exp n l

def ofCoeffs (n d : ℕ) : (Exp n d → ℂ) →ₗ[ℂ] Poly n where
  toFun f := ∑ a, monomial a.val (f a)
  map_add' f g := by simp [sum_add_distrib]
  map_smul' z f := by simp [smul_sum, smul_monomial]

def diffWord {n : ℕ} : List (Fin n) → Poly n →ₗ[ℂ] Poly n
  | [] => LinearMap.id
  | i :: w => (diffWord w).comp (pderiv i).toLinearMap

def shifted {n k l : ℕ} (c : Column n k l) : Poly n →ₗ[ℂ] Poly n :=
  (LinearMap.mulLeft ℂ (monomial c.2.val 1)).comp (diffWord (List.ofFn c.1))

def shiftedSpan {n : ℕ} (k l : ℕ) (p : Poly n) : Submodule ℂ (Poly n) :=
  Submodule.span ℂ (Set.range (fun c : Column n k l => shifted c p))

def entry (n d k l : ℕ) (a : Exp n (d-k+l)) (c : Column n k l) :
    (Exp n d → ℂ) →ₗ[ℂ] ℂ :=
  (lcoeff ℂ a.val).comp ((shifted c).comp (ofCoeffs n d))

def matrix (n d k l : ℕ) (f : Exp n d → ℂ) : Matrix (Exp n (d-k+l)) (Column n k l) ℂ :=
  fun a c => entry n d k l a c f

def bound (n d k l : ℕ) : ℕ :=
  min (Fintype.card (Exp n (d-k+l))) (Fintype.card (Column n k l))

def answer (n d k l : ℕ) : ℕ :=
  (univ : Finset (Exp n d → Fin (bound n d k l + 1))).sup
    (fun x => (matrix n d k l (fun i => ((x i).val : ℂ))).rank)

theorem main : ∀ n d k l : ℕ,
    (∀ c : Exp n d → ℂ,
      Module.finrank ℂ (shiftedSpan k l (ofCoeffs n d c)) ≤ answer n d k l) ∧
    (∃ p : MvPolynomial (Exp n d) ℂ, p ≠ 0 ∧ p.totalDegree ≤ answer n d k l ∧
      ∀ c : Exp n d → ℂ, eval c p ≠ 0 →
        Module.finrank ℂ (shiftedSpan k l (ofCoeffs n d c)) = answer n d k l) ∧
    (∀ f : Poly n, f.IsHomogeneous d → ∃ c : Exp n d → ℂ, ofCoeffs n d c = f) ∧
    (0 < n → 0 < k → k ≤ d → (n-1)*(d-k-1) ≤ l →
      answer n d k l = (n+(d-k+l)-1).choose (d-k+l)) := by
  sorry

end
end OMA.S_mo_112232

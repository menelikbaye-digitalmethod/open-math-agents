import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Choose.Basic

/-!
# Hanna's logarithmic derivative and products at q-scaled arguments
Source: https://oeis.org/A177780
Credit: @NOELOO6

The entry specializes to q = 3 and also states both identities for
general q. We use any characteristic-zero field, allowing q to be an
indeterminate in a rational function field. The power in E is
binomial(n,2) = n(n−1)/2. At degree m only the first m+1 summands
can contribute to the infinite sum.
-/
namespace OMA.S_oeis_a177780
open PowerSeries Finset
open scoped PowerSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def E (q : K) : K⟦X⟧ := mk fun n => q^(n.choose 2)/(n.factorial:K)
def L (q : K) : K⟦X⟧ := X*derivative K (E q)*(E q)⁻¹
def summand (q c : K) (n : ℕ) : K⟦X⟧ :=
  C (c^n/(n.factorial:K))*∏ j∈range n,rescale (q^j) (L q)
def seriesSum (q c : K) : K⟦X⟧ := mk fun m => coeff m (∑ n∈range (m+1),summand q c n)

theorem main : (L (3:ℚ)=X*seriesSum 3 2 ∧ (E (3:ℚ))⁻¹=seriesSum 3 (-1)) ∧
    ∀ (K : Type) [Field K] [CharZero K] (q : K),
      L q=X*seriesSum q (q-1) ∧ (E q)⁻¹=seriesSum q (-1) := by
  sorry

end
end OMA.S_oeis_a177780

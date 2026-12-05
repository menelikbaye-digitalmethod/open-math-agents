import Mathlib

/-!
# Kimberling's ratio-limit conjecture for the inverse of the nonprimes

Source: OEIS A225127, https://oeis.org/A225127.
The increasing list of positive nonprimes begins with 1, 4, 6, 8, 9.
The count starts at zero, so term n+1 of the OEIS entry is coefficient n.
The inverse in the formal power series ring is the convolution inverse
in the source's worked example.
-/

namespace OMA.S_oeis_a225127

open PowerSeries Filter
open scoped Topology

noncomputable def nonprime (n : ℕ) : ℕ := Nat.nth (fun k => 0 < k ∧ ¬ k.Prime) n

noncomputable def series : PowerSeries ℤ := PowerSeries.mk fun n => (nonprime n : ℤ)

noncomputable def a (n : ℕ) : ℤ := coeff n (series.invOfUnit 1)

theorem main :
    ∃ L : ℝ, -(24633754095588890/10^16 : ℝ) < L ∧ L < -(24633754095588889/10^16 : ℝ) ∧
      Tendsto (fun n => (a (n+1) : ℝ) / (a n : ℝ)) atTop (𝓝 L) := by
  sorry

end OMA.S_oeis_a225127

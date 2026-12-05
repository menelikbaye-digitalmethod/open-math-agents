import Mathlib

/-!
# Kimberling's increasing harmonic blocks, A228025

The endpoints start with 1 and 5, so the first block sums the reciprocals of
2,3,4,5. Thereafter each block ends at the first integer where its sum strictly
exceeds the preceding block sum. This is the rule illustrated in Kimberling's
example and implemented by Peter J. C. Moses's program. The inequality in the
last clause of the title is reversed relative to the example and program.

The published sequence starts with a(1)=20. The auxiliary value a(0)=5 is its
preceding block endpoint. Bruce Corrigan recorded the defining affine recurrence
for the companion A061278 in 2002. The generating function with first term in
degree zero uses the printed numerator. Placing a(1) in degree one multiplies
it by X. Both index conventions and the limits use the actual block endpoints.

Sources: https://oeis.org/A228025 and https://oeis.org/A061278 .
-/

namespace OMA.S_oeis_a228025
open PowerSeries Filter
open scoped Topology

noncomputable def next (a b : ℕ) : ℕ :=
  sInf {k : ℕ | harmonic b-harmonic a < harmonic k-harmonic b}

noncomputable def endpoints : ℕ → ℕ × ℕ
  | 0 => (1,5)
  | n+1 => let q := endpoints n; (q.2,next q.1 q.2)

noncomputable def a (n : ℕ) := (endpoints n).2

def companion : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => 4*companion (n+1)+1-companion n

def Statement : Prop :=
  (∀ n, a n = companion (n+2)) ∧ a 1 ≠ companion 2 ∧
  (∀ n : ℕ, (a (n+3):ℤ)=5*a (n+2)-5*a (n+1)+a n) ∧
  (let z : PowerSeries ℤ := X
   mk (fun n ↦ (a (n+1):ℤ)) * (1-5*z+5*z^2-z^3) = 20-24*z+5*z^2) ∧
  (∀ n : ℕ, (a (n+1):ℝ)/a n-(a (n+2):ℝ)/a (n+1)=1/(a n:ℝ)) ∧
  Tendsto (fun n : ℕ ↦ (a (n+1):ℝ)/a n) atTop (𝓝 (2+Real.sqrt 3)) ∧
  Tendsto (fun n : ℕ ↦ (harmonic (a (n+1)):ℝ)-harmonic (a n)) atTop (𝓝 (Real.log (2+Real.sqrt 3)))

theorem main : Statement := by sorry

end OMA.S_oeis_a228025

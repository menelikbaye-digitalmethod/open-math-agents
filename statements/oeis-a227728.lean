import Mathlib

/-!
# Kimberling's decreasing harmonic blocks and Barker's generating function

The endpoints start at 0 and 2. The first block has sum H(2), and each
successor is the greatest integer giving a strictly smaller next block sum.
The one-based OEIS generating function has zero constant coefficient.
Sources: Clark Kimberling, https://oeis.org/A227728, Colin Barker (generating
function), https://oeis.org/A225815 and https://oeis.org/A227729 (limits).
-/
namespace OMA.S_oeis_a227728

noncomputable def cut (a b : ℕ) : ℕ :=
  sSup {k : ℕ | harmonic k - harmonic b < harmonic b - harmonic a}

noncomputable def endpoint : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n+2 => cut (endpoint n) (endpoint (n+1))

/-- OEIS coefficient at its published index, augmented by a zero at index zero. -/
noncomputable def a : ℕ → ℤ
  | 0 => 0
  | n+1 => endpoint (n+2)

theorem main :
    (∀ n : ℕ, a (n+11) = 5*a (n+10)-4*a (n+9)+2*a (n+8)-2*a (n+7)+
      2*a (n+6)-2*a (n+5)+2*a (n+4)-2*a (n+3)+2*a (n+2)-2*a (n+1)) ∧
    (let x := (PowerSeries.X : PowerSeries ℤ)
     PowerSeries.mk a * ((x-1)*(2*x^9+2*x^7+2*x^5+2*x^3+4*x-1)) =
       -x*(4*x^9-4*x^8+3*x^7-4*x^6+3*x^5-4*x^4+3*x^3-4*x^2+7*x-10)) ∧
    a 643 % 1000 = 966 ∧
    ∃ r : ℝ, 4 ≤ r ∧ r^9 = 4*r^8+2*(r^6+r^4+r^2+1) ∧
      Filter.Tendsto (fun n : ℕ => (endpoint (n+2):ℝ)/endpoint (n+1))
        Filter.atTop (nhds r) ∧
      Filter.Tendsto (fun n : ℕ => (harmonic (endpoint (n+2)):ℝ)-harmonic (endpoint (n+1)))
        Filter.atTop (nhds (Real.log r)) := by
  sorry

end OMA.S_oeis_a227728

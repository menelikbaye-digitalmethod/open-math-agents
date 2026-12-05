import Mathlib

/-!
# Kimberling's increasing harmonic blocks starting at 2 and 3

The listing A225605 starts at index 1 with 5. The auxiliary endpoint a(0)=3
ends its initial block, whose only term is 1/3. The least-crossing rule follows
Kimberling's example and Peter J. C. Moses's program. In the title the first
right side should read H(k)-H(3), and the final comparison is reversed.

For A192804 the triple (u,v,w) records the coefficients of the reduction of
1+x+...+x^n modulo x³−x²−x−1. The next polynomial is obtained by reducing
1+x*p(n,x). Replacing x³ by 1+x+x² gives the transition below. A058265 defines the tribonacci constant as the real root of
t³−t²−t−1.

Sources: https://oeis.org/A225605, https://oeis.org/A192804, https://oeis.org/A058265 .
-/

namespace OMA.S_oeis_a225605
open PowerSeries Filter
open scoped Topology

noncomputable def cut (a b : ℕ) : ℕ :=
  sInf {k : ℕ | harmonic b-harmonic a < harmonic k-harmonic b}

noncomputable def endpoints : ℕ → ℕ × ℕ
  | 0 => (2,3)
  | n+1 => let q := endpoints n; (q.2,cut q.1 q.2)

noncomputable def a (n : ℕ) := (endpoints n).2

def reduced : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,0,0)
  | n+1 => let (u,v,w) := reduced n; (1+w,u+w,v+w)

def companion (n : ℕ) := (reduced n).1

def Statement : Prop :=
  (∀ n, a n=companion (n+4)) ∧
  (∀ n, (a (n+4):ℤ)=2*a (n+3)-a n) ∧
  (let x : PowerSeries ℤ := X
   mk (fun n ↦ (a (n+1):ℤ)) * (1-2*x+x^4) = 5-x-2*x^2-3*x^3) ∧
  ((a 3:ℚ)/a 2 < (a 2:ℚ)/a 1) ∧
  ∃ t : ℝ, 1<t ∧ t<2 ∧ t^3=t^2+t+1 ∧
    Tendsto (fun n : ℕ ↦ (a (n+1):ℝ)/a n) atTop (𝓝 t) ∧
    Tendsto (fun n : ℕ ↦ (harmonic (a (n+1)):ℝ)-harmonic (a n)) atTop (𝓝 (Real.log t))

theorem main : Statement := by sorry

end OMA.S_oeis_a225605

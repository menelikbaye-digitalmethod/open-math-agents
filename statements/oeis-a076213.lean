import Mathlib

/-!
# A076213: Indicators of upward steps in Recamán's sequence.

Source: https://oeis.org/A076213
Credit: @jsnider3

Benoit Cloitre, Nov 03 2002:
Conjecture: let s(n)=sum(k=1, n, a(k)), then lim n ->infinity s(n)/n = 1/2; for any n, 2*s(n) > n; let v(n)=2*s(n)-n, then v(n)/log(n) is bounded and sum(k=1, n, v(k)) is asymptotic to c*n*log(n) with 1 < c < 3/2.

Conventions:
* A005132 starts at R(0) = 0. The history is stored newest first.
  A076213 has a(n) = 1 if R(n+1) > R(n) and 0 otherwise.
* The term a(0) = 1 was added in 2009. The sums and the strict inequality use
  the original positive indices, starting with a(1).
* v is signed. Ratios, the natural logarithm and the limiting constant are real.
  The boundedness claim starts at 2, where log(n) is positive.
-/

namespace OMA.S_oeis_a076213

open Filter Asymptotics

def history : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let xs := history n
    let r := xs.headD 0
    (if n + 1 ≤ r ∧ r - (n + 1) ∉ xs then r - (n + 1) else r + (n + 1)) :: xs

def a (n : ℕ) : ℕ := if (history n).headD 0 < (history (n + 1)).headD 0 then 1 else 0

def s (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, a k

def v (n : ℕ) : ℤ := 2 * (s n : ℤ) - n

theorem main :
    Tendsto (fun n : ℕ => (s n : ℝ) / n) atTop (nhds (1 / 2)) ∧
    (∀ n : ℕ, 1 ≤ n → 2 * s n > n) ∧
    (∃ M : ℝ, ∀ n : ℕ, 2 ≤ n → |(v n : ℝ) / Real.log n| ≤ M) ∧
    (∃ c : ℝ, 1 < c ∧ c < 3 / 2 ∧
      (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (v k : ℝ)) ~[atTop]
        (fun n : ℕ => c * n * Real.log n)) := by
  sorry

end OMA.S_oeis_a076213

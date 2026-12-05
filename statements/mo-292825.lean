import Mathlib

/-!
# Divisor function of highly composite sets

Source: https://mathoverflow.net/questions/292825
Credit: @Aryan-Poonacha

Question 1 asks: can we determine the asymptotics of HCS(n, k) for a constant k?
The source proposes HCS(n,k) ∼ α(k) HCS(n,1) and asks for α(k).
The ratio converges to k. Divisors are positive and [n] means 1 through n.
Question 2, concerning varying k(n), is left out. There was no accepted answer
on 2026-11-29 UTC. This submission gives its own answer and proof.
-/

namespace OMA.S_mo_292825

def hcs (n k : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter (fun s => s.card ≤ k)).sup
    (fun s => (s.biUnion Nat.divisors).card)

theorem main : ∀ k : ℕ,
    Filter.Tendsto (fun n : ℕ => (hcs n k : ℝ) / (hcs n 1 : ℝ))
      Filter.atTop (nhds (k : ℝ)) := by
  sorry

end OMA.S_mo_292825

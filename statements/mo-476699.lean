import Mathlib

/-!
# $\sum_n a_n/n$, $\sum_n a_n/n^\rho$, $\sum_n a_n$… Tauberian theorems?

Source: https://mathoverflow.net/questions/476699
Credit: @pankajarm

What is stated: part (c), second half. The asker asks for Tauberian theorems to go from
sum_{n <= N} a_n / n^rho = o(N^(1 - rho)) (0 < rho < 1) to sum_{n <= N} a_n = o(N), and for examples
of sequences where the first holds and the second fails. The statement says that no such example
exists and no Tauberian side condition is needed: for every complex sequence a and every real rho
with 0 < rho < 1, if sum_{1 <= n <= N} a_n / n^rho = o(N^(1 - rho)) as N tends to infinity, then
sum_{1 <= n <= N} a_n = o(N).
Reading choices: sequences are indexed by n >= 1 (the sums run over Finset.Icc 1 N; a 0 is not used);
a_n is complex, as in the question, with no boundedness or growth assumption; n^rho is the real power
Real.rpow of the positive real n, cast to the complex numbers; little-o is Asymptotics.IsLittleO
along N to infinity over the naturals, with the real comparison functions N^(1 - rho) and N.
Asks left out: parts (a) and (b) (logarithmic versus Cesaro summation, Tauberian conditions for the
logarithmic mean), and the first half of (c) (passing from sum a_n / n = o(log N) to the rho version,
where counterexamples such as a_n = n^(it) do exist).
How it is settled: proved in the proof file by Abel summation, using
(n+1)^rho - n^rho <= n^(rho - 1) for n >= 1.
-/

namespace OMA.S_mo_476699

theorem main : ∀ (a : ℕ → ℂ) (ρ : ℝ), 0 < ρ → ρ < 1 →
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n / (((n : ℝ) ^ ρ : ℝ) : ℂ))
      =o[Filter.atTop] (fun N : ℕ => (N : ℝ) ^ (1 - ρ)) →
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n) =o[Filter.atTop] (fun N : ℕ => (N : ℝ)) := by sorry

end OMA.S_mo_476699

import OMAReductions.R_SierpinskiNumber_selfridge_conjecture_R1

/-!
# Exponent tiers for the eliminated coefficients of the Sierpiński problem

Reduction SierpinskiNumber.selfridge_conjecture.R1.H1.R1 of step SierpinskiNumber.selfridge_conjecture.R1.H1.

There are 39272 odd k < 78557 outside the six coefficients set apart by the parent reduction. For
each of them a prime k * 2 ^ n + 1 is known, and the step is split by the size of the smallest known n:

* 39148 coefficients with n ≤ 2048 (searched here: Proth-type test plus trial division; k = 1 uses n = 1);
* 71 coefficients with 2048 < n ≤ 16384 (each exponent confirmed here by a Proth test with base 3);
* 30 coefficients with 16384 < n ≤ 65536;
* 23 coefficients with n > 65536, among them the eleven primes of Seventeen or Bust such as
  19249 * 2 ^ 13018586 + 1. These exponents are literature values (W. Keller, prothsearch.com/sierp.html,
  and Seventeen or Bust) that were not re-tested here.

The 30 exponents of the third list are the values of Keller's table and were re-tested here with the
same base 3 test.
The hypotheses follow the shape of the merged reduction
SierpinskiNumber.prime_sierpinski_problem.R1.H1.R1.H2.R1 (exponent tiers).
-/

-- Credit: @Quasar0411
namespace OMA.R_SierpinskiNumber_selfridge_conjecture_R1_H1_R1

/-- Bulk table: every other odd coefficient below 78557 has a prime with exponent at most 2048. -/
def H1 : Prop :=
  ∀ k : ℕ, k < 78557 → ¬ 2 ∣ k →
    k ∉ ({10223, 21181, 22699, 24737, 55459, 67607} : Finset ℕ) →
    k ∉ ([383,2897,3443,4861,6319,7493,7909,7957,8543,9323,10583,10967,12527,16519,16987,
      17597,17701,18203,19021,20851,21167,23779,24151,25171,25339,25861,30091,31951,32393,34565,
      34711,35987,36781,38029,40547,42257,43429,45737,46159,46403,47179,47911,49219,51617,52771,
      52909,54739,56543,57503,60829,62761,63379,64039,65057,65477,65791,67193,67759,67913,70261,
      71869,72197,73189,73253,74221,74959,76261,76969,77267,77341,77521] : List ℕ) →
    k ∉ ([3061,5297,5897,7651,8423,13787,14027,16817,18107,32161,36983,37561,39079,44903,47897,
      50693,51917,53941,54001,62093,63017,64007,69107,71417,71671,74191,75841,76759,77899,78181] : List ℕ) →
    k ∉ ([4847,5359,7013,19249,25819,27653,27923,28433,33661,34999,39781,44131,46157,46187,46471,
      48833,54767,59569,60443,60541,65567,69109,74269] : List ℕ) →
    ∃ n ≤ 2048, (k * 2 ^ n + 1).Prime

/-- Middle tier: these coefficients have a prime with exponent at most 16384. -/
def H2 : Prop :=
  ∀ k ∈ ([383,2897,3443,4861,6319,7493,7909,7957,8543,9323,10583,10967,12527,16519,16987,
      17597,17701,18203,19021,20851,21167,23779,24151,25171,25339,25861,30091,31951,32393,34565,
      34711,35987,36781,38029,40547,42257,43429,45737,46159,46403,47179,47911,49219,51617,52771,
      52909,54739,56543,57503,60829,62761,63379,64039,65057,65477,65791,67193,67759,67913,70261,
      71869,72197,73189,73253,74221,74959,76261,76969,77267,77341,77521] : List ℕ), ∃ n ≤ 16384, (k * 2 ^ n + 1).Prime

/-- Upper tier: these coefficients have a prime with exponent at most 65536. -/
def H3 : Prop :=
  ∀ k ∈ ([3061,5297,5897,7651,8423,13787,14027,16817,18107,32161,36983,37561,39079,44903,47897,
      50693,51917,53941,54001,62093,63017,64007,69107,71417,71671,74191,75841,76759,77899,78181] : List ℕ), ∃ n ≤ 65536, (k * 2 ^ n + 1).Prime

/-- Remaining coefficients: the archived prime exponents are larger than 65536. -/
def H4 : Prop :=
  ∀ k ∈ ([4847,5359,7013,19249,25819,27653,27923,28433,33661,34999,39781,44131,46157,46187,46471,
      48833,54767,59569,60443,60541,65567,69109,74269] : List ℕ), ∃ n : ℕ, (k * 2 ^ n + 1).Prime

theorem main : H1 → H2 → H3 → H4 → OMA.R_SierpinskiNumber_selfridge_conjecture_R1.H1 := by
  intro bulk mid upper rest k hlt hodd hsix
  by_cases m1 : k ∈ ([383,2897,3443,4861,6319,7493,7909,7957,8543,9323,10583,10967,12527,16519,16987,
      17597,17701,18203,19021,20851,21167,23779,24151,25171,25339,25861,30091,31951,32393,34565,
      34711,35987,36781,38029,40547,42257,43429,45737,46159,46403,47179,47911,49219,51617,52771,
      52909,54739,56543,57503,60829,62761,63379,64039,65057,65477,65791,67193,67759,67913,70261,
      71869,72197,73189,73253,74221,74959,76261,76969,77267,77341,77521] : List ℕ)
  · obtain ⟨n, -, hn⟩ := mid k m1
    exact ⟨n, hn⟩
  by_cases m2 : k ∈ ([3061,5297,5897,7651,8423,13787,14027,16817,18107,32161,36983,37561,39079,44903,47897,
      50693,51917,53941,54001,62093,63017,64007,69107,71417,71671,74191,75841,76759,77899,78181] : List ℕ)
  · obtain ⟨n, -, hn⟩ := upper k m2
    exact ⟨n, hn⟩
  by_cases m3 : k ∈ ([4847,5359,7013,19249,25819,27653,27923,28433,33661,34999,39781,44131,46157,46187,46471,
      48833,54767,59569,60443,60541,65567,69109,74269] : List ℕ)
  · exact rest k m3
  obtain ⟨n, -, hn⟩ := bulk k hlt hodd hsix m1 m2 m3
  exact ⟨n, hn⟩

end OMA.R_SierpinskiNumber_selfridge_conjecture_R1_H1_R1

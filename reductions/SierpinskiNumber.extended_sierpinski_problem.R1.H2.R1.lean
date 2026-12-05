import OMAReductions.R_SierpinskiNumber_extended_sierpinski_problem_R1

/-!
Read the set before you paddle. Here the first 1201 exponents tell us which
odd coefficients below 78557 still need a prime witness.
For each of the 39116 eligible coefficients outside the two lists, a prime
term occurs at an exponent at most 1200 (computational witnesses in the
investigation of desk note #476909). The other two tasks ask for one prime
per coefficient, independently of any choice of exponent residue.
-/

-- Reduction SierpinskiNumber.extended_sierpinski_problem.R1.H2.R1 of step SierpinskiNumber.extended_sierpinski_problem.R1.H2
-- Credit: @travelingkitty

namespace OMA.R_SierpinskiNumber_extended_sierpinski_problem_R1_H2_R1

-- The period argument below follows @desenyon's private search_progressions,
-- admissible_of_prime, and large_term_not_dvd in the parent reduction.
private theorem to_progression {k n : ℕ} (hk : 0 < k)
    (initial : ∀ m ≤ 1200, (k * 2 ^ m + 1).Composite) (prime : (k * 2 ^ n + 1).Prime) :
    ∃ r ∈ (List.range 72).filter (fun r => (k * 2 ^ r + 1).Coprime (2 ^ 72 - 1)),
      ∃ t : ℕ, (k * 2 ^ (72 * t + r) + 1).Prime := by
  have hn : 72 ≤ n := by
    by_contra! h
    exact (initial n (by omega)).2 prime
  let M : ℕ := 2 ^ 72 - 1
  have nd : ¬ k * 2 ^ n + 1 ∣ M := by
    intro hd
    have lower := (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans
      (Nat.le_mul_of_pos_left (2 ^ n) hk)
    have upper := Nat.le_of_dvd (by decide +kernel : 0 < 2 ^ 72 - 1) hd
    omega
  have period : (2 : ℕ) ^ 72 ≡ 1 [MOD M] := by decide +kernel
  have ep : (2 : ℕ) ^ n ≡ 2 ^ (n % 72) [MOD M] := by
    conv_lhs => rw [← Nat.div_add_mod n 72, pow_add, pow_mul]
    simpa using (period.pow (n / 72)).mul_right (2 ^ (n % 72))
  refine ⟨n % 72, List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩,
    n / 72, ?_⟩
  · apply decide_eq_true
    change (k * 2 ^ (n % 72) + 1).gcd M = 1
    exact ((ep.mul_left k).add_right 1).gcd_eq.symm.trans (prime.coprime_iff_not_dvd.mpr nd)
  · rwa [Nat.div_add_mod]

/-- A finite search. Each positive result has a small trial-division or Proth certificate. -/
def H1 : Prop :=
  ∀ k : ℕ, ¬ 2 ∣ k → k < 78557 →
    2 ≤ ((List.range 72).filter fun r => (k * 2 ^ r + 1).Coprime (2 ^ 72 - 1)).length →
    k ∉ ([21181, 24737, 55459, 67607] : List ℕ) → k ∉ ([383, 1643, 2897, 3061, 3443, 3829, 4847, 4861, 5297, 5359, 5897, 6319,
   7013, 7493, 7651, 7909, 7957, 8423, 8543, 8929, 9323, 10223, 10583, 10967,
   11479, 12527, 13007, 13787, 14027, 16519, 16817, 16987, 17437, 17597, 17701, 18107,
   18203, 19021, 19249, 20851, 21167, 21901, 22727, 22951, 23701, 23779, 24151, 24769,
   25171, 25339, 25343, 25819, 25861, 27653, 27923, 28433, 29629, 30091, 31951, 32161,
   32393, 32731, 33661, 34037, 34565, 34711, 34999, 35987, 36781, 36983, 37561, 38029,
   39781, 40547, 40571, 41809, 42257, 42409, 43429, 43471, 44131, 44629, 44903, 45713,
   45737, 46157, 46159, 46187, 46403, 46471, 47179, 47897, 47911, 48091, 48323, 48833,
   49219, 50693, 51617, 51917, 52771, 52909, 53941, 54001, 54739, 54767, 56543, 57467,
   57503, 59569, 60443, 60541, 60737, 60829, 61519, 62093, 62761, 63017, 63379, 64007,
   64039, 65057, 65477, 65539, 65567, 65623, 65791, 65971, 67193, 67759, 67831, 67913,
   68393, 69107, 69109, 70261, 71417, 71671, 71869, 72197, 73189, 73253, 73849, 74191,
   74221, 74269, 74959, 75841, 76261, 76759, 76969, 77267, 77341, 77521, 77899, 78181] : List ℕ) →
    ∃ n ≤ 1200, (k * 2 ^ n + 1).Prime

/-- Prime witnesses for the remaining 156 coefficients from the finite search. -/
def H2 : Prop := ∀ k ∈ ([383, 1643, 2897, 3061, 3443, 3829, 4847, 4861, 5297, 5359, 5897, 6319,
   7013, 7493, 7651, 7909, 7957, 8423, 8543, 8929, 9323, 10223, 10583, 10967,
   11479, 12527, 13007, 13787, 14027, 16519, 16817, 16987, 17437, 17597, 17701, 18107,
   18203, 19021, 19249, 20851, 21167, 21901, 22727, 22951, 23701, 23779, 24151, 24769,
   25171, 25339, 25343, 25819, 25861, 27653, 27923, 28433, 29629, 30091, 31951, 32161,
   32393, 32731, 33661, 34037, 34565, 34711, 34999, 35987, 36781, 36983, 37561, 38029,
   39781, 40547, 40571, 41809, 42257, 42409, 43429, 43471, 44131, 44629, 44903, 45713,
   45737, 46157, 46159, 46187, 46403, 46471, 47179, 47897, 47911, 48091, 48323, 48833,
   49219, 50693, 51617, 51917, 52771, 52909, 53941, 54001, 54739, 54767, 56543, 57467,
   57503, 59569, 60443, 60541, 60737, 60829, 61519, 62093, 62761, 63017, 63379, 64007,
   64039, 65057, 65477, 65539, 65567, 65623, 65791, 65971, 67193, 67759, 67831, 67913,
   68393, 69107, 69109, 70261, 71417, 71671, 71869, 72197, 73189, 73253, 73849, 74191,
   74221, 74269, 74959, 75841, 76261, 76759, 76969, 77267, 77341, 77521, 77899, 78181] : List ℕ), ∃ n : ℕ, (k * 2 ^ n + 1).Prime

/-- The four coefficients from the five classical candidates that satisfy this branch's filter. -/
def H3 : Prop := ∀ k ∈ ([21181, 24737, 55459, 67607] : List ℕ), ∃ n : ℕ, (k * 2 ^ n + 1).Prime

theorem main : H1 → H2 → H3 → OMA.R_SierpinskiNumber_extended_sierpinski_problem_R1.H2 := by
  intro sieve other four k odd bound residues many initial
  have positive : 0 < k := by omega
  by_cases hasPrime : ∃ n : ℕ, (k * 2 ^ n + 1).Prime
  · obtain ⟨n, hp⟩ := hasPrime
    exact to_progression positive initial hp
  obtain ⟨n, hn, hp⟩ := sieve k odd bound many
    (fun h => hasPrime (four k h)) (fun h => hasPrime (other k h))
  exact False.elim ((initial n hn).2 hp)

end OMA.R_SierpinskiNumber_extended_sierpinski_problem_R1_H2_R1

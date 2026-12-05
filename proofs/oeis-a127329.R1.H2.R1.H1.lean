import OMAReductions.R_oeis_a127329_R1_H2_R1

/- Test all possible small divisors with one gcd. Each number tested is below
48,000, so a composite number has a divisor between 2 and 220. -/

namespace SymmetricPrimes

private def passes (n : ℕ) : Bool :=
  if n ≤ 220 then decide n.Prime else decide (n.gcd (Nat.factorial 220) = 1)

private theorem prime_of_passes {n : ℕ} (hn : n ≤ 48000) (h : passes n = true) : n.Prime := by
  unfold passes at h
  split at h
  · exact of_decide_eq_true h
  · refine Nat.prime_def_le_sqrt.mpr ⟨by omega, fun m hm hs hd => ?_⟩
    have bound : n.sqrt ≤ 220 := Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by omega : n < 221 * 221))
    have common := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (hs.trans bound))
    rw [of_decide_eq_true h, Nat.dvd_one] at common
    omega

private def candidates : List ℕ :=
  [3, 5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 173]

private theorem left_primes : candidates.all (fun p => decide p.Prime) = true := by decide +kernel

private def row (k : ℕ) : Bool :=
  let q := 6 * k + 5
  candidates.any fun p => decide (p < q) && passes (2 * q - p)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem covered (b : Fin 40) :
    (List.range 100).all (fun j => row (100 * b.val + j)) = true := by
  fin_cases b <;> decide +kernel

theorem symmetric {q : ℕ} (hq : q ≤ 23999) (hr : q % 6 = 5) :
    ∃ d : ℕ, 0 < d ∧ d < q ∧ (q - d).Prime ∧ (q + d).Prime := by
  have hrow := List.all_eq_true.mp (covered ⟨q / 6 / 100, by omega⟩)
    (q / 6 % 100) (List.mem_range.mpr (by omega))
  change row (100 * (q / 6 / 100) + q / 6 % 100) = true at hrow
  rw [Nat.div_add_mod] at hrow
  unfold row at hrow
  rw [show 6 * (q / 6) + 5 = q by omega] at hrow
  obtain ⟨p, hp, h⟩ := List.any_eq_true.mp hrow
  obtain ⟨hlt, hright⟩ := Bool.and_eq_true_iff.mp h
  have hlt' := of_decide_eq_true hlt
  have hleft := of_decide_eq_true (List.all_eq_true.mp left_primes p hp)
  have hprime := prime_of_passes (by omega : 2 * q - p ≤ 48000) hright
  have := hleft.two_le
  refine ⟨q - p, by omega, by omega, ?_, ?_⟩
  · rwa [show q - (q - p) = p by omega]
  · rwa [show q + (q - p) = 2 * q - p by omega]

end SymmetricPrimes

theorem OMA.solution : OMA.R_oeis_a127329_R1_H2_R1.H1 := by
  intro q _ _ hq hr
  exact SymmetricPrimes.symmetric hq hr

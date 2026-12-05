import OMAReductions.R_oeis_a272860_R1_H1_R1

open Filter
open scoped Nat.Prime

private theorem crossing : OMA.R_oeis_a272860_R1_H1_R1.H1 := by
  intro p a b hp hab left right
  let stop (n : ℕ) := π p * π (a+n) ≤ p + (a+n)
  have existsStop : ∃ n, stop n := ⟨b-a, by simpa [stop, Nat.add_sub_of_le hab] using right⟩
  let n := Nat.find existsStop
  have last : n ≤ b-a := Nat.find_min' existsStop (by simpa [stop, Nat.add_sub_of_le hab] using right)
  have upper : π p * π (a+n) ≤ p+(a+n) := Nat.find_spec existsStop
  have hit : p+(a+n) = π p * π (a+n) := by
    apply le_antisymm _ upper
    by_cases zero : n = 0
    · simpa [zero] using left
    have before : ¬ stop (n-1) := Nat.find_min existsStop (show n-1 < n by omega)
    change ¬ π p * π (a+(n-1)) ≤ p+(a+(n-1)) at before
    have mono := Nat.mul_le_mul_left (π p) (Nat.monotone_primeCounting (show a+(n-1) ≤ a+n by omega))
    omega
  refine ⟨a+n, by omega, by omega, hit, ?_⟩
  have rank : π p = Nat.count Nat.Prime p + 1 := by
    change Nat.count Nat.Prime (p+1) = _
    rw [Nat.count_succ, if_pos hp]
  have more := Nat.add_two_le_nth_prime (Nat.count Nat.Prime p)
  rw [Nat.nth_count hp] at more
  by_contra bad
  obtain ⟨ℓ, hℓ, ht, hr⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have sumDiv : ℓ ∣ p+(a+n) := hit ▸ dvd_mul_of_dvd_left hr _
  have dp : ℓ ∣ p := (Nat.dvd_add_iff_left ht).mpr sumDiv
  have eq := ((Nat.dvd_prime hp).mp dp).resolve_left hℓ.ne_one
  have := Nat.le_of_dvd (by omega : 0 < π p) hr
  omega

private theorem starting_surplus (p : ℕ) (large : 2^12 ≤ p) : p+p ≤ π p * π p := by
  let m := Nat.log 2 p
  have pos : 0 < p := by omega
  have level : 12 ≤ m := Nat.le_log_of_pow_le (by decide) large
  have growth : ∀ k : ℕ, 12 ≤ k → 4*(k+1)^2 ≤ 2^k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ (2 : ℕ) k]
      nlinarith [Nat.mul_le_mul hk hk]
  have power := (growth m level).trans (Nat.pow_log_le_self 2 pos.ne')
  have width : p < 2 ^ (m+1) := Nat.lt_pow_succ_log_self (by decide) p
  have upper : Nat.lcmUpto p ≤ (2^(m+1)) ^ (π p) := by
    rw [Nat.lcmUpto_eq_prod_pow_log, ← Nat.primesLE_card_eq_primeCounting, ← Finset.prod_const]
    exact Finset.prod_le_prod' fun q _ => (Nat.pow_log_le_self q pos.ne').trans width.le
  have count : p ≤ (m+1)*(π p+1) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
    calc 2^p ≤ (p+1)*Nat.lcmUpto p := Chebyshev.two_pow_le_mul_lcmUpto p
      _ ≤ 2^(m+1)*(2^(m+1))^(π p) := Nat.mul_le_mul (by omega) upper
      _ = 2^((m+1)*(π p+1)) := by rw [pow_mul, pow_succ' (2^(m+1) : ℕ) (π p)]
  have many : 2*(m+1)+1 ≤ π p := by
    by_contra! few
    have := Nat.mul_le_mul_left (m+1) (show π p+1 ≤ 2*(m+1)+1 by omega)
    nlinarith
  nlinarith [Nat.mul_le_mul_right (π p+1) many]

private theorem far_barrier (r lower : ℕ) : ∃ b : ℕ, lower ≤ b ∧ r * π b ≤ b := by
  suffices event : ∀ᶠ b : ℕ in atTop, lower ≤ b ∧ r * π b ≤ b from event.exists
  have castTop := tendsto_natCast_atTop_atTop (R := ℝ)
  have cheb := castTop.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  have grow := (Real.tendsto_log_atTop.comp castTop).eventually_ge_atTop ((r:ℝ)*(Real.log 4+1))
  filter_upwards [eventually_ge_atTop lower, eventually_ge_atTop 2, cheb, grow] with b hlow hb hcheb hlog
  refine ⟨hlow, ?_⟩
  have lp : 0 < Real.log (b:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have estimate : (π b : ℝ) * Real.log b ≤ (Real.log 4+1)*b :=
    (le_div_iff₀ lp).mp (by simpa using hcheb)
  change (r:ℝ)*(Real.log 4+1) ≤ Real.log (b:ℝ) at hlog
  have scaled := mul_le_mul_of_nonneg_left estimate (Nat.cast_nonneg r : (0:ℝ) ≤ r)
  have ceiling := mul_le_mul_of_nonneg_right hlog (Nat.cast_nonneg b : (0:ℝ) ≤ b)
  have bound : ((r:ℝ) * (π b)) * Real.log b ≤ (b:ℝ)*Real.log b := by linarith only [scaled, ceiling]
  exact_mod_cast (le_of_mul_le_mul_right bound lp)

/-- At any prescribed scale there is a mixed solution whose second summand avoids
all prime factors of the chosen modulus. The prime index itself is a multiple of it. -/
theorem OMA.a272860_mixed_wheel (M bound : ℕ) (hM : 0 < M) :
    ∃ p t : ℕ, bound < p ∧ p.Prime ∧ p ≤ t ∧ M ∣ π p ∧
      p+t = π p * π t ∧ t.Coprime M := by
  let r := M * (bound + 2^12 + 1)
  have hsize : bound + 2^12 + 1 ≤ r := Nat.le_mul_of_pos_left _ hM
  let p := Nat.nth Nat.Prime (r-1)
  have hp : p.Prime := Nat.prime_nth_prime _
  have bigger : r-1+2 ≤ p := Nat.add_two_le_nth_prime _
  have hr : π p = r := by
    change Nat.count Nat.Prime (Nat.nth Nat.Prime (r-1)+1) = r
    rw [Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime]
    omega
  obtain ⟨b, hb, upper⟩ := far_barrier (π p) p
  obtain ⟨t, ht, _, hit, cop⟩ := crossing p p b hp hb (starting_surplus p (by omega)) (by omega)
  have divides : M ∣ π p := hr ▸ dvd_mul_right M _
  exact ⟨p, t, by omega, hp, ht, divides, hit, cop.coprime_dvd_right divides⟩

theorem OMA.solution : OMA.R_oeis_a272860_R1_H1_R1.H1 := crossing

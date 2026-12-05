import OMAStatements.S_oeis_a269781

-- Problem: A269781 (every n >= 3 has an amicably refactorable partner)
-- Upstream: statements/oeis-a269781.lean (declaration OMA.S_oeis_a269781.main)
-- Statement credit: @SudharsanAnimations
--
-- Proof idea after the written proof by Chain.Ren (Asakitan/oeis-a269781, MIT licence):
-- Omega(tau(n)) <= Omega(n), since Omega(e + 1) <= e for every exponent e. So the prime
-- factors of n split into groups, one per prime power q^b of tau(n), each group with at
-- least b factors; with product D_q >= 2^b > b. Then k = prod q^(D_q - 1) has tau(n) | k and
-- exactly n divisors, and k != n because tau(n) < n for n >= 3. The Lean argument below is
-- an independent formalization (induction over coprime factorizations of tau(n)).
namespace A269781

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- `2 ^ Ω n ≤ n` for `n ≠ 0`. -/
lemma two_pow_cardFactors_le {n : ℕ} (hn : n ≠ 0) : 2 ^ (Ω n) ≤ n := by
  rw [cardFactors_apply]
  conv_rhs => rw [← Nat.prod_primeFactorsList hn]
  exact List.pow_card_le_prod _ _ (fun x hx => (Nat.prime_of_mem_primeFactorsList hx).two_le)

/-- `Ω (a + 1) ≤ a`. -/
lemma cardFactors_succ_le (a : ℕ) : Ω (a + 1) ≤ a := by
  have h1 := two_pow_cardFactors_le (Nat.succ_ne_zero a)
  have h2 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp (h1.trans h2)

/-- `Ω (τ n) ≤ Ω n`. -/
lemma cardFactors_card_divisors_le (n : ℕ) : Ω n.divisors.card ≤ Ω n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p a hp ha =>
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range,
      cardFactors_apply_prime_pow hp]
    exact cardFactors_succ_le a
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.Coprime.card_divisors_mul hab]
    have hda : a.divisors.card ≠ 0 := by
      rw [Finset.card_ne_zero]; exact Nat.nonempty_divisors.mpr (by omega)
    have hdb : b.divisors.card ≠ 0 := by
      rw [Finset.card_ne_zero]; exact Nat.nonempty_divisors.mpr (by omega)
    rw [cardFactors_mul hda hdb, cardFactors_mul (by omega) (by omega)]
    omega

/-- A divisor of `n` with exactly `j` prime factors, for `j ≤ Ω n`. -/
lemma exists_dvd_cardFactors (j : ℕ) : ∀ n : ℕ, n ≠ 0 → j ≤ Ω n →
    ∃ D, D ∣ n ∧ Ω D = j := by
  induction j with
  | zero => intro n _ _; exact ⟨1, one_dvd _, by simp⟩
  | succ j ih =>
    intro n hn hj
    have hn1 : n ≠ 1 := by rintro rfl; simp at hj
    have hp := Nat.minFac_prime hn1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm; exact hn hm
    have hΩ : Ω n = Ω m + 1 := by
      rw [hm, cardFactors_mul hp.ne_zero hm0, cardFactors_apply_prime hp]; ring
    obtain ⟨D, hD, hDj⟩ := ih m hm0 (by omega)
    refine ⟨n.minFac * D, ?_, ?_⟩
    · exact Dvd.dvd.trans (mul_dvd_mul_left _ hD) (by rw [← hm])
    · have hD0 : D ≠ 0 := by rintro rfl; simp at hD; exact hm0 hD
      rw [cardFactors_mul hp.ne_zero hD0, cardFactors_apply_prime hp]; omega

/-- For `d > 0` and `Ω d ≤ Ω n`, there is `k > 0` with `d ∣ k` and exactly `n` divisors,
whose prime factors all divide `d` when `d > 1`. -/
lemma key (d : ℕ) : 0 < d → ∀ n : ℕ, 0 < n → Ω d ≤ Ω n →
    ∃ k : ℕ, 0 < k ∧ d ∣ k ∧ k.divisors.card = n ∧
      (1 < d → ∀ p : ℕ, p.Prime → p ∣ k → p ∣ d) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | prime_pow q a hq ha =>
    intro _ n hn hΩ
    rw [cardFactors_apply_prime_pow hq] at hΩ
    have h2 := two_pow_cardFactors_le (Nat.pos_iff_ne_zero.mp hn)
    have ha2 : a < 2 ^ a := Nat.lt_two_pow_self
    have h3 : 2 ^ a ≤ 2 ^ (Ω n) := Nat.pow_le_pow_right (by norm_num) hΩ
    refine ⟨q ^ (n - 1), pow_pos hq.pos _, pow_dvd_pow q (by omega), ?_, ?_⟩
    · rw [Nat.divisors_prime_pow hq, Finset.card_map, Finset.card_range]; omega
    · intro _ p hp hpk
      have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpk)
      subst this; exact dvd_pow_self p (by omega)
  | zero => intro h; omega
  | one =>
    intro _ n hn _
    refine ⟨2 ^ (n - 1), by positivity, one_dvd _, ?_, fun h => by omega⟩
    rw [Nat.divisors_prime_pow Nat.prime_two, Finset.card_map, Finset.card_range]; omega
  | coprime a b ha hb hab iha ihb =>
    intro _ n hn hΩ
    rw [cardFactors_mul (by omega) (by omega)] at hΩ
    obtain ⟨D, ⟨n', hn'⟩, hD⟩ := exists_dvd_cardFactors (Ω a) n (by omega) (by omega)
    have hD0 : D ≠ 0 := by rintro rfl; simp at hn'; omega
    have hn'0 : n' ≠ 0 := by rintro rfl; simp at hn'; omega
    have hΩn : Ω n = Ω D + Ω n' := by rw [hn', cardFactors_mul hD0 hn'0]
    obtain ⟨ka, hka0, hka, hkaτ, hkap⟩ := iha (by omega) D (Nat.pos_of_ne_zero hD0) (by omega)
    obtain ⟨kb, hkb0, hkb, hkbτ, hkbp⟩ := ihb (by omega) n' (Nat.pos_of_ne_zero hn'0) (by omega)
    have hcop : Nat.Coprime ka kb := by
      apply Nat.coprime_of_dvd
      intro p hp h1 h2
      have hg : p ∣ Nat.gcd a b := Nat.dvd_gcd (hkap ha p hp h1) (hkbp hb p hp h2)
      rw [Nat.Coprime.gcd_eq_one hab] at hg
      exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one hg)
    refine ⟨ka * kb, Nat.mul_pos hka0 hkb0, mul_dvd_mul hka hkb, ?_, ?_⟩
    · rw [Nat.Coprime.card_divisors_mul hcop, hkaτ, hkbτ, hn']
    · intro _ p hp hpk
      rcases (Nat.Prime.dvd_mul hp).mp hpk with h | h
      · exact dvd_mul_of_dvd_left (hkap ha p hp h) _
      · exact dvd_mul_of_dvd_right (hkbp hb p hp h) _

/-- `τ n ≠ n` for `n ≥ 3`. -/
lemma card_divisors_ne_self {n : ℕ} (hn : 3 ≤ n) : n.divisors.card ≠ n := by
  intro h
  have hsub : n.divisors ⊆ Finset.Icc 1 n := by
    intro x hx
    rw [Nat.mem_divisors] at hx
    rw [Finset.mem_Icc]
    exact ⟨Nat.pos_of_dvd_of_pos hx.1 (by omega), Nat.le_of_dvd (by omega) hx.1⟩
  have heq : n.divisors = Finset.Icc 1 n :=
    Finset.eq_of_subset_of_card_le hsub (by simp [h])
  have hmem : n - 1 ∈ n.divisors := by rw [heq, Finset.mem_Icc]; omega
  rw [Nat.mem_divisors] at hmem
  have h1 : n - 1 ∣ n - (n - 1) := Nat.dvd_sub hmem.1 (dvd_refl _)
  rw [show n - (n - 1) = 1 by omega] at h1
  have := Nat.le_of_dvd one_pos h1
  omega

end A269781

theorem OMA.solution : type_of% @OMA.S_oeis_a269781.main := by
  intro n hn
  have hd : 0 < n.divisors.card :=
    Finset.card_pos.mpr (Nat.nonempty_divisors.mpr (by omega))
  obtain ⟨k, hk0, hdk, hkτ, -⟩ :=
    A269781.key n.divisors.card hd n (by omega) (A269781.cardFactors_card_divisors_le n)
  refine ⟨k, hk0, ?_, hdk, by rw [hkτ]⟩
  rintro rfl
  exact A269781.card_divisors_ne_self hn hkτ

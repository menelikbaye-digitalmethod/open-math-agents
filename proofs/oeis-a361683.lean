import OMAStatements.S_oeis_a361683
import Mathlib

open OMA.S_oeis_a361683

lemma sig (m k : ℕ) (hk : k ≠ 0) : ArithmeticFunction.sigma m k
    = ∏ s ∈ k.primeFactors, ∑ j ∈ Finset.range (k.factorization s + 1), s ^ (j * m) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization _ hk, Finsupp.prod,
    Nat.support_factorization]
  exact Finset.prod_congr rfl fun s hs =>
    ArithmeticFunction.sigma_apply_prime_pow (Nat.prime_of_mem_primeFactors hs)

lemma key (s N : ℕ) (hs : 2 ≤ s) :
    (∑ j ∈ Finset.range N, s ^ (j * 19)) * (∑ j ∈ Finset.range 19, s ^ j)
      = (∑ j ∈ Finset.range N, s ^ (j * 1)) * (∑ j ∈ Finset.range 19, (s ^ N) ^ j) := by
  have h1 : ((s:ℤ) - 1) ≠ 0 := by omega
  have h2 : ∀ j, (s:ℤ) ^ (j * 19) = ((s:ℤ) ^ 19) ^ j := fun j => by rw [← pow_mul, mul_comm]
  zify
  simp only [h2, mul_one]
  apply mul_right_cancel₀ h1
  rw [mul_assoc, geom_sum_mul, geom_sum_mul, mul_right_comm, geom_sum_mul,
    mul_comm ((s:ℤ) ^ N - 1), geom_sum_mul, ← pow_mul, ← pow_mul, mul_comm 19 N]

lemma bad (l x : ℕ) (hl : l.Prime) (h19 : l ≠ 19) (hle : l ≤ 46) :
    ¬ l ∣ ∑ j ∈ Finset.range 19, x ^ j := by
  intro h
  haveI := Fact.mk hl
  have h' : ((∑ j ∈ Finset.range 19, x ^ j : ℕ) : ZMod l) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod l) l _).2 h
  push_cast at h'
  have h1 : (x : ZMod l) ^ 19 = 1 := by
    have := geom_sum_mul (x : ZMod l) 19
    rw [h', zero_mul] at this
    exact sub_eq_zero.1 this.symm
  have h0 : (x : ZMod l) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at h1
    exact zero_ne_one h1
  have h2 : orderOf (x : ZMod l) ∣ Nat.gcd 19 (l - 1) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one h1)
      (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0))
  have h3 : Nat.gcd 19 (l - 1) = 1 := by
    have hn : ¬ 19 ∣ l - 1 := by
      intro hd
      have := hl.two_le
      have : l = 20 ∨ l = 39 := by omega
      rcases this with rfl | rfl <;> norm_num at hl
    exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hn
  rw [h3, Nat.dvd_one, orderOf_eq_one_iff] at h2
  rw [h2] at h'
  have h4 : ((19 : ℕ) : ZMod l) = 0 := by simpa using h'
  rw [CharP.cast_eq_zero_iff (ZMod l) l] at h4
  exact h19 ((Nat.prime_dvd_prime_iff_eq hl (by norm_num)).1 h4)

lemma low (k : ℕ) (h : P 19 k) : 2 ^ 46 ≤ k := by
  obtain ⟨hk, h1, h2⟩ := h
  by_contra hlt
  apply h2
  have hk0 : k ≠ 0 := by omega
  have he : ∀ s ∈ k.primeFactors, k.factorization s < 46 := by
    intro s hs
    have hsp := Nat.prime_of_mem_primeFactors hs
    have : 2 ^ k.factorization s < 2 ^ 46 :=
      ((Nat.pow_le_pow_left hsp.two_le _).trans
        (Nat.le_of_dvd hk (Nat.ordProj_dvd k s))).trans_lt (not_le.1 hlt)
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro l m hl hm
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  have hlt' : l ∣ k.divisors.card := (dvd_pow_self l hm0.ne').trans hm
  rw [Nat.card_divisors hk0] at hlt' hm h1
  obtain ⟨s, hs, hls⟩ := hl.prime.exists_mem_finset_dvd hlt'
  have hle : l ≤ 46 := (Nat.le_of_dvd (Nat.succ_pos _) hls).trans (he s hs)
  have hσ := hm.trans h1
  by_cases h19 : l = 19
  · subst h19
    have hm1 : m = 1 := by
      by_contra hne
      have h361 := (pow_dvd_pow 19 (by omega : 2 ≤ m)).trans hm
      rw [← Finset.mul_prod_erase k.primeFactors (fun p => k.factorization p + 1) hs] at h361
      have hes : k.factorization s = 18 ∨ k.factorization s = 37 := by
        have := he s hs
        omega
      have h19r : 19 ∣ ∏ x ∈ k.primeFactors.erase s, (k.factorization x + 1) := by
        rcases hes with h | h <;> rw [h, show (19:ℕ) ^ 2 = 361 from rfl] at h361 <;> omega
      obtain ⟨t, ht, htd⟩ := hl.prime.exists_mem_finset_dvd h19r
      obtain ⟨hts, ht⟩ := Finset.mem_erase.1 ht
      have hsp := Nat.prime_of_mem_primeFactors hs
      have htp := Nat.prime_of_mem_primeFactors ht
      have hs18 : s ^ 18 ∣ k :=
        (pow_dvd_pow s (by omega : 18 ≤ k.factorization s)).trans (Nat.ordProj_dvd k s)
      have ht18 : t ^ 18 ∣ k :=
        (pow_dvd_pow t (by omega : 18 ≤ k.factorization t)).trans (Nat.ordProj_dvd k t)
      have hst : (s * t) ^ 18 ∣ k := by
        rw [mul_pow]
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
          (Nat.Coprime.pow 18 18 ((Nat.coprime_primes hsp htp).2 hts.symm)) hs18 ht18
      have h6 : 6 ≤ s * t := by
        have := hsp.two_le
        have := htp.two_le
        rcases lt_or_gt_of_ne hts with h | h
        · exact Nat.mul_le_mul (show 3 ≤ s by omega) htp.two_le
        · exact Nat.mul_le_mul hsp.two_le (show 3 ≤ t by omega)
      have := (Nat.pow_le_pow_left h6 18).trans (Nat.le_of_dvd hk hst)
      norm_num at this hlt
      omega
    subst hm1
    haveI := Fact.mk hl
    have hz : ((ArithmeticFunction.sigma 19 k : ℕ) : ZMod 19)
        = ((ArithmeticFunction.sigma 1 k : ℕ) : ZMod 19) := by
      rw [sig 19 k hk0, sig 1 k hk0]
      push_cast
      refine Finset.prod_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
      rw [pow_mul, mul_one]
      exact ZMod.pow_card _
    rw [pow_one] at hσ ⊢
    rw [← CharP.cast_eq_zero_iff (ZMod 19) 19] at hσ ⊢
    rw [← hz]
    exact hσ
  · have hprod : ArithmeticFunction.sigma 19 k
          * ∏ s ∈ k.primeFactors, (∑ j ∈ Finset.range 19, s ^ j)
        = ArithmeticFunction.sigma 1 k * ∏ s ∈ k.primeFactors,
          (∑ j ∈ Finset.range 19, (s ^ (k.factorization s + 1)) ^ j) := by
      rw [sig 19 k hk0, sig 1 k hk0, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun p hp => key p _ (Nat.prime_of_mem_primeFactors hp).two_le
    have hco : Nat.Coprime (l ^ m) (∏ s ∈ k.primeFactors,
        (∑ j ∈ Finset.range 19, (s ^ (k.factorization s + 1)) ^ j)) :=
      Nat.Coprime.pow_left m (Nat.Coprime.prod_right fun p _ =>
        hl.coprime_iff_not_dvd.2 (bad l _ hl h19 hle))
    exact hco.dvd_of_dvd_mul_right (by rw [← hprod]; exact hσ.mul_right _)

lemma wit (n s l : ℕ) (hs : s.Prime) (hl : l.Prime) (h1 : (s : ZMod l) ^ n = 1)
    (h2 : (s : ZMod l) ≠ 1) : P n (s ^ (l - 1)) := by
  haveI := Fact.mk hl
  have e : l - 1 + 1 = l := by
    have := hl.two_le
    omega
  unfold P
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hs,
    ArithmeticFunction.sigma_apply_prime_pow hs, ArithmeticFunction.sigma_apply_prime_pow hs, e]
  refine ⟨pow_pos hs.pos _, ?_, ?_⟩
  · rw [← CharP.cast_eq_zero_iff (ZMod l) l]
    push_cast
    simp only [mul_comm _ n, pow_mul, h1, one_pow]
    simp
  · rw [← CharP.cast_eq_zero_iff (ZMod l) l]
    push_cast
    simp only [mul_one]
    intro h
    have := geom_sum_mul (s : ZMod l) l
    rw [h, zero_mul, ZMod.pow_card] at this
    exact h2 (sub_eq_zero.1 this.symm)

lemma aval (n : ℕ) (h : ∃ k, P n k) :
    ∃ k : ℕ, P n k ∧ a n = (k : ℤ) ∧ ∀ m, P n m → k ≤ m := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, ?_, fun m hm => Nat.find_min' h hm⟩
  unfold a
  rw [dif_pos h]
  all_goals congr

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a361683.main) := by
  intro h
  have h19 : ∃ k, P 19 k :=
    ⟨_, wit 19 223 191 (by norm_num) (by norm_num) (by decide) (by decide)⟩
  have h23 : P 23 (2 ^ (47 - 1)) :=
    wit 23 2 47 Nat.prime_two (by norm_num) (by decide) (by decide)
  have hlt := h.2 19 23 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨k, hk, hak, _⟩ := aval 19 h19
  obtain ⟨m, _, ham, hmin⟩ := aval 23 ⟨_, h23⟩
  have h1 := low k hk
  have h2 := hmin _ h23
  rw [hak, ham] at hlt
  norm_num at h1 h2
  omega

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

/-!
Strengthens and splits H2 (the high Fermat-kernel branch 128 | v_65537(n) with 256-congruence
witness q) via four new structural theorems:

1. Sharp uniform kernel bounds:
   - kernel_min_ge_2735: from |S| >= 2, 65537 in S, and the upper product bound <= 2101/2097,
     every z in S satisfies 2735 <= z. Consequently all eight small primes
     {3, 5, 7, 19, 31, 223, 991, 1783} are guaranteed simple (not in S).
   - exists_second_kernel_lt_293545: using |S| <= 20 and the lower product bound > 2501/2500,
     there exists a second repeated prime z in S \ {65537} with 2735 <= z < 293545.
2. Simple-prime successor obstructions (simple_prime_congruences):
   Because 3, 5, 7, 31, 223 are simple and already supplied by 5+1, 19+1, 223+1, 991+1, 1783+1,
   every simple prime p >= 1899 dividing n satisfies p % 3 = 1, p % 5 != 4, p % 7 != 6,
   p % 31 != 30, p % 223 != 222, and every prime r < 1899 dividing p + 1 lies in
   {2, 19, 991, 1783}.
3. Binary exponent obstructions:
   From a % 32 = 16, 48 <= a, and hsmall:
   - not_three_dvd_a: ¬ 3 | a (via 193 | 2^48 + 1),
   - not_seven_dvd_a: ¬ 7 | a (via 449 | 2^112 + 1),
   - eighty_le_a: 80 <= a,
   - five_dvd_a_forces_414721: 5 | a -> 414721 in S (via 414721 | 2^80 + 1 and 11 | 414722).
4. Clean split on the 256-congruence witness q:
   - H1: q is repeated (q in S, 2735 <= q),
   - H2: q is simple (15361 <= q, 768 | q - 1, and all successor congruence obstructions on q),
   with both branches carrying the 293545 kernel bound and the a >= 80 / ¬3|a / ¬7|a sieves.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2
-- Credit: @cole-dexter

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.FermatSuccessors
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.U3ThickKernel

theorem prime414721 : Nat.Prime 414721 := by
  have zpow : ∀ (a k b : ℕ), a ^ k % 414721 = b % 414721 → (a : ZMod 414721) ^ k = b := by
    intro a k b h
    exact_mod_cast (ZMod.natCast_eq_natCast_iff (a ^ k) b 414721).mpr h
  have p2 : (13 : ZMod 414721) ^ 2 = 169 := zpow 13 2 169 (by norm_num)
  have p4 : (13 : ZMod 414721) ^ 4 = 28561 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, p2]; exact zpow 169 2 28561 (by norm_num)
  have p8 : (13 : ZMod 414721) ^ 8 = 389235 := by rw [show (8 : ℕ) = 4 * 2 by norm_num, pow_mul, p4]; exact zpow 28561 2 389235 (by norm_num)
  have p16 : (13 : ZMod 414721) ^ 16 = 83110 := by rw [show (16 : ℕ) = 8 * 2 by norm_num, pow_mul, p8]; exact zpow 389235 2 83110 (by norm_num)
  have p32 : (13 : ZMod 414721) ^ 32 = 93845 := by rw [show (32 : ℕ) = 16 * 2 by norm_num, pow_mul, p16]; exact zpow 83110 2 93845 (by norm_num)
  have p64 : (13 : ZMod 414721) ^ 64 = 283590 := by rw [show (64 : ℕ) = 32 * 2 by norm_num, pow_mul, p32]; exact zpow 93845 2 283590 (by norm_num)
  have p128 : (13 : ZMod 414721) ^ 128 = 177059 := by rw [show (128 : ℕ) = 64 * 2 by norm_num, pow_mul, p64]; exact zpow 283590 2 177059 (by norm_num)
  have p256 : (13 : ZMod 414721) ^ 256 = 299649 := by rw [show (256 : ℕ) = 128 * 2 by norm_num, pow_mul, p128]; exact zpow 177059 2 299649 (by norm_num)
  have p512 : (13 : ZMod 414721) ^ 512 = 353096 := by rw [show (512 : ℕ) = 256 * 2 by norm_num, pow_mul, p256]; exact zpow 299649 2 353096 (by norm_num)
  have y3 : (13 : ZMod 414721) ^ 1536 = 268268 := by rw [show (1536 : ℕ) = 512 * 3 by norm_num, pow_mul, p512]; exact zpow 353096 3 268268 (by norm_num)
  have y9 : (13 : ZMod 414721) ^ 4608 = 272457 := by rw [show (4608 : ℕ) = 1536 * 3 by norm_num, pow_mul, y3]; exact zpow 268268 3 272457 (by norm_num)
  have y27 : (13 : ZMod 414721) ^ 13824 = 104087 := by rw [show (13824 : ℕ) = 4608 * 3 by norm_num, pow_mul, y9]; exact zpow 272457 3 104087 (by norm_num)
  have y81 : (13 : ZMod 414721) ^ 41472 = 298101 := by rw [show (41472 : ℕ) = 13824 * 3 by norm_num, pow_mul, y27]; exact zpow 104087 3 298101 (by norm_num)
  have h207360 : (13 : ZMod 414721) ^ 207360 = 414720 := by rw [show (207360 : ℕ) = 41472 * 5 by norm_num, pow_mul, y81]; exact zpow 298101 5 414720 (by norm_num)
  have h414720 : (13 : ZMod 414721) ^ 414720 = 1 := by rw [show (414720 : ℕ) = 207360 * 2 by norm_num, pow_mul, h207360]; exact zpow 414720 2 1 (by norm_num)
  have h82944 : (13 : ZMod 414721) ^ 82944 = 278647 := by rw [show (82944 : ℕ) = 41472 * 2 by norm_num, pow_mul, y81]; exact zpow 298101 2 278647 (by norm_num)
  have y27sq : (13 : ZMod 414721) ^ 27648 = 346886 := by rw [show (27648 : ℕ) = 13824 * 2 by norm_num, pow_mul, y27]; exact zpow 104087 2 346886 (by norm_num)
  have h138240 : (13 : ZMod 414721) ^ 138240 = 114624 := by rw [show (138240 : ℕ) = 27648 * 5 by norm_num, pow_mul, y27sq]; exact zpow 346886 5 114624 (by norm_num)
  have zne : ∀ (a : ℕ), a % 414721 ≠ 1 % 414721 → (a : ZMod 414721) ≠ 1 := by
    intro a h heq
    exact h ((ZMod.natCast_eq_natCast_iff a 1 414721).mp (by simpa using heq))
  apply lucas_primality 414721 (13 : ZMod 414721)
  · exact h414720
  · intro q hq hqd
    have hfac : 414721 - 1 = 2 ^ 10 * 3 ^ 4 * 5 := by norm_num
    rw [hfac] at hqd
    have hq_mem : q = 2 ∨ q = 3 ∨ q = 5 := by
      rcases hq.dvd_mul.mp hqd with h1 | h5
      · rcases hq.dvd_mul.mp h1 with h2 | h3
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow h3)))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5))
    rcases hq_mem with rfl | rfl | rfl
    · rw [show (414721 - 1) / 2 = 207360 by norm_num, h207360]; exact zne 414720 (by norm_num)
    · rw [show (414721 - 1) / 3 = 138240 by norm_num, h138240]; exact zne 114624 (by norm_num)
    · rw [show (414721 - 1) / 5 = 82944 by norm_num, h82944]; exact zne 278647 (by norm_num)

theorem kernel_min_ge_2735 {S : Finset ℕ}
    (hsize : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hc : 2 ≤ S.card) (h65537 : 65537 ∈ S) :
    ∀ z ∈ S, 2735 ≤ z := by
  intro z hz
  by_cases hzeq : z = 65537
  · omega
  let f (x : ℕ) : ℚ := ((x : ℚ) + 1) / ((x : ℚ) - 2 - (S.card : ℚ))
  have h1 (x : ℕ) (hx : x ∈ S) : 1 ≤ f x := by
    dsimp [f]
    have hxcard : (S.card : ℚ) + 3 ≤ (x : ℚ) := by exact_mod_cast (hsize x hx).2
    rw [le_div_iff₀ (by linarith)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hsub : ({z, 65537} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hz
    · rw [Finset.mem_singleton.mp hx]; exact h65537
  have hprod := Finset.prod_le_prod_of_subset_of_one_le (f := f) hsub
    (fun x hx => le_trans zero_le_one (h1 x (hsub hx)))
    (fun x hx _ => h1 x hx)
  rw [Finset.prod_pair hzeq] at hprod
  have hle : f z * f 65537 ≤ 2101 / 2097 := hprod.trans hX
  have hsc : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hc
  have hzcard : (S.card : ℚ) + 3 ≤ (z : ℚ) := by exact_mod_cast (hsize z hz).2
  have hz128 : (128 : ℚ) ≤ (z : ℚ) := by exact_mod_cast (hsize z hz).1
  have h65card : (S.card : ℚ) + 3 ≤ (65537 : ℚ) := by exact_mod_cast (hsize 65537 h65537).2
  have hfz : ((z : ℚ) + 1) / ((z : ℚ) - 4) ≤ f z := by
    dsimp [f]
    apply div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hf65 : (65538 : ℚ) / 65533 ≤ f 65537 := by
    dsimp [f]
    have : (65537 : ℚ) + 1 = 65538 := by norm_num
    rw [this]
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hmul : (((z : ℚ) + 1) / ((z : ℚ) - 4)) * (65538 / 65533) ≤ 2101 / 2097 := by
    have hpos1 : 0 ≤ ((z : ℚ) + 1) / ((z : ℚ) - 4) := by
      apply div_nonneg <;> linarith
    have hpos2 : 0 ≤ f 65537 := le_trans zero_le_one (h1 65537 h65537)
    exact (mul_le_mul hfz hf65 (by norm_num) (le_trans hpos1 hfz)).trans hle
  have hden : 0 < (z : ℚ) - 4 := by linarith
  have hzq : (2734 : ℚ) < (z : ℚ) := by
    have hclear : ((z : ℚ) + 1) * 65538 * 2097 ≤ 2101 * 65533 * ((z : ℚ) - 4) := by
      have h1' : ((z : ℚ) + 1) * 65538 / (((z : ℚ) - 4) * 65533) ≤ 2101 / 2097 := by
        simpa [div_mul_div_comm] using hmul
      rw [div_le_div_iff₀ (by positivity) (by norm_num)] at h1'
      linarith
    linarith
  by_contra! hlt
  have hzq' : (z : ℚ) ≤ 2734 := by exact_mod_cast (show z ≤ 2734 by omega)
  linarith

theorem exists_second_kernel_lt_293545 {S : Finset ℕ}
    (hsize : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hY : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hc : 2 ≤ S.card) (h65537 : 65537 ∈ S) :
    ∃ z ∈ S, z ≠ 65537 ∧ 2735 ≤ z ∧ z < 293545 := by
  have hcard : S.card ≤ 20 := card_le_twenty hc (fun z hz => (hsize z hz).2) hX hY
  have hmin := kernel_min_ge_2735 hsize hX hc h65537
  by_contra! hall
  let f (z : ℕ) : ℚ := 1 + 5 / (z : ℚ)
  let b : ℚ := 1 + 5 / 293545
  have hsub : ({65537} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr h65537
  have hsc : (S \ {65537}).card ≤ 19 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_singleton]
    omega
  have hp (z : ℕ) (hz : z ∈ S \ {65537}) : f z ≤ b := by
    obtain ⟨hs, hne⟩ := Finset.mem_sdiff.mp hz
    have hne' : z ≠ 65537 := by simpa only [Finset.mem_singleton] using hne
    have hge : 293545 ≤ z := hall z hs hne' (hmin z hs)
    have hzq : (293545 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hge
    dsimp [f, b]
    exact add_le_add (le_refl (1 : ℚ)) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hzq)
  have he : ∏ z ∈ S \ {65537}, f z ≤ b ^ (S \ {65537}).card := by
    calc
      _ ≤ ∏ _z ∈ S \ {65537}, b := Finset.prod_le_prod (fun z _ => by dsimp [f]; positivity) hp
      _ = _ := by simp
  have hb : 1 ≤ b := by norm_num [b]
  have ht := he.trans (pow_le_pow_right₀ hb hsc)
  have hpos : 0 ≤ f 65537 := by dsimp [f]; positivity
  have hbase : b ^ 19 * f 65537 ≤ 2501 / 2500 := by
    norm_num [b, f]
  have hprod : ∏ z ∈ S, f z ≤ 2501 / 2500 := by
    rw [← Finset.prod_sdiff hsub, Finset.prod_singleton]
    exact (mul_le_mul_of_nonneg_right ht hpos).trans hbase
  exact hY.not_ge hprod

lemma simple_not_dvd_succ {n s t p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 2735 ≤ z)
    (hs : s.Prime) (hs2 : s ≠ 2) (hslt : s < 2735)
    (ht : t.Prime) (ht2 : t ≠ 2) (htlt : t < 2735) (htn : t ∣ n) (hstd : s ∣ 1 + t)
    (hp : p.Prime) (hpn : p ∣ n) (hpnsq : ¬ p ^ 2 ∣ n) (hpt : p ≠ t) :
    ¬ s ∣ p + 1 := by
  intro hsp
  have hnsq_s : ¬ s ^ 2 ∣ n := fun hd =>
    (Nat.not_le_of_lt hslt) (hmin s ((hS s).mpr ⟨hs, hs2, hd⟩))
  have hnsq_t : ¬ t ^ 2 ∣ n := fun hd =>
    (Nat.not_le_of_lt htlt) (hmin t ((hS t).mpr ⟨ht, ht2, hd⟩))
  have hfac_t : n.factorization t = 1 := by
    have h1 := (ht.pow_dvd_iff_le_factorization hn.2.ne').mp (show t ^ 1 ∣ n by simpa using htn)
    have h2 := mt (ht.pow_dvd_iff_le_factorization hn.2.ne').mpr hnsq_t
    omega
  have hfac_p : n.factorization p = 1 := by
    have h1 := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp (show p ^ 1 ∣ n by simpa using hpn)
    have h2 := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hpnsq
    omega
  have hpmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
  have htmem : t ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨ht, htn, hn.2.ne'⟩
  have hss : s * s ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase _ _ hpmem,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hpt.symm, htmem⟩), ← mul_assoc]
    have hd1 : s ∣ 1 + p ^ n.factorization p := by rw [hfac_p, pow_one, add_comm]; exact hsp
    have hd2 : s ∣ 1 + t ^ n.factorization t := by rw [hfac_t, pow_one]; exact hstd
    exact Dvd.dvd.mul_right (mul_dvd_mul hd1 hd2) _
  have hcop : Nat.Coprime (s * s) 2 := by
    have hc : Nat.Coprime s 2 := (Nat.coprime_primes hs Nat.prime_two).mpr hs2
    exact hc.mul_left hc
  have hsq : s ^ 2 ∣ n := by
    rw [sq]
    exact hcop.dvd_of_dvd_mul_left hss
  exact hnsq_s hsq

theorem simple_prime_congruences {n p : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 2735 ≤ z)
    (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (hsmall : ∀ r : ℕ, r.Prime → r ∣ n → r < 1899 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 991 ∨ r = 1783)
    (hp : p.Prime) (hplo : 1899 ≤ p) (hpn : p ∣ n) (hpnsq : ¬ p ^ 2 ∣ n) :
    p % 3 = 1 ∧ p % 5 ≠ 4 ∧ p % 7 ≠ 6 ∧ p % 31 ≠ 30 ∧ p % 223 ≠ 222 ∧
    ∀ r : ℕ, r.Prime → r < 1899 → r ∣ p + 1 → r = 2 ∨ r = 19 ∨ r = 991 ∨ r = 1783 := by
  have hn3 : ¬ 3 ∣ p + 1 := simple_not_dvd_succ (s := 3) (t := 5) hn hS hmin (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h5 (by decide) hp hpn hpnsq (Nat.ne_of_gt (lt_of_lt_of_le (by decide) hplo))
  have hn5 : ¬ 5 ∣ p + 1 := simple_not_dvd_succ (s := 5) (t := 19) hn hS hmin (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) h19 (by decide) hp hpn hpnsq (Nat.ne_of_gt (lt_of_lt_of_le (by decide) hplo))
  have hn7 : ¬ 7 ∣ p + 1 := simple_not_dvd_succ (s := 7) (t := 223) hn hS hmin (by decide) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) h223 (by decide) hp hpn hpnsq (Nat.ne_of_gt (lt_of_lt_of_le (by decide) hplo))
  have hn31 : ¬ 31 ∣ p + 1 := simple_not_dvd_succ (s := 31) (t := 991) hn hS hmin (by decide) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) h991 (by decide) hp hpn hpnsq (Nat.ne_of_gt (lt_of_lt_of_le (by decide) hplo))
  have hn223 : ¬ 223 ∣ p + 1 := simple_not_dvd_succ (s := 223) (t := 1783) hn hS hmin (by norm_num) (by decide) (by decide)
    (by norm_num) (by decide) (by decide) h1783 (by decide) hp hpn hpnsq (Nat.ne_of_gt (lt_of_lt_of_le (by decide) hplo))
  have hp3 : p % 3 = 1 := by
    have hne0 : p % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have hpeq : 3 = p := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
      clear * - hplo hpeq
      omega
    have hne2 : p % 3 ≠ 2 := fun h2 => hn3 (by clear * - h2; omega)
    clear * - hne0 hne2
    omega
  refine ⟨hp3, fun h => hn5 (by clear * - h; omega), fun h => hn7 (by clear * - h; omega),
    fun h => hn31 (by clear * - h; omega), fun h => hn223 (by clear * - h; omega), ?_⟩
  intro r hr hrlt hrp
  by_cases hr2 : r = 2
  · exact Or.inl hr2
  have hfac_p : n.factorization p = 1 := by
    have h1 := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp (show p ^ 1 ∣ n by simpa using hpn)
    have h2 := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hpnsq
    clear * - h1 h2
    omega
  have hrn : r ∣ n := component hn hp hpn ((Nat.coprime_primes hr Nat.prime_two).mpr hr2)
    (by rw [hfac_p, pow_one, add_comm]; exact hrp)
  rcases hsmall r hr hrn hrlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact False.elim (hn3 hrp)
  · exact False.elim (hn5 hrp)
  · exact False.elim (hn7 hrp)
  · exact Or.inr (Or.inl rfl)
  · exact False.elim (hn31 hrp)
  · exact False.elim (hn223 hrp)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

lemma two_pow_odd_factor {n k q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h48 : 48 ≤ padicValNat 2 n) (hmod : padicValNat 2 n % (2 * k) = k)
    (hq : q.Coprime 2) (hd : q ∣ 2 ^ k + 1) : q ∣ n := by
  have h2pos : 0 < n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]; omega
  have h2n : 2 ∣ n := (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn.2.ne').mpr h2pos
  have ha : padicValNat 2 n = k * (2 * (padicValNat 2 n / (2 * k)) + 1) := by
    have := Nat.mod_add_div (padicValNat 2 n) (2 * k)
    rw [hmod] at this
    linarith
  have hodd : Odd (2 * (padicValNat 2 n / (2 * k)) + 1) := ⟨_, rfl⟩
  have hbase : 2 ^ k + 1 ∣ 1 + 2 ^ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two, ha, pow_mul, add_comm 1]
    simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (2 ^ k) 1
  exact component hn Nat.prime_two h2n hq (hd.trans hbase)

theorem not_three_dvd_a {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsmall : ∀ r : ℕ, r.Prime → r ∣ n → r < 1899 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 991 ∨ r = 1783)
    (h48 : 48 ≤ padicValNat 2 n) (ha : padicValNat 2 n % 32 = 16) :
    ¬ 3 ∣ padicValNat 2 n := by
  intro h3
  have hmod : padicValNat 2 n % (2 * 48) = 48 := by
    obtain ⟨m, hm⟩ := h3
    omega
  have hd193 : 193 ∣ 2 ^ 48 + 1 := ⟨1458419568449, by norm_num⟩
  have h193n : 193 ∣ n := two_pow_odd_factor hn h48 hmod (by decide) hd193
  have hlo := hsmall 193 (by norm_num) h193n (by decide)
  omega

theorem not_seven_dvd_a {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsmall : ∀ r : ℕ, r.Prime → r ∣ n → r < 1899 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 991 ∨ r = 1783)
    (h48 : 48 ≤ padicValNat 2 n) (ha : padicValNat 2 n % 32 = 16) :
    ¬ 7 ∣ padicValNat 2 n := by
  intro h7
  have hmod : padicValNat 2 n % (2 * 112) = 112 := by
    obtain ⟨m, hm⟩ := h7
    omega
  have hd449 : 449 ∣ 2 ^ 112 + 1 := ⟨11564135542393825453297319218753, by norm_num⟩
  have h449n : 449 ∣ n := two_pow_odd_factor hn h48 hmod (by decide) hd449
  have hlo := hsmall 449 (by norm_num) h449n (by decide)
  omega

theorem eighty_le_a {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hsmall : ∀ r : ℕ, r.Prime → r ∣ n → r < 1899 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 991 ∨ r = 1783)
    (h48 : 48 ≤ padicValNat 2 n) (ha : padicValNat 2 n % 32 = 16) :
    80 ≤ padicValNat 2 n := by
  have hn3 := not_three_dvd_a hn hsmall h48 ha
  omega

theorem five_dvd_a_forces_414721 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hsmall : ∀ r : ℕ, r.Prime → r ∣ n → r < 1899 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 991 ∨ r = 1783)
    (h48 : 48 ≤ padicValNat 2 n) (ha : padicValNat 2 n % 32 = 16)
    (h5a : 5 ∣ padicValNat 2 n) : 414721 ∈ S := by
  have hmod : padicValNat 2 n % (2 * 80) = 80 := by
    obtain ⟨m, hm⟩ := h5a
    omega
  have hd : 414721 ∣ 2 ^ 80 + 1 := ⟨2915034009887681537, by norm_num⟩
  have h414n : 414721 ∣ n := two_pow_odd_factor hn h48 hmod (by decide) hd
  have hn11 : ¬ 11 ∣ n := by
    intro h11
    have hlo := hsmall 11 (by norm_num) h11 (by decide)
    omega
  have hsq : 414721 ^ 2 ∣ n := force_square hn prime414721 h414n (q := 11) (by decide) (by decide) hn11
  exact (hS 414721).mpr ⟨prime414721, by decide, hsq⟩

/-- High branch where the 256-congruence witness q is repeated (q in S), with sharp kernel bounds
    and binary exponent obstructions. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2735 ≤ z ∧ S.card + 3 ≤ z) →
    S.card ≤ 20 →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 80 ≤ padicValNat 2 n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    (5 ∣ padicValNat 2 n → 414721 ∈ S) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    128 ∣ n.factorization 65537 →
    (∃ z ∈ S, z ≠ 65537 ∧ 2735 ≤ z ∧ z < 293545) →
    (∃ q : ℕ, q.Prime ∧ 2735 ≤ q ∧ q ≠ 65537 ∧ q ∈ S ∧
      q ∣ 65537 ^ n.factorization 65537 + 1 ∧ 256 ∣ q - 1 ∧ (q : ZMod 65537) ^ 16 ≠ 1) →
    padicValNat 2 n ≤ A

/-- High branch where the 256-congruence witness q is simple (not in S), forcing 15361 <= q,
    768 | q - 1, and all simple-prime successor congruence obstructions on q. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2735 ≤ z ∧ S.card + 3 ≤ z) →
    S.card ≤ 20 →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 80 ≤ padicValNat 2 n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    (5 ∣ padicValNat 2 n → 414721 ∈ S) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    128 ∣ n.factorization 65537 →
    (∃ z ∈ S, z ≠ 65537 ∧ 2735 ≤ z ∧ z < 293545) →
    (∃ q : ℕ, q.Prime ∧ 15361 ≤ q ∧ q ≠ 65537 ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n ∧
      q ∣ 65537 ^ n.factorization 65537 + 1 ∧ 768 ∣ q - 1 ∧ (q : ZMod 65537) ^ 16 ≠ 1 ∧
      q % 5 ≠ 4 ∧ q % 7 ≠ 6 ∧ q % 31 ≠ 30 ∧ q % 223 ≠ 222 ∧
      ∀ r : ℕ, r.Prime → r < 1899 → r ∣ q + 1 → r = 2 ∨ r = 19 ∨ r = 991 ∨ r = 1783) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS hsize hX h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h48 hY hc ha hF h128 hwit
  have h65537 : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num, by decide, hF⟩
  have hmin := kernel_min_ge_2735 hsize hX hc h65537
  have hsize' : ∀ z ∈ S, 2735 ≤ z ∧ S.card + 3 ≤ z := fun z hz => ⟨hmin z hz, (hsize z hz).2⟩
  have hcard : S.card ≤ 20 := card_le_twenty hc (fun z hz => (hsize z hz).2) hX hY
  have hsecond := exists_second_kernel_lt_293545 hsize hX hY hc h65537
  have hn3 := not_three_dvd_a hn hsmall h48 ha
  have hn7 := not_seven_dvd_a hn hsmall h48 ha
  have h80 := eighty_le_a hn hsmall h48 ha
  have h5f : 5 ∣ padicValNat 2 n → 414721 ∈ S := fun h5a =>
    five_dvd_a_forces_414721 hn hS hsmall h48 ha h5a
  obtain ⟨q, hq, hqlo, hqF, hqn, hqroot, hq256, hq16, hqcase⟩ := hwit
  by_cases hqsq : q ^ 2 ∣ n
  · have hqS : q ∈ S := (hS q).mpr ⟨hq, Nat.ne_of_gt (lt_of_lt_of_le (by decide) hqlo), hqsq⟩
    have hq2735 : 2735 ≤ q := hmin q hqS
    exact (hA n hn hns S hS hsize' hcard hX h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h80 hn3 hn7 h5f hY hc ha hF h128 hsecond ⟨q, hq, hq2735, hqF, hqS, hqroot, hq256, hq16⟩).trans (le_max_left _ _)
  · have hq15361 : 15361 ≤ q := hqcase.resolve_right hqsq
    obtain ⟨hq3, hq5, hq7, hq31, hq223, hqsucc⟩ :=
      simple_prime_congruences hn hS hmin h5 h19 h223 h991 h1783 hsmall hq hqlo hqn hqsq
    have hq768 : 768 ∣ q - 1 := by
      have h3dvd : 3 ∣ q - 1 := Nat.dvd_of_mod_eq_zero (by
        have h1 : 1 ≤ q := le_trans (by decide : 1 ≤ 1899) hqlo
        clear * - hq3 h1
        omega)
      have hlcm : Nat.lcm 256 3 ∣ q - 1 := Nat.lcm_dvd hq256 h3dvd
      rwa [show Nat.lcm 256 3 = 768 by decide] at hlcm
    exact (hB n hn hns S hS hsize' hcard hX h4 h3 h5 h7 h19 hall h16 h64 h31 hsmall h223 h991 h1783 h80 hn3 hn7 h5f hY hc ha hF h128 hsecond ⟨q, hq, hq15361, hqF, hqn, hqsq, hqroot, hq768, hq16, hq5, hq7, hq31, hq223, hqsucc⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1

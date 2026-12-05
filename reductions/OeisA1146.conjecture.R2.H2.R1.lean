import OMAReductions.R_OeisA1146_conjecture_R2

-- Reduction OeisA1146.conjecture.R2.H2.R1 of step OeisA1146.conjecture.R2.H2
-- Credit: @galkatz373

/-!
# Fermat factorization, Euler-Lucas congruence, 255-divisibility, and elimination of t = 5, 6 for OeisA1146.R2.H2

For any `k > 1`, `t ≥ 5` with `orderOf (2 : ZMod (k - 1)) = 2 ^ t`, `2 ^ t ∣ k`,
`orderOf (2 : ZMod (k + 1)) ∣ k`, and `orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k`:
1. **Fermat-product decomposition:** `k - 1 ∣ 2 ^ (2 ^ t) - 1 = ∏_{i < t} (2 ^ (2 ^ i) + 1)` with
   `¬ (k - 1 ∣ 2 ^ (2 ^ (t - 1)) - 1)`.
2. **Euler-Lucas theorem:** for every `i ≥ 2` and prime `q ∣ 2 ^ (2 ^ i) + 1`, using the explicit
   square root `z = 2^(2^(i-2)) * (2^(2^(i-1)) - 1)` of `2` in `ZMod q`, we have `orderOf z = 2 ^ (i + 2)`
   and therefore `2 ^ (i + 2) ∣ q - 1`.
3. **Forced divisibility by `255`:** every prime divisor of `∏_{3 ≤ i < t} F_i` is `≡ 1 (mod 32)`,
   whereas `32 ∣ 2 ^ t ∣ k` forces `k - 1 ≡ 31 (mod 32)`. Checking the 8 divisors of `255 = 3 * 5 * 17`
   forces `255 ∣ k - 1` (hence `k ≡ 256 (mod 8160)`), and forces a prime `q ∣ k - 1` with
   `q ∣ 2 ^ (2 ^ (t - 1)) + 1` and `2 ^ (t + 1) ∣ q - 1`.
4. **Complete elimination of `t = 5` and `t = 6`:** using `F_4 = 65537` and `F_5 = 641 * 6700417`
   (with primality of `6700417` certified directly via Euler-Lucas), every non-power-of-two candidate
   for `t ∈ {5, 6}` fails either `orderOf (2 : ZMod (k + 1)) ∣ k` or `orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k`
   at an explicit small prime witness `p ≤ 53`.

This reduces `OeisA1146.R2.H2` to `7 ≤ t` with `255 ∣ k - 1`, strict proper divisibility
`k - 1 < 2 ^ (2 ^ t) - 1`, and an explicit prime divisor `q ∣ F_{t - 1}` of `k - 1`, split by
whether `257 ∣ k - 1` (`H1`: `¬ 257 ∣ k - 1`; `H2`: `65535 ∣ k - 1`).
-/

namespace OMA.R_OeisA1146_conjecture_R2_H2_R1

open Finset
open OMA.R_OeisA1146_conjecture_R2

private theorem fermat_prod (t : ℕ) :
    (∏ i ∈ range t, (2 ^ 2 ^ i + 1)) = 2 ^ 2 ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ, ih]
    set A := 2 ^ 2 ^ t
    have hA1 : 1 ≤ A := Nat.one_le_pow _ 2 (by decide)
    have hsq : A * A = 2 ^ 2 ^ (t + 1) := by
      dsimp only [A]
      rw [← pow_add, ← two_mul, ← pow_succ']
    have hdiff : (A - 1) * (A + 1) = A * A - 1 := by
      zify [hA1, show 1 ≤ A * A from Nat.mul_pos hA1 hA1]
      ring
    rw [hdiff, hsq]

private theorem fermat_odd (i : ℕ) : Odd (2 ^ 2 ^ i + 1) := by
  have hpos : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpos
  refine ⟨2 ^ m, ?_⟩
  rw [hm, pow_succ']

private theorem two_ne_zero_zmod_of_odd_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (2 : ZMod q) ≠ 0 := by
  intro h
  have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have hge := hq.two_le
  omega

/-- Euler-Lucas theorem: every prime divisor `q` of `F_i = 2^(2^i) + 1` (`i ≥ 2`) satisfies
`2 ^ (i + 2) ∣ q - 1`. -/
private theorem euler_lucas {i q : ℕ} (hi : 2 ≤ i) (hq : q.Prime)
    (hdvd : q ∣ 2 ^ 2 ^ i + 1) : 2 ^ (i + 2) ∣ q - 1 := by
  have hq2 : q ≠ 2 := by
    intro h2
    subst h2
    have hodd := fermat_odd i
    rw [Nat.odd_iff] at hodd
    have := Nat.mod_eq_zero_of_dvd hdvd
    omega
  letI : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod_of_odd_prime hq hq2
  have hpow_neg : (2 : ZMod q) ^ (2 ^ i) = -1 := by
    have h0 : ((2 ^ 2 ^ i + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  set a : ZMod q := (2 : ZMod q) ^ (2 ^ (i - 1))
  set b : ZMod q := (2 : ZMod q) ^ (2 ^ (i - 2))
  have hb2 : b ^ 2 = a := by
    dsimp only [a, b]
    rw [← pow_mul, ← pow_succ, show i - 2 + 1 = i - 1 by omega]
  have ha2 : a ^ 2 = -1 := by
    dsimp only [a]
    rw [← pow_mul, ← pow_succ, show i - 1 + 1 = i by omega]
    exact hpow_neg
  set z : ZMod q := b * (a - 1)
  have hz2 : z ^ 2 = 2 := by
    calc z ^ 2 = b ^ 2 * (a ^ 2 - 2 * a + 1) := by dsimp only [z]; ring
      _ = a * (-1 - 2 * a + 1) := by rw [hb2, ha2]
      _ = -2 * a ^ 2 := by ring
      _ = 2 := by rw [ha2]; ring
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0, zero_pow (by decide : 2 ≠ 0)] at hz2
    exact h2ne hz2.symm
  have hpow1 : z ^ (2 ^ (i + 1)) = -1 := by
    rw [show 2 ^ (i + 1) = 2 * 2 ^ i by rw [pow_succ'], pow_mul, hz2, hpow_neg]
  have hpow2 : z ^ (2 ^ (i + 2)) = 1 := by
    rw [show 2 ^ (i + 2) = 2 ^ (i + 1) * 2 by rw [pow_succ], pow_mul, hpow1]
    ring
  have hneg1_ne : (-1 : ZMod q) ≠ 1 := by
    intro h
    apply h2ne
    calc (2 : ZMod q) = 1 - (-1) := by ring
      _ = 0 := by rw [h, sub_self]
  have hord_dvd : orderOf z ∣ 2 ^ (i + 2) := orderOf_dvd_of_pow_eq_one hpow2
  have hord_not_dvd : ¬ orderOf z ∣ 2 ^ (i + 1) := fun h =>
    hneg1_ne (hpow1 ▸ orderOf_dvd_iff_pow_eq_one.mp h)
  obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hj : j = i + 2 := by
    by_contra hne
    have hle1 : j ≤ i + 1 := by omega
    apply hord_not_dvd
    rw [hj_eq]
    exact pow_dvd_pow 2 hle1
  have hord_eq : orderOf z = 2 ^ (i + 2) := hj ▸ hj_eq
  exact hord_eq ▸ ZMod.orderOf_dvd_card_sub_one hz_ne

private theorem fermat_big_prime_mod32 {t q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ ∏ i ∈ Ico 3 t, (2 ^ 2 ^ i + 1)) : q % 32 = 1 := by
  rw [hq.prime.dvd_finsetProd_iff] at hdvd
  obtain ⟨i, hi_mem, hi_dvd⟩ := hdvd
  have hi3 : 3 ≤ i := (mem_Ico.mp hi_mem).1
  have hEL := euler_lucas (by omega : 2 ≤ i) hq hi_dvd
  have h32 : 32 ∣ q - 1 := dvd_trans (pow_dvd_pow 2 (by omega : 5 ≤ i + 2)) hEL
  obtain ⟨m, hm⟩ := h32
  have hq1 : 1 ≤ q := hq.pos
  omega

private theorem mod32_one_of_primes_mod32 {n : ℕ} (hn : 0 < n)
    (hprimes : ∀ q : ℕ, q.Prime → q ∣ n → q % 32 = 1) : n % 32 = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1; decide
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      have hpn : p ∣ n := Nat.minFac_dvd n
      obtain ⟨m, hm⟩ := hpn
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        omega
      have hm_lt : m < n := by
        have hp2 := hp.two_le
        nlinarith only [hm, hp2, hm_pos]
      have hp32 : p % 32 = 1 := hprimes p hp (hm ▸ dvd_mul_right p m)
      have hm32 : m % 32 = 1 := ih m hm_lt hm_pos (fun q hq hqm =>
        hprimes q hq (hm ▸ dvd_mul_of_dvd_right hqm p))
      rw [hm, Nat.mul_mod, hp32, hm32]

private theorem dvd_mersenne_of_orderOf_eq {k t : ℕ}
    (hord : orderOf (2 : ZMod (k - 1)) = 2 ^ t) : k - 1 ∣ 2 ^ 2 ^ t - 1 := by
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mp
  apply (ZMod.natCast_eq_natCast_iff 1 (2 ^ 2 ^ t) (k - 1)).mp
  have hpow : (2 : ZMod (k - 1)) ^ (2 ^ t) = 1 := by
    rw [← hord]; exact pow_orderOf_eq_one _
  simpa [Nat.cast_pow] using hpow.symm

private theorem dvd_255_of_orderOf {k t : ℕ} (ht : 5 ≤ t) (hk : 1 < k)
    (hord : orderOf (2 : ZMod (k - 1)) = 2 ^ t) (hdvd_k : 2 ^ t ∣ k) :
    255 ∣ k - 1 := by
  have hk_dvd_M : k - 1 ∣ 2 ^ 2 ^ t - 1 := dvd_mersenne_of_orderOf_eq hord
  have hprod_split : 2 ^ 2 ^ t - 1 = 255 * ∏ i ∈ Ico 3 t, (2 ^ 2 ^ i + 1) := by
    rw [← fermat_prod t]
    have hsplit : range t = range 3 ∪ Ico 3 t := by
      ext x; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdis : Disjoint (range 3) (Ico 3 t) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_range] at hx1
      simp only [mem_Ico] at hx2
      omega
    rw [hsplit, prod_union hdis]
    have h255 : (∏ i ∈ range 3, (2 ^ 2 ^ i + 1)) = 255 := by decide
    rw [h255]
  rw [hprod_split] at hk_dvd_M
  obtain ⟨a, b, ha, hb, hab⟩ := dvd_mul.mp hk_dvd_M
  have hb_pos : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0, mul_zero] at hab
    omega
  have hb32 : b % 32 = 1 := mod32_one_of_primes_mod32 hb_pos fun q hq hqb =>
    fermat_big_prime_mod32 hq (hqb.trans hb)
  have h32k : 32 ∣ k := dvd_trans (pow_dvd_pow 2 ht) hdvd_k
  have hk32 : (k - 1) % 32 = 31 := by
    obtain ⟨m, hm⟩ := h32k
    have hm1 : 1 ≤ m := by omega
    omega
  have ha32 : a % 32 = 31 := by
    rw [hab, Nat.mul_mod, hb32, mul_one, Nat.mod_mod] at hk32
    exact hk32
  have ha_eq : a = 255 := by
    obtain ⟨x, y, hx, hy, rfl⟩ := dvd_mul.mp (show a ∣ 3 * (5 * 17) from ha)
    obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul.mp hy
    have hx_c : x = 1 ∨ x = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hx
    have hu_c : u = 1 ∨ u = 5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hu
    have hv_c : v = 1 ∨ v = 17 := (Nat.dvd_prime (by decide : Nat.Prime 17)).mp hv
    rcases hx_c with rfl | rfl <;> rcases hu_c with rfl | rfl <;> rcases hv_c with rfl | rfl <;> omega
  rw [hab, ha_eq]
  exact dvd_mul_right 255 b

private theorem exists_prime_dvd_fermat_top {k t : ℕ} (ht : 5 ≤ t) (hk : 1 < k)
    (hord : orderOf (2 : ZMod (k - 1)) = 2 ^ t) :
    ∃ q : ℕ, q.Prime ∧ q ∣ k - 1 ∧ q ∣ 2 ^ 2 ^ (t - 1) + 1 ∧ 2 ^ (t + 1) ∣ q - 1 := by
  have hk_dvd_M : k - 1 ∣ 2 ^ 2 ^ t - 1 := dvd_mersenne_of_orderOf_eq hord
  have hk_not_half : ¬ k - 1 ∣ 2 ^ 2 ^ (t - 1) - 1 := by
    intro hhalf
    have hpow := pow_two_eq_one_of_dvd hhalf
    have hdvd := orderOf_dvd_of_pow_eq_one hpow
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd (pow_pos (by decide : 0 < 2) _) hdvd
    have hlt : 2 ^ (t - 1) < 2 ^ t := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    omega
  have hfac : 2 ^ 2 ^ t - 1 = (2 ^ 2 ^ (t - 1) - 1) * (2 ^ 2 ^ (t - 1) + 1) := by
    have ht_eq : t = (t - 1) + 1 := by omega
    conv_lhs => rw [ht_eq, ← fermat_prod]
    rw [Finset.prod_range_succ, fermat_prod]
  rw [hfac] at hk_dvd_M
  obtain ⟨a, b, ha, hb, hab⟩ := dvd_mul.mp hk_dvd_M
  have hb_ne1 : b ≠ 1 := by
    intro hb1
    apply hk_not_half
    rw [hab, hb1, mul_one]
    exact ha
  set q := b.minFac
  have hq : q.Prime := Nat.minFac_prime hb_ne1
  have hqb : q ∣ b := Nat.minFac_dvd b
  have hqk : q ∣ k - 1 := by rw [hab]; exact dvd_mul_of_dvd_right hqb a
  have hqF : q ∣ 2 ^ 2 ^ (t - 1) + 1 := hqb.trans hb
  have hEL := euler_lucas (by omega : 2 ≤ t - 1) hq hqF
  rw [show t - 1 + 2 = t + 1 by omega] at hEL
  exact ⟨q, hq, hqk, hqF, hEL⟩

private theorem prime_6700417 : Nat.Prime 6700417 := by
  by_contra hnot
  set p := (6700417 : ℕ).minFac
  have hp : p.Prime := Nat.minFac_prime (by decide)
  have hpdvd : p ∣ 6700417 := Nat.minFac_dvd 6700417
  have hsq : p ^ 2 ≤ 6700417 := Nat.minFac_sq_le_self (by decide) hnot
  have hple : p ≤ 2588 := by nlinarith only [hsq]
  have hF5 : 6700417 ∣ 2 ^ 2 ^ 5 + 1 := by decide
  have h128 : 128 ∣ p - 1 := euler_lucas (by decide : 2 ≤ 5) hp (hpdvd.trans hF5)
  obtain ⟨j, hj⟩ := h128
  have hp2 : 2 ≤ p := hp.two_le
  have hj_pos : 1 ≤ j := by omega
  have hj_lt : j < 21 := by omega
  have hpeq : p = 128 * j + 1 := by omega
  have hno : ∀ x : Fin 21, 1 ≤ x.val → ¬ (128 * x.val + 1) ∣ 6700417 := by decide
  exact hno ⟨j, hj_lt⟩ hj_pos (hpeq ▸ hpdvd)

private theorem not_orderOf_dvd_of_prime_witness {m k p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hpm : p ∣ m) (hord : orderOf (2 : ZMod m) ∣ k)
    (hne : (2 : ZMod p) ^ (k % (p - 1)) ≠ 1) : False := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpow_m : (2 : ZMod m) ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
  have hm_dvd : m ∣ 2 ^ k - 1 := by
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow k 2 (by decide))).mp
    apply (ZMod.natCast_eq_natCast_iff 1 (2 ^ k) m).mp
    simpa using hpow_m.symm
  have hpow_p : (2 : ZMod p) ^ k = 1 := pow_two_eq_one_of_dvd (hpm.trans hm_dvd)
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod_of_odd_prime hp hp2
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  have hred : (2 : ZMod p) ^ k = (2 : ZMod p) ^ (k % (p - 1)) := by
    conv_lhs => rw [← Nat.div_add_mod k (p - 1)]
    rw [pow_add, pow_mul, hflt, one_pow, one_mul]
  rw [hred] at hpow_p
  exact hne hpow_p

private theorem elim_t5 {k : ℕ} (hk : 1 < k)
    (hord : orderOf (2 : ZMod (k - 1)) = 2 ^ 5)
    (hdvd_k : 2 ^ 5 ∣ k)
    (hp1 : orderOf (2 : ZMod (k + 1)) ∣ k) :
    ∃ s : ℕ, k = 2 ^ s := by
  have h255 := dvd_255_of_orderOf (by decide : 5 ≤ 5) hk hord hdvd_k
  have hk_dvd_M : k - 1 ∣ 2 ^ 2 ^ 5 - 1 := dvd_mersenne_of_orderOf_eq hord
  have hnot16 : ¬ k - 1 ∣ 2 ^ 16 - 1 := by
    intro h16
    have hd := orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd h16)
    rw [hord] at hd
    have := Nat.le_of_dvd (by decide : 0 < 16) hd
    omega
  obtain ⟨w, hw⟩ := h255
  have hw_dvd : w ∣ 257 * 65537 := by
    have hM32 : 2 ^ 2 ^ 5 - 1 = 255 * (257 * 65537) := by decide
    rw [hw, hM32] at hk_dvd_M
    exact (mul_dvd_mul_iff_left (by decide : 255 ≠ 0)).mp hk_dvd_M
  obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul.mp hw_dvd
  have hu_cases : u = 1 ∨ u = 257 := (Nat.dvd_prime (by norm_num : Nat.Prime 257)).mp hu
  have hv_cases : v = 1 ∨ v = 65537 := (Nat.dvd_prime (by norm_num : Nat.Prime 65537)).mp hv
  rcases hv_cases with rfl | rfl
  · exfalso
    apply hnot16
    rw [hw, mul_one]
    have hM16 : 2 ^ 16 - 1 = 255 * 257 := by decide
    rw [hM16]
    exact Nat.mul_dvd_mul_left 255 hu
  · rcases hu_cases with rfl | rfl
    · exfalso
      have hk_eq : k = 16711936 := by omega
      subst hk_eq
      exact not_orderOf_dvd_of_prime_witness (p := 11) (by decide) (by decide) (by decide) hp1 (by decide)
    · exact ⟨32, by omega⟩

private theorem elim_t6 {k : ℕ} (hk : 1 < k)
    (hord : orderOf (2 : ZMod (k - 1)) = 2 ^ 6)
    (hdvd_k : 2 ^ 6 ∣ k)
    (hp1 : orderOf (2 : ZMod (k + 1)) ∣ k)
    (hp2 : orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k) :
    ∃ s : ℕ, k = 2 ^ s := by
  have h255 := dvd_255_of_orderOf (by decide : 5 ≤ 6) hk hord hdvd_k
  have hk_dvd_M : k - 1 ∣ 2 ^ 2 ^ 6 - 1 := dvd_mersenne_of_orderOf_eq hord
  have hnot32 : ¬ k - 1 ∣ 2 ^ 32 - 1 := by
    intro h32
    have hd := orderOf_dvd_of_pow_eq_one (pow_two_eq_one_of_dvd h32)
    rw [hord] at hd
    have := Nat.le_of_dvd (by decide : 0 < 32) hd
    omega
  obtain ⟨w, hw⟩ := h255
  have hw_dvd : w ∣ (257 * 65537) * (641 * 6700417) := by
    have hM64 : 2 ^ 2 ^ 6 - 1 = 255 * ((257 * 65537) * (641 * 6700417)) := by decide
    rw [hw, hM64] at hk_dvd_M
    exact (mul_dvd_mul_iff_left (by decide : 255 ≠ 0)).mp hk_dvd_M
  obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul.mp hw_dvd
  obtain ⟨a, b, ha, hb, rfl⟩ := dvd_mul.mp hu
  obtain ⟨c, d, hc, hd, rfl⟩ := dvd_mul.mp hv
  have ha_c : a = 1 ∨ a = 257 := (Nat.dvd_prime (by norm_num : Nat.Prime 257)).mp ha
  have hb_c : b = 1 ∨ b = 65537 := (Nat.dvd_prime (by norm_num : Nat.Prime 65537)).mp hb
  have hc_c : c = 1 ∨ c = 641 := (Nat.dvd_prime (by norm_num : Nat.Prime 641)).mp hc
  have hd_c : d = 1 ∨ d = 6700417 := (Nat.dvd_prime prime_6700417).mp hd
  rcases ha_c with rfl | rfl <;> rcases hb_c with rfl | rfl <;>
    rcases hc_c with rfl | rfl <;> rcases hd_c with rfl | rfl
  · exfalso; apply hnot32; rw [hw]; decide
  · exfalso
    have hk_eq : k = 1708606336 := by omega
    subst hk_eq
    exact not_orderOf_dvd_of_prime_witness (p := 13) (by decide) (by decide) (by decide) hp2 (by decide)
  · exfalso
    have hk_eq : k = 163456 := by omega
    subst hk_eq
    exact not_orderOf_dvd_of_prime_witness (p := 7) (by decide) (by decide) (by decide) hp1 (by decide)
  · exfalso
    have hk_eq : k = 1095216660736 := by omega
    subst hk_eq
    exact not_orderOf_dvd_of_prime_witness (p := 37) (by decide) (by decide) (by decide) hp2 (by decide)
  · exfalso; apply hnot32; rw [hw]; decide
  · exfalso
    have hk_eq : k = 111976933376896 := by omega
    subst hk_eq
    exact not_orderOf_dvd_of_prime_witness (p := 37) (by decide) (by decide) (by decide) hp1 (by decide)
  · exfalso
    have hk_eq : k = 10712350336 := by omega
    subst hk_eq
    exact not_orderOf_dvd_of_prime_witness (p := 13) (by decide) (by decide) (by decide) hp1 (by decide)
  · exfalso
    have hk_eq : k = 71777214294589696 := by omega
    subst hk_eq
    exact not_orderOf_dvd_of_prime_witness (p := 29) (by decide) (by decide) (by decide) hp2 (by decide)
  · exfalso; apply hnot32; rw [hw]; decide
  · exfalso
    have hk_eq : k = 439111828096 := by omega
    subst hk_eq
    exact not_orderOf_dvd_of_prime_witness (p := 37) (by decide) (by decide) (by decide) hp2 (by decide)
  · exfalso
    have hk_eq : k = 42007936 := by omega
    subst hk_eq
    exact not_orderOf_dvd_of_prime_witness (p := 53) (by decide) (by decide) (by decide) hp2 (by decide)
  · exfalso
    have hk_eq : k = 281470681808896 := by omega
    subst hk_eq
    exact not_orderOf_dvd_of_prime_witness (p := 7) (by decide) (by decide) (by decide) hp1 (by decide)
  · exfalso; apply hnot32; rw [hw]; decide
  · exfalso
    have hk_eq : k = 28778071877862016 := by omega
    subst hk_eq
    exact not_orderOf_dvd_of_prime_witness (p := 13) (by decide) (by decide) (by decide) hp2 (by decide)
  · exfalso
    have hk_eq : k = 2753074036096 := by omega
    subst hk_eq
    exact not_orderOf_dvd_of_prime_witness (p := 7) (by decide) (by decide) (by decide) hp1 (by decide)
  · exact ⟨64, by omega⟩

/-- Proper divisors of `2^(2^t) - 1` (`7 ≤ t`) missing `F_3 = 257` (still divisible by `255`),
with an explicit Euler-Lucas prime witness `q ∣ F_{t-1}`. -/
def H1 : Prop :=
  ∀ k t : ℕ, 7 ≤ t → 1 < k →
    orderOf (2 : ZMod (k - 1)) = 2 ^ t →
    2 ^ t ∣ k →
    255 ∣ k - 1 →
    ¬ 257 ∣ k - 1 →
    k - 1 ∣ 2 ^ 2 ^ t - 1 →
    k - 1 < 2 ^ 2 ^ t - 1 →
    (∃ q : ℕ, q.Prime ∧ q ∣ k - 1 ∧ q ∣ 2 ^ 2 ^ (t - 1) + 1 ∧ 2 ^ (t + 1) ∣ q - 1) →
    orderOf (2 : ZMod (k + 1)) ∣ k →
    orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k →
    False

/-- Proper divisors of `2^(2^t) - 1` (`7 ≤ t`) divisible by `65535 = 255 * 257`,
with an explicit Euler-Lucas prime witness `q ∣ F_{t-1}`. -/
def H2 : Prop :=
  ∀ k t : ℕ, 7 ≤ t → 1 < k →
    orderOf (2 : ZMod (k - 1)) = 2 ^ t →
    2 ^ t ∣ k →
    65535 ∣ k - 1 →
    k - 1 ∣ 2 ^ 2 ^ t - 1 →
    k - 1 < 2 ^ 2 ^ t - 1 →
    (∃ q : ℕ, q.Prime ∧ q ∣ k - 1 ∧ q ∣ 2 ^ 2 ^ (t - 1) + 1 ∧ 2 ^ (t + 1) ∣ q - 1) →
    orderOf (2 : ZMod (k + 1)) ∣ k →
    orderOf (2 : ZMod (k ^ 2 + 1)) ∣ k →
    False

theorem main : H1 → H2 → OMA.R_OeisA1146_conjecture_R2.H2 := by
  intro hNo257 hDiv65535 k t ht hk hord hdvd_k hp1 hp2
  by_cases ht5 : t = 5
  · subst ht5
    exact elim_t5 hk hord hdvd_k hp1
  by_cases ht6 : t = 6
  · subst ht6
    exact elim_t6 hk hord hdvd_k hp1 hp2
  have ht7 : 7 ≤ t := by omega
  have h255 := dvd_255_of_orderOf ht hk hord hdvd_k
  have hk_dvd_M : k - 1 ∣ 2 ^ 2 ^ t - 1 := by
    apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ 2 (by decide))).mp
    apply (ZMod.natCast_eq_natCast_iff 1 (2 ^ 2 ^ t) (k - 1)).mp
    have hpow : (2 : ZMod (k - 1)) ^ (2 ^ t) = 1 := by
      rw [← hord]; exact pow_orderOf_eq_one _
    simpa using hpow.symm
  have hM_pos : 0 < 2 ^ 2 ^ t - 1 := by
    have : 2 ≤ 2 ^ 2 ^ t := le_trans (by decide : 2 ≤ 2 ^ 1)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.one_le_pow t 2 (by decide)))
    omega
  have hk_le_M : k - 1 ≤ 2 ^ 2 ^ t - 1 := Nat.le_of_dvd hM_pos hk_dvd_M
  by_cases hfull : k - 1 = 2 ^ 2 ^ t - 1
  · exact ⟨2 ^ t, by omega⟩
  have hk_lt_M : k - 1 < 2 ^ 2 ^ t - 1 := by omega
  have hq_wit := exists_prime_dvd_fermat_top ht hk hord
  exfalso
  by_cases h257 : 257 ∣ k - 1
  · have h65535 : 65535 ∣ k - 1 := by
      have hcop : (255 : ℕ).Coprime 257 := by decide
      simpa using hcop.mul_dvd_of_dvd_of_dvd h255 h257
    exact hDiv65535 k t ht7 hk hord hdvd_k h65535 hk_dvd_M hk_lt_M hq_wit hp1 hp2
  · exact hNo257 k t ht7 hk hord hdvd_k h255 h257 hk_dvd_M hk_lt_M hq_wit hp1 hp2

end OMA.R_OeisA1146_conjecture_R2_H2_R1

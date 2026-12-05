import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H1.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R2.H1.R2.H2.R1.H2
-- Credit: @rubencampanacho
--
-- Classifies the SOURCE OF 1783 (orthogonally to the 19-source parent and 31-source grandparent)
-- and upgrades the kernel lower bound from 128/2100 to 2626 using |S| >= 2.
--
-- PROVED BELOW:
--   1. kernel_ge_2626: since x in S has x = 1 mod 3 and hN(S) gives z in S with z = 2 mod 3,
--      we have |S| >= 2, hence every w in S satisfies (w+1)/(w-4) <= 2101/2097, so w >= 2626.
--   2. not_dvd_1783_two_pow_add_one: 2^891 = 1 mod 1783, so 1783 never divides 2^a + 1.
--   3. donor_order1783: 1783 | y^f + 1 and 1783^2 not | y^f + 1 forces f odd, 1783 not | f;
--      in the nonlinear case (1783 not | y + 1), ord_1783(y^2) > 1 divides both 891 and f,
--      hence 3 | f or 11 | f.
--   4. linear_min1783: if 1783 | y + 1 with y prime, all odd prime factors of y + 1 outside
--      {31, 1783} at least 2100, and 1783^2 not | y + 1, then y >= 228223.
--   5. donor_class1783: splits into H1 (linear 1783-source y >= 228223) and H2 (nonlinear
--      1783-source y in S with 3 | v_y(n) or 11 | v_y(n)), passing |S| >= 2 and w >= 2626.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1 (collision2 smooth_2_31)

theorem prod_ge_one_rat {T : Finset ℕ} {f : ℕ → ℚ} (hf : ∀ u ∈ T, (1 : ℚ) ≤ f u) :
    (1 : ℚ) ≤ ∏ u ∈ T, f u := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    have ha : (1 : ℚ) ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs : (1 : ℚ) ≤ ∏ u ∈ s, f u := ih (fun u hu => hf u (Finset.mem_insert_of_mem hu))
    nlinarith

theorem kernel_ge_2626 {S : Finset ℕ} {x z : ℕ}
    (ha : ∀ w ∈ S, 128 ≤ w ∧ S.card + 3 ≤ w)
    (hb : ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hxS : x ∈ S) (hx3 : x % 3 = 1) (hzS : z ∈ S) (hz3 : z % 3 = 2) :
    2 ≤ S.card ∧ ∀ w ∈ S, 2626 ≤ w := by
  classical
  have hxz : x ≠ z := by omega
  have hcard : 2 ≤ S.card := by
    have hsub : ({x, z} : Finset ℕ) ⊆ S := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hxS
      · exact hzS
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hxz] at hc
    exact hc
  refine ⟨hcard, ?_⟩
  intro w hw
  let f : ℕ → ℚ := fun u => ((u : ℚ) + 1) / ((u : ℚ) - 2 - (S.card : ℚ))
  have hge1 : ∀ u ∈ S, (1 : ℚ) ≤ f u := by
    intro u hu
    have hu1 : S.card + 3 ≤ u := (ha u hu).2
    have hden : (0 : ℚ) < (u : ℚ) - 2 - (S.card : ℚ) := by
      have : ((S.card : ℚ) + 3) ≤ (u : ℚ) := by exact_mod_cast hu1
      linarith
    dsimp [f]
    rw [le_div_iff₀ hden]
    linarith
  have hprod_eq : f w * ∏ u ∈ S.erase w, f u = ∏ u ∈ S, f u :=
    Finset.mul_prod_erase S f hw
  have hrest : (1 : ℚ) ≤ ∏ u ∈ S.erase w, f u :=
    prod_ge_one_rat (fun u hu => hge1 u (Finset.mem_of_mem_erase hu))
  have hfw1 : (1 : ℚ) ≤ f w := hge1 w hw
  have hsingle : f w ≤ ∏ u ∈ S, f u := by
    rw [← hprod_eq]
    nlinarith
  have hle : ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) ≤ 2101 / 2097 :=
    hsingle.trans hb
  have hw1 : S.card + 3 ≤ w := (ha w hw).2
  have hden : (0 : ℚ) < (w : ℚ) - 2 - (S.card : ℚ) := by
    have : ((S.card : ℚ) + 3) ≤ (w : ℚ) := by exact_mod_cast hw1
    linarith
  have hmul : 2097 * ((w : ℚ) + 1) ≤ 2101 * ((w : ℚ) - 2 - (S.card : ℚ)) := by
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℚ) < 2097)] at hle
    linarith
  have hcardq : (2 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard
  have hwq : (2626 : ℚ) ≤ (w : ℚ) := by
    have : 4 * (w : ℚ) ≥ 10501 := by linarith
    have hw_nat : 10501 ≤ 4 * w := by exact_mod_cast this
    have : 2626 ≤ w := by omega
    exact_mod_cast this
  exact_mod_cast hwq

theorem not_dvd_1783_two_pow_add_one (a : ℕ) : ¬ 1783 ∣ 2 ^ a + 1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod 1783) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have hp1 : (2 : ZMod 1783) ^ 11 = 265 := by decide
  have hp2 : (265 : ZMod 1783) ^ 9 = 1258 := by decide
  have hp3 : (1258 : ZMod 1783) ^ 9 = 1 := by decide
  have h891 : (2 : ZMod 1783) ^ 891 = 1 := by
    rw [show (891 : ℕ) = 11 * 9 * 9 by norm_num, pow_mul, pow_mul, hp1, hp2, hp3]
  have h1 : ((2 : ZMod 1783) ^ a) ^ 891 = -1 := by
    rw [hneg]
    exact Odd.neg_one_pow (by decide : Odd 891)
  have h2 : ((2 : ZMod 1783) ^ a) ^ 891 = 1 := by
    rw [← pow_mul, Nat.mul_comm a 891, pow_mul, h891, one_pow]
  have : (1 : ZMod 1783) = -1 := h2.symm.trans h1
  exact (by decide : (1 : ZMod 1783) ≠ -1) this

theorem donor_order1783 {y f : ℕ} (hd : 1783 ∣ y ^ f + 1) (hsq : ¬ 1783 ^ 2 ∣ y ^ f + 1) :
    Odd f ∧ ¬ 1783 ∣ f ∧
    (¬ 1783 ∣ y + 1 →
      1 < orderOf ((y : ZMod 1783) ^ 2) ∧
      orderOf ((y : ZMod 1783) ^ 2) ∣ 891 ∧
      orderOf ((y : ZMod 1783) ^ 2) ∣ f ∧
      (3 ∣ f ∨ 11 ∣ f)) := by
  let : Fact (Nat.Prime 1783) := ⟨by norm_num⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hn : (y : ZMod 1783) ^ f = -1 := eq_neg_of_add_eq_zero_left hz
  have hf : Odd f := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨u, hu⟩
    have hsq' : ((y : ZMod 1783) ^ u) ^ 2 = -1 := by
      simpa only [← pow_mul, Nat.mul_two, ← hu] using hn
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq' (by decide)
  have hf1783 : ¬ 1783 ∣ f := by
    rintro ⟨u, rfl⟩
    let z := y ^ u
    have hz1 : 1783 ∣ z + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      dsimp [z]
      push_cast
      rw [Nat.mul_comm 1783 u, pow_mul, ZMod.pow_card] at hz
      exact hz
    have hz0 : ¬ 1783 ∣ z := by omega
    have hp1783 : Odd (1783 : ℕ) := by decide
    have ht := padicValNat.pow_add_pow hp1783 hz1 hz0 hp1783
    rw [one_pow, padicValNat.self (by decide : 1 < 1783)] at ht
    have pos := (dvd_iff_padicValNat_ne_zero (p := 1783) (Nat.succ_ne_zero z)).mp hz1
    have ht2 : 2 ≤ padicValNat 1783 (z ^ 1783 + 1) := by
      rw [ht]
      exact Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr pos)
    have hpow : 1783 ^ 2 ∣ z ^ 1783 + 1 := (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr ht2
    apply hsq
    simpa only [z, ← pow_mul, Nat.mul_comm u 1783] using hpow
  refine ⟨hf, hf1783, ?_⟩
  intro hlin
  have hy0 : (y : ZMod 1783) ≠ 0 := by
    intro h
    rw [h, zero_pow hf.pos.ne'] at hn
    norm_num at hn
  have hpe : ((y : ZMod 1783) ^ 2) ^ f = 1 := by
    rw [← pow_mul, Nat.mul_comm 2 f, pow_mul, hn]; norm_num
  have hpf : ((y : ZMod 1783) ^ 2) ^ 891 = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hy0
  have hd891 : orderOf ((y : ZMod 1783) ^ 2) ∣ 891 := orderOf_dvd_of_pow_eq_one hpf
  have hdf : orderOf ((y : ZMod 1783) ^ 2) ∣ f := orderOf_dvd_of_pow_eq_one hpe
  have hne0 : orderOf ((y : ZMod 1783) ^ 2) ≠ 0 := by
    intro h0
    rw [h0] at hd891
    exact absurd (zero_dvd_iff.mp hd891) (by decide)
  have hne1 : orderOf ((y : ZMod 1783) ^ 2) ≠ 1 := by
    intro h1
    have hsq' := orderOf_eq_one_iff.mp h1
    rcases sq_eq_one_iff.mp hsq' with hpos | hneg
    · rw [hpos, one_pow] at hn
      exact False.elim ((by decide : (1 : ZMod 1783) ≠ -1) hn)
    · exfalso
      apply hlin
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hneg]; ring
  have hgt1 : 1 < orderOf ((y : ZMod 1783) ^ 2) := by omega
  have h3or11 : 3 ∣ f ∨ 11 ∣ f := by
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne1
    have hq891 : q ∣ 3 ^ 4 * 11 := by
      simpa [show (891 : ℕ) = 3 ^ 4 * 11 by norm_num] using hqd.trans hd891
    have hqf : q ∣ f := hqd.trans hdf
    rcases hqp.dvd_mul.mp hq891 with hq34 | hq11
    · have hq3 : q ∣ 3 := hqp.dvd_of_dvd_pow hq34
      have hqeq : q = 3 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp hq3
      subst hqeq
      exact Or.inl hqf
    · have hqeq : q = 11 := (Nat.prime_dvd_prime_iff_eq hqp (by norm_num)).mp hq11
      subst hqeq
      exact Or.inr hqf
  exact ⟨hgt1, hd891, hdf, h3or11⟩

theorem linear_min1783 {y : ℕ} (hy : y.Prime) (hy2 : y ≠ 2) (h1783y : 1783 ∣ y + 1)
    (hfac : ∀ r, r.Prime → r ∣ y + 1 → r = 2 ∨ r = 31 ∨ r = 1783 ∨ 2100 ≤ r)
    (h1783sq : ¬ 1783 ^ 2 ∣ y + 1) :
    228223 ≤ y := by
  by_contra! hlt
  have ho := Nat.odd_iff.mp (hy.odd_of_ne_two hy2)
  have h2y : 2 ∣ y + 1 := by omega
  have h3566 : 3566 ∣ y + 1 := by
    have hcop : Nat.Coprime 2 1783 := by decide
    simpa [show 2 * 1783 = 3566 by norm_num] using hcop.mul_dvd_of_dvd_of_dvd h2y h1783y
  obtain ⟨k, hk⟩ := h3566
  have kpos : 0 < k := by clear * - hk; omega
  have kle63 : k ≤ 63 := by clear * - hk hlt; omega
  have kf : ∀ q, q.Prime → q ∣ k → q = 2 ∨ q = 31 := by
    intro q qp qd
    have qd' : q ∣ y + 1 := by rw [hk]; exact Dvd.dvd.mul_left qd 3566
    rcases hfac q qp qd' with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      apply h1783sq
      obtain ⟨j, hj⟩ := qd
      exact ⟨2 * j, by rw [hk, hj, h]; ring⟩
    · have := Nat.le_of_dvd kpos qd
      clear * - this kle63 h
      omega
  have ht := smooth_2_31 kpos (by clear * - kle63; omega : k ≤ 650) kf
  have hnotp : ∀ a b : ℕ, a ≠ 1 → b ≠ 1 → ¬ (a * b).Prime := fun a b ha hb =>
    Nat.not_prime_mul ha hb
  have key : ∀ k ∈ ([1, 2, 4, 8, 16, 31, 32, 62, 64, 124, 128, 248, 256, 496, 512] : List ℕ),
      k ≤ 63 → ¬ (3566 * k - 1).Prime := by
    clear * - hnotp
    intro k hk hle
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simpa [show 3566 * 1 - 1 = 5 * 713 by norm_num] using hnotp 5 713 (by decide) (by decide)
    · simpa [show 3566 * 2 - 1 = 3 * 2377 by norm_num] using hnotp 3 2377 (by decide) (by decide)
    · simpa [show 3566 * 4 - 1 = 17 * 839 by norm_num] using hnotp 17 839 (by decide) (by decide)
    · simpa [show 3566 * 8 - 1 = 3 * 9509 by norm_num] using hnotp 3 9509 (by decide) (by decide)
    · simpa [show 3566 * 16 - 1 = 5 * 11411 by norm_num] using hnotp 5 11411 (by decide) (by decide)
    · simpa [show 3566 * 31 - 1 = 5 * 22109 by norm_num] using hnotp 5 22109 (by decide) (by decide)
    · simpa [show 3566 * 32 - 1 = 3 * 38037 by norm_num] using hnotp 3 38037 (by decide) (by decide)
    · simpa [show 3566 * 62 - 1 = 3 * 73697 by norm_num] using hnotp 3 73697 (by decide) (by decide)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
  exact key k ht kle63 (by rw [show 3566 * k - 1 = y by clear * - hk; omega]; exact hy)

theorem donor_class1783 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hb : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h1783 : 1783 ∣ n)
    (hN : ∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z))
    (h2100 : ∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 1783)
    (hx : ∃ x ∈ S, 19 ∣ x ^ n.factorization x + 1 ∧ Odd (n.factorization x) ∧
      ¬ 19 ∣ n.factorization x ∧ x % 3 = 1 ∧ ¬ 19 ∣ x + 1 ∧
      orderOf ((x : ZMod 19) ^ 2) ∈ ({3, 9} : Finset ℕ) ∧
      orderOf ((x : ZMod 19) ^ 2) ∣ n.factorization x) :
    2 ≤ S.card ∧ (∀ w ∈ S, 2626 ≤ w) ∧
    ((∃ y ∈ n.primeFactors, 1783 ∣ y ^ n.factorization y + 1 ∧ Odd (n.factorization y) ∧
      ¬ 1783 ∣ n.factorization y ∧ y % 3 = 1 ∧ 1783 ∣ y + 1 ∧ 228223 ≤ y) ∨
     (∃ y ∈ S, 1783 ∣ y ^ n.factorization y + 1 ∧ Odd (n.factorization y) ∧
      ¬ 1783 ∣ n.factorization y ∧ y % 3 = 1 ∧ ¬ 1783 ∣ y + 1 ∧
      1 < orderOf ((y : ZMod 1783) ^ 2) ∧ orderOf ((y : ZMod 1783) ^ 2) ∣ 891 ∧
      orderOf ((y : ZMod 1783) ^ 2) ∣ n.factorization y ∧
      (3 ∣ n.factorization y ∨ 11 ∣ n.factorization y))) := by
  have nz := hn.2.ne'
  obtain ⟨x, hxS, hx19, _, _, hx3, hxnot19, _, _⟩ := hx
  obtain ⟨⟨z, hzS, _, hz3⟩, _⟩ := hN S (Finset.Subset.refl S)
    (fun w hw => ⟨((hS w).mp hw).1, (ha w hw).1, (ha w hw).2⟩) hb
  obtain ⟨hcard, hbig⟩ := kernel_ge_2626 ha hb hxS hx3 hzS hz3
  refine ⟨hcard, hbig, ?_⟩
  have simple : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 2626 → ¬ q ^ 2 ∣ n :=
    fun q qp q2 ql qs => (Nat.not_le_of_gt ql) (hbig q ((hS q).mpr ⟨qp, q2, qs⟩))
  have one {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (ql : q < 2626) (qd : q ∣ n) :
      n.factorization q = 1 := by
    have hs := simple q qp q2 ql
    rw [qp.pow_dvd_iff_le_factorization nz] at hs
    have hp := qp.factorization_pos_of_dvd nz qd
    clear * - hs hp
    omega
  have mem {q : ℕ} (qp : q.Prime) (qd : q ∣ n) : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨qp, qd, nz⟩
  have hprod : 1783 ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [prod_eq_two_mul hn]
    exact h1783.mul_left _
  obtain ⟨y, ym, hd⟩ :=
    (Nat.Prime.prime (show Nat.Prime 1783 by norm_num)).dvd_finsetProd_iff _ |>.mp hprod
  rw [Nat.add_comm] at hd
  have yp := Nat.prime_of_mem_primeFactors ym
  have yn := Nat.dvd_of_mem_primeFactors ym
  have component : y ^ n.factorization y + 1 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, Nat.add_comm (y ^ n.factorization y) 1]
    exact Finset.dvd_prod_of_mem _ ym
  have hsq : ¬ 1783 ^ 2 ∣ y ^ n.factorization y + 1 := fun h =>
    simple 1783 (by norm_num) (by decide) (by decide)
      ((show (1783 ^ 2).Coprime 2 by decide).dvd_of_dvd_mul_left (h.trans component))
  obtain ⟨odd, ne1783, nonlin⟩ := donor_order1783 hd hsq
  have y2 : y ≠ 2 := by
    rintro rfl
    exact not_dvd_1783_two_pow_add_one (n.factorization 2) hd
  have notsimple {q : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (ql : q < 2626) (qd : q ∣ n)
      (hq : ¬ 1783 ∣ q + 1) : y ≠ q := by
    rintro rfl
    rw [one qp q2 ql qd, pow_one] at hd
    exact hq hd
  have y3 : y ≠ 3 := notsimple (by norm_num) (by decide) (by decide) h3 (by decide)
  have y5 : y ≠ 5 := notsimple (by norm_num) (by decide) (by decide) h5 (by decide)
  have y19 : y ≠ 19 := notsimple (by norm_num) (by decide) (by decide) h19 (by decide)
  have y223 : y ≠ 223 := notsimple (by norm_num) (by decide) (by decide) h223 (by decide)
  have y1783 : y ≠ 1783 := notsimple (by norm_num) (by decide) (by decide) h1783 (by decide)
  have suc : y + 1 ∣ y ^ n.factorization y + 1 := by simpa using odd.nat_add_dvd_pow_add_pow y 1
  have coll {q w : ℕ} (qp : q.Prime) (q2 : q ≠ 2) (ql : q < 2626) (wp : w.Prime) (w2 : w ≠ 2)
      (wl : w < 2626) (wn : w ∣ n) (hyw : y ≠ w) (hqw : q ∣ w + 1) : ¬ q ∣ y + 1 := fun h =>
    collision2 hn ym (mem wp wn) hyw qp q2 (simple q qp q2 ql) (h.trans suc)
      (by rw [one wp w2 wl wn, pow_one]; exact hqw)
  have n3 : ¬ 3 ∣ y + 1 := coll (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) h5 y5 (by decide)
  have n5 : ¬ 5 ∣ y + 1 := coll (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) h19 y19 (by decide)
  have n7 : ¬ 7 ∣ y + 1 := coll (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) h223 y223 (by decide)
  have n223 : ¬ 223 ∣ y + 1 := coll (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) h1783 y1783 (by decide)
  have n19 : ¬ 19 ∣ y + 1 := by
    intro h19y
    by_cases hyx : y = x
    · subst hyx
      exact hxnot19 h19y
    · have xmem : x ∈ n.primeFactors := by
        have hxinfo := (hS x).mp hxS
        exact mem hxinfo.1 (dvd_trans (dvd_pow_self x (by decide : 2 ≠ 0)) hxinfo.2.2)
      exact collision2 hn ym xmem hyx (by norm_num) (by decide)
        (simple 19 (by norm_num) (by decide) (by decide)) (h19y.trans suc) hx19
  have hy3 : ¬ 3 ∣ y := fun h => y3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) yp).mp h).symm
  have hmod3 : y % 3 = 1 := by clear * - hy3 n3; omega
  by_cases hlin : 1783 ∣ y + 1
  · left
    refine ⟨y, ym, hd, odd, ne1783, hmod3, hlin, ?_⟩
    apply linear_min1783 yp y2 hlin
    · intro r rp rd
      by_cases r2 : r = 2
      · exact Or.inl r2
      by_cases r31 : r = 31
      · exact Or.inr (Or.inl r31)
      by_cases r1783 : r = 1783
      · exact Or.inr (Or.inr (Or.inl r1783))
      right; right; right
      have rn : r ∣ n := by
        have : r ∣ 2 * n := (rd.trans suc).trans component
        exact ((Nat.coprime_primes rp Nat.prime_two).mpr r2).dvd_of_dvd_mul_left this
      by_contra! rl
      rcases h2100 r rp rn rl with h | h | h | h | h | h | h | h
      · exact r2 h
      · subst h; exact n3 rd
      · subst h; exact n5 rd
      · subst h; exact n7 rd
      · subst h; exact n19 rd
      · exact r31 h
      · subst h; exact n223 rd
      · exact r1783 h
    · exact fun h => simple 1783 (by norm_num) (by decide) (by decide)
        ((show (1783 ^ 2).Coprime 2 by decide).dvd_of_dvd_mul_left ((h.trans suc).trans component))
  · right
    have he : 2 ≤ n.factorization y := by
      have pos := yp.factorization_pos_of_dvd nz yn
      by_contra! h
      have he1 : n.factorization y = 1 := by clear * - pos h; omega
      exact hlin (by simpa [he1] using hd)
    obtain ⟨hgt1, hd891, hdf, h3or11⟩ := nonlin hlin
    exact ⟨y, (hS y).mpr ⟨yp, y2, (yp.pow_dvd_iff_le_factorization nz).mpr he⟩,
      hd, odd, ne1783, hmod3, hlin, hgt1, hd891, hdf, h3or11⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    ((1783 ∈ n.primeFactors ∧ 223 ∣ 1783 ^ n.factorization 1783 + 1 ∧
      Odd (n.factorization 1783) ∧ ¬ 223 ∣ n.factorization 1783)) →
    (∃ p ∈ n.primeFactors, 31 ∣ p ^ n.factorization p + 1 ∧ Odd (n.factorization p) ∧
      ¬ 31 ∣ n.factorization p ∧ p % 3 = 1 ∧ 31 ∣ p + 1 ∧ 3967 ≤ p) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 1783) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S ∧ 16 ∣ n.factorization 65537) →
    (∃ x ∈ S, 19 ∣ x ^ n.factorization x + 1 ∧ Odd (n.factorization x) ∧
      ¬ 19 ∣ n.factorization x ∧ x % 3 = 1 ∧ ¬ 19 ∣ x + 1 ∧
      orderOf ((x : ZMod 19) ^ 2) ∈ ({3, 9} : Finset ℕ) ∧
      orderOf ((x : ZMod 19) ^ 2) ∣ n.factorization x) →
    2 ≤ S.card → (∀ w ∈ S, 2626 ≤ w) →
    (∃ y ∈ n.primeFactors, 1783 ∣ y ^ n.factorization y + 1 ∧ Odd (n.factorization y) ∧
      ¬ 1783 ∣ n.factorization y ∧ y % 3 = 1 ∧ 1783 ∣ y + 1 ∧ 228223 ≤ y) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    ((1783 ∈ n.primeFactors ∧ 223 ∣ 1783 ^ n.factorization 1783 + 1 ∧
      Odd (n.factorization 1783) ∧ ¬ 223 ∣ n.factorization 1783)) →
    (∃ p ∈ n.primeFactors, 31 ∣ p ^ n.factorization p + 1 ∧ Odd (n.factorization p) ∧
      ¬ 31 ∣ n.factorization p ∧ p % 3 = 1 ∧ 31 ∣ p + 1 ∧ 3967 ≤ p) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 1783) →
    (padicValNat 2 n % 32 = 16 → 65537 ∈ S ∧ 16 ∣ n.factorization 65537) →
    (∃ x ∈ S, 19 ∣ x ^ n.factorization x + 1 ∧ Odd (n.factorization x) ∧
      ¬ 19 ∣ n.factorization x ∧ x % 3 = 1 ∧ ¬ 19 ∣ x + 1 ∧
      orderOf ((x : ZMod 19) ^ 2) ∈ ({3, 9} : Finset ℕ) ∧
      orderOf ((x : ZMod 19) ^ 2) ∣ n.factorization x) →
    2 ≤ S.card → (∀ w ∈ S, 2626 ≤ w) →
    (∃ y ∈ S, 1783 ∣ y ^ n.factorization y + 1 ∧ Odd (n.factorization y) ∧
      ¬ 1783 ∣ n.factorization y ∧ y % 3 = 1 ∧ ¬ 1783 ∣ y + 1 ∧
      1 < orderOf ((y : ZMod 1783) ^ 2) ∧ orderOf ((y : ZMod 1783) ^ 2) ∣ 891 ∧
      orderOf ((y : ZMod 1783) ^ 2) ∣ n.factorization y ∧
      (3 ∣ n.factorization y ∨ 11 ∣ n.factorization y)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, ?_⟩
  intro n hn hnsq S hS ha hb h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h1783 hp h2100 hf65 hx
  obtain ⟨hcard, hbig, hsplit⟩ :=
    donor_class1783 hn hS ha hb h3 h5 h7 h19 h31 h223
      (Nat.dvd_of_mem_primeFactors h1783.1) hN h2100 hx
  rcases hsplit with hlin | hnonlin
  · exact (hA1 n hn hnsq S hS ha hb h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h1783 hp h2100 hf65 hx hcard hbig hlin).trans (le_max_left _ _)
  · exact (hA2 n hn hnsq S hS ha hb h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h1783 hp h2100 hf65 hx hcard hbig hnonlin).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R2_H2_R1_H2_R1

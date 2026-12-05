import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H1
-- Credit: @rubencampanacho
--
-- Proves:
--   1. four_in_S & kernel_ge_of_card: {65537, 4365089, 84589, 6763/58689313} subseteq S
--      forces 4 <= S.card and every z in S >= 3676.
--   2. not_dvd_43_a: 43 | a forces 2753 | n, which cannot be simple (3 | 2753 + 1 collides with 5)
--      and cannot lie in S (2753 < 3676).
--   3. donor_class607: all 4 forced primes in S have EVEN exponents, whereas any 607-source w
--      has ODD exponent; splits into H1 (linear 607-source w >= 19423) and H2 (nonlinear
--      607-source w in S distinct from the 4 forced primes, forcing 5 <= S.card,
--      every z in S >= 4201, and 3 | v_w(n) or 101 | v_w(n)).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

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

theorem kernel_ge_3676 {S : Finset ℕ}
    (ha : ∀ w ∈ S, 128 ≤ w ∧ S.card + 3 ≤ w)
    (hb : ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hcard : 4 ≤ S.card) :
    ∀ w ∈ S, 3676 ≤ w := by
  classical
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
  have hcardq : (4 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard
  have hwq : (3676 : ℚ) ≤ (w : ℚ) := by
    have : 4 * (w : ℚ) ≥ 14703 := by linarith
    have hw_nat : 14703 ≤ 4 * w := by exact_mod_cast this
    have : 3676 ≤ w := by omega
    exact_mod_cast this
  exact_mod_cast hwq

theorem kernel_ge_4201 {S : Finset ℕ}
    (ha : ∀ w ∈ S, 128 ≤ w ∧ S.card + 3 ≤ w)
    (hb : ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hcard : 5 ≤ S.card) :
    ∀ w ∈ S, 4201 ≤ w := by
  classical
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
  have hcardq : (5 : ℚ) ≤ (S.card : ℚ) := by exact_mod_cast hcard
  have hwq : (4201 : ℚ) ≤ (w : ℚ) := by
    have : 4 * (w : ℚ) ≥ 16804 := by linarith
    have hw_nat : 16804 ≤ 4 * w := by exact_mod_cast this
    have : 4201 ≤ w := by omega
    exact_mod_cast this
  exact_mod_cast hwq

theorem collision2 {n z w q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z ∈ n.primeFactors) (hw : w ∈ n.primeFactors) (hne : z ≠ w) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqs : ¬ q ^ 2 ∣ n) (hdz : q ∣ z ^ n.factorization z + 1)
    (hdw : q ∣ w ^ n.factorization w + 1) : False := by
  have sub : ({z, w} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hz
    · exact hw
  have hprod := Finset.prod_dvd_prod_of_subset ({z, w} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1 + t ^ n.factorization t) sub
  rw [Finset.prod_pair hne, prod_eq_two_mul hn] at hprod
  have hdiv : q ^ 2 ∣ 2 * n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hdz : q ∣ 1 + z ^ n.factorization z)
      (by simpa [Nat.add_comm] using hdw : q ∣ 1 + w ^ n.factorization w)).trans hprod
  have hcop : q.Coprime 2 := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact hqs ((hcop.pow_left 2).dvd_of_dvd_mul_left hdiv)

theorem two_pow_add_one_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2dvd : 2 ∣ n := by
    by_contra hnd
    have hz : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd hnd
    omega
  have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2m).trans
      (Dvd.intro 1 (by rw [prod_eq_two_mul h, mul_one]))
  rw [Nat.factorization_def n Nat.prime_two, add_comm 1] at hd
  have ho : Odd (2 ^ padicValNat 2 n + 1) :=
    ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)).add_one
  have hc : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun he => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr he))).symm
  exact hc.dvd_of_dvd_mul_left hd

theorem cyclotomic_dvd_of_odd_dvd {a d : ℕ} (hres : a % 32 = 16) (hd_odd : Odd d) (hd : d ∣ a) :
    2 ^ (16 * d) + 1 ∣ 2 ^ a + 1 := by
  have h16 : 16 ∣ a := ⟨a / 16, by omega⟩
  have hcop2 : Nat.Coprime 2 d :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (fun he => Nat.not_even_iff_odd.mpr hd_odd (even_iff_two_dvd.mpr he))
  have hcop16 : Nat.Coprime 16 d := by
    simpa only [show (16 : ℕ) = 2 ^ 4 by decide] using hcop2.pow_left 4
  obtain ⟨m, hm⟩ := hcop16.mul_dvd_of_dvd_of_dvd h16 hd
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with hE | hO
    · obtain ⟨l, hl⟩ := even_iff_two_dvd.mp hE
      have h32 : 32 ∣ a := ⟨d * l, by rw [hm, hl]; ring⟩
      have hmod := Nat.mod_eq_zero_of_dvd h32
      omega
    · exact hO
  have hEq : (2 ^ (16 * d)) ^ m = 2 ^ a := by
    rw [← pow_mul, ← hm]
  have hs := Odd.nat_add_dvd_pow_add_pow (2 ^ (16 * d)) 1 hm_odd
  rw [hEq, one_pow] at hs
  exact hs

theorem dvd_2753_pow688 : 2753 ∣ 2 ^ (16 * 43) + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have h1 : (2 : ZMod 2753) ^ 16 = 2217 := by decide
  have h2 : (2217 : ZMod 2753) ^ 6 = 158 := by decide
  have h3 : (158 : ZMod 2753) ^ 7 = 1433 := by decide
  have h4 : (2 : ZMod 2753) ^ (16 * 43) = 1433 * 2217 := by
    rw [show (16 * 43 : ℕ) = 16 * 6 * 7 + 16 by norm_num, pow_add, pow_mul, pow_mul, h1, h2, h3]
  rw [h4]
  decide

theorem not_dvd_43_a {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hbig : ∀ w ∈ S, 3676 ≤ w) (h5 : 5 ∣ n)
    (h80 : 80 ≤ padicValNat 2 n) (h32 : padicValNat 2 n % 32 = 16) :
    ¬ 43 ∣ padicValNat 2 n := by
  intro h43
  have nz := hn.2.ne'
  have h2pow : 2 ^ padicValNat 2 n + 1 ∣ n := two_pow_add_one_dvd hn (by omega)
  have hd2753 : 2753 ∣ n :=
    (dvd_2753_pow688.trans (cyclotomic_dvd_of_odd_dvd h32 (by decide) h43)).trans h2pow
  have h2753p : Nat.Prime 2753 := by norm_num
  have hsimple : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 3676 → ¬ r ^ 2 ∣ n :=
    fun r rp r2 rl rs => (Nat.not_le_of_gt rl) (hbig r ((hS r).mpr ⟨rp, r2, rs⟩))
  have h1_2753 : n.factorization 2753 = 1 := by
    have hs := hsimple 2753 h2753p (by decide) (by decide)
    rw [h2753p.pow_dvd_iff_le_factorization nz] at hs
    have hp := h2753p.factorization_pos_of_dvd nz hd2753
    clear * - hs hp; omega
  have h1_5 : n.factorization 5 = 1 := by
    have h5p : Nat.Prime 5 := by norm_num
    have hs := hsimple 5 h5p (by decide) (by decide)
    rw [h5p.pow_dvd_iff_le_factorization nz] at hs
    have hp := h5p.factorization_pos_of_dvd nz h5
    clear * - hs hp; omega
  exact collision2 hn
    (Nat.mem_primeFactors.mpr ⟨h2753p, hd2753, nz⟩)
    (Nat.mem_primeFactors.mpr ⟨by norm_num, h5, nz⟩)
    (by decide) (by norm_num) (by decide)
    (hsimple 3 (by norm_num) (by decide) (by decide))
    (by rw [h1_2753, pow_one]; norm_num)
    (by rw [h1_5, pow_one]; norm_num)

theorem not_dvd_607_two_pow_add_one (a : ℕ) : ¬ 607 ∣ 2 ^ a + 1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hneg : (2 : ZMod 607) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have hp1 : (2 : ZMod 607) ^ 10 = 417 := by decide
  have hp2 : (417 : ZMod 607) ^ 10 = 105 := by decide
  have hp3 : (105 * 2 : ZMod 607) = 210 := by decide
  have hp4 : (210 : ZMod 607) ^ 3 = 1 := by decide
  have h303 : (2 : ZMod 607) ^ 303 = 1 := by
    rw [show (303 : ℕ) = (10 * 10 + 1) * 3 by norm_num, pow_mul, pow_add, pow_mul, pow_one,
      hp1, hp2, hp3, hp4]
  have h1 : ((2 : ZMod 607) ^ a) ^ 303 = -1 := by
    rw [hneg]
    exact Odd.neg_one_pow (by decide : Odd 303)
  have h2 : ((2 : ZMod 607) ^ a) ^ 303 = 1 := by
    rw [← pow_mul, Nat.mul_comm a 303, pow_mul, h303, one_pow]
  have : (1 : ZMod 607) = -1 := h2.symm.trans h1
  exact (by decide : (1 : ZMod 607) ≠ -1) this

theorem donor_order607 {w f : ℕ} (hd : 607 ∣ w ^ f + 1) (hsq : ¬ 607 ^ 2 ∣ w ^ f + 1) :
    Odd f ∧ ¬ 607 ∣ f ∧
    (¬ 607 ∣ w + 1 →
      1 < orderOf ((w : ZMod 607) ^ 2) ∧
      orderOf ((w : ZMod 607) ^ 2) ∣ 303 ∧
      orderOf ((w : ZMod 607) ^ 2) ∣ f ∧
      (3 ∣ f ∨ 101 ∣ f)) := by
  let : Fact (Nat.Prime 607) := ⟨by norm_num⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hn : (w : ZMod 607) ^ f = -1 := eq_neg_of_add_eq_zero_left hz
  have hf : Odd f := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨u, hu⟩
    have hsq' : ((w : ZMod 607) ^ u) ^ 2 = -1 := by
      simpa only [← pow_mul, Nat.mul_two, ← hu] using hn
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq' (by decide)
  have hf607 : ¬ 607 ∣ f := by
    rintro ⟨u, rfl⟩
    let z := w ^ u
    have hz1 : 607 ∣ z + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      dsimp [z]
      push_cast
      rw [Nat.mul_comm 607 u, pow_mul, ZMod.pow_card] at hz
      exact hz
    have hz0 : ¬ 607 ∣ z := by omega
    have hp607 : Odd (607 : ℕ) := by decide
    have ht := padicValNat.pow_add_pow hp607 hz1 hz0 hp607
    rw [one_pow, padicValNat.self (by decide : 1 < 607)] at ht
    have pos := (dvd_iff_padicValNat_ne_zero (p := 607) (Nat.succ_ne_zero z)).mp hz1
    have ht2 : 2 ≤ padicValNat 607 (z ^ 607 + 1) := by
      rw [ht]
      exact Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr pos)
    have hpow : 607 ^ 2 ∣ z ^ 607 + 1 := (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr ht2
    apply hsq
    simpa only [z, ← pow_mul, Nat.mul_comm u 607] using hpow
  refine ⟨hf, hf607, ?_⟩
  intro hlin
  have hw0 : (w : ZMod 607) ≠ 0 := by
    intro h
    rw [h, zero_pow hf.pos.ne'] at hn
    norm_num at hn
  have hpe : ((w : ZMod 607) ^ 2) ^ f = 1 := by
    rw [← pow_mul, Nat.mul_comm 2 f, pow_mul, hn]; norm_num
  have hpf : ((w : ZMod 607) ^ 2) ^ 303 = 1 := by
    rw [← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hw0
  have hd303 : orderOf ((w : ZMod 607) ^ 2) ∣ 303 := orderOf_dvd_of_pow_eq_one hpf
  have hdf : orderOf ((w : ZMod 607) ^ 2) ∣ f := orderOf_dvd_of_pow_eq_one hpe
  have hne0 : orderOf ((w : ZMod 607) ^ 2) ≠ 0 := by
    intro h0
    rw [h0] at hd303
    exact absurd (zero_dvd_iff.mp hd303) (by decide)
  have hne1 : orderOf ((w : ZMod 607) ^ 2) ≠ 1 := by
    intro h1
    have hsq' := orderOf_eq_one_iff.mp h1
    rcases sq_eq_one_iff.mp hsq' with hpos | hneg
    · rw [hpos, one_pow] at hn
      exact False.elim ((by decide : (1 : ZMod 607) ≠ -1) hn)
    · exfalso
      apply hlin
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hneg]; ring
  have hgt1 : 1 < orderOf ((w : ZMod 607) ^ 2) := by omega
  have h3or101 : 3 ∣ f ∨ 101 ∣ f := by
    obtain ⟨r, hrp, hrd⟩ := Nat.exists_prime_and_dvd hne1
    have hr303 : r ∣ 3 * 101 := by
      simpa [show (303 : ℕ) = 3 * 101 by norm_num] using hrd.trans hd303
    have hrf : r ∣ f := hrd.trans hdf
    rcases hrp.dvd_mul.mp hr303 with hr3 | hr101
    · have hreq : r = 3 := (Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp hr3
      subst hreq
      exact Or.inl hrf
    · have hreq : r = 101 := (Nat.prime_dvd_prime_iff_eq hrp (by norm_num)).mp hr101
      subst hreq
      exact Or.inr hrf
  exact ⟨hgt1, hd303, hdf, h3or101⟩

theorem linear_min607 {w : ℕ} (hw : w.Prime) (hw2 : w ≠ 2) (h607w : 607 ∣ w + 1)
    (hfac : ∀ r, r.Prime → r ∣ w + 1 → r = 2 ∨ r = 31 ∨ r = 223 ∨ r = 607 ∨ 2100 ≤ r)
    (hw1213 : w ≠ 1213) :
    19423 ≤ w := by
  by_contra! hlt
  have ho := Nat.odd_iff.mp (hw.odd_of_ne_two hw2)
  have h2w : 2 ∣ w + 1 := by omega
  have h1214 : 1214 ∣ w + 1 := by
    have hcop : Nat.Coprime 2 607 := by decide
    simpa [show 2 * 607 = 1214 by norm_num] using hcop.mul_dvd_of_dvd_of_dvd h2w h607w
  obtain ⟨k, hk⟩ := h1214
  have kpos : 0 < k := by clear * - hk; omega
  have kle15 : k ≤ 15 := by clear * - hk hlt; omega
  have kf : ∀ r, r.Prime → r ∣ k → r = 2 := by
    intro r rp rd
    have rd' : r ∣ w + 1 := by rw [hk]; exact Dvd.dvd.mul_left rd 1214
    have rle : r ≤ 15 := (Nat.le_of_dvd kpos rd).trans kle15
    rcases hfac r rp rd' with h | h | h | h | h
    · exact h
    · clear * - rle h; omega
    · clear * - rle h; omega
    · clear * - rle h; omega
    · clear * - rle h; omega
  have hnotp : ∀ a b : ℕ, a ≠ 1 → b ≠ 1 → ¬ (a * b).Prime := fun a b ha hb =>
    Nat.not_prime_mul ha hb
  have hkpow : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 := by
    clear * - kpos kle15 kf
    interval_cases k
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exfalso; exact absurd (kf 3 (by norm_num) (by decide)) (by decide)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exfalso; exact absurd (kf 5 (by norm_num) (by decide)) (by decide)
    · exfalso; exact absurd (kf 3 (by norm_num) (by decide)) (by decide)
    · exfalso; exact absurd (kf 7 (by norm_num) (by decide)) (by decide)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exfalso; exact absurd (kf 3 (by norm_num) (by decide)) (by decide)
    · exfalso; exact absurd (kf 5 (by norm_num) (by decide)) (by decide)
    · exfalso; exact absurd (kf 11 (by norm_num) (by decide)) (by decide)
    · exfalso; exact absurd (kf 3 (by norm_num) (by decide)) (by decide)
    · exfalso; exact absurd (kf 13 (by norm_num) (by decide)) (by decide)
    · exfalso; exact absurd (kf 7 (by norm_num) (by decide)) (by decide)
    · exfalso; exact absurd (kf 3 (by norm_num) (by decide)) (by decide)
  rcases hkpow with rfl | rfl | rfl | rfl
  · exact hw1213 (by clear * - hk; omega)
  · have hweq : w = 3 * 809 := by clear * - hk; omega
    rw [hweq] at hw; exact hnotp 3 809 (by decide) (by decide) hw
  · have hweq : w = 5 * 971 := by clear * - hk; omega
    rw [hweq] at hw; exact hnotp 5 971 (by decide) (by decide) hw
  · have hweq : w = 3 * 3237 := by clear * - hk; omega
    rw [hweq] at hw; exact hnotp 3 3237 (by decide) (by decide) hw

theorem card4_of_branch {n : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h65 : 65537 ^ 2 ∣ n) (h436 : 4365089 ∈ S) (h84 : 84589 ∈ S)
    (hbr : (6763 ∈ S ∧ (n.factorization 6763 % 8 = 4 ∨ 64 ∣ n.factorization 6763)) ∨
      (58689313 ∈ S ∧ (n.factorization 58689313 % 16 = 8 ∨ 64 ∣ n.factorization 58689313))) :
    4 ≤ S.card := by
  have h65S : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num, by decide, h65⟩
  rcases hbr with ⟨h67, _⟩ | ⟨h58, _⟩
  · have hsub : ({65537, 4365089, 84589, 6763} : Finset ℕ) ⊆ S := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    simpa [show ({65537, 4365089, 84589, 6763} : Finset ℕ).card = 4 by decide] using hc
  · have hsub : ({65537, 4365089, 84589, 58689313} : Finset ℕ) ⊆ S := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    simpa [show ({65537, 4365089, 84589, 58689313} : Finset ℕ).card = 4 by decide] using hc

theorem donor_class607 {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha : ∀ w ∈ S, 128 ≤ w ∧ S.card + 3 ≤ w)
    (hb : ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hbig : ∀ w ∈ S, 3676 ≤ w)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n) (h607 : 607 ∣ n)
    (h2100 : ∀ r : ℕ, r.Prime → r ∣ n → r < 2100 →
      r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ r = 607)
    (h65 : 65537 ^ 2 ∣ n) (h65e : n.factorization 65537 % 32 = 16)
    (h436 : 4365089 ∈ S) (h436e : n.factorization 4365089 % 4 = 2)
    (h84 : 84589 ∈ S) (h84e : 2 ∣ n.factorization 84589)
    (hbr : (6763 ∈ S ∧ (n.factorization 6763 % 8 = 4 ∨ 64 ∣ n.factorization 6763)) ∨
      (58689313 ∈ S ∧ (n.factorization 58689313 % 16 = 8 ∨ 64 ∣ n.factorization 58689313))) :
    (∃ w ∈ n.primeFactors, 607 ∣ w ^ n.factorization w + 1 ∧ Odd (n.factorization w) ∧
      ¬ 607 ∣ n.factorization w ∧ w % 3 = 1 ∧ 607 ∣ w + 1 ∧ 19423 ≤ w) ∨
    (5 ≤ S.card ∧ (∀ z ∈ S, 4201 ≤ z) ∧
      ∃ w ∈ S, w ≠ 65537 ∧ w ≠ 4365089 ∧ w ≠ 84589 ∧
        607 ∣ w ^ n.factorization w + 1 ∧ Odd (n.factorization w) ∧
        ¬ 607 ∣ n.factorization w ∧ w % 3 = 1 ∧ ¬ 607 ∣ w + 1 ∧
        1 < orderOf ((w : ZMod 607) ^ 2) ∧ orderOf ((w : ZMod 607) ^ 2) ∣ 303 ∧
        orderOf ((w : ZMod 607) ^ 2) ∣ n.factorization w ∧
        (3 ∣ n.factorization w ∨ 101 ∣ n.factorization w)) := by
  have nz := hn.2.ne'
  have simple : ∀ r : ℕ, r.Prime → r ≠ 2 → r < 3676 → ¬ r ^ 2 ∣ n :=
    fun r rp r2 rl rs => (Nat.not_le_of_gt rl) (hbig r ((hS r).mpr ⟨rp, r2, rs⟩))
  have one {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (rl : r < 3676) (rd : r ∣ n) :
      n.factorization r = 1 := by
    have hs := simple r rp r2 rl
    rw [rp.pow_dvd_iff_le_factorization nz] at hs
    have hp := rp.factorization_pos_of_dvd nz rd
    clear * - hs hp
    omega
  have mem {r : ℕ} (rp : r.Prime) (rd : r ∣ n) : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨rp, rd, nz⟩
  have hprod : 607 ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) := by
    rw [prod_eq_two_mul hn]
    exact h607.mul_left _
  obtain ⟨w, wm, hd⟩ :=
    (Nat.Prime.prime (show Nat.Prime 607 by norm_num)).dvd_finsetProd_iff _ |>.mp hprod
  rw [Nat.add_comm] at hd
  have wp := Nat.prime_of_mem_primeFactors wm
  have wn := Nat.dvd_of_mem_primeFactors wm
  have component : w ^ n.factorization w + 1 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, Nat.add_comm (w ^ n.factorization w) 1]
    exact Finset.dvd_prod_of_mem _ wm
  have hsq : ¬ 607 ^ 2 ∣ w ^ n.factorization w + 1 := fun h =>
    simple 607 (by norm_num) (by decide) (by decide)
      ((show (607 ^ 2).Coprime 2 by decide).dvd_of_dvd_mul_left (h.trans component))
  obtain ⟨odd, ne607, nonlin⟩ := donor_order607 hd hsq
  have w2 : w ≠ 2 := by
    rintro rfl
    exact not_dvd_607_two_pow_add_one (n.factorization 2) hd
  have notsimple {r : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (rl : r < 3676) (rd : r ∣ n)
      (hr : ¬ 607 ∣ r + 1) : w ≠ r := by
    rintro rfl
    rw [one rp r2 rl rd, pow_one] at hd
    exact hr hd
  have w3 : w ≠ 3 := notsimple (by norm_num) (by decide) (by decide) h3 (by decide)
  have w5 : w ≠ 5 := notsimple (by norm_num) (by decide) (by decide) h5 (by decide)
  have w19 : w ≠ 19 := notsimple (by norm_num) (by decide) (by decide) h19 (by decide)
  have w223 : w ≠ 223 := notsimple (by norm_num) (by decide) (by decide) h223 (by decide)
  have w607 : w ≠ 607 := notsimple (by norm_num) (by decide) (by decide) h607 (by decide)
  have suc : w + 1 ∣ w ^ n.factorization w + 1 := by simpa using odd.nat_add_dvd_pow_add_pow w 1
  have coll {r u : ℕ} (rp : r.Prime) (r2 : r ≠ 2) (rl : r < 3676) (up : u.Prime) (u2 : u ≠ 2)
      (ul : u < 3676) (un : u ∣ n) (hwu : w ≠ u) (hru : r ∣ u + 1) : ¬ r ∣ w + 1 := fun h =>
    collision2 hn wm (mem up un) hwu rp r2 (simple r rp r2 rl) (h.trans suc)
      (by rw [one up u2 ul un, pow_one]; exact hru)
  have n3 : ¬ 3 ∣ w + 1 := coll (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) h5 w5 (by decide)
  have n5 : ¬ 5 ∣ w + 1 := coll (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) h19 w19 (by decide)
  have n7 : ¬ 7 ∣ w + 1 := coll (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) h223 w223 (by decide)
  have n19 : ¬ 19 ∣ w + 1 := coll (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
    (by decide) h607 w607 (by decide)
  have hw3 : ¬ 3 ∣ w := fun h => w3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) wp).mp h).symm
  have hmod3 : w % 3 = 1 := by clear * - hw3 n3; omega
  by_cases hlin : 607 ∣ w + 1
  · left
    refine ⟨w, wm, hd, odd, ne607, hmod3, hlin, ?_⟩
    apply linear_min607 wp w2 hlin
    · intro r rp rd
      by_cases r2 : r = 2
      · exact Or.inl r2
      by_cases r31 : r = 31
      · exact Or.inr (Or.inl r31)
      by_cases r223 : r = 223
      · exact Or.inr (Or.inr (Or.inl r223))
      by_cases r607 : r = 607
      · exact Or.inr (Or.inr (Or.inr (Or.inl r607)))
      right; right; right; right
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
      · exact r223 h
      · exact r607 h
    · rintro rfl
      have := h2100 1213 wp wn (by decide)
      clear * - this
      omega
  · right
    have he : 2 ≤ n.factorization w := by
      have pos := wp.factorization_pos_of_dvd nz wn
      by_contra! h
      have he1 : n.factorization w = 1 := by clear * - pos h; omega
      exact hlin (by simpa [he1] using hd)
    have hwS : w ∈ S := (hS w).mpr ⟨wp, w2, (wp.pow_dvd_iff_le_factorization nz).mpr he⟩
    have hwne65 : w ≠ 65537 := by
      rintro rfl; obtain ⟨v, hv⟩ := odd; clear * - h65e hv; omega
    have hwne436 : w ≠ 4365089 := by
      rintro rfl; obtain ⟨v, hv⟩ := odd; clear * - h436e hv; omega
    have hwne84 : w ≠ 84589 := by
      rintro rfl; obtain ⟨u, hu⟩ := h84e; obtain ⟨v, hv⟩ := odd; clear * - hu hv; omega
    have hcard5 : 5 ≤ S.card := by
      have h65S : 65537 ∈ S := (hS 65537).mpr ⟨by norm_num, by decide, h65⟩
      rcases hbr with ⟨h67, h67e⟩ | ⟨h58, h58e⟩
      · have hwne67 : w ≠ 6763 := by
          rintro rfl; obtain ⟨v, hv⟩ := odd
          rcases h67e with h1 | ⟨u, hu⟩
          · clear * - h1 hv; omega
          · clear * - hu hv; omega
        have hsub : insert w ({65537, 4365089, 84589, 6763} : Finset ℕ) ⊆ S := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption
        have hnotmem : w ∉ ({65537, 4365089, 84589, 6763} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hwne65, hwne436, hwne84, hwne67⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotmem] at hc
        simpa [show ({65537, 4365089, 84589, 6763} : Finset ℕ).card = 4 by decide] using hc
      · have hwne58 : w ≠ 58689313 := by
          rintro rfl; obtain ⟨v, hv⟩ := odd
          rcases h58e with h1 | ⟨u, hu⟩
          · clear * - h1 hv; omega
          · clear * - hu hv; omega
        have hsub : insert w ({65537, 4365089, 84589, 58689313} : Finset ℕ) ⊆ S := by
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption
        have hnotmem : w ∉ ({65537, 4365089, 84589, 58689313} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hwne65, hwne436, hwne84, hwne58⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotmem] at hc
        simpa [show ({65537, 4365089, 84589, 58689313} : Finset ℕ).card = 4 by decide] using hc
    have hbig5 : ∀ z ∈ S, 4201 ≤ z := kernel_ge_4201 ha hb hcard5
    obtain ⟨hgt1, hd303, hdf, h3or101⟩ := nonlin hlin
    exact ⟨hcard5, hbig5, w, hwS, hwne65, hwne436, hwne84, hd, odd, ne607, hmod3, hlin,
      hgt1, hd303, hdf, h3or101⟩

def H1 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 80 ≤ padicValNat 2 n → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    ¬ 43 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    4 ≤ S.card → (∀ z ∈ S, 3676 ≤ z) →
    padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 32 = 16 → 4365089 ∈ S →
    ((6763 ∈ S ∧ (n.factorization 6763 % 8 = 4 ∨ 64 ∣ n.factorization 6763)) ∨
      (58689313 ∈ S ∧ (n.factorization 58689313 % 16 = 8 ∨ 64 ∣ n.factorization 58689313))) →
    n.factorization 4365089 % 4 = 2 → 84589 ∈ S →
    2 ∣ n.factorization 84589 → n.factorization 84589 % 16 ≠ 8 → n.factorization 84589 % 128 ≠ 64 →
    (∃ w ∈ n.primeFactors, 607 ∣ w ^ n.factorization w + 1 ∧ Odd (n.factorization w) ∧
      ¬ 607 ∣ n.factorization w ∧ w % 3 = 1 ∧ 607 ∣ w + 1 ∧ 19423 ≤ w) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ j : Fin 45 × Fin 1738537, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 80 ≤ padicValNat 2 n → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    ¬ 43 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    5 ≤ S.card → (∀ z ∈ S, 4201 ≤ z) →
    padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 32 = 16 → 4365089 ∈ S →
    ((6763 ∈ S ∧ (n.factorization 6763 % 8 = 4 ∨ 64 ∣ n.factorization 6763)) ∨
      (58689313 ∈ S ∧ (n.factorization 58689313 % 16 = 8 ∨ 64 ∣ n.factorization 58689313))) →
    n.factorization 4365089 % 4 = 2 → 84589 ∈ S →
    2 ∣ n.factorization 84589 → n.factorization 84589 % 16 ≠ 8 → n.factorization 84589 % 128 ≠ 64 →
    (∃ w ∈ S, w ≠ 65537 ∧ w ≠ 4365089 ∧ w ≠ 84589 ∧
      607 ∣ w ^ n.factorization w + 1 ∧ Odd (n.factorization w) ∧
      ¬ 607 ∣ n.factorization w ∧ w % 3 = 1 ∧ ¬ 607 ∣ w + 1 ∧
      1 < orderOf ((w : ZMod 607) ^ 2) ∧ orderOf ((w : ZMod 607) ^ 2) ∣ 303 ∧
      orderOf ((w : ZMod 607) ^ 2) ∣ n.factorization w ∧
      (3 ∣ n.factorization w ∨ 101 ∣ n.factorization w)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro hH1 hH2 j
  obtain ⟨A1, hA1⟩ := hH1 j
  obtain ⟨A2, hA2⟩ := hH2 j
  refine ⟨max A1 A2, ?_⟩
  intro n hn hnsq S hS ha hb h4 h3 h5 h7 h19 hN h16 h64 h31 h2100 h223 h607 h80 hnot3 hnot7 hprod _ h32 h65 hj3 hScard hj2S hj2ne h65e h436 hbr h436e h84 h84e h84ne16 h84ne128
  have hcard4 : 4 ≤ S.card := card4_of_branch hS h65 h436 h84 hbr
  have hbig4 : ∀ z ∈ S, 3676 ≤ z := kernel_ge_3676 ha hb hcard4
  have hnot43 : ¬ 43 ∣ padicValNat 2 n := not_dvd_43_a hn hS hbig4 h5 h80 h32
  obtain hsplit := donor_class607 hn hS ha hb hbig4 h3 h5 h19 h223 h607 h2100 h65 h65e h436 h436e h84 h84e hbr
  rcases hsplit with hlin | ⟨hcard5, hbig5, hnonlin⟩
  · exact (hA1 n hn hnsq S hS ha hb h4 h3 h5 h7 h19 hN h16 h64 h31 h2100 h223 h607 h80 hnot3 hnot7 hnot43 hprod hcard4 hbig4 h32 h65 hj3 hScard hj2S hj2ne h65e h436 hbr h436e h84 h84e h84ne16 h84ne128 hlin).trans (le_max_left _ _)
  · exact (hA2 n hn hnsq S hS ha hb h4 h3 h5 h7 h19 hN h16 h64 h31 h2100 h223 h607 h80 hnot3 hnot7 hnot43 hprod hcard5 hbig5 h32 h65 hj3 hScard hj2S hj2ne h65e h436 hbr h436e h84 h84e h84ne16 h84ne128 hnonlin).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

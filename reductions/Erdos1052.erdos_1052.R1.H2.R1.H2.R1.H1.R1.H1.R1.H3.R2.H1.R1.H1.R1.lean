import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1
import Mathlib.Data.List.Prime

/-!
Four exponent progressions force sets of repeated primes whose product
exceeds the rational support cap. This rules out the four corresponding
direct suppliers. For the remaining cases, split the exponent of 65537
and rule out four odd divisors in its smaller two-adic layer.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1

private theorem power_eq_of_bits {r d c : ℕ} (bits : List Bool)
    (he : bits.foldl (fun x bit => if bit then 2 * x + 1 else 2 * x) 0 = d)
    (hc : bits.foldl
      (fun x bit => if bit then (x * x % r) * (2 % r) % r else x * x % r) 1 = c) :
    (2 : ZMod r) ^ d = (c : ZMod r) :=
  zmod_pow_chunk (a := 2) bits (by simp) he hc

private theorem two_power_neg_one {r a : ℕ} (hd : r ∣ 2 ^ a + 1) :
    (2 : ZMod r) ^ a = -1 := by
  have hz : ((2 ^ a + 1 : ℕ) : ZMod r) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

private theorem order_from_prime_factors {M : Type} [Monoid M] {x : M} {n : ℕ}
    (hpow : x ^ n = 1) (htest : ∀ p : ℕ, p.Prime → p ∣ n → x ^ (n / p) ≠ 1) :
    orderOf x = n := by
  obtain ⟨d, hd⟩ := orderOf_dvd_of_pow_eq_one hpow
  by_cases hd1 : d = 1
  · simpa [hd1] using hd.symm
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime hd1
  obtain ⟨f, hf⟩ := Nat.minFac_dvd d
  have hmul : orderOf x * p ∣ n := ⟨f, by
    calc
      n = orderOf x * d := hd
      _ = orderOf x * (p * f) := by rw [← hf]
      _ = (orderOf x * p) * f := (Nat.mul_assoc _ _ _).symm⟩
  have hpN : p ∣ n := (dvd_mul_left p (orderOf x)).trans hmul
  have hdvd : orderOf x ∣ n / p := (Nat.dvd_div_iff_mul_dvd hpN).mpr (by
    simpa only [mul_comm p (orderOf x)] using hmul)
  exact False.elim (htest p hp hpN (orderOf_dvd_iff_pow_eq_one.mp hdvd))

private theorem certified_residue {r d a : ℕ} {ps : List ℕ} (hprime : r.Prime)
    (hr : 2 < r) (hd : 2304 ≤ d) (hprod : ps.prod = 2 * d)
    (hhalf : (2 : ZMod r) ^ d = ((r - 1 : ℕ) : ZMod r))
    (htests : ∀ p ∈ ps, p.Prime ∧ (2 : ZMod r) ^ ((2 * d) / p) ≠ 1)
    (hseed : r ∣ 2 ^ a + 1) : a % (2 * d) = d := by
  let _ : Fact r.Prime := ⟨hprime⟩
  have hrPred : ((r - 1 : ℕ) : ZMod r) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hsum : (r - 1) + 1 = r := by omega
    rw [← Nat.cast_one (R := ZMod r), ← Nat.cast_add, hsum, ZMod.natCast_self]
  have hh : (2 : ZMod r) ^ d = -1 := hhalf.trans hrPred
  have hfull : (2 : ZMod r) ^ (2 * d) = 1 := by
    rw [mul_comm, pow_mul, hh]
    norm_num
  have ho : orderOf (2 : ZMod r) = 2 * d := by
    refine order_from_prime_factors hfull ?_
    intro p hp hpd
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff hp.prime).mp (hprod.symm ▸ hpd)
    have he := (Nat.prime_dvd_prime_iff_eq hp (htests q hq).1).mp hpq
    exact he ▸ (htests q hq).2
  have h2 : (2 : ZMod r) ≠ 0 := by
    intro he
    have hz : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast he
    exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 r).mp hz))
  let x : (ZMod r)ˣ := Units.mk0 (2 : ZMod r) h2
  have he : x ^ a = x ^ d := by
    apply Units.ext
    exact (two_power_neg_one hseed).trans hh.symm
  have hc := (pow_eq_pow_iff_modEq (x := x)).mp he
  rw [← orderOf_units] at hc
  change a ≡ d [MOD orderOf (2 : ZMod r)] at hc
  rw [ho] at hc
  change a % (2 * d) = d % (2 * d) at hc
  exact hc.trans (Nat.mod_eq_of_lt (by omega : d < 2 * d))

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem exponent_one_of_not_mem {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hmem : q ∉ S) : n.factorization q = 1 := by
  have hpos := hq.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization q := fun hge =>
    hmem ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr hge⟩)
  exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)) hpos

/-- A simple direct seed cannot feed 3 after 5 already feeds it, and it
cannot supply an excluded small prime either. -/
private theorem force_repeat {n q p : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) (hmin : ∀ z ∈ S, 128 ≤ z)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hq : q.Prime) (hq5 : 5 < q) (hseed : q ∣ 2 ^ padicValNat 2 n + 1)
    (hp : p.Prime) (hd : p ∣ q + 1)
    (hx : p = 3 ∨ p < 1899 ∧ p ∉ ({2,3,5,7,19,31,223,991,1783} : Finset ℕ)) : q ∈ S := by
  have hn := h.2.ne'
  have hq2 : q ≠ 2 := ne_of_gt (lt_trans (by decide) hq5)
  have hqN : q ∣ n := component_dvd h Nat.prime_two h2 hq hq2 (by
    rw [Nat.factorization_def n Nat.prime_two]; exact hseed)
  by_contra hqOut
  have hqe := exponent_one_of_not_mem hn hS hq hq2 hqN hqOut
  rcases hx with rfl | ⟨hpl, hnot⟩
  · let f := fun z : ℕ => 1 + z ^ n.factorization z
    have h5p : Nat.Prime 5 := by norm_num
    have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨h5p, h5, hn⟩
    have hqm : q ∈ n.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨ne_of_gt hq5,
      Nat.mem_primeFactors.mpr ⟨hq, hqN, hn⟩⟩
    have h5e := exponent_one_of_not_mem hn hS h5p (by decide) h5
      (fun hz => (by decide : ¬128 ≤ (5 : ℕ)) (hmin _ hz))
    have h3a : 3 ∣ f 5 := by simp only [f, h5e, pow_one]; decide
    have h3b : 3 ∣ f q := by simpa [f, hqe, add_comm] using hd
    have hrest := h3b.trans (Finset.dvd_prod_of_mem f hqm)
    have h3sq : 3^2 ∣ 2 * n := by
      rw [← prod_eq_two_mul h, ← Finset.mul_prod_erase n.primeFactors f h5mem]
      simpa only [pow_two] using Nat.mul_dvd_mul h3a hrest
    have h3sqN : 3^2 ∣ n := (by decide : (3^2 : ℕ).Coprime 2).dvd_of_dvd_mul_left h3sq
    exact (by decide : ¬128 ≤ (3 : ℕ)) (hmin 3 ((hS 3).mpr ⟨by norm_num, by decide, h3sqN⟩))
  · have hp2 : p ≠ 2 := fun he => hnot (by simp [he])
    have hpN : p ∣ n := component_dvd h hq hqN hp hp2 (by simpa [hqe] using hd)
    apply hnot
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hall p hp hpN hpl

private theorem cap_at_member {S : Finset ℕ} (hdom : ∀ p ∈ S, S.card + 3 ≤ p)
    (hcap : (∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097)
    {p : ℕ} (hp : p ∈ S) : 2101 * S.card + 6299 ≤ 4 * p := by
  let w := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))
  have hden {q : ℕ} (hq : q ∈ S) : 0 < (q : ℚ) - 2 - (S.card : ℚ) := by
    have hle : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hdom q hq
    linarith only [hle]
  have hw : ∀ q ∈ S, 1 ≤ w q := by
    intro q hq
    apply (le_div_iff₀ (hden hq)).2
    have hc : (0 : ℚ) ≤ (S.card : ℚ) := by positivity
    linarith only [hc]
  have hpos : w p ≤ (2101 : ℚ)/2097 := calc
    _ ≤ ∏ z ∈ S, w z := by
      rw [← Finset.mul_prod_erase S w hp]
      exact le_mul_of_one_le_right (zero_le_one.trans (hw p hp))
        (Finset.one_le_prod fun q hq => hw q (Finset.mem_of_mem_erase hq))
    _ ≤ _ := hcap
  have hineq : (p : ℚ) + 1 ≤ 2101 / 2097 * ((p : ℚ) - 2 - (S.card : ℚ)) :=
    (div_le_iff₀ (hden hp)).1 hpos
  have hlin : 2101 * (S.card : ℚ) + 6299 ≤ 4 * (p : ℚ) := by linarith only [hineq]
  exact_mod_cast hlin

private theorem cap_mono {T S : Finset ℕ} (hTS : T ⊆ S)
    (hdom : ∀ p ∈ S, S.card + 3 ≤ p) :
    (∏ p ∈ T, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (T.card : ℚ)))) ≤
      ∏ p ∈ S, (((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))) := by
  let wt := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 2 - (T.card : ℚ))
  let ws := fun p : ℕ => ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))
  have hc : (T.card : ℚ) ≤ S.card := by exact_mod_cast Finset.card_le_card hTS
  have hden {p : ℕ} (hp : p ∈ S) : 0 < (p : ℚ) - 2 - (S.card : ℚ) := by
    have hle : (S.card : ℚ) + 3 ≤ p := by exact_mod_cast hdom p hp
    linarith only [hle]
  have hmono : ∀ p ∈ T, wt p ≤ ws p := by
    intro p hp
    exact div_le_div_of_nonneg_left (by positivity) (hden (hTS hp)) (by linarith only [hc])
  have hone : ∀ p ∈ S, 1 ≤ ws p := by
    intro p hp
    apply (le_div_iff₀ (hden hp)).2
    have hz : (0 : ℚ) ≤ (S.card : ℚ) := by positivity
    linarith only [hz]
  calc
    ∏ p ∈ T, wt p ≤ ∏ p ∈ T, ws p := Finset.prod_le_prod (fun p hp => by
      have hh := hden (hTS hp)
      exact div_nonneg (by positivity) (by linarith only [hh, hc])) hmono
    _ ≤ ∏ p ∈ S, ws p := Finset.prod_le_prod_of_subset_of_one_le hTS
      (fun p hp => zero_le_one.trans (hone p (hTS hp))) (fun p hp _ => hone p hp)

private theorem no_2753_with_third {S : Finset ℕ} {p : ℕ} (hF : 65537 ∈ S) (h2753 : 2753 ∈ S)
    (hp : p ∈ S) (hpF : p ≠ 65537) (hp2753 : p ≠ 2753) (hdom : ∀ q ∈ S, S.card + 3 ≤ q)
    (hcap : (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097) : False := by
  have hs : ({p, 2753, 65537} : Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff, hp, h2753, hF]
  have hc : 3 ≤ S.card := by simpa [Finset.card_insert_of_notMem, hpF, hp2753] using Finset.card_le_card hs
  have hbound := cap_at_member hdom hcap h2753
  omega

private theorem no_five_repeats {S : Finset ℕ}
    (hT : ({5953,19841,65537,251969,414721} : Finset ℕ) ⊆ S)
    (hdom : ∀ q ∈ S, S.card + 3 ≤ q)
    (hcap : (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097) : False := by
  let T : Finset ℕ := {5953,19841,65537,251969,414721}
  have hbound := (cap_mono hT hdom).trans hcap
  have hcard : T.card = 5 := by decide
  change (∏ q ∈ T, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (T.card : ℚ)))) ≤ 2101 / 2097 at hbound
  rw [hcard] at hbound
  have hfail : (2101 : ℚ)/2097 <
      ∏ q ∈ T, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (5 : ℚ))) := by
    norm_num [T, Finset.prod_insert]
  exact (not_lt_of_ge hbound) hfail


private theorem residue_19841 {a : ℕ} (hseed : 19841 ∣ 2 ^ a + 1) :
    a % 4960 = 2480 := by
  refine certified_residue (r := 19841) (d := 2480) (ps := [2, 2, 2, 2, 2, 5, 31])
    (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_ hseed
  · exact power_eq_of_bits [true, false, false, true, true, false, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 19841) (a := 2) (e := 2480)
        [true, false, false, true, true, false, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 19841) (a := 2) (e := 2480)
        [true, false, false, true, true, false, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 19841) (a := 2) (e := 2480)
        [true, false, false, true, true, false, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 19841) (a := 2) (e := 2480)
        [true, false, false, true, true, false, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 19841) (a := 2) (e := 2480)
        [true, false, false, true, true, false, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 19841) (a := 2) (e := 992)
        [true, true, true, true, true, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 19841) (a := 2) (e := 160)
        [true, false, true, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

private theorem no_residue_2480 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) (hmin : ∀ z ∈ S, 128 ≤ z)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hdom : ∀ q ∈ S, S.card + 3 ≤ q)
    (hcap : (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097)
    (hF : 65537 ∈ S) (hc : padicValNat 2 n % 4960 = 2480) : False := by
  have h5953 := force_repeat (q := 5953) (p := 13) hn hS hmin h2 h5 hall
    (by norm_num) (by decide)
    (lift_odd_dvd (d := 2480) hc (dvd_pow_add_one_bits (p := 5953) (b := 2) (a := 2480) (by decide)
        [true, false, false, true, true, false, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    (by norm_num) (by decide) (by decide)
  have h19841 := force_repeat (q := 19841) (p := 3) hn hS hmin h2 h5 hall
    (by norm_num) (by decide)
    (lift_odd_dvd (d := 2480) hc (dvd_pow_add_one_bits (p := 19841) (b := 2) (a := 2480) (by decide)
        [true, false, false, true, true, false, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    (by norm_num) (by decide) (by decide)
  have h251969 := force_repeat (q := 251969) (p := 3) hn hS hmin h2 h5 hall
    (by norm_num) (by decide)
    (lift_odd_dvd (d := 2480) hc (dvd_pow_add_one_bits (p := 251969) (b := 2) (a := 2480) (by decide)
        [true, false, false, true, true, false, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    (by norm_num) (by decide) (by decide)
  have h414721 := force_repeat (q := 414721) (p := 11) hn hS hmin h2 h5 hall
    (by norm_num) (by decide)
    (lift_odd_dvd (d := 2480) hc (dvd_pow_add_one_bits (p := 414721) (b := 2) (a := 2480) (by decide)
        [true, false, false, true, true, false, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    (by norm_num) (by decide) (by decide)
  apply no_five_repeats (S := S) ?_ hdom hcap
  simp [Finset.insert_subset_iff, hF, h5953, h19841, h251969, h414721]

private theorem residue_85313 {a : ℕ} (hseed : 85313 ∣ 2 ^ a + 1) :
    a % 42656 = 21328 := by
  refine certified_residue (r := 85313) (d := 21328) (ps := [2, 2, 2, 2, 2, 31, 43])
    (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_ hseed
  · exact power_eq_of_bits [true, false, true, false, false, true, true, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 85313) (a := 2) (e := 21328)
        [true, false, true, false, false, true, true, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 85313) (a := 2) (e := 21328)
        [true, false, true, false, false, true, true, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 85313) (a := 2) (e := 21328)
        [true, false, true, false, false, true, true, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 85313) (a := 2) (e := 21328)
        [true, false, true, false, false, true, true, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 85313) (a := 2) (e := 21328)
        [true, false, true, false, false, true, true, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 85313) (a := 2) (e := 1376)
        [true, false, true, false, true, true, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 85313) (a := 2) (e := 992)
        [true, true, true, true, true, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

private theorem no_residue_21328 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) (hmin : ∀ z ∈ S, 128 ≤ z)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hdom : ∀ q ∈ S, S.card + 3 ≤ q)
    (hcap : (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097)
    (hF : 65537 ∈ S) (hc : padicValNat 2 n % 42656 = 21328) : False := by
  have h2753 := force_repeat (q := 2753) (p := 3) hn hS hmin h2 h5 hall
    (by norm_num) (by decide)
    (lift_odd_dvd (d := 21328) hc (dvd_pow_add_one_bits (p := 2753) (b := 2) (a := 21328) (by decide)
        [true, false, true, false, false, true, true, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    (by norm_num) (by decide) (by decide)
  have h5953 := force_repeat (q := 5953) (p := 13) hn hS hmin h2 h5 hall
    (by norm_num) (by decide)
    (lift_odd_dvd (d := 21328) hc (dvd_pow_add_one_bits (p := 5953) (b := 2) (a := 21328) (by decide)
        [true, false, true, false, false, true, true, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    (by norm_num) (by decide) (by decide)
  exact no_2753_with_third hF h2753 h5953 (by decide) (by decide) hdom hcap

private theorem residue_217409 {a : ℕ} (hseed : 217409 ∣ 2 ^ a + 1) :
    a % 108704 = 54352 := by
  refine certified_residue (r := 217409) (d := 54352) (ps := [2, 2, 2, 2, 2, 43, 79])
    (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_ hseed
  · exact power_eq_of_bits [true, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 217409) (a := 2) (e := 54352)
        [true, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 217409) (a := 2) (e := 54352)
        [true, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 217409) (a := 2) (e := 54352)
        [true, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 217409) (a := 2) (e := 54352)
        [true, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 217409) (a := 2) (e := 54352)
        [true, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 217409) (a := 2) (e := 2528)
        [true, false, false, true, true, true, true, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 217409) (a := 2) (e := 1376)
        [true, false, true, false, true, true, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

private theorem no_residue_54352 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) (hmin : ∀ z ∈ S, 128 ≤ z)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hdom : ∀ q ∈ S, S.card + 3 ≤ q)
    (hcap : (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097)
    (hF : 65537 ∈ S) (hc : padicValNat 2 n % 108704 = 54352) : False := by
  have h2753 := force_repeat (q := 2753) (p := 3) hn hS hmin h2 h5 hall
    (by norm_num) (by decide)
    (lift_odd_dvd (d := 54352) hc (dvd_pow_add_one_bits (p := 2753) (b := 2) (a := 54352) (by decide)
        [true, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    (by norm_num) (by decide) (by decide)
  have h217409 := force_repeat (q := 217409) (p := 3) hn hS hmin h2 h5 hall
    (by norm_num) (by decide)
    (lift_odd_dvd (d := 54352) hc (dvd_pow_add_one_bits (p := 217409) (b := 2) (a := 54352) (by decide)
        [true, true, false, true, false, true, false, false, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    (by norm_num) (by decide) (by decide)
  exact no_2753_with_third hF h2753 h217409 (by decide) (by decide) hdom hcap

private theorem residue_233921 {a : ℕ} (hseed : 233921 ∣ 2 ^ a + 1) :
    a % 116960 = 58480 := by
  refine certified_residue (r := 233921) (d := 58480) (ps := [2, 2, 2, 2, 2, 5, 17, 43])
    (by norm_num) (by decide) (by decide) (by decide +kernel) ?_ ?_ hseed
  · exact power_eq_of_bits [true, true, true, false, false, true, false, false, false, true, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 233921) (a := 2) (e := 58480)
        [true, true, true, false, false, true, false, false, false, true, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 233921) (a := 2) (e := 58480)
        [true, true, true, false, false, true, false, false, false, true, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 233921) (a := 2) (e := 58480)
        [true, true, true, false, false, true, false, false, false, true, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 233921) (a := 2) (e := 58480)
        [true, true, true, false, false, true, false, false, false, true, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 233921) (a := 2) (e := 58480)
        [true, true, true, false, false, true, false, false, false, true, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 233921) (a := 2) (e := 23392)
        [true, false, true, true, false, true, true, false, true, true, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 233921) (a := 2) (e := 6880)
        [true, true, false, true, false, true, true, true, false, false, false, false, false] (by decide +kernel) (by decide +kernel)
    · refine ⟨by norm_num, ?_⟩
      exact zmod_pow_ne_one_bits (p := 233921) (a := 2) (e := 2720)
        [true, false, true, false, true, false, true, false, false, false, false, false] (by decide +kernel) (by decide +kernel)

private theorem no_residue_58480 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) (hmin : ∀ z ∈ S, 128 ≤ z)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hdom : ∀ q ∈ S, S.card + 3 ≤ q)
    (hcap : (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097)
    (hF : 65537 ∈ S) (hc : padicValNat 2 n % 116960 = 58480) : False := by
  have h2753 := force_repeat (q := 2753) (p := 3) hn hS hmin h2 h5 hall
    (by norm_num) (by decide)
    (lift_odd_dvd (d := 58480) hc (dvd_pow_add_one_bits (p := 2753) (b := 2) (a := 58480) (by decide)
        [true, true, true, false, false, true, false, false, false, true, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    (by norm_num) (by decide) (by decide)
  have h5441 := force_repeat (q := 5441) (p := 3) hn hS hmin h2 h5 hall
    (by norm_num) (by decide)
    (lift_odd_dvd (d := 58480) hc (dvd_pow_add_one_bits (p := 5441) (b := 2) (a := 58480) (by decide)
        [true, true, true, false, false, true, false, false, false, true, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    (by norm_num) (by decide) (by decide)
  exact no_2753_with_third hF h2753 h5441 (by decide) (by decide) hdom hcap

private theorem prime_4087873 : Nat.Prime 4087873 := by
  refine lucas_primality 4087873 (7 : ZMod 4087873) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 4087873) (a := 7)
      (e1 := 0) (e2 := 4087872) (r1 := 1) (r2 := 1)
      [true, true, true, true, true, false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    simpa using proof0
  · have hfac : 4087873 - 1 = 2^6 * 3^2 * 47 * 151 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (4087873 - 1) / 151 = 27072 by norm_num]
      have proof0 := zmod_pow_chunk (p := 4087873) (a := 7)
        (e1 := 0) (e2 := 27072) (r1 := 1) (r2 := 2371298)
        [true, true, false, true, false, false, true, true, true, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (7 : ZMod 4087873) ^ 27072 = ((2371298 : ℕ) : ZMod 4087873) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (4087873 - 1) / 47 = 86976 by norm_num]
      have proof0 := zmod_pow_chunk (p := 4087873) (a := 7)
        (e1 := 0) (e2 := 86976) (r1 := 1) (r2 := 2020321)
        [true, false, true, false, true, false, false, true, true, true, true, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (7 : ZMod 4087873) ^ 86976 = ((2020321 : ℕ) : ZMod 4087873) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (4087873 - 1) / 3 = 1362624 by norm_num]
      have proof0 := zmod_pow_chunk (p := 4087873) (a := 7)
        (e1 := 0) (e2 := 1362624) (r1 := 1) (r2 := 21301)
        [true, false, true, false, false, true, true, false, false, true, false, true, false, true, true, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (7 : ZMod 4087873) ^ 1362624 = ((21301 : ℕ) : ZMod 4087873) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (4087873 - 1) / 2 = 2043936 by norm_num]
    have proof0 := zmod_pow_chunk (p := 4087873) (a := 7)
      (e1 := 0) (e2 := 2043936) (r1 := 1) (r2 := 4087872)
      [true, true, true, true, true, false, false, true, true, false, false, false, false, false, false, true, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have hpow : (7 : ZMod 4087873) ^ 2043936 = ((4087872 : ℕ) : ZMod 4087873) := by
      simpa using proof0
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem prime_14438401 : Nat.Prime 14438401 := by
  refine lucas_primality 14438401 (21 : ZMod 14438401) ?_ (fun q hq hd => ?_)
  · have proof0 := zmod_pow_chunk (p := 14438401) (a := 21)
      (e1 := 0) (e2 := 3609600) (r1 := 1) (r2 := 9245088)
      [true, true, false, true, true, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 14438401) (a := 21)
      (e1 := 3609600) (e2 := 14438400) (r1 := 9245088) (r2 := 1)
      [false, false] proof0 (by decide +kernel) (by decide +kernel)
    simpa using proof1
  · have hfac : 14438401 - 1 = 2^12 * 3 * 5^2 * 47 := by norm_num
    rw [hfac] at hd
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (14438401 - 1) / 47 = 307200 by norm_num]
      have proof0 := zmod_pow_chunk (p := 14438401) (a := 21)
        (e1 := 0) (e2 := 307200) (r1 := 1) (r2 := 12406879)
        [true, false, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (21 : ZMod 14438401) ^ 307200 = ((12406879 : ℕ) : ZMod 14438401) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hlast)
      subst q
      rw [show (14438401 - 1) / 5 = 2887680 by norm_num]
      have proof0 := zmod_pow_chunk (p := 14438401) (a := 21)
        (e1 := 0) (e2 := 2887680) (r1 := 1) (r2 := 12033929)
        [true, false, true, true, false, false, false, false, false, true, false, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have hpow : (21 : ZMod 14438401) ^ 2887680 = ((12033929 : ℕ) : ZMod 14438401) := by
        simpa using proof0
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    rcases hq.dvd_mul.mp hd with hd | hlast
    swap
    · have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hlast
      subst q
      rw [show (14438401 - 1) / 3 = 4812800 by norm_num]
      have proof0 := zmod_pow_chunk (p := 14438401) (a := 21)
        (e1 := 0) (e2 := 2406400) (r1 := 1) (r2 := 278787)
        [true, false, false, true, false, false, true, false, true, true, true, false, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
      have proof1 := zmod_pow_chunk (p := 14438401) (a := 21)
        (e1 := 2406400) (e2 := 4812800) (r1 := 278787) (r2 := 278786)
        [false] proof0 (by decide +kernel) (by decide +kernel)
      have hpow : (21 : ZMod 14438401) ^ 4812800 = ((278786 : ℕ) : ZMod 14438401) := by
        simpa using proof1
      rw [hpow]
      exact zmod_ne_one (by decide +kernel)
    have heq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd)
    subst q
    rw [show (14438401 - 1) / 2 = 7219200 by norm_num]
    have proof0 := zmod_pow_chunk (p := 14438401) (a := 21)
      (e1 := 0) (e2 := 3609600) (r1 := 1) (r2 := 9245088)
      [true, true, false, true, true, true, false, false, false, true, false, true, false, false, false, false, false, false, false, false, false, false] (by simp) (by decide +kernel) (by decide +kernel)
    have proof1 := zmod_pow_chunk (p := 14438401) (a := 21)
      (e1 := 3609600) (e2 := 7219200) (r1 := 9245088) (r2 := 14438400)
      [false] proof0 (by decide +kernel) (by decide +kernel)
    have hpow : (21 : ZMod 14438401) ^ 7219200 = ((14438400 : ℕ) : ZMod 14438401) := by
      simpa using proof1
    rw [hpow]
    exact zmod_ne_one (by decide +kernel)

private theorem support_at_18800 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) (hmin : ∀ z ∈ S, 128 ≤ z)
    (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hdom : ∀ q ∈ S, S.card + 3 ≤ q)
    (hcap : (∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097)
    (hF : 65537 ∈ S) (hc : padicValNat 2 n % 37600 = 18800) : 7 ≤ S.card := by
  have h150401 := force_repeat (q := 150401) (p := 3) hn hS hmin h2 h5 hall
    (by norm_num) (by decide)
    (lift_odd_dvd (d := 18800) hc (dvd_pow_add_one_bits (p := 150401) (b := 2) (a := 18800) (by decide)
        [true, false, false, true, false, false, true, false, true, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    (by norm_num) (by decide) (by decide)
  have h376001 := force_repeat (q := 376001) (p := 3) hn hS hmin h2 h5 hall
    (by norm_num) (by decide)
    (lift_odd_dvd (d := 18800) hc (dvd_pow_add_one_bits (p := 376001) (b := 2) (a := 18800) (by decide)
        [true, false, false, true, false, false, true, false, true, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    (by norm_num) (by decide) (by decide)
  have h414721 := force_repeat (q := 414721) (p := 11) hn hS hmin h2 h5 hall
    (by norm_num) (by decide)
    (lift_odd_dvd (d := 18800) hc (dvd_pow_add_one_bits (p := 414721) (b := 2) (a := 18800) (by decide)
        [true, false, false, true, false, false, true, false, true, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    (by norm_num) (by decide) (by decide)
  have h691841 := force_repeat (q := 691841) (p := 3) hn hS hmin h2 h5 hall
    (by norm_num) (by decide)
    (lift_odd_dvd (d := 18800) hc (dvd_pow_add_one_bits (p := 691841) (b := 2) (a := 18800) (by decide)
        [true, false, false, true, false, false, true, false, true, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    (by norm_num) (by decide) (by decide)
  have h4087873 := force_repeat (q := 4087873) (p := 59) hn hS hmin h2 h5 hall
    prime_4087873 (by decide)
    (lift_odd_dvd (d := 18800) hc (dvd_pow_add_one_bits (p := 4087873) (b := 2) (a := 18800) (by decide)
        [true, false, false, true, false, false, true, false, true, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    (by norm_num) (by decide) (by decide)
  have h14438401 := force_repeat (q := 14438401) (p := 11) hn hS hmin h2 h5 hall
    prime_14438401 (by decide)
    (lift_odd_dvd (d := 18800) hc (dvd_pow_add_one_bits (p := 14438401) (b := 2) (a := 18800) (by decide)
        [true, false, false, true, false, false, true, false, true, true, true, false, false, false, false] (by decide +kernel) (by decide +kernel)))
    (by norm_num) (by decide) (by decide)
  have hsub : ({65537, 150401, 376001, 414721, 691841, 4087873, 14438401} : Finset ℕ) ⊆ S := by
    simp [Finset.insert_subset_iff, hF, h150401, h376001, h414721, h691841, h4087873, h14438401]
  exact (by decide : 7 ≤ ({65537, 150401, 376001, 414721, 691841, 4087873, 14438401} : Finset ℕ).card).trans (Finset.card_le_card hsub)

private theorem pow_case {e : ℕ} (he : 16 ∣ e) (h32 : e % 64 ≠ 32) (h64 : e % 128 ≠ 64) :
    e % 32 = 16 ∨ 128 ∣ e := by omega

private theorem two_components {S : Finset ℕ} (hF : 65537 ∈ S)
    (hthick : (2501 : ℚ) / 2500 < ∏ q ∈ S, (1 + 5 / (q : ℚ))) : 2 ≤ S.card := by
  by_contra! hlt
  have hc : S.card = 1 := by
    have hpos := Finset.card_pos.mpr (show S.Nonempty from ⟨_, hF⟩)
    omega
  have heq : ({65537} : Finset ℕ) = S :=
    Finset.eq_of_subset_of_card_le (by simpa) (by simp [hc])
  rw [← heq, Finset.prod_singleton] at hthick
  norm_num at hthick

def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → 1899 ≤ r → r % 32 = 1 →
    32 ∣ orderOf (2 : ZMod r) → ¬ 64 ∣ orderOf (2 : ZMod r) →
    ¬ 3 ∣ orderOf (2 : ZMod r) → ¬ 7 ∣ orderOf (2 : ZMod r) →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 80 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 →
      padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
      65537 ∈ S → 16 ∣ n.factorization 65537 →
      n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
      r ∉ ({19841, 85313, 217409, 233921} : Finset ℕ) →
      (∀ d ∈ [2480, 21328, 54352, 58480], padicValNat 2 n % (2 * d) ≠ d) → 2 ≤ S.card →
      (padicValNat 2 n % 37600 = 18800 → 7 ≤ S.card) →
      n.factorization 65537 % 32 = 16 → ¬ 3 ∣ n.factorization 65537 →
      ¬ 13 ∣ n.factorization 65537 → ¬ 29 ∣ n.factorization 65537 → ¬ 53 ∣ n.factorization 65537 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → 1899 ≤ r → r % 32 = 1 →
    32 ∣ orderOf (2 : ZMod r) → ¬ 64 ∣ orderOf (2 : ZMod r) →
    ¬ 3 ∣ orderOf (2 : ZMod r) → ¬ 7 ∣ orderOf (2 : ZMod r) →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
      ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
      (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
      4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
      (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
        ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
        (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
        ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
      16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
      (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
        q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
      223 ∣ n → 991 ∣ n → 1783 ∣ n → 80 ≤ padicValNat 2 n →
      2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) → S.card ≤ 20 → r ∈ S →
      r ∣ 2 ^ padicValNat 2 n + 1 →
      padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
      65537 ∈ S → 16 ∣ n.factorization 65537 →
      n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
      r ∉ ({19841, 85313, 217409, 233921} : Finset ℕ) →
      (∀ d ∈ [2480, 21328, 54352, 58480], padicValNat 2 n % (2 * d) ≠ d) → 2 ≤ S.card →
      (padicValNat 2 n % 37600 = 18800 → 7 ≤ S.card) →
      128 ∣ n.factorization 65537 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.H1 := by
  intro hOne hTwo r hrmax hrmin hrmod hrord hno64 hn3 hno7
  obtain ⟨A1, b1⟩ := hOne r hrmax hrmin hrmod hrord hno64 hn3 hno7
  obtain ⟨A2, b2⟩ := hTwo r hrmax hrmin hrmod hrord hno64 hn3 hno7
  refine ⟨max A1 A2, ?_⟩
  intro n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
    h223 h991 h1783 ha80 hthick hcard hrS hseed hmod hna3 hna7 hF hF16 hF32 hF64
  let a := padicValNat 2 n
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by
    rw [Nat.factorization_def n Nat.prime_two]
    exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 80) ha80))
  have hm := fun p hp => (hSmin p hp).1
  have hd := fun p hp => (hSmin p hp).2
  have hExc : ∀ d ∈ [2480, 21328, 54352, 58480], a % (2 * d) ≠ d := by
    intro d hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact no_residue_2480 hn hS hm h2 h5 hsmall hd hcap hF
    · exact no_residue_21328 hn hS hm h2 h5 hsmall hd hcap hF
    · exact no_residue_54352 hn hS hm h2 h5 hsmall hd hcap hF
    · exact no_residue_58480 hn hS hm h2 h5 hsmall hd hcap hF
  have hRexc : r ∉ ({19841, 85313, 217409, 233921} : Finset ℕ) := by
    intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hExc 2480 (by decide) (residue_19841 hseed)
    · exact hExc 21328 (by decide) (residue_85313 hseed)
    · exact hExc 54352 (by decide) (residue_217409 hseed)
    · exact hExc 58480 (by decide) (residue_233921 hseed)
  have hcard2 := two_components hF hthick
  have hcard7 := support_at_18800 hn hS hm h2 h5 hsmall hd hcap hF
  rcases pow_case hF16 hF32 hF64 with hFv2 | hF128
  · have hFn : 65537 ∣ n :=
      dvd_trans (dvd_pow_self 65537 (by decide)) ((hS 65537).mp hF).2.2
    have hOdd3 : ¬ 3 ∣ n.factorization 65537 :=
      not_dvd_of_witness (k := 16) (d := 3) hn prime_65537 hFn
        ⟨4, rfl⟩ hFv2 (by decide) (q := 193) (by norm_num) (by decide)
        (by decide) (by decide) hsmall (dvd_pow_add_one_bits (p := 193) (b := 65537) (a := 48) (by decide)
        [true, true, false, false, false, false] (by decide +kernel) (by decide +kernel))
    have hOdd13 : ¬ 13 ∣ n.factorization 65537 :=
      not_dvd_of_witness (k := 16) (d := 13) hn prime_65537 hFn
        ⟨4, rfl⟩ hFv2 (by decide) (q := 1249) (by norm_num) (by decide)
        (by decide) (by decide) hsmall (dvd_pow_add_one_bits (p := 1249) (b := 65537) (a := 208) (by decide)
        [true, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel))
    have hOdd29 : ¬ 29 ∣ n.factorization 65537 :=
      not_dvd_of_witness (k := 16) (d := 29) hn prime_65537 hFn
        ⟨4, rfl⟩ hFv2 (by decide) (q := 929) (by norm_num) (by decide)
        (by decide) (by decide) hsmall (dvd_pow_add_one_bits (p := 929) (b := 65537) (a := 464) (by decide)
        [true, true, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel))
    have hOdd53 : ¬ 53 ∣ n.factorization 65537 :=
      not_dvd_of_witness (k := 16) (d := 53) hn prime_65537 hFn
        ⟨4, rfl⟩ hFv2 (by decide) (q := 1697) (by norm_num) (by decide)
        (by decide) (by decide) hsmall (dvd_pow_add_one_bits (p := 1697) (b := 65537) (a := 848) (by decide)
        [true, true, false, true, false, true, false, false, false, false] (by decide +kernel) (by decide +kernel))
    exact (b1 n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 ha80 hthick hcard hrS hseed hmod hna3 hna7 hF hF16 hF32 hF64
      hRexc hExc hcard2 hcard7 hFv2 hOdd3 hOdd13 hOdd29 hOdd53).trans (le_max_left ..)
  · exact (b2 n hn hnsq S hS hSmin hcap h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall
      h223 h991 h1783 ha80 hthick hcard hrS hseed hmod hna3 hna7 hF hF16 hF32 hF64
      hRexc hExc hcard2 hcard7 hF128).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1

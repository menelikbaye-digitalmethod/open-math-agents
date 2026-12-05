import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R2.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R2.H1.R1.H1
-- Credit: @AndreaCicca

/-!
Given an odd prime p ∈ S with w ∣ e_p and w ∣ p^(e_p/w mod (w-1)) + 1, we lift
the divisibility to w ∣ p^(e_p/w) + 1, deduce 2^(v_2(e_p)+1) ∣ w - 1, and
extract the odd cyclotomic quotient Q = (p^e_p + 1) / (w * (p^(e_p/w) + 1)) > 1
with w ∤ Q, Q ∣ n, and 2^(v_2(e_p)+1) * w ∣ q - 1 for every prime q ∣ Q.
We then split on whether Q shares a prime factor with S or is squarefree in n.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1_H1_R1

private theorem dvd_pow_add_one_of_mod {w p m : ℕ} (hw : w.Prime) (hc : w.Coprime p)
    (hd : w ∣ p ^ (m % (w - 1)) + 1) : w ∣ p ^ m + 1 := by
  have hphi : p ^ (w - 1) ≡ 1 [MOD w] := by
    simpa [Nat.totient_prime hw] using Nat.ModEq.pow_totient hc.symm
  have hmod : p ^ m ≡ p ^ (m % (w - 1)) [MOD w] := by
    conv_lhs => rw [← Nat.mod_add_div m (w - 1), pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (p ^ (m % (w - 1)))).mul (hphi.pow (m / (w - 1)))
  exact ((hmod.add_right 1).dvd_iff (dvd_refl w)).mpr hd

private theorem two_pow_succ_v2_dvd_sub_one {w p m : ℕ} (hw : w.Prime) (hw2 : w ≠ 2)
    (_hm : m ≠ 0) (hd : w ∣ p ^ m + 1) : 2 ^ (padicValNat 2 m + 1) ∣ w - 1 := by
  haveI : Fact w.Prime := ⟨hw⟩
  set r := padicValNat 2 m
  obtain ⟨u, hu⟩ := pow_padicValNat_dvd (p := 2) (n := m)
  let x : ZMod w := (p : ZMod w) ^ u
  have hxpow : x ^ (2 ^ r) = -1 := by
    have hs := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hs
    have hmul : (p : ZMod w) ^ m = x ^ (2 ^ r) := by
      dsimp [x]
      rw [← pow_mul, mul_comm, ← hu]
    rw [hmul] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hx2 : x ^ (2 ^ (r + 1)) = 1 := by
    rw [pow_succ, pow_mul, hxpow]
    norm_num
  have hxne1 : x ^ (2 ^ r) ≠ 1 := by
    rw [hxpow]
    intro hneg
    have h20 : (2 : ZMod w) = 0 := by linear_combination -hneg
    have hd2 : w ∣ 2 := (ZMod.natCast_eq_zero_iff 2 w).mp (by simpa using h20)
    exact hw2 ((Nat.prime_dvd_prime_iff_eq hw Nat.prime_two).mp hd2)
  have hne0 : x ≠ 0 := by
    intro h0
    have hz : (0 : ZMod w) = 1 := by
      rw [← hx2, h0, zero_pow (pow_ne_zero (r + 1) (by decide))]
    exact zero_ne_one hz
  have hdvd : orderOf x ∣ 2 ^ (r + 1) := orderOf_dvd_of_pow_eq_one hx2
  obtain ⟨j, hjle, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  have hj : j = r + 1 := by
    by_contra hjne
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (lt_of_le_of_ne hjle hjne)
    have hpowdvd : orderOf x ∣ 2 ^ r := hord ▸ Nat.pow_dvd_pow 2 hjr
    exact hxne1 (orderOf_dvd_iff_pow_eq_one.mp hpowdvd)
  rw [hj] at hord
  exact hord ▸ ZMod.orderOf_dvd_card_sub_one hne0

private theorem two_mul_lt_two_pow_pred {w : ℕ} (hw : 5 ≤ w) : 2 * w < 2 ^ (w - 1) := by
  induction w, hw using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.add_sub_cancel]
    have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
    omega

private theorem odd_quotient_props {w p m : ℕ} (hw : w.Prime) (hw2 : w ≠ 2) (hw5 : 5 ≤ w)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpw : p ≠ w) (hm : m ≠ 0) (hd : w ∣ p ^ m + 1) :
    let Q := (p ^ (w * m) + 1) / (w * (p ^ m + 1))
    w * (p ^ m + 1) * Q = p ^ (w * m) + 1 ∧ 1 < Q ∧ Odd Q ∧ ¬ w ∣ Q := by
  dsimp only
  have : Fact w.Prime := ⟨hw⟩
  set a := p ^ m
  have ha_odd : Odd a := (hp.odd_of_ne_two hp2).pow
  have hw_odd : Odd w := hw.odd_of_ne_two hw2
  have hwa : ¬ w ∣ a := by
    intro h
    exact hpw ((Nat.prime_dvd_prime_iff_eq hw hp).mp (hw.dvd_of_dvd_pow h)).symm
  have hadvd : a + 1 ∣ a ^ w + 1 := by
    simpa only [one_pow] using hw_odd.nat_add_dvd_pow_add_pow a 1
  set D := (a ^ w + 1) / (a + 1)
  have hDeq : (a + 1) * D = a ^ w + 1 := Nat.mul_div_cancel' hadvd
  have hD0 : D ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hDeq
    omega
  have hv_sum : padicValNat w (a ^ w + 1) = padicValNat w (a + 1) + padicValNat w w := by
    simpa only [one_pow] using padicValNat.pow_add_pow hw_odd hd hwa hw_odd
  rw [← hDeq, padicValNat.mul (by omega) hD0, padicValNat.self hw.one_lt] at hv_sum
  have hvD : padicValNat w D = 1 := by omega
  have hwD : w ∣ D := dvd_of_one_le_padicValNat (by omega : 1 ≤ padicValNat w D)
  have hnw2D : ¬ w ^ 2 ∣ D := by
    intro hsq
    have hle : 2 ≤ padicValNat w D := (padicValNat_dvd_iff_le hD0).mp hsq
    omega
  have hDz : (D : ℤ) = ∑ i ∈ Finset.range w, (-(a : ℤ)) ^ i := by
    have hg := geom_sum_mul (-(a : ℤ)) w
    have hneg : (-(a : ℤ)) ^ w = -(a : ℤ) ^ w := hw_odd.neg_pow (a : ℤ)
    rw [hneg] at hg
    have hmulZ : ((a : ℤ) + 1) * (∑ i ∈ Finset.range w, (-(a : ℤ)) ^ i) = (a : ℤ) ^ w + 1 := by
      linarith
    have hDeqZ : ((a : ℤ) + 1) * (D : ℤ) = (a : ℤ) ^ w + 1 := by exact_mod_cast hDeq
    exact mul_left_cancel₀ (by positivity : (a : ℤ) + 1 ≠ 0) (hDeqZ.trans hmulZ.symm)
  have hDodd : Odd D := by
    have hmod := congrArg (Int.cast (R := ZMod 2)) hDz
    have ha2 : (a : ZMod 2) = 1 := by
      have ha1 : a % 2 = 1 := Nat.odd_iff.mp ha_odd
      exact (ZMod.natCast_eq_natCast_iff a 1 2).mpr (by rw [Nat.ModEq]; omega)
    have hw1 : (w : ZMod 2) = 1 := by
      have hwmod : w % 2 = 1 := Nat.odd_iff.mp hw_odd
      exact (ZMod.natCast_eq_natCast_iff w 1 2).mpr (by rw [Nat.ModEq]; omega)
    have hsum2 : ((∑ i ∈ Finset.range w, (-(a : ℤ)) ^ i : ℤ) : ZMod 2) = 1 := by
      push_cast
      have ha_neg : -(a : ZMod 2) = 1 := by
        rw [ha2]
        decide
      simp [ha_neg, hw1]
    have hD2 : (D : ZMod 2) = 1 := by
      simpa [hsum2] using hmod
    by_contra hne
    have hev : Even D := Nat.not_odd_iff_even.mp hne
    have h2D : 2 ∣ D := even_iff_two_dvd.mp hev
    have h0 : (D : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff D 2).mpr h2D
    rw [h0] at hD2
    exact zero_ne_one hD2
  set Q' := D / w
  have hwQ' : w * Q' = D := Nat.mul_div_cancel' hwD
  have hQ'eq : w * (a + 1) * Q' = p ^ (w * m) + 1 := by
    calc
      w * (a + 1) * Q' = (a + 1) * (w * Q') := by ring
      _ = (a + 1) * D := by rw [hwQ']
      _ = a ^ w + 1 := hDeq
      _ = p ^ (w * m) + 1 := by dsimp [a]; rw [← pow_mul, mul_comm]
  have hQQ' : (p ^ (w * m) + 1) / (w * (a + 1)) = Q' := by
    rw [← hQ'eq]
    exact Nat.mul_div_cancel_left Q' (by positivity)
  rw [hQQ']
  have hQ'odd : Odd Q' := (Nat.odd_mul.mp (hwQ' ▸ hDodd)).2
  have hnwQ' : ¬ w ∣ Q' := by
    intro h
    apply hnw2D
    rw [← hwQ', sq]
    exact mul_dvd_mul_left w h
  have hQ'gt1 : 1 < Q' := by
    have ha2 : 2 ≤ a := by
      have hp2ge : 2 ≤ p := hp.two_le
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      calc
        2 = 2 ^ 1 := by decide
        _ ≤ p ^ 1 := Nat.pow_le_pow_left hp2ge 1
        _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm1
    have hlt2w : 2 * w < a ^ (w - 1) :=
      (two_mul_lt_two_pow_pred hw5).trans_le (Nat.pow_le_pow_left ha2 (w - 1))
    have hmul_lt : a * (2 * w) < a ^ w := by
      have haw : a * a ^ (w - 1) = a ^ w := by
        conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ w), pow_succ']
      exact haw ▸ Nat.mul_lt_mul_of_pos_left hlt2w (by positivity)
    have hle_lhs : w * (a + 1) ≤ a * (2 * w) := by
      have h1 : w ≤ w * a := Nat.le_mul_of_pos_right w (by positivity)
      nlinarith
    have hlt_prod : w * (a + 1) < w * (a + 1) * Q' := by
      calc
        w * (a + 1) ≤ a * (2 * w) := hle_lhs
        _ < a ^ w := hmul_lt
        _ < a ^ w + 1 := Nat.lt_succ_self _
        _ = p ^ (w * m) + 1 := by dsimp [a]; rw [← pow_mul, mul_comm]
        _ = w * (a + 1) * Q' := hQ'eq.symm
    nlinarith
  exact ⟨hQ'eq, hQ'gt1, hQ'odd, hnwQ'⟩

private theorem quotient_prime_order {w p m Q q : ℕ} (hw : w.Prime) (hw2 : w ≠ 2)
    (hp : p.Prime) (hpw : p ≠ w) (hm : m ≠ 0)
    (hQeq : w * (p ^ m + 1) * Q = p ^ (w * m) + 1) (hQ_odd : Odd Q) (hQ_nw : ¬ w ∣ Q)
    (hq : q.Prime) (hqQ : q ∣ Q) :
    q ≠ 2 ∧ q ≠ w ∧ q ≠ p ∧ ¬ q ∣ p ^ m + 1 ∧ 2 ^ (padicValNat 2 (w * m) + 1) * w ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ0 : Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hQeq
    omega
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr hQ_odd (even_iff_two_dvd.mpr hqQ)
  have hqw : q ≠ w := by
    rintro rfl
    exact hQ_nw hqQ
  have hqp_div : q ∣ p ^ (w * m) + 1 := hQeq ▸ dvd_mul_of_dvd_right hqQ _
  have hqp : q ≠ p := by
    rintro rfl
    have hwm0 : w * m ≠ 0 := mul_ne_zero hw.ne_zero hm
    have hpd : q ∣ q ^ (w * m) := dvd_pow_self q hwm0
    exact hq.not_dvd_one ((Nat.dvd_add_iff_right hpd).mpr hqp_div)
  have hnq : ¬ q ∣ p ^ m + 1 := by
    intro hdqm
    have hqpm : ¬ q ∣ p ^ m := fun h => hq.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hdqm)
    have hv := padicValNat.pow_add_pow (hq.odd_of_ne_two hq2) hdqm hqpm (hw.odd_of_ne_two hw2)
    have hpoweq : (p ^ m) ^ w + 1 ^ w = (p ^ m + 1) * (w * Q) := by
      rw [one_pow, ← pow_mul, mul_comm m w, ← hQeq]
      ring
    rw [hpoweq, padicValNat.mul (by positivity) (mul_ne_zero hw.ne_zero hQ0),
      padicValNat.mul hw.ne_zero hQ0] at hv
    have hvQ_pos : 1 ≤ padicValNat q Q := by
      rw [← Nat.factorization_def Q hq]
      exact hq.factorization_pos_of_dvd hQ0 hqQ
    omega
  have hwv2 : padicValNat 2 (w * m) = padicValNat 2 m := by
    rw [padicValNat.mul hw.ne_zero hm]
    have hv2w : padicValNat 2 w = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      intro h2w
      exact hw2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hw).mp h2w).symm
    omega
  have hord : 2 ^ (padicValNat 2 (w * m) + 1) * w ∣ q - 1 := by
    rw [hwv2]
    set r := padicValNat 2 m
    obtain ⟨u, hu⟩ := pow_padicValNat_dvd (p := 2) (n := m)
    let x : ZMod q := (p : ZMod q) ^ u
    have hpow_neg1 : (p : ZMod q) ^ (w * m) = -1 := by
      have hs := (ZMod.natCast_eq_zero_iff _ _).mpr hqp_div
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hs
      exact eq_neg_of_add_eq_zero_left hs
    have hxwm : x ^ (2 ^ r * w) = -1 := by
      dsimp [x]
      rw [← pow_mul, mul_comm u _, mul_assoc, mul_comm w _, ← mul_assoc, ← hu, mul_comm]
      exact hpow_neg1
    have hx_one : x ^ (2 ^ (r + 1) * w) = 1 := by
      have hsplit : 2 ^ (r + 1) * w = 2 ^ r * w * 2 := by rw [pow_succ]; ring
      rw [hsplit, pow_mul, hxwm]
      norm_num
    have hx_ne1 : x ^ (2 ^ r * w) ≠ 1 := by
      rw [hxwm]
      intro hneg
      have h20 : (2 : ZMod q) = 0 := by linear_combination -hneg
      have hq2' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h20)
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2')
    have hx0 : x ≠ 0 := by
      intro h0
      have hz : (0 : ZMod q) = 1 := by
        rw [← hx_one, h0, zero_pow (mul_ne_zero (pow_ne_zero (r + 1) (by decide)) hw.ne_zero)]
      exact zero_ne_one hz
    have hdvd_ord : orderOf x ∣ 2 ^ (r + 1) * w := orderOf_dvd_of_pow_eq_one hx_one
    have hwdvd : w ∣ orderOf x := by
      by_contra hnw_ord
      have hcop : w.Coprime (orderOf x) := hw.coprime_iff_not_dvd.mpr hnw_ord
      have hord_pow : orderOf x ∣ 2 ^ (r + 1) := hcop.symm.dvd_of_dvd_mul_right hdvd_ord
      have hx2r1 : x ^ (2 ^ (r + 1)) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_pow
      have hsq : ((p : ZMod q) ^ m) ^ 2 = 1 := by
        have hpm : (p : ZMod q) ^ m = x ^ (2 ^ r) := by
          dsimp [x]
          rw [← pow_mul, mul_comm, ← hu]
        rw [hpm, ← pow_mul, ← pow_succ]
        exact hx2r1
      rcases sq_eq_one_iff.mp hsq with hm1 | hmneg
      · have hwm1 : (p : ZMod q) ^ (w * m) = 1 := by
          rw [mul_comm, pow_mul, hm1, one_pow]
        rw [hpow_neg1] at hwm1
        have h20 : (2 : ZMod q) = 0 := by linear_combination -hwm1
        have hq2' : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h20)
        exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2')
      · apply hnq
        apply (ZMod.natCast_eq_zero_iff (p ^ m + 1) q).mp
        rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one, hmneg]
        ring
    obtain ⟨k, hk_eq⟩ := hwdvd
    have hk_dvd : k ∣ 2 ^ (r + 1) := by
      rw [hk_eq, mul_comm (2 ^ (r + 1)) w] at hdvd_ord
      exact Nat.dvd_of_mul_dvd_mul_left hw.pos hdvd_ord
    obtain ⟨j, hjle, hkj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk_dvd
    have hj : j = r + 1 := by
      by_contra hjne
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (lt_of_le_of_ne hjle hjne)
      have hord_dvd_r : orderOf x ∣ 2 ^ r * w := by
        rw [hk_eq, hkj, mul_comm (2 ^ r) w]
        exact mul_dvd_mul_left w (Nat.pow_dvd_pow 2 hjr)
      exact hx_ne1 (orderOf_dvd_iff_pow_eq_one.mp hord_dvd_r)
    have hord_exact : orderOf x = 2 ^ (r + 1) * w := by rw [hk_eq, hkj, hj, mul_comm]
    exact hord_exact ▸ ZMod.orderOf_dvd_card_sub_one hx0
  exact ⟨hq2, hqw, hqp, hnq, hord⟩

private theorem simple_quotient_successors {n p Q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : 2 ∣ n) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hQ : Q ∣ n)
    (hQ_odd : Odd Q) (hQp : ¬ p ∣ Q) (hQ_simp : ∀ q ∈ Q.primeFactors, n.factorization q = 1) :
    (2 ^ padicValNat 2 n + 1) * (p ^ n.factorization p + 1) * (∏ q ∈ Q.primeFactors, (q + 1)) ∣ 2 * n := by
  classical
  let f := fun r => 1 + r ^ n.factorization r
  have hQsub : Q.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hQ hn.2.ne'
  have hsub : insert 2 (insert p Q.primeFactors) ⊆ n.primeFactors := by
    refine Finset.insert_subset (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn.2.ne'⟩) ?_
    exact Finset.insert_subset hp hQsub
  have hbig := Finset.prod_dvd_prod_of_subset _ _ f hsub
  have h2notP : 2 ∉ Q.primeFactors := by
    intro hmem
    have h2Q := Nat.dvd_of_mem_primeFactors hmem
    exact Nat.not_even_iff_odd.mpr hQ_odd (even_iff_two_dvd.mpr h2Q)
  have h2not : 2 ∉ insert p Q.primeFactors := by
    simp [hp2.symm, h2notP]
  have hpnot : p ∉ Q.primeFactors := fun hmem => hQp (Nat.dvd_of_mem_primeFactors hmem)
  rw [Finset.prod_insert h2not, Finset.prod_insert hpnot] at hbig
  have hprod : ∏ q ∈ Q.primeFactors, (q + 1) = ∏ q ∈ Q.primeFactors, f q := by
    refine Finset.prod_congr rfl (fun q hq => ?_)
    simp [f, hQ_simp q hq, add_comm]
  have hf2 : f 2 = 2 ^ padicValNat 2 n + 1 := by
    simp [f, Nat.factorization_def n Nat.prime_two, add_comm]
  have hfp : f p = p ^ n.factorization p + 1 := by
    simp [f, add_comm]
  rw [hf2, hfp, ← hprod, ← mul_assoc] at hbig
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
  exact hbig

def H1 : Prop := ∀ w : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    ∀ k t z : ℕ, 20 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →
    z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →
    w ∈ S → w ≤ 1100219 → ¬ w ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ p ∈ S, p ≠ w ∧ w ∣ n.factorization p ∧
      w ∣ p ^ (n.factorization p / w % (w - 1)) + 1 ∧
      2 ^ (padicValNat 2 (n.factorization p) + 1) ∣ w - 1 ∧
      ∃ q ∈ S, q ≠ w ∧ q ≠ p ∧
        q ∣ (p ^ n.factorization p + 1) / (w * (p ^ (n.factorization p / w) + 1)) ∧
        ¬ q ∣ p ^ (n.factorization p / w) + 1 ∧
        2 ^ (padicValNat 2 (n.factorization p) + 1) * w ∣ q - 1) → k ≤ L

def H2 : Prop := ∀ w : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    1024 ∣ padicValNat 2 n →
    ∀ k t z : ℕ, 20 ≤ k → Odd t → padicValNat 2 n = 2 ^ k * t → z ∈ S →
    z % 3 = 2 → z ∣ Nat.fermatNumber k → 2 ^ (k + 2) ∣ z - 1 →
    w ∈ S → w ≤ 1100219 → ¬ w ∣ 2 ^ padicValNat 2 n + 1 →
    (∃ p ∈ S, p ≠ w ∧ w ∣ n.factorization p ∧
      w ∣ p ^ (n.factorization p / w % (w - 1)) + 1 ∧
      2 ^ (padicValNat 2 (n.factorization p) + 1) ∣ w - 1 ∧
      let Q := (p ^ n.factorization p + 1) / (w * (p ^ (n.factorization p / w) + 1))
      1 < Q ∧ Odd Q ∧ Squarefree Q ∧ Q ∣ n ∧
      (∀ q ∈ Q.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
        ¬ q ∣ p ^ (n.factorization p / w) + 1 ∧
        2 ^ (padicValNat 2 (n.factorization p) + 1) * w ∣ q - 1) ∧
      (2 ^ padicValNat 2 n + 1) * (p ^ n.factorization p + 1) *
        (∏ q ∈ Q.primeFactors, (q + 1)) ∣ 2 * n) → k ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1.H1 := by
  classical
  intro h1 h2 w
  obtain ⟨L₁, b₁⟩ := h1 w
  obtain ⟨L₂, b₂⟩ := h2 w
  refine ⟨max L₁ L₂, ?_⟩
  intro n hn hns S hs hfloor hadm h4 h3n h5 h7 h19 hres h16 h64 h31 hsmall
    h223 h607 h48 hthick hc2 hc44 hge hex h1024 k t z hk ht ha hz hz3 hzf hzd hwm hwle hnon hsup
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hw, hw2, _⟩ := (hs w).mp hwm
  have hw5 : 5 ≤ w := le_trans (by decide : 5 ≤ 2626) (hge w hwm)
  obtain ⟨p, hpS, hpw, hwe, hwd⟩ := hsup
  obtain ⟨hp, hp2, hpsq⟩ := (hs p).mp hpS
  have hpdvd : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpsq
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn.2.ne'⟩
  have hpe2 : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp hpsq
  set m := n.factorization p / w
  have hwm_eq : w * m = n.factorization p := Nat.mul_div_cancel' hwe
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hwm_eq
    rw [← hwm_eq] at hpe2
    exact absurd hpe2 (by decide)
  have hvcop : w.Coprime p :=
    hw.coprime_iff_not_dvd.mpr (fun hd => hpw ((Nat.prime_dvd_prime_iff_eq hw hp).mp hd).symm)
  have hd_pm : w ∣ p ^ m + 1 := dvd_pow_add_one_of_mod hw hvcop hwd
  have hv2w0 : padicValNat 2 w = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro h2w
    exact hw2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hw).mp h2w).symm
  have hv2_eq : padicValNat 2 (n.factorization p) = padicValNat 2 m := by
    rw [← hwm_eq, padicValNat.mul hw.ne_zero hm0, hv2w0, zero_add]
  have h2sub : 2 ^ (padicValNat 2 (n.factorization p) + 1) ∣ w - 1 := by
    rw [hv2_eq]
    exact two_pow_succ_v2_dvd_sub_one hw hw2 hm0 hd_pm
  obtain ⟨hQeq, hQ1, hQ_odd, hQ_nw⟩ := odd_quotient_props hw hw2 hw5 hp hp2 hpw hm0 hd_pm
  set Q := (p ^ (w * m) + 1) / (w * (p ^ m + 1))
  have hQ_def : Q = (p ^ n.factorization p + 1) / (w * (p ^ (n.factorization p / w) + 1)) := by
    dsimp [Q]
    rw [hwm_eq]
  have hQ0 : Q ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one hQ1)
  have hQ_2n : Q ∣ 2 * n := by
    have hdiv_pow : Q ∣ p ^ n.factorization p + 1 := by
      rw [← hwm_eq]
      exact hQeq ▸ dvd_mul_left Q (w * (p ^ m + 1))
    have hpow_2n : 1 + p ^ n.factorization p ∣ 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
      exact Finset.dvd_prod_of_mem _ hp_mem
    rw [add_comm 1 _] at hpow_2n
    exact hdiv_pow.trans hpow_2n
  have hQ_cop2 : Q.Coprime 2 :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (fun h2Q => Nat.not_even_iff_odd.mpr hQ_odd (even_iff_two_dvd.mpr h2Q)) |>.symm
  have hQn : Q ∣ n := hQ_cop2.dvd_of_dvd_mul_left hQ_2n
  by_cases hrep : ∃ q ∈ Q.primeFactors, q ∈ S
  · obtain ⟨q, hq_mem, hqS⟩ := hrep
    have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqQ : q ∣ Q := Nat.dvd_of_mem_primeFactors hq_mem
    obtain ⟨_, hqw, hqp, hnq, hord⟩ :=
      quotient_prime_order hw hw2 hp hpw hm0 hQeq hQ_odd hQ_nw hq hqQ
    rw [hwm_eq] at hord
    rw [hQ_def] at hqQ
    exact (b₁ n hn hns S hs hfloor hadm h4 h3n h5 h7 h19 hres h16 h64 h31 hsmall
      h223 h607 h48 hthick hc2 hc44 hge hex h1024 k t z hk ht ha hz hz3 hzf hzd hwm hwle hnon
      ⟨p, hpS, hpw, hwe, hwd, h2sub, q, hqS, hqw, hqp, hqQ, hnq, hord⟩).trans (le_max_left _ _)
  · have hQ_facts : ∀ q ∈ Q.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
        ¬ q ∣ p ^ (n.factorization p / w) + 1 ∧
        2 ^ (padicValNat 2 (n.factorization p) + 1) * w ∣ q - 1 := by
      intro q hq_mem
      have hqnS : q ∉ S := fun hqS => hrep ⟨q, hq_mem, hqS⟩
      have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hqQ : q ∣ Q := Nat.dvd_of_mem_primeFactors hq_mem
      have hq2 : q ≠ 2 := by
        rintro rfl
        exact Nat.not_even_iff_odd.mpr hQ_odd (even_iff_two_dvd.mpr hqQ)
      have hqn : q ∣ n := hqQ.trans hQn
      have hqnsq : ¬ q ^ 2 ∣ n := fun hsq => hqnS ((hs q).mpr ⟨hq, hq2, hsq⟩)
      have hqn_pos : 1 ≤ n.factorization q := hq.factorization_pos_of_dvd hn.2.ne' hqn
      have hqn_lt2 : ¬ 2 ≤ n.factorization q := fun hge2 =>
        hqnsq ((hq.pow_dvd_iff_le_factorization hn.2.ne').mpr hge2)
      have hq_exp : n.factorization q = 1 :=
        Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hqn_lt2)) hqn_pos
      obtain ⟨_, _, _, hnq, hord⟩ :=
        quotient_prime_order hw hw2 hp hpw hm0 hQeq hQ_odd hQ_nw hq hqQ
      rw [hwm_eq] at hord
      exact ⟨hqnS, hq_exp, hnq, hord⟩
    have hQ_sf : Squarefree Q := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro q hq hqsq
      have hqsq' : q ^ 2 ∣ Q := by rw [sq]; exact hqsq
      have hqQ : q ∣ Q := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hqsq'
      have hq_mem : q ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqQ, hQ0⟩
      have hq_exp : n.factorization q = 1 := (hQ_facts q hq_mem).2.1
      have hqnsq : ¬ q ^ 2 ∣ Q := by
        intro hsq
        have hsqn : q ^ 2 ∣ n := hsq.trans hQn
        have hge2 : 2 ≤ n.factorization q := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp hsqn
        rw [hq_exp] at hge2
        exact absurd hge2 (by decide)
      exact hqnsq hqsq'
    have hQp : ¬ p ∣ Q := by
      intro hpQ
      have hdiv_pow : p ∣ p ^ (w * m) + 1 := hQeq ▸ dvd_mul_of_dvd_right hpQ _
      have hwm0 : w * m ≠ 0 := mul_ne_zero hw.ne_zero hm0
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self p hwm0)).mpr hdiv_pow)
    have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans h48)
    have hQ_simp : ∀ q ∈ Q.primeFactors, n.factorization q = 1 := fun q hq => (hQ_facts q hq).2.1
    have hsucc := simple_quotient_successors hn h2 hp_mem hp2 hQn hQ_odd hQp hQ_simp
    refine (b₂ n hn hns S hs hfloor hadm h4 h3n h5 h7 h19 hres h16 h64 h31 hsmall
      h223 h607 h48 hthick hc2 hc44 hge hex h1024 k t z hk ht ha hz hz3 hzf hzd hwm hwle hnon
      ⟨p, hpS, hpw, hwe, hwd, h2sub, ?_⟩).trans (le_max_right _ _)
    rw [← hQ_def]
    exact ⟨hQ1, hQ_odd, hQ_sf, hQn, hQ_facts, hsucc⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1_H1_R1

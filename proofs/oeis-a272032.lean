import OMAStatements.S_oeis_a272032
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

namespace OMA.P_oeis_a272032

open OMA.S_oeis_a272032

private lemma not_prime_pow_pred {g n : ℕ} (hn : 3 ≤ n) : ¬ (g ^ (n - 1)).Prime := by
  intro hp
  rcases eq_or_ne g 0 with rfl | hg0
  · rw [zero_pow (by omega)] at hp
    exact Nat.not_prime_zero hp
  rcases eq_or_ne g 1 with rfl | hg1
  · rw [one_pow] at hp
    exact Nat.not_prime_one hp
  have hfac : g ^ (n - 1) = g * g ^ (n - 2) := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, pow_succ, mul_comm]
  rw [hfac] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h1⟩ | ⟨h1, _⟩
  · have hge : 2 ≤ g ^ (n - 2) := by
      calc 2 ≤ g := by omega
        _ = g ^ 1 := (pow_one g).symm
        _ ≤ g ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · omega

private lemma prevComp_lt {n : ℕ} (hn : 1 ≤ n) : prevComp n < n := by
  unfold prevComp
  omega

private lemma nextComp_lt {n : ℕ} (hn : 1 ≤ n) : nextComp n < n := by
  unfold nextComp
  obtain ⟨p, hp_prime, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hmem : p ∈ {p : ℕ | n < p ∧ p.Prime} := ⟨hlt, hp_prime⟩
  have hinf : sInf {p : ℕ | n < p ∧ p.Prime} ≤ p := Nat.sInf_le hmem
  omega

private lemma two_mul_le_two_pow {n : ℕ} (hn : 3 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

private lemma prime_of_add_pow_div_prime {q r n : ℕ} (hn : 1 ≤ n) (hqr : 0 < q + r)
    (hbound : q + r < 2 * n)
    (hdvd : (q + r) ∣ (q ^ n + r ^ n)) (hp : ((q ^ n + r ^ n) / (q + r)).Prime) :
    n.Prime := by
  have hn1 : n ≠ 1 := by
    rintro rfl
    simp only [pow_one, Nat.div_self hqr] at hp
    exact Nat.not_prime_one hp
  by_cases hn_eq2 : n = 2
  · rw [hn_eq2]; decide
  have hn3 : 3 ≤ n := by omega
  rcases eq_or_ne q 0 with rfl | hq0
  · simp only [zero_add, zero_pow (by omega : n ≠ 0)] at hdvd hp
    have hr0 : 0 < r := by omega
    have hdiv : r ^ n / r = r ^ (n - 1) := by
      have h1 : r ^ n = r * r ^ (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        calc r ^ n = r ^ ((n - 1) + 1) := congrArg (r ^ ·) this
          _ = r ^ (n - 1) * r := pow_succ r (n - 1)
          _ = r * r ^ (n - 1) := mul_comm _ _
      rw [h1, Nat.mul_div_right _ hr0]
    rw [hdiv] at hp
    exact absurd hp (not_prime_pow_pred hn3)
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [add_zero, zero_pow (by omega : n ≠ 0)] at hdvd hp
    have hq_pos : 0 < q := by omega
    have hdiv : q ^ n / q = q ^ (n - 1) := by
      have h1 : q ^ n = q * q ^ (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        calc q ^ n = q ^ ((n - 1) + 1) := congrArg (q ^ ·) this
          _ = q ^ (n - 1) * q := pow_succ q (n - 1)
          _ = q * q ^ (n - 1) := mul_comm _ _
      rw [h1, Nat.mul_div_right _ hq_pos]
    rw [hdiv] at hp
    exact absurd hp (not_prime_pow_pred hn3)
  rcases eq_or_ne q r with rfl | hne_qr
  · have hdiv : (q ^ n + q ^ n) / (q + q) = q ^ (n - 1) := by
      have h1 : q ^ n + q ^ n = (q + q) * q ^ (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        have h2 : q ^ n = q * q ^ (n - 1) := by
          calc q ^ n = q ^ ((n - 1) + 1) := congrArg (q ^ ·) this
            _ = q ^ (n - 1) * q := pow_succ q (n - 1)
            _ = q * q ^ (n - 1) := mul_comm _ _
        linarith
      rw [h1, Nat.mul_div_right _ hqr]
    rw [hdiv] at hp
    exact absurd hp (not_prime_pow_pred hn3)
  -- Show n must be odd
  have hn_odd : Odd n := by
    by_contra hnot_odd
    rw [Nat.not_odd_iff_even] at hnot_odd
    rcases hnot_odd with ⟨m, hm⟩
    have hn_even : n = 2 * m := by omega
    have hn4 : 4 ≤ n := by omega
    set g := Nat.gcd q r
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r (by omega)
    set a := q / g
    set b := r / g
    have hq_eq : q = g * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)).symm
    have hr_eq : r = g * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)).symm
    have hcop_ab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun ha0 => by
      rw [ha0, mul_zero] at hq_eq; exact hq0 hq_eq
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun hb0 => by
      rw [hb0, mul_zero] at hr_eq; exact hr0 hr_eq
    have hab_ne : a ≠ b := by
      intro h; apply hne_qr; rw [hq_eq, hr_eq, h]
    have hab_ge3 : 3 ≤ a + b := by omega
    -- Let d = gcd(a + b, a^n + b^n). Since n is even, d ∣ 2.
    set d := Nat.gcd (a + b) (a ^ n + b ^ n)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
    have hd_dvd_2 : d ∣ 2 := by
      have hd1 : d ∣ a + b := Nat.gcd_dvd_left _ _
      have hd2 : d ∣ a ^ n + b ^ n := Nat.gcd_dvd_right _ _
      have hd_2bn : d ∣ 2 * b ^ n := by
        rw [← ZMod.natCast_eq_zero_iff] at hd1 hd2 ⊢
        push_cast at hd1 hd2 ⊢
        have ha_neg : (a : ZMod d) = -(b : ZMod d) := eq_neg_of_add_eq_zero_left hd1
        rw [ha_neg, hn_even, pow_mul, neg_sq, ← pow_mul, ← hn_even] at hd2
        linear_combination hd2
      have hcop_db : Nat.Coprime d b := by
        have h1 : Nat.Coprime (a + b) b := by
          rw [Nat.coprime_comm, Nat.coprime_add_self_right, Nat.coprime_comm]; exact hcop_ab
        exact h1.coprime_dvd_left hd1
      exact (hcop_db.pow_right n).dvd_of_dvd_mul_right hd_2bn
    have hd_le2 : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd_dvd_2
    set p := (q ^ n + r ^ n) / (q + r)
    have hp_mul : (q + r) * p = q ^ n + r ^ n := Nat.mul_div_cancel' hdvd
    have hqr_fac : q + r = g * (a + b) := by rw [hq_eq, hr_eq]; ring
    have hqnrn_fac : q ^ n + r ^ n = g ^ n * (a ^ n + b ^ n) := by
      rw [hq_eq, hr_eq, mul_pow, mul_pow]; ring
    have hgn_eq : g ^ n = g * g ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      calc g ^ n = g ^ ((n - 1) + 1) := congrArg (g ^ ·) this
        _ = g ^ (n - 1) * g := pow_succ g (n - 1)
        _ = g * g ^ (n - 1) := mul_comm _ _
    have hrel : (a + b) * p = g ^ (n - 1) * (a ^ n + b ^ n) := by
      apply mul_left_cancel₀ (by omega : g ≠ 0)
      calc g * ((a + b) * p) = (g * (a + b)) * p := by ring
        _ = (q + r) * p := by rw [← hqr_fac]
        _ = q ^ n + r ^ n := hp_mul
        _ = g ^ n * (a ^ n + b ^ n) := hqnrn_fac
        _ = g * (g ^ (n - 1) * (a ^ n + b ^ n)) := by rw [hgn_eq]; ring
    set s := (a + b) / d
    set t := (a ^ n + b ^ n) / d
    have hs_eq : d * s = a + b := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have ht_eq : d * t = a ^ n + b ^ n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hcop_st : Nat.Coprime s t := Nat.coprime_div_gcd_div_gcd hd_pos
    have hst_rel : s * p = g ^ (n - 1) * t := by
      apply mul_left_cancel₀ (by omega : d ≠ 0)
      calc d * (s * p) = (d * s) * p := by ring
        _ = (a + b) * p := by rw [hs_eq]
        _ = g ^ (n - 1) * (a ^ n + b ^ n) := hrel
        _ = g ^ (n - 1) * (d * t) := by rw [ht_eq]
        _ = d * (g ^ (n - 1) * t) := by ring
    have hs_dvd_g : s ∣ g ^ (n - 1) := by
      have : s ∣ g ^ (n - 1) * t := ⟨p, hst_rel.symm⟩
      exact hcop_st.dvd_of_dvd_mul_right this
    set f1 := g ^ (n - 1) / s
    have hf1_eq : s * f1 = g ^ (n - 1) := Nat.mul_div_cancel' hs_dvd_g
    have hs_pos : 0 < s := Nat.pos_of_ne_zero fun hs0 => by
      rw [hs0, mul_zero] at hs_eq; omega
    have hp_eq_prod : p = f1 * t := by
      apply mul_left_cancel₀ (by omega : s ≠ 0)
      calc s * p = g ^ (n - 1) * t := hst_rel
        _ = (s * f1) * t := by rw [← hf1_eq]
        _ = s * (f1 * t) := by ring
    have ht_gt1 : 1 < t := by
      have hmax : 2 ≤ a ∨ 2 ≤ b := by omega
      have hbig : 16 ≤ a ^ n + b ^ n := by
        rcases hmax with ha2 | hb2
        · have : 16 ≤ a ^ n := by
            calc 16 = 2 ^ 4 := by norm_num
              _ ≤ a ^ 4 := Nat.pow_le_pow_left ha2 4
              _ ≤ a ^ n := Nat.pow_le_pow_right (by omega) hn4
          omega
        · have : 16 ≤ b ^ n := by
            calc 16 = 2 ^ 4 := by norm_num
              _ ≤ b ^ 4 := Nat.pow_le_pow_left hb2 4
              _ ≤ b ^ n := Nat.pow_le_pow_right (by omega) hn4
          omega
      nlinarith
    have hf1_eq1 : f1 = 1 := by
      have hp' : (f1 * t).Prime := hp_eq_prod ▸ hp
      rcases Nat.prime_mul_iff.mp hp' with ⟨_, ht1⟩ | ⟨_, hf1⟩
      · omega
      · exact hf1
    have hgn1_eq_s : g ^ (n - 1) = s := by rw [← hf1_eq, hf1_eq1, mul_one]
    have hg_ge2 : 2 ≤ g := by
      by_contra hlt
      have hg1 : g = 1 := by omega
      rw [hg1, one_pow] at hgn1_eq_s
      rw [← hgn1_eq_s, mul_one] at hs_eq
      omega
    have hgn_le : g ^ n ≤ q + r := by
      calc g ^ n = g * g ^ (n - 1) := hgn_eq
        _ = g * s := by rw [hgn1_eq_s]
        _ ≤ g * (d * s) := Nat.mul_le_mul_left g (by nlinarith)
        _ = g * (a + b) := by rw [hs_eq]
        _ = q + r := hqr_fac.symm
    have h2n_le : 2 ^ n ≤ g ^ n := Nat.pow_le_pow_left hg_ge2 n
    have h2n_ge : 2 * n ≤ 2 ^ n := two_mul_le_two_pow hn3
    omega
  -- Now n is odd and n >= 3. If n is composite, n = u * v with u >= 3, v >= 3 both odd.
  by_contra hnotp
  set u := n.minFac
  have hu_prime : u.Prime := Nat.minFac_prime (by omega)
  have hu_dvd : u ∣ n := Nat.minFac_dvd n
  set v := n / u
  have huv : u * v = n := Nat.mul_div_cancel' hu_dvd
  have hu_odd : Odd u := hn_odd.of_dvd_nat hu_dvd
  have hv_odd : Odd v := hn_odd.of_dvd_nat ⟨u, by rw [mul_comm]; exact huv.symm⟩
  have hu3 : 3 ≤ u := by
    have := hu_prime.two_le
    rcases hu_odd with ⟨k, hk⟩
    omega
  have hv1 : v ≠ 1 := by
    intro hv1
    rw [hv1, mul_one] at huv
    exact hnotp (huv ▸ hu_prime)
  have hv3 : 3 ≤ v := by
    rcases hv_odd with ⟨k, hk⟩
    omega
  have h1 : (q + r) ∣ (q ^ u + r ^ u) := hu_odd.nat_add_dvd_pow_add_pow q r
  have h2 : (q ^ u + r ^ u) ∣ (q ^ n + r ^ n) := by
    rw [← huv, pow_mul, pow_mul]
    exact hv_odd.nat_add_dvd_pow_add_pow (q ^ u) (r ^ u)
  set A := (q ^ u + r ^ u) / (q + r)
  set B := (q ^ n + r ^ n) / (q ^ u + r ^ u)
  have hqr_pos : 0 < q + r := by omega
  have hprod : (q ^ n + r ^ n) / (q + r) = A * B := by
    have hmul1 : (q + r) * A = q ^ u + r ^ u := Nat.mul_div_cancel' h1
    have hmul2 : (q ^ u + r ^ u) * B = q ^ n + r ^ n := Nat.mul_div_cancel' h2
    have hmul3 : (q + r) * (A * B) = q ^ n + r ^ n := by
      rw [← mul_assoc, hmul1, hmul2]
    rw [← hmul3, Nat.mul_div_right _ hqr_pos]
  have hmax2 : 2 ≤ q ∨ 2 ≤ r := by omega
  have hA_gt1 : 1 < A := by
    have hlt : q + r < q ^ u + r ^ u := by
      rcases hmax2 with hq2 | hr2
      · have hq_lt : q < q ^ u := by
          calc q = q ^ 1 := (pow_one q).symm
            _ < q ^ u := Nat.pow_lt_pow_right (by omega) (by omega)
        have hr_le : r ≤ r ^ u := Nat.le_self_pow (by omega) r
        omega
      · have hr_lt : r < r ^ u := by
          calc r = r ^ 1 := (pow_one r).symm
            _ < r ^ u := Nat.pow_lt_pow_right (by omega) (by omega)
        have hq_le : q ≤ q ^ u := Nat.le_self_pow (by omega) q
        omega
    have hmul1 : (q + r) * A = q ^ u + r ^ u := Nat.mul_div_cancel' h1
    by_contra hle
    have hA1 : A ≤ 1 := by omega
    have : (q + r) * A ≤ (q + r) * 1 := Nat.mul_le_mul_left (q + r) hA1
    omega
  have hB_gt1 : 1 < B := by
    have hlt : q ^ u + r ^ u < q ^ n + r ^ n := by
      have hun : u < n := by nlinarith
      rcases hmax2 with hq2 | hr2
      · have hq_lt : q ^ u < q ^ n := Nat.pow_lt_pow_right (by omega) hun
        have hr_le : r ^ u ≤ r ^ n := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · have hr_lt : r ^ u < r ^ n := Nat.pow_lt_pow_right (by omega) hun
        have hq_le : q ^ u ≤ q ^ n := Nat.pow_le_pow_right (by omega) (by omega)
        omega
    have hmul2 : (q ^ u + r ^ u) * B = q ^ n + r ^ n := Nat.mul_div_cancel' h2
    by_contra hle
    have hB1 : B ≤ 1 := by omega
    have : (q ^ u + r ^ u) * B ≤ (q ^ u + r ^ u) * 1 := Nat.mul_le_mul_left (q ^ u + r ^ u) hB1
    omega
  rw [hprod] at hp
  rcases Nat.prime_mul_iff.mp hp with ⟨_, hB1⟩ | ⟨_, hA1⟩ <;> omega

private theorem prove_main : type_of% @OMA.S_oeis_a272032.main := by
  intro n hn
  dsimp only
  intro hqr hdvd hp
  have hbound : prevComp n + nextComp n < 2 * n := by
    have h1 := prevComp_lt hn
    have h2 := nextComp_lt hn
    omega
  exact prime_of_add_pow_div_prime hn hqr hbound hdvd hp

end OMA.P_oeis_a272032

theorem OMA.solution : type_of% @OMA.S_oeis_a272032.main :=
  OMA.P_oeis_a272032.prove_main

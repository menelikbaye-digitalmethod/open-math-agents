import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2

-- Credit: @bioshazard
-- Reuses the Graham-style paths of the ancestor's node_pair_out and node_pair_in.
-- The admissibility cap and the explicit Fermat-prime term bound the leaf contribution.
-- Strengthened parent bounds give at most six or thirteen powerful odd primes.
-- The factor 44479210368001 of 2^80+1 forces one more powerful prime beyond the three fixed ones.

open scoped BigOperators

namespace Erdos1052.ForcedPrime

private theorem prime_dvd_pow_eq {q p n : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hd : q ∣ p ^ n) : q = p :=
  (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)

private theorem zmod_ne_one {p v : ℕ} (hv1 : 1 < v) (hvp : v < p) : (v : ZMod p) ≠ 1 := by
  intro h
  have h1 : ((v : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  rw [ZMod.natCast_eq_natCast_iff'] at h1
  rw [Nat.mod_eq_of_lt hvp, Nat.mod_eq_of_lt (by omega)] at h1
  omega

private theorem prime_6096383 : Nat.Prime 6096383 := by
  apply lucas_primality 6096383 (5 : ZMod 6096383)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 6096383 - 1 = 2 * 179 * 17029 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
        reduce_mod_char
        exact zmod_ne_one (by norm_num) (by norm_num)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 179)).mp hd
        reduce_mod_char
        exact zmod_ne_one (by norm_num) (by norm_num)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 17029)).mp hd
      reduce_mod_char
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem prime_44479210368001 : Nat.Prime 44479210368001 := by
  apply lucas_primality 44479210368001 (13 : ZMod 44479210368001)
  · reduce_mod_char
  · intro q hq hqd
    have heq : 44479210368001 - 1 = 2 ^ 10 * 3 * 5 ^ 3 * 19 * 6096383 := by norm_num
    rw [heq] at hqd
    rcases hq.dvd_mul.mp hqd with hd | hd
    · rcases hq.dvd_mul.mp hd with hd | hd
      · rcases hq.dvd_mul.mp hd with hd | hd
        · rcases hq.dvd_mul.mp hd with hd | hd
          · obtain rfl := prime_dvd_pow_eq hq Nat.prime_two hd
            reduce_mod_char
            exact zmod_ne_one (by norm_num) (by norm_num)
          · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd
            reduce_mod_char
            exact zmod_ne_one (by norm_num) (by norm_num)
        · obtain rfl := prime_dvd_pow_eq hq (by norm_num : Nat.Prime 5) hd
          reduce_mod_char
          exact zmod_ne_one (by norm_num) (by norm_num)
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 19)).mp hd
        reduce_mod_char
        exact zmod_ne_one (by norm_num) (by norm_num)
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime_6096383).mp hd
      reduce_mod_char
      exact zmod_ne_one (by norm_num) (by norm_num)

theorem divides_80 : 44479210368001 ∣ 2 ^ 80 + 1 := by
  refine ⟨65537 * 414721, ?_⟩
  norm_num

theorem forbidden_61 : 61 ∣ 44479210368001 + 1 := by norm_num

end Erdos1052.ForcedPrime

namespace Erdos1052.TerminalBounds

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

private theorem admissible_product_bound (S : Finset ℕ) (hden : ∀ q ∈ S, S.card + 3 ≤ q)
    (hcap : ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (w : ℕ → ℚ) (m : ℚ) (hm0 : 0 ≤ m) (hm : m ≤ (S.card : ℚ) + 3)
    (hw : ∀ q ∈ S, 0 ≤ w q ∧ w q ≤ m / ((q : ℚ) - 2 - (S.card : ℚ))) :
    ∏ q ∈ S, (1 + w q) ≤ 1 + m / ((S.card : ℚ) + 3) * (4 / 2097) := by
  let k : ℚ := S.card
  have hk : 0 < k + 3 := by dsimp [k]; positivity
  let g (q : ℕ) : ℚ := (k + 3) / ((q : ℚ) - 2 - k)
  have hpos (q : ℕ) (hq : q ∈ S) : 0 < (q : ℚ) - 2 - k := by
    have hx : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hden q hq
    dsimp [k]
    linarith
  have hg (q : ℕ) (hq : q ∈ S) : 0 ≤ g q := div_nonneg hk.le (hpos q hq).le
  have hc : 0 ≤ m / (k + 3) := div_nonneg hm0 hk.le
  have hc' : m / (k + 3) ≤ 1 := (div_le_one hk).2 hm
  have hp : ∏ q ∈ S, (1 + g q) ≤ 2101 / 2097 := by
    convert hcap using 1
    apply Finset.prod_congr rfl
    intro q hq
    have hd := hpos q hq
    change 1 + (k + 3) / ((q : ℚ) - 2 - k) = ((q : ℚ) + 1) / ((q : ℚ) - 2 - k)
    field_simp
    ring
  calc
    ∏ q ∈ S, (1 + w q) ≤ ∏ q ∈ S, (1 + (m / (k + 3)) * g q) := by
      apply Finset.prod_le_prod
      · intro q hq
        linarith [(hw q hq).1]
      · intro q hq
        have he : m / (k + 3) * g q = m / ((q : ℚ) - 2 - k) := by
          dsimp [g]
          field_simp
        rw [he]
        exact add_le_add_right (hw q hq).2 1
    _ ≤ 1 + m / (k + 3) * (∏ q ∈ S, (1 + g q) - 1) :=
      prod_one_add_mul_le S g _ hc hc' hg
    _ ≤ 1 + m / (k + 3) * (4 / 2097) := by
      have hx : (∏ q ∈ S, (1 + g q)) - 1 ≤ (4 / 2097 : ℚ) := by linarith
      exact add_le_add_right (mul_le_mul_of_nonneg_left hx hc) 1

theorem reciprocal_product_bound (S : Finset ℕ) (hden : ∀ q ∈ S, S.card + 3 ≤ q)
    (hcap : ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ∏ q ∈ S, ((q : ℚ) / ((q : ℚ) - 1)) ≤ 1 + (1 / ((S.card : ℚ) + 3)) * (4 / 2097) := by
  have hsize : 0 ≤ (S.card : ℚ) := by positivity
  have hp := admissible_product_bound S hden hcap (fun q => 1 / ((q : ℚ) - 1)) 1
    (by norm_num) (by linarith) (fun q hq => by
      have hx : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hden q hq
      exact ⟨div_nonneg (by norm_num) (by linarith),
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)⟩)
  convert hp using 1
  apply Finset.prod_congr rfl
  intro q hq
  have hx : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hden q hq
  have hd : (q : ℚ) - 1 ≠ 0 := by linarith
  field_simp
  ring

theorem prime_floor (S : Finset ℕ) (hden : ∀ q ∈ S, S.card + 3 ≤ q)
    (hcap : ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    {q : ℕ} (hq : q ∈ S) : 2101 * (S.card + 2) + 2097 ≤ 4 * q := by
  let f (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 2 - (S.card : ℚ))
  have h1 (p : ℕ) (hp : p ∈ S) : 1 ≤ f p := by
    have hp' : (S.card : ℚ) + 3 ≤ p := by exact_mod_cast hden p hp
    dsimp [f]
    rw [le_div_iff₀ (by linarith : 0 < (p : ℚ) - 2 - (S.card : ℚ)), one_mul]
    have hc : 0 ≤ (S.card : ℚ) := by positivity
    linarith
  have hqle : f q ≤ ∏ p ∈ S, f p := by
    calc
      f q = ∏ p ∈ ({q} : Finset ℕ), f p := (Finset.prod_singleton _ _).symm
      _ ≤ ∏ p ∈ S, f p := Finset.prod_le_prod_of_subset_of_one_le
        (Finset.singleton_subset_iff.mpr hq)
        (fun p hp => (h1 p ((Finset.singleton_subset_iff.mpr hq) hp)).trans' zero_le_one)
        (fun p hp _ => h1 p hp)
  have hq' : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hden q hq
  have hh := hqle.trans hcap
  dsimp [f] at hh
  rw [div_le_iff₀ (by linarith : 0 < (q : ℚ) - 2 - (S.card : ℚ))] at hh
  have hb : (2101 : ℚ) * ((S.card : ℚ) + 2) + 2097 ≤ 4 * (q : ℚ) := by linarith
  exact_mod_cast hb

theorem smooth_budget (S : Finset ℕ) (hpr : ∀ q ∈ S, q.Prime)
    (hden : ∀ q ∈ S, S.card + 3 ≤ q)
    (hcap : ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hcard : 3 ≤ S.card) (hF : 65537 ∈ S)
    (k : ℕ) (hk : k ≤ S.card)
    (U : Finset ℕ) (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧
      ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
      4 / 3 * (3 * 3151 / (3 * 3151 - 4)) * (1 / ((k : ℚ) + 3) * (4 / 2097)) -
        (4 / 3 * (3 * 3151 / (3 * 3151 - 4)) * (1 / 65537) - 2 / (3 * 65537 - 2)) := by
  let weight (u : ℕ) : ℚ := if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)
  let coeff : ℚ := 4 / 3 * (3 * 3151 / (3 * 3151 - 4))
  change ∑ u ∈ U, weight u ≤ coeff * (1 / ((k : ℚ) + 3) * (4 / 2097)) -
    (coeff * (1 / 65537) - 2 / (3 * 65537 - 2))
  let W := insert 65537 U
  let V := W.erase 65537
  have hFW : 65537 ∈ W := by simp [W]
  have hFV : 65537 ∉ V := by simp [V]
  have hW : ∀ u ∈ W, u ≠ 0 ∧ u ≠ 1 ∧
      ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · refine ⟨by decide, by decide, fun r hr hd => ?_⟩
      have h := (Nat.prime_dvd_prime_iff_eq hr (hpr 65537 hF)).mp hd
      simpa [h] using hF
    · exact hU u hu
  have hWge (u : ℕ) (hu : u ∈ W) : 3151 ≤ u := by
    obtain ⟨hn, h1, hd⟩ := hW u hu
    have hm := hd _ (Nat.minFac_prime h1) (Nat.minFac_dvd u)
    have hb := prime_floor S hden hcap hm
    have hz := Nat.minFac_le (Nat.pos_of_ne_zero hn)
    omega
  have hw0 (u : ℕ) (hu : u ∈ W) : 0 ≤ weight u := by
    have hq : (3151 : ℚ) ≤ u := by exact_mod_cast hWge u hu
    dsimp [weight]
    split_ifs <;> exact div_nonneg (by norm_num) (by linarith)
  have hVsub : V ⊆ W := Finset.erase_subset _ _
  have hVbound : ∑ u ∈ V, weight u ≤ coeff * ∑ u ∈ V, (1 / (u : ℚ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun u hu => xw_le (c := 3151) (by decide) (hWge u (hVsub hu))
  have h1W : 1 ∉ W := fun h => (hW 1 h).2.1 rfl
  have hrecip := smooth_recip S hpr (insert 1 W) (fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact ⟨one_ne_zero, fun r hr hd => False.elim (hr.ne_one (Nat.dvd_one.mp hd))⟩
    · exact ⟨(hW u hu).1, (hW u hu).2.2⟩)
  rw [Finset.sum_insert h1W] at hrecip
  simp only [Nat.cast_one, div_one] at hrecip
  have hk0 : 0 < (k : ℚ) + 3 := by positivity
  have hk' : (k : ℚ) ≤ S.card := by exact_mod_cast hk
  have hr : (1 : ℚ) / ((S.card : ℚ) + 3) ≤ 1 / ((k : ℚ) + 3) :=
    div_le_div_of_nonneg_left (by norm_num) hk0 (by linarith)
  have hcalc := mul_le_mul_of_nonneg_right hr (by norm_num : (0 : ℚ) ≤ 4 / 2097)
  have hrecip' : 1 + ∑ u ∈ W, (1 / (u : ℚ)) ≤ 1 + 1 / ((k : ℚ) + 3) * (4 / 2097) :=
    (hrecip.trans (reciprocal_product_bound S hden hcap)).trans (add_le_add_right hcalc 1)
  have hins : insert 65537 V = W := Finset.insert_erase hFW
  have hsplit (f : ℕ → ℚ) : ∑ u ∈ W, f u = f 65537 + ∑ u ∈ V, f u := by
    rw [← hins, Finset.sum_insert hFV]
  rw [hsplit] at hrecip'
  have hcoeff : (0 : ℚ) ≤ coeff := by norm_num [coeff]
  have hc := mul_le_mul_of_nonneg_left
    (show (∑ u ∈ V, (1 / (u : ℚ))) ≤ (1 / ((k : ℚ) + 3) * (4 / 2097)) - (1 / 65537) by
      linarith [hrecip']) hcoeff
  calc
    ∑ u ∈ U, weight u ≤ ∑ u ∈ W, weight u :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_insert 65537 U) (fun u hu _ => hw0 u hu)
    _ = weight 65537 + ∑ u ∈ V, weight u := hsplit _
    _ ≤ coeff * (1 / ((k : ℚ) + 3) * (4 / 2097)) -
        (coeff * (1 / 65537) - 2 / (3 * 65537 - 2)) := by
      have he : weight 65537 = 2 / (3 * 65537 - 2) := by norm_num [weight]
      rw [he]
      linarith [hVbound, hc]

theorem parent_floor {p q bound small : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : Nat.Coprime 2 q) (hd : q ∣ p + 1) (hsq : ¬ q * q ∣ p + 1)
    (hbound : bound + 1 ≤ 2 * q * small)
    (hother : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ p + 1 → small ≤ r)
    (hpure : ∀ e, p + 1 = 2 * q * 2 ^ e → bound ≤ p) : bound ≤ p := by
  obtain ⟨e, m, hm, heq⟩ := split_odd hp hp2 hc hd
  by_cases hm1 : m = 1
  · exact hpure e (by simpa [hm1] using heq)
  obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hm hm1
  have hrd : r ∣ p + 1 := ⟨2 * q * 2 ^ e * k, by rw [heq]; ring⟩
  have hrq : r ≠ q := by
    rintro rfl
    exact hsq ⟨2 * 2 ^ e * k, by rw [heq]; ring⟩
  have hrs := hother r hr hr2 hrq hrd
  have hmul : small ≤ 2 ^ e * (r * k) :=
    hrs.trans ((Nat.le_mul_of_pos_right r hk).trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow))
  have hcmp := hbound.trans (Nat.mul_le_mul_left (2 * q) hmul)
  omega

theorem pure_parent_19 {p e : ℕ} (hp : p.Prime)
    (h37 : p ≠ 37) (h151 : p ≠ 151) (h607 : p ≠ 607)
    (heq : p + 1 = 2 * 19 * 2 ^ e) : 67753 ≤ p := by
  by_contra hlt
  have hpow : 2 ^ e < 2 ^ 11 := by
    generalize 2 ^ e = x at heq
    norm_num
    omega
  have he : e < 11 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hpow
  obtain rfl : p = 2 * 19 * 2 ^ e - 1 := by omega
  clear heq hlt
  interval_cases e <;> first
    | exact h37 (by decide)
    | exact h151 (by decide)
    | exact h607 (by decide)
    | norm_num at hp

theorem pure_parent_991 {p e : ℕ} (hp : p.Prime) (h7927 : p ≠ 7927)
    (heq : p + 1 = 2 * 991 * 2 ^ e) : 2029567 ≤ p := by
  by_contra hlt
  have hpow : 2 ^ e < 2 ^ 10 := by
    generalize 2 ^ e = x at heq
    norm_num
    omega
  have he : e < 10 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hpow
  obtain rfl : p = 2 * 991 * 2 ^ e - 1 := by omega
  clear heq hlt
  interval_cases e <;> first
    | exact h7927 (by decide)
    | norm_num at hp

theorem pure_parent_7927 {p e : ℕ} (hp : p.Prime)
    (heq : p + 1 = 2 * 7927 * 2 ^ e) : 49955953 ≤ p := by
  by_contra hlt
  have hpow : 2 ^ e < 2 ^ 12 := by
    generalize 2 ^ e = x at heq
    norm_num
    omega
  have he : e < 12 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hpow
  obtain rfl : p = 2 * 7927 * 2 ^ e - 1 := by omega
  clear heq hlt
  interval_cases e <;> norm_num at hp

-- Reuse the ancestor's path weights, with larger permitted budgets.
theorem node_pair_out_sharper {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNz : ∀ z ∈ N, 3151 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 49 / 200000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h7927 : 7927 ∉ P) :
    False := by
  have hNb : ∀ z ∈ N, 2100 ≤ z := fun z hz => (by decide : 2100 ≤ 3151).trans (hNz z hz)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q hq hlt
    have hcl := hcat q hq (by omega)
    omega
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (37658 / 37656))) else
      if p = 5 then 6 / 5 * (20 / 19 * (37658 / 37656)) else
      if p = 19 then 20 / 19 * (37658 / 37656) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (2029568 / 2029566)) else
      if p = 991 then 992 / 991 * (2029568 / 2029566) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (37658 / 37656))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (37658 / 37656)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (37658 / 37656) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (2029568 / 2029566)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (2029568 / 2029566) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine masterU hP hN hK hKr hNb (49 / 200000) (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 37657 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 19) hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (by decide : 37657 + 1 ≤ 2 * 19 * 991) (fun r hr hr2 hr19 hrd => by
          by_cases hrN : r ∈ N
          · exact (by decide : 991 ≤ 3151).trans (hNz r hrN)
          have hrP := S1 r hr hr2 hrN p hp hrd
          have hrmin := hmin r hr hr2 hrN hrd
          by_contra hlt
          rcases hcat r hrP (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
          · have he := T31 p hp hrd
            norm_num [he] at hd
          · have he := T223 p hp hrd
            norm_num [he] at hd
        ) (fun e he => (by decide : 37657 ≤ 67753).trans
          (pure_parent_19 (hP p hp).1
            (fun heq => by have hc := hcat p hp (by omega); omega)
            (fun heq => by have hc := hcat p hp (by omega); omega)
            (fun heq => h607 (heq ▸ hp)) he))
      rw [b19]
      exact step_ge (t := 37657) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      have hge : 2029567 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 991) hd
        (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (by decide : 2029567 + 1 ≤ 2 * 991 * 1783) (fun r hr hr2 hr991 hrd => by
          by_cases hrN : r ∈ N
          · exact (by decide : 1783 ≤ 3151).trans (hNz r hrN)
          have hrP := S1 r hr hr2 hrN p hp hrd
          have hrmin := hmin r hr hr2 hrN hrd
          by_contra hlt
          have hc := hcat r hrP (by omega)
          omega) (fun e he => pure_parent_991 (hP p hp).1 (fun h => h7927 (h ▸ hp)) he)
      rw [b991]
      exact step_ge (t := 2029567) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num

theorem node_pair_in_sharper {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNz : ∀ z ∈ N, 3151 ≤ z)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 7 / 50000)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (h607 : 607 ∉ P) :
    False := by
  have hNb : ∀ z ∈ N, 2100 ≤ z := fun z hz => (by decide : 2100 ≤ 3151).trans (hNz z hz)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q hq hlt
    have hcl := hcat q hq (by omega)
    omega
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (67754 / 67752))) else
      if p = 5 then 6 / 5 * (20 / 19 * (67754 / 67752)) else
      if p = 19 then 20 / 19 * (67754 / 67752) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (49955954 / 49955952))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (49955954 / 49955952)) else
      if p = 7927 then 7928 / 7927 * (49955954 / 49955952) else
      if p = 8191 then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (67754 / 67752))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (67754 / 67752)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (67754 / 67752) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (49955954 / 49955952))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (49955954 / 49955952)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (49955954 / 49955952) := by rw [hβ]; norm_num
  have b8191 : β 8191 = 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine masterU hP hN hK hKr hNb (7 / 50000) (by norm_num) hD E hm T3 β hB ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 67753 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 19) hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (by decide : 67753 + 1 ≤ 2 * 19 * 1783) (fun r hr hr2 hr19 hrd => by
          by_cases hrN : r ∈ N
          · exact (by decide : 1783 ≤ 3151).trans (hNz r hrN)
          have hrP := S1 r hr hr2 hrN p hp hrd
          have hrmin := hmin r hr hr2 hrN hrd
          by_contra hlt
          rcases hcat r hrP (by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
          · have he := T31 p hp hrd
            norm_num [he] at hd
          · have he := T223 p hp hrd
            norm_num [he] at hd
          · have he := T991p p hp hrd
            norm_num [he] at hd
        ) (fun e he => (by decide : 67753 ≤ 67753).trans
          (pure_parent_19 (hP p hp).1
            (fun heq => by have hc := hcat p hp (by omega); omega)
            (fun heq => by have hc := hcat p hp (by omega); omega)
            (fun heq => h607 (heq ▸ hp)) he))
      rw [b19]
      exact step_ge (t := 67753) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 49955953 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 7927) hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (by decide : 49955953 + 1 ≤ 2 * 7927 * 3151) (fun r hr hr2 _ hrd => by
          by_cases hrN : r ∈ N
          · exact hNz r hrN
          · exact (by decide : 3151 ≤ 7927).trans (hmin r hr hr2 hrN hrd))
        (fun e he => pure_parent_7927 (hP p hp).1 he)
      rw [b7927]
      exact step_ge (t := 49955953) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; norm_num
  · rw [b3, b7, b31, b127, b8191]; norm_num


private theorem prime_floor_of_three {k q : ℕ} (hk : 3 ≤ k)
    (hq : 2101 * (k + 2) + 2097 ≤ 4 * q) : 3151 ≤ q := by omega

set_option maxHeartbeats 400000 in
theorem sharper_card_caps
    {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hcard : 3 ≤ S.card) (hF : 65537 ^ 2 ∣ n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (hm : 48 ≤ padicValNat 2 n)
    (hsmall : ∀ q, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) :
    S.card ≤ 13 ∧ ((¬ 7927 ∣ n ∨ 7927 ∈ S) → S.card ≤ 6) := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (p := 2) (n := n)
    ((by decide : 1 ≤ 48).trans hm)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  have hY := adm_hY hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) :=
    hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨_, _, S2, _, _, _, _, _⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hqn : q ∣ n) (hlt : q < 2100) (hq2 : q ≠ 2) : q ∈ P :=
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m991 := mem 991 (by norm_num) h991 (by norm_num) (by norm_num)
  have m1783 := mem 1783 (by norm_num) h1783 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783 := by
    intro q hq hlt
    obtain ⟨hqp, hq2, hqn, _⟩ := (hmem q).mp hq
    exact (hsmall q hqp hqn hlt).resolve_left hq2
  have hNz : ∀ q ∈ S, 3151 ≤ q := fun q hq => by
    have hl := prime_floor S (fun z hz => (hadm1 z hz).2) hadm2 hq
    exact prime_floor_of_three hcard hl
  have n607 : 607 ∉ P := by
    intro hx
    obtain ⟨hp, _, hd, _⟩ := (hmem 607).mp hx
    have hc := hsmall 607 hp hd (by norm_num)
    norm_num at hc
  have hFm : 65537 ∈ S := by
    have hp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.prime_65537
    exact (hS _).mpr ⟨hp, by decide, hF⟩
  have hD := smooth_budget S (fun q hq => (hNS q hq).1) (fun q hq => (hadm1 q hq).2)
    hadm2 hcard hFm
  have hm20 : 20 ≤ padicValNat 2 n := (by decide : 20 ≤ 48).trans hm
  have hout (h7927 : 7927 ∉ P) : S.card ≤ 6 := by
    by_contra hn
    have hk : 7 ≤ S.card := Nat.lt_of_not_ge hn
    exact node_pair_out_sharper hP hNS hK hKr hKK1 hNz
      (fun U hU => (hD 7 hk U hU).trans (by norm_num))
      E hm20 T3 T5 hcat m3 m5 m7 m19 m31 m223 m991 m1783 n607 h7927
  constructor
  · by_cases h7927 : 7927 ∈ P
    · by_contra hn
      have hk : 14 ≤ S.card := Nat.lt_of_not_ge hn
      exact node_pair_in_sharper hP hNS hK hKr hKK1 hNz
        (fun U hU => (hD 14 hk U hU).trans (by norm_num))
        E hm20 T3 T5 hcat m3 m5 m7 m19 m31 m223 m991 m1783 h7927
        ((hmem 7927).mp h7927).2.2.2 n607
    · exact (hout h7927).trans (by decide)
  · rintro (h7927 | h7927)
    · exact hout (fun hx => h7927 ((hmem 7927).mp hx).2.2.1)
    · exact hout (fun hx => ((hmem 7927).mp hx).2.2.2 h7927)

theorem force_large_prime
    {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (ha32 : padicValNat 2 n % 32 = 16) (ha5 : 5 ∣ padicValNat 2 n)
    (h61 : ¬ 61 ∣ n) :
    44479210368001 ∈ S := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 h hS h2
  obtain ⟨S1, S5, _, _, _, _, _, _⟩ := facts hP hK E
  by_contra hN
  have hd : 44479210368001 ∣ 2 ^ padicValNat 2 n + 1 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.dvd_odd_mul_16 (q := 5) ha32 (by decide) ha5 Erdos1052.ForcedPrime.divides_80
  have hm := S5 44479210368001 Erdos1052.ForcedPrime.prime_44479210368001 (by decide) hN hd
  have hm61 := S1 61 (by norm_num) (by decide) (big_notMem hNb (by norm_num))
    44479210368001 hm Erdos1052.ForcedPrime.forbidden_61
  exact h61 ((hmem 61).mp hm61).2.2.1

theorem card_ge_four (S : Finset ℕ) (hF : 65537 ∈ S) (hM : 414721 ∈ S)
    (hL : 44479210368001 ∈ S)
    (hprod : 2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    4 ≤ S.card := by
  by_contra hc
  have hsub : ({65537, 414721, 44479210368001} : Finset ℕ) ⊆ S := by
    simp [Finset.insert_subset, hF, hM, hL]
  have hcard : ({65537, 414721, 44479210368001} : Finset ℕ).card = 3 := by decide
  have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← heq] at hprod
  norm_num [Finset.prod_insert, Finset.prod_singleton] at hprod

end Erdos1052.TerminalBounds

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1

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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    5 ∣ padicValNat 2 n → 414721 ^ 2 ∣ n → 4 ≤ S.card →
    (¬ 7927 ∣ n ∨ 7927 ∈ S) → S.card ≤ 6 → padicValNat 2 n ≤ A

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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    16 ∣ n.factorization 65537 →
    (n.factorization 65537 % 32 = 16 ∨ 128 ∣ n.factorization 65537) →
    5 ∣ padicValNat 2 n → 414721 ^ 2 ∣ n → 4 ≤ S.card →
    (7927 ∣ n ∧ 7927 ∉ S) → S.card ≤ 13 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n h hsquare S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h223 h991 h1783 hm
    hY hcard2 ha32 hF hn3 hn7 he16 hepar ha5 h414 hcard3
  obtain ⟨hk13, hk6⟩ := Erdos1052.TerminalBounds.sharper_card_caps h hS hadm1 hadm2 hcard3 hF
    h3 h5 h7 h19 h31 h223 h991 h1783 hm hsmall
  have h61 : ¬ 61 ∣ n := by
    intro h61
    have hn := hsmall 61 (by norm_num) h61 (by decide)
    norm_num at hn
  have hL := Erdos1052.TerminalBounds.force_large_prime h hS hadm1 hadm2 ha32 ha5 h61
  have hFm := (hS 65537).mpr ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.prime_65537, by decide, hF⟩
  have hMm := (hS 414721).mpr ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.prime_414721, by decide, h414⟩
  have hk4 := Erdos1052.TerminalBounds.card_ge_four S hFm hMm hL hY
  by_cases hsimple : 7927 ∣ n ∧ 7927 ∉ S
  · exact (hB n h hsquare S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h223 h991 h1783 hm
      hY hcard2 ha32 hF hn3 hn7 he16 hepar ha5 h414 hk4 hsimple hk13).trans (le_max_right _ _)
  · have hrest : ¬ 7927 ∣ n ∨ 7927 ∈ S := by
      by_cases hd : 7927 ∣ n
      · exact Or.inr (not_not.mp (fun hN => hsimple ⟨hd, hN⟩))
      · exact Or.inl hd
    exact (hA n h hsquare S hS hadm1 hadm2 h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall h223 h991 h1783 hm
      hY hcard2 ha32 hF hn3 hn7 he16 hepar ha5 h414 hk4 hrest (hk6 hrest)).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1

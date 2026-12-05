import OMAReductions.R_oeis_a247938_R1

/-!
# Proof of `oeis-a247938.R1.H2` (Jianing Song's 2022 Mersenne Abundancy Conjecture)

Proves that for every `n ≥ 1`, `ratio n = σ₁(2 ^ prime(n) - 1) / 2 ^ prime(n) ≤ 135 / 128`.
- For primes `p ∈ {2, 3, 5, 7, 13, 17, 19}`, `2 ^ p - 1` is a Mersenne prime, giving ratio `1`.
- For `p = 11`, `2 ^ 11 - 1 = 2047 = 23 * 89` has divisors `{1, 23, 89, 2047}`, giving `135 / 128`.
- For every prime `p ≥ 23`, every prime factor `q ∣ 2 ^ p - 1` satisfies `2 * p ∣ q - 1`, so
  ordered prime factors satisfy `q_j ≥ 2 * (j + 1) * p + 1 > 2 ^ 5` (`r ≤ p / 5`), and a pure-`ℚ`
  reciprocal-product bound yields `σ₁(2 ^ p - 1) / (2 ^ p - 1) ≤ 135 / 128`.
-/

open scoped BigOperators ArithmeticFunction.sigma Classical

namespace OeisA247938H2Proof

lemma geom_sum_div_le {q : ℕ} (hq : 2 ≤ q) (e : ℕ) :
    ((∑ i ∈ Finset.range (e + 1), q ^ i : ℕ) : ℚ) / (q ^ e : ℚ) ≤
      1 + 1 / ((q : ℚ) - 1) := by
  have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  have hqe : (0 : ℚ) < (q : ℚ) ^ e := by
    have : (0 : ℚ) < q := by linarith
    positivity
  have hgeom : ∀ m : ℕ, ((q : ℚ) - 1) * (∑ i ∈ Finset.range (m + 1), (q : ℚ) ^ i) =
      (q : ℚ) ^ (m + 1) - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hcast : ((∑ i ∈ Finset.range (e + 1), q ^ i : ℕ) : ℚ) =
      ∑ i ∈ Finset.range (e + 1), (q : ℚ) ^ i := by push_cast; rfl
  rw [hcast, div_le_iff₀ hqe]
  have h1 : ((q : ℚ) - 1) * (∑ i ∈ Finset.range (e + 1), (q : ℚ) ^ i) ≤
      ((q : ℚ) - 1) * ((1 + 1 / ((q : ℚ) - 1)) * (q : ℚ) ^ e) := by
    rw [hgeom e]
    have hsimp : ((q : ℚ) - 1) * ((1 + 1 / ((q : ℚ) - 1)) * (q : ℚ) ^ e) =
        (q : ℚ) ^ (e + 1) := by
      field_simp [hq1.ne']
      ring
    linarith
  exact le_of_mul_le_mul_left h1 hq1

lemma prod_one_add_le_inv_one_sub {r : ℕ} (a : ℕ → ℚ)
    (ha : ∀ j < r, 0 ≤ a j)
    (hsum : (∑ j ∈ Finset.range r, a j) < 1) :
    (∏ j ∈ Finset.range r, (1 + a j)) ≤ 1 / (1 - ∑ j ∈ Finset.range r, a j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have ha_last : 0 ≤ a r := ha r (Nat.lt_succ_self r)
    rw [Finset.sum_range_succ] at hsum ⊢
    set S := ∑ j ∈ Finset.range r, a j
    have hS1 : S < 1 := by linarith
    have hSa1 : 0 < 1 - (S + a r) := by linarith
    have hSpos : 0 < 1 - S := by linarith
    rw [Finset.prod_range_succ]
    have hprev := ih (fun j hj => ha j (Nat.lt_succ_of_lt hj)) hS1
    calc (∏ j ∈ Finset.range r, (1 + a j)) * (1 + a r)
        ≤ (1 / (1 - S)) * (1 + a r) :=
          mul_le_mul_of_nonneg_right hprev (by linarith)
      _ ≤ 1 / (1 - (S + a r)) := by
          rw [one_div_mul_eq_div, div_le_div_iff₀ hSpos hSa1]
          nlinarith [mul_nonneg (show 0 ≤ S from Finset.sum_nonneg fun j hj =>
            ha j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))) ha_last, sq_nonneg (a r)]

lemma two_mul_prime_dvd_sub_one {p q : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (hq : q.Prime) (hdvd : q ∣ 2 ^ p - 1) : 2 * p ∣ q - 1 := by
  have hp1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hp_pos : 1 ≤ p := hp.pos
    have h2pow : 2 ∣ 2 ^ p := dvd_pow_self 2 (by omega)
    omega
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have h2_dvd : 2 ∣ q - 1 := by
    rcases hq_odd with ⟨k, rfl⟩
    omega
  have : Fact q.Prime := ⟨hq⟩
  have h2p_eq : ((2 : ZMod q) ^ p) = 1 := by
    have hsub : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ p - 1) q).mpr hdvd
    have hadd : ((2 ^ p - 1 + 1 : ℕ) : ZMod q) = 1 := by
      push_cast
      rw [hsub, zero_add]
    rw [Nat.sub_add_cancel hp1] at hadd
    simpa using hadd
  have hord_dvd_p : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_of_pow_eq_one h2p_eq
  have hord_eq_p : orderOf (2 : ZMod q) = p := by
    rcases (Nat.dvd_prime hp).mp hord_dvd_p with h1 | hp_eq
    · exfalso
      have h2_eq_1 : (2 : ZMod q) = 1 := by
        simpa [h1] using pow_orderOf_eq_one (2 : ZMod q)
      have h1_eq_0 : (1 : ZMod q) = 0 := by
        have : (1 : ZMod q) + 1 = 0 + 1 := by
          simpa [one_add_one_eq_two] using h2_eq_1
        exact add_right_cancel this
      exact one_ne_zero h1_eq_0
    · exact hp_eq
  have h2_ne_0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hq_dvd_2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    rcases (Nat.dvd_prime Nat.prime_two).mp hq_dvd_2 with rfl | rfl
    · exact hq.ne_one rfl
    · exact hq2 rfl
  have hp_dvd : p ∣ q - 1 := hord_eq_p ▸ ZMod.orderOf_dvd_card_sub_one h2_ne_0
  have hcop : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h2p => hp_odd ((Nat.dvd_prime hp).mp h2p |>.resolve_left (by decide)).symm
  exact hcop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd

lemma sigma_div_le_of_mersenne_prime {p : ℕ} (hM : Nat.Prime (2 ^ p - 1)) :
    (σ 1 (2 ^ p - 1) : ℚ) / 2 ^ p ≤ 135 / 128 := by
  have hp1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by decide)
  rw [ArithmeticFunction.sigma_one_apply, hM.divisors, Finset.sum_pair hM.one_lt.ne]
  have hsum : 1 + (2 ^ p - 1) = 2 ^ p := by omega
  rw [hsum]
  have hpos : (0 : ℚ) < 2 ^ p := by positivity
  push_cast
  rw [div_self hpos.ne']
  norm_num

lemma sigma_2047_le : (σ 1 (2 ^ 11 - 1) : ℚ) / 2 ^ 11 ≤ 135 / 128 := by
  have hsub : (2047 : ℕ).divisors ⊆ ({1, 23, 89, 2047} : Finset ℕ) := by
    intro d hd
    have hdvd : d ∣ 23 * 89 := by
      have := Nat.dvd_of_mem_divisors hd
      simpa using this
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hdvd
    have hp23 : Nat.Prime 23 := by decide
    have hp89 : Nat.Prime 89 := by decide
    rcases (Nat.dvd_prime hp23).mp ha with rfl | rfl <;>
      rcases (Nat.dvd_prime hp89).mp hb with rfl | rfl <;> decide
  have hle : σ 1 2047 ≤ ∑ d ∈ ({1, 23, 89, 2047} : Finset ℕ), d := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.sum_le_sum_of_subset hsub
  have h2160 : (∑ d ∈ ({1, 23, 89, 2047} : Finset ℕ), d) = 2160 := by decide
  have hle' : (σ 1 (2 ^ 11 - 1) : ℚ) ≤ 2160 := by
    have : σ 1 (2 ^ 11 - 1) ≤ 2160 := by simpa [h2160] using hle
    exact_mod_cast this
  rw [div_le_iff₀ (by norm_num)]
  exact hle'.trans (by norm_num)

lemma sum_head_le (N : ℕ) :
    (∑ j ∈ Finset.range N,
      (if j = 0 then (2 / 3 : ℚ) else if j = 1 then 1 / 6 else 0)) ≤ 5 / 6 := by
  induction N with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    rcases N with _ | _ | k
    · rw [Finset.range_zero, Finset.sum_empty]
      norm_num
    · rw [show 0 + 1 = 1 from rfl, Finset.range_one, Finset.sum_singleton]
      norm_num
    · rw [if_neg (by omega), if_neg (by omega), add_zero]
      exact ih

lemma sigma_mersenne_le_of_ge_23 {p : ℕ} (hp : p.Prime) (hp23 : 23 ≤ p) :
    (σ 1 (2 ^ p - 1) : ℚ) / 2 ^ p ≤ 135 / 128 := by
  set M := 2 ^ p - 1
  have hM_pos : 0 < M := by
    have : 2 ^ 23 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp23
    omega
  have hM0 : M ≠ 0 := hM_pos.ne'
  have hp_odd : p ≠ 2 := by omega
  let S := M.primeFactors
  let r := S.card
  let e := S.orderIsoOfFin rfl
  have hq_mem : ∀ j : Fin r, (e j : ℕ) ∈ S := fun j => (e j).2
  have hq_mod : ∀ q ∈ S, 2 * p ∣ q - 1 ∧ 3 ≤ q := by
    intro q hqS
    have hqP := Nat.prime_of_mem_primeFactors hqS
    have hqD := Nat.dvd_of_mem_primeFactors hqS
    have hd := two_mul_prime_dvd_sub_one hp hp_odd hqP hqD
    have hq1 : 1 < q := hqP.one_lt
    have hpos_sub : 0 < q - 1 := by omega
    have hle := Nat.le_of_dvd hpos_sub hd
    exact ⟨hd, by omega⟩
  have hq_step : ∀ j : ℕ, (hj : j < r) → 2 * (j + 1) * p + 1 ≤ (e ⟨j, hj⟩ : ℕ) := by
    intro j
    induction j with
    | zero =>
      intro hj
      obtain ⟨hd, hq3⟩ := hq_mod _ (hq_mem ⟨0, hj⟩)
      have hle := Nat.le_of_dvd (by omega : 0 < (e ⟨0, hj⟩ : ℕ) - 1) hd
      omega
    | succ j ih =>
      intro hj
      have hj' : j < r := Nat.lt_of_succ_lt hj
      have hprev := ih hj'
      have hlt : (e ⟨j, hj'⟩ : ℕ) < (e ⟨j + 1, hj⟩ : ℕ) :=
        e.strictMono (show (⟨j, hj'⟩ : Fin r) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)
      obtain ⟨⟨u, hu⟩, hq3_1⟩ := hq_mod _ (hq_mem ⟨j, hj'⟩)
      obtain ⟨⟨v, hv⟩, hq3_2⟩ := hq_mod _ (hq_mem ⟨j + 1, hj⟩)
      have huv : u < v := by
        have hlt_sub : (e ⟨j, hj'⟩ : ℕ) - 1 < (e ⟨j + 1, hj⟩ : ℕ) - 1 := by omega
        rw [hu, hv] at hlt_sub
        exact (Nat.mul_lt_mul_left (by omega : 0 < 2 * p)).mp hlt_sub
      have hv_ge : (e ⟨j, hj'⟩ : ℕ) - 1 + 2 * p ≤ (e ⟨j + 1, hj⟩ : ℕ) - 1 := by
        rw [hu, hv]
        have : u + 1 ≤ v := huv
        nlinarith
      have hgoal : 2 * (j + 1) * p + 2 * p + 1 ≤ (e ⟨j + 1, hj⟩ : ℕ) := by omega
      linarith
  have hr_bound : 5 * r ≤ p := by
    have hpow_le : (2 ^ 5) ^ r ≤ M := by
      calc (2 ^ 5) ^ r
          = ∏ _q ∈ S, 2 ^ 5 := by simp [r]
        _ ≤ ∏ q ∈ S, q := by
            refine Finset.prod_le_prod' fun q hqS => ?_
            obtain ⟨hd, hq3⟩ := hq_mod q hqS
            have hle := Nat.le_of_dvd (by omega : 0 < q - 1) hd
            omega
        _ ≤ ∏ q ∈ S, q ^ M.factorization q := by
            refine Finset.prod_le_prod' fun q hqS => ?_
            have hexp : M.factorization q ≠ 0 := by
              rwa [← Finsupp.mem_support_iff, Nat.support_factorization]
            exact Nat.le_self_pow hexp q
        _ = M := by
            rw [show S = M.factorization.support from (Nat.support_factorization M).symm,
              ← Finsupp.prod, Nat.prod_factorization_pow_eq_self hM0]
    have hlt_pow : 2 ^ (5 * r) < 2 ^ p := by
      rw [pow_mul]
      exact lt_of_le_of_lt hpow_le (by omega : M < 2 ^ p)
    have h5r_lt : 5 * r < p := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_pow
    omega
  have hsigma_eq : (σ 1 M : ℚ) / (M : ℚ) =
      ∏ q ∈ S, (((∑ i ∈ Finset.range (M.factorization q + 1), q ^ i : ℕ) : ℚ) /
        (q ^ M.factorization q : ℚ)) := by
    have h1 := ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hM0
    simp only [mul_one] at h1
    have h2 : M = ∏ q ∈ S, q ^ M.factorization q := by
      rw [show S = M.factorization.support from (Nat.support_factorization M).symm,
        ← Finsupp.prod, Nat.prod_factorization_pow_eq_self hM0]
    rw [h1]
    conv_lhs => rhs; rw [h2]
    push_cast
    rw [Finset.prod_div_distrib]
  let a : ℕ → ℚ := fun j => 1 / (2 * ((j : ℚ) + 1) * (p : ℚ))
  have hprod_le : (σ 1 M : ℚ) / (M : ℚ) ≤ ∏ j ∈ Finset.range r, (1 + a j) := by
    rw [hsigma_eq]
    have hreindex : (∏ q ∈ S, (((∑ i ∈ Finset.range (M.factorization q + 1), q ^ i : ℕ) : ℚ) /
          (q ^ M.factorization q : ℚ))) =
        ∏ j : Fin r, (((∑ i ∈ Finset.range (M.factorization (e j) + 1), (e j : ℕ) ^ i : ℕ) : ℚ) /
          ((e j : ℕ) ^ M.factorization (e j) : ℚ)) := by
      rw [← Finset.prod_coe_sort S]
      exact (Equiv.prod_comp e.toEquiv _).symm
    rw [hreindex, ← Fin.prod_univ_eq_prod_range (fun j => 1 + a j)]
    refine Finset.prod_le_prod (fun j _ => by positivity) fun j _ => ?_
    set q := (e j : ℕ)
    have hq2 : 2 ≤ q := by
      have := (hq_mod q (hq_mem j)).2
      omega
    have hstep := geom_sum_div_le hq2 (M.factorization q)
    have hq_lb : (2 * (((j : ℕ) : ℚ) + 1) * (p : ℚ)) ≤ (q : ℚ) - 1 := by
      have hnat := hq_step j.1 j.2
      have hcast : (2 * (((j : ℕ) : ℚ) + 1) * (p : ℚ) + 1) ≤ (q : ℚ) := by exact_mod_cast hnat
      linarith
    have hpos_den : (0 : ℚ) < 2 * (((j : ℕ) : ℚ) + 1) * (p : ℚ) := by
      have : (0 : ℚ) < p := by exact_mod_cast hp.pos
      positivity
    have hinv : 1 / ((q : ℚ) - 1) ≤ a (j : ℕ) := one_div_le_one_div_of_le hpos_den hq_lb
    exact hstep.trans (by linarith)
  have hsum_a_le : (∑ j ∈ Finset.range r, a j) ≤ 7 / 135 := by
    let b : ℕ → ℚ := fun j => (if j = 0 then 2 / 3 else if j = 1 then 1 / 6 else 0) + 1 / 3
    have hjb : ∀ j : ℕ, 1 / ((j : ℚ) + 1) ≤ b j := by
      intro j
      rcases j with _ | _ | k
      · norm_num [b]
      · norm_num [b]
      · dsimp only [b]
        rw [if_neg (by omega), if_neg (by omega), zero_add,
          one_div_le_one_div (by positivity) (by norm_num)]
        push_cast
        linarith
    have hp_pos_q : (0 : ℚ) < p := by exact_mod_cast hp.pos
    have h2p_pos : (0 : ℚ) < 2 * p := by positivity
    have h1 : (∑ j ∈ Finset.range r, a j) ≤ (1 / (2 * (p : ℚ))) * ∑ j ∈ Finset.range r, b j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hrew : a j = (1 / (2 * (p : ℚ))) * (1 / ((j : ℚ) + 1)) := by
        dsimp only [a]
        rw [div_mul_div_comm, one_mul]
        congr 1
        ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (hjb j) (by positivity)
    have hsum_b : (∑ j ∈ Finset.range r, b j) ≤ 5 / 6 + (r : ℚ) / 3 := by
      rw [Finset.sum_add_distrib]
      have hconst : (∑ _j ∈ Finset.range r, (1 / 3 : ℚ)) = (r : ℚ) / 3 := by
        simp [div_eq_mul_inv]
      have hhead := sum_head_le r
      linarith
    have hr_q : (r : ℚ) ≤ (p : ℚ) / 5 := by
      have : 5 * (r : ℚ) ≤ (p : ℚ) := by exact_mod_cast hr_bound
      linarith
    have hp23_q : (23 : ℚ) ≤ p := by exact_mod_cast hp23
    calc (∑ j ∈ Finset.range r, a j)
        ≤ (1 / (2 * (p : ℚ))) * (5 / 6 + (p : ℚ) / 15) := by
          refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          linarith
      _ ≤ 7 / 135 := by
          rw [one_div_mul_eq_div, div_le_iff₀ h2p_pos]
          linarith
  have hweier := prod_one_add_le_inv_one_sub a
    (fun j _ => by dsimp [a]; positivity)
    (by linarith : (∑ j ∈ Finset.range r, a j) < 1)
  have h135 : 1 / (1 - ∑ j ∈ Finset.range r, a j) ≤ 135 / 128 := by
    have hpos1 : (0 : ℚ) < 1 - ∑ j ∈ Finset.range r, a j := by linarith
    rw [div_le_div_iff₀ hpos1 (by norm_num)]
    linarith
  have hM_ratio : (σ 1 M : ℚ) / (M : ℚ) ≤ 135 / 128 :=
    hprod_le.trans (hweier.trans h135)
  have hM_lt_pow : (M : ℚ) ≤ 2 ^ p := by
    have : M ≤ 2 ^ p := Nat.sub_le (2 ^ p) 1
    exact_mod_cast this
  have h2p_pos : (0 : ℚ) < 2 ^ p := by positivity
  have hM_q_pos : (0 : ℚ) < M := by exact_mod_cast hM_pos
  rw [div_le_iff₀ h2p_pos]
  have hsigma_le : (σ 1 M : ℚ) ≤ (135 / 128) * (M : ℚ) :=
    (div_le_iff₀ hM_q_pos).mp hM_ratio
  nlinarith

theorem sigma_mersenne_le_of_prime {p : ℕ} (hp : p.Prime) :
    (σ 1 (2 ^ p - 1) : ℚ) / 2 ^ p ≤ 135 / 128 := by
  by_cases hp23 : p < 23
  · have hp2 : 2 ≤ p := hp.two_le
    interval_cases p
    · exact sigma_div_le_of_mersenne_prime (by norm_num)
    · exact sigma_div_le_of_mersenne_prime (by norm_num)
    · exfalso; revert hp; decide
    · exact sigma_div_le_of_mersenne_prime (by norm_num)
    · exfalso; revert hp; decide
    · exact sigma_div_le_of_mersenne_prime (by norm_num)
    · exfalso; revert hp; decide
    · exfalso; revert hp; decide
    · exfalso; revert hp; decide
    · exact sigma_2047_le
    · exfalso; revert hp; decide
    · exact sigma_div_le_of_mersenne_prime (by norm_num)
    · exfalso; revert hp; decide
    · exfalso; revert hp; decide
    · exfalso; revert hp; decide
    · exact sigma_div_le_of_mersenne_prime (by norm_num)
    · exfalso; revert hp; decide
    · exact sigma_div_le_of_mersenne_prime (by norm_num)
    · exfalso; revert hp; decide
    · exfalso; revert hp; decide
    · exfalso; revert hp; decide
  · exact sigma_mersenne_le_of_ge_23 hp (by omega)

end OeisA247938H2Proof

theorem OMA.solution : OMA.R_oeis_a247938_R1.H2 := by
  rintro x ⟨n, _, rfl⟩
  have hp : (OMA.S_oeis_a247938.prime n).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  exact OeisA247938H2Proof.sigma_mersenne_le_of_prime hp

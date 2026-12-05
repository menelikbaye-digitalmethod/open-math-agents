import OMAStatements.S_oeis_a290694

open OMA.S_oeis_a290694

open Finset

theorem AW_pow_sum (n x : ℕ) :
    x ^ n = ∑ k ∈ range (n + 1), Nat.stirlingSecond n k * x.descFactorial k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hx : ∀ k, x * x.descFactorial k = x.descFactorial (k + 1) + k * x.descFactorial k := by
      intro k
      rw [Nat.descFactorial_succ]
      rcases Nat.lt_or_ge x k with h | h
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
        ring
      · rw [← Nat.add_mul, Nat.sub_add_cancel h]
    have e1 : ∀ k ∈ range (n + 1), Nat.stirlingSecond n k * x.descFactorial k * x =
        Nat.stirlingSecond n k * x.descFactorial (k + 1) +
          k * Nat.stirlingSecond n k * x.descFactorial k := by
      intro k _
      rw [mul_assoc, mul_comm (x.descFactorial k) x, hx]
      ring
    rw [pow_succ, ih, sum_mul, sum_congr rfl e1, sum_add_distrib]
    rw [sum_range_succ' _ (n + 1)]
    have e2 : ∀ k ∈ range (n + 1), Nat.stirlingSecond (n + 1) (k + 1) * x.descFactorial (k + 1) =
        (k + 1) * Nat.stirlingSecond n (k + 1) * x.descFactorial (k + 1) +
          Nat.stirlingSecond n k * x.descFactorial (k + 1) := by
      intro k _
      rw [Nat.stirlingSecond_succ_succ]
      ring
    rw [sum_congr rfl e2, sum_add_distrib, Nat.stirlingSecond_succ_zero, zero_mul, add_zero]
    have hB : ∑ k ∈ range (n + 1), k * Nat.stirlingSecond n k * x.descFactorial k =
        ∑ k ∈ range n, (k + 1) * Nat.stirlingSecond n (k + 1) * x.descFactorial (k + 1) := by
      rw [sum_range_succ']
      simp
    have hC : ∑ k ∈ range (n + 1), (k + 1) * Nat.stirlingSecond n (k + 1) * x.descFactorial (k + 1) =
        ∑ k ∈ range n, (k + 1) * Nat.stirlingSecond n (k + 1) * x.descFactorial (k + 1) := by
      rw [sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (by omega : n < n + 1)]
      simp
    rw [hB, hC, add_comm]

theorem AW_sum_choose (k : ℕ) : ∀ p, ∑ a ∈ range p, a.choose k = p.choose (k + 1) := by
  intro p
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ, ih, Nat.choose_succ_succ' p k, add_comm]

theorem AW_sum_desc (p k : ℕ) : ∑ a ∈ range p, a.descFactorial k = k.factorial * p.choose (k + 1) := by
  simp only [Nat.descFactorial_eq_factorial_mul_choose, ← mul_sum, AW_sum_choose]

theorem AW_zmod_sum (p n : ℕ) (hp : p.Prime) (hn : 1 ≤ n) :
    ((∑ a ∈ range p, a ^ n : ℕ) : ZMod p) = if p - 1 ∣ n then -1 else 0 := by
  have := Fact.mk hp
  push_cast
  have hbij : ∑ a ∈ range p, ((a : ℕ) : ZMod p) ^ n = ∑ x : ZMod p, x ^ n := by
    refine Finset.sum_nbij' (fun a : ℕ => (a : ZMod p)) (fun x : ZMod p => x.val) ?_ ?_ ?_ ?_ ?_
    · intro a _
      exact mem_univ _
    · intro x _
      simp [ZMod.val_lt]
    · intro a ha
      simp only [mem_range] at ha
      exact ZMod.val_cast_of_lt ha
    · intro x _
      exact ZMod.natCast_zmod_val x
    · intro a _
      rfl
  rw [hbij]
  have hmap : (univ : Finset (ZMod p)ˣ).map ⟨((↑) : (ZMod p)ˣ → ZMod p), Units.val_injective⟩ =
      univ \ {0} := by
    ext x
    simp only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      exact u.ne_zero
    · intro hx
      exact ⟨Units.mk0 x hx, rfl⟩
  have h1 : ∑ x ∈ (univ : Finset (ZMod p)ˣ).map ⟨((↑) : (ZMod p)ˣ → ZMod p), Units.val_injective⟩,
      x ^ n = ∑ x : (ZMod p)ˣ, (x : ZMod p) ^ n := Finset.sum_map _ _ _
  rw [hmap, Finset.sum_sdiff_eq_sub (subset_univ _), sum_singleton, zero_pow (by omega),
    sub_zero] at h1
  rw [h1, FiniteField.sum_pow_units, ZMod.card]

theorem AW_key (p n : ℕ) (hp : p.Prime) (hn : 1 ≤ n) :
    p ∣ Nat.stirlingSecond n (p - 1) * (p - 1).factorial ↔ ¬ (p - 1) ∣ n := by
  have := Fact.mk hp
  have hT : ∑ a ∈ range p, a ^ n =
      ∑ k ∈ range (n + 1), Nat.stirlingSecond n k * (k.factorial * p.choose (k + 1)) := by
    simp only [AW_pow_sum n, Finset.sum_comm (s := range p), ← mul_sum, AW_sum_desc]
  have hmod : ((∑ a ∈ range p, a ^ n : ℕ) : ZMod p) =
      ((Nat.stirlingSecond n (p - 1) * (p - 1).factorial : ℕ) : ZMod p) := by
    rw [hT]
    push_cast
    rw [Finset.sum_eq_single (p - 1)]
    · rw [Nat.sub_add_cancel hp.one_le, Nat.choose_self]
      push_cast
      ring
    · intro k _ hk
      have : ((p.choose (k + 1) : ℕ) : ZMod p) = 0 := by
        rcases Nat.lt_or_ge (k + 1) p with h | h
        · rw [ZMod.natCast_eq_zero_iff]
          exact hp.dvd_choose_self (by omega) h
        · rw [Nat.choose_eq_zero_of_lt (by omega)]
          simp
      rw [this]
      ring
    · intro h
      have hn : n < p - 1 := by simp only [mem_range] at h; omega
      rw [Nat.stirlingSecond_eq_zero_of_lt hn]
      simp
  rw [← ZMod.natCast_eq_zero_iff, ← hmod, AW_zmod_sum p n hp hn]
  split_ifs with h
  · simp [h]
  · simp [h]

theorem AW_den (e : ℤ) (he : e = 1 ∨ e = -1) (x k : ℕ) (hk : 0 < k) :
    k = (((e * x : ℤ) : ℚ) / ((k : ℤ) : ℚ)).den ↔ Nat.Coprime x k := by
  have hab : (e * x).natAbs = x := by rcases he with rfl | rfl <;> simp
  rw [← Rat.divInt_eq_div, Rat.divInt_ofNat, Rat.den_mkRat, if_neg hk.ne', hab,
    eq_comm, Nat.div_eq_self]
  simp [hk.ne', Nat.Coprime, Nat.gcd_comm]

theorem AW_comp_dvd (k : ℕ) (hk : 2 ≤ k) (hp : ¬ k.Prime) (h4 : k ≠ 4) : k ∣ (k - 1).factorial := by
  have hk1 : k ≠ 1 := by omega
  set a := k.minFac with ha
  have hap : a.Prime := Nat.minFac_prime hk1
  have ha2 := hap.two_le
  obtain ⟨b, hb⟩ : a ∣ k := Nat.minFac_dvd k
  have hsq : a ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hp
  have hab : a ≤ b := by
    rw [hb, pow_two] at hsq
    exact Nat.le_of_mul_le_mul_left hsq (by omega)
  have hbk : b < k := by
    rw [hb]
    nlinarith
  rcases Nat.lt_or_ge a b with h | h
  · have h1 : a ∣ (b - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
    have h2 : a * b ∣ b.factorial := by
      have : b.factorial = b * (b - 1).factorial := by
        conv_lhs => rw [show b = (b - 1) + 1 by omega]
        rw [Nat.factorial_succ, Nat.sub_add_cancel (by omega)]
      rw [this, mul_comm a b]
      exact mul_dvd_mul_left b h1
    rw [hb]
    exact h2.trans (Nat.factorial_dvd_factorial (by omega))
  · have hba : b = a := by omega
    rw [hba] at hb
    have ha3 : 3 ≤ a := by
      by_contra hc
      have : a = 2 := by omega
      rw [this] at hb
      omega
    have h1 : a ∣ (2 * a - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
    have h2 : a * (2 * a) ∣ (2 * a).factorial := by
      have : (2 * a).factorial = (2 * a) * (2 * a - 1).factorial := by
        conv_lhs => rw [show 2 * a = (2 * a - 1) + 1 by omega]
        rw [Nat.factorial_succ, Nat.sub_add_cancel (by omega)]
      rw [this, mul_comm a (2 * a)]
      exact mul_dvd_mul_left (2 * a) h1
    have h3 : a * a ∣ a * (2 * a) := mul_dvd_mul_left a (Dvd.intro_left 2 rfl)
    rw [hb]
    have h5 : 2 * a + 1 ≤ a * a := by nlinarith
    exact h3.trans (h2.trans (Nat.factorial_dvd_factorial (by omega)))

theorem AW_S3 (m : ℕ) : Nat.stirlingSecond (2 * m + 2) 3 % 2 = 0 := by
  have h : ∀ j, Nat.stirlingSecond (j + 2) 2 % 2 = 1 ∧
      Nat.stirlingSecond (j + 2) 3 % 2 = j % 2 := by
    intro j
    induction j with
    | zero => norm_num [Nat.stirlingSecond]
    | succ j ih =>
      have h2 := Nat.stirlingSecond_succ_succ (j + 2) 1
      have h3 := Nat.stirlingSecond_succ_succ (j + 2) 2
      norm_num only [Nat.reduceAdd] at h2 h3
      have h1 : Nat.stirlingSecond (j + 2) 1 = 1 := by
        simpa [Nat.add_assoc] using Nat.stirlingSecond_one_right (j + 1)
      have e : j + 1 + 2 = j + 2 + 1 := by omega
      rw [e]
      omega
  simpa using (h (2 * m)).2

namespace A290694Proof

theorem main : type_of% @OMA.S_oeis_a290694.main := by
  intro n k hn hev hk
  set x := Nat.stirlingSecond n (k - 1) * Nat.factorial (k - 1) with hx
  have hC : C n k = ((((-1) ^ (n + k + 1) * x : ℤ)) : ℚ) / ((k : ℤ) : ℚ) := by
    unfold C
    rw [hx]
    push_cast
    ring
  have hden : k = (C n k).den ↔ Nat.Coprime x k := by
    rw [hC]
    apply AW_den _ _ x k (by omega)
    rcases neg_one_pow_eq_or ℤ (n + k + 1) with h | h <;> simp [h]
  rw [hden]
  have hmem : k ∈ (clausen n).primeFactors ↔ k < n + 2 ∧ k.Prime ∧ (k - 1) ∣ n := by
    unfold clausen
    rw [Nat.primeFactors_prod (fun p hp => (Finset.mem_filter.1 hp).2.1)]
    simp
  rw [hmem]
  by_cases hp : k.Prime
  · have h2 : Nat.Coprime x k ↔ ¬ k ∣ x := by
      rw [Nat.coprime_comm]
      exact hp.coprime_iff_not_dvd
    refine ⟨?_, h2⟩
    rw [h2]
    have hk' : ¬ k ∣ x ↔ (k - 1) ∣ n := by
      simpa [hx] using not_congr (AW_key k n hp (by omega))
    rw [hk']
    constructor
    · rintro ⟨-, -, h⟩
      exact h
    · intro h
      have := Nat.le_of_dvd (by omega) h
      exact ⟨by omega, hp, h⟩
  · have hdiv : k ∣ x := by
      by_cases h4 : k = 4
      · subst h4
        obtain ⟨m, hm⟩ := hev
        have : n = 2 * (m - 1) + 2 := by omega
        have h3 := AW_S3 (m - 1)
        have hx4 : x = Nat.stirlingSecond (2 * (m - 1) + 2) 3 * 6 := by
          rw [hx, this]
          rfl
        rw [hx4]
        omega
      · exact (AW_comp_dvd k hk hp h4).trans (Dvd.intro_left _ rfl)
    have hnc : ¬ Nat.Coprime x k := by
      intro hc
      have := hc.gcd_eq_one
      rw [Nat.gcd_eq_right hdiv] at this
      omega
    simp [hp, hnc, hdiv]

end A290694Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a290694.main := by
  exact A290694Proof.main

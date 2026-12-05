import OMAStatements.S_mo_92710

-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_mo_92710

private lemma rat_den_dvd_of_mul_eq_int (q : ℚ) (m : ℕ) (z : ℤ)
    (h : (m : ℚ) * q = (z : ℚ)) : q.den ∣ m := by
  have hmul : (((m : ℤ) * q.num : ℤ) : ℚ) = ((z * (q.den : ℤ) : ℤ) : ℚ) := by
    push_cast
    calc
      (m : ℚ) * (q.num : ℚ) = (m : ℚ) * (q * (q.den : ℚ)) := by rw [Rat.mul_den_eq_num]
      _ = ((m : ℚ) * q) * (q.den : ℚ) := by ring
      _ = (z : ℚ) * (q.den : ℚ) := by rw [h]
  have hint : (m : ℤ) * q.num = z * (q.den : ℤ) := Int.cast_injective hmul
  have hnat : m * q.num.natAbs = z.natAbs * q.den := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul] using this
  have hdvd : q.den ∣ m * q.num.natAbs := ⟨z.natAbs, by linarith⟩
  exact q.reduced.symm.dvd_of_dvd_mul_right hdvd

private lemma not_dvd_bernoulli_den {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hk : k ≤ p - 3) :
    ¬ p ∣ (bernoulli k).den := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
  · rw [← two_mul] at hk ⊢
    set S := (Finset.range (2 * m + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * m)
    set D := ∏ q ∈ S, q
    have hS_prime : ∀ q ∈ S, q.Prime := fun q hq => (Finset.mem_filter.mp hq).2.1
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
    have hB : bernoulli (2 * m) = (z : ℚ) - ∑ q ∈ S, (1 : ℚ) / q := by linarith
    let N : ℤ := (D : ℤ) * z - ∑ q ∈ S, ((∏ r ∈ S.erase q, r : ℕ) : ℤ)
    have hEq : (D : ℚ) * bernoulli (2 * m) = (N : ℚ) := by
      rw [hB, mul_sub, Finset.mul_sum]
      simp only [N, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hS_prime q hq).ne_zero
      have hD_eq : D = q * ∏ r ∈ S.erase q, r := (Finset.mul_prod_erase S id hq).symm
      have hD_q : (D : ℚ) = (q : ℚ) * ((∏ r ∈ S.erase q, r : ℕ) : ℚ) := by exact_mod_cast hD_eq
      rw [hD_q]
      field_simp [hq0]
    have hden_dvd : (bernoulli (2 * m)).den ∣ D := rat_den_dvd_of_mul_eq_int _ D N hEq
    intro hpdvd
    have hpD : p ∣ D := dvd_trans hpdvd hden_dvd
    obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpD
    have hq_lt : q < 2 * m + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hqS).1
    have hq_pos : 0 < q := (hS_prime q hqS).pos
    have hp_le_q : p ≤ q := Nat.le_of_dvd hq_pos hpq
    omega
  · by_cases hk1 : k = 1
    · subst hk1
      rw [bernoulli_one]
      intro hdvd
      have hden2 : (-1 / 2 : ℚ).den ∣ 2 :=
        rat_den_dvd_of_mul_eq_int (-1 / 2 : ℚ) 2 (-1) (by norm_num)
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (dvd_trans hdvd hden2)
      omega
    · have hk_gt : 1 < k := by
        rcases hodd with ⟨t, rfl⟩
        omega
      rw [bernoulli_eq_zero_of_odd hodd hk_gt]
      simp only [Rat.den_ofNat]
      intro hdvd
      have := Nat.le_of_dvd Nat.one_pos hdvd
      omega

private lemma faulhaber_range (p n : ℕ) :
    (n + 1 : ℚ) * (∑ j ∈ Finset.range p, (j : ℚ) ^ n) =
      ∑ k ∈ Finset.range (n + 1), ((n + 1).choose k : ℚ) * bernoulli k * (p : ℚ) ^ (n + 1 - k) := by
  have hstep : ∀ j : ℕ, ((Polynomial.bernoulli (n + 1)).eval ((j + 1 : ℕ) : ℚ) -
      (Polynomial.bernoulli (n + 1)).eval (j : ℚ)) = (n + 1 : ℚ) * (j : ℚ) ^ n := by
    intro j
    have h := Polynomial.bernoulli_eval_one_add (n + 1) (j : ℚ)
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h ⊢
    rw [add_comm (j : ℚ) 1, h]
    ring
  have htel : (Polynomial.bernoulli (n + 1)).eval (p : ℚ) -
      (Polynomial.bernoulli (n + 1)).eval (0 : ℚ) =
      (n + 1 : ℚ) * (∑ j ∈ Finset.range p, (j : ℚ) ^ n) := by
    rw [Finset.mul_sum]
    have hsub := Finset.sum_range_sub (fun j => (Polynomial.bernoulli (n + 1)).eval (j : ℚ)) p
    simp only [Nat.cast_zero] at hsub
    rw [← hsub]
    exact Finset.sum_congr rfl fun j _ => hstep j
  rw [← htel, Polynomial.bernoulli_eval_zero, Polynomial.bernoulli_def]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [← Finset.sum_range_reflect]
  have hrew : ∑ k ∈ Finset.range (n + 2),
      bernoulli (n + 1 - (n + 2 - 1 - k)) * ((n + 1).choose (n + 2 - 1 - k) : ℚ) *
        (p : ℚ) ^ (n + 2 - 1 - k) =
      ∑ k ∈ Finset.range (n + 2),
        ((n + 1).choose k : ℚ) * bernoulli k * (p : ℚ) ^ (n + 1 - k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 : n + 2 - 1 - k = n + 1 - k := rfl
    rw [h1, Nat.sub_sub_self hk', Nat.choose_symm hk']
    ring
  rw [hrew, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
    add_sub_cancel_right]

private lemma sum_Icc_dvd_iff_sum_range_dvd {p n : ℕ} (hp : 1 ≤ p) (hn : 2 ≤ n) :
    p ^ 2 ∣ ∑ j ∈ Finset.Icc 1 p, j ^ n ↔ p ^ 2 ∣ ∑ j ∈ Finset.range p, j ^ n := by
  have hset : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0_not_mem : (0 : ℕ) ∉ Finset.Icc 1 p := by simp
  have hsum : ∑ j ∈ Finset.Icc 1 p, j ^ n = (∑ j ∈ Finset.range p, j ^ n) + p ^ n := by
    have h1 := Finset.sum_range_succ (fun j => j ^ n) p
    rw [hset, Finset.sum_insert h0_not_mem, zero_pow (by omega : n ≠ 0), zero_add] at h1
    exact h1
  rw [hsum]
  exact Nat.dvd_add_left (pow_dvd_pow p hn)

private lemma pointwise_iff {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hn2 : 2 ≤ n) (hnp : n ≤ p - 3) :
    (p : ℤ) ∣ (bernoulli n).num ↔ p ^ 2 ∣ ∑ j ∈ Finset.Icc 1 p, j ^ n := by
  rw [sum_Icc_dvd_iff_sum_range_dvd (by omega) hn2]
  set D : ℕ := ∏ k ∈ Finset.range (n + 1), (bernoulli k).den
  have hp_not_dvd_D : ¬ p ∣ D := by
    intro h
    obtain ⟨k, hk, hpk⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    exact not_dvd_bernoulli_den hp hp3 (by have := Finset.mem_range.mp hk; omega) hpk
  have hden_dvd_D : ∀ k ∈ Finset.range (n + 1), (bernoulli k).den ∣ D :=
    fun k hk => Finset.dvd_prod_of_mem (fun k => (bernoulli k).den) hk
  have hmul_D : ∀ k ∈ Finset.range (n + 1),
      (D : ℚ) * bernoulli k = (((D / (bernoulli k).den : ℕ) : ℤ) * (bernoulli k).num : ℚ) := by
    intro k hk
    have hdiv : (D / (bernoulli k).den) * (bernoulli k).den = D :=
      Nat.div_mul_cancel (hden_dvd_D k hk)
    have hDq : (D : ℚ) = ((D / (bernoulli k).den : ℕ) : ℚ) * ((bernoulli k).den : ℚ) := by
      exact_mod_cast hdiv.symm
    rw [hDq, mul_assoc, mul_comm ((bernoulli k).den : ℚ), Rat.mul_den_eq_num]
    push_cast
    rfl
  set S_nat : ℕ := ∑ j ∈ Finset.range p, j ^ n
  set c_n : ℕ := D / (bernoulli n).den
  set R : ℤ := ∑ k ∈ Finset.range n,
    (((n + 1).choose k : ℕ) : ℤ) * (((D / (bernoulli k).den : ℕ) : ℤ) * (bernoulli k).num) *
      (p : ℤ) ^ (n - 1 - k)
  have hQ : ((((D * (n + 1) : ℕ) : ℤ) * (S_nat : ℤ) : ℤ) : ℚ) =
      (((((n + 1) * c_n : ℕ) : ℤ) * (p : ℤ) * (bernoulli n).num + (p : ℤ) ^ 2 * R : ℤ) : ℚ) := by
    have hF := congrArg ((D : ℚ) * ·) (faulhaber_range p n)
    have hS : (S_nat : ℚ) = ∑ j ∈ Finset.range p, (j : ℚ) ^ n := by
      simp [S_nat]
    rw [← hS] at hF
    rw [Finset.sum_range_succ] at hF
    have hchoose : (n + 1).choose n = n + 1 := by
      rw [← Nat.choose_symm (Nat.le_succ n)]
      simp
    have hsub : n + 1 - n = 1 := by omega
    rw [hchoose, hsub, pow_one, mul_add] at hF
    have hlast : (D : ℚ) * (((n + 1 : ℕ) : ℚ) * bernoulli n * (p : ℚ)) =
        ((((n + 1) * c_n : ℕ) : ℤ) * (p : ℤ) * (bernoulli n).num : ℚ) := by
      have hDn := hmul_D n (Finset.mem_range.mpr (Nat.lt_succ_self n))
      calc
        (D : ℚ) * (((n + 1 : ℕ) : ℚ) * bernoulli n * (p : ℚ))
            = ((n + 1 : ℕ) : ℚ) * (p : ℚ) * ((D : ℚ) * bernoulli n) := by ring
        _ = ((n + 1 : ℕ) : ℚ) * (p : ℚ) * (((c_n : ℤ) * (bernoulli n).num : ℚ)) := by rw [hDn]
        _ = ((((n + 1) * c_n : ℕ) : ℤ) * (p : ℤ) * (bernoulli n).num : ℚ) := by push_cast; ring
    have hrest : (D : ℚ) * (∑ k ∈ Finset.range n,
        ((n + 1).choose k : ℚ) * bernoulli k * (p : ℚ) ^ (n + 1 - k)) =
        ((p : ℤ) ^ 2 * R : ℚ) := by
      rw [Finset.mul_sum]
      simp only [R, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hDk := hmul_D k (Finset.mem_range.mpr (by omega))
      have hexp : n + 1 - k = 2 + (n - 1 - k) := by omega
      rw [hexp, pow_add]
      have hDk' : (D : ℚ) * bernoulli k =
          ((D / (bernoulli k).den : ℕ) : ℚ) * ((bernoulli k).num : ℚ) := by
        simpa only [Int.cast_mul, Int.cast_natCast] using hDk
      have hrearr : (D : ℚ) * (((n + 1).choose k : ℚ) * bernoulli k *
            ((p : ℚ) ^ 2 * (p : ℚ) ^ (n - 1 - k))) =
          (p : ℚ) ^ 2 * (((n + 1).choose k : ℚ) * ((D : ℚ) * bernoulli k) *
            (p : ℚ) ^ (n - 1 - k)) := by ring
      rw [hrearr, hDk']
    have hLHS : ((((D * (n + 1) : ℕ) : ℤ) * (S_nat : ℤ) : ℤ) : ℚ) =
        (D : ℚ) * ((n + 1 : ℚ) * (S_nat : ℚ)) := by push_cast; ring
    rw [hLHS, hF, hlast, hrest]
    push_cast
    ring
  have hZ : ((D * (n + 1) : ℕ) : ℤ) * (S_nat : ℤ) =
      (((n + 1) * c_n : ℕ) : ℤ) * (p : ℤ) * (bernoulli n).num + (p : ℤ) ^ 2 * R :=
    Int.cast_injective hQ
  have hp_not_dvd_n1 : ¬ p ∣ n + 1 := by
    intro h
    have := Nat.le_of_dvd (Nat.succ_pos n) h
    omega
  have hp_not_dvd_cn : ¬ p ∣ c_n := by
    intro h
    exact hp_not_dvd_D (dvd_trans h (Nat.div_dvd_of_dvd (hden_dvd_D n (Finset.mem_range.mpr (Nat.lt_succ_self n)))))
  have hcop_Dn1 : (p ^ 2).Coprime (D * (n + 1)) :=
    ((hp.coprime_iff_not_dvd.mpr hp_not_dvd_D).mul_right
      (hp.coprime_iff_not_dvd.mpr hp_not_dvd_n1)).pow_left 2
  have hp_not_dvd_A : ¬ p ∣ (n + 1) * c_n := by
    intro h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hp_not_dvd_n1 h1
    · exact hp_not_dvd_cn h2
  have h1 : p ^ 2 ∣ S_nat ↔ p ^ 2 ∣ (D * (n + 1)) * S_nat :=
    (hcop_Dn1.dvd_mul_left).symm
  have h2 : p ^ 2 ∣ (D * (n + 1)) * S_nat ↔
      ((p : ℤ) ^ 2) ∣ ((D * (n + 1) : ℕ) : ℤ) * (S_nat : ℤ) := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    rfl
  have h3 : ((p : ℤ) ^ 2) ∣ ((D * (n + 1) : ℕ) : ℤ) * (S_nat : ℤ) ↔
      ((p : ℤ) ^ 2) ∣ (((n + 1) * c_n : ℕ) : ℤ) * (p : ℤ) * (bernoulli n).num := by
    rw [hZ]
    exact dvd_add_left (dvd_mul_right ((p : ℤ) ^ 2) R)
  have h4 : ((p : ℤ) ^ 2) ∣ (((n + 1) * c_n : ℕ) : ℤ) * (p : ℤ) * (bernoulli n).num ↔
      (p : ℤ) ∣ (((n + 1) * c_n : ℕ) : ℤ) * (bernoulli n).num := by
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    rw [sq, show (((n + 1) * c_n : ℕ) : ℤ) * (p : ℤ) * (bernoulli n).num =
        (p : ℤ) * ((((n + 1) * c_n : ℕ) : ℤ) * (bernoulli n).num) by ring]
    exact mul_dvd_mul_iff_left hp0
  have h5 : (p : ℤ) ∣ (((n + 1) * c_n : ℕ) : ℤ) * (bernoulli n).num ↔
      (p : ℤ) ∣ (bernoulli n).num := by
    constructor
    · intro h
      have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpz.dvd_or_dvd h with hA | hnum
      · exact False.elim (hp_not_dvd_A (Int.natCast_dvd_natCast.mp hA))
      · exact hnum
    · intro h
      exact dvd_mul_of_dvd_right h _
  exact (h1.trans (h2.trans (h3.trans (h4.trans h5)))).symm

theorem OMA.solution : type_of% @OMA.S_mo_92710.main := by
  intro p hp hp3
  unfold Irregular
  constructor
  · rintro ⟨k, heven, hk2, hkp, hdvd⟩
    exact ⟨k, heven, hk2, hkp, (pointwise_iff hp hp3 hk2 hkp).mp hdvd⟩
  · rintro ⟨n, heven, hn2, hnp, hdvd⟩
    exact ⟨n, heven, hn2, hnp, (pointwise_iff hp hp3 hn2 hnp).mpr hdvd⟩

import OMAStatements.S_mo_271710

open scoped Polynomial

namespace OMA.P_mo_271710

private lemma digits_exist (p : ℕ) [Fact p.Prime] (α : ℤ_[p]) :
    ∃ a : ℕ → ℕ, (∀ i, a i < p) ∧
      ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣
        α - ∑ i ∈ Finset.range k, (a i : ℤ_[p]) * (p : ℤ_[p]) ^ i := by
  let a : ℕ → ℕ := fun i => (α.appr (i + 1) - α.appr i) / p ^ i
  refine ⟨a, ?_, ?_⟩
  · intro i
    have hlt : α.appr (i + 1) < p ^ (i + 1) := α.appr_lt (i + 1)
    have hsub : α.appr (i + 1) - α.appr i < p ^ i * p := by
      refine lt_of_le_of_lt (Nat.sub_le _ _) ?_
      rwa [← pow_succ]
    exact Nat.div_lt_of_lt_mul hsub
  · intro k
    have hsum : ∑ i ∈ Finset.range k, a i * p ^ i = α.appr k := by
      induction k with
      | zero => simp [PadicInt.appr]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hdvd := α.dvd_appr_sub_appr k (k + 1) k.le_succ
        have hmono := α.appr_mono k.le_succ
        dsimp [a]
        rw [Nat.div_mul_cancel hdvd, Nat.add_sub_cancel' hmono]
    have hcast : (∑ i ∈ Finset.range k, (a i : ℤ_[p]) * (p : ℤ_[p]) ^ i) =
        ((α.appr k : ℕ) : ℤ_[p]) := by
      rw [← hsum]
      push_cast
      rfl
    rw [hcast]
    exact Ideal.mem_span_singleton.mp (PadicInt.appr_spec k α)

private lemma poly_eval_ne_zero {P : ℤ[X]} (hPirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    (m : ℤ) : P.eval m ≠ 0 := by
  intro hm
  have hdvd : (Polynomial.X - Polynomial.C m) ∣ P :=
    Polynomial.dvd_iff_isRoot.mpr hm
  rcases hdvd with ⟨Q, hQ⟩
  rcases hPirr.isUnit_or_isUnit hQ with h1 | h2
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit h1
    rw [Polynomial.natDegree_X_sub_C] at hdeg0
    omega
  · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit h2
    have hle : P.natDegree ≤ (Polynomial.X - Polynomial.C m).natDegree + Q.natDegree := by
      rw [hQ]
      exact Polynomial.natDegree_mul_le
    rw [Polynomial.natDegree_X_sub_C, hdeg0] at hle
    omega

private lemma digits_sum_lt {p : ℕ} (hp : p.Prime) {a : ℕ → ℕ} (ha : ∀ i, a i < p) :
    ∀ k : ℕ, ∑ i ∈ Finset.range k, a i * p ^ i < p ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hai : a k ≤ p - 1 := Nat.le_pred_of_lt (ha k)
    have h1 : a k * p ^ k ≤ (p - 1) * p ^ k := Nat.mul_le_mul_right _ hai
    have h2 : p ^ k + (p - 1) * p ^ k = p * p ^ k := by
      have hp1 : 1 ≤ p := hp.one_le
      calc p ^ k + (p - 1) * p ^ k = (1 + (p - 1)) * p ^ k := by ring
        _ = p * p ^ k := by rw [Nat.add_sub_cancel' hp1]
    linarith

private lemma zero_digits_bound (p : ℕ) [Fact p.Prime] (α : ℤ_[p])
    (P : ℤ[X]) (a : ℕ → ℕ) (hPirr : Irreducible P) (hdeg : 2 ≤ P.natDegree)
    (hroot : Polynomial.aeval α P = 0) (ha : ∀ i, a i < p)
    (happ : ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣
      α - ∑ i ∈ Finset.range k, (a i : ℤ_[p]) * (p : ℤ_[p]) ^ i)
    (i₀ h : ℕ) (hz : ∀ i, i₀ ≤ i → i ≤ i₀ + h → a i = 0) :
    p ^ (h + 1) ≤
      (∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).natAbs) *
        p ^ ((P.natDegree - 1) * i₀) := by
  have hp : p.Prime := Fact.out
  let m : ℕ := ∑ i ∈ Finset.range i₀, a i * p ^ i
  have hm_lt : m < p ^ i₀ := digits_sum_lt hp ha i₀
  have hsum_eq : (∑ i ∈ Finset.range (i₀ + h + 1), (a i : ℤ_[p]) * (p : ℤ_[p]) ^ i) =
      (m : ℤ_[p]) := by
    have hm_cast : (m : ℤ_[p]) = ∑ i ∈ Finset.range i₀, (a i : ℤ_[p]) * (p : ℤ_[p]) ^ i := by
      dsimp [m]
      push_cast
      rfl
    rw [hm_cast]
    refine (Finset.sum_subset (Finset.range_mono (by omega : i₀ ≤ i₀ + h + 1))
      fun i hi1 hi2 => ?_).symm
    rw [Finset.mem_range] at hi1 hi2
    rw [hz i (by omega) (by omega), Nat.cast_zero, zero_mul]
  have hdvd_padic : (p : ℤ_[p]) ^ (i₀ + h + 1) ∣ α - (m : ℤ_[p]) := by
    simpa [hsum_eq] using happ (i₀ + h + 1)
  have hdvd_eval : α - (m : ℤ_[p]) ∣ ((P.eval (m : ℤ) : ℤ) : ℤ_[p]) := by
    have hsub := Polynomial.sub_dvd_eval_sub (m : ℤ_[p]) α (P.map (Int.castRingHom ℤ_[p]))
    have hev_m : (P.map (Int.castRingHom ℤ_[p])).eval (m : ℤ_[p]) =
        ((P.eval (m : ℤ) : ℤ) : ℤ_[p]) := by
      rw [Polynomial.eval_map]
      simp
    have hev_a : (P.map (Int.castRingHom ℤ_[p])).eval α = 0 := by
      rw [Polynomial.eval_map]
      exact hroot
    rw [hev_m, hev_a, sub_zero] at hsub
    rw [← neg_sub (m : ℤ_[p]) α, neg_dvd]
    exact hsub
  have hdvd_P : (p : ℤ_[p]) ^ (i₀ + h + 1) ∣ ((P.eval (m : ℤ) : ℤ) : ℤ_[p]) :=
    dvd_trans hdvd_padic hdvd_eval
  have hdvd_int : ((p ^ (i₀ + h + 1) : ℕ) : ℤ) ∣ P.eval (m : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmap : PadicInt.toZModPow (i₀ + h + 1) ((p : ℤ_[p]) ^ (i₀ + h + 1)) = 0 := by
      rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
    rcases hdvd_P with ⟨q, hq⟩
    have hq' := congrArg (PadicInt.toZModPow (i₀ + h + 1)) hq
    rw [map_intCast, map_mul, hmap, zero_mul] at hq'
    exact hq'
  have hne : P.eval (m : ℤ) ≠ 0 := poly_eval_ne_zero hPirr hdeg (m : ℤ)
  have hdvd_nat : p ^ (i₀ + h + 1) ∣ (P.eval (m : ℤ)).natAbs :=
    Int.natCast_dvd.mp hdvd_int
  have hle_abs : p ^ (i₀ + h + 1) ≤ (P.eval (m : ℤ)).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd_nat
  have hbound_int : |P.eval (m : ℤ)| ≤
      (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|) * (p : ℤ) ^ (P.natDegree * i₀) := by
    rw [Polynomial.eval_eq_sum_range]
    calc |∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (m : ℤ) ^ j|
        ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j * (m : ℤ) ^ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * |(m : ℤ)| ^ j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_pow]
      _ ≤ ∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j| * (p : ℤ) ^ (P.natDegree * i₀) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_range] at hj
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hm0 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
          have hmp : (m : ℤ) ≤ (p : ℤ) ^ i₀ := by exact_mod_cast hm_lt.le
          have hp1 : (1 : ℤ) ≤ (p : ℤ) ^ i₀ := by exact_mod_cast Nat.one_le_pow i₀ p hp.pos
          calc |(m : ℤ)| ^ j = (m : ℤ) ^ j := by rw [abs_of_nonneg hm0]
            _ ≤ ((p : ℤ) ^ i₀) ^ j := pow_le_pow_left₀ hm0 hmp j
            _ ≤ ((p : ℤ) ^ i₀) ^ P.natDegree := pow_le_pow_right₀ hp1 (by omega)
            _ = (p : ℤ) ^ (P.natDegree * i₀) := by rw [← pow_mul, mul_comm]
      _ = (∑ j ∈ Finset.range (P.natDegree + 1), |P.coeff j|) * (p : ℤ) ^ (P.natDegree * i₀) :=
          (Finset.sum_mul _ _ _).symm
  have hbound_nat : (P.eval (m : ℤ)).natAbs ≤
      (∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).natAbs) * p ^ (P.natDegree * i₀) := by
    rw [← Int.ofNat_le]
    push_cast
    simpa [Int.natCast_natAbs] using hbound_int
  have hfull : p ^ i₀ * p ^ (h + 1) ≤
      p ^ i₀ * ((∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).natAbs) *
        p ^ ((P.natDegree - 1) * i₀)) := by
    calc p ^ i₀ * p ^ (h + 1) = p ^ (i₀ + h + 1) := by rw [← pow_add, add_assoc]
      _ ≤ (P.eval (m : ℤ)).natAbs := hle_abs
      _ ≤ (∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).natAbs) * p ^ (P.natDegree * i₀) :=
          hbound_nat
      _ = p ^ i₀ * ((∑ j ∈ Finset.range (P.natDegree + 1), (P.coeff j).natAbs) *
            p ^ ((P.natDegree - 1) * i₀)) := by
          have hmul : P.natDegree * i₀ = i₀ + (P.natDegree - 1) * i₀ := by
            calc P.natDegree * i₀ = (1 + (P.natDegree - 1)) * i₀ := by
                  congr 1; omega
              _ = i₀ + (P.natDegree - 1) * i₀ := by ring
          rw [hmul, pow_add]
          ring
  exact Nat.le_of_mul_le_mul_left hfull (pow_pos hp.pos i₀)

end OMA.P_mo_271710

open OMA.P_mo_271710

theorem OMA.solution : type_of% @OMA.S_mo_271710.main := by
  intro p _ α
  exact ⟨digits_exist p α, fun P a hPirr hdeg hroot ha happ i₀ h hz =>
    zero_digits_bound p α P a hPirr hdeg hroot ha happ i₀ h hz⟩

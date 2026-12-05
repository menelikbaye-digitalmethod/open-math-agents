import OMAStatements.S_mo_368219

open PowerSeries OMA.S_mo_368219

namespace OMA.P_mo_368219

abbrev S := PowerSeries ℂ

noncomputable def logD (u : Sˣ) : S := -X * derivative ℂ (u : S) * ((u⁻¹ : Sˣ) : S)

theorem logD_one : logD 1 = 0 := by
  simp [logD, Derivation.map_one_eq_zero]

theorem logD_mul (u v : Sˣ) : logD (u * v) = logD u + logD v := by
  have hu : (u : S) * ((u⁻¹ : Sˣ) : S) = 1 := Units.mul_inv u
  have hv : (v : S) * ((v⁻¹ : Sˣ) : S) = 1 := Units.mul_inv v
  simp only [logD, Units.val_mul, mul_inv_rev, Derivation.leibniz, smul_eq_mul]
  linear_combination (-X * derivative ℂ (v : S) * ((v⁻¹ : Sˣ) : S)) * hu +
    (-X * derivative ℂ (u : S) * ((u⁻¹ : Sˣ) : S)) * hv

noncomputable def logDHom : Sˣ →* Multiplicative S where
  toFun u := Multiplicative.ofAdd (logD u)
  map_one' := by rw [logD_one]; rfl
  map_mul' u v := by rw [logD_mul, ofAdd_add]

theorem logDHom_apply (u : Sˣ) : logDHom u = Multiplicative.ofAdd (logD u) := rfl

theorem logD_prod {ι : Type*} (s : Finset ι) (f : ι → Sˣ) :
    logD (∏ i ∈ s, f i) = ∑ i ∈ s, logD (f i) := by
  have h := map_prod logDHom f s
  simp only [logDHom_apply] at h
  rw [← ofAdd_sum] at h
  exact Multiplicative.ofAdd.injective h

theorem logD_zpow (u : Sˣ) (k : ℤ) : logD (u ^ k) = k • logD u := by
  have h := map_zpow logDHom u k
  simp only [logDHom_apply] at h
  rw [← ofAdd_zsmul] at h
  exact Multiplicative.ofAdd.injective h

theorem coeff_zero_logD (u : Sˣ) : coeff 0 (logD u) = 0 := by
  rw [logD]
  have : -X * derivative ℂ (u : S) * ((u⁻¹ : Sˣ) : S) =
      X * (-(derivative ℂ (u : S) * ((u⁻¹ : Sˣ) : S))) := by ring
  rw [this, coeff_zero_X_mul]

/-! ### The linear factors -/

theorem inv_one_sub_C_mul_X (c : ℂ) : ((1 - C c * X : S))⁻¹ = mk (fun n => c ^ n) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp)]
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [mul_sub, mul_one, ← mul_assoc, map_sub, coeff_succ_mul_X, coeff_mul_C, coeff_mk, coeff_mk,
      coeff_one]
    simp [pow_succ]

theorem coeff_logD_linear (c : ℂ) (n : ℕ) :
    coeff (n + 1) (logD (linearFactor c)) = c ^ (n + 1) := by
  have h1 : ((linearFactor c : Sˣ) : S) = 1 - C c * X := rfl
  have h2 : (((linearFactor c)⁻¹ : Sˣ) : S) = (1 - C c * X)⁻¹ := rfl
  have hd : derivative ℂ (1 - C c * X : S) = -C c := by
    simp [Derivation.leibniz, Derivation.map_one_eq_zero]
  rw [logD, h1, h2, hd, inv_one_sub_C_mul_X]
  have : -X * -C c * mk (fun n => c ^ n) = X * (C c * mk (fun n => c ^ n) : S) := by ring
  rw [this, coeff_succ_X_mul, coeff_C_mul, coeff_mk, pow_succ']

/-! ### The factors `1 - X ^ d` -/

theorem inv_one_sub_X_pow (d : ℕ) (hd : d ≠ 0) :
    ((1 - X ^ d : S))⁻¹ = mk (fun n => if d ∣ n then (1 : ℂ) else 0) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by simp [hd])]
  ext n
  rw [mul_sub, mul_one, map_sub, mul_comm, coeff_X_pow_mul', coeff_mk, coeff_one]
  by_cases hn : n = 0
  · subst hn
    have : ¬ d ≤ 0 := by omega
    simp [this]
  · rw [if_neg hn]
    by_cases hdn : d ≤ n
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hdn
      rw [if_pos hdn, Nat.add_sub_cancel_left, coeff_mk]
      have : d ∣ d + m ↔ d ∣ m := (Nat.dvd_add_right (dvd_refl d))
      by_cases hm : d ∣ m
      · rw [if_pos hm, if_pos (this.2 hm)]; ring
      · rw [if_neg hm, if_neg (fun h => hm (this.1 h))]; ring
    · rw [if_neg hdn]
      have : ¬ d ∣ n := fun h => hdn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
      rw [if_neg this]; ring

theorem coeff_logD_power (d n : ℕ) (hd : d ≠ 0) (hn : n ≠ 0) :
    coeff n (logD (powerFactor d)) = if d ∣ n then (d : ℂ) else 0 := by
  have h1 : ((powerFactor d : Sˣ) : S) = 1 - X ^ d := by
    simp [powerFactor, hd, unitAtOne]
  have h2 : (((powerFactor d)⁻¹ : Sˣ) : S) = (1 - X ^ d)⁻¹ := by
    simp [powerFactor, hd, unitAtOne]
  have hder : derivative ℂ (1 - X ^ d : S) = -((d : S) * X ^ (d - 1)) := by
    simp [Derivation.map_one_eq_zero]
  rw [logD, h1, h2, hder, inv_one_sub_X_pow d hd]
  have hX : (X : S) * X ^ (d - 1) = X ^ d := by
    rw [← pow_succ']; congr 1; omega
  have : -X * -((d : S) * X ^ (d - 1)) * mk (fun n => if d ∣ n then (1 : ℂ) else 0) =
      C (d : ℂ) * (X ^ d * mk (fun n => if d ∣ n then (1 : ℂ) else 0)) := by
    rw [map_natCast, ← hX]; ring
  rw [this, coeff_C_mul, coeff_X_pow_mul']
  by_cases hdn : d ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hdn
    rw [if_pos hdn, Nat.add_sub_cancel_left, coeff_mk]
    have : d ∣ d + m ↔ d ∣ m := (Nat.dvd_add_right (dvd_refl d))
    by_cases hm : d ∣ m
    · rw [if_pos hm, if_pos (this.2 hm)]; ring
    · rw [if_neg hm, if_neg (fun h => hm (this.1 h))]; ring
  · rw [if_neg hdn]
    have : ¬ d ∣ n := fun h => hdn (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
    rw [if_neg this]; ring

/-! ### The two products -/

theorem coeff_logD_euler (a : ℕ → ℤ) (N n : ℕ) (hn : 0 < n) (hnN : n ≤ N) :
    coeff n (logD (eulerPrefix a N)) = ∑ d ∈ n.divisors, (d : ℂ) * (a d : ℂ) := by
  rw [eulerPrefix, logD_prod, map_sum]
  have : ∀ d ∈ Finset.Icc 1 N, coeff n (logD (powerFactor d ^ a d)) =
      if d ∣ n then (d : ℂ) * (a d : ℂ) else 0 := by
    intro d hd
    have hd0 : d ≠ 0 := by simp at hd; omega
    rw [logD_zpow, map_zsmul, coeff_logD_power d n hd0 hn.ne', zsmul_eq_mul]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨_, h⟩; exact ⟨h, hn.ne'⟩
  · rintro ⟨h, _⟩
    have := Nat.le_of_dvd hn h
    have : 0 < d := Nat.pos_of_dvd_of_pos h hn
    exact ⟨⟨by omega, by omega⟩, h⟩

theorem coeff_logD_spectral {I : Type} [Fintype I] (lam : I → ℂ) (n : ℕ) (hn : 0 < n) :
    coeff n (logD (spectral lam)) = powerSum lam n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [spectral, logD_prod, map_sum, powerSum, add_comm]
  exact Finset.sum_congr rfl (fun i _ => coeff_logD_linear (lam i) m)

theorem constantCoeff_eq_one_iff (u : Sˣ) :
    constantCoeff (u : S) = 1 ↔ Units.map (constantCoeff : S →+* ℂ).toMonoidHom u = 1 := by
  rw [Units.ext_iff, Units.coe_map]; rfl

theorem cc_euler (a : ℕ → ℤ) (N : ℕ) : constantCoeff (eulerPrefix a N : S) = 1 := by
  rw [constantCoeff_eq_one_iff, eulerPrefix, map_prod]
  apply Finset.prod_eq_one
  intro d _
  rw [map_zpow]
  have : Units.map (constantCoeff : S →+* ℂ).toMonoidHom (powerFactor d) = 1 := by
    rw [← constantCoeff_eq_one_iff]
    by_cases hd : d = 0
    · simp [powerFactor, hd]
    · simp [powerFactor, hd, unitAtOne]
  rw [this, one_zpow]

theorem cc_spectral {I : Type} [Fintype I] (lam : I → ℂ) : constantCoeff (spectral lam : S) = 1 := by
  rw [constantCoeff_eq_one_iff, spectral, map_prod]
  apply Finset.prod_eq_one
  intro i _
  rw [← constantCoeff_eq_one_iff]
  simp [linearFactor, unitAtOne]

/-! ### Truncations are detected by logarithmic derivatives -/

theorem X_pow_succ_dvd_sub_one_iff (w : Sˣ) (hw : constantCoeff (w : S) = 1) (N : ℕ) :
    (X : S) ^ (N + 1) ∣ (w : S) - 1 ↔ ∀ n ≤ N, coeff n (logD w) = 0 := by
  have hL : (∀ n ≤ N, coeff n (logD w) = 0) ↔ (X : S) ^ (N + 1) ∣ logD w := by
    rw [X_pow_dvd_iff]
    exact ⟨fun h m hm => h m (by omega), fun h n hn => h n (by omega)⟩
  rw [hL]
  have hlog : logD w = (X * derivative ℂ (w : S)) * ((-w⁻¹ : Sˣ) : S) := by
    rw [logD, Units.val_neg]; ring
  have hcancel : (X : S) ^ (N + 1) ∣ X * derivative ℂ (w : S) ↔
      (X : S) ^ N ∣ derivative ℂ (w : S) := by
    rw [pow_succ', mul_dvd_mul_iff_left X_ne_zero]
  rw [hlog, Units.dvd_mul_right, hcancel, X_pow_dvd_iff, X_pow_dvd_iff]
  constructor
  · intro h m hm
    have := h (m + 1) (by omega)
    rw [coeff_derivative]
    rw [map_sub, coeff_one, if_neg (by omega), sub_zero] at this
    rw [this, zero_mul]
  · intro h m hm
    cases m with
    | zero => rw [map_sub, coeff_one, if_pos rfl, coeff_zero_eq_constantCoeff_apply, hw, sub_self]
    | succ m =>
      have := h m (by omega)
      rw [coeff_derivative] at this
      have hne : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      rw [map_sub, coeff_one, if_neg (by omega), sub_zero]
      exact (mul_eq_zero.1 this).resolve_right hne

theorem trunc_iff (u v : Sˣ) (hu : constantCoeff (u : S) = 1) (hv : constantCoeff (v : S) = 1)
    (N : ℕ) :
    (∀ n ≤ N, coeff n (u : S) = coeff n (v : S)) ↔
      (∀ n ≤ N, coeff n (logD u) = coeff n (logD v)) := by
  set w : Sˣ := u * v⁻¹ with hwdef
  have huw : u = w * v := by rw [hwdef, inv_mul_cancel_right]
  have hlog : logD u = logD w + logD v := by rw [huw, logD_mul]
  have hwc : constantCoeff (w : S) = 1 := by
    have : constantCoeff (u : S) = constantCoeff (w : S) * constantCoeff (v : S) := by
      rw [huw, Units.val_mul, map_mul]
    rw [hu, hv, mul_one] at this; exact this.symm
  have h1 : (∀ n ≤ N, coeff n (u : S) = coeff n (v : S)) ↔ (X : S) ^ (N + 1) ∣ (w : S) - 1 := by
    have : (u : S) - v = ((w : S) - 1) * (v : S) := by rw [huw, Units.val_mul]; ring
    rw [← Units.dvd_mul_right (u := v), ← this, X_pow_dvd_iff]
    constructor
    · intro h m hm; rw [map_sub, h m (by omega), sub_self]
    · intro h n hn; exact sub_eq_zero.1 (by rw [← map_sub]; exact h n (by omega))
  rw [h1, X_pow_succ_dvd_sub_one_iff w hwc N, hlog]
  constructor
  · intro h n hn; rw [map_add, h n hn, zero_add]
  · intro h n hn; have := h n hn; rw [map_add] at this; linear_combination this

end OMA.P_mo_368219

open OMA.P_mo_368219

theorem OMA.solution : type_of% @OMA.S_mo_368219.main := by
  intro I _ lam a
  have key : ∀ N, (∀ n ≤ N, coeff n (eulerPrefix a N : S) = coeff n (spectral lam : S)) ↔
      ∀ n, 0 < n → n ≤ N → ∑ d ∈ n.divisors, (d : ℂ) * (a d : ℂ) = powerSum lam n := by
    intro N
    rw [trunc_iff _ _ (cc_euler a N) (cc_spectral lam) N]
    constructor
    · intro h n hn hnN
      have := h n hnN
      rwa [coeff_logD_euler a N n hn hnN, coeff_logD_spectral lam n hn] at this
    · intro h n hnN
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [coeff_zero_logD, coeff_zero_logD]
      · rw [coeff_logD_euler a N n hn hnN, coeff_logD_spectral lam n hn]
        exact h n hn hnN
  have mob := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)
    (f := fun d => (d : ℂ) * (a d : ℂ)) (g := powerSum lam)
  constructor
  · intro h n hn
    have h' : ∀ n > 0, ∑ d ∈ n.divisors, (fun d : ℕ => (d : ℂ) * (a d : ℂ)) d = powerSum lam n :=
      fun n hn => (key n).1 (fun m hm => h n m hm) n hn le_rfl
    exact ((mob.1 h') n hn).symm
  · intro h N n hnN
    have h' := mob.2 (fun n hn => (h n hn).symm)
    exact (key N).2 (fun m hm _ => h' m hm) n hnN


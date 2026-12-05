import OMAStatements.S_oeis_a369083
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

namespace OMA.P_oeis_a369083

open PowerSeries Finset

private noncomputable def evenPart {R : Type*} [Semiring R] (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => if Even n then coeff n F else 0

private noncomputable def oddPart {R : Type*} [Semiring R] (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => if Even n then 0 else coeff n F

private lemma evenPart_add_oddPart {R : Type*} [Semiring R] (F : PowerSeries R) :
    evenPart F + oddPart F = F := by
  ext n; simp only [map_add, evenPart, oddPart, coeff_mk]; split_ifs <;> simp

private lemma evenPart_sub_oddPart (F : PowerSeries ℤ) :
    evenPart F - oddPart F = PowerSeries.mk fun n => (-1 : ℤ) ^ n * coeff n F := by
  ext n
  simp only [map_sub, evenPart, oddPart, coeff_mk]
  split_ifs with h
  · rw [h.neg_one_pow, one_mul, sub_zero]
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]; ring

private lemma coeff_sq_odd_zmod2 (F : PowerSeries (ZMod 2)) (k : ℕ) :
    coeff (2 * k + 1) (F ^ 2) = 0 := by
  rw [sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (f := fun i j => coeff i F * coeff j F)]
  let S1 := (range (2 * k + 2)).filter fun i => i ≤ k
  let S2 := (range (2 * k + 2)).filter fun i => k < i
  have hu : range (2 * k + 2) = S1 ∪ S2 := by
    ext i; simp only [S1, S2, mem_union, mem_filter, mem_range]; omega
  have hd : Disjoint S1 S2 := disjoint_left.mpr fun i h1 h2 => by
    simp only [S1, S2, mem_filter] at h1 h2; omega
  have h12 : ∑ i ∈ S1, coeff i F * coeff (2 * k + 1 - i) F =
      ∑ i ∈ S2, coeff i F * coeff (2 * k + 1 - i) F := by
    refine sum_bij (fun i _ => 2 * k + 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [S1, S2, mem_filter, mem_range] at hi ⊢; omega
    · intro a ha b hb hab; simp only [S1, mem_filter, mem_range] at ha hb; omega
    · intro i hi
      simp only [S2, mem_filter, mem_range] at hi
      exact ⟨2 * k + 1 - i, by simp only [S1, mem_filter, mem_range]; omega, by omega⟩
    · intro i hi
      simp only [S1, mem_filter, mem_range] at hi
      rw [show 2 * k + 1 - (2 * k + 1 - i) = i by omega, mul_comm]
  rw [hu, sum_union hd, h12]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h2 _

private lemma add_sq_zmod2 (F G : PowerSeries (ZMod 2)) : (F + G) ^ 2 = F ^ 2 + G ^ 2 := by
  have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
    ext n; simp only [map_zero]; rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero, map_zero]
  linear_combination (F * G) * h2

private lemma coeff_X_mul_deriv (F : PowerSeries ℚ) (r : ℕ) :
    coeff r (X * derivative ℚ F) = (r : ℚ) * coeff r F := by
  cases r with
  | zero => simp
  | succ r => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

private lemma mul_coeff_pow_mul_X_deriv (F : PowerSeries ℚ) (k r : ℕ) :
    (k : ℚ) * coeff r (F ^ (k - 1) * (X * derivative ℚ F)) = (r : ℚ) * coeff r (F ^ k) := by
  have h1 : (k : PowerSeries ℚ) * (F ^ (k - 1) * (X * derivative ℚ F)) = X * derivative ℚ (F ^ k) := by
    rw [derivative_pow]; ring
  have h2 := congr_arg (coeff r) h1
  rw [show (k : PowerSeries ℚ) = C (k : ℚ) by simp, coeff_C_mul, coeff_X_mul_deriv] at h2
  exact h2

private noncomputable def tCoeff : ℕ → ℤ
  | 0 => 1
  | n + 1 => coeff n ((PowerSeries.mk fun k => if k ≤ n then tCoeff k else 0) ^ 4)

private lemma coeff_pow_congr {R : Type*} [CommSemiring R] {F G : PowerSeries R} :
    ∀ k m : ℕ, (∀ i ≤ m, coeff i F = coeff i G) → coeff m (F ^ k) = coeff m (G ^ k)
  | 0, _, _ => rfl
  | k + 1, m, h => by
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    have hsum : x.1 + x.2 = m := mem_antidiagonal.mp hx
    rw [coeff_pow_congr k x.1 (fun i hi => h i (by omega)), h x.2 (by omega)]

private noncomputable def T_Z : PowerSeries ℤ := PowerSeries.mk tCoeff

private lemma T_Z_eq : T_Z = 1 + X * T_Z ^ 4 := by
  ext n
  cases n with
  | zero => simp [T_Z, tCoeff]
  | succ n =>
    simp only [T_Z, coeff_mk, map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add,
      coeff_succ_X_mul, tCoeff]
    exact coeff_pow_congr 4 n fun i hi => by simp [hi]

private lemma coeff_T_Z_cube (n : ℕ) :
    (4 * n + 3 : ℤ) * coeff n (T_Z ^ 3) = 3 * ((4 * n + 3).choose n : ℤ) := by
  let T : PowerSeries ℚ := T_Z.map (Int.castRingHom ℚ)
  have hT0 : coeff 0 T = 1 := by simp [T, T_Z, tCoeff]
  have hTeq : T = 1 + X * T ^ 4 := by
    have h := congr_arg (PowerSeries.map (Int.castRingHom ℚ)) T_Z_eq
    simpa [T, map_add, map_mul, map_pow, map_one, PowerSeries.map_X] using h
  have hXT4 : X * T ^ 4 = T - 1 := by linear_combination -hTeq
  have hderiv : ((4 : PowerSeries ℚ) - 3 * T) * (X * derivative ℚ T) = T ^ 2 - T := by
    have hd := congr_arg (derivative ℚ) hTeq
    simp only [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, derivative_X,
      derivative_pow, smul_eq_mul, mul_one, show (4 : ℕ) - 1 = 3 by rfl, Nat.cast_ofNat] at hd
    have hmul := congr_arg (fun F => X * T * F) hd
    linear_combination hmul + (T + 4 * (X * derivative ℚ T)) * hXT4
  have hrel1 : ∀ m r : ℕ, 1 ≤ m →
      ((m + 1 : ℕ) : ℚ) * ((m + 4 * r : ℕ) : ℚ) * coeff r (T ^ m) =
        (m : ℚ) * ((m + 1 + 3 * r : ℕ) : ℚ) * coeff r (T ^ (m + 1)) := by
    intro m r hm
    have hmul := congr_arg (fun F => coeff r (T ^ (m - 1) * F)) hderiv
    have h1 : T ^ (m - 1) * (((4 : PowerSeries ℚ) - 3 * T) * (X * derivative ℚ T)) =
        C (4 : ℚ) * (T ^ (m - 1) * (X * derivative ℚ T)) -
          C (3 : ℚ) * (T ^ m * (X * derivative ℚ T)) := by
      have hpow : T ^ (m - 1) * T = T ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm]
      rw [show (4 : PowerSeries ℚ) = C (4 : ℚ) from (map_ofNat C 4).symm,
        show (3 : PowerSeries ℚ) = C (3 : ℚ) from (map_ofNat C 3).symm]
      linear_combination -C (3 : ℚ) * (X * derivative ℚ T) * hpow
    have h2 : T ^ (m - 1) * (T ^ 2 - T) = T ^ (m + 1) - T ^ m := by
      rw [mul_sub, ← pow_add, ← pow_succ, show m - 1 + 2 = m + 1 by omega, Nat.sub_add_cancel hm]
    rw [h1, h2, map_sub, coeff_C_mul, coeff_C_mul, map_sub] at hmul
    have hc1 := mul_coeff_pow_mul_X_deriv T m r
    have hc2 := mul_coeff_pow_mul_X_deriv T (m + 1) r
    rw [Nat.add_sub_cancel] at hc2
    push_cast at hmul hc1 hc2 ⊢
    linear_combination (m : ℚ) * ((m : ℚ) + 1) * hmul - 4 * ((m : ℚ) + 1) * hc1 + 3 * (m : ℚ) * hc2
  have hrel2 : ∀ m r : ℕ, coeff (r + 1) (T ^ (m + 1)) - coeff (r + 1) (T ^ m) = coeff r (T ^ (m + 4)) := by
    intro m r
    have h := congr_arg (fun F => coeff (r + 1) (T ^ m * F)) hXT4
    have hL : T ^ m * (X * T ^ 4) = X * T ^ (m + 4) := by rw [pow_add]; ring
    have hR : T ^ m * (T - 1) = T ^ (m + 1) - T ^ m := by rw [mul_sub, mul_one, ← pow_succ]
    rw [hL, hR, coeff_succ_X_mul, map_sub] at h
    exact h.symm
  have hrec : ∀ m r : ℕ, 1 ≤ m →
      ((r + 1 : ℕ) : ℚ) * ((m + 4 : ℕ) : ℚ) * coeff (r + 1) (T ^ m) =
        (m : ℚ) * ((m + 3 * r + 4 : ℕ) : ℚ) * coeff r (T ^ (m + 4)) := by
    intro m r hm
    have h1 := hrel1 m (r + 1) hm
    have h2 := hrel2 m r
    push_cast at h1 h2 ⊢
    linear_combination h1 + (m : ℚ) * ((m : ℚ) + 3 * r + 4) * h2
  have hclosed : ∀ r m : ℕ, 1 ≤ m →
      ((m + 4 * r : ℕ) : ℚ) * coeff r (T ^ m) = (m : ℚ) * ((m + 4 * r).choose r : ℚ) := by
    intro r
    induction r with
    | zero =>
      intro m _
      have hc0 : coeff 0 (T ^ m) = 1 := by
        rw [coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff, hT0, one_pow]
      simp [hc0]
    | succ r ih =>
      intro m hm
      have hm4 : ((m + 4 : ℕ) : ℚ) ≠ 0 := by positivity
      have hr1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ (mul_ne_zero hr1 hm4)
      have hih := ih (m + 4) (by omega)
      have hstep := hrec m r hm
      have hch : ((m + 4 * (r + 1)).choose (r + 1) : ℚ) * ((r + 1 : ℕ) : ℚ) =
          ((m + 4 * (r + 1)).choose r : ℚ) * ((m + 3 * r + 4 : ℕ) : ℚ) := by
        have h := Nat.choose_succ_right_eq (m + 4 * (r + 1)) r
        rw [show m + 4 * (r + 1) - r = m + 3 * r + 4 by omega] at h
        exact_mod_cast h
      rw [show m + 4 + 4 * r = m + 4 * (r + 1) by omega] at hih
      push_cast at hih hstep hch ⊢
      linear_combination ((m : ℚ) + 4 * (r + 1)) * hstep + (m : ℚ) * ((m : ℚ) + 3 * r + 4) * hih
        - (m : ℚ) * ((m : ℚ) + 4) * hch
  have hq := hclosed n 3 (by norm_num)
  have hmap : coeff n (T ^ 3) = ((coeff n (T_Z ^ 3) : ℤ) : ℚ) := by
    rw [show T ^ 3 = (T_Z ^ 3).map (Int.castRingHom ℚ) by rw [map_pow], coeff_map]
    rfl
  rw [hmap, show 3 + 4 * n = 4 * n + 3 by omega] at hq
  exact_mod_cast hq

private lemma prove_a369083 : type_of% @OMA.S_oeis_a369083.main := by
  intro A hA
  have hZ : A - 1 = X * (evenPart A ^ 2 + 3 * evenPart A * oddPart A + oddPart A ^ 2) := by
    have h4 : (4 : PowerSeries ℤ) * (A - 1) =
        (4 : PowerSeries ℤ) * (X * (evenPart A ^ 2 + 3 * evenPart A * oddPart A + oddPart A ^ 2)) := by
      rw [hA, ← evenPart_sub_oddPart A]
      have hsum := evenPart_add_oddPart A
      linear_combination -5 * X * (evenPart A + oddPart A + A) * hsum
    ext n
    have hn := congr_arg (coeff n) h4
    rw [show (4 : PowerSeries ℤ) = C 4 by simp, coeff_C_mul, coeff_C_mul] at hn
    omega
  let φ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let Abar : PowerSeries (ZMod 2) := A.map φ
  have hAbar : Abar = 1 + X * (evenPart Abar ^ 2 + evenPart Abar * oddPart Abar + oddPart Abar ^ 2) := by
    have h := congr_arg (PowerSeries.map φ) hZ
    have hE : (evenPart A).map φ = evenPart Abar := by
      ext n; simp only [Abar, evenPart, coeff_map, coeff_mk]; split_ifs <;> simp
    have hO : (oddPart A).map φ = oddPart Abar := by
      ext n; simp only [Abar, oddPart, coeff_map, coeff_mk]; split_ifs <;> simp
    simp only [map_sub, map_one, map_mul, PowerSeries.map_X, map_add, map_pow, map_ofNat,
      hE, hO] at h
    have h3 : (3 : PowerSeries (ZMod 2)) = 1 := by
      ext n; rw [← map_ofNat C 3, show (3 : ZMod 2) = 1 by decide, map_one]
    rw [h3, one_mul] at h
    linear_combination h
  let Tbar : PowerSeries (ZMod 2) := T_Z.map φ
  have hTbar : Tbar = 1 + X * Tbar ^ 4 := by
    have h := congr_arg (PowerSeries.map φ) T_Z_eq
    simpa [Tbar, map_add, map_mul, map_pow, map_one, PowerSeries.map_X] using h
  let W : PowerSeries (ZMod 2) := Tbar ^ 4
  have hW_odd : ∀ k : ℕ, coeff (2 * k + 1) W = 0 := fun k => by
    rw [show W = (Tbar ^ 2) ^ 2 by rw [← pow_mul]]
    exact coeff_sq_odd_zmod2 (Tbar ^ 2) k
  have hW_eq : W = 1 + X ^ 4 * W ^ 4 := by
    have h2 : Tbar ^ 2 = 1 + X ^ 2 * W ^ 2 := by
      conv_lhs => rw [hTbar]
      rw [add_sq_zmod2, one_pow, mul_pow]
    calc W = (Tbar ^ 2) ^ 2 := by rw [← pow_mul]
      _ = (1 + X ^ 2 * W ^ 2) ^ 2 := by rw [h2]
      _ = 1 + X ^ 4 * W ^ 4 := by rw [add_sq_zmod2, one_pow, mul_pow, ← pow_mul, ← pow_mul]
  let Bbar : PowerSeries (ZMod 2) := Tbar ^ 3
  have hBbar_exp : Bbar = (1 + X ^ 2 * W ^ 2) + X * (W + X ^ 2 * W ^ 3) := by
    have h2 : (2 : PowerSeries (ZMod 2)) = 0 := by
      ext n; rw [← map_ofNat C 2, show (2 : ZMod 2) = 0 by decide, map_zero]
    have h3 : (3 : PowerSeries (ZMod 2)) = 1 := by
      ext n; rw [← map_ofNat C 3, show (3 : ZMod 2) = 1 by decide, map_one]
    dsimp only [Bbar]
    conv_lhs => rw [hTbar]
    linear_combination (X * W + X ^ 2 * W ^ 2) * h2
  have hmul_even : ∀ F G : PowerSeries (ZMod 2),
      (∀ k, coeff (2 * k + 1) F = 0) → (∀ k, coeff (2 * k + 1) G = 0) →
      ∀ k, coeff (2 * k + 1) (F * G) = 0 := by
    intro F G hF hG k
    rw [coeff_mul]
    refine sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = 2 * k + 1 := mem_antidiagonal.mp hx
    rcases Nat.even_or_odd x.1 with ⟨a, ha⟩ | ⟨a, ha⟩
    · have hb : x.2 = 2 * (k - a) + 1 := by omega
      rw [hb, hG, mul_zero]
    · rw [ha, hF, zero_mul]
  have hX2_even : ∀ k, coeff (2 * k + 1) (X ^ 2 : PowerSeries (ZMod 2)) = 0 := by
    intro k; rw [coeff_X_pow, if_neg (by omega)]
  have hE1_odd : ∀ k, coeff (2 * k + 1) (1 + X ^ 2 * W ^ 2) = 0 := fun k => by
    rw [map_add, coeff_one, if_neg (by omega), zero_add]
    exact hmul_even _ _ hX2_even (fun j => coeff_sq_odd_zmod2 W j) k
  have hO1_odd : ∀ k, coeff (2 * k + 1) (W + X ^ 2 * W ^ 3) = 0 := fun k => by
    rw [map_add, hW_odd, zero_add]
    exact hmul_even _ _ hX2_even (hmul_even _ _ (fun j => coeff_sq_odd_zmod2 W j) hW_odd) k
  have hBbar_E : evenPart Bbar = 1 + X ^ 2 * W ^ 2 := by
    ext n
    rw [hBbar_exp]
    simp only [evenPart, coeff_mk, map_add]
    split_ifs with h
    · rcases h with ⟨k, rfl⟩
      cases k with
      | zero => simp
      | succ k =>
        rw [show (k + 1) + (k + 1) = (2 * k + 1) + 1 by omega, coeff_succ_X_mul, hO1_odd k, add_zero]
    · rcases Nat.not_even_iff_odd.mp h with ⟨k, rfl⟩
      rw [← map_add, hE1_odd k]
  have hBbar_O : oddPart Bbar = X * (W + X ^ 2 * W ^ 3) := by
    have h := evenPart_add_oddPart Bbar
    rw [hBbar_E] at h
    linear_combination h + hBbar_exp
  have hBbar : Bbar = 1 + X * (evenPart Bbar ^ 2 + evenPart Bbar * oddPart Bbar + oddPart Bbar ^ 2) := by
    have hEsq : evenPart Bbar ^ 2 = W := by
      rw [hBbar_E, add_sq_zmod2, one_pow, mul_pow, ← pow_mul, ← pow_mul, ← hW_eq]
    have hOeq : oddPart Bbar = X * W * evenPart Bbar := by
      rw [hBbar_O, hBbar_E]; ring
    have hOsq : oddPart Bbar ^ 2 = X ^ 2 * W ^ 3 := by
      rw [hOeq, mul_pow, mul_pow, hEsq]; ring
    rw [hEsq, hOsq, hOeq,
      show evenPart Bbar * (X * W * evenPart Bbar) = X * W * evenPart Bbar ^ 2 by ring,
      hEsq, hBbar_exp]
    ring
  have hAB : ∀ n : ℕ, coeff n Abar = coeff n Bbar := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        have h1 := congr_arg (coeff 0) hAbar
        have h2 := congr_arg (coeff 0) hBbar
        simp at h1 h2
        rw [coeff_zero_eq_constantCoeff, h1, h2]
      | succ n =>
        have h1 := congr_arg (coeff (n + 1)) hAbar
        have h2 := congr_arg (coeff (n + 1)) hBbar
        simp only [map_add, coeff_one, Nat.succ_ne_zero, if_false, zero_add,
          coeff_succ_X_mul] at h1 h2
        have hE : ∀ i ≤ n, coeff i (evenPart Abar) = coeff i (evenPart Bbar) := by
          intro i hi; simp only [evenPart, coeff_mk]; split_ifs
          · exact ih i (by omega)
          · rfl
        have hO : ∀ i ≤ n, coeff i (oddPart Abar) = coeff i (oddPart Bbar) := by
          intro i hi; simp only [oddPart, coeff_mk]; split_ifs
          · rfl
          · exact ih i (by omega)
        have hEO : coeff n (evenPart Abar * oddPart Abar) = coeff n (evenPart Bbar * oddPart Bbar) := by
          rw [coeff_mul, coeff_mul]
          refine sum_congr rfl fun x hx => ?_
          have hsum := mem_antidiagonal.mp hx
          rw [hE x.1 (by omega), hO x.2 (by omega)]
        rw [h1, h2, coeff_pow_congr 2 n hE, hEO, coeff_pow_congr 2 n hO]
  intro n
  have hmod : ((coeff n A : ℤ) : ZMod 2) = ((4 * n + 3).choose n : ZMod 2) := by
    have h1 := hAB n
    have hA' : coeff n Abar = ((coeff n A : ℤ) : ZMod 2) := by simp [Abar, φ]
    have hB' : coeff n Bbar = ((coeff n (T_Z ^ 3) : ℤ) : ZMod 2) := by
      rw [show Bbar = (T_Z ^ 3).map φ by rw [map_pow], coeff_map]; rfl
    have h3 := congr_arg (Int.castRingHom (ZMod 2)) (coeff_T_Z_cube n)
    have h4n3 : ((4 * n + 3 : ℤ) : ZMod 2) = 1 := by
      rw [show (4 * (n : ℤ) + 3) = 2 * (2 * n + 1) + 1 by ring]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
        show (2 : ZMod 2) = 0 by decide, zero_mul, zero_add]
    have h3' : ((3 : ℤ) : ZMod 2) = 1 := by decide
    simp only [map_mul, eq_intCast] at h3
    rw [h4n3, h3', one_mul, one_mul] at h3
    rw [← hA', h1, hB', h3]
    simp
  have hdvd : (2 : ℤ) ∣ coeff n A - ((4 * n + 3).choose n : ℤ) := by
    have h0 : ((coeff n A - ((4 * n + 3).choose n : ℤ) : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, hmod, sub_self]
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
  omega

end OMA.P_oeis_a369083

theorem OMA.solution : type_of% @OMA.S_oeis_a369083.main :=
  OMA.P_oeis_a369083.prove_a369083

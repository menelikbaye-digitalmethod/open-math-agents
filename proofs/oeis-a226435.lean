import OMAStatements.S_oeis_a226435

/-! Proof of OMA.S_oeis_a226435.main (Bala e.g.f. for A226435), via the Entringer recursion obtained by deleting the last entry. -/

namespace OMA.S_oeis_a226435

open PowerSeries Nat

open Finset

theorem d_sin : d⁄dX ℚ (sin ℚ) = cos ℚ := by
  ext n
  rw [coeff_derivative]
  simp only [sin, cos, coeff_mk]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : ¬ Even (k + k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, by ring⟩
    have h2 : Even (k + k) := ⟨k, rfl⟩
    rw [if_neg h1, if_pos h2, show (k + k + 1) / 2 = (k + k) / 2 by omega]
    simp only [eq_ratCast, Rat.cast_id]
    rw [Nat.factorial_succ]; push_cast
    field_simp
  · have h1 : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    have h2 : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
    rw [if_pos h1, if_neg h2, zero_mul]

theorem d_cos : d⁄dX ℚ (cos ℚ) = -sin ℚ := by
  ext n
  rw [coeff_derivative, map_neg]
  simp only [sin, cos, coeff_mk]
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h1 : ¬ Even (k + k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, by ring⟩
    have h2 : Even (k + k) := ⟨k, rfl⟩
    rw [if_neg h1, if_pos h2]; simp
  · have h1 : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    have h2 : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
    rw [if_pos h1, if_neg h2, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
      show (2 * k + 1) / 2 = k by omega]
    simp only [eq_ratCast, Rat.cast_id]
    rw [Nat.factorial_succ (2 * k + 1)]; push_cast
    field_simp
    ring

theorem cc_cos : constantCoeff (cos ℚ) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [cos]

theorem cc_sin : constantCoeff (sin ℚ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [sin]

theorem sin_sq_add_cos_sq : sin ℚ ^ 2 + cos ℚ ^ 2 = 1 := by
  apply derivative.ext
  · rw [map_add, derivative_pow, derivative_pow, d_sin, d_cos, derivative_one]; ring
  · simp [cc_sin, cc_cos]

theorem cos_mul_inv : cos ℚ * (cos ℚ)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [cc_cos]; norm_num)

/-- `sec + tan`. -/
noncomputable def S : PowerSeries ℚ := (1 + sin ℚ) * (cos ℚ)⁻¹

theorem two_dS : 2 * d⁄dX ℚ S = 1 + S ^ 2 := by
  have hc := cos_mul_inv
  have hsc := sin_sq_add_cos_sq
  have hd : d⁄dX ℚ S = cos ℚ * (cos ℚ)⁻¹ + (1 + sin ℚ) * (sin ℚ * ((cos ℚ)⁻¹) ^ 2) := by
    rw [S, Derivation.leibniz, derivative_inv', map_add, derivative_one, d_sin, d_cos]
    simp only [smul_eq_mul]; ring
  rw [hd, S]
  linear_combination (1 - cos ℚ * (cos ℚ)⁻¹) * hc + ((cos ℚ)⁻¹) ^ 2 * hsc

/-- `n!` times the `n`-th coefficient. -/
noncomputable def e (f : PowerSeries ℚ) (n : ℕ) : ℚ := (n ! : ℚ) * coeff n f

theorem e_succ (f : PowerSeries ℚ) (n : ℕ) : e f (n + 1) = e (d⁄dX ℚ f) n := by
  rw [e, e, coeff_derivative, Nat.factorial_succ]; push_cast; ring

theorem e_mul (f g : PowerSeries ℚ) (n : ℕ) :
    e (f * g) n = ∑ p ∈ range (n + 1), (n.choose p : ℚ) * e f p * e g (n - p) := by
  rw [e, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hp)
  simp only [e]
  rw [Nat.choose_eq_factorial_div_factorial hp, Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hp)
    (by positivity)]
  push_cast
  field_simp

theorem e_add (f g : PowerSeries ℚ) (n : ℕ) : e (f + g) n = e f n + e g n := by
  simp [e, mul_add]

theorem e_sin_succ (n : ℕ) : e (sin ℚ) (n + 1) = e (cos ℚ) n := by rw [e_succ, d_sin]

theorem e_cos_succ (n : ℕ) : e (cos ℚ) (n + 1) = - e (sin ℚ) n := by
  rw [e_succ, d_cos]; simp [e]

theorem pascal (f : ℕ → ℚ) (k : ℕ) :
    ∑ q ∈ range (k + 2), ((k + 1).choose q : ℚ) * f q =
      ∑ q ∈ range (k + 1), (k.choose q : ℚ) * f q +
        ∑ q ∈ range (k + 1), (k.choose q : ℚ) * f (q + 1) := by
  have h1 : ∑ q ∈ range (k + 2), (k.choose q : ℚ) * f q =
      ∑ q ∈ range (k + 1), (k.choose q : ℚ) * f q := by
    rw [sum_range_succ, Nat.choose_succ_self]; simp
  rw [← h1, sum_range_succ' _ (k + 1), sum_range_succ' (fun q => (k.choose q : ℚ) * f q) (k + 1)]
  simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib, Nat.choose_zero_right]
  ring

/-- Closed form of the Entringer numbers through `cos`, `sin` and `sec`. -/
noncomputable def Ent (n k : ℕ) : ℚ :=
  ∑ p ∈ range (n - k + 1), ((n - k).choose p : ℚ) * (e (cos ℚ) p * e (cos ℚ)⁻¹ (n - p)) +
    ∑ q ∈ range (k + 1), (k.choose q : ℚ) * (e (sin ℚ) q * e (cos ℚ)⁻¹ (n - q))

theorem e_one_succ (n : ℕ) : e 1 (n + 1) = 0 := by simp [e, coeff_one]

theorem e_zero_sin : e (sin ℚ) 0 = 0 := by
  simp [e, coeff_zero_eq_constantCoeff_apply, cc_sin]

theorem Ent_zero (n : ℕ) : Ent (n + 1) 0 = 0 := by
  have h := e_mul (cos ℚ) (cos ℚ)⁻¹ (n + 1)
  rw [cos_mul_inv, e_one_succ] at h
  simp only [Ent, Nat.sub_zero, zero_add, sum_range_one, Nat.choose_zero_right, e_zero_sin]
  simp only [mul_assoc] at h
  linarith [h]

theorem Ent_rec (n k : ℕ) (hk : k ≤ n) : Ent (n + 1) (k + 1) = Ent (n + 1) k + Ent n (n - k) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + k := ⟨n - k, by omega⟩
  have h1 : N + k + 1 - (k + 1) = N := by omega
  have h2 : N + k + 1 - k = N + 1 := by omega
  have h3 : N + k - (N + k - k) = k := by omega
  have h4 : N + k - k = N := by omega
  have h5 : N + k - N = k := by omega
  simp only [Ent, h1, h2, h4, h5]
  rw [pascal (fun q => e (sin ℚ) q * e (cos ℚ)⁻¹ (N + k + 1 - q)) k,
    pascal (fun p => e (cos ℚ) p * e (cos ℚ)⁻¹ (N + k + 1 - p)) N]
  have hA : ∀ q, e (sin ℚ) (q + 1) * e (cos ℚ)⁻¹ (N + k + 1 - (q + 1)) =
      e (cos ℚ) q * e (cos ℚ)⁻¹ (N + k - q) := by
    intro q; rw [e_sin_succ, show N + k + 1 - (q + 1) = N + k - q by omega]
  have hB : ∀ p, e (cos ℚ) (p + 1) * e (cos ℚ)⁻¹ (N + k + 1 - (p + 1)) =
      -(e (sin ℚ) p * e (cos ℚ)⁻¹ (N + k - p)) := by
    intro p; rw [e_cos_succ, show N + k + 1 - (p + 1) = N + k - p by omega]; ring
  simp only [hA, hB, mul_neg, sum_neg_distrib]
  ring

theorem Ent_diag (n : ℕ) : Ent n n = e S n := by
  have h := e_mul (sin ℚ) (cos ℚ)⁻¹ n
  simp only [Ent, Nat.sub_self, zero_add, sum_range_one, Nat.choose_zero_right, Nat.cast_one,
    one_mul, Nat.sub_zero]
  simp only [mul_assoc] at h
  rw [← h, S, add_mul, one_mul, e_add]
  simp [e, coeff_zero_eq_constantCoeff_apply, cc_cos]

/-- prefix sums -/
theorem Ent_prefix (n v : ℕ) (hv : v ≤ n + 1) :
    Ent (n + 1) v = ∑ t ∈ range v, Ent n (n - t) := by
  induction v with
  | zero => simp [Ent_zero]
  | succ v ih => rw [Ent_rec n v (by omega), ih (by omega), sum_range_succ]

/-- suffix sums -/
theorem Ent_suffix (n v : ℕ) (hv : v ≤ n + 1) :
    Ent (n + 1) (n + 1 - v) = ∑ u ∈ Ico v (n + 1), Ent n u := by
  obtain ⟨d, hd, rfl⟩ : ∃ d, d ≤ n + 1 ∧ v = n + 1 - d := ⟨n + 1 - v, by omega, by omega⟩
  clear hv
  induction d with
  | zero => simp [Ent_zero]
  | succ d ih =>
    have e1 : n + 1 - (n + 1 - (d + 1)) = d + 1 := by omega
    have e2 : n + 1 - (n + 1 - d) = d := by omega
    rw [e1, Ent_rec n d (by omega)]
    have ih' := ih (by omega)
    rw [e2] at ih'
    rw [ih', show n + 1 - (d + 1) = n - d by omega, show n + 1 - d = n - d + 1 by omega,
      Finset.sum_eq_sum_Ico_succ_bot (show n - d < n + 1 by omega)]
    ring

/-! ### Combinatorics: removing the last entry -/

/-- The word of a permutation, as a function on `ℕ`. -/
def w {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) : ℕ := if h : i < n then (σ ⟨i, h⟩ : ℕ) else 0

/-- Number of interior between-positions of a word of length `n`. -/
def cnt (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((range n).filter (fun i => 1 ≤ i ∧ i + 1 < n ∧
    ((f (i - 1) < f i ∧ f i < f (i + 1)) ∨ (f (i + 1) < f i ∧ f i < f (i - 1))))).card

theorem w_fin {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) : w σ x.val = (σ x : ℕ) := by
  simp [w, x.isLt]

theorem card_betweenSet {n : ℕ} (σ : Equiv.Perm (Fin n)) : (betweenSet σ).card = cnt (w σ) n := by
  unfold betweenSet cnt
  refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    obtain ⟨j, k, hj, hk, h⟩ := hi
    simp only [mem_filter, mem_range]
    have ej : i.val - 1 = j.val := by omega
    refine ⟨i.isLt, by omega, by omega, ?_⟩
    rw [ej, hk, w_fin, w_fin, w_fin]
    simp only [Fin.lt_def] at h; exact h
  · intro a _ b _ h; exact Fin.ext h
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    obtain ⟨hn, h1, h2, h⟩ := hi
    refine ⟨⟨i, hn⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨⟨i - 1, by omega⟩, ⟨i + 1, h2⟩, by simp; omega, rfl, ?_⟩
    have e1 : ((σ ⟨i - 1, by omega⟩ : Fin n) : ℕ) = w σ (i - 1) := (w_fin σ ⟨i - 1, by omega⟩).symm
    have e2 : ((σ ⟨i, hn⟩ : Fin n) : ℕ) = w σ i := (w_fin σ ⟨i, hn⟩).symm
    have e3 : ((σ ⟨i + 1, h2⟩ : Fin n) : ℕ) = w σ (i + 1) := (w_fin σ ⟨i + 1, h2⟩).symm
    simp only [Fin.lt_def]
    rw [e1, e2, e3]; exact h

/-- Append the value `v` and shift the old values `≥ v` up by one. -/
def extF {m : ℕ} (v : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) : Fin (m + 1) → Fin (m + 1) :=
  Fin.lastCases v (fun i => v.succAbove (τ i))

theorem extF_inj {m : ℕ} (v : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    Function.Injective (extF v τ) := by
  intro x y h
  induction x using Fin.lastCases with
  | last =>
    induction y using Fin.lastCases with
    | last => rfl
    | cast j =>
      simp only [extF, Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact absurd h.symm (Fin.succAbove_ne v _)
  | cast i =>
    induction y using Fin.lastCases with
    | last =>
      simp only [extF, Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact absurd h (Fin.succAbove_ne v _)
    | cast j =>
      simp only [extF, Fin.lastCases_castSucc] at h
      rw [τ.injective (Fin.succAbove_right_injective h)]

noncomputable def ext {m : ℕ} (v : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (extF_inj v τ))

theorem ext_last {m : ℕ} (v : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    ext v τ (Fin.last m) = v := by
  simp [ext, extF]

theorem ext_castSucc {m : ℕ} (v : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (i : Fin m) :
    ext v τ i.castSucc = v.succAbove (τ i) := by
  simp [ext, extF]

theorem ext_pair_inj (m : ℕ) :
    Function.Injective (fun p : Fin (m + 1) × Equiv.Perm (Fin m) => ext p.1 p.2) := by
  rintro ⟨v, τ⟩ ⟨v', τ'⟩ h
  simp only at h
  have hv : v = v' := by
    have := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) => σ (Fin.last m)) h
    simpa [ext_last] using this
  subst hv
  have : τ = τ' := by
    ext i
    have := congrArg (fun σ : Equiv.Perm (Fin (m + 1)) => σ i.castSucc) h
    simp only [ext_castSucc] at this
    rw [Fin.succAbove_right_injective this]
  rw [this]

theorem ext_pair_bij (m : ℕ) :
    Function.Bijective (fun p : Fin (m + 1) × Equiv.Perm (Fin m) => ext p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨ext_pair_inj m, ?_⟩
  simp [Fintype.card_perm, Nat.factorial_succ]

theorem sum_perm_succ (m : ℕ) (F : Equiv.Perm (Fin (m + 1)) → ℚ) :
    ∑ σ, F σ = ∑ v : Fin (m + 1), ∑ τ : Equiv.Perm (Fin m), F (ext v τ) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.ofBijective _ (ext_pair_bij m)) _ _ (fun _ => rfl)).symm

theorem w_ext_lt {m : ℕ} (v : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (i : ℕ) (h : i < m) :
    w (ext v τ) i = (v.succAbove (τ ⟨i, h⟩) : ℕ) := by
  have : (⟨i, by omega⟩ : Fin (m + 1)) = (⟨i, h⟩ : Fin m).castSucc := rfl
  simp only [w, dif_pos (show i < m + 1 by omega), this, ext_castSucc]

theorem w_ext_m {m : ℕ} (v : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) : w (ext v τ) m = v := by
  have : (⟨m, by omega⟩ : Fin (m + 1)) = Fin.last m := rfl
  simp only [w, dif_pos (show m < m + 1 by omega), this, ext_last]

theorem w_lt {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : ℕ) (h : i < m) : w τ i = (τ ⟨i, h⟩ : ℕ) := by
  simp [w, h]

theorem ext_lt_iff {m : ℕ} (v : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (i j : ℕ) (hi : i < m)
    (hj : j < m) : w (ext v τ) i < w (ext v τ) j ↔ w τ i < w τ j := by
  rw [w_ext_lt v τ i hi, w_ext_lt v τ j hj, w_lt τ i hi, w_lt τ j hj, ← Fin.lt_def,
    ← Fin.lt_def, Fin.succAbove_lt_succAbove_iff]

theorem ext_lt_v {m : ℕ} (v : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (i : ℕ) (hi : i < m) :
    w (ext v τ) i < v ↔ w τ i < v := by
  rw [w_ext_lt v τ i hi, w_lt τ i hi, ← Fin.lt_def, Fin.succAbove_lt_iff_castSucc_lt,
    Fin.lt_def, Fin.val_castSucc]

theorem v_lt_ext {m : ℕ} (v : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (i : ℕ) (hi : i < m) :
    (v : ℕ) < w (ext v τ) i ↔ (v : ℕ) ≤ w τ i := by
  rw [w_ext_lt v τ i hi, w_lt τ i hi, ← Fin.lt_def, Fin.lt_succAbove_iff_le_castSucc,
    Fin.le_iff_val_le_val, Fin.val_castSucc]

theorem w_ne {m : ℕ} (τ : Equiv.Perm (Fin m)) (i j : ℕ) (hi : i < m) (hj : j < m) (hij : i ≠ j) :
    w τ i ≠ w τ j := by
  rw [w_lt τ i hi, w_lt τ j hj]
  intro h
  have := τ.injective (Fin.ext h)
  simp at this; exact hij this

theorem cnt_ext (k : ℕ) (v : Fin (k + 3)) (τ : Equiv.Perm (Fin (k + 2))) :
    cnt (w (ext v τ)) (k + 3) = cnt (w τ) (k + 2) +
      (if (w τ k < w τ (k + 1) ↔ w τ (k + 1) < v) then 1 else 0) := by
  unfold cnt
  rw [Finset.range_add_one, filter_insert, if_neg (by omega), Finset.range_add_one]
  conv_rhs => rw [filter_insert, if_neg (by omega)]
  rw [filter_insert]
  have hcongr : (range (k + 1)).filter (fun i => 1 ≤ i ∧ i + 1 < k + 3 ∧
      ((w (ext v τ) (i - 1) < w (ext v τ) i ∧ w (ext v τ) i < w (ext v τ) (i + 1)) ∨
        (w (ext v τ) (i + 1) < w (ext v τ) i ∧ w (ext v τ) i < w (ext v τ) (i - 1)))) =
      (range (k + 1)).filter (fun i => 1 ≤ i ∧ i + 1 < k + 2 ∧
      ((w τ (i - 1) < w τ i ∧ w τ i < w τ (i + 1)) ∨
        (w τ (i + 1) < w τ i ∧ w τ i < w τ (i - 1)))) := by
    apply filter_congr
    intro i hi
    rw [mem_range] at hi
    rw [ext_lt_iff v τ (i - 1) i (by omega) (by omega), ext_lt_iff v τ i (i + 1) (by omega) (by omega),
      ext_lt_iff v τ (i + 1) i (by omega) (by omega), ext_lt_iff v τ i (i - 1) (by omega) (by omega)]
    constructor <;> rintro ⟨h1, _, h3⟩ <;> exact ⟨h1, by omega, h3⟩
  rw [hcongr]
  have hab := w_ne τ k (k + 1) (by omega) (by omega) (by omega)
  have e1 := ext_lt_iff v τ k (k + 1) (by omega) (by omega)
  have e2 := ext_lt_iff v τ (k + 1) k (by omega) (by omega)
  have e3 := ext_lt_v v τ (k + 1) (by omega)
  have e4 := v_lt_ext v τ (k + 1) (by omega)
  have hm := w_ext_m v τ
  have key : (1 ≤ k + 1 ∧ k + 1 + 1 < k + 3 ∧
      ((w (ext v τ) (k + 1 - 1) < w (ext v τ) (k + 1) ∧ w (ext v τ) (k + 1) < w (ext v τ) (k + 1 + 1)) ∨
        (w (ext v τ) (k + 1 + 1) < w (ext v τ) (k + 1) ∧ w (ext v τ) (k + 1) < w (ext v τ) (k + 1 - 1))))
      ↔ (w τ k < w τ (k + 1) ↔ w τ (k + 1) < v) := by
    have hm' : w (ext v τ) (k + 1 + 1) = v := hm
    rw [show k + 1 - 1 = k by omega, hm', e1, e2, e3, e4]
    omega
  by_cases hc : (w τ k < w τ (k + 1) ↔ w τ (k + 1) < v)
  · rw [if_pos (key.mpr hc), if_pos hc, card_insert_of_notMem (by simp)]
  · rw [if_neg (fun h => hc (key.mp h)), if_neg hc, add_zero]

/-! ### Counting by the state of the last two entries -/

/-- Number of permutations of length `k + 2` ending at value `u`, with last step up iff `up`,
and with exactly `j` between-positions. -/
noncomputable def C (k u : ℕ) (up : Bool) (j : ℕ) : ℚ :=
  ∑ τ : Equiv.Perm (Fin (k + 2)),
    if (w τ (k + 1) = u ∧ decide (w τ k < w τ (k + 1)) = up ∧ cnt (w τ) (k + 2) = j) then 1 else 0

theorem w_lt_bound {m : ℕ} (τ : Equiv.Perm (Fin m)) (i : ℕ) (h : i < m) : w τ i < m := by
  rw [w_lt τ i h]; exact (τ ⟨i, h⟩).isLt

theorem partition (k j : ℕ) (A : ℕ → Bool → Prop) [∀ u b, Decidable (A u b)] :
    ∑ τ : Equiv.Perm (Fin (k + 2)),
      (if (A (w τ (k + 1)) (decide (w τ k < w τ (k + 1))) ∧ cnt (w τ) (k + 2) = j) then 1 else 0 : ℚ)
      = ∑ u ∈ range (k + 2), ∑ up : Bool, if A u up then C k u up j else 0 := by
  have h1 : ∀ u up, (if A u up then C k u up j else 0) = ∑ τ : Equiv.Perm (Fin (k + 2)),
      (if (A u up ∧ (w τ (k + 1) = u ∧ decide (w τ k < w τ (k + 1)) = up ∧
        cnt (w τ) (k + 2) = j)) then 1 else 0 : ℚ) := by
    intro u up
    by_cases hA : A u up
    · simp only [hA, if_true, true_and, C]
    · simp only [hA, if_false, false_and, sum_const_zero]
  simp only [h1]
  rw [Finset.sum_comm]
  conv_rhs => arg 2; ext u; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_eq_single (decide (w τ k < w τ (k + 1)))]
  · rw [Finset.sum_eq_single (w τ (k + 1))]
    · by_cases h : A (w τ (k + 1)) (decide (w τ k < w τ (k + 1))) ∧ cnt (w τ) (k + 2) = j
      · rw [if_pos h, if_pos ⟨h.1, rfl, rfl, h.2⟩]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.2.2⟩)]
    · intro u _ hu
      rw [if_neg (fun h' => hu h'.2.1.symm)]
    · intro h; exact absurd (mem_range.mpr (w_lt_bound τ (k + 1) (by omega))) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [if_neg (fun h' => hb h'.2.2.1.symm)]
  · intro h; exact absurd (mem_univ _) h

theorem C_succ (k v : ℕ) (hv : v < k + 3) (up' : Bool) (j' : ℕ) :
    C (k + 1) v up' j' = ∑ τ : Equiv.Perm (Fin (k + 2)),
      (if (decide (w τ (k + 1) < v) = up' ∧ cnt (w τ) (k + 2) +
        (if (w τ k < w τ (k + 1) ↔ w τ (k + 1) < v) then 1 else 0) = j') then 1 else 0 : ℚ) := by
  unfold C
  refine (sum_perm_succ (k + 2) _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_eq_single (⟨v, hv⟩ : Fin (k + 3))]
  · have hm : w (ext (⟨v, hv⟩ : Fin (k + 3)) τ) (k + 1 + 1) = v := w_ext_m _ τ
    have hc := cnt_ext k ⟨v, hv⟩ τ
    have e3 := ext_lt_v (⟨v, hv⟩ : Fin (k + 3)) τ (k + 1) (by omega)
    have hc' : cnt (w (ext (⟨v, hv⟩ : Fin (k + 3)) τ)) (k + 1 + 2) = cnt (w τ) (k + 2) +
        (if (w τ k < w τ (k + 1) ↔ w τ (k + 1) < v) then 1 else 0) := hc
    have e3' : w (ext (⟨v, hv⟩ : Fin (k + 3)) τ) (k + 1) < v ↔ w τ (k + 1) < v := e3
    rw [hm, hc']
    simp only [true_and, e3']
  · intro b _ hb
    have hm : w (ext b τ) (k + 1 + 1) = b := w_ext_m b τ
    rw [hm, if_neg]
    intro h; exact hb (Fin.ext h.1)
  · intro h; exact absurd (mem_univ _) h

theorem base_card (u : ℕ) (b : Bool) (j : ℕ) : C 0 u b j =
    (((univ : Finset (Equiv.Perm (Fin 2))).filter (fun τ =>
      w τ 1 = u ∧ decide (w τ 0 < w τ 1) = b ∧ cnt (w τ) 2 = j)).card : ℚ) := by
  unfold C; rw [Finset.sum_boole]

theorem eS0 : e S 0 = 1 := by
  simp [e, S, coeff_zero_eq_constantCoeff_apply, constantCoeff_inv, cc_cos, cc_sin]

theorem Ent11 : Ent 1 1 = 1 := by
  rw [Ent_rec 0 0 le_rfl, Ent_zero, Nat.sub_self, Ent_diag, eS0, zero_add]

theorem Ent21 : Ent 2 1 = 1 := by
  rw [Ent_rec 1 0 (by norm_num), Ent_zero, Nat.sub_zero, Ent11, zero_add]

theorem sum_lt_ite (f : ℕ → ℚ) (n v : ℕ) (hv : v ≤ n) :
    ∑ u ∈ range n, (if u < v then f u else 0) = ∑ u ∈ range v, f u := by
  rw [← Finset.sum_filter]; congr 1; ext u; simp; omega

theorem sum_ge_ite (f : ℕ → ℚ) (n v : ℕ) :
    ∑ u ∈ range n, (if ¬ u < v then f u else 0) = ∑ u ∈ Ico v n, f u := by
  rw [← Finset.sum_filter]; congr 1; ext u; simp; omega

def IH (k : ℕ) : Prop := ∀ u < k + 2, C k u true 0 = Ent (k + 1) u ∧
  C k u false 0 = Ent (k + 1) (k + 1 - u) ∧ C k u true 1 = Ent (k + 2) u - Ent (k + 1) u ∧
  C k u false 1 = Ent (k + 2) (k + 1 - u) - Ent (k + 1) (k + 1 - u)

theorem IH_zero : IH 0 := by
  intro u hu
  interval_cases u <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [base_card, Ent_zero, Ent11, Ent21] <;> decide

theorem step_T0 (k : ℕ) (ih : IH k) (v : ℕ) (hv : v < k + 3) :
    C (k + 1) v true 0 = Ent (k + 2) v := by
  rw [C_succ k v hv]
  have hp : ∀ τ : Equiv.Perm (Fin (k + 2)), (if (decide (w τ (k + 1) < v) = true ∧
      cnt (w τ) (k + 2) + (if (w τ k < w τ (k + 1) ↔ w τ (k + 1) < v) then 1 else 0) = 0)
      then (1 : ℚ) else 0) = if ((w τ (k + 1) < v ∧ decide (w τ k < w τ (k + 1)) = false) ∧
        cnt (w τ) (k + 2) = 0) then 1 else 0 := by
    intro τ; apply if_congr _ rfl rfl
    by_cases hb : w τ (k + 1) < v <;> by_cases ha : w τ k < w τ (k + 1) <;> simp [ha, hb]
  have hpart := partition k 0 (fun u up => u < v ∧ up = false)
  rw [Finset.sum_congr rfl (fun τ _ => hp τ), hpart]
  have hs : ∀ u, (∑ up : Bool, if (u < v ∧ up = false) then C k u up 0 else 0) =
      if u < v then C k u false 0 else 0 := by
    intro u; rw [Fintype.sum_bool]; by_cases h : u < v <;> simp [h]
  simp only [hs]
  rw [sum_lt_ite _ _ _ (by omega), Ent_prefix (k + 1) v (by omega)]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [(ih u (by simp at hu; omega)).2.1]

theorem step_F0 (k : ℕ) (ih : IH k) (v : ℕ) (hv : v < k + 3) :
    C (k + 1) v false 0 = Ent (k + 2) (k + 1 + 1 - v) := by
  rw [C_succ k v hv]
  have hp : ∀ τ : Equiv.Perm (Fin (k + 2)), (if (decide (w τ (k + 1) < v) = false ∧
      cnt (w τ) (k + 2) + (if (w τ k < w τ (k + 1) ↔ w τ (k + 1) < v) then 1 else 0) = 0)
      then (1 : ℚ) else 0) = if ((¬ w τ (k + 1) < v ∧ decide (w τ k < w τ (k + 1)) = true) ∧
        cnt (w τ) (k + 2) = 0) then 1 else 0 := by
    intro τ; apply if_congr _ rfl rfl
    by_cases hb : w τ (k + 1) < v <;> by_cases ha : w τ k < w τ (k + 1) <;> simp [ha, hb]
  have hpart := partition k 0 (fun u up => ¬ u < v ∧ up = true)
  rw [Finset.sum_congr rfl (fun τ _ => hp τ), hpart]
  have hs : ∀ u, (∑ up : Bool, if (¬ u < v ∧ up = true) then C k u up 0 else 0) =
      if ¬ u < v then C k u true 0 else 0 := by
    intro u; rw [Fintype.sum_bool]; by_cases h : u < v <;> simp [h]
  simp only [hs]
  rw [sum_ge_ite, Ent_suffix (k + 1) v (by omega)]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [(ih u (by simp at hu; omega)).1]

theorem step_T1 (k : ℕ) (ih : IH k) (v : ℕ) (hv : v < k + 3) :
    C (k + 1) v true 1 = Ent (k + 3) v - Ent (k + 2) v := by
  rw [C_succ k v hv]
  have hp : ∀ τ : Equiv.Perm (Fin (k + 2)), (if (decide (w τ (k + 1) < v) = true ∧
      cnt (w τ) (k + 2) + (if (w τ k < w τ (k + 1) ↔ w τ (k + 1) < v) then 1 else 0) = 1)
      then (1 : ℚ) else 0) = (if ((w τ (k + 1) < v ∧ decide (w τ k < w τ (k + 1)) = true) ∧
        cnt (w τ) (k + 2) = 0) then 1 else 0) +
        (if ((w τ (k + 1) < v ∧ decide (w τ k < w τ (k + 1)) = false) ∧
        cnt (w τ) (k + 2) = 1) then 1 else 0) := by
    intro τ
    generalize cnt (w τ) (k + 2) = c
    by_cases hb : w τ (k + 1) < v <;> by_cases ha : w τ k < w τ (k + 1) <;>
      rcases c with _ | _ | c <;> simp [ha, hb]
  have hp1 := partition k 0 (fun u up => u < v ∧ up = true)
  have hp2 := partition k 1 (fun u up => u < v ∧ up = false)
  rw [Finset.sum_congr rfl (fun τ _ => hp τ), Finset.sum_add_distrib, hp1, hp2]
  have hs1 : ∀ u, (∑ up : Bool, if (u < v ∧ up = true) then C k u up 0 else 0) =
      if u < v then C k u true 0 else 0 := by
    intro u; rw [Fintype.sum_bool]; by_cases h : u < v <;> simp [h]
  have hs2 : ∀ u, (∑ up : Bool, if (u < v ∧ up = false) then C k u up 1 else 0) =
      if u < v then C k u false 1 else 0 := by
    intro u; rw [Fintype.sum_bool]; by_cases h : u < v <;> simp [h]
  simp only [hs1, hs2]
  rw [sum_lt_ite _ _ _ (by omega), sum_lt_ite _ _ _ (by omega),
    Ent_prefix (k + 2) v (by omega), Ent_prefix (k + 1) v (by omega), ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u < k + 2 := by simp at hu; omega
  rw [(ih u hu').1, (ih u hu').2.2.2]
  have hr := Ent_rec (k + 1) (k + 1 - u) (by omega)
  rw [show k + 1 - u + 1 = k + 2 - u by omega, show k + 1 - (k + 1 - u) = u by omega] at hr
  rw [hr]; ring

theorem step_F1 (k : ℕ) (ih : IH k) (v : ℕ) (hv : v < k + 3) :
    C (k + 1) v false 1 = Ent (k + 3) (k + 1 + 1 - v) - Ent (k + 2) (k + 1 + 1 - v) := by
  rw [C_succ k v hv]
  have hp : ∀ τ : Equiv.Perm (Fin (k + 2)), (if (decide (w τ (k + 1) < v) = false ∧
      cnt (w τ) (k + 2) + (if (w τ k < w τ (k + 1) ↔ w τ (k + 1) < v) then 1 else 0) = 1)
      then (1 : ℚ) else 0) = (if ((¬ w τ (k + 1) < v ∧ decide (w τ k < w τ (k + 1)) = false) ∧
        cnt (w τ) (k + 2) = 0) then 1 else 0) +
        (if ((¬ w τ (k + 1) < v ∧ decide (w τ k < w τ (k + 1)) = true) ∧
        cnt (w τ) (k + 2) = 1) then 1 else 0) := by
    intro τ
    generalize cnt (w τ) (k + 2) = c
    by_cases hb : w τ (k + 1) < v <;> by_cases ha : w τ k < w τ (k + 1) <;>
      rcases c with _ | _ | c <;> simp [ha, hb]
  have hp1 := partition k 0 (fun u up => ¬ u < v ∧ up = false)
  have hp2 := partition k 1 (fun u up => ¬ u < v ∧ up = true)
  rw [Finset.sum_congr rfl (fun τ _ => hp τ), Finset.sum_add_distrib, hp1, hp2]
  have hs1 : ∀ u, (∑ up : Bool, if (¬ u < v ∧ up = false) then C k u up 0 else 0) =
      if ¬ u < v then C k u false 0 else 0 := by
    intro u; rw [Fintype.sum_bool]; by_cases h : u < v <;> simp [h]
  have hs2 : ∀ u, (∑ up : Bool, if (¬ u < v ∧ up = true) then C k u up 1 else 0) =
      if ¬ u < v then C k u true 1 else 0 := by
    intro u; rw [Fintype.sum_bool]; by_cases h : u < v <;> simp [h]
  simp only [hs1, hs2]
  have hA := Ent_suffix (k + 2) (v + 1) (by omega)
  rw [show k + 2 + 1 - (v + 1) = k + 1 + 1 - v by omega, ← Finset.sum_Ico_add' _ v (k + 2) 1] at hA
  rw [sum_ge_ite, sum_ge_ite, show k + 3 = k + 2 + 1 by rfl, hA, Ent_suffix (k + 1) v (by omega),
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu => ?_
  have hu' : u < k + 2 := by simp at hu; omega
  rw [(ih u hu').2.1, (ih u hu').2.2.1]
  have hr := Ent_rec (k + 1) u (by omega)
  rw [hr]; ring

theorem IH_all (k : ℕ) : IH k := by
  induction k with
  | zero => exact IH_zero
  | succ k ih =>
    intro v hv
    refine ⟨step_T0 k ih v hv, ?_, step_T1 k ih v hv, ?_⟩
    · exact step_F0 k ih v hv
    · exact step_F1 k ih v hv

theorem a_formula (k : ℕ) : (a (k + 2) : ℚ) = 2 * (e S (k + 3) - e S (k + 2)) := by
  unfold a
  rw [Finset.natCast_card_filter]
  have hp : ∀ σ : Equiv.Perm (Fin (k + 2)), (if (betweenSet σ).card < 2 then (1 : ℚ) else 0) =
      (if (True ∧ cnt (w σ) (k + 2) = 0) then 1 else 0) +
      (if (True ∧ cnt (w σ) (k + 2) = 1) then 1 else 0) := by
    intro σ
    rw [card_betweenSet]
    generalize cnt (w σ) (k + 2) = c
    rcases c with _ | _ | c <;> simp
  rw [Finset.sum_congr rfl (fun σ _ => hp σ), Finset.sum_add_distrib, partition k 0 (fun _ _ => True),
    partition k 1 (fun _ _ => True), ← Finset.sum_add_distrib]
  have hs : ∀ u ∈ range (k + 2), (∑ up : Bool, if True then C k u up 0 else 0) +
      (∑ up : Bool, if True then C k u up 1 else 0) = Ent (k + 2) u + Ent (k + 2) (k + 1 - u) := by
    intro u hu
    have h := IH_all k u (mem_range.mp hu)
    simp only [if_true, Fintype.sum_bool, h.1, h.2.1, h.2.2.1, h.2.2.2]
    ring
  rw [Finset.sum_congr rfl hs, Finset.sum_add_distrib]
  have hr := Finset.sum_range_reflect (fun u => Ent (k + 2) u) (k + 2)
  simp only [show k + 2 - 1 = k + 1 by omega] at hr
  rw [hr]
  have h3 := Ent_suffix (k + 2) 0 (by omega)
  rw [Nat.sub_zero, ← Finset.range_eq_Ico, Finset.sum_range_succ] at h3
  rw [← Ent_diag, ← Ent_diag]
  rw [show k + 3 = k + 2 + 1 by rfl, h3]
  ring

theorem eX (n : ℕ) (hn : 2 ≤ n) : e (1 + X) n = 0 := by
  rw [e, map_add, coeff_one, coeff_X, if_neg (by omega), if_neg (by omega)]; ring

theorem solution_main : ∀ n : ℕ, (a n : ℚ) =
    (n ! : ℚ) * coeff n (1 + X + ((1 + sin ℚ) * (cos ℚ)⁻¹ - 1) ^ 2 : PowerSeries ℚ) := by
  intro n
  have hSdef : (1 + sin ℚ) * (cos ℚ)⁻¹ = S := rfl
  rw [hSdef]
  have hccS : constantCoeff S = 1 := by
    simp [S, constantCoeff_inv, cc_cos, cc_sin]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have ha : a n = 1 := by
      unfold a
      rw [Finset.filter_true_of_mem]
      · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        interval_cases n <;> rfl
      · intro σ _
        calc (betweenSet σ).card ≤ (univ : Finset (Fin n)).card := Finset.card_le_univ _
          _ < 2 := by simp; omega
    rw [ha]
    interval_cases n
    · simp [coeff_zero_eq_constantCoeff_apply, hccS]
    · rw [map_add, map_add, coeff_one, coeff_X, pow_two, coeff_mul,
        Finset.Nat.antidiagonal_succ]
      simp [coeff_zero_eq_constantCoeff_apply, hccS]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [a_formula]
    have hsq : (S - 1) ^ 2 = d⁄dX ℚ S + d⁄dX ℚ S - S - S := by
      linear_combination (-1 : PowerSeries ℚ) * two_dS
    have : (((k + 2) ! : ℕ) : ℚ) * coeff (k + 2) (1 + X + (S - 1) ^ 2) =
        e (1 + X) (k + 2) + (e (d⁄dX ℚ S) (k + 2) + e (d⁄dX ℚ S) (k + 2) - e S (k + 2) -
          e S (k + 2)) := by
      simp only [e, hsq, map_add, map_sub]; ring
    rw [this, eX _ (by omega), ← e_succ]
    ring

end OMA.S_oeis_a226435

theorem OMA.solution : type_of% @OMA.S_oeis_a226435.main := OMA.S_oeis_a226435.solution_main

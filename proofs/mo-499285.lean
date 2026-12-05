import OMAStatements.S_mo_499285

namespace Toda499285

open OMA.S_mo_499285
open scoped BigOperators

private noncomputable def phase (n : ℤ) (t : ℝ) : ℝ :=
  Real.exp ((n : ℝ) * Real.log 4 + (3 / 2) * t)

private lemma phase_pos (n : ℤ) (t : ℝ) : 0 < phase n t :=
  Real.exp_pos _

private lemma phase_next (n : ℤ) (t : ℝ) : phase (n + 1) t = 4 * phase n t := by
  unfold phase
  push_cast
  rw [show ((n : ℝ) + 1) * Real.log 4 + 3 / 2 * t =
      Real.log 4 + ((n : ℝ) * Real.log 4 + 3 / 2 * t) by ring,
    Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]

private lemma phase_prev (n : ℤ) (t : ℝ) : phase (n - 1) t = phase n t / 4 := by
  have h := phase_next (n - 1) t
  rw [sub_add_cancel] at h
  linarith

private lemma phase_deriv (n : ℤ) (t : ℝ) :
    HasDerivAt (phase n) ((3 / 2) * phase n t) t := by
  have h := (((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).const_add
    ((n : ℝ) * Real.log 4)).exp
  change HasDerivAt (fun s => Real.exp ((n : ℝ) * Real.log 4 + (3 / 2) * s))
    ((3 / 2) * Real.exp ((n : ℝ) * Real.log 4 + (3 / 2) * t)) t
  simpa only [id, mul_one, mul_comm (Real.exp _) (3 / 2 : ℝ)] using h

private noncomputable def frac (u : ℝ) : ℝ := u / (1 + u)

private noncomputable def profile (u : ℝ) : ℝ :=
  1 + (9 / 4) * (u / (1 + u)^2)

private noncomputable def solX (n : ℤ) (t : ℝ) : ℝ :=
  5 / 2 + (3 / 2) * (frac (phase n t) - frac (phase (n - 1) t))

private noncomputable def solY (n : ℤ) (t : ℝ) : ℝ :=
  profile (phase n t)

private noncomputable def pivot (n : ℤ) (t : ℝ) : ℝ :=
  (1 + phase (n + 1) t) / (2 * (1 + phase n t))

private lemma pivot_pos (n : ℤ) (t : ℝ) : 0 < pivot n t := by
  unfold pivot
  have hn := phase_pos n t
  have hs := phase_pos (n + 1) t
  positivity

private lemma profile_pos {u : ℝ} (hu : 0 < u) : 0 < profile u := by
  unfold profile
  positivity

private lemma diagonal_factor (n : ℤ) (t : ℝ) :
    solX n t = pivot n t + (pivot (n - 1) t)⁻¹ * solY (n - 1) t := by
  unfold solX pivot solY frac profile
  rw [sub_add_cancel, phase_prev, phase_next]
  have h := phase_pos n t
  have h₁ : 1 + phase n t ≠ 0 := by positivity
  have h₂ : 1 + phase n t / 4 ≠ 0 := by positivity
  field_simp
  ring

private lemma fraction_deriv {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t)
    (hp : 0 < f t) :
    HasDerivAt (fun s => frac (f s)) (d / (1 + f t)^2) t := by
  have hne : 1 + f t ≠ 0 := by positivity
  have h := hf.div (hf.const_add 1) hne
  convert h using 1 <;> first | rfl | ring

private lemma profile_deriv {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t)
    (hp : 0 < f t) :
    HasDerivAt (fun s => profile (f s)) ((9 / 4) * (d * (1 - f t) / (1 + f t)^3)) t := by
  have hne : 1 + f t ≠ 0 := by positivity
  have hpow : (1 + f t)^2 ≠ 0 := pow_ne_zero _ hne
  have h := (((hf.div ((hf.const_add 1).pow 2) hpow).const_mul (9 / 4 : ℝ)).const_add 1)
  convert h using 1 <;> first | rfl | (norm_num; field_simp; ring)

private lemma sol_toda : OpenToda solX solY := by
  intro n t
  have hn := phase_pos n t
  have hp := phase_pos (n - 1) t
  have h₁ : 1 + phase n t ≠ 0 := by positivity
  have h₂ : 1 + phase n t / 4 ≠ 0 := by positivity
  have h₃ : 1 + 4 * phase n t ≠ 0 := by positivity
  constructor
  · have h := ((((fraction_deriv (phase_deriv n t) hn).sub
        (fraction_deriv (phase_deriv (n - 1) t) hp)).const_mul (3 / 2 : ℝ)).const_add
          (5 / 2 : ℝ))
    convert h using 1 <;> first | rfl | (unfold solY profile; ring)
  · have h := profile_deriv (phase_deriv n t) hn
    convert h using 1 <;> first | rfl | (
      unfold solX solY frac profile
      rw [add_sub_cancel_right, phase_prev, phase_next]
      field_simp
      ring)

private lemma phase_lt {i j : ℤ} (h : i < j) (t : ℝ) : phase i t < phase j t := by
  have hlog : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hcast : (i : ℝ) < (j : ℝ) := by exact_mod_cast h
  exact Real.exp_lt_exp.mpr (add_lt_add_left (mul_lt_mul_of_pos_right hcast hlog) _)

private lemma profile_eq {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (heq : profile u = profile v) : u = v ∨ u * v = 1 := by
  have h₁ : 1 + u ≠ 0 := by positivity
  have h₂ : 1 + v ≠ 0 := by positivity
  have hrat : u / (1 + u)^2 = v / (1 + v)^2 := by
    unfold profile at heq
    linarith
  have hprod : (u - v) * (1 - u * v) = 0 := by
    field_simp at hrat
    linear_combination hrat
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (by linarith)

private lemma sol_aperiodic (t : ℝ) (k : ℤ) (hk : 0 < k) :
    ∃ n : ℤ, solX (n + k) t ≠ solX n t ∨ solY (n + k) t ≠ solY n t := by
  by_contra! h
  have h₀ := (h 0).2
  have h₁ := (h k).2
  simp only [zero_add] at h₀
  have hlt₀ := phase_lt hk t
  have hlt₁ := phase_lt (show k < k + k by omega) t
  have ha := (profile_eq (phase_pos 0 t) (phase_pos k t) h₀.symm).resolve_left hlt₀.ne
  have hb := (profile_eq (phase_pos k t) (phase_pos (k + k) t) h₁.symm).resolve_left hlt₁.ne
  have hlt : phase 0 t * phase k t < phase k t * phase (k + k) t := by
    rw [mul_comm (phase 0 t)]
    exact mul_lt_mul_of_pos_left (hlt₀.trans hlt₁) (phase_pos k t)
  linarith

private lemma sol_changes : solY 0 (-1) ≠ solY 0 0 := by
  have hzero : phase 0 0 = 1 := by simp [phase]
  have hlt : phase 0 (-1) < 1 := by
    calc
      phase 0 (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      _ = 1 := Real.exp_zero
  intro h
  rcases profile_eq (phase_pos 0 (-1)) (phase_pos 0 0) h with he | he
  · rw [hzero] at he
    exact hlt.ne he
  · rw [hzero, mul_one] at he
    exact hlt.ne he

/-- A matching to a sorted list with an upper bound also satisfies the bound in order. -/
private lemma sorted_match_le {m : ℕ} {rows cols : Fin m → ℤ}
    (hr : StrictMono rows) (hc : StrictMono cols) (σ : Equiv.Perm (Fin m))
    (h : ∀ i, rows (σ i) ≤ cols i + 1) (i : Fin m) : rows i ≤ cols i + 1 := by
  by_contra! hbad
  have hmaps : Set.MapsTo σ (↑(Finset.Iic i) : Set (Fin m)) (↑(Finset.Iio i) : Set (Fin m)) := by
    intro j hj
    have hji : j ≤ i := by simpa using hj
    have hlt : rows (σ j) < rows i := by
      have hh := h j
      have hh' := hc.monotone hji
      omega
    simpa using hr.lt_iff_lt.mp hlt
  have hcard := Finset.card_le_card_of_injOn σ hmaps σ.injective.injOn
  simp only [Fin.card_Iic, Fin.card_Iio] at hcard
  omega

private noncomputable def upper (d y : ℤ → ℝ) (i j : ℤ) : ℝ :=
  if j = i then d i else if j = i + 1 then y i else 0

private lemma upper_det {m : ℕ} (d y : ℤ → ℝ) {rows cols : Fin m → ℤ}
    (hr : StrictMono rows) (hc : StrictMono cols) :
    (Matrix.of (fun i j => upper d y (rows i) (cols j))).det =
      ∏ i, upper d y (rows i) (cols i) := by
  classical
  rw [Matrix.det_apply', Finset.sum_eq_single (Equiv.refl (Fin m))]
  · simp
  · intro σ _ hσ
    have hzero : ∃ i, upper d y (rows (σ i)) (cols i) = 0 := by
      by_contra! hnz
      have hbound (i : Fin m) : rows (σ i) ≤ cols i ∧ cols i ≤ rows (σ i) + 1 := by
        have hi := hnz i
        unfold upper at hi
        split at hi
        · omega
        · split at hi
          · omega
          · contradiction
      have hmono : StrictMono σ := by
        intro i j hij
        by_contra! hbad
        have hlt : σ j < σ i := lt_of_le_of_ne hbad (Ne.symm (σ.injective.ne hij.ne))
        have hrow := hr hlt
        have hcol := hc hij
        have hi := (hbound i).1
        have hj := (hbound j).2
        omega
      apply hσ
      exact Equiv.ext (fun i => congrFun hmono.eq_id i)
    obtain ⟨i, hi⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by exact hi), mul_zero]
  · simp

/-- The two nonzero rows of the lower bidiagonal factor that can contribute to a row. -/
private lemma row_factor (d y : ℤ → ℝ) (hd : ∀ i, 0 < d i) (i j : ℤ) :
    todaMatrix (fun n => d n + (d (n - 1))⁻¹ * y (n - 1)) y i j =
      upper d y i j + (d (i - 1))⁻¹ * upper d y (i - 1) j := by
  have hsub : i - 1 + 1 = i := by omega
  have h₁ : i - 1 ≠ i := by omega
  have h₂ : i - 1 ≠ i + 1 := by omega
  have h₃ : i ≠ i - 1 := by omega
  have h₄ : i ≠ i + 1 := by omega
  have h₅ : i + 1 ≠ i - 1 := by omega
  have h₆ : i + 1 ≠ i := by omega
  by_cases hj₁ : j = i - 1
  · subst j
    simp [todaMatrix, upper, h₁, h₂, (hd (i - 1)).ne']
  · by_cases hj₂ : j = i
    · subst j
      simp [todaMatrix, upper, hsub, h₃]
    · by_cases hj₃ : j = i + 1
      · subst j
        simp [todaMatrix, upper, hsub, h₅, h₆]
      · simp [todaMatrix, upper, hsub, hj₁, hj₂, hj₃]

private def middle {m : ℕ} (rows : Fin m → ℤ) (s : Finset (Fin m)) (i : Fin m) : ℤ :=
  if i ∈ s then rows i else rows i - 1

private noncomputable def rowWeight {m : ℕ} (d : ℤ → ℝ) (rows : Fin m → ℤ)
    (s : Finset (Fin m)) (i : Fin m) : ℝ :=
  if i ∈ s then 1 else (d (rows i - 1))⁻¹

private lemma middle_mono {m : ℕ} {rows : Fin m → ℤ} (hr : StrictMono rows)
    (s : Finset (Fin m)) : Monotone (middle rows s) := by
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · rfl
  · have h := hr hlt
    unfold middle
    split <;> split <;> omega

private lemma upper_nonneg (d y : ℤ → ℝ) (hd : ∀ i, 0 < d i) (hy : ∀ i, 0 < y i)
    (i j : ℤ) : 0 ≤ upper d y i j := by
  unfold upper
  split
  · exact (hd i).le
  · split
    · exact (hy i).le
    · rfl

private lemma upper_pos (d y : ℤ → ℝ) (hd : ∀ i, 0 < d i) (hy : ∀ i, 0 < y i)
    {i j : ℤ} (h₁ : i ≤ j) (h₂ : j ≤ i + 1) : 0 < upper d y i j := by
  unfold upper
  split
  · exact hd i
  · rw [if_pos (by omega)]
    exact hy i

/-- Multilinearity over the two row choices in the lower bidiagonal factor. -/
private lemma factor_det {m : ℕ} (d y : ℤ → ℝ) (hd : ∀ i, 0 < d i)
    (rows cols : Fin m → ℤ) :
    ((todaMatrix (fun n => d n + (d (n - 1))⁻¹ * y (n - 1)) y).submatrix rows cols).det =
      ∑ s : Finset (Fin m), (∏ i, rowWeight d rows s i) *
        (Matrix.of (fun i j => upper d y (middle rows s i) (cols j))).det := by
  classical
  let u : Fin m → Fin m → ℝ := fun i j => upper d y (rows i) (cols j)
  let v : Fin m → Fin m → ℝ := fun i =>
    (d (rows i - 1))⁻¹ • fun j => upper d y (rows i - 1) (cols j)
  have hmat :
      (todaMatrix (fun n => d n + (d (n - 1))⁻¹ * y (n - 1)) y).submatrix rows cols =
        u + v := by
    ext i j
    exact row_factor d y hd (rows i) (cols j)
  rw [hmat]
  change Matrix.detRowAlternating (u + v) = _
  rw [AlternatingMap.map_add_univ]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have hrows : s.piecewise u v = fun i =>
      rowWeight d rows s i • fun j => upper d y (middle rows s i) (cols j) := by
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, u, v, rowWeight, middle, hi]
  rw [hrows, AlternatingMap.map_smul_univ]
  rfl

private lemma factor_positive (d y : ℤ → ℝ) (hd : ∀ i, 0 < d i)
    (hy : ∀ i, 0 < y i) :
    TotallyPositive (todaMatrix (fun n => d n + (d (n - 1))⁻¹ * y (n - 1)) y) := by
  classical
  intro m rows cols hr hc hmatch
  rcases hmatch with ⟨σ, hσ⟩
  rw [factor_det d y hd rows cols]
  have hweight (s : Finset (Fin m)) : 0 < ∏ i, rowWeight d rows s i := by
    refine Finset.prod_pos (fun i _ => ?_)
    unfold rowWeight
    split
    · exact zero_lt_one
    · exact inv_pos.mpr (hd _)
  have hnonneg (s : Finset (Fin m)) :
      0 ≤ (Matrix.of (fun i j => upper d y (middle rows s i) (cols j))).det := by
    by_cases h : Function.Injective (middle rows s)
    · rw [upper_det d y ((middle_mono hr s).strictMono_of_injective h) hc]
      exact Finset.prod_nonneg (fun i _ => upper_nonneg d y hd hy _ _)
    · unfold Function.Injective at h
      push Not at h
      obtain ⟨i, j, hij, hne⟩ := h
      rw [Matrix.det_zero_of_row_eq hne (by ext k; simp [hij])]
  let s : Finset (Fin m) := Finset.univ.filter (fun i => rows i ≤ cols i)
  have hband (i : Fin m) : rows i - 1 ≤ cols i ∧ cols i ≤ rows i + 1 := by
    have h₁ := sorted_match_le hr hc σ (fun j => by have h := (hσ j).1; omega) i
    have h₂ := sorted_match_le hc hr σ.symm (fun j => by simpa using (hσ (σ.symm j)).2) i
    omega
  have hmid (i : Fin m) : middle rows s i = min (rows i) (cols i) := by
    have hb := hband i
    by_cases h : rows i ≤ cols i
    · simp [middle, s, h]
    · have h' : rows i - 1 = cols i := by omega
      simp [middle, s, h, h', min_eq_right (by omega : cols i ≤ rows i)]
  have hsm : StrictMono (middle rows s) := by
    intro i j hij
    simp only [hmid]
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) (hr hij))
      (lt_of_le_of_lt (min_le_right _ _) (hc hij))
  have hpos : 0 < (Matrix.of (fun i j => upper d y (middle rows s i) (cols j))).det := by
    rw [upper_det d y hsm hc]
    refine Finset.prod_pos (fun i _ => ?_)
    apply upper_pos d y hd hy
    · rw [hmid]
      exact min_le_right _ _
    · rw [hmid]
      have hb := (hband i).2
      rcases le_total (rows i) (cols i) with h | h
      · rwa [min_eq_left h]
      · rw [min_eq_right h]
        omega
  exact Finset.sum_pos' (fun a _ => mul_nonneg (hweight a).le (hnonneg a))
    ⟨s, Finset.mem_univ _, mul_pos (hweight s) hpos⟩

private lemma sol_positive (t : ℝ) :
    TotallyPositive (todaMatrix (fun n => solX n t) (fun n => solY n t)) := by
  have hx : (fun n => solX n t) =
      (fun n => pivot n t + (pivot (n - 1) t)⁻¹ * solY (n - 1) t) :=
    funext (fun n => diagonal_factor n t)
  rw [hx]
  exact factor_positive (fun n => pivot n t) (fun n => solY n t)
    (fun n => pivot_pos n t) (fun n => profile_pos (phase_pos n t))

private lemma sol_good (s : Set ℝ) (h₁ : -1 ∈ s) (h₀ : 0 ∈ s) : GoodOn solX solY s :=
  ⟨⟨0, -1, 0, h₁, h₀, Or.inr sol_changes⟩, fun t _ =>
    ⟨sol_positive t, sol_aperiodic t⟩⟩

end Toda499285

open Toda499285 in
theorem OMA.solution : type_of% @OMA.S_mo_499285.main :=
  ⟨⟨solX, solY, -2, 1, by norm_num, sol_toda, sol_good _ (by norm_num) (by norm_num)⟩,
    ⟨solX, solY, sol_toda, sol_good _ (by norm_num) (by norm_num)⟩⟩

import OMAStatements.S_oeis_a279586

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a279586_Proof

open OMA.S_oeis_a279586 PowerSeries

private noncomputable abbrev φ : ℝ := Real.goldenRatio
private noncomputable abbrev ψ : ℝ := Real.goldenConj

/-! ### Part 1: Golden ratio identities and Fibonacci-word floor shift -/

private lemma phi_add_psi : φ + ψ = 1 := Real.goldenRatio_add_goldenConj
private lemma phi_mul_psi : φ * ψ = -1 := Real.goldenRatio_mul_goldenConj
private lemma phi_sub_psi : φ - ψ = Real.sqrt 5 := Real.goldenRatio_sub_goldenConj
private lemma phi_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
private lemma psi_sq : ψ ^ 2 = ψ + 1 := Real.goldenConj_sq

private lemma phi_pos : 0 < φ := Real.goldenRatio_pos

private lemma sqrt5_bounds : (2.2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < (2.3 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma phi_bounds : (1.6 : ℝ) < φ ∧ φ < (1.7 : ℝ) := by
  have ⟨h1, h2⟩ := sqrt5_bounds
  rw [show φ = (1 + Real.sqrt 5) / 2 from rfl]
  constructor <;> linarith

private lemma psi_neg : ψ < 0 := by
  have ⟨h1, _⟩ := phi_bounds
  linarith [phi_add_psi]

private lemma abs_psi_eq : |ψ| = φ⁻¹ := by
  rw [abs_of_neg psi_neg]
  have h : φ * (-ψ) = 1 := by linarith [phi_mul_psi]
  exact eq_inv_of_mul_eq_one_right h

private lemma abs_psi_lt_one : |ψ| < 1 := by
  rw [abs_psi_eq]
  have ⟨h1, _⟩ := phi_bounds
  exact inv_lt_one_of_one_lt₀ (by linarith)

private lemma fib_mul_phi (k : ℕ) :
    (Nat.fib k : ℝ) * φ = (Nat.fib (k + 1) : ℝ) - ψ ^ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [Nat.fib_zero, Nat.fib_one]
    | 1 =>
      simp only [Nat.fib_one, show Nat.fib (1 + 1) = 1 from rfl, Nat.cast_one, one_mul, pow_one]
      linarith [phi_add_psi]
    | m + 2 =>
      have h1 := ih m (by omega)
      have h2 := ih (m + 1) (by omega)
      have hf1 : (Nat.fib (m + 2) : ℝ) = (Nat.fib m : ℝ) + (Nat.fib (m + 1) : ℝ) := by
        rw [Nat.fib_add_two]; push_cast; ring
      have hf2 : (Nat.fib (m + 3) : ℝ) = (Nat.fib (m + 1) : ℝ) + (Nat.fib (m + 2) : ℝ) := by
        rw [Nat.fib_add_two]; push_cast; ring
      have hp : ψ ^ (m + 2) = ψ ^ m + ψ ^ (m + 1) := by
        calc ψ ^ (m + 2) = ψ ^ m * ψ ^ 2 := by ring
          _ = ψ ^ m * (ψ + 1) := by rw [psi_sq]
          _ = ψ ^ m + ψ ^ (m + 1) := by ring
      rw [hf1, hf2, hp]
      linarith

private lemma fib_mul_sqrt5 (n : ℕ) :
    (Nat.fib n : ℝ) * Real.sqrt 5 = φ ^ n - ψ ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [Nat.fib_zero]
    | 1 =>
      simp only [Nat.fib_one, Nat.cast_one, one_mul, pow_one]
      exact phi_sub_psi.symm
    | m + 2 =>
      have h1 := ih m (by omega)
      have h2 := ih (m + 1) (by omega)
      have hf : (Nat.fib (m + 2) : ℝ) = (Nat.fib m : ℝ) + (Nat.fib (m + 1) : ℝ) := by
        rw [Nat.fib_add_two]; push_cast; ring
      have hφ : φ ^ (m + 2) = φ ^ m + φ ^ (m + 1) := by
        calc φ ^ (m + 2) = φ ^ m * φ ^ 2 := by ring
          _ = φ ^ m * (φ + 1) := by rw [phi_sq]
          _ = φ ^ m + φ ^ (m + 1) := by ring
      have hψ : ψ ^ (m + 2) = ψ ^ m + ψ ^ (m + 1) := by
        calc ψ ^ (m + 2) = ψ ^ m * ψ ^ 2 := by ring
          _ = ψ ^ m * (ψ + 1) := by rw [psi_sq]
          _ = ψ ^ m + ψ ^ (m + 1) := by ring
      rw [hf, hφ, hψ]
      linarith

private lemma norm_ne_zero (m : ℤ) (r : ℕ) (hr : 1 ≤ r) :
    m ^ 2 - m * (r : ℤ) - (r : ℤ) ^ 2 ≠ 0 := by
  intro h
  have h1 : (2 * m - (r : ℤ)) ^ 2 = 5 * (r : ℤ) ^ 2 := by linarith
  have h2 : (((2 * m - (r : ℤ) : ℤ) : ℝ) / (r : ℝ)) ^ 2 = 5 := by
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    field_simp
    have h1' : ((2 * m - (r : ℤ) : ℤ) : ℝ) ^ 2 = 5 * ((r : ℤ) : ℝ) ^ 2 := by
      exact_mod_cast h1
    simpa [mul_comm] using h1'
  have hirr : Irrational (Real.sqrt 5) := irrational_sqrt_ofNat_iff.mpr (by
    rintro ⟨a, ha⟩
    have : a ≤ 2 := by nlinarith
    interval_cases a <;> omega)
  have hq : Real.sqrt 5 = |((2 * m - (r : ℤ) : ℤ) : ℝ) / (r : ℝ)| := by
    rw [← Real.sqrt_sq_eq_abs, h2]
  have hrat : ∃ q : ℚ, (q : ℝ) = Real.sqrt 5 := by
    refine ⟨|(2 * m - (r : ℤ) : ℚ) / (r : ℚ)|, ?_⟩
    rw [hq]; push_cast; rfl
  rcases hrat with ⟨q, hq'⟩
  exact hirr ⟨q, hq'⟩

private lemma abs_sub_mul_phi_gt (k r : ℕ) (hk : 3 ≤ k) (hr1 : 1 ≤ r)
    (hr2 : r ≤ Nat.fib (k - 1)) (m : ℤ) :
    |ψ ^ k| < |(m : ℝ) - (r : ℝ) * φ| := by
  by_contra hle
  push Not at hle
  set N : ℤ := m ^ 2 - m * (r : ℤ) - (r : ℤ) ^ 2
  have hN_ne : N ≠ 0 := norm_ne_zero m r hr1
  have hN_ge : (1 : ℝ) ≤ |(N : ℝ)| := by
    have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
    exact_mod_cast this
  have hN_prod : (N : ℝ) = ((m : ℝ) - (r : ℝ) * φ) * ((m : ℝ) - (r : ℝ) * ψ) := by
    have h1 : (N : ℝ) = (m : ℝ) ^ 2 - (m : ℝ) * (r : ℝ) - (r : ℝ) ^ 2 := by
      simp only [N]; push_cast; ring
    rw [h1]
    have hp := phi_add_psi
    have hm := phi_mul_psi
    linear_combination -((m : ℝ) * (r : ℝ)) * hp - (r : ℝ) ^ 2 * hm
  have hprod : (1 : ℝ) ≤ |(m : ℝ) - (r : ℝ) * φ| * |(m : ℝ) - (r : ℝ) * ψ| := by
    rw [← abs_mul, ← hN_prod]; exact hN_ge
  have htri : |(m : ℝ) - (r : ℝ) * ψ| ≤ |(m : ℝ) - (r : ℝ) * φ| + (r : ℝ) * Real.sqrt 5 := by
    have heq : (m : ℝ) - (r : ℝ) * ψ = ((m : ℝ) - (r : ℝ) * φ) + (r : ℝ) * Real.sqrt 5 := by
      linear_combination (r : ℝ) * phi_sub_psi
    rw [heq]
    have hnn : 0 ≤ (r : ℝ) * Real.sqrt 5 := mul_nonneg (Nat.cast_nonneg r) (Real.sqrt_nonneg 5)
    calc |((m : ℝ) - (r : ℝ) * φ) + (r : ℝ) * Real.sqrt 5|
        ≤ |(m : ℝ) - (r : ℝ) * φ| + |(r : ℝ) * Real.sqrt 5| := abs_add_le _ _
      _ = |(m : ℝ) - (r : ℝ) * φ| + (r : ℝ) * Real.sqrt 5 := by
          rw [abs_of_nonneg hnn]
  have hr_le : (r : ℝ) * Real.sqrt 5 ≤ (Nat.fib (k - 1) : ℝ) * Real.sqrt 5 := by
    gcongr
  have hbinet : (Nat.fib (k - 1) : ℝ) * Real.sqrt 5 = φ ^ (k - 1) - ψ ^ (k - 1) :=
    fib_mul_sqrt5 (k - 1)
  have hψ_sum : |ψ| ^ (k - 1) + |ψ| ^ k = |ψ| ^ (k - 2) := by
    have h1 : |ψ| + |ψ| ^ 2 = 1 := by
      rw [abs_psi_eq]
      have hinv : φ⁻¹ * φ = 1 := inv_mul_cancel₀ (ne_of_gt phi_pos)
      calc φ⁻¹ + φ⁻¹ ^ 2
          = φ⁻¹ * (φ⁻¹ * φ) + φ⁻¹ ^ 2 := by rw [hinv, mul_one]
        _ = φ⁻¹ ^ 2 * (φ + 1) := by ring
        _ = φ⁻¹ ^ 2 * φ ^ 2 := by rw [← phi_sq]
        _ = (φ⁻¹ * φ) ^ 2 := by ring
        _ = 1 := by rw [hinv, one_pow]
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    have hk2 : k = (k - 2) + 2 := by omega
    rw [hk1, hk2]
    calc |ψ| ^ (k - 2 + 1) + |ψ| ^ (k - 2 + 2)
        = |ψ| ^ (k - 2) * (|ψ| + |ψ| ^ 2) := by ring
      _ = |ψ| ^ (k - 2) * 1 := by rw [h1]
      _ = |ψ| ^ (k - 2) := mul_one _
  have hψ_lt_φ : |ψ| ^ (k - 2) < φ ^ (k - 2) := by
    have h1 : |ψ| ^ (k - 2) ≤ 1 := pow_le_one₀ (abs_nonneg _) (le_of_lt abs_psi_lt_one)
    have hφ1 : (1 : ℝ) < φ := by linarith [phi_bounds.1]
    have h2 : (1 : ℝ) < φ ^ (k - 2) := one_lt_pow₀ hφ1 (by omega)
    linarith
  have hφ_rec : φ ^ (k - 1) + φ ^ (k - 2) = φ ^ k := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    have hk2 : k = (k - 2) + 2 := by omega
    rw [hk1, hk2]
    calc φ ^ (k - 2 + 1) + φ ^ (k - 2) = φ ^ (k - 2) * (φ + 1) := by ring
      _ = φ ^ (k - 2) * φ ^ 2 := by rw [← phi_sq]
      _ = φ ^ (k - 2 + 2) := by ring
  have hbound : |(m : ℝ) - (r : ℝ) * ψ| < φ ^ k := by
    have hneg : -ψ ^ (k - 1) ≤ |ψ| ^ (k - 1) := by
      rw [← abs_pow]
      exact neg_le_abs _
    have hpow : |ψ ^ k| = |ψ| ^ k := abs_pow ψ k
    linarith
  have hprod_lt : |(m : ℝ) - (r : ℝ) * φ| * |(m : ℝ) - (r : ℝ) * ψ| < 1 := by
    have hψ_pos : 0 < |ψ ^ k| := by
      rw [abs_pow, abs_psi_eq]; positivity
    have hinv : |ψ ^ k| * φ ^ k = 1 := by
      rw [abs_pow, abs_psi_eq, inv_pow]
      exact inv_mul_cancel₀ (pow_ne_zero k (ne_of_gt phi_pos))
    calc |(m : ℝ) - (r : ℝ) * φ| * |(m : ℝ) - (r : ℝ) * ψ|
        ≤ |ψ ^ k| * |(m : ℝ) - (r : ℝ) * ψ| :=
          mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      _ < |ψ ^ k| * φ ^ k :=
          mul_lt_mul_of_pos_left hbound hψ_pos
      _ = 1 := hinv
  linarith

private lemma floor_phi : ⌊φ⌋₊ = 1 := by
  rw [Nat.floor_eq_iff (le_of_lt phi_pos)]
  have ⟨h1, h2⟩ := phi_bounds
  norm_num; constructor <;> linarith

private lemma floor_two_phi : ⌊(2 : ℝ) * φ⌋₊ = 3 := by
  rw [Nat.floor_eq_iff (by positivity)]
  have ⟨h1, h2⟩ := phi_bounds
  norm_num; constructor <;> linarith

private lemma floor_fib_add (k r : ℕ) (hk : 2 ≤ k) (hr1 : 1 ≤ r)
    (hr2 : r ≤ Nat.fib (k - 1)) :
    ⌊((Nat.fib k + r : ℕ) : ℝ) * φ⌋₊ = Nat.fib (k + 1) + ⌊(r : ℝ) * φ⌋₊ := by
  by_cases hk2 : k = 2
  · subst hk2
    simp only [Nat.reduceSub, Nat.fib_one, Nat.fib_two] at hr2 ⊢
    have hr : r = 1 := by omega
    subst hr
    simp only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, one_mul,
      show Nat.fib 3 = 2 from rfl]
    rw [floor_two_phi, floor_phi]
  · have hk3 : 3 ≤ k := by omega
    set q : ℕ := ⌊(r : ℝ) * φ⌋₊
    rw [Nat.floor_eq_iff (by positivity)]
    have hq_le : (q : ℝ) ≤ (r : ℝ) * φ := Nat.floor_le (by positivity)
    have hq_lt : (r : ℝ) * φ < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 := abs_sub_mul_phi_gt k r hk3 hr1 hr2 (q : ℤ)
    have h2 := abs_sub_mul_phi_gt k r hk3 hr1 hr2 ((q : ℤ) + 1)
    have habs1 : |((q : ℤ) : ℝ) - (r : ℝ) * φ| = (r : ℝ) * φ - (q : ℝ) := by
      push_cast; rw [abs_of_nonpos (by linarith)]; ring
    have habs2 : |(((q : ℤ) + 1 : ℤ) : ℝ) - (r : ℝ) * φ| = (q : ℝ) + 1 - (r : ℝ) * φ := by
      push_cast; rw [abs_of_pos (by linarith)]
    rw [habs1] at h1
    rw [habs2] at h2
    have hψ1 : ψ ^ k ≤ |ψ ^ k| := le_abs_self _
    have hψ2 : -ψ ^ k ≤ |ψ ^ k| := neg_le_abs _
    have hfib : ((Nat.fib k + r : ℕ) : ℝ) * φ = (Nat.fib (k + 1) : ℝ) + (r : ℝ) * φ - ψ ^ k := by
      push_cast
      linarith [fib_mul_phi k]
    rw [hfib]
    push_cast
    constructor <;> linarith

private lemma floor_fib (k : ℕ) (hk : 1 ≤ k) :
    ⌊(Nat.fib k : ℝ) * φ⌋₊ = Nat.fib (k + 1) - (if Even k then 1 else 0) := by
  have hfib := fib_mul_phi k
  have habs_pos : 0 < |ψ ^ k| := by rw [abs_pow, abs_psi_eq]; positivity
  have habs_lt : |ψ ^ k| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) abs_psi_lt_one (by omega)
  have hf1 : 1 ≤ Nat.fib (k + 1) := by
    match k, hk with
    | m + 1, _ => exact Nat.fib_pos.mpr (by omega)
  by_cases he : Even k
  · simp only [he, ↓reduceIte]
    have hψ_pos : 0 < ψ ^ k := by
      rcases he with ⟨m, rfl⟩
      rw [← two_mul, pow_mul]
      exact pow_pos (sq_pos_of_neg psi_neg) m
    have hψ_lt : ψ ^ k < 1 := by rwa [abs_of_pos hψ_pos] at habs_lt
    rw [Nat.floor_eq_iff (by positivity)]
    rw [Nat.cast_sub hf1, Nat.cast_one, hfib]
    constructor <;> linarith
  · simp only [he, ↓reduceIte, Nat.sub_zero]
    have hodd : Odd k := Nat.not_even_iff_odd.mp he
    have hψ_neg : ψ ^ k < 0 := by
      rcases hodd with ⟨m, rfl⟩
      rw [pow_add, pow_mul, pow_one]
      have : 0 < (ψ ^ 2) ^ m := pow_pos (sq_pos_of_neg psi_neg) m
      nlinarith [psi_neg]
    have hψ_gt : -1 < ψ ^ k := by
      rw [abs_of_neg hψ_neg] at habs_lt; linarith
    rw [Nat.floor_eq_iff (by positivity)]
    rw [hfib]
    constructor <;> linarith

private noncomputable def d (n : ℕ) : ℕ :=
  ⌊((n : ℝ) + 1) * φ⌋₊ - ⌊(n : ℝ) * φ⌋₊

private lemma d_zero : d 0 = 1 := by
  simp only [d, Nat.cast_zero, zero_add, one_mul, zero_mul, Nat.floor_zero, Nat.sub_zero]
  exact floor_phi

private lemma d_fib_add (N r : ℕ) (hN : 1 ≤ N) (hr1 : 1 ≤ r) (hr2 : r < Nat.fib N) :
    d (Nat.fib (N + 1) + r) = d r := by
  unfold d
  have h1 : ⌊(((Nat.fib (N + 1) + r : ℕ) : ℝ) + 1) * φ⌋₊ =
      Nat.fib (N + 2) + ⌊((r : ℝ) + 1) * φ⌋₊ := by
    have := floor_fib_add (N + 1) (r + 1) (by omega) (by omega) (by simpa using hr2)
    simpa [Nat.cast_add, add_assoc] using this
  have h2 : ⌊((Nat.fib (N + 1) + r : ℕ) : ℝ) * φ⌋₊ =
      Nat.fib (N + 2) + ⌊(r : ℝ) * φ⌋₊ := by
    exact floor_fib_add (N + 1) r (by omega) hr1 (by simpa using le_of_lt hr2)
  rw [h1, h2]
  omega

private lemma d_fib (N : ℕ) (hN : 1 ≤ N) :
    d (Nat.fib (N + 1)) = if Odd N then 2 else 1 := by
  unfold d
  have h1 : ⌊(((Nat.fib (N + 1) : ℕ) : ℝ) + 1) * φ⌋₊ = Nat.fib (N + 2) + 1 := by
    have hfN : 1 ≤ Nat.fib N := Nat.fib_pos.mpr (by omega)
    have h := floor_fib_add (N + 1) 1 (by omega) le_rfl (by simpa using hfN)
    rw [show ((1 : ℕ) : ℝ) * φ = φ from by simp, floor_phi] at h
    simpa [Nat.cast_add] using h
  have h2 : ⌊((Nat.fib (N + 1) : ℕ) : ℝ) * φ⌋₊ =
      Nat.fib (N + 2) - (if Even (N + 1) then 1 else 0) :=
    floor_fib (N + 1) (by omega)
  have hf2 : 1 ≤ Nat.fib (N + 2) := Nat.fib_pos.mpr (by omega)
  rw [h1, h2]
  by_cases ho : Odd N
  · have he : Even (N + 1) := ho.add_odd odd_one
    simp only [ho, he, ↓reduceIte]
    omega
  · have he : ¬ Even (N + 1) := by
      rw [Nat.even_add_one]
      exact fun h => h (Nat.not_odd_iff_even.mp ho)
    simp only [ho, he, ↓reduceIte]
    omega

/-! ### Part 2: Continued fraction convergents P and Q -/

private noncomputable def P : ℕ → PowerSeries ℚ
  | 0 => 1
  | 1 => 1 + X
  | n + 2 => P (n + 1) + X ^ (Nat.fib (n + 2)) * P n

private noncomputable def Q : ℕ → PowerSeries ℚ
  | 0 => 1
  | 1 => 1
  | n + 2 => Q (n + 1) + X ^ (Nat.fib (n + 2)) * Q n

private lemma constantCoeff_T (m k : ℕ) (hk : 1 ≤ k) :
    constantCoeff (T m k) = 1 := by
  match m with
  | 0 => simp [T]
  | m + 1 =>
    simp only [T, map_add, map_one, map_mul, map_pow, constantCoeff_X]
    have hf : Nat.fib k ≠ 0 := Nat.ne_of_gt (Nat.fib_pos.mpr (by omega))
    rw [zero_pow hf, zero_mul, add_zero]

private lemma T_mul_inv (m k : ℕ) (hk : 1 ≤ k) :
    (T m k)⁻¹ * T m k = 1 := by
  have h : constantCoeff (T m k) ≠ 0 := by rw [constantCoeff_T m k hk]; norm_num
  exact PowerSeries.inv_mul_cancel (T m k) h

private lemma T_convergent_step (k : ℕ) :
    ∀ m : ℕ,
      T (k + 2 + m) 1 * (Q (k + 1) * T m (k + 3) + X ^ (Nat.fib (k + 2)) * Q k) =
        P (k + 1) * T m (k + 3) + X ^ (Nat.fib (k + 2)) * P k := by
  induction k with
  | zero =>
    intro m
    simp only [zero_add, P, Q, one_mul, mul_one, Nat.fib_two, pow_one]
    have h1 : T (m + 2) 1 = 1 + X * (T (m + 1) 2)⁻¹ := by
      simp [T, Nat.fib_one]
    have h2 : T (m + 1) 2 = 1 + X * (T m 3)⁻¹ := by
      simp [T, Nat.fib_two]
    have hinv2 : (T (m + 1) 2)⁻¹ * T (m + 1) 2 = 1 := T_mul_inv (m + 1) 2 (by omega)
    have hinv3 : (T m 3)⁻¹ * T m 3 = 1 := T_mul_inv m 3 (by omega)
    have hmul : T (m + 1) 2 * T m 3 = T m 3 + X := by
      rw [h2]
      calc (1 + X * (T m 3)⁻¹) * T m 3
          = T m 3 + X * ((T m 3)⁻¹ * T m 3) := by ring
        _ = T m 3 + X := by rw [hinv3, mul_one]
    rw [show 2 + m = m + 2 from by omega, h1]
    calc (1 + X * (T (m + 1) 2)⁻¹) * (T m 3 + X)
        = (1 + X * (T (m + 1) 2)⁻¹) * (T (m + 1) 2 * T m 3) := by rw [hmul]
      _ = T (m + 1) 2 * T m 3 + X * ((T (m + 1) 2)⁻¹ * T (m + 1) 2) * T m 3 := by ring
      _ = (T m 3 + X) + X * 1 * T m 3 := by rw [hmul, hinv2]
      _ = (1 + X) * T m 3 + X := by ring
  | succ k ih =>
    intro m
    have hstep := ih (m + 1)
    have hT : T (m + 1) (k + 3) = 1 + X ^ (Nat.fib (k + 3)) * (T m (k + 4))⁻¹ := rfl
    have hinv : (T m (k + 4))⁻¹ * T m (k + 4) = 1 := T_mul_inv m (k + 4) (by omega)
    have hmul := congrArg (· * T m (k + 4)) hstep
    have hEqIdx : k + 2 + (m + 1) = k + 1 + 2 + m := by omega
    rw [hEqIdx, hT] at hmul
    have hLHS :
        (Q (k + 1) * (1 + X ^ (Nat.fib (k + 3)) * (T m (k + 4))⁻¹) +
          X ^ (Nat.fib (k + 2)) * Q k) * T m (k + 4) =
        Q (k + 2) * T m (k + 4) + X ^ (Nat.fib (k + 3)) * Q (k + 1) := by
      simp only [Q]
      calc (Q (k + 1) * (1 + X ^ (Nat.fib (k + 3)) * (T m (k + 4))⁻¹) +
              X ^ (Nat.fib (k + 2)) * Q k) * T m (k + 4)
          = (Q (k + 1) + X ^ (Nat.fib (k + 2)) * Q k) * T m (k + 4) +
              X ^ (Nat.fib (k + 3)) * Q (k + 1) * ((T m (k + 4))⁻¹ * T m (k + 4)) := by ring
        _ = (Q (k + 1) + X ^ (Nat.fib (k + 2)) * Q k) * T m (k + 4) +
              X ^ (Nat.fib (k + 3)) * Q (k + 1) := by rw [hinv, mul_one]
    have hRHS :
        (P (k + 1) * (1 + X ^ (Nat.fib (k + 3)) * (T m (k + 4))⁻¹) +
          X ^ (Nat.fib (k + 2)) * P k) * T m (k + 4) =
        P (k + 2) * T m (k + 4) + X ^ (Nat.fib (k + 3)) * P (k + 1) := by
      simp only [P]
      calc (P (k + 1) * (1 + X ^ (Nat.fib (k + 3)) * (T m (k + 4))⁻¹) +
              X ^ (Nat.fib (k + 2)) * P k) * T m (k + 4)
          = (P (k + 1) + X ^ (Nat.fib (k + 2)) * P k) * T m (k + 4) +
              X ^ (Nat.fib (k + 3)) * P (k + 1) * ((T m (k + 4))⁻¹ * T m (k + 4)) := by ring
        _ = (P (k + 1) + X ^ (Nat.fib (k + 2)) * P k) * T m (k + 4) +
              X ^ (Nat.fib (k + 3)) * P (k + 1) := by rw [hinv, mul_one]
    rw [mul_assoc, hLHS, hRHS] at hmul
    exact hmul

private lemma T_mul_Q_eq_P (N : ℕ) (hN : 2 ≤ N) :
    T N 1 * Q N = P N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  have h := T_convergent_step k 0
  simpa [T, P, Q] using h

/-! ### Part 3: Explicit formulas for Q and P -/

private lemma one_sub_X_mul_Q (N : ℕ) :
    (1 - X) * Q N = 1 - X ^ (Nat.fib (N + 1)) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    match N with
    | 0 => simp [Q, Nat.fib_one]
    | 1 => simp [Q, Nat.fib_two]
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      simp only [Q]
      calc (1 - X) * (Q (m + 1) + X ^ Nat.fib (m + 2) * Q m)
          = (1 - X) * Q (m + 1) + X ^ Nat.fib (m + 2) * ((1 - X) * Q m) := by ring
        _ = (1 - X ^ Nat.fib (m + 2)) + X ^ Nat.fib (m + 2) * (1 - X ^ Nat.fib (m + 1)) := by
            rw [h1, h0]
        _ = 1 - X ^ (Nat.fib (m + 1) + Nat.fib (m + 2)) := by
            rw [pow_add]; ring
        _ = 1 - X ^ Nat.fib (m + 3) := by
            rw [show Nat.fib (m + 1) + Nat.fib (m + 2) = Nat.fib (m + 3) from Nat.fib_add_two.symm]

private lemma coeff_P (N : ℕ) :
    ∀ i : ℕ, coeff i (P N) =
      if i < Nat.fib (N + 1) then (d i : ℚ)
      else if Odd N ∧ i = Nat.fib (N + 1) then 1
      else 0 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro i
    match N with
    | 0 =>
      simp only [P, Nat.not_odd_zero, false_and, ↓reduceIte]
      have hf : Nat.fib 1 = 1 := Nat.fib_one
      rw [hf]
      by_cases hi : i = 0
      · subst hi; simp [d_zero]
      · have h1 : ¬ i < 1 := by omega
        simp [h1, coeff_one, hi]
    | 1 =>
      simp only [P, odd_one, true_and, map_add]
      have hf : Nat.fib 2 = 1 := Nat.fib_two
      rw [hf]
      by_cases h0 : i = 0
      · subst h0; simp [d_zero]
      · by_cases h1 : i = 1
        · subst h1; simp [coeff_one, coeff_X]
        · have hlt : ¬ i < 1 := by omega
          simp [hlt, h0, h1, coeff_one, coeff_X]
    | m + 2 =>
      have hih1 : ∀ j, coeff j (P (m + 1)) =
          if j < Nat.fib (m + 2) then (d j : ℚ)
          else if Odd (m + 1) ∧ j = Nat.fib (m + 2) then 1
          else 0 := ih (m + 1) (by omega)
      have hih0 := ih m (by omega)
      simp only [P, map_add, hih1, PowerSeries.coeff_X_pow_mul']
      have hfib : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
      by_cases h1 : i < Nat.fib (m + 2)
      · have h2 : ¬ Nat.fib (m + 2) ≤ i := by omega
        have h3 : i < Nat.fib (m + 3) := by omega
        simp [h1, h2, h3]
      · by_cases h2 : i = Nat.fib (m + 2)
        · subst h2
          have h3 : Nat.fib (m + 2) < Nat.fib (m + 3) := by
            have : 0 < Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
            omega
          have hf0 : 0 < Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
          simp only [lt_irrefl, ↓reduceIte, le_refl, Nat.sub_self, hih0, hf0, d_zero, Nat.cast_one,
            h3]
          rw [d_fib (m + 1) (by omega)]
          by_cases ho : Odd (m + 1)
          · simp [ho]; norm_num
          · simp [ho]
        · have hge : Nat.fib (m + 2) ≤ i := by omega
          have hgt : Nat.fib (m + 2) < i := by omega
          set r := i - Nat.fib (m + 2)
          have hir : i = Nat.fib (m + 2) + r := by omega
          have hr1 : 1 ≤ r := by omega
          by_cases h3 : i < Nat.fib (m + 3)
          · have hr2 : r < Nat.fib (m + 1) := by omega
            simp only [h1, h2, and_false, ↓reduceIte, hge, hih0, hr2, zero_add, h3]
            rw [hir, d_fib_add (m + 1) r (by omega) hr1 hr2]
          · by_cases h4 : i = Nat.fib (m + 3)
            · have hr_eq : r = Nat.fib (m + 1) := by omega
              have hodd_iff : Odd (m + 2) ↔ Odd m := by
                rw [Nat.odd_add]; simp
              simp only [h1, h2, and_false, ↓reduceIte, hge, hih0, hr_eq, lt_irrefl, h3, zero_add]
              simp only [h4, and_true, hodd_iff]
            · have hr_gt : ¬ r < Nat.fib (m + 1) := by omega
              have hr_ne : r ≠ Nat.fib (m + 1) := by omega
              simp [h1, h2, hge, hih0, hr_gt, hr_ne, h3, h4]

/-! ### Part 4: Relating num, den, and d -/

private lemma coeff_one_sub_X_mul (f : PowerSeries ℚ) (i : ℕ) :
    coeff i ((1 - X) * f) = if i = 0 then coeff 0 f else coeff i f - coeff (i - 1) f := by
  rw [sub_mul, one_mul, map_sub]
  have hX : coeff i (X * f) = if 1 ≤ i then coeff (i - 1) f else 0 := by
    simpa [pow_one] using PowerSeries.coeff_X_pow_mul' f 1 i
  rw [hX]
  by_cases hi : i = 0
  · subst hi; simp
  · have h1 : 1 ≤ i := by omega
    simp [hi, h1]

private lemma coeff_one_sub_X_mul_den (i : ℕ) :
    coeff i ((1 - X) * den) = (d i : ℚ) := by
  rw [coeff_one_sub_X_mul]
  match i with
  | 0 =>
    simp only [↓reduceIte, den, coeff_mk, Nat.cast_zero, zero_add, one_mul, d_zero, floor_phi,
      Nat.cast_one]
  | j + 1 =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      den, coeff_mk, d]
    have hle : ⌊(((j + 1 : ℕ) : ℝ)) * φ⌋₊ ≤ ⌊(((j + 1 : ℕ) : ℝ) + 1) * φ⌋₊ := by
      apply Nat.floor_mono
      nlinarith [phi_pos]
    rw [Nat.cast_sub hle]
    push_cast
    ring_nf

private lemma floor_mul_phi_sq (n : ℕ) :
    ⌊((n : ℝ) + 1) * φ ^ 2⌋₊ = ⌊((n : ℝ) + 1) * φ⌋₊ + (n + 1) := by
  have heq : ((n : ℝ) + 1) * φ ^ 2 = ((n : ℝ) + 1) * φ + ((n + 1 : ℕ) : ℝ) := by
    rw [phi_sq]; push_cast; ring
  rw [heq]
  exact Nat.floor_add_natCast (by positivity) (n + 1)

private lemma one_sub_X_sq_mul_num :
    (1 - X) ^ 2 * num = (1 - X) ^ 2 * den + 1 := by
  set S : PowerSeries ℚ := PowerSeries.mk fun n => ((n + 1 : ℕ) : ℚ)
  have hnum : num = den + S := by
    ext n
    simp only [num, den, S, map_add, coeff_mk, floor_mul_phi_sq, Nat.cast_add]
  have h1 : (1 - X) * S = PowerSeries.mk fun _ => (1 : ℚ) := by
    ext n
    rw [coeff_one_sub_X_mul, coeff_mk]
    match n with
    | 0 => simp [S]
    | j + 1 =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        S, coeff_mk]
      push_cast; ring
  have h2 : (1 - X) ^ 2 * S = 1 := by
    rw [sq, mul_assoc, h1]
    ext n
    rw [coeff_one_sub_X_mul, coeff_one]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]
  rw [hnum, mul_add, h2]

private lemma constantCoeff_den : constantCoeff den = 1 := by
  rw [← coeff_zero_eq_constantCoeff]
  simp [den, floor_phi]

private lemma num_mul_den_inv_eq :
    num * den⁻¹ = 1 + ((1 - X) ^ 2 * den)⁻¹ := by
  have hden_ne : constantCoeff den ≠ 0 := by rw [constantCoeff_den]; norm_num
  have hden_inv : den * den⁻¹ = 1 := PowerSeries.mul_inv_cancel den hden_ne
  have hF_cc : constantCoeff ((1 - X) ^ 2 * den) = 1 := by
    simp [map_mul, map_pow, map_sub, constantCoeff_den]
  have hF_inv : ((1 - X) ^ 2 * den)⁻¹ * ((1 - X) ^ 2 * den) = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [hF_cc]; norm_num)
  have hkey : ((1 - X) ^ 2 * den) * (num * den⁻¹ - 1) = 1 := by
    calc ((1 - X) ^ 2 * den) * (num * den⁻¹ - 1)
        = (1 - X) ^ 2 * num * (den * den⁻¹) - (1 - X) ^ 2 * den := by ring
      _ = ((1 - X) ^ 2 * den + 1) * 1 - (1 - X) ^ 2 * den := by
          rw [one_sub_X_sq_mul_num, hden_inv]
      _ = 1 := by ring
  have hsub : num * den⁻¹ - 1 = ((1 - X) ^ 2 * den)⁻¹ := by
    calc num * den⁻¹ - 1
        = (((1 - X) ^ 2 * den)⁻¹ * ((1 - X) ^ 2 * den)) * (num * den⁻¹ - 1) := by
            rw [hF_inv, one_mul]
      _ = ((1 - X) ^ 2 * den)⁻¹ * (((1 - X) ^ 2 * den) * (num * den⁻¹ - 1)) := by ring
      _ = ((1 - X) ^ 2 * den)⁻¹ := by rw [hkey, mul_one]
  exact eq_add_of_sub_eq' hsub

/-! ### Part 5: Truncated equality and main theorem -/

private lemma coeff_mul_eq_zero_of_le (n : ℕ) (a b : PowerSeries ℚ)
    (hb : ∀ j ≤ n, coeff j b = 0) :
    ∀ i ≤ n, coeff i (a * b) = 0 := by
  intro i hi
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hx2 : x.2 ≤ i := by
    have : x.1 + x.2 = i := (Finset.HasAntidiagonal.mem_antidiagonal).mp hx
    omega
  rw [hb x.2 (le_trans hx2 hi), mul_zero]

private lemma coeff_inv_eq_of_coeff_eq (n : ℕ) (f g : PowerSeries ℚ)
    (hf : constantCoeff f = 1) (hfg : ∀ j ≤ n, coeff j f = coeff j g) :
    coeff n f⁻¹ = coeff n g⁻¹ := by
  have hg : constantCoeff g = 1 := by
    rw [← coeff_zero_eq_constantCoeff, ← hfg 0 (Nat.zero_le n), coeff_zero_eq_constantCoeff]
    exact hf
  have hf_inv : f⁻¹ * f = 1 :=
    PowerSeries.inv_mul_cancel f (by rw [hf]; norm_num)
  have hg_inv : g * g⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel g (by rw [hg]; norm_num)
  have hdiff : f⁻¹ - g⁻¹ = (f⁻¹ * g⁻¹) * (g - f) := by
    calc f⁻¹ - g⁻¹
        = f⁻¹ * (g * g⁻¹) - (f⁻¹ * f) * g⁻¹ := by rw [hg_inv, hf_inv, mul_one, one_mul]
      _ = (f⁻¹ * g⁻¹) * (g - f) := by ring
  have h0 : coeff n (f⁻¹ - g⁻¹) = 0 := by
    rw [hdiff]
    apply coeff_mul_eq_zero_of_le n (f⁻¹ * g⁻¹) (g - f) _ n le_rfl
    intro j hj
    rw [map_sub, hfg j hj, sub_self]
  rw [map_sub] at h0
  exact sub_eq_zero.mp h0

private lemma le_fib_succ (m : ℕ) : m ≤ Nat.fib (m + 1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [Nat.fib_one]
    | 1 => simp [Nat.fib_two]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h2 : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
      rw [Nat.fib_add_two]
      omega

end OMA.S_oeis_a279586_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a279586.main := by
  open OMA.S_oeis_a279586 OMA.S_oeis_a279586_Proof PowerSeries in
  intro n
  refine ⟨n + 2, fun N hN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hn_lt : n < Nat.fib (N + 1) := by
    have := le_fib_succ N
    omega
  rw [num_mul_den_inv_eq, map_add, map_add]
  congr 1
  apply coeff_inv_eq_of_coeff_eq n (T N 1) ((1 - X) ^ 2 * den) (constantCoeff_T N 1 (by omega))
  intro j hj
  have hTQ : T N 1 * (1 - X ^ Nat.fib (N + 1)) = (1 - X) * P N := by
    calc T N 1 * (1 - X ^ Nat.fib (N + 1))
        = T N 1 * ((1 - X) * Q N) := by rw [one_sub_X_mul_Q]
      _ = (1 - X) * (T N 1 * Q N) := by ring
      _ = (1 - X) * P N := by rw [T_mul_Q_eq_P N hN2]
  have hsub :
      T N 1 - (1 - X) ^ 2 * den =
        T N 1 * X ^ Nat.fib (N + 1) + (1 - X) * (P N - (1 - X) * den) := by
    linear_combination hTQ
  have hzero : coeff j (T N 1 - (1 - X) ^ 2 * den) = 0 := by
    rw [hsub, map_add]
    have hterm1 : coeff j (T N 1 * X ^ Nat.fib (N + 1)) = 0 := by
      rw [mul_comm, PowerSeries.coeff_X_pow_mul']
      have : ¬ Nat.fib (N + 1) ≤ j := by omega
      simp [this]
    have hterm2 : coeff j ((1 - X) * (P N - (1 - X) * den)) = 0 := by
      apply coeff_mul_eq_zero_of_le n (1 - X) (P N - (1 - X) * den) _ j hj
      intro i hi
      rw [map_sub, coeff_P, coeff_one_sub_X_mul_den]
      have hilt : i < Nat.fib (N + 1) := by omega
      simp [hilt]
    rw [hterm1, hterm2, add_zero]
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

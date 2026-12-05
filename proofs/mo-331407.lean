import OMAStatements.S_mo_331407
import Mathlib

open OMA.S_mo_331407

private lemma iteratedDeriv_pTerm (n : ℕ) :
    ∀ k : ℕ, ∀ u : ℝ, iteratedDeriv k (fun x => (1 - x) ^ n) u = pTerm n k u
  | 0, u => by simp [pTerm]
  | k + 1, u => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun x => (1 - x) ^ n) = fun x => pTerm n k x :=
      funext (iteratedDeriv_pTerm n k)
    rw [hfun]
    unfold pTerm
    by_cases hkn : k < n
    · have h1 : HasDerivAt (fun x : ℝ => (1 - x) ^ (n - k))
          (((n - k : ℕ) : ℝ) * (1 - u) ^ (n - k - 1) * (-1)) u := by
        have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := (hasDerivAt_id u).const_sub (1 : ℝ)
        exact hsub.pow (n - k)
      have h2 := h1.const_mul ((-1 : ℝ) ^ k * ((n.descFactorial k : ℕ) : ℝ))
      rw [h2.deriv]
      have hdesc : n.descFactorial (k + 1) = (n - k) * n.descFactorial k :=
        Nat.descFactorial_succ n k
      have hsub_eq : n - (k + 1) = n - k - 1 := rfl
      rw [hdesc, hsub_eq, Nat.cast_mul, pow_succ]
      ring
    · have hdesc : n.descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      have hnk : n - k = 0 := by omega
      simp only [hnk, pow_zero, mul_one, deriv_const, hdesc, Nat.cast_zero, mul_zero, zero_mul]

private lemma iteratedDeriv_logTerm :
    ∀ k : ℕ, ∀ u : ℝ, u < 1 → iteratedDeriv k (fun x => Real.log (1 - x)) u = logTerm k u
  | 0, u, _ => by simp [logTerm]
  | 1, u, hu => by
    rw [iteratedDeriv_succ, iteratedDeriv_zero]
    have hpos : 0 < 1 - u := by linarith
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := (hasDerivAt_id u).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - u)) u :=
      hsub.log hpos.ne'
    rw [hlog.deriv]
    simp [logTerm, div_eq_mul_inv]
  | k + 2, u, hu => by
    rw [iteratedDeriv_succ]
    have hnhds : Set.Iio (1 : ℝ) ∈ nhds u := isOpen_Iio.mem_nhds hu
    have hev : iteratedDeriv (k + 1) (fun x => Real.log (1 - x)) =ᶠ[nhds u]
        fun x => logTerm (k + 1) x := by
      filter_upwards [hnhds] with x hx
      exact iteratedDeriv_logTerm (k + 1) x hx
    rw [hev.deriv_eq]
    have hpos : 0 < 1 - u := by linarith
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := (hasDerivAt_id u).const_sub (1 : ℝ)
    have hzpow : HasDerivAt (fun x : ℝ => (1 - x) ^ (-1 - (k : ℤ)))
        ((((-1 - (k : ℤ) : ℤ) : ℝ)) * (1 - u) ^ (-1 - (k : ℤ) - 1) * (-1)) u := by
      have hz := hasDerivAt_zpow (-1 - (k : ℤ)) (1 - u) (Or.inl hpos.ne')
      exact hz.comp u hsub
    have hconst := hzpow.const_mul ((-1 : ℝ) ^ (k + 1) * ((-1 : ℝ) ^ k * (k.factorial : ℝ)))
    have heq_fun : (fun x : ℝ => logTerm (k + 1) x) =
        (fun x : ℝ => (-1 : ℝ) ^ (k + 1) * ((-1 : ℝ) ^ k * (k.factorial : ℝ)) *
          (1 - x) ^ (-1 - (k : ℤ))) := by
      funext x; simp [logTerm, mul_assoc]
    rw [heq_fun, hconst.deriv]
    simp only [logTerm]
    have hexp : (-1 - (k : ℤ) - 1 : ℤ) = -1 - ((k + 1 : ℕ) : ℤ) := by omega
    rw [hexp, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    rw [pow_succ (-1 : ℝ) (k + 1), pow_succ (-1 : ℝ) k]
    ring

private lemma iteratedDeriv_denTerm (n : ℕ) (t : ℝ) :
    ∀ k : ℕ, ∀ u : ℝ, u * t < 1 →
      iteratedDeriv k (fun x => (1 - x * t) ^ (-(n + 1 : ℤ))) u = denTerm n k t u
  | 0, u, _ => by simp [denTerm]
  | k + 1, u, hut => by
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {x : ℝ | x * t < 1} := isOpen_lt (continuous_id.mul continuous_const) continuous_const
    have hev : iteratedDeriv k (fun x => (1 - x * t) ^ (-(n + 1 : ℤ))) =ᶠ[nhds u]
        fun x => denTerm n k t x := by
      filter_upwards [hopen.mem_nhds hut] with x hx
      exact iteratedDeriv_denTerm n t k x hx
    rw [hev.deriv_eq]
    have hpos : 0 < 1 - u * t := by linarith
    have hsub : HasDerivAt (fun x : ℝ => 1 - x * t) (-t) u := by
      have hm : HasDerivAt (fun x : ℝ => x * t) t u := by
        simpa using (hasDerivAt_id u).mul_const t
      exact hm.const_sub (1 : ℝ)
    have hzpow : HasDerivAt (fun x : ℝ => (1 - x * t) ^ (-(n + 1 : ℤ) - (k : ℤ)))
        ((((-(n + 1 : ℤ) - (k : ℤ) : ℤ) : ℝ)) * (1 - u * t) ^ (-(n + 1 : ℤ) - (k : ℤ) - 1) * (-t)) u := by
      have hz := hasDerivAt_zpow (-(n + 1 : ℤ) - (k : ℤ)) (1 - u * t) (Or.inl hpos.ne')
      exact hz.comp u hsub
    let C : ℝ := t ^ k * ((-1 : ℝ) ^ k * ∏ j ∈ Finset.range k, ((-(n + 1 : ℤ) : ℝ) - j))
    have hconst := hzpow.const_mul C
    have heq_fun : (fun x : ℝ => denTerm n k t x) =
        fun x => C * (1 - x * t) ^ (-(n + 1 : ℤ) - (k : ℤ)) := by
      funext x; dsimp only [C, denTerm]; ring
    rw [heq_fun, hconst.deriv]
    dsimp only [C, denTerm]
    rw [Finset.prod_range_succ]
    have hexp : (-(n + 1 : ℤ) - (k : ℤ) - 1 : ℤ) = -(n + 1 : ℤ) - ((k + 1 : ℕ) : ℤ) := by omega
    rw [hexp, pow_succ t k, pow_succ (-1 : ℝ) k]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_mo_331407.main := by
  intro n t u hn ht0 ht1 hu0 hu1
  have hut : u * t < 1 := by nlinarith
  have h1u_pos : 0 < 1 - u := by linarith
  have h1ut_pos : 0 < 1 - u * t := by linarith
  let g1 : ℝ → ℝ := fun x => (1 - x) ^ n
  let g2 : ℝ → ℝ := fun x => Real.log (1 - x)
  let g3 : ℝ → ℝ := fun x => (1 - x * t) ^ (-(n + 1 : ℤ))
  have hf_eq : f n t = (fun x => g1 x * g2 x) * g3 := by
    funext x
    simp only [f, g1, g2, g3, Pi.mul_apply, div_eq_mul_inv, zpow_neg]
    norm_cast
  have hg1_cd : ContDiffAt ℝ n g1 u := by fun_prop
  have hg2_cd : ContDiffAt ℝ n g2 u :=
    ((contDiffAt_const.sub contDiffAt_id).log h1u_pos.ne')
  have hg3_cd : ContDiffAt ℝ n g3 u := by
    have hlin : ContDiffAt ℝ n (fun x : ℝ => 1 - x * t) u :=
      contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)
    have hpos_pow : ContDiffAt ℝ n (fun x : ℝ => ((1 - x * t) ^ (n + 1))⁻¹) u :=
      (hlin.pow (n + 1)).inv (pow_ne_zero (n + 1) h1ut_pos.ne')
    have heq : g3 = fun x : ℝ => ((1 - x * t) ^ (n + 1))⁻¹ := by
      funext x
      simp only [g3, zpow_neg]
      norm_cast
    rw [heq]
    exact hpos_pow
  have hleib1 : iteratedDeriv n (f n t) u =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i (fun x => g1 x * g2 x) u * iteratedDeriv (n - i) g3 u := by
    rw [hf_eq]
    have h := iteratedDeriv_mul (hg1_cd.mul hg2_cd) hg3_cd
    rw [h]
  have hleib2 : ∀ i ∈ Finset.range (n + 1),
      iteratedDeriv i (fun x => g1 x * g2 x) u =
        ∑ j ∈ Finset.range (i + 1),
          (i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u := by
    intro i hi
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hi_le' : (i : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hi_le
    have h1 := hg1_cd.of_le hi_le'
    have h2 := hg2_cd.of_le hi_le'
    have hm := iteratedDeriv_mul h1 h2
    change iteratedDeriv i (g1 * g2) u = _
    rw [hm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iteratedDeriv_pTerm n j u, iteratedDeriv_logTerm (i - j) u hu1]
  rw [hleib1]
  have hexpand : ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * iteratedDeriv i (fun x => g1 x * g2 x) u * iteratedDeriv (n - i) g3 u =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
        (n.choose i : ℝ) * ((i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u) *
          denTerm n (n - i) t u := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hleib2 i hi, iteratedDeriv_denTerm n t (n - i) u hut, Finset.mul_sum, Finset.sum_mul]
  rw [hexpand]
  unfold bound
  calc |∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
        (n.choose i : ℝ) * ((i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u) *
          denTerm n (n - i) t u|
      ≤ ∑ i ∈ Finset.range (n + 1), |∑ j ∈ Finset.range (i + 1),
        (n.choose i : ℝ) * ((i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u) *
          denTerm n (n - i) t u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (i + 1),
        |(n.choose i : ℝ) * ((i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u) *
          denTerm n (n - i) t u| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _

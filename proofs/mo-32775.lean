import OMAStatements.S_mo_32775
import Mathlib

open OMA.S_mo_32775 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_32775.main := by
  intro s
  have gz : ∀ (q : ℂ) (n k : ℕ), n < k → gaussian q n k = 0 := by
    intro q n
    induction n with
    | zero =>
      intro k hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp [gaussian]
    | succ n ih =>
      intro k hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have : gaussian q (n+1) (k'+1) = gaussian q n k' + q ^ (k'+1) * gaussian q n (k'+1) := by
        simp [gaussian]
      simp [this, ih k' (by omega), ih (k'+1) (by omega)]
  obtain ⟨B, hBc⟩ : ∃ B : ℂ → Module.End ℂ (Polynomial ℂ),
      ∀ q f, B q f = X * f + C s * f.comp (C q * X) - C s * f := by
    refine ⟨fun q => LinearMap.mulLeft ℂ (X : Polynomial ℂ) +
      s • ((Polynomial.aeval (C q * X : Polynomial ℂ)).toLinearMap - LinearMap.id), ?_⟩
    intro q f
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply,
      Polynomial.comp_eq_aeval, Polynomial.smul_eq_C_mul]
    ring
  have hB1 : ∀ f, B 1 f = X * f := by
    intro f
    simp [hBc]
  have hT : ∀ q f, (B q + algebraMap ℂ (Module.End ℂ (Polynomial ℂ)) s) f
      = X * f + C s * f.comp (C q * X) := by
    intro q f
    rw [LinearMap.add_apply, hBc, Module.algebraMap_end_apply, Polynomial.smul_eq_C_mul]
    ring
  refine ⟨fun n => (X + C s) ^ n, B, fun n => rfl, hB1, ?_⟩
  intro q n j
  have key : ∀ n j, ((((B q + algebraMap ℂ (Module.End ℂ (Polynomial ℂ)) s)) ^ n)
      (1 : Polynomial ℂ)).coeff j = gaussian q n j * s ^ (n - j) := by
    intro n
    induction n with
    | zero =>
      intro j
      cases j with
      | zero => simp [gaussian]
      | succ j => simp [gaussian, Polynomial.coeff_one]
    | succ n ih =>
      intro j
      rw [pow_succ', Module.End.mul_apply, hT]
      cases j with
      | zero =>
        simp [Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_mul,
          Polynomial.comp_C_mul_X_coeff, ih, gaussian] <;> ring
      | succ j =>
        have hg : gaussian q (n+1) (j+1) = gaussian q n j + q ^ (j+1) * gaussian q n (j+1) := by
          simp [gaussian]
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
          Polynomial.comp_C_mul_X_coeff, ih, hg]
        by_cases h : j + 1 ≤ n
        · have e1 : n - j = (n - (j+1)) + 1 := by omega
          have e3 : n + 1 - (j + 1) = (n - (j+1)) + 1 := by omega
          rw [e1, e3]
          ring
        · rw [gz q n (j+1) (by omega)]
          have : n + 1 - (j + 1) = n - j := by omega
          rw [this]
          ring
  have hA : aeval (B q) ((X + C s) ^ n)
      = (B q + algebraMap ℂ (Module.End ℂ (Polynomial ℂ)) s) ^ n := by
    simp [map_pow]
  show ((aeval (B q)) ((X + C s) ^ n) (1 : Polynomial ℂ)).coeff j = _
  rw [hA]
  exact key n j

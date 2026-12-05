import OMAStatements.S_mo_289016
import Mathlib

theorem OMA.shift_single (S : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
    (hS : ∀ v, (S v) 0 = 0 ∧ ∀ j : ℕ, (S v) (j + 1) = v j) (k : ℕ) :
    S (lp.single 2 k (1:ℂ)) = lp.single 2 (k+1) (1:ℂ) := by
  ext j
  cases j with
  | zero => rw [(hS _).1, lp.single_apply]; simp
  | succ j =>
    rw [(hS _).2 j, lp.single_apply, lp.single_apply]
    by_cases hj : j = k
    · subst hj; simp
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (by omega)]

theorem OMA.pow_single (S : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
    (hS : ∀ v, (S v) 0 = 0 ∧ ∀ j : ℕ, (S v) (j + 1) = v j) (k : ℕ) :
    (S ^ k) (lp.single 2 0 (1:ℂ)) = lp.single 2 k (1:ℂ) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ContinuousLinearMap.mul_apply, ih, OMA.shift_single S hS]

theorem OMA.single_linInd :
    LinearIndependent ℂ (fun k : ℕ => (lp.single 2 k (1:ℂ) : lp (fun _ : ℕ => ℂ) 2)) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  let ev : lp (fun _ : ℕ => ℂ) 2 →ₗ[ℂ] ℂ :=
    { toFun := fun v => v i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h1 := congrArg ev hc
  rw [map_sum, map_zero] at h1
  have h2 : ∀ k ∈ s, ev (c k • (lp.single 2 k (1:ℂ) : lp (fun _ : ℕ => ℂ) 2)) = if k = i then c k else 0 := by
    intro k _
    show (c k • (lp.single 2 k (1:ℂ) : lp (fun _ : ℕ => ℂ) 2)) i = _
    rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply]
    by_cases hk : k = i
    · subst hk; simp
    · rw [Pi.single_eq_of_ne (Ne.symm hk)]; simp [hk]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' s i] at h1
  simpa [hi] using h1

theorem OMA.solution : type_of% @OMA.S_mo_289016.main := by
  intro h
  obtain ⟨S, hS, ⟨e⟩⟩ := h ℂ (((1:ℂ) + Complex.I) • (1 : ℂ →L[ℂ] ℂ)) 1 one_ne_zero (star_one _)
    (mul_one _) (by
      rw [star_smul, star_one, smul_mul_smul_comm, mul_one]
      have : star ((1:ℂ) + Complex.I) * ((1:ℂ) + Complex.I) = 2 := by
        apply Complex.ext <;> simp <;> norm_num
      rw [this, two_smul])
  have hYfin : FiniteDimensional ℂ (StarAlgebra.elemental ℂ (((1:ℂ) + Complex.I) • (1 : ℂ →L[ℂ] ℂ))) :=
    FiniteDimensional.of_injective
      ((StarAlgebra.elemental ℂ (((1:ℂ) + Complex.I) • (1 : ℂ →L[ℂ] ℂ))).subtype.toAlgHom.toLinearMap)
      Subtype.val_injective
  have hSfin : FiniteDimensional ℂ (StarAlgebra.elemental ℂ S) :=
    LinearEquiv.finiteDimensional e.toAlgEquiv.toLinearEquiv
  let g : ℕ → StarAlgebra.elemental ℂ S :=
    fun k => ⟨S ^ k, pow_mem (StarAlgebra.elemental.self_mem ℂ S) k⟩
  let φ : StarAlgebra.elemental ℂ S →ₗ[ℂ] lp (fun _ : ℕ => ℂ) 2 :=
    { toFun := fun T => (T : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2) (lp.single 2 0 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : LinearIndependent ℂ g := by
    apply LinearIndependent.of_comp φ
    have : (φ ∘ g) = fun k : ℕ => (lp.single 2 k (1:ℂ) : lp (fun _ : ℕ => ℂ) 2) := by
      funext k
      exact OMA.pow_single S hS k
    rw [this]
    exact OMA.single_linInd
  haveI := hg.finite
  exact not_finite ℕ

import OMAStatements.S_mo_158154
import Mathlib

open Filter MeasureTheory OMA.S_mo_158154
open scoped Topology NNReal

private theorem free_eq_zero (u : ℤ → ℂ) (hu : Tendsto u cofinite (𝓝 0))
    (e : ℂ) (he : ∀ n : ℤ, u (n + 1) + u (n - 1) = e * u n) : ∀ n, u n = 0 := by
  classical
  let d : ℤ → ℂ := fun n => u (n - 1) * u (n + 1) - u n ^ 2
  have hd (n : ℤ) : d (n + 1) = d n := by
    dsimp [d]
    rw [show n + 1 - 1 = n by omega]
    have h1 : u (n + 1 + 1) = e * u (n + 1) - u n := by
      have h := he (n + 1)
      rw [show n + 1 - 1 = n by omega] at h
      exact eq_sub_of_add_eq h
    have h0 : u (n - 1) = e * u n - u (n + 1) := eq_sub_of_add_eq' (he n)
    rw [h1, h0]
    ring
  have hconst (n : ℤ) : d n = d 0 := by
    induction n using Int.induction_on with
    | zero => rfl
    | succ i ih => exact (hd _).trans ih
    | pred i ih => simpa only [sub_add_cancel] using ((hd (- (i : ℤ) - 1)).symm.trans (by simpa only [sub_add_cancel] using ih))
  have hm : Tendsto (fun n : ℤ => u (n - 1)) cofinite (𝓝 0) :=
    hu.comp (Function.Injective.tendsto_cofinite (f := fun n : ℤ => n - 1) (fun a b h => by dsimp at h; omega))
  have hp : Tendsto (fun n : ℤ => u (n + 1)) cofinite (𝓝 0) :=
    hu.comp (Function.Injective.tendsto_cofinite (f := fun n : ℤ => n + 1) (fun a b h => by dsimp at h; omega))
  have hz : Tendsto d cofinite (𝓝 0) := by
    simpa [d] using (hm.mul hp).sub (hu.pow 2)
  have hd0 : d 0 = 0 := by
    have h : d = fun _ => d 0 := funext hconst
    rw [h] at hz
    exact tendsto_nhds_unique tendsto_const_nhds hz
  have hprod (n : ℤ) : ‖u (n - 1)‖ * ‖u (n + 1)‖ = ‖u n‖ ^ 2 := by
    have h : u (n - 1) * u (n + 1) = u n ^ 2 := sub_eq_zero.mp ((hconst n).trans hd0)
    simpa using congrArg norm h
  intro k
  by_contra hk
  have hkpos := norm_pos_iff.mpr hk
  have hfin := eventually_cofinite.mp ((tendsto_zero_iff_norm_tendsto_zero.mp hu).eventually_lt_const hkpos)
  let s := hfin.toFinset
  have hmem (i : ℤ) : i ∈ s ↔ ‖u k‖ ≤ ‖u i‖ := by simp [s]
  obtain ⟨m, hm', hmax⟩ := s.exists_max_image (fun i => ‖u i‖) ⟨k, (hmem k).mpr le_rfl⟩
  have hkm := (hmem m).mp hm'
  have hub (i : ℤ) : ‖u i‖ ≤ ‖u m‖ := by
    by_cases hi : i ∈ s
    · exact hmax i hi
    · exact (le_of_not_ge (fun h => hi ((hmem i).mpr h))).trans hkm
  let t := s.filter (fun i => ‖u i‖ = ‖u m‖)
  have htm : m ∈ t := by simp [t, hm']
  obtain ⟨a, ha, hlast⟩ := t.exists_max_image id ⟨m, htm⟩
  have ham : ‖u a‖ = ‖u m‖ := (Finset.mem_filter.mp ha).2
  have hsmall : ‖u (a + 1)‖ < ‖u m‖ := by
    apply lt_of_le_of_ne (hub _) ?_
    intro h
    have hh : a + 1 ∈ t := Finset.mem_filter.mpr ⟨(hmem _).mpr (h ▸ hkm), h⟩
    have := hlast _ hh
    simp only [id_eq] at this
    omega
  have hlt := mul_lt_mul_of_pos_left hsmall (hkpos.trans_le hkm)
  have hle := mul_le_mul_of_nonneg_right (hub (a-1)) (norm_nonneg (u (a+1)))
  have h := hprod a
  rw [ham, pow_two] at h
  linarith

private theorem lp_vanish (u : lp (fun _ : ℤ => ℂ) 2) : Tendsto (fun n => u n) cofinite (𝓝 0) := by
  have h : Summable (fun n => ‖u n‖ ^ (2 : ℕ)) := by
    simpa using Memℓp.summable (p := 2) (by norm_num) (lp.memℓp u)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto 0).comp h.tendsto_cofinite_zero

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158154.main) := by
  intro h
  obtain ⟨ω, hd⟩ := (h (1/2) (by norm_num) (by norm_num) (by norm_num) 1 (by decide) (fun _ => 0)).exists
  have hs : eigenspan (fun _ => 0) = ⊥ := by
    apply le_antisymm (Submodule.span_le.mpr ?_) bot_le
    intro u hu
    obtain ⟨e, he⟩ := hu
    apply (Submodule.mem_bot ℂ).mpr
    apply lp.ext
    funext n
    exact free_eq_zero u (lp_vanish u) e (by simpa using he) n
  change Dense (eigenspan (fun _ => 0) : Set (lp (fun _ : ℤ => ℂ) 2)) at hd
  rw [hs] at hd
  change Dense ({0} : Set (lp (fun _ : ℤ => ℂ) 2)) at hd
  have hh := hd (lp.single (E := fun _ : ℤ => ℂ) 2 0 1)
  rw [closure_singleton] at hh
  have heq : lp.single (E := fun _ : ℤ => ℂ) 2 0 1 = 0 := hh
  have := congrArg (fun v : lp (fun _ : ℤ => ℂ) 2 => v 0) heq
  simpa [lp.single_apply] using this

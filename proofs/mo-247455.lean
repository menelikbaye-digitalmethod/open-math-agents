import OMAStatements.S_mo_247455
import Mathlib
open OMA.S_mo_247455 Filter Topology
private noncomputable def flow (t : ℝ) (p : M) : M := ((t : C) + p.1, Real.exp t * p.2)
private noncomputable def liftF (t : ℝ) (p : ℝ × ℝ) := (t + p.1, Real.exp t * p.2)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247455.main) := by
  intro h
  have hs : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry liftF) := by unfold liftF Function.uncurry; fun_prop
  have hproj : ∀ t p, proj (liftF t p) = flow t (proj p) := by simp [liftF, proj, flow]
  have hz : ∀ p, flow 0 p = p := by intro p; simp [flow]
  have ha : ∀ s t p, flow (s+t) p = flow s (flow t p) := by intro s t p; simp [flow, Real.exp_add, mul_assoc, add_assoc]
  have hr : ∀ p, deriv (fun t => liftF t p) 0 ≠ 0 := by
    intro p
    have hh := ((hasDerivAt_id (0:ℝ)).add_const p.1).prodMk ((Real.hasDerivAt_exp 0).mul_const p.2)
    change deriv (fun t : ℝ => (id t + p.1, Real.exp t * p.2)) 0 ≠ 0
    rw [hh.deriv]; simp
  have hd : ∀ p, ¬ Dense (Set.range (fun t => flow t p)) := by
    intro p d
    by_cases hp : 0 ≤ p.2
    · have sub : Set.range (fun t => flow t p) ⊆ {q : M | 0 ≤ q.2} := by rintro _ ⟨t,rfl⟩; exact mul_nonneg (Real.exp_pos _).le hp
      have := closure_minimal sub (isClosed_le continuous_const continuous_snd)
      rw [d.closure_eq] at this
      exact (by norm_num : ¬ (0:ℝ) ≤ -1) (this (Set.mem_univ ((0,-1):M)))
    · have sub : Set.range (fun t => flow t p) ⊆ {q : M | q.2 ≤ 0} := by rintro _ ⟨t,rfl⟩; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (le_of_not_ge hp)
      have := closure_minimal sub (isClosed_le continuous_snd continuous_const)
      rw [d.closure_eq] at this
      exact (by norm_num : ¬ (1:ℝ) ≤ 0) (this (Set.mem_univ ((0,1):M)))
  obtain ⟨f,hf,hi,p,q,hn⟩ := h flow liftF hs hproj hr hz ha hd
  have flat (x : M) : f x = f (x.1,0) := by
    have lim : Tendsto (fun n : ℕ => flow (-(n:ℝ)) x) atTop (𝓝 (x.1,0)) := by
      apply Tendsto.prodMk_nhds
      · have zero (n : ℕ) : ((-(n:ℝ) : ℝ) : C) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨-(n:ℤ), by simp⟩
        simpa [flow,zero] using (tendsto_const_nhds (x := x.1) (f := atTop (α := ℕ)))
      · simpa [flow, Function.comp_def] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).mul_const x.2
    have hl := hf.continuousAt.tendsto.comp lim
    exact tendsto_nhds_unique (f := fun n : ℕ => f (flow (-(n:ℝ)) x)) (by simpa [hi] using (tendsto_const_nhds (x := f x) (f := atTop (α := ℕ)))) hl
  have base (u v : C) : f (u,0) = f (v,0) := by
    induction u using Quotient.inductionOn with | _ a =>
      induction v using Quotient.inductionOn with | _ b =>
        simpa [flow, AddCircle.coe_sub] using (hi (a-b) ((b:C),0))
  exact hn ((flat p).trans ((base _ _).trans (flat q).symm))

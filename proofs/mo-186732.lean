import OMAStatements.S_mo_186732
import Mathlib

namespace MO186732
open OMA.S_mo_186732

noncomputable abbrev X := lp (fun _ : ℕ => ℝ) 2

noncomputable def e (n : ℕ) : X := lp.single 2 n (1 : ℝ)

lemma e_apply (i n : ℕ) : (e i) n = if n = i then 1 else 0 := by
  simp only [e, lp.single_apply, Pi.single_apply]

lemma norm_e (n : ℕ) : ‖e n‖ = 1 := by
  rw [e, lp.norm_single (by norm_num)]; simp

lemma e_li : LinearIndependent ℝ e := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have := congrArg (fun v : X => v i) hg
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, e_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  simpa [hi] using this

/-- an unbounded linear functional with `φ (e n) = n` -/
noncomputable def ψ : Submodule.span ℝ (Set.range e) →ₗ[ℝ] ℝ :=
  (Module.Basis.span e_li).constr ℝ (fun n => (n : ℝ))

lemma exists_φ : ∃ φ : X →ₗ[ℝ] ℝ, ∀ n, φ (e n) = n := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ψ
  refine ⟨φ, fun n => ?_⟩
  have h := LinearMap.congr_fun hφ ((Module.Basis.span e_li) n)
  rw [LinearMap.comp_apply, Submodule.subtype_apply, ψ, Module.Basis.constr_basis] at h
  rwa [Module.Basis.span_apply] at h

noncomputable def φ : X →ₗ[ℝ] ℝ := Classical.choose exists_φ
lemma φ_e (n : ℕ) : φ (e n) = n := Classical.choose_spec exists_φ n

lemma φ_not_cont : ¬ Continuous φ := by
  intro hc
  let L : X →L[ℝ] ℝ := ⟨φ, hc⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ‖L‖
  have h := L.le_opNorm (e n)
  rw [norm_e, mul_one] at h
  have : ‖L (e n)‖ = n := by
    show ‖φ (e n)‖ = n
    rw [φ_e]; simp
  linarith

noncomputable abbrev Y := LinearMap.graph φ

noncomputable def A : X →ₗ[ℝ] Y where
  toFun x := ⟨(x, φ x), (LinearMap.mem_graph_iff φ _).mpr rfl⟩
  map_add' x y := by apply Subtype.ext; simp
  map_smul' c x := by apply Subtype.ext; simp

lemma graph_eq : {p : X × Y | p.2 = A p.1} = {p : X × Y | (p.2 : X × ℝ).1 = p.1} := by
  ext ⟨x, g⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h; rw [h]; rfl
  · intro h
    apply Subtype.ext
    have hg := (LinearMap.mem_graph_iff φ _).mp g.2
    show (g : X × ℝ) = (x, φ x)
    exact Prod.ext h (by rw [hg, h])

theorem solution : type_of% @OMA.S_mo_186732.main := by
  intro h
  have hcl : IsClosed {p : X × Y | p.2 = A p.1} := by
    rw [graph_eq]
    exact isClosed_eq (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      continuous_fst
  have hA := h X Y A hcl
  apply φ_not_cont
  have : (φ : X → ℝ) = fun x => ((A x : Y) : X × ℝ).2 := rfl
  rw [this]
  exact continuous_snd.comp (continuous_subtype_val.comp hA)

end MO186732

theorem OMA.solution : type_of% @OMA.S_mo_186732.main := MO186732.solution

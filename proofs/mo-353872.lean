import OMAStatements.S_mo_353872
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_353872.main := by
  classical
  intro U B P T D G _ _ _ _ _ _ _ _ _ _ _ _ q hq dq p hp gp torsor c change x₀ y₀ h₀
  let fq : C(U, B) := ⟨q, hq⟩
  obtain ⟨s, hs₀, hbase⟩ :=
    (hp.existsUnique_continuousMap_lifts fq x₀ y₀ h₀).exists
  have hs : Continuous s := s.continuous
  have base (x : U) : p (s x) = q x := congrFun hbase x
  have ex (d : D) : ∃! g : G, g • s x₀ = s (d • x₀) :=
    torsor (s x₀) (s (d • x₀)) (by rw [base, base, dq])
  let r : D → G := fun d => Classical.choose (ex d)
  have hr (d : D) : r d • s x₀ = s (d • x₀) := (Classical.choose_spec (ex d)).1
  have eqv (d : D) (x : U) : s (d • x) = r d • s x := by
    have he : p ∘ (fun t => s (d • t)) = p ∘ (fun t => r d • s t) := by
      funext t
      dsimp only [Function.comp_apply]
      rw [base, dq, gp, base]
    exact congrFun (hp.eq_of_comp_eq
      (hs.comp (continuous_const_smul d))
      ((continuous_const_smul (r d)).comp hs) he x₀ (hr d).symm) x
  let ρ : D →* G :=
    { toFun := r
      map_one' := (ex 1).unique (hr 1) (by simp)
      map_mul' := fun a b => (ex (a * b)).unique (hr (a*b)) (by
        rw [mul_smul, hr b, ← eqv a, mul_smul]) }
  exact ⟨s, ρ, hs, hbase, hs₀, fun d x =>
    (congrArg c (eqv d x)).trans (change _ _)⟩

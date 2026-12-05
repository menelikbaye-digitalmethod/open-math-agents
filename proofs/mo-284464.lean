import OMAStatements.S_mo_284464

open OMA.S_mo_284464
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_284464.main := by
  classical
  intro R M I _ _ _
  constructor
  · intro h N _ _
    let P := ∀ i, N i
    let inc : P →ₗ[R] (I → P) := LinearMap.pi fun i =>
      (LinearMap.single R N i).comp (LinearMap.proj i)
    let ret : (I → P) →ₗ[R] P := LinearMap.pi fun i =>
      (LinearMap.proj i : P →ₗ[R] N i).comp (LinearMap.proj i)
    let incT : M ⊗[R] P →ₗ[R] M ⊗[R] (I → P) := TensorProduct.map LinearMap.id inc
    let retT : M ⊗[R] (I → P) →ₗ[R] M ⊗[R] P := TensorProduct.map LinearMap.id ret
    have retract : retT.comp incT = LinearMap.id := by
      apply TensorProduct.ext'
      intro m p
      simp only [retT, incT, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
      congr 1
      funext i
      change (Pi.single i (p i) : P) i = p i
      exact Pi.single_eq_same i (p i)
    have commute (i : I) :
        (LinearMap.proj i).comp ((comparison (R := R) (M := M) (fun _ : I => P)).comp incT) =
          (TensorProduct.map (LinearMap.id : M →ₗ[R] M) (LinearMap.single R N i)).comp
            ((LinearMap.proj i).comp (comparison (R := R) (M := M) N)) := by
      apply TensorProduct.ext'
      intro m p
      simp [comparison, incT, inc, TensorProduct.map_tmul] <;> rfl
    intro x y hxy
    have he : incT x = incT y := (h P) (by
      funext i
      have hx := LinearMap.congr_fun (commute i) x
      have hy := LinearMap.congr_fun (commute i) y
      simp only [LinearMap.comp_apply, LinearMap.proj_apply] at hx hy
      rw [hx, hy, hxy])
    simpa only [← LinearMap.comp_apply, retract, LinearMap.id_apply] using congrArg retT he
  · intro h P _ _
    exact h (fun _ : I => P)

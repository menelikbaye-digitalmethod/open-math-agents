import OMAStatements.S_mo_354306

open OMA.S_mo_354306

/-- The answer's counterexample A = K: the quiver with one vertex and no arrows is connected and
acyclic, its path algebra over ℝ is ℝ itself, and ℝ ≅ ℝ ⊗_ℝ ℝ as bimodules. -/
theorem OMA.solution : type_of% @OMA.S_mo_354306.main := by
  intro h
  let Q : Quiver.{0} (Fin 1) := ⟨fun _ _ => Empty⟩
  have hlen : ∀ (i j : Fin 1) (p : Quiver.Path i j), p.length = 0 := by
    intro i j p
    cases p with
    | nil => rfl
    | cons _ e => exact (e : Empty).elim
  let p0 : Paths 1 := ⟨0, 0, Quiver.Path.nil⟩
  have hP : ∀ x : Paths 1, x = p0 := by
    intro x
    obtain ⟨i, j, p⟩ := x
    cases p with
    | nil => obtain rfl : i = 0 := Subsingleton.elim _ _; rfl
    | cons _ e => exact (e : Empty).elim
  have pres : presented ℝ ℝ 1 := by
    refine ⟨Finsupp.lapply p0, fun x => ⟨Finsupp.single p0 x, by simp⟩, ?_, ?_, ?_⟩
    · intro i j k p r
      rw [hP ⟨i, j, p⟩, hP ⟨j, k, r⟩, hP ⟨i, k, p.comp r⟩]
      simp
    · intro i j k l p r hjk
      exact absurd (Subsingleton.elim j k) hjk
    · intro c hc p _
      rw [hP p]
      exact hc
  have tf : tensorForm ℝ ℝ ℝ (fun a b z w => w = a * z * b) := by
    refine ⟨ModuleCat.of ℝ ℝ, ModuleCat.of ℝ ℝ, Algebra.lmul ℝ ℝ,
      ({ toFun := fun b => b.unop • LinearMap.id
         map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ } :
        @AlgHom ℝ ℝᵐᵒᵖ (Module.End ℝ (ModuleCat.of ℝ ℝ)) _ _ _ MulOpposite.instAlgebra _),
      TensorProduct.lid ℝ ℝ, ?_⟩
    · simp; rfl
    · intro a b; ext; simp [mul_comm]
    · simp
    · intro a b; ext; simp
    · intro c; ext; simp
    · intro a b x y
      simp
      ring
  exact (h ℝ ℝ 1 one_pos (fun i j => by rw [Subsingleton.elim i j]; exact Relation.EqvGen.refl _)
    (fun i p => hlen i i p) pres).1 tf

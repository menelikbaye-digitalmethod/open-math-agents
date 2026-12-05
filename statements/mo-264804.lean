import Mathlib

namespace OMA.S_mo_264804

open scoped TensorProduct

abbrev H := EuclideanSpace ℂ (Fin 2)

noncomputable def toCoord2 : H ⊗[ℂ] H →ₗ[ℂ] (Fin 2 → Fin 2 → ℂ) :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y i j => x i * y j
          map_add' := fun y₁ y₂ => by ext i j; simp [mul_add]
          map_smul' := fun c y => by ext i j; simp; ring }
      map_add' := fun x₁ x₂ => by ext y i j; simp [add_mul]
      map_smul' := fun c x => by ext y i j; simp; ring }

noncomputable def toCoord3 : (H ⊗[ℂ] H) ⊗[ℂ] H →ₗ[ℂ] (Fin 2 → Fin 2 → Fin 2 → ℂ) :=
  TensorProduct.lift
    { toFun := fun t =>
        { toFun := fun z i j k => toCoord2 t i j * z k
          map_add' := fun z₁ z₂ => by ext i j k; simp [mul_add]
          map_smul' := fun c z => by ext i j k; simp; ring }
      map_add' := fun t₁ t₂ => by ext z i j k; simp [map_add, add_mul]
      map_smul' := fun c t => by ext z i j k; simp [map_smul]; ring }

noncomputable def innerT (w t : (H ⊗[ℂ] H) ⊗[ℂ] H) : ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, starRingEnd ℂ (toCoord3 w i j k) * toCoord3 t i j k

noncomputable def projNorm (w : (H ⊗[ℂ] H) ⊗[ℂ] H) : ℝ :=
  sInf { s : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (x y z : Fin m → H),
    (∀ j, ‖x j‖ ≤ 1 ∧ ‖y j‖ ≤ 1 ∧ ‖z j‖ ≤ 1) ∧
    w = ∑ j, c j • ((x j ⊗ₜ[ℂ] y j) ⊗ₜ[ℂ] z j) ∧
    s = ∑ j, ‖c j‖ }

noncomputable def hilbNorm (w : (H ⊗[ℂ] H) ⊗[ℂ] H) : ℝ :=
  Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2, ‖toCoord3 w i j k‖ ^ 2)

noncomputable def injNorm (w : (H ⊗[ℂ] H) ⊗[ℂ] H) : ℝ :=
  sSup { s : ℝ | ∃ u v z : H, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ ‖z‖ ≤ 1 ∧
    s = ‖innerT w ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] z)‖ }

theorem main :
    ∃ (w : (H ⊗[ℂ] H) ⊗[ℂ] H),
      ¬ ∃ (N : ℕ) (hN : 0 < N) (lam : Fin N → ℂ) (e f g : Fin N → H),
        (∀ i, ‖e i‖ ≤ 1 ∧ ‖f i‖ ≤ 1 ∧ ‖g i‖ ≤ 1) ∧
        w = ∑ i, lam i • ((e i ⊗ₜ[ℂ] f i) ⊗ₜ[ℂ] g i) ∧
        projNorm w = ∑ i, ‖lam i‖ ∧
        hilbNorm w = Real.sqrt (∑ i, ‖lam i‖ ^ 2) ∧
        injNorm w = Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ (fun i => ‖lam i‖) := by
  sorry

end OMA.S_mo_264804

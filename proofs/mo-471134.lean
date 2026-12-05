import OMAStatements.S_mo_471134

open Set Filter
open scoped Topology

namespace OMA.S_mo_471134

private theorem matrixAction_one {d : ℕ} (z : Point d) :
    matrixAction (1 : ComplexGL d) z = z := by
  unfold matrixAction
  rw [map_one]
  rfl

private theorem matrixAction_mul {d : ℕ} (g h : ComplexGL d) (z : Point d) :
    matrixAction (g * h) z = matrixAction g (matrixAction h z) := by
  unfold matrixAction
  rw [map_mul]
  rfl

private theorem matrixAction_analytic {d : ℕ} (g : ComplexGL d) (Ω : Set (Point d)) :
    AnalyticOnNhd ℂ (matrixAction g) Ω :=
  (matrixAction g).toContinuousLinearMap.analyticOnNhd Ω

private def restrictMatrixAction {d : ℕ} {G : Subgroup (ComplexGL d)} {Ω : Set (Point d)}
    (hΩ : ∀ (g : G) ⦃z : Point d⦄, z ∈ Ω → matrixAction (g⁻¹ : G).val z ∈ Ω)
    (g : G) : Equiv.Perm Ω where
  toFun z := ⟨matrixAction g.val z, by simpa only [inv_inv] using hΩ g⁻¹ z.property⟩
  invFun z := ⟨matrixAction (g⁻¹ : G).val z, hΩ g z.property⟩
  left_inv z := Subtype.ext (by
    change matrixAction g.val⁻¹ (matrixAction g.val z) = z.val
    rw [← matrixAction_mul, inv_mul_cancel, matrixAction_one])
  right_inv z := Subtype.ext (by
    change matrixAction g.val (matrixAction g.val⁻¹ z) = z.val
    rw [← matrixAction_mul, mul_inv_cancel, matrixAction_one])

private theorem global_inverse_action {d : ℕ} {G : Subgroup (ComplexGL d)} [Finite G]
    {Ω : Set (Point d)} (hOpen : IsOpen Ω) (hConnected : IsConnected Ω)
    {F : Point d → Point d} (hF : AnalyticOnNhd ℂ F Ω)
    (hOrbit : ∀ z : Ω, ∃ g : G, F z = matrixAction (g⁻¹ : G).val z) :
    ∃ g : G, EqOn F (matrixAction (g⁻¹ : G).val) Ω := by
  let : Nonempty Ω := hConnected.nonempty.to_subtype
  let : LocallyCompactSpace Ω := hOpen.locallyCompactSpace
  let pieces (g : G) : Set Ω := {z | F z = matrixAction (g⁻¹ : G).val z}
  have hFcont : Continuous (fun z : Ω => F z) :=
    continuousOn_iff_continuous_domRestrict.mp hF.continuousOn
  have hClosed (g : G) : IsClosed (pieces g) :=
    isClosed_eq hFcont
      ((matrixAction (g⁻¹ : G).val).toContinuousLinearMap.continuous.comp continuous_subtype_val)
  have hCover : ⋃ g, pieces g = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨g, hg⟩ := hOrbit z
    exact mem_iUnion.mpr ⟨g, hg⟩
  obtain ⟨g, z, hz⟩ := nonempty_interior_of_iUnion_of_closed hClosed hCover
  let U : Set (Point d) := Subtype.val '' interior (pieces g)
  have hUOpen : IsOpen U := hOpen.isOpenMap_subtype_val _ isOpen_interior
  have hzU : (z : Point d) ∈ U := ⟨z, hz, rfl⟩
  have hLocal : F =ᶠ[𝓝 (z : Point d)] matrixAction (g⁻¹ : G).val := by
    filter_upwards [hUOpen.mem_nhds hzU] with w hw
    obtain ⟨v, hv, rfl⟩ := hw
    have hvPiece : v ∈ pieces g := interior_subset hv
    exact hvPiece
  exact ⟨g, hF.eqOn_of_preconnected_of_eventuallyEq
    (matrixAction_analytic _ _) hConnected.isPreconnected z.property hLocal⟩

end OMA.S_mo_471134

open OMA.S_mo_471134

theorem OMA.solution : type_of% @OMA.S_mo_471134.main := by
  intro d G _ _ Ω hOpen hConnected hInvariant θ _ _ _ _ hFibers
  let ρ : G →* Equiv.Perm Ω :=
    { toFun := restrictMatrixAction hInvariant
      map_one' := by
        apply Equiv.ext
        intro z
        apply Subtype.ext
        change matrixAction (1 : ComplexGL d) (z : Point d) = (z : Point d)
        exact matrixAction_one (d := d) (z : Point d)
      map_mul' := by
        intro g h
        apply Equiv.ext
        intro z
        exact Subtype.ext (matrixAction_mul g.val h.val z) }
  refine ⟨ρ, ?_, fun _ _ => rfl, ?_⟩
  · intro g h hEqual
    have hEq : EqOn (matrixAction g.val) (matrixAction h.val) Ω := by
      intro z hz
      exact congrArg (fun e : Equiv.Perm Ω => (e ⟨z, hz⟩ : Point d)) hEqual
    obtain ⟨z, hz⟩ := hConnected.nonempty
    have hLocal : (matrixAction g.val : Point d → Point d) =ᶠ[𝓝 z] matrixAction h.val := by
      filter_upwards [hOpen.mem_nhds hz] with w hw
      exact hEq hw
    have hAll := (matrixAction_analytic g.val univ).eq_of_eventuallyEq
      (matrixAction_analytic h.val univ) hLocal
    exact Subtype.ext (Matrix.GeneralLinearGroup.toLin.injective
      (Units.ext (LinearMap.ext (congrFun hAll))))
  · intro f
    constructor
    · rintro ⟨⟨F, hF, hFf⟩, _, hθf⟩
      have hOrbit (z : Ω) : ∃ g : G, F z = matrixAction (g⁻¹ : G).val z := by
        rw [hFf z]
        exact (hFibers _ _).mp (hθf z).symm
      obtain ⟨g, hg⟩ := global_inverse_action hOpen hConnected hF hOrbit
      refine ⟨g, Equiv.ext fun z => Subtype.ext ?_⟩
      exact (hFf z).symm.trans (hg z.property)
    · rintro ⟨g, rfl⟩
      refine ⟨⟨_, matrixAction_analytic (g⁻¹ : G).val Ω, fun _ => rfl⟩,
        ⟨_, matrixAction_analytic ((g⁻¹ : G)⁻¹ : G).val Ω, fun _ => rfl⟩, ?_⟩
      intro z
      exact ((hFibers z (ρ g⁻¹ z)).mpr ⟨g, rfl⟩).symm

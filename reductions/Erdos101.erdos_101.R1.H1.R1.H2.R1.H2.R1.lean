import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1

/-! A bounded interpolation test for a common secant matching.  The
geometric hypothesis concerns only a basis-sized sample of first centers.
Their partners need not be distinct.  No center-density or asymptotic
threshold enters this local problem. -/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- For a fixed matching, bounded samples of centers admit a common
nonzero interpolating equation of uniformly bounded degree. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ m : ℕ, 0 < m ∧ ∃ e : ℕ,
    ∀ S V : Finset ℝ², V ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    V.card ≤ Module.finrank ℝ (↥(restrictTotalDegree (Fin 2) ℝ e) →ₗ[ℝ] ℝ) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∀ W : Finset (ℝ² × ℝ²), W ⊆ S ×ˢ S → m ≤ W.card →
    (∀ v ∈ W, (v.1 0 : ℝ) = v.2 0) →
    Set.InjOn Prod.fst (W : Set (ℝ² × ℝ²)) →
    Set.InjOn Prod.snd (W : Set (ℝ² × ℝ²)) →
    (∀ p ∈ V, eval (fun i => p i) F ≠ 0 ∧
      ∃ q ∈ S, eval (fun i => q i) F ≠ 0 ∧ p ≠ q ∧ ∀ v ∈ W,
        eval (fun i => v.1 i) F = 0 ∧ eval (fun i => v.2 i) F = 0 ∧
        ∃ w ∈ S, eval (fun i => w i) F = 0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧
          w ∉ line[ℝ,p,q] ∧ w ∈ line[ℝ,p,v.1] ∧ w ∈ line[ℝ,q,v.2] ∧
          line[ℝ,p,v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ,q,v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
      ∀ p ∈ V, eval (fun i => p i) G = 0

/-- The complementary interpolation test uses endpoint pairs of nonvertical slope. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ m : ℕ, 0 < m ∧ ∃ e : ℕ,
    ∀ S V : Finset ℝ², V ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    V.card ≤ Module.finrank ℝ (↥(restrictTotalDegree (Fin 2) ℝ e) →ₗ[ℝ] ℝ) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∀ W : Finset (ℝ² × ℝ²), W ⊆ S ×ˢ S → m ≤ W.card →
    (∀ v ∈ W, (v.1 0 : ℝ) ≠ v.2 0) →
    Set.InjOn Prod.fst (W : Set (ℝ² × ℝ²)) →
    Set.InjOn Prod.snd (W : Set (ℝ² × ℝ²)) →
    (∀ p ∈ V, eval (fun i => p i) F ≠ 0 ∧
      ∃ q ∈ S, eval (fun i => q i) F ≠ 0 ∧ p ≠ q ∧ ∀ v ∈ W,
        eval (fun i => v.1 i) F = 0 ∧ eval (fun i => v.2 i) F = 0 ∧
        ∃ w ∈ S, eval (fun i => w i) F = 0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧
          w ∉ line[ℝ,p,q] ∧ w ∈ line[ℝ,p,v.1] ∧ w ∈ line[ℝ,q,v.2] ∧
          line[ℝ,p,v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ,q,v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
      ∀ p ∈ V, eval (fun i => p i) G = 0

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1.H2 := by
  classical
  intro vertical transverse d
  obtain ⟨m₁, _, e₁, test₁⟩ := vertical d
  obtain ⟨m₂, _, e₂, test₂⟩ := transverse d
  let m := max 25 (m₁ + m₂)
  refine ⟨m, le_max_left .., fun C hC => ⟨max e₁ e₂, (C : ℝ)⁻¹, by positivity, 0, ?_⟩⟩
  intro S T U _ hTS hUT cap F hF deg off many W matching
  obtain ⟨hWS, hmW, hl, hr, pattern⟩ := matching
  suffices existsCurve : ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ max e₁ e₂ ∧
      ∀ p ∈ U, eval (fun i => p i) G = 0 by
    obtain ⟨G, nz, degree, vanish⟩ := existsCurve
    have sub : U ⊆ T.filter (fun p => eval (fun i => p i) G = 0) :=
      fun p hp => Finset.mem_filter.mpr ⟨hUT hp, vanish p hp⟩
    refine ⟨G, nz, degree, le_trans ?_ (Nat.cast_le.mpr (Finset.card_le_card sub))⟩
    rw [inv_mul_eq_div, div_le_iff₀ (by exact_mod_cast hC : (0:ℝ) < C), mul_comm]
    exact_mod_cast many
  have interpolate (e : ℕ) (he : e ≤ max e₁ e₂)
      (test : ∀ V ⊆ U, V.card ≤ Module.finrank ℝ (↥(restrictTotalDegree (Fin 2) ℝ e) →ₗ[ℝ] ℝ) →
        ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
          ∀ p ∈ V, eval (fun i => p i) G = 0) :
      ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ max e₁ e₂ ∧
        ∀ p ∈ U, eval (fun i => p i) G = 0 := by
    let E := restrictTotalDegree (Fin 2) ℝ e
    let atPoint (p : ℝ²) : ↥E →ₗ[ℝ] ℝ :=
      (aeval (fun i => p i)).toLinearMap.comp E.subtype
    let A := atPoint '' (U : Set ℝ²)
    obtain ⟨B, hBA, hcard, hspan, _⟩ :=
      Submodule.exists_finset_span_eq_linearIndepOn ℝ A
    have reps (b : ↥B) : ∃ p ∈ U, atPoint p = b.val := hBA b.property
    choose point memU imageEq using reps
    let V := B.attach.image point
    have hVU : V ⊆ U := by
      intro p hp
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hp
      exact memU b
    have hsize : V.card ≤ Module.finrank ℝ (↥E →ₗ[ℝ] ℝ) := by
      calc V.card ≤ B.attach.card := Finset.card_image_le
           _ = B.card := by simp
           _ = _ := hcard
           _ ≤ _ := Submodule.finrank_le _
    obtain ⟨G, nz, degree, vanishes⟩ := test V hVU hsize
    let g : ↥E := ⟨G, (mem_restrictTotalDegree _ _ _).mpr degree⟩
    let K := LinearMap.ker (LinearMap.applyₗ (R := ℝ) (M₂ := ℝ) g)
    have hBK : Submodule.span ℝ (B : Set (↥E →ₗ[ℝ] ℝ)) ≤ K := by
      apply Submodule.span_le.mpr
      intro b hb
      let i : ↥B := ⟨b, hb⟩
      change b g = 0
      change i.val g = 0
      rw [← imageEq i]
      exact vanishes _ (Finset.mem_image.mpr ⟨i, Finset.mem_attach .., rfl⟩)
    rw [hspan] at hBK
    exact ⟨G, nz, degree.trans he, fun p hp => hBK (Submodule.subset_span ⟨p, hp, rfl⟩)⟩
  let P := fun v : ℝ² × ℝ² => v.1 0 = v.2 0
  have run (Q : ℝ² × ℝ² → Prop) [DecidablePred Q] (V : Finset ℝ²) (hv : V ⊆ U) :
      ∀ p ∈ V, eval (fun i => p i) F ≠ 0 ∧ ∃ q ∈ S, eval (fun i => q i) F ≠ 0 ∧ p ≠ q ∧
        ∀ v ∈ W.filter Q,
        eval (fun i => v.1 i) F = 0 ∧ eval (fun i => v.2 i) F = 0 ∧
        ∃ w ∈ S, eval (fun i => w i) F = 0 ∧ w ≠ v.1 ∧ w ≠ v.2 ∧
          w ∉ line[ℝ,p,q] ∧ w ∈ line[ℝ,p,v.1] ∧ w ∈ line[ℝ,q,v.2] ∧
          line[ℝ,p,v.1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ,q,v.2] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro p hp
    obtain ⟨q, hq, hpq, witness⟩ := pattern p (hv hp)
    exact ⟨off p (hUT (hv hp)), q, hTS hq, off q hq, hpq,
      fun v h => witness v (Finset.mem_filter.mp h).1⟩
  by_cases h : m₁ ≤ (W.filter P).card
  · apply interpolate e₁ (le_max_left ..)
    intro V hv size
    exact test₁ S V ((hv.trans hUT).trans hTS) cap size F hF deg (W.filter P)
      ((Finset.filter_subset ..).trans hWS) h (fun _ hi => (Finset.mem_filter.mp hi).2)
      (hl.mono (Finset.filter_subset ..)) (hr.mono (Finset.filter_subset ..)) (run P V hv)
  · let Q := fun v => ¬ P v
    have add := Finset.card_filter_add_card_filter_not (s := W) P
    have bound := le_max_right 25 (m₁ + m₂)
    have hq : m₂ ≤ (W.filter Q).card := by dsimp [Q]; dsimp [m] at hmW; omega
    apply interpolate e₂ (le_max_right ..)
    intro V hv size
    exact test₂ S V ((hv.trans hUT).trans hTS) cap size F hF deg (W.filter Q)
      ((Finset.filter_subset ..).trans hWS) hq (fun _ hi => (Finset.mem_filter.mp hi).2)
      (hl.mono (Finset.filter_subset ..)) (hr.mono (Finset.filter_subset ..)) (run Q V hv)

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1

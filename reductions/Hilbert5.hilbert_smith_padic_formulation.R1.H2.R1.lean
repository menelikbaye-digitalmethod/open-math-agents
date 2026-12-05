import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1

-- Reduction Hilbert5.hilbert_smith_padic_formulation.R1.H2.R1 of step Hilbert5.hilbert_smith_padic_formulation.R1.H2
-- Credit: @alvar

/-!
# Baire-category dichotomy (open fixed set vs. free point) for `4 ≤ n`

Reduces `OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1.H2` into two independent regimes for
continuous faithful `ℤ_[p]`-actions on connected Hausdorff second-countable `n`-manifolds (`4 ≤ n`):
- `H1`: No continuous faithful `ℤ_[p]`-action fixes a nonempty open set `U`.
- `H2`: No continuous faithful `ℤ_[p]`-action has a free point (`∀ g, g +ᵥ y = y → g = 0`).

If an action has no free point, then every `y : Y` has a nonzero stabilizer element
`g = u * p ^ k`, and by `ℕ`-density in `ℤ_[p]` together with closedness of point stabilizers,
`p ^ k * ℤ_[p]` fixes `y`. Thus `Y` is covered by the closed sets
`F k = {y | ∀ h, (p ^ k * h) +ᵥ y = y}`. Since every manifold is locally compact and Hausdorff,
it is a Baire space, so some `F k` has nonempty interior `U`. Restricting the action along
`z ↦ p ^ k * z` yields a continuous faithful `ℤ_[p]`-action fixing the nonempty open set `U`.
-/

namespace OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1

private lemma locallyCompactSpace_of_chartedSpace {H Y : Type*}
    [TopologicalSpace H] [LocallyCompactSpace H] [TopologicalSpace Y] [ChartedSpace H Y] :
    LocallyCompactSpace Y := by
  refine ⟨fun y U hU ↦ ?_⟩
  let e := chartAt H y
  have hy_src : y ∈ e.source := mem_chart_source H y
  have hU' : U ∩ e.source ∈ nhds y :=
    Filter.inter_mem hU (e.open_source.mem_nhds hy_src)
  have hK_nhds : e.symm ⁻¹' (U ∩ e.source) ∩ e.target ∈ nhds (e y) := by
    have hcont : ContinuousAt e.symm (e y) := e.symm.continuousAt (e.map_source hy_src)
    have h1 : e.symm ⁻¹' (U ∩ e.source) ∈ nhds (e y) := by
      apply hcont.preimage_mem_nhds
      rwa [e.left_inv hy_src]
    exact Filter.inter_mem h1 (e.open_target.mem_nhds (e.map_source hy_src))
  obtain ⟨K, hK_mem, hK_sub, hK_comp⟩ :=
    LocallyCompactSpace.local_compact_nhds (e y) _ hK_nhds
  refine ⟨e.symm '' K, ?_, ?_, ?_⟩
  · have hpre : e.source ∩ e ⁻¹' K ∈ nhds y :=
      Filter.inter_mem (e.open_source.mem_nhds hy_src)
        ((e.continuousAt hy_src).preimage_mem_nhds hK_mem)
    refine Filter.mem_of_superset hpre ?_
    rintro z ⟨hz_src, hz_K⟩
    exact ⟨e z, hz_K, e.left_inv hz_src⟩
  · rintro _ ⟨w, hwK, rfl⟩
    exact (hK_sub hwK).1.1
  · exact hK_comp.image_of_continuousOn
      (e.continuousOn_invFun.mono (fun w hw ↦ (hK_sub hw).2))

private lemma exists_pow_smul_fix_of_nonfree {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] (p : ℕ) [Fact p.Prime]
    [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y]
    (y : Y) (hy : ∃ g : ℤ_[p], g +ᵥ y = y ∧ g ≠ 0) :
    ∃ k : ℕ, ∀ h : ℤ_[p], ((p : ℤ_[p]) ^ k * h) +ᵥ y = y := by
  obtain ⟨g, hg_fix, hg_ne⟩ := hy
  refine ⟨g.valuation, fun h ↦ ?_⟩
  let u : ℤ_[p]ˣ := PadicInt.unitCoeff hg_ne
  have hspec : g = (u : ℤ_[p]) * (p : ℤ_[p]) ^ g.valuation := PadicInt.unitCoeff_spec hg_ne
  let S : Set ℤ_[p] := {a : ℤ_[p] | (a * g) +ᵥ y = y}
  have hS_closed : IsClosed S :=
    isClosed_eq ((continuous_id.mul continuous_const).vadd continuous_const) continuous_const
  have hnat_mem : Set.range (Nat.cast : ℕ → ℤ_[p]) ⊆ S := by
    rintro _ ⟨m, rfl⟩
    induction m with
    | zero =>
      change ((0 : ℕ) : ℤ_[p]) * g +ᵥ y = y
      simp
    | succ m ih =>
      change ((m + 1 : ℕ) : ℤ_[p]) * g +ᵥ y = y
      have hexp : ((m + 1 : ℕ) : ℤ_[p]) * g = g + (m : ℤ_[p]) * g := by
        push_cast; ring
      rw [hexp, add_vadd]
      have hm_eq : ((m : ℤ_[p]) * g) +ᵥ y = y := ih
      rw [hm_eq]
      exact hg_fix
  have ha_mem : h * (↑(u⁻¹) : ℤ_[p]) ∈ S :=
    (closure_minimal hnat_mem hS_closed) (PadicInt.denseRange_natCast (h * (↑(u⁻¹) : ℤ_[p])))
  have heq : (h * (↑(u⁻¹) : ℤ_[p])) * g = (p : ℤ_[p]) ^ g.valuation * h := by
    calc
      (h * (↑(u⁻¹) : ℤ_[p])) * g
          = (h * (↑(u⁻¹) : ℤ_[p])) * ((u : ℤ_[p]) * (p : ℤ_[p]) ^ g.valuation) := by
            conv_lhs => rw [hspec]
      _ = h * (((↑(u⁻¹) : ℤ_[p]) * (u : ℤ_[p])) * (p : ℤ_[p]) ^ g.valuation) := by ring
      _ = (p : ℤ_[p]) ^ g.valuation * h := by rw [Units.inv_mul u, one_mul, mul_comm]
  change ((h * (↑(u⁻¹) : ℤ_[p])) * g) +ᵥ y = y at ha_mem
  rwa [heq] at ha_mem

private lemma exists_pow_open_fixed {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [LocallyCompactSpace Y]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y]
    (hnonfree : ∀ y : Y, ∃ g : ℤ_[p], g +ᵥ y = y ∧ g ≠ 0) :
    ∃ k : ℕ, ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧
      ∀ (z : ℤ_[p]) (y : Y), y ∈ U → ((p : ℤ_[p]) ^ k * z) +ᵥ y = y := by
  let F : ℕ → Set Y := fun k ↦ {y : Y | ∀ h : ℤ_[p], ((p : ℤ_[p]) ^ k * h) +ᵥ y = y}
  have hF_closed : ∀ k : ℕ, IsClosed (F k) := by
    intro k
    have heq : F k = ⋂ h : ℤ_[p], {y : Y | ((p : ℤ_[p]) ^ k * h) +ᵥ y = y} := by
      ext y; simp [F]
    rw [heq]
    exact isClosed_iInter (fun h ↦ isClosed_eq (continuous_const.vadd continuous_id) continuous_id)
  have hF_cover : (⋃ k : ℕ, F k) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact exists_pow_smul_fix_of_nonfree p y (hnonfree y)
  have hbaire : Dense (⋃ k : ℕ, interior (F k)) :=
    dense_iUnion_interior_of_closed hF_closed hF_cover
  have hne : (⋃ k : ℕ, interior (F k)).Nonempty :=
    hbaire.nonempty
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy₀
  refine ⟨k, interior (F k), isOpen_interior, ⟨y₀, hk⟩, fun z y hy ↦ ?_⟩
  exact interior_subset hy z

private lemma false_of_open_fixed_pow {n : ℕ} (hn : 4 ≤ n)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
    (p : ℕ) [Fact p.Prime]
    (act : AddAction ℤ_[p] Y)
    (hcont : Continuous (fun q : ℤ_[p] × Y ↦ @VAdd.vadd ℤ_[p] Y act.toVAdd q.1 q.2))
    (hfaith : ∀ {z₁ z₂ : ℤ_[p]},
      (∀ y : Y, @VAdd.vadd ℤ_[p] Y act.toVAdd z₁ y = @VAdd.vadd ℤ_[p] Y act.toVAdd z₂ y) →
      z₁ = z₂)
    (h1 : ∀ (n : ℕ), 4 ≤ n →
      ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
        (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
        FaithfulVAdd ℤ_[p] Y →
        ¬ ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ ∀ (z : ℤ_[p]) (y : Y), y ∈ U → z +ᵥ y = y)
    (k : ℕ) (U : Set Y) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_fix : ∀ (z : ℤ_[p]) (y : Y), y ∈ U →
      @VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * z) y = y) :
    False := by
  let act' : AddAction ℤ_[p] Y :=
    { vadd := fun z y ↦ @VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * z) y
      zero_vadd := fun y ↦ by
        change @VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * 0) y = y
        rw [mul_zero]
        exact act.zero_vadd y
      add_vadd := fun z₁ z₂ y ↦ by
        change @VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * (z₁ + z₂)) y =
          @VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * z₁)
            (@VAdd.vadd ℤ_[p] Y act.toVAdd ((p : ℤ_[p]) ^ k * z₂) y)
        rw [mul_add]
        exact act.add_vadd _ _ y }
  have hcont' : @ContinuousVAdd ℤ_[p] Y act'.toVAdd _ _ :=
    ⟨hcont.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)⟩
  have hfaith' : @FaithfulVAdd ℤ_[p] Y act'.toVAdd := by
    refine ⟨fun {z₁ z₂} hz ↦ ?_⟩
    have hmul : (p : ℤ_[p]) ^ k * z₁ = (p : ℤ_[p]) ^ k * z₂ := hfaith hz
    have hp_ne : (p : ℤ_[p]) ^ k ≠ 0 :=
      pow_ne_zero k (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    exact mul_left_cancel₀ hp_ne hmul
  exact @h1 n hn Y _ _ _ _ _ p _ act' hcont' hfaith' ⟨U, hU_open, hU_ne, hU_fix⟩

def H1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      FaithfulVAdd ℤ_[p] Y →
      ¬ ∃ U : Set Y, IsOpen U ∧ U.Nonempty ∧ ∀ (z : ℤ_[p]) (y : Y), y ∈ U → z +ᵥ y = y

def H2 : Prop :=
  ∀ (n : ℕ), 4 ≤ n →
    ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y]
      (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] Y] [ContinuousVAdd ℤ_[p] Y],
      FaithfulVAdd ℤ_[p] Y →
      ¬ ∃ y : Y, ∀ g : ℤ_[p], g +ᵥ y = y → g = 0

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1.H2 := by
  intro h1 h2 n hn Y _ _ _ _ _ p _ act hcont hfaith
  by_cases hfree : ∃ y : Y, ∀ g : ℤ_[p], g +ᵥ y = y → g = 0
  · exact h2 n hn p hfaith hfree
  · push Not at hfree
    have : LocallyCompactSpace Y :=
      locallyCompactSpace_of_chartedSpace (H := EuclideanSpace ℝ (Fin n))
    obtain ⟨k, U, hU_open, hU_ne, hU_fix⟩ := exists_pow_open_fixed p hfree
    exact false_of_open_fixed_pow hn p act hcont.continuous_vadd
      (fun hz ↦ hfaith.eq_of_vadd_eq_vadd hz) h1 k U hU_open hU_ne hU_fix

end OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H2_R1

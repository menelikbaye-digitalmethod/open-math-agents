import OMAStatements.S_mo_369942
import Mathlib

/-!
Proof of MathOverflow 369942 (statement by @YevhenDiachenko0).

Idea. By Fubini (for null sets) the set G of points x of U with |u x| ≤ M and
|u x - u y| ≤ C |x - y|^α for almost every y in U has full measure in U. For x, x' in G the
set of y good for both is of full measure in U, hence dense near x (U is open), and letting
y tend to x gives u x - u x' ≤ C |x - x'|^α. So u is Hölder on G; the McShane formula
v x = inf over g in G of (u g + C |x - g|^α), truncated at M, is the representative.
-/

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_369942.main := by
  intro n U α hU hα0 hα1 u hM hC0
  obtain ⟨M, hM⟩ := hM
  obtain ⟨C0, hC0⟩ := hC0
  obtain ⟨C, hCn, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ p ∂((volume.restrict U).prod (volume.restrict U)),
        |u p.1 - u p.2| ≤ C * ‖p.1 - p.2‖ ^ α := by
    refine ⟨max C0 0, le_max_right _ _, ?_⟩
    filter_upwards [hC0] with p hp
    exact hp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  have h2 := Measure.ae_ae_of_ae_prod hC
  obtain ⟨G, hGdef⟩ : ∃ G : Set (EuclideanSpace ℝ (Fin n)), G = {x | x ∈ U ∧ |u x| ≤ M ∧
      ∀ᵐ y ∂(volume.restrict U), |u x - u y| ≤ C * ‖x - y‖ ^ α} := ⟨_, rfl⟩
  have hG : ∀ᵐ x ∂(volume.restrict U), x ∈ G := by
    filter_upwards [ae_restrict_mem hU.measurableSet, hM, h2] with x h1 h2 h3
    rw [hGdef]
    exact ⟨h1, h2, h3⟩
  -- sets of full measure in U are dense in U
  have dense : ∀ x ∈ U, ∀ A : Set (EuclideanSpace ℝ (Fin n)),
      (∀ᵐ y ∂(volume.restrict U), y ∈ A) → x ∈ closure A := by
    intro x hx A hA
    rw [mem_closure_iff]
    intro o ho hxo
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hpos : 0 < volume (o ∩ U) := (ho.inter hU).measure_pos volume ⟨x, hxo, hx⟩
    have hz : (volume.restrict U) {y | ¬ y ∈ A} = 0 := ae_iff.1 hA
    have hsub : o ∩ U ⊆ {y | ¬ y ∈ A} := by
      intro y hy hyA
      have : y ∈ o ∩ A := ⟨hy.1, hyA⟩
      rw [hne] at this
      exact this
    have h0 : (volume.restrict U) (o ∩ U) = 0 := measure_mono_null hsub hz
    rw [Measure.restrict_apply (ho.inter hU).measurableSet, Set.inter_assoc, Set.inter_self] at h0
    exact hpos.ne' h0
  have tri : ∀ a b c : EuclideanSpace ℝ (Fin n),
      ‖a - c‖ ^ α ≤ ‖a - b‖ ^ α + ‖b - c‖ ^ α := by
    intro a b c
    calc ‖a - c‖ ^ α ≤ (‖a - b‖ + ‖b - c‖) ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub a b c) hα0.le
      _ ≤ _ := Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hα0.le hα1
  -- u is Hölder on G
  have hold : ∀ x ∈ G, ∀ x' ∈ G, u x - u x' ≤ C * ‖x - x'‖ ^ α := by
    intro x hx x' hx'
    rw [hGdef] at hx hx'
    have hA : ∀ᵐ y ∂(volume.restrict U),
        y ∈ {y | u x - u x' ≤ C * ‖x - y‖ ^ α + C * ‖x' - y‖ ^ α} := by
      filter_upwards [hx.2.2, hx'.2.2] with y h1 h2
      have h1' := (abs_le.1 h1).2
      have h2' := (abs_le.1 h2).1
      show u x - u x' ≤ C * ‖x - y‖ ^ α + C * ‖x' - y‖ ^ α
      linarith
    have hcl : IsClosed {y : EuclideanSpace ℝ (Fin n) |
        u x - u x' ≤ C * ‖x - y‖ ^ α + C * ‖x' - y‖ ^ α} := by
      refine isClosed_le continuous_const ?_
      exact (continuous_const.mul ((continuous_const.sub continuous_id).norm.rpow_const
          (fun _ => Or.inr hα0.le))).add
        (continuous_const.mul ((continuous_const.sub continuous_id).norm.rpow_const
          (fun _ => Or.inr hα0.le)))
    have hmem := (closure_minimal (Set.Subset.refl _) hcl) (dense x hx.1 _ hA)
    have hmem' : u x - u x' ≤ C * ‖x - x‖ ^ α + C * ‖x' - x‖ ^ α := hmem
    rw [sub_self, norm_zero, Real.zero_rpow hα0.ne', mul_zero, zero_add, norm_sub_rev] at hmem'
    exact hmem'
  by_cases hGe : G.Nonempty
  · haveI : Nonempty G := hGe.to_subtype
    have hterm : ∀ (x : EuclideanSpace ℝ (Fin n)) (g : G), 0 ≤ C * ‖x - (g : EuclideanSpace ℝ (Fin n))‖ ^ α :=
      fun x g => mul_nonneg hCn (Real.rpow_nonneg (norm_nonneg _) _)
    have hGM : ∀ g : G, |u g| ≤ M := by
      intro g
      have hall : ∀ x ∈ G, |u x| ≤ M := by
        intro x hx
        rw [hGdef] at hx
        exact hx.2.1
      exact hall g g.2
    have bdd : ∀ x : EuclideanSpace ℝ (Fin n),
        BddBelow (Set.range fun g : G => u g + C * ‖x - (g : EuclideanSpace ℝ (Fin n))‖ ^ α) := by
      intro x
      refine ⟨-M, ?_⟩
      rintro _ ⟨g, rfl⟩
      have h1 := (abs_le.1 (hGM g)).1
      have h2 := hterm x g
      show -M ≤ u g + C * ‖x - (g : EuclideanSpace ℝ (Fin n))‖ ^ α
      linarith
    obtain ⟨v0, hv0def⟩ : ∃ v0 : EuclideanSpace ℝ (Fin n) → ℝ, ∀ x, v0 x =
        ⨅ g : G, (u g + C * ‖x - (g : EuclideanSpace ℝ (Fin n))‖ ^ α) := ⟨_, fun _ => rfl⟩
    have hle : ∀ (x : EuclideanSpace ℝ (Fin n)) (g : G),
        v0 x ≤ u g + C * ‖x - (g : EuclideanSpace ℝ (Fin n))‖ ^ α := by
      intro x g
      rw [hv0def]
      exact ciInf_le (bdd x) g
    have hv0 : ∀ x y, v0 x ≤ v0 y + C * ‖x - y‖ ^ α := by
      intro x y
      have : v0 x - C * ‖x - y‖ ^ α ≤ v0 y := by
        rw [hv0def y]
        refine le_ciInf fun g => ?_
        have h1 := hle x g
        have h2 := mul_le_mul_of_nonneg_left (tri x y g) hCn
        rw [mul_add] at h2
        linarith
      linarith
    have hv0G : ∀ g ∈ G, v0 g = u g := by
      intro g hg
      apply le_antisymm
      · have := hle g ⟨g, hg⟩
        simp only [sub_self, norm_zero, Real.zero_rpow hα0.ne', mul_zero, add_zero] at this
        exact this
      · rw [hv0def g]
        refine le_ciInf fun g' => ?_
        have := hold g hg g' g'.2
        linarith
    have hlow : ∀ x, -M ≤ v0 x := by
      intro x
      rw [hv0def x]
      refine le_ciInf fun g => ?_
      have h1 := (abs_le.1 (hGM g)).1
      have h2 := hterm x g
      linarith
    have hMM : -M ≤ M := by
      obtain ⟨g⟩ := ‹Nonempty G›
      have := abs_le.1 (hGM g)
      linarith
    refine ⟨fun x => min (v0 x) M, ⟨M, fun x _ => abs_le.2 ⟨le_min (hlow x) hMM, min_le_right _ _⟩⟩,
      ⟨C, fun x _ y _ => ?_⟩, ?_⟩
    · have h1 := hv0 x y
      have h2 := hv0 y x
      rw [norm_sub_rev] at h2
      have h3 : 0 ≤ C * ‖x - y‖ ^ α := mul_nonneg hCn (Real.rpow_nonneg (norm_nonneg _) _)
      show |min (v0 x) M - min (v0 y) M| ≤ C * ‖x - y‖ ^ α
      rw [abs_le]
      rcases min_cases (v0 x) M with ⟨e1, i1⟩ | ⟨e1, i1⟩ <;>
        rcases min_cases (v0 y) M with ⟨e2, i2⟩ | ⟨e2, i2⟩ <;>
        rw [e1, e2] <;> constructor <;> linarith
    · filter_upwards [hG] with x hx
      have hxM : |u x| ≤ M := hGM ⟨x, hx⟩
      show u x = min (v0 x) M
      rw [hv0G x hx, min_eq_left (abs_le.1 hxM).2]
  · refine ⟨fun _ => 0, ⟨0, by simp⟩, ⟨0, by simp⟩, ?_⟩
    filter_upwards [hG] with x hx
    exact (hGe ⟨x, hx⟩).elim

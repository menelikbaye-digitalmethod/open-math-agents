import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1

/-!
# Freedman's theorem from an h-cobordism to S⁴ and the five-dimensional h-cobordism theorem

Reduction PoincareConjecture.poincare_conjecture.variants.smooth_dimension_four.R1.H1.R1 of the step
`ConjectureFor 4`, the topological Poincaré conjecture in dimension four (Freedman 1982).
Credit: @Dharmavati213.

This follows the classical route (Freedman 1982; Freedman and Quinn, Topology of 4-manifolds, 7.1):
* H1: every topological homotopy four-sphere `M` is topologically h-cobordant to `S⁴`. That is, `M` and
  `S⁴` embed as the two ends of the boundary of a compact topological five-manifold `W`, and both
  inclusions are homotopy equivalences. Manifolds with boundary are Mathlib's charted spaces on
  `EuclideanHalfSpace 5`, with boundary `(𝓡∂ 5).boundary W`.
* H2: the five-dimensional topological h-cobordism theorem for simply connected h-cobordisms
  (Freedman 1982; Freedman and Quinn, Theorem 7.1A): such a `W` is homeomorphic to `A × [0,1]`
  relative to the first end, and the second end goes to `A × {1}`.

`main` reads off a homeomorphism `S⁴ → M` from the first coordinate of the product structure.
The h-cobordism is simply connected because it is homotopy equivalent to `S⁴`. The proof that `S⁴`
is simply connected is adapted from the merged proof of dimension_four.R1.H2 (@ivillar, PR 3619,
generalizing the proof by @dk8827, PR 1958), specialized to `Fin 5` with its auxiliary definitions
inlined, since a reduction file declares no definitions besides its hypotheses.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1

open PoincareConjecture
open Metric Filter Set Polynomial Topology
open scoped Manifold ContinuousMap unitInterval Topology

lemma radial_mem (y : EuclideanSpace ℝ (Fin 5)) (hy : y ≠ 0) :
    ‖y‖⁻¹ • y ∈ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  change dist (‖y‖⁻¹ • y) 0 = 1
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    inv_mul_cancel₀ hn.ne']

lemma radial_fixed (x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    ‖(x : EuclideanSpace ℝ (Fin 5))‖⁻¹ • (x : EuclideanSpace ℝ (Fin 5)) = x := by
  rw [norm_eq_of_mem_sphere x, inv_one, one_smul]

lemma radial_continuous :
    ContinuousOn (fun y : EuclideanSpace ℝ (Fin 5) => ‖y‖⁻¹ • y)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 5))) := by
  exact (continuous_norm.continuousOn.inv₀
    (fun _ hy => norm_ne_zero_iff.2 (by simpa using hy))).smul continuous_id.continuousOn

lemma bernstein_coord (n : ℕ) (f : C(I, EuclideanSpace ℝ (Fin 5))) :
    ∃ P : ℝ[X], ∀ t : I, P.eval (t : ℝ) = bernsteinApproximation n f t 0 := by
  let l : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := EuclideanSpace.proj 0
  refine ⟨∑ k : Fin (n + 1), C (l (f (bernstein.z k))) *
    bernsteinPolynomial ℝ n k, fun t => ?_⟩
  change _ = l (bernsteinApproximation n f t)
  rw [bernsteinApproximation.apply, map_sum, Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  simp [bernstein, Polynomial.toContinuousMapOn, Polynomial.toContinuousMap, mul_comm]

lemma radial_ratio (u : EuclideanSpace ℝ (Fin 5)) (hu : u ≠ 0) :
    (‖u‖⁻¹ • u) 2 / (‖u‖⁻¹ • u) 1 = u 2 / u 1 := by
  change ((‖u‖ : ℝ)⁻¹ * u 2) / ((‖u‖ : ℝ)⁻¹ * u 1) = _
  exact mul_div_mul_left _ _ (inv_ne_zero (norm_ne_zero_iff.2 hu))

lemma omits_point (g : C(I, EuclideanSpace ℝ (Fin 5))) (hn : ∀ t, g t ≠ 0)
    (P : ℝ[X]) (hP : ∀ t : I, P.eval (t : ℝ) = g t 0) :
    ∃ y : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1, ∀ t : I,
      ‖g t‖⁻¹ • g t ≠ (y : EuclideanSpace ℝ (Fin 5)) := by
  classical
  have h01 : (0 : Fin 5) ≠ 1 := by decide
  have h02 : (0 : Fin 5) ≠ 2 := by decide
  have h12 : (1 : Fin 5) ≠ 2 := by decide
  by_cases h : P = 0
  · let w : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun i => if i = 0 then 1 else 0)
    have hw0 : w 0 = 1 := by simp [w]
    have hw : w ≠ 0 := by
      intro he
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 5) => x 0) he
      simp only [hw0] at h0
      norm_num at h0
    refine ⟨⟨‖w‖⁻¹ • w, radial_mem w hw⟩, fun t he => ?_⟩
    have h0 : g t 0 = 0 := by simp [← hP t, h]
    have he0 := congrArg (fun x : EuclideanSpace ℝ (Fin 5) => x 0) he
    change ‖g t‖⁻¹ * g t 0 = ‖w‖⁻¹ * w 0 at he0
    have hp : 0 < (‖w‖ : ℝ)⁻¹ := inv_pos.2 (norm_pos_iff.2 hw)
    rw [h0, mul_zero, hw0, mul_one] at he0
    exact hp.ne' he0.symm
  · have ht : Set.Finite {t : I | P.eval (t : ℝ) = 0} :=
      (Polynomial.finite_setOfPred_isRoot h).preimage Subtype.val_injective.injOn
    let ratio (t : I) := g t 2 / g t 1
    obtain ⟨r, hr⟩ := (ht.image ratio).exists_notMem
    let w : EuclideanSpace ℝ (Fin 5) :=
      WithLp.toLp 2 (fun i => if i = 1 then 1 else if i = 2 then r else 0)
    have hw0 : w 0 = 0 := by simp [w, h01, h02]
    have hw1 : w 1 = 1 := by simp [w]
    have hw2 : w 2 = r := by simp [w, h12.symm]
    have hw : w ≠ 0 := by
      intro he
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 5) => x 1) he
      simp only [hw1] at h1
      norm_num at h1
    refine ⟨⟨‖w‖⁻¹ • w, radial_mem w hw⟩, fun t he => ?_⟩
    have he0 := congrArg (fun x : EuclideanSpace ℝ (Fin 5) => x 0) he
    change ‖g t‖⁻¹ * g t 0 = ‖w‖⁻¹ * w 0 at he0
    have ht0 : P.eval (t : ℝ) = 0 := by
      rw [hP]
      rw [hw0, mul_zero] at he0
      exact (mul_eq_zero.1 he0).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hn t)))
    have heR := congrArg (fun x : EuclideanSpace ℝ (Fin 5) => x 2 / x 1) he
    simp only at heR
    rw [radial_ratio _ (hn t), radial_ratio w hw, hw1, hw2] at heR
    change ratio t = r / 1 at heR
    exact hr ⟨t, ht0, by simpa using heR⟩

lemma homotopic_omitting {x : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1} (p : Path x x) :
    ∃ q : Path x x, p.Homotopic q ∧
      ∃ y : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1, ∀ t : I, q t ≠ y := by
  let f : C(I, EuclideanSpace ℝ (Fin 5)) :=
    ⟨fun t => (p t : EuclideanSpace ℝ (Fin 5)), continuous_subtype_val.comp p.continuous⟩
  have hnear : ∀ᶠ n in atTop, dist (bernsteinApproximation n f) f < 1 :=
    (Metric.tendsto_nhds.1 (bernsteinApproximation_uniform f)) 1 zero_lt_one
  obtain ⟨m', hm⟩ := eventually_atTop.1 hnear
  let n := m' + 1
  let g := bernsteinApproximation n f
  have hclose (t : I) : dist (g t) (f t) < 1 :=
    (ContinuousMap.dist_apply_le_dist t).trans_lt (hm n (Nat.le_succ m'))
  have g_zero : g 0 = (x : EuclideanSpace ℝ (Fin 5)) := by simp [g, f, p.source]
  have g_one : g 1 = (x : EuclideanSpace ℝ (Fin 5)) := by
    rw [show g 1 = f 1 from bernsteinApproximation.apply_one (by simp [n]) f]
    exact congrArg Subtype.val p.target
  let B (u : I × I) : EuclideanSpace ℝ (Fin 5) := f u.2 + (u.1 : ℝ) • (g u.2 - f u.2)
  have B_cont : Continuous B := by unfold B; fun_prop
  have B_ne (u : I × I) : B u ≠ 0 := by
    intro h
    have hneg : (u.1 : ℝ) • (g u.2 - f u.2) = -(f u.2) :=
      eq_neg_of_add_eq_zero_right h
    have hnorm : ‖(u.1 : ℝ) • (g u.2 - f u.2)‖ = 1 := by
      rw [hneg, norm_neg]
      exact norm_eq_of_mem_sphere (p u.2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg u.1.2.1, ← dist_eq_norm] at hnorm
    nlinarith [u.1.2.2, dist_nonneg (x := g u.2) (y := f u.2), hclose u.2]
  have g_ne (t : I) : g t ≠ 0 := by
    simpa [B] using B_ne (1, t)
  have g_radial_cont : Continuous (fun t => ‖g t‖⁻¹ • g t) :=
    radial_continuous.comp_continuous g.continuous (fun t => by simpa using g_ne t)
  let q : Path x x :=
    { toFun := fun t => ⟨‖g t‖⁻¹ • g t, radial_mem _ (g_ne t)⟩
      continuous_toFun := g_radial_cont.subtype_mk _
      source' := Subtype.ext (by simpa [g_zero] using radial_fixed x)
      target' := Subtype.ext (by simpa [g_one] using radial_fixed x) }
  have B_radial_cont : Continuous (fun u => ‖B u‖⁻¹ • B u) :=
    radial_continuous.comp_continuous B_cont (fun u => by simpa using B_ne u)
  refine ⟨q, ⟨{
    toFun := fun u => ⟨‖B u‖⁻¹ • B u, radial_mem _ (B_ne u)⟩
    continuous_toFun := B_radial_cont.subtype_mk _
    map_zero_left := fun t => Subtype.ext (by simpa [B, f] using radial_fixed (p t))
    map_one_left := fun t => Subtype.ext (by simp [B, q])
    prop' := ?_ }⟩, ?_⟩
  · intro t u hu
    have h := (show u = 0 ∨ u = 1 by simpa using hu)
    rcases h with rfl | rfl
    · apply Subtype.ext
      simp [B, f, g_zero, p.source, radial_fixed x]
    · apply Subtype.ext
      simp [B, f, g_one, p.target, radial_fixed x]
  · obtain ⟨P, hP⟩ := bernstein_coord n f
    obtain ⟨y, hy⟩ := omits_point g g_ne P hP
    exact ⟨y, fun t he => hy t (congrArg Subtype.val he)⟩

lemma punctured_simplyConnected (y : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    SimplyConnectedSpace ↥(({y} : Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))ᶜ) := by
  let e := stereographic (norm_eq_of_mem_sphere y)
  have hs : e.source = ({y} : Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))ᶜ :=
    stereographic_source (norm_eq_of_mem_sphere y)
  have ht : e.target = Set.univ := stereographic_target (norm_eq_of_mem_sphere y)
  let h := (Homeomorph.setCongr hs.symm).trans
    (e.toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr ht).trans (Homeomorph.Set.univ _)))
  have : SimplyConnectedSpace ↥((ℝ ∙ (y : EuclideanSpace ℝ (Fin 5)))ᗮ) :=
    SimplyConnectedSpace.ofContractible _
  exact h.toHomotopyEquiv.simplyConnectedSpace

theorem sphere_simplyConnected :
    SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_cast) (0 : EuclideanSpace ℝ (Fin 5)) zero_le_one), ?_⟩
  intro x p
  obtain ⟨q, hpq, y, hy⟩ := homotopic_omitting p
  have := punctured_simplyConnected y
  let x' : ↥(({y} : Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))ᶜ) :=
    ⟨x, by simpa [q.source] using hy 0⟩
  have hmem (t : I) : q t ∈ ({y} : Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))ᶜ := by
    simpa using hy t
  let q' : Path x' x' :=
    { toFun := fun t => ⟨q t, hmem t⟩
      continuous_toFun := q.continuous.subtype_mk hmem
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic q' (Path.refl x')
  let incl : C(↥(({y} : Set (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1))ᶜ),
      sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := ⟨Subtype.val, continuous_subtype_val⟩
  have hq : q'.map incl.continuous = q := by ext t; rfl
  have hr : (Path.refl x').map incl.continuous = Path.refl x := by ext t; rfl
  refine hpq.trans ⟨?_⟩
  simpa only [hq, hr] using H.map incl

/-- The far end of a product: if a homeomorphism `Φ : W ≃ₜ A × [0,1]` sends the image of a closed
embedding `j : B → W` onto `A × {1}`, then `b ↦ (Φ (j b)).1` is a continuous bijection from compact
`B` onto Hausdorff `A`, hence a homeomorphism `B ≃ₜ A`. -/
lemma homeomorph_of_far_end {A B W : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace W] [CompactSpace B] [T2Space A] (j : B → W) (hj : IsClosedEmbedding j)
    (Φ : W ≃ₜ A × I) (hΦ : Φ '' range j = univ ×ˢ {1}) : Nonempty (B ≃ₜ A) := by
  have hend (b : B) : (Φ (j b)).2 = 1 := by
    have hb : Φ (j b) ∈ Φ '' range j := ⟨j b, ⟨b, rfl⟩, rfl⟩
    rw [hΦ] at hb
    exact hb.2
  let g : B → A := fun b => (Φ (j b)).1
  have hg : Continuous g := continuous_fst.comp (Φ.continuous.comp hj.continuous)
  have ginj : Function.Injective g := by
    intro b c hbc
    apply hj.injective
    apply Φ.injective
    exact Prod.ext hbc ((hend b).trans (hend c).symm)
  have gsurj : Function.Surjective g := by
    intro a
    have ha : ((a, 1) : A × I) ∈ Φ '' range j := by
      rw [hΦ]
      exact ⟨mem_univ a, rfl⟩
    obtain ⟨w, ⟨b, rfl⟩, hw⟩ := ha
    exact ⟨b, congrArg Prod.fst hw⟩
  exact ⟨@Continuous.homeoOfEquivCompactToT2 B A _ _ _ _ (Equiv.ofBijective g ⟨ginj, gsurj⟩) hg⟩

/-- Every topological homotopy four-sphere is topologically h-cobordant to `S⁴`: there is a compact
Hausdorff topological five-manifold `W` with closed embeddings `i : M → W` and `j : S⁴ → W` whose
images are disjoint and together form the boundary of `W`, and both `i` and `j` are homotopy
equivalences. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M],
    (M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ChartedSpace (EuclideanHalfSpace 5) W)
      (i : M → W) (j : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 → W),
      IsClosedEmbedding i ∧ IsClosedEmbedding j ∧ Disjoint (range i) (range j) ∧
      range i ∪ range j = (𝓡∂ 5).boundary W ∧
      (∃ e : M ≃ₕ W, ⇑e.toFun = i) ∧
      (∃ e : sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ≃ₕ W, ⇑e.toFun = j)

/-- The five-dimensional topological h-cobordism theorem, simply connected case (Freedman 1982;
Freedman and Quinn, Theorem 7.1A): let `W` be a compact, Hausdorff, simply connected topological
five-manifold whose boundary is the disjoint union of the images of closed embeddings `i : A → W`
and `j : B → W` that are homotopy equivalences. Then `W` is homeomorphic to `A × [0,1]` by a
homeomorphism sending `i a` to `(a, 0)` and the image of `j` onto `A × {1}`. -/
def H2 : Prop :=
  ∀ (A B W : Type) [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W] [T2Space W]
    [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 5) W] [SimplyConnectedSpace W]
    (i : A → W) (j : B → W),
    IsClosedEmbedding i → IsClosedEmbedding j → Disjoint (range i) (range j) →
    range i ∪ range j = (𝓡∂ 5).boundary W →
    (∃ e : A ≃ₕ W, ⇑e.toFun = i) → (∃ e : B ≃ₕ W, ⇑e.toFun = j) →
    ∃ Φ : W ≃ₜ A × I, (∀ a, Φ (i a) = (a, 0)) ∧ Φ '' range j = univ ×ˢ {1}

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1.H1 := by
  intro hcob hthm M _ _ _ e
  obtain ⟨W, _, _, _, _, i, j, hi, hj, hdisj, hbd, hei, ⟨ej, hej⟩⟩ := hcob M e
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) := sphere_simplyConnected
  have : SimplyConnectedSpace W := ej.symm.simplyConnectedSpace
  obtain ⟨Φ, -, hΦ⟩ := hthm M _ W i j hi hj hdisj hbd hei ⟨ej, hej⟩
  obtain ⟨f⟩ := homeomorph_of_far_end j hj Φ hΦ
  exact ⟨f.symm⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_dimension_four_R1_H1_R1

import FormalConjectures.Paper.DeGiorgi

-- Reduction DeGiorgi.DeGiorgi_seven.R1 of De Giorgi's conjecture — DeGiorgi seven
-- Credit: @LordMike
-- Dimension 7 copy of the merged reduction DeGiorgi.DeGiorgi_eight.R2 by @mucoucah (PR 50513):
-- same hypotheses and the same main proof with 8 replaced by 7. Savin (2009) covers every
-- dimension up to 8, so H3 is a published theorem here too, and H1 has the proof of
-- DeGiorgi.DeGiorgi_eight.R2.H1 by @3e3dev (PR 55380) in dimension 7.
-- Original header of that file follows.
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- The eight.R2 file refines the merged reduction DeGiorgi_eight.R1 by ZenimXD (PR 1464): the limit at minus infinity is derived by the
-- reflection y -> -u(-y), the upper half of the limit at plus infinity is the maximum principle (H1),
-- and the hyperplane conclusion of Savin is derived from one-dimensional symmetry (H3).
-- Lemma credits: strictMono_line adapted from Robert Beathard (ge_nine.R1.H1.R1);
-- hyperplanes_of_constant_quotient adapted from Elnasri (three.R1, PR 5218) and dk8827 (two.R1, PR 1171);
-- laplacian_comp_neg follows laplacian_comp_proj by Lettucrisp (proofs ge_nine.R1.H2).

namespace OMA.R_DeGiorgi_DeGiorgi_seven_R1

open Filter Topology

/-- Maximum principle: every bounded solution of the Allen-Cahn equation in dimension 7 takes values
in the closed interval from -1 to 1. -/
def H1 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 7) → ℝ, DeGiorgi.IsBoundedSolution u →
    ∀ x : EuclideanSpace ℝ (Fin 7), |u x| ≤ 1

/-- Open core (one-sided): a bounded solution in dimension 7 with positive first partial derivative
gets arbitrarily close to 1, in the sense that its supremum along each line in the first coordinate
direction is at least 1. -/
def H2 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 7) → ℝ, DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    ∀ x : EuclideanSpace ℝ (Fin 7),
      1 ≤ ⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))

/-- Savin's theorem in dimension 7 in the classical one-dimensional symmetry form: under the limit
conditions, all derivative quotients are constant. -/
def H3 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 7) → ℝ, DeGiorgi.IsBoundedSolution u → DeGiorgi.HasPositiveDeriv u →
    (∀ x : EuclideanSpace ℝ (Fin 7),
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) atBot (𝓝 (-1))) →
    ∃ c : Fin 7 → ℝ, ∀ x (i : Fin 7), fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) =
      c i * fderiv ℝ u x (EuclideanSpace.single (0 : Fin 7) (1 : ℝ))


open Filter Topology

/- Strict monotonicity of `u` along every line in the first coordinate direction. -/
lemma strictMono_line
    {u : EuclideanSpace ℝ (Fin 7) → ℝ} (hu_pos : DeGiorgi.HasPositiveDeriv u)
    (x : EuclideanSpace ℝ (Fin 7)) :
    StrictMono (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) := by
  let e₀ : EuclideanSpace ℝ (Fin 7) := EuclideanSpace.single (0 : Fin 7) (1 : ℝ)
  refine strictMono_of_deriv_pos fun t => ?_
  have hpos : 0 < lineDeriv ℝ u (x + t • e₀) e₀ := hu_pos (x + t • e₀)
  have hshift :
      deriv (fun s : ℝ => u (x + s • e₀)) (t + 0) =
      deriv (fun s : ℝ => u (x + (t + s) • e₀)) 0 :=
    (deriv_comp_const_add (f := fun s : ℝ => u (x + s • e₀)) t 0).symm
  rw [add_zero] at hshift
  have hfun :
      (fun s : ℝ => u (x + (t + s) • e₀)) =
      (fun s : ℝ => u ((x + t • e₀) + s • e₀)) := by
    funext s
    rw [add_smul, add_assoc]
  rw [hshift, hfun]
  exact hpos

/- The values of a bounded solution along a line are bounded above. -/
lemma bddAbove_line
    {u : EuclideanSpace ℝ (Fin 7) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (x : EuclideanSpace ℝ (Fin 7)) :
    BddAbove (Set.range (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ)))) := by
  obtain ⟨C, hC⟩ := hu.bounded
  refine ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (le_abs_self _).trans (hC _)

/- The values of a bounded solution along a line are bounded below. -/
lemma bddBelow_line
    {u : EuclideanSpace ℝ (Fin 7) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (x : EuclideanSpace ℝ (Fin 7)) :
    BddBelow (Set.range (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ)))) := by
  obtain ⟨C, hC⟩ := hu.bounded
  refine ⟨-C, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (abs_le.mp (hC _)).1

/- The limit at plus infinity along the first coordinate exists and is the supremum over the line. -/
lemma tendsto_line_atTop
    {u : EuclideanSpace ℝ (Fin 7) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : EuclideanSpace ℝ (Fin 7)) :
    Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) atTop
      (𝓝 (⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ)))) :=
  tendsto_atTop_ciSup (strictMono_line hu_pos x).monotone (bddAbove_line hu x)

/- The limit at minus infinity along the first coordinate exists and is the infimum over the line. -/
lemma tendsto_line_atBot
    {u : EuclideanSpace ℝ (Fin 7) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : EuclideanSpace ℝ (Fin 7)) :
    Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) atBot
      (𝓝 (⨅ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ)))) :=
  tendsto_atBot_ciInf (strictMono_line hu_pos x).monotone (bddBelow_line hu x)

section Reflect

open InnerProductSpace
open scoped Laplacian

lemma negCLM_apply (y : EuclideanSpace ℝ (Fin 7)) :
    (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))) y = -y := by
  simp

/- The Laplacian commutes with the point reflection (technique of laplacian_comp_proj in
proofs/DeGiorgi.DeGiorgi_ge_nine.R1.H2.lean by Lettucrisp). -/
lemma laplacian_comp_neg {u : EuclideanSpace ℝ (Fin 7) → ℝ} (hu : ContDiff ℝ 2 u)
    (x : EuclideanSpace ℝ (Fin 7)) :
    (Δ (u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7)))) x) = Δ u (-x) := by
  have hL1 := laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))))
    (EuclideanSpace.basisFun (Fin 7) ℝ)
  have hL2 := laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 7) ℝ)
  rw [congrFun hL1 x, congrFun hL2 (-x)]
  have hcomp : ∀ w : Fin 2 → EuclideanSpace ℝ (Fin 7),
      iteratedFDeriv ℝ 2 (u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7)))) x w =
        iteratedFDeriv ℝ 2 u ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))) x) ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))) ∘ w) := by
    intro w
    have h := (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))).iteratedFDeriv_comp_right (i := 2) hu x (by norm_num)
    simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def] using
      congrFun (congrArg DFunLike.coe h) w
  simp_rw [hcomp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))) ∘ ![EuclideanSpace.basisFun (Fin 7) ℝ i, EuclideanSpace.basisFun (Fin 7) ℝ i]) =
      fun k => (-1 : ℝ) • (![EuclideanSpace.basisFun (Fin 7) ℝ i,
        EuclideanSpace.basisFun (Fin 7) ℝ i] : Fin 2 → EuclideanSpace ℝ (Fin 7)) k := by
    funext k
    simp [negCLM_apply]
  rw [negCLM_apply, hw]
  have h3 := (iteratedFDeriv ℝ 2 u (-x)).map_smul_univ (fun _ : Fin 2 => (-1 : ℝ))
    ![EuclideanSpace.basisFun (Fin 7) ℝ i, EuclideanSpace.basisFun (Fin 7) ℝ i]
  simp only [Fin.prod_univ_two, mul_neg, mul_one, neg_neg, one_smul] at h3
  exact h3

/- The reflected function `y ↦ -u (-y)` is again a bounded solution. -/
lemma reflect_solution {u : EuclideanSpace ℝ (Fin 7) → ℝ} (hu : DeGiorgi.IsBoundedSolution u) :
    DeGiorgi.IsBoundedSolution (-(u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))))) := by
  have hreg : ContDiff ℝ 2 (u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7)))) := hu.regular.comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))).contDiff
  refine ⟨hreg.neg, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.bounded
    refine ⟨C, fun y => ?_⟩
    have h := hC (-y)
    simpa [negCLM_apply] using h
  · intro y
    have h1 : (Δ (u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7)))) y) = Δ u (-y) := laplacian_comp_neg hu.regular y
    have h2 := hu.solution (-y)
    rw [laplacian_neg]
    simp only [Pi.neg_apply, Function.comp_apply, h1, negCLM_apply]
    linear_combination (-1 : ℝ) * h2

/- The reflected function `y ↦ -u (-y)` again has positive first partial derivative. -/
lemma reflect_pos {u : EuclideanSpace ℝ (Fin 7) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hp : DeGiorgi.HasPositiveDeriv u) : DeGiorgi.HasPositiveDeriv (-(u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))))) := by
  intro x
  have hud : DifferentiableAt ℝ u ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))) x) :=
    (hu.regular.differentiable (by norm_num)) ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))) x)
  have h1 : HasFDerivAt (u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7)))) ((fderiv ℝ u ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))) x)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7)))) x :=
    HasFDerivAt.comp x hud.hasFDerivAt (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))).hasFDerivAt
  have h2 : HasFDerivAt (-(u ∘ (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))))) (-((fderiv ℝ u ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))) x)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))))) x := h1.neg
  rw [h2.differentiableAt.lineDeriv_eq_fderiv, h2.fderiv]
  have h3 := hp ((-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 7))) x)
  rw [hud.lineDeriv_eq_fderiv] at h3
  simpa [negCLM_apply] using h3

end Reflect

lemma sup_value (h1 : H1) (h2 : H2)
    {u : EuclideanSpace ℝ (Fin 7) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : EuclideanSpace ℝ (Fin 7)) :
    (⨆ t : ℝ, u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) = 1 := by
  apply le_antisymm
  · exact ciSup_le fun t => (le_abs_self _).trans (h1 u hu _)
  · exact h2 u hu hu_pos x

/- The limit at plus infinity along the first coordinate is `1` (from sup_value). -/
lemma limit_atTop (h1 : H1) (h2 : H2)
    {u : EuclideanSpace ℝ (Fin 7) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : EuclideanSpace ℝ (Fin 7)) :
    Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) atTop (𝓝 1) := by
  have h := tendsto_line_atTop hu hu_pos x
  rwa [sup_value h1 h2 hu hu_pos x] at h

/- The limit at minus infinity along the first coordinate is `-1`, by applying limit_atTop to the
reflected solution `y ↦ -u (-y)`. -/
lemma limit_atBot (h1 : H1) (h2 : H2)
    {u : EuclideanSpace ℝ (Fin 7) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u) (x : EuclideanSpace ℝ (Fin 7)) :
    Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) atBot
      (𝓝 (-1)) := by
  have h := limit_atTop h1 h2 (reflect_solution hu) (reflect_pos hu hu_pos) (-x)
  have h2 := h.neg.comp tendsto_neg_atBot_atTop
  refine h2.congr (fun t => ?_)
  simp only [Function.comp_apply, Pi.neg_apply, negCLM_apply, neg_neg]
  congr 1
  module

/- One-dimensional symmetry gives hyperplane level sets: if every derivative quotient is constant,
the level sets are parallel affine hyperplanes. Dimension 7 version of hyperplanes_of_constant_quotient
from the merged reductions DeGiorgi_two.R1 (dk8827) and DeGiorgi_three.R1 (Elnasri). -/
lemma hyperplanes_of_constant_quotient (u : EuclideanSpace ℝ (Fin 7) → ℝ)
    (hu : Differentiable ℝ u)
    (hv : ∀ x, 0 < fderiv ℝ u x (EuclideanSpace.single (0 : Fin 7) (1 : ℝ)))
    (c : Fin 7 → ℝ)
    (hw : ∀ x (i : Fin 7), fderiv ℝ u x (EuclideanSpace.single i (1 : ℝ)) =
      c i * fderiv ℝ u x (EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) :
    DeGiorgi.HasHyperplaneLevelSets u := by
  let e0 : EuclideanSpace ℝ (Fin 7) := EuclideanSpace.single (0 : Fin 7) (1 : ℝ)
  let L : EuclideanSpace ℝ (Fin 7) →ₗ[ℝ] ℝ :=
    { toFun := fun d => ∑ i, c i * d i
      map_add' := by
        intro a b
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        simp [Finset.mul_sum, mul_left_comm] }
  have hL (d : EuclideanSpace ℝ (Fin 7)) : L d = ∑ i, c i * d i := rfl
  have hc0 : c 0 = 1 := by
    have h := hw 0 0
    have hpos := hv 0
    have h2 : (c 0 - 1) * fderiv ℝ u 0 (EuclideanSpace.single (0 : Fin 7) (1 : ℝ)) = 0 := by
      linear_combination (-1 : ℝ) * h
    rcases mul_eq_zero.mp h2 with h1 | h1
    · linarith
    · exact absurd h1 hpos.ne'
  have hLsingle (i : Fin 7) : L (EuclideanSpace.single i (1 : ℝ)) = c i := by
    rw [hL]
    simp
  have hL0 : L e0 = 1 := by
    change L (EuclideanSpace.single (0 : Fin 7) (1 : ℝ)) = 1
    rw [hLsingle, hc0]
  have hgradient (x d : EuclideanSpace ℝ (Fin 7)) :
      fderiv ℝ u x d = fderiv ℝ u x e0 * L d := by
    have hlin : (fderiv ℝ u x : EuclideanSpace ℝ (Fin 7) →ₗ[ℝ] ℝ) = (fderiv ℝ u x e0) • L := by
      apply (EuclideanSpace.basisFun (Fin 7) ℝ).toBasis.ext
      intro i
      simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        ContinuousLinearMap.coe_coe, LinearMap.smul_apply, smul_eq_mul]
      rw [hLsingle, hw x i]
      ring
    have h := congrArg (fun f : EuclideanSpace ℝ (Fin 7) →ₗ[ℝ] ℝ => f d) hlin
    simpa using h
  have hline (x d : EuclideanSpace ℝ (Fin 7)) (t : ℝ) :
      HasDerivAt (fun s : ℝ => u (x + s • d)) (fderiv ℝ u (x + t • d) d) t := by
    exact (hu _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (((hasDerivAt_id t).smul_const d).const_add x))
  have hsame (x z : EuclideanSpace ℝ (Fin 7)) (h : L x = L z) : u x = u z := by
    have hd : L (z - x) = 0 := by rw [map_sub, h, sub_self]
    have hconst (t : ℝ) : deriv (fun s : ℝ => u (x + s • (z - x))) t = 0 := by
      rw [(hline x (z - x) t).deriv, hgradient, hd, mul_zero]
    have h01 := is_const_of_deriv_eq_zero
      (fun t => (hline x (z - x) t).differentiableAt) hconst 0 1
    simpa [add_comm] using h01
  have hdifferent (x z : EuclideanSpace ℝ (Fin 7)) (h : u x = u z) : L x = L z := by
    let t := L x - L z
    have hLz : L (z + t • e0) = L x := by
      rw [map_add, map_smul, hL0]
      simp [t]
    have hu0 : u (z + t • e0) = u z := (hsame _ _ hLz).trans h
    have hinj : Function.Injective (fun s : ℝ => u (z + s • e0)) := by
      apply StrictMono.injective
      apply strictMono_of_deriv_pos
      intro s
      rw [(hline z e0 s).deriv]
      exact hv _
    have ht : t = 0 := hinj (by simpa using hu0)
    exact sub_eq_zero.mp ht
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  refine ⟨AffineSubspace.mk' x (LinearMap.ker L), ?_, ?_⟩
  · ext z
    change u z = u x ↔ z ∈ AffineSubspace.mk' x (LinearMap.ker L)
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact ⟨hdifferent z x, hsame z x⟩
  · have hsurj : Function.Surjective L := fun r => ⟨r • e0, by simp [hL0]⟩
    have hdim := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_euclideanSpace_fin] at hdim
    simp only [Module.finrank_self] at hdim
    rw [AffineSubspace.direction_mk']
    omega

/- Savin's theorem in dimension 7 in the form of H1 of the merged reduction DeGiorgi_eight.R1, deduced from the
one-dimensional symmetry statement. -/
lemma savin_seven (h3 : H3)
    (u : EuclideanSpace ℝ (Fin 7) → ℝ) (hu : DeGiorgi.IsBoundedSolution u)
    (hu_pos : DeGiorgi.HasPositiveDeriv u)
    (hlim : ∀ x : EuclideanSpace ℝ (Fin 7),
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 7) (1 : ℝ))) atBot (𝓝 (-1))) :
    DeGiorgi.HasHyperplaneLevelSets u := by
  obtain ⟨c, hc⟩ := h3 u hu hu_pos hlim
  have hud : Differentiable ℝ u := hu.regular.differentiable (by norm_num)
  have hv : ∀ x, 0 < fderiv ℝ u x (EuclideanSpace.single (0 : Fin 7) (1 : ℝ)) := by
    intro x
    simpa only [(hud x).lineDeriv_eq_fderiv] using hu_pos x
  exact hyperplanes_of_constant_quotient u hud hv c hc


theorem main : H1 → H2 → H3 → type_of% @DeGiorgi.DeGiorgi_seven := by
  intro h1 h2 h3
  unfold DeGiorgi.DeGiorgi_conclusion
  intro u hu
  exact savin_seven h3 u hu.1 hu.2
    (fun x => ⟨limit_atTop h1 h2 hu.1 hu.2 x, limit_atBot h1 h2 hu.1 hu.2 x⟩)

end OMA.R_DeGiorgi_DeGiorgi_seven_R1

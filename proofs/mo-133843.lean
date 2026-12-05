import OMAStatements.S_mo_133843
import Mathlib

/-!
# Deleting weak homeomorphism in a Hilbert space

Source: https://mathoverflow.net/questions/133843
Credit: @tbarton16

In the norm topology, an infinite-dimensional Hilbert space `H` is
homeomorphic to `H` with its zero vector removed. Does every such `H`
also admit a bijection to its punctured space that is continuous in both
directions for the weak topologies?

Here `H` is a complete inner product space over the real or complex
numbers, with no separability assumption. Infinite-dimensional means
not finite-dimensional over the scalar field. The weak topology is the
coarsest topology making all norm-continuous linear functionals
continuous, and the punctured space carries its induced subspace
topology. The statement below is the affirmative form of the question.
-/

namespace Src.S_mo_133843

def Claim : Prop :=
    ∀ (𝕜 : Type*) [RCLike 𝕜] (H : Type*) [NormedAddCommGroup H]
      [InnerProductSpace 𝕜 H] [CompleteSpace H],
      ¬ FiniteDimensional 𝕜 H →
        Nonempty (Homeomorph (WeakSpace 𝕜 H)
          {x : WeakSpace 𝕜 H // x ≠ toWeakSpace 𝕜 H (0 : H)})

end Src.S_mo_133843

/-! ## Our agent's proof, with the index type `ℝ` of the counterexample generalised to `ULift.{u} ℝ` -/

open Set Topology Bornology
open scoped ENNReal

universe u

private abbrev Hilbert0 : Type u := lp (fun _ : ULift.{u} ℝ => ℝ) 2

lemma hilbert_inclusion_surjective {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let T := InnerProductSpace.toDual ℝ H
  let L : StrongDual ℝ H := Φ.comp T.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨T.symm L, ContinuousLinearMap.ext fun f => ?_⟩
  have hf : f = T (T.symm f) := (T.apply_symm_apply f).symm
  have hL : L (T.symm f) = Φ f := by
    have : T (T.symm f) = f := T.apply_symm_apply f
    simp [L, this]
  have hTz : T (T.symm L) = L := T.apply_symm_apply L
  calc
    (NormedSpace.inclusionInDoubleDual ℝ H (T.symm L)) f = f (T.symm L) := rfl
    _ = T (T.symm f) (T.symm L) := by rw [← hf]
    _ = inner ℝ (T.symm f) (T.symm L) := rfl
    _ = inner ℝ (T.symm L) (T.symm f) := real_inner_comm _ _
    _ = (T (T.symm L)) (T.symm f) := rfl
    _ = L (T.symm f) := by rw [hTz]
    _ = Φ f := hL

lemma weak_closedBall_compact {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (R : ℝ) :
    IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) := by
  let S : Set (WeakSpace ℝ H) := toWeakSpace ℝ H '' Metric.closedBall (0 : H) R
  have hinj : Function.Injective (toWeakSpace ℝ H) := (toWeakSpace ℝ H).injective
  have hb : IsBounded ((toWeakSpace ℝ H) ⁻¹' S) := by
    have : (toWeakSpace ℝ H) ⁻¹' S = Metric.closedBall (0 : H) R :=
      Set.preimage_image_eq _ hinj
    rw [this]
    exact Metric.isBounded_closedBall
  have hrange : closure (NormedSpace.inclusionInDoubleDualWeak ℝ H '' S) ⊆
      Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ H) := by
    intro y _
    -- surjectivity of inclusionInDoubleDual gives surjectivity of its weak version
    obtain ⟨z, hz⟩ := hilbert_inclusion_surjective (H := H)
      (StrongDual.toWeakDual.symm y)
    refine Set.mem_range.2 ⟨toWeakSpace ℝ H z, ?_⟩
    apply StrongDual.toWeakDual.injective
    exact hz
  have hcomp := NormedSpace.isCompact_closure_of_isBounded (𝕜 := ℝ) (X := H) S hb hrange
  have hconv : Convex ℝ (Metric.closedBall (0 : H) R) := convex_closedBall _ _
  have hcl := Convex.toWeakSpace_closure (𝕜 := ℝ) (E := H) hconv
  rw [Metric.isClosed_closedBall.closure_eq] at hcl
  -- hcl : toWeakSpace '' closedBall = closure (toWeakSpace '' closedBall)
  change IsCompact (closure S) at hcomp
  rw [← hcl] at hcomp
  exact hcomp

lemma weak_sigmaCompact {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : SigmaCompactSpace (WeakSpace ℝ H) := by
  have hU : (⋃ n : ℕ, toWeakSpace ℝ H '' Metric.closedBall (0 : H) (n : ℝ)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_ge ‖(toWeakSpace ℝ H).symm x‖
    refine mem_iUnion.2 ⟨n, ⟨(toWeakSpace ℝ H).symm x, ?_, (toWeakSpace ℝ H).apply_symm_apply x⟩⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hn
  refine ⟨?_⟩
  rw [← hU]
  exact isSigmaCompact_iUnion_of_isCompact _ (fun n => weak_closedBall_compact (H := H) (n : ℝ))

lemma exists_finite_separating {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : Set (WeakSpace ℝ H)} (hK : IsCompact K)
    (h0 : (0 : WeakSpace ℝ H) ∉ K) :
    ∃ F : Finset (StrongDual ℝ H),
      ∀ x ∈ K, ∃ f ∈ F, f ((toWeakSpace ℝ H).symm x) ≠ 0 := by
  let V : StrongDual ℝ H → Set (WeakSpace ℝ H) :=
    fun f => {x | f ((toWeakSpace ℝ H).symm x) ≠ 0}
  have hopen : ∀ f, IsOpen (V f) := by
    intro f
    have hcont : Continuous (fun x : WeakSpace ℝ H => f ((toWeakSpace ℝ H).symm x)) :=
      WeakBilin.eval_continuous _ f
    exact isOpen_ne_fun hcont continuous_const
  have hcov : K ⊆ ⋃ f, V f := by
    intro x hx
    have hx0 : (toWeakSpace ℝ H).symm x ≠ 0 := by
      intro h
      apply h0
      have hx' : toWeakSpace ℝ H ((toWeakSpace ℝ H).symm x) = x :=
        (toWeakSpace ℝ H).apply_symm_apply x
      rw [h, map_zero] at hx'
      simpa [hx'] using hx
    refine mem_iUnion.2 ⟨InnerProductSpace.toDual ℝ H ((toWeakSpace ℝ H).symm x), ?_⟩
    change _ ≠ 0
    rw [InnerProductSpace.toDual_apply_apply]
    exact inner_self_ne_zero.mpr hx0
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover V hopen hcov
  refine ⟨F, fun x hx => ?_⟩
  have := hF hx
  simpa [V] using this

lemma exists_nonzero_vanishing_of_countable
    {S : Set (StrongDual ℝ (lp (fun _ : ULift.{u} ℝ => ℝ) 2))} (hS : S.Countable) :
    ∃ x : lp (fun _ : ULift.{u} ℝ => ℝ) 2, x ≠ 0 ∧ ∀ f ∈ S, f x = 0 := by
  classical
  let y : StrongDual ℝ (lp (fun _ : ULift.{u} ℝ => ℝ) 2) → (lp (fun _ : ULift.{u} ℝ => ℝ) 2) := fun f => (InnerProductSpace.toDual ℝ (lp (fun _ : ULift.{u} ℝ => ℝ) 2)).symm f
  let U : Set (ULift.{u} ℝ) := ⋃ f ∈ S, {i | y f i ≠ 0}
  have hUcount : U.Countable := by
    apply hS.biUnion
    intro f hf
    have hsum := (lp.memℓp (y f)).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    have hsupp := hsum.countable_support
    apply hsupp.mono
    intro i hi
    simp [Function.support, hi]
  have hU : U ≠ univ := by
    intro h
    apply not_countable_univ (α := ULift.{u} ℝ)
    rw [← h]
    exact hUcount
  obtain ⟨i, hi⟩ := (ne_univ_iff_exists_notMem U).mp hU
  let x : lp (fun _ : ULift.{u} ℝ => ℝ) 2 := lp.single 2 i (1 : ℝ)
  refine ⟨x, ?_, ?_⟩
  · intro hx0
    have h1 : x i = 1 := lp.single_apply_self _ _ _
    rw [hx0] at h1
    simp at h1
  · intro f hf
    have hyi : y f i = 0 := by
      by_contra hne
      apply hi
      exact mem_iUnion₂.2 ⟨f, hf, hne⟩
    have hfx : f x = inner ℝ (y f) x :=
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := lp (fun _ : ULift.{u} ℝ => ℝ) 2) (x := x) (y := f)).symm
    rw [hfx, lp.inner_single_right, hyi]
    simp

lemma punctured_not_sigmaCompact :
    ¬ IsSigmaCompact (univ : Set {x : WeakSpace ℝ Hilbert0.{u} //
      x ≠ toWeakSpace ℝ Hilbert0.{u} (0 : Hilbert0.{u})}) := by
  intro hsigma
  obtain ⟨K, hKcomp, hKcov⟩ := hsigma
  have hsep : ∀ n, ∃ F : Finset (StrongDual ℝ Hilbert0.{u}),
      ∀ x ∈ Subtype.val '' K n, ∃ f ∈ F, f ((toWeakSpace ℝ Hilbert0.{u}).symm x) ≠ 0 := by
    intro n
    apply exists_finite_separating ((hKcomp n).image continuous_subtype_val)
    rintro ⟨p, hpK, hp0⟩
    exact p.2 (by simpa using hp0)
  choose F hF using hsep
  let S : Set (StrongDual ℝ Hilbert0.{u}) := ⋃ n, (F n : Set (StrongDual ℝ Hilbert0.{u}))
  have hScount : S.Countable := by
    apply countable_iUnion
    intro n
    exact Finset.countable_toSet _
  obtain ⟨x, hx0, hxvanish⟩ := exists_nonzero_vanishing_of_countable hScount
  let p : {x : WeakSpace ℝ Hilbert0.{u} // x ≠ toWeakSpace ℝ Hilbert0.{u} (0 : Hilbert0.{u})} :=
    ⟨toWeakSpace ℝ Hilbert0.{u} x, fun h => hx0 ((toWeakSpace ℝ Hilbert0.{u}).injective h)⟩
  have hpmem : p ∈ ⋃ n, K n := by
    rw [hKcov]
    exact mem_univ p
  obtain ⟨n, hn⟩ := mem_iUnion.mp hpmem
  have hpK : p.1 ∈ Subtype.val '' K n := ⟨p, hn, rfl⟩
  obtain ⟨f, hfF, hfne⟩ := hF n p.1 hpK
  have hfS : f ∈ S := mem_iUnion.2 ⟨n, Finset.mem_coe.2 hfF⟩
  have hxsymm : (toWeakSpace ℝ Hilbert0.{u}).symm p.1 = x :=
    (toWeakSpace ℝ Hilbert0.{u}).symm_apply_apply x
  rw [hxsymm] at hfne
  exact hfne (hxvanish f hfS)

theorem Task.claim_fails : ¬ Src.S_mo_133843.Claim.{0,u} := by
  intro hclaim
  unfold Src.S_mo_133843.Claim at hclaim
  have hinf : ¬ FiniteDimensional ℝ Hilbert0.{u} := by
    intro hfin
    let T : Hilbert0.{u} →ₗ[ℝ] (ℕ → ℝ) :=
      { toFun := fun x n => x (ULift.up (n : ℝ))
        map_add' := by intro x y; funext n; simp
        map_smul' := by intro c x; funext n; simp }
    have hli : LinearIndependent ℝ (fun n : ℕ => lp.single 2 (ULift.up (n : ℝ)) (1 : ℝ) : ℕ → Hilbert0.{u}) := by
      apply LinearIndependent.of_comp T
      have hcomp : T ∘ (fun n : ℕ => lp.single 2 (ULift.up (n : ℝ)) (1 : ℝ) : ℕ → Hilbert0.{u}) =
          (fun n : ℕ => Pi.single n (1 : ℝ)) := by
        funext n m
        simp [T, lp.single_apply, Pi.single_apply]
        exact if_congr ⟨fun h => by simpa using congrArg ULift.down h, fun h => by rw [h]⟩ rfl rfl
      rw [hcomp]
      exact Pi.linearIndependent_single_one ℕ ℝ
    have hlt := hli.lt_aleph0_of_finiteDimensional
    rw [Cardinal.mk_nat] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨homeo⟩ := hclaim ℝ Hilbert0.{u} hinf
  have hsigma : IsSigmaCompact (univ : Set (WeakSpace ℝ Hilbert0.{u})) :=
    isSigmaCompact_univ_iff.mpr weak_sigmaCompact
  have himg : IsSigmaCompact (homeo '' univ) := (homeo.isSigmaCompact_image).2 hsigma
  rw [image_univ, homeo.surjective.range_eq] at himg
  exact punctured_not_sigmaCompact himg

/-! ## Bridge to the merged statement -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_133843.main) := by
  intro hmain
  apply Task.claim_fails
  intro 𝕜 _ H _ _ _ hfin
  obtain ⟨e⟩ := hmain 𝕜 H hfin
  rw [map_zero]
  exact ⟨e⟩

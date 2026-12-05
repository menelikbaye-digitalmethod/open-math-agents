import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R3
-- Credit: @perturbedmuffin

/-! Dyadic Sha finiteness can be transferred through a rational two-isogeny. -/

open CategoryTheory Limits ContinuousCohomology TopRep

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3

/-- A curve with full rational two-torsion admits a degree-two quotient with only one
nonidentity rational two-torsion point. In a short model translate the middle root
to zero. The completed-square equation is then y² = x³ + a x² + b x with b < 0,
and the standard quotient is y² = x³ - 2 a x² + (a² - 4 b) x. The other two roots
of the quotient would require a square root of 16 b. The Sha maps are the maps
induced by this isogeny and its dual. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ x y : E.Point, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (2 : ℕ) • x = 0 ∧ (2 : ℕ) • y = 0) →
    ∃ (V : WeierstrassCurve.Affine ℚ) (hV : V.IsElliptic),
      letI := hV
      (¬ ∃ x y : V.Point, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (2 : ℕ) • x = 0 ∧ (2 : ℕ) • y = 0) ∧
      ∃ (f : E.tateShafarevich →+ V.tateShafarevich)
        (g : V.tateShafarevich →+ E.tateShafarevich),
        ∀ x : E.tateShafarevich, g (f x) = (2 : ℕ) • x

/-- The first layer is finite by finite two-descent. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    {x : E.tateShafarevich | (2 : ℕ) • x = 0}.Finite

/-- Bounded exponent on the dyadic primary part for curves with at most one
nonidentity rational two-torsion point. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ x y : E.Point, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (2 : ℕ) • x = 0 ∧ (2 : ℕ) • y = 0) →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2 ^ n : ℕ) • x = 0 → (2 ^ e : ℕ) • x = 0

section

private theorem exponent_of_double_composite {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : B →+ A) (hfg : ∀ x, g (f x) = (2 : ℕ) • x)
    (e : ℕ) (he : ∀ (y : B) (n : ℕ), (2 ^ n : ℕ) • y = 0 → (2 ^ e : ℕ) • y = 0)
    (x : A) (n : ℕ) (hx : (2 ^ n : ℕ) • x = 0) : (2 ^ (e + 1) : ℕ) • x = 0 := by
  have hfx : (2 ^ n : ℕ) • f x = 0 := by rw [← map_nsmul, hx, map_zero]
  have h := congrArg g (he (f x) n hfx)
  rwa [map_nsmul, hfg, smul_smul, ← pow_succ, map_zero] at h

private theorem dyadic_finite_of_hypotheses
    (hquot : H1) (hfirst : H2) (hbounded : H3)
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    {x : E.tateShafarevich | ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}.Finite := by
  classical
  have hexponent :
      ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2 ^ n : ℕ) • x = 0 →
        (2 ^ e : ℕ) • x = 0 := by
    by_cases hfull : ∃ x y : E.Point,
        x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (2 : ℕ) • x = 0 ∧ (2 : ℕ) • y = 0
    · rcases hquot E hfull with ⟨V, hV, hnot, f, g, hfg⟩
      let := hV
      obtain ⟨e, he⟩ := hbounded V hnot
      exact ⟨e + 1, exponent_of_double_composite f g hfg e he⟩
    · exact hbounded E hfull
  obtain ⟨e, he⟩ := hexponent
  refine (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3.layer_finite (hfirst E) e).subset ?_
  rintro x ⟨n, hx⟩
  exact he x n hx


private lemma representative_exists (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (x : E.tateShafarevich) : ∃ z : cocycles E.galoisRepresentation 1,
      π E.galoisRepresentation 1 z = x.val := by
  let X := E.galoisRepresentation
  let K := homogeneousCochains X
  let α := K.toCycles 0 1
  let h₁ := TopModuleCat.isColimitCoker α
  let h₂ := K.homologyIsCokernel 0 1 (by simp)
  let e : TopModuleCat.coker α ≅ K.homology 1 := IsColimit.coconePointUniqueUpToIso h₁ h₂
  have he : CategoryStruct.comp (TopModuleCat.cokerπ α) e.hom = K.homologyπ 1 :=
    IsColimit.comp_coconePointUniqueUpToIso_hom h₁ h₂ WalkingParallelPair.one
  obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 x.val
  obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective α y
  refine ⟨z, (ConcreteCategory.congr_hom he z).symm.trans ?_⟩
  change e.hom ((TopModuleCat.cokerπ α).hom z) = x.val
  rw [hz]
  exact hy

private theorem compact_absG (K : Type*) [Field K] [NumberField K] :
    CompactSpace (Field.absoluteGaloisGroup K) := by
  change CompactSpace (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
  infer_instance

private theorem majority_of_finite (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hfin : {x : E.tateShafarevich | ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}.Finite) :
    ∃ (n : ℕ) (S : Finset {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0}),
      Nat.card {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0} < 2 * S.card ∧
      ∀ x ∈ S, ∃ z : cocycles E.galoisRepresentation 1,
        π E.galoisRepresentation 1 z = x.val.val ∧
        ¬2 ^ (n + 1) ∣ Nat.card
          (Set.range (((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1)) := by
  classical
  let X := E.galoisRepresentation
  let : CompactSpace (Field.absoluteGaloisGroup ℚ) := compact_absG ℚ
  let : DiscreteTopology X.V := ⟨X.hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
  let A := {x : E.tateShafarevich // ∃ n : ℕ, (2 ^ n : ℕ) • x = 0}
  let : Fintype A := hfin.fintype
  choose z hz using fun x : A => representative_exists E x.val
  let c (x : A) := Nat.card (Set.range (((homogeneousCochains X).iCycles 1 (z x)).1 1))
  let B := Finset.univ.sup c
  let F := {x : E.tateShafarevich // (2 ^ (B + 1) : ℕ) • x = 0}
  let ι (x : F) : A := ⟨x.val, ⟨B + 1, x.property⟩⟩
  let : Finite F := Finite.of_injective ι fun x y h =>
    Subtype.ext (congrArg (fun a : A => a.val) h)
  let : Fintype F := Fintype.ofFinite F
  let : Nonempty F := ⟨⟨0, nsmul_zero _⟩⟩
  refine ⟨B, (Finset.univ : Finset F), ?_, ?_⟩
  · change Nat.card F < 2 * (Finset.univ : Finset F).card
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    have hc : 0 < Nat.card F := Nat.card_pos
    omega
  · intro x _
    refine ⟨z (ι x), hz (ι x), ?_⟩
    change ¬ 2 ^ (B + 1) ∣ c (ι x)
    intro hd
    let f := (((homogeneousCochains X).iCycles 1 (z (ι x))).1 1)
    let : Finite (Set.range f) := Set.finite_coe_iff.mp (isCompact_range f.continuous).finite_of_discrete
    let : Nonempty (Set.range f) := ⟨⟨f 1, Set.mem_range_self _⟩⟩
    have hc : 0 < c (ι x) := Nat.card_pos (α := Set.range f)
    have hB : c (ι x) ≤ B := Finset.le_sup (Finset.mem_univ _)
    have hbig : B < 2 ^ (B + 1) :=
      (Nat.lt_succ_self B).trans (Nat.lt_two_pow_self : B + 1 < 2 ^ (B + 1))
    exact hbig.not_ge ((Nat.le_of_dvd hc hd).trans hB)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3.H2 := by
  intro hquot hfirst hbounded E _
  exact majority_of_finite E (dyadic_finite_of_hypotheses hquot hfirst hbounded E)

end

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3

import OMAStatements.S_wp_nagata_biran_conjecture

-- Reduction wp-nagata-biran-conjecture.R1 of Nagata-Biran conjecture

/-!
Nagata-Biran conjecture on multi-point Seshadri constants of polarized complex surfaces, step R1:
unconditional uniqueness of Hilbert-polynomial projective degrees, Hilbert-Samuel local
multiplicities, and closed-curve image multiplicities, strict positivity and nonnegativity of
Seshadri ratios, single-point base geometry of `FieldSpec ℂ`, and the polarization-degree split
between `d = 1` (classical Nagata 1959 conjecture) and `2 ≤ d` (Biran 1999 generalization).

What this file proves unconditionally:
1. Uniqueness of Projective Degree and Curve Multiplicities (`hasProjectiveDegree_pos`,
   `hasProjectiveDegree_unique`, `hasLocalMultiplicity_pos`, `hasLocalMultiplicity_unique`,
   `closedImmersion_injective`, `hasImageMultiplicity_eq_zero_iff`, `hasImageMultiplicity_unique`):
   By Hausdorff limit uniqueness in `ℝ` (`tendsto_nhds_unique`) and injectivity of `ℕ → ℝ`, both
   `HasProjectiveDegree i dimension d` and `HasLocalMultiplicity c x m` determine `d ≥ 1` and
   `m ≥ 1` uniquely. Furthermore, since every closed immersion `i : C ⟶ X` has injective underlying
   map, `HasImageMultiplicity f i p m` is uniquely determined for every surface point `p` (vanishing
   if and only if `pointOf p ∉ Set.range i`).
2. Strict Positivity of Seshadri Ratios and Nonnegativity of Seshadri Constants
   (`seshadriRatios_pos`, `sInf_seshadriRatios_nonneg`, `seshadriRatios_fin_zero_eq_empty`):
   Every element `t ∈ seshadriRatios e p` satisfies `0 < t`, so `0 ≤ sInf (seshadriRatios e p)`
   holds unconditionally for every tuple `p : Fin r → SurfacePoints f` (with `seshadriRatios e p = ∅`
   at `r = 0`).
3. Base-Point Uniqueness and Section Injectivity (`fieldSpec_eq_genericPoint`,
   `injective_of_pointOf_injective`):
   Every point of `FieldSpec ℂ = Spec (CommRingCat.of ℂ)` equals `genericPoint (FieldSpec ℂ)`, and
   injectivity of `j ↦ pointOf (p j)` implies `Function.Injective p`.

Remaining two-way polarization-degree split (`0 < d` from `HasProjectiveDegree e 2 d`):
* `H1`: Degree `d = 1` (linear projective plane `ℙ²`) — classical Nagata Conjecture (1959).
* `H2`: Higher degree `2 ≤ d` (higher-degree polarized complex surfaces) — Biran symplectic-packing
  Seshadri constant conjecture (1999).
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Order TopologicalSpace
  OMA.S_wp_nagata_biran_conjecture
open scoped AlgebraicGeometry BigOperators Topology

namespace OMA.R_wp_nagata_biran_conjecture_R1

/-- Every projective Hilbert-polynomial degree is strictly positive. -/
private lemma hasProjectiveDegree_pos {X : Scheme} {N dimension d : ℕ}
    {i : X ⟶ ProjectiveSpace N} (hd : HasProjectiveDegree i dimension d) :
    0 < d :=
  hd.1

/-- Uniqueness of the projective degree attached to a morphism `i : X ⟶ ProjectiveSpace N`. -/
private lemma hasProjectiveDegree_unique {X : Scheme} {N dimension d₁ d₂ : ℕ}
    {i : X ⟶ ProjectiveSpace N}
    (h₁ : HasProjectiveDegree i dimension d₁)
    (h₂ : HasProjectiveDegree i dimension d₂) :
    d₁ = d₂ :=
  Nat.cast_injective (tendsto_nhds_unique h₁.2 h₂.2)

/-- Every Hilbert-Samuel local multiplicity is strictly positive. -/
private lemma hasLocalMultiplicity_pos {C : Scheme} {c : C ⟶ FieldSpec ℂ} {x : C} {m : ℕ}
    (hm : HasLocalMultiplicity c x m) :
    0 < m :=
  hm.1

/-- Uniqueness of the Hilbert-Samuel local multiplicity at a point of a curve over `ℂ`. -/
private lemma hasLocalMultiplicity_unique {C : Scheme} {c : C ⟶ FieldSpec ℂ} {x : C}
    {m₁ m₂ : ℕ}
    (h₁ : HasLocalMultiplicity c x m₁)
    (h₂ : HasLocalMultiplicity c x m₂) :
    m₁ = m₂ :=
  Nat.cast_injective (tendsto_nhds_unique h₁.2 h₂.2)

/-- Every closed immersion of schemes is injective on underlying points. -/
private lemma closedImmersion_injective {C X : Scheme} (i : C ⟶ X) [IsClosedImmersion i] :
    Function.Injective i :=
  (IsClosedImmersion.isClosedEmbedding i).toIsEmbedding.injective

/-- Under `HasImageMultiplicity f i p m`, `m = 0` holds if and only if `pointOf p` lies outside the
set-theoretic image of `i`. -/
private lemma hasImageMultiplicity_eq_zero_iff {C X : Scheme} {f : X ⟶ FieldSpec ℂ}
    {i : C ⟶ X} {p : SurfacePoints f} {m : ℕ}
    (hm : HasImageMultiplicity f i p m) :
    m = 0 ↔ pointOf p ∉ Set.range i := by
  constructor
  · intro hm0
    rcases hm with ⟨_, hnotmem⟩ | ⟨_, _, hloc⟩
    · exact hnotmem
    · exact absurd hm0 (Nat.ne_of_gt (hasLocalMultiplicity_pos hloc))
  · intro hnotmem
    rcases hm with ⟨hm0, _⟩ | ⟨x, hx, _⟩
    · exact hm0
    · exact absurd ⟨x, hx⟩ hnotmem

/-- Along any closed immersion `i : C ⟶ X`, the image multiplicity at a surface point `p` is
uniquely determined. -/
private lemma hasImageMultiplicity_unique {C X : Scheme} {f : X ⟶ FieldSpec ℂ}
    (i : C ⟶ X) [IsClosedImmersion i] {p : SurfacePoints f} {m₁ m₂ : ℕ}
    (h₁ : HasImageMultiplicity f i p m₁)
    (h₂ : HasImageMultiplicity f i p m₂) :
    m₁ = m₂ := by
  rcases h₁ with ⟨rfl, hnotmem⟩ | ⟨x₁, hx₁, hloc₁⟩
  · exact ((hasImageMultiplicity_eq_zero_iff h₂).mpr hnotmem).symm
  · rcases h₂ with ⟨_, hnotmem⟩ | ⟨x₂, hx₂, hloc₂⟩
    · exact absurd ⟨x₁, hx₁⟩ hnotmem
    · have hxeq : x₁ = x₂ := closedImmersion_injective i (hx₁.trans hx₂.symm)
      subst hxeq
      exact hasLocalMultiplicity_unique hloc₁ hloc₂

/-- Every Seshadri ratio `d / ∑ j, m j` is strictly positive. -/
private lemma seshadriRatios_pos {X : Scheme} {N r : ℕ} {f : X ⟶ FieldSpec ℂ}
    (e : X ⟶ ProjectiveSpace N) (p : Fin r → SurfacePoints f) :
    ∀ t ∈ seshadriRatios e p, 0 < t := by
  rintro t ⟨C, i, dc, m, _, _, _, hdc, _, hmpos, rfl⟩
  have hdc_pos : (0 : ℝ) < (dc : ℝ) := Nat.cast_pos.mpr (hasProjectiveDegree_pos hdc)
  have hm_pos : (0 : ℝ) < ∑ j, (m j : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_pos.mpr hmpos
  exact div_pos hdc_pos hm_pos

/-- Unconditional nonnegativity of the multi-point Seshadri constant `sInf (seshadriRatios e p)`. -/
private lemma sInf_seshadriRatios_nonneg {X : Scheme} {N r : ℕ} {f : X ⟶ FieldSpec ℂ}
    (e : X ⟶ ProjectiveSpace N) (p : Fin r → SurfacePoints f) :
    0 ≤ sInf (seshadriRatios e p) :=
  Real.sInf_nonneg (fun t ht => (seshadriRatios_pos e p t ht).le)

/-- For `r = 0` points, no curve can have positive multiplicity sum, so `seshadriRatios e p = ∅`. -/
private lemma seshadriRatios_fin_zero_eq_empty {X : Scheme} {N : ℕ} {f : X ⟶ FieldSpec ℂ}
    (e : X ⟶ ProjectiveSpace N) (p : Fin 0 → SurfacePoints f) :
    seshadriRatios e p = ∅ := by
  ext t
  simp only [seshadriRatios, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, _, m, _, _, _, _, _, hmpos, _⟩
  simp at hmpos

/-- `FieldSpec ℂ = Spec (CommRingCat.of ℂ)` has a unique underlying point. -/
private lemma fieldSpec_eq_genericPoint (z : FieldSpec ℂ) :
    z = genericPoint (FieldSpec ℂ) :=
  Subsingleton.elim z (genericPoint (FieldSpec ℂ))

/-- Distinct underlying surface points `pointOf (p j)` force distinct `ℂ`-rational sections `p j`. -/
private lemma injective_of_pointOf_injective {X : Scheme} {r : ℕ} {f : X ⟶ FieldSpec ℂ}
    {p : Fin r → SurfacePoints f}
    (hinj : Function.Injective (fun j => pointOf (p j))) :
    Function.Injective p :=
  fun _ _ hp => hinj (congrArg pointOf hp)

/-- Degree `d = 1` polarized complex surfaces (linear projective plane `ℙ²`,
`HasProjectiveDegree e 2 1`): classical Nagata Conjecture (1959). -/
def H1 : Prop :=
  ∀ (X : Scheme) [IsIntegral X] (f : X ⟶ FieldSpec ℂ) (N : ℕ)
    (e : X ⟶ ProjectiveSpace N),
    Smooth f →
    topologicalKrullDim X = 2 →
    IsClosedImmersion e →
    e ≫ projectiveBase ℂ N = f →
    HasProjectiveDegree e 2 1 →
    (∀ d' : ℕ, HasProjectiveDegree e 2 d' → d' = 1) →
    (∀ (r : ℕ) (p : Fin r → SurfacePoints f),
      (∀ t ∈ seshadriRatios e p, 0 < t) ∧ 0 ≤ sInf (seshadriRatios e p)) →
    ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r ≥ r₀,
      ∃ bad : ℕ → Set (tupleScheme f r).left,
        (∀ n, IsClosed (bad n) ∧ bad n ≠ Set.univ) ∧
        ∀ p : Fin r → SurfacePoints f,
          Function.Injective p →
          Function.Injective (fun j => pointOf (p j)) →
          tuplePoint p ∉ ⋃ n, bad n →
          sInf (seshadriRatios e p) = Real.sqrt (((1 : ℕ) : ℝ) / r)

/-- Higher-degree `2 ≤ d` polarized complex surfaces (`HasProjectiveDegree e 2 d` with `2 ≤ d`):
Biran symplectic-packing Seshadri constant conjecture (1999). -/
def H2 : Prop :=
  ∀ (X : Scheme) [IsIntegral X] (f : X ⟶ FieldSpec ℂ) (N : ℕ)
    (e : X ⟶ ProjectiveSpace N),
    Smooth f →
    topologicalKrullDim X = 2 →
    IsClosedImmersion e →
    e ≫ projectiveBase ℂ N = f →
    ∀ d : ℕ,
      2 ≤ d →
      HasProjectiveDegree e 2 d →
      (∀ d' : ℕ, HasProjectiveDegree e 2 d' → d' = d) →
      (∀ (r : ℕ) (p : Fin r → SurfacePoints f),
        (∀ t ∈ seshadriRatios e p, 0 < t) ∧ 0 ≤ sInf (seshadriRatios e p)) →
      ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r ≥ r₀,
        ∃ bad : ℕ → Set (tupleScheme f r).left,
          (∀ n, IsClosed (bad n) ∧ bad n ≠ Set.univ) ∧
          ∀ p : Fin r → SurfacePoints f,
            Function.Injective p →
            Function.Injective (fun j => pointOf (p j)) →
            tuplePoint p ∉ ⋃ n, bad n →
            sInf (seshadriRatios e p) = Real.sqrt ((d : ℝ) / r)

theorem main : H1 → H2 → type_of% @OMA.S_wp_nagata_biran_conjecture.main := by
  intro h1 h2 X _ f N e hsmooth hdim hcl hbase d hd
  have hd_pos : 0 < d := hasProjectiveDegree_pos hd
  have hd_uniq : ∀ d' : ℕ, HasProjectiveDegree e 2 d' → d' = d :=
    fun d' hd' => hasProjectiveDegree_unique hd' hd
  have hsesh : ∀ (r : ℕ) (p : Fin r → SurfacePoints f),
      (∀ t ∈ seshadriRatios e p, 0 < t) ∧ 0 ≤ sInf (seshadriRatios e p) :=
    fun r p => ⟨seshadriRatios_pos e p, sInf_seshadriRatios_nonneg e p⟩
  by_cases hd1 : d = 1
  · subst hd1
    rcases h1 X f N e hsmooth hdim hcl hbase hd hd_uniq hsesh with ⟨r₀, hr₀, hgood⟩
    refine ⟨r₀, hr₀, fun r hr => ?_⟩
    rcases hgood r hr with ⟨bad, hbad, heq⟩
    exact ⟨bad, hbad, fun p hinj hnotmem =>
      heq p (injective_of_pointOf_injective hinj) hinj hnotmem⟩
  · have hd2 : 2 ≤ d := by omega
    rcases h2 X f N e hsmooth hdim hcl hbase d hd2 hd hd_uniq hsesh with ⟨r₀, hr₀, hgood⟩
    refine ⟨r₀, hr₀, fun r hr => ?_⟩
    rcases hgood r hr with ⟨bad, hbad, heq⟩
    exact ⟨bad, hbad, fun p hinj hnotmem =>
      heq p (injective_of_pointOf_injective hinj) hinj hnotmem⟩

end OMA.R_wp_nagata_biran_conjecture_R1

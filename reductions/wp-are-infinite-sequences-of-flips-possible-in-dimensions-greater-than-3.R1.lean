import OMAStatements.S_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3

/-!
Reduction of the termination conjecture for elementary canonical flips of terminal projective
varieties in dimensions d >= 4 into the 4-dimensional case (d = 4, proved by Kawamata, Fujino,
and Birkar-Cascini-Hacon-McKernan) and the higher-dimensional case (5 <= d).

Unconditional results established before splitting:
1. Pointwise uniqueness fieldSpec_eq on FieldSpec K = Spec K for any field K, showing every prime
   ideal of K is the zero ideal.
2. Fiber collapse contractedCurve_fiber_eq along any contracted curve g : C -> V.X of
   f : V.X -> W.X, proving f (g z) = f (g w) for all z, w in C, hence non-injectivity and
   non-isomorphy (not IsIso f) of every flipping contraction.
3. Open-restriction injectivity injOn_preimage_of_isIso_morphismRestrict via morphismRestrict_ι,
   proving that for any small birational morphism f : V.X -> W.X and contracted curve g : C -> V.X,
   the contracted image f (g z) lies outside the isomorphism locus U, hence every point on g
   avoids all codimension-1 prime divisors on both V.X and W.X (coheight (g z) != 1 and
   coheight (f (g z)) != 1).
4. Positivity 0 < (X i).canonical.size for every variety in an infinite flip sequence from
   RelativePicardOne.
-/

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open OMA.S_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3
open scoped AlgebraicGeometry

namespace OMA.R_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_R1

private lemma fieldSpec_eq {K : Type} [Field K] (x y : FieldSpec K) : x = y := by
  have hbot : ∀ P : PrimeSpectrum K, P.asIdeal = ⊥ := by
    intro P
    ext a
    simp only [Ideal.mem_bot]
    constructor
    · intro ha
      by_contra ha0
      have hone : (1 : K) ∈ P.asIdeal := by
        have hmul : a⁻¹ * a ∈ P.asIdeal := P.asIdeal.mul_mem_left a⁻¹ ha
        rwa [inv_mul_cancel₀ ha0] at hmul
      exact P.isPrime.ne_top ((Ideal.eq_top_iff_one P.asIdeal).mpr hone)
    · rintro rfl
      exact P.asIdeal.zero_mem
  exact PrimeSpectrum.ext ((hbot x).trans (hbot y).symm)

private lemma contractedCurve_fiber_eq {K : Type} [Field K]
    {V W : ProjectiveVariety K} {f : V.X ⟶ W.X}
    {C : Scheme} {c : C ⟶ FieldSpec K} {g : C ⟶ V.X}
    (hcurve : IsContractedCurve V W f c g) (z w : C) :
    f (g z) = f (g w) := by
  obtain ⟨p, _, hgf⟩ := hcurve.2.2.2.2.2
  have hcz : (g ≫ f) z = (c ≫ p) z := congr_arg (fun h : C ⟶ W.X => h z) hgf
  have hcw : (g ≫ f) w = (c ≫ p) w := congr_arg (fun h : C ⟶ W.X => h w) hgf
  simp only [Scheme.Hom.comp_apply] at hcz hcw
  rw [hcz, hcw, fieldSpec_eq (c z) (c w)]

private lemma not_isIso_of_contractedCurve {K : Type} [Field K]
    {V W : ProjectiveVariety K} {f : V.X ⟶ W.X}
    {C : Scheme} {c : C ⟶ FieldSpec K} {g : C ⟶ V.X}
    (hcurve : IsContractedCurve V W f c g) :
    ¬ IsIso f := by
  intro hiso
  obtain ⟨inv_f, hleft, _⟩ := hiso.out
  obtain ⟨x, y, hxy⟩ := hcurve.2.2.2.2.1
  have hfg : f (g x) = f (g y) := contractedCurve_fiber_eq hcurve x y
  have hinv := congr_arg (fun z : W.X => inv_f z) hfg
  have hx : inv_f (f (g x)) = g x := by
    have h := congr_arg (fun m : V.X ⟶ V.X => m (g x)) hleft
    simpa [Scheme.Hom.comp_apply] using h
  have hy : inv_f (f (g y)) = g y := by
    have h := congr_arg (fun m : V.X ⟶ V.X => m (g y)) hleft
    simpa [Scheme.Hom.comp_apply] using h
  rw [hx, hy] at hinv
  exact hxy hinv

private lemma injOn_preimage_of_isIso_morphismRestrict {X Y : Scheme}
    {f : X ⟶ Y} {U : Y.Opens} (hiso : IsIso (f ∣_ U))
    {u v : X} (hu : f u ∈ U) (hv : f v ∈ U) (hfuv : f u = f v) :
    u = v := by
  obtain ⟨inv_f, hleft, _⟩ := hiso.out
  let u' : (f ⁻¹ᵁ U : Scheme) := ⟨u, hu⟩
  let v' : (f ⁻¹ᵁ U : Scheme) := ⟨v, hv⟩
  have hu_val : U.ι ((f ∣_ U) u') = f u := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    rfl
  have hv_val : U.ι ((f ∣_ U) v') = f v := by
    rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    rfl
  have hres_eq : (f ∣_ U) u' = (f ∣_ U) v' := by
    apply Subtype.ext
    change U.ι ((f ∣_ U) u') = U.ι ((f ∣_ U) v')
    rw [hu_val, hv_val, hfuv]
  have hinv_eq : inv_f ((f ∣_ U) u') = inv_f ((f ∣_ U) v') :=
    congr_arg (fun z : (U : Scheme) => inv_f z) hres_eq
  have hu' : inv_f ((f ∣_ U) u') = u' := by
    have h := congr_arg (fun m : (f ⁻¹ᵁ U : Scheme) ⟶ (f ⁻¹ᵁ U : Scheme) => m u') hleft
    simpa [Scheme.Hom.comp_apply] using h
  have hv' : inv_f ((f ∣_ U) v') = v' := by
    have h := congr_arg (fun m : (f ⁻¹ᵁ U : Scheme) ⟶ (f ⁻¹ᵁ U : Scheme) => m v') hleft
    simpa [Scheme.Hom.comp_apply] using h
  rw [hu', hv'] at hinv_eq
  exact congr_arg Subtype.val hinv_eq

private lemma small_contractedCurve_codim_avoidance {K : Type} [Field K]
    {V W : ProjectiveVariety K} {f : V.X ⟶ W.X}
    {C : Scheme} {c : C ⟶ FieldSpec K} {g : C ⟶ V.X}
    (hsmall : IsSmallBirational f)
    (hcurve : IsContractedCurve V W f c g) :
    ¬ IsIso f ∧ ∀ z : C, coheight (g z) ≠ 1 ∧ coheight (f (g z)) ≠ 1 := by
  refine ⟨not_isIso_of_contractedCurve hcurve, fun z => ?_⟩
  obtain ⟨U, _, hiso, hU_W, hU_V⟩ := hsmall
  obtain ⟨x, y, hxy⟩ := hcurve.2.2.2.2.1
  have hnot_mem : f (g z) ∉ U := by
    intro hzU
    have hxU : f (g x) ∈ U := by rwa [contractedCurve_fiber_eq hcurve x z]
    have hyU : f (g y) ∈ U := by rwa [contractedCurve_fiber_eq hcurve y z]
    exact hxy (injOn_preimage_of_isIso_morphismRestrict hiso hxU hyU
      (contractedCurve_fiber_eq hcurve x y))
  exact ⟨fun h1 => hnot_mem (hU_V (g z) h1), fun h1 => hnot_mem (hU_W (f (g z)) h1)⟩

private lemma canonical_size_pos_of_isFlip {K : Type} [Field K] {d : ℕ}
    {A B : TerminalVariety K d} (hflip : IsFlip A B) :
    0 < @CartierData.size A.V.X A.V.integral A.canonical := by
  rcases hflip with ⟨W, f, _, _, _, _, _, _, _, hrelA, _, _, _⟩
  rcases hrelA.1 with ⟨_, _, _, _, _, _, _, hdeg, _⟩
  rcases hdeg with ⟨i₀, _, _⟩
  exact i₀.pos

def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (X : ℕ → TerminalVariety K 4),
    (∀ i : ℕ, IsFlip (X i) (X (i + 1))) →
    (∀ i : ℕ, 0 < @CartierData.size (X i).V.X (X i).V.integral (X i).canonical) →
    (∀ (i : ℕ) (W : ProjectiveVariety K) (f : (X i).V.X ⟶ W.X)
      (C : Scheme) (c : C ⟶ FieldSpec K) (g : C ⟶ (X i).V.X),
      IsSmallBirational f → IsContractedCurve (X i).V W f c g →
        ¬ IsIso f ∧ ∀ z : C, coheight (g z) ≠ 1 ∧ coheight (f (g z)) ≠ 1) →
    False

def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (d : ℕ), 5 ≤ d →
    ∀ X : ℕ → TerminalVariety K d,
      (∀ i : ℕ, IsFlip (X i) (X (i + 1))) →
      (∀ i : ℕ, 0 < @CartierData.size (X i).V.X (X i).V.integral (X i).canonical) →
      (∀ (i : ℕ) (W : ProjectiveVariety K) (f : (X i).V.X ⟶ W.X)
        (C : Scheme) (c : C ⟶ FieldSpec K) (g : C ⟶ (X i).V.X),
        IsSmallBirational f → IsContractedCurve (X i).V W f c g →
          ¬ IsIso f ∧ ∀ z : C, coheight (g z) ≠ 1 ∧ coheight (f (g z)) ≠ 1) →
      False

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3.main := by
  intro h1 h2 K _ _ _ d hd ⟨X, hflip⟩
  have hsize : ∀ i : ℕ, 0 < @CartierData.size (X i).V.X (X i).V.integral (X i).canonical :=
    fun i => canonical_size_pos_of_isFlip (hflip i)
  have hcodim : ∀ (i : ℕ) (W : ProjectiveVariety K) (f : (X i).V.X ⟶ W.X)
      (C : Scheme) (c : C ⟶ FieldSpec K) (g : C ⟶ (X i).V.X),
      IsSmallBirational f → IsContractedCurve (X i).V W f c g →
        ¬ IsIso f ∧ ∀ z : C, coheight (g z) ≠ 1 ∧ coheight (f (g z)) ≠ 1 :=
    fun _ _ _ _ _ _ hsmall hcurve => small_contractedCurve_codim_avoidance hsmall hcurve
  by_cases hd4 : d = 4
  · subst hd4
    exact h1 K X hflip hsize hcodim
  · have hd5 : 5 ≤ d := by omega
    exact h2 K d hd5 X hflip hsize hcodim

end OMA.R_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3_R1

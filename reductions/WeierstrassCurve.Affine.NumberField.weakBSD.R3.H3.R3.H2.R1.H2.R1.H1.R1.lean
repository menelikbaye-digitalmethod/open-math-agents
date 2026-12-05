import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1

/-!
Reduction `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R1.H1.R1`:
proves in-file that every abelian group has a unique maximal divisible subgroup `D`, handles the
infinite 3-torsion case (`Nat.card = 0`), and splits the remaining finite 3-torsion squareness into:
- `H1`: a pure finite abelian group theorem (an alternating nondegenerate pairing into `ℚ ⧸ ℤ`
  forces the 3-torsion to have square cardinality), and
- `H2`: the arithmetic input (for the maximal divisible subgroup `D` of `Ш(E/K)`, when the
  3-torsion of `Q = Ш(E/K) ⧸ D` is finite, its 3-primary subgroup `Q[3^∞]` is finite and admits
  a nondegenerate alternating bi-additive Cassels--Tate pairing into `ℚ ⧸ ℤ`).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H1_R1

private theorem exists_maxDivisible (A : Type*) [AddCommGroup A] :
    ∃ D : AddSubgroup A,
      (∀ n : ℕ, 0 < n → Function.Surjective (fun x : D => n • x)) ∧
      (∀ B : AddSubgroup A,
        (∀ n : ℕ, 0 < n → Function.Surjective (fun x : B => n • x)) → B ≤ D) := by
  let S : Set A :=
    {x : A | ∃ B : AddSubgroup A,
      (∀ n : ℕ, 0 < n → Function.Surjective (fun y : B => n • y)) ∧ x ∈ B}
  let D : AddSubgroup A := AddSubgroup.closure S
  have hmax : ∀ B : AddSubgroup A,
      (∀ n : ℕ, 0 < n → Function.Surjective (fun y : B => n • y)) → B ≤ D := by
    intro B hB x hx
    exact AddSubgroup.subset_closure ⟨B, hB, hx⟩
  refine ⟨D, ?_, hmax⟩
  intro n hn ⟨x, hx⟩
  suffices ∃ y : A, y ∈ D ∧ n • y = x by
    obtain ⟨y, hy, hny⟩ := this
    exact ⟨⟨y, hy⟩, Subtype.ext hny⟩
  refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hx
  · rintro z ⟨B, hB, hz⟩
    obtain ⟨⟨y, hy⟩, hny⟩ := hB n hn ⟨z, hz⟩
    exact ⟨y, hmax B hB hy, congrArg Subtype.val hny⟩
  · exact ⟨0, zero_mem D, nsmul_zero n⟩
  · rintro z1 z2 _ _ ⟨y1, hy1, h1⟩ ⟨y2, hy2, h2⟩
    exact ⟨y1 + y2, add_mem hy1 hy2, by rw [nsmul_add, h1, h2]⟩
  · rintro z _ ⟨y, hy, h⟩
    exact ⟨-y, neg_mem hy, by rw [smul_neg, h]⟩

/-- Any finite abelian group admitting a nondegenerate alternating bi-additive pairing into
`ℚ ⧸ ℤ` has 3-torsion of square cardinality. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Finite A]
    (e : A →+ A →+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))),
    (∀ x : A, e x x = 0) →
    (∀ x : A, (∀ y : A, e x y = 0) → x = 0) →
    IsSquare (Nat.card {x : A // (3 : ℕ) • x = 0})

/-- For every elliptic curve `E` over a number field `K` and its maximal divisible subgroup `D`
of `Ш(E/K)`, if the 3-torsion of the reduced quotient `Q = Ш(E/K) ⧸ D` is finite, then its
3-primary subgroup `Q[3^∞]` is finite and admits a nondegenerate alternating bi-additive
Cassels--Tate pairing into `ℚ ⧸ ℤ`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (D : AddSubgroup E.tateShafarevich),
    (∀ n : ℕ, 0 < n → Function.Surjective (fun x : D => n • x)) →
    (∀ B : AddSubgroup E.tateShafarevich,
      (∀ n : ℕ, 0 < n → Function.Surjective (fun x : B => n • x)) → B ≤ D) →
    Finite {x : E.tateShafarevich ⧸ D // (3 : ℕ) • x = 0} →
    ∃ (T : AddSubgroup (E.tateShafarevich ⧸ D)),
      (∀ x, x ∈ T ↔ ∃ k : ℕ, (3 ^ k : ℕ) • x = 0) ∧
      Finite T ∧
      ∃ e : T →+ T →+ (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)),
        (∀ x, e x x = 0) ∧ (∀ x, (∀ y, e x y = 0) → x = 0)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _
  obtain ⟨D, hdiv, hmax⟩ := exists_maxDivisible E.tateShafarevich
  refine ⟨D, hdiv, hmax, ?_⟩
  let Q := E.tateShafarevich ⧸ D
  by_cases hfin : Finite {x : Q // (3 : ℕ) • x = 0}
  · obtain ⟨T, hTmem, hTfin, e, halt, hnd⟩ := h2 K E D hdiv hmax hfin
    have hsq : IsSquare (Nat.card {x : T // (3 : ℕ) • x = 0}) :=
      @h1 T _ hTfin e halt hnd
    have heq : {x : T // (3 : ℕ) • x = 0} ≃ {x : Q // (3 : ℕ) • x = 0} :=
      { toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property⟩
        invFun := fun x =>
          ⟨⟨x.val, (hTmem x.val).mpr ⟨1, by simpa using x.property⟩⟩, Subtype.ext x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rwa [Nat.card_congr heq] at hsq
  · have hinf : Infinite {x : Q // (3 : ℕ) • x = 0} := not_finite_iff_infinite.mp hfin
    rw [@Nat.card_eq_zero_of_infinite _ hinf]
    exact ⟨0, rfl⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1_H1_R1

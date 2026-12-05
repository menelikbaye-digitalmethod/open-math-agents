import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2
import Mathlib

/-! Reduce the absence of a dyadic tower to curves admitting a rational
2-isogeny over degree-one or degree-three fields. The given curve acquires
nonzero 2-torsion by taking a root of its 2-division cubic. The degree bound
makes restriction injective on the initial class of any putative tower. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R2.H1
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1

open Polynomial WeierstrassCurve

private lemma point_of_root {L : Type} [Field L] [CharZero L] [DecidableEq L]
    (W : WeierstrassCurve.Affine L) [W.IsElliptic] (x : L)
    (hx : x^3 + (W.b₂ / 4)*x^2 + (W.b₄ / 2)*x + W.b₆ / 4 = 0) :
    ∃ P : W.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0 := by
  let y : L := -(W.a₁*x + W.a₃) / 2
  have he : W.Equation x y := by
    rw [W.equation_iff]
    dsimp [y]
    dsimp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hx
    linear_combination -hx
  have hn := W.equation_iff_nonsingular.mp he
  refine ⟨.some x y hn, Affine.Point.some_ne_zero hn, ?_⟩
  rw [two_nsmul]
  apply Affine.Point.add_self_of_Y_eq
  dsimp [Affine.negY, y]
  ring

set_option maxHeartbeats 1000000 in
lemma exists_odd_field_two_torsion (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra ℚ L) (_ : DecidableEq L),
      (Module.finrank ℚ L = 1 ∨ Module.finrank ℚ L = 3) ∧
      ∃ P : (E.baseChange L).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0 := by
  classical
  let p : ℚ[X] := X^3 + C (E.b₂ / 4)*X^2 + C (E.b₄ / 2)*X + C (E.b₆ / 4)
  have hd : p.natDegree = 3 := by
    dsimp [p]
    compute_degree!
  have hP {L : Type} [Field L] [CharZero L] [Algebra ℚ L] [DecidableEq L] (x : L) (hx : aeval x p = 0) :
      ∃ P : (E.baseChange L).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0 := by
    let W : WeierstrassCurve.Affine L := E.baseChange L
    have hw : W.IsElliptic := by
      change (E.map (algebraMap ℚ L)).IsElliptic
      infer_instance
    apply point_of_root W x
    change x^3 + ((E.map _).b₂ / 4)*x^2 + ((E.map _).b₄ / 2)*x + (E.map _).b₆ / 4 = 0
    rw [map_b₂, map_b₄, map_b₆]
    simpa [p, map_div₀] using hx
  by_cases hroot : ∃ x, IsRoot p x
  · obtain ⟨x,hx⟩ := hroot
    let _ : Algebra ℚ ℚ := Algebra.id ℚ
    refine ⟨ℚ, inferInstance, inferInstance, inferInstance, inferInstance,
      Or.inl (Module.finrank_self ℚ), ?_⟩
    exact hP x (show p.eval x = 0 from hx)
  · have hp : Irreducible p := irreducible_of_degree_le_three_of_not_isRoot (by simp [hd])
        (fun x hx ↦ hroot ⟨x,hx⟩)
    let _ : Fact (Irreducible p) := ⟨hp⟩
    let L := AdjoinRoot p
    have hL : Module.finrank ℚ L = 3 :=
      (AdjoinRoot.powerBasis hp.ne_zero).finrank.trans ((AdjoinRoot.powerBasis_dim _).trans hd)
    have hr := (AdjoinRoot.aeval_eq (f := p) p).trans (AdjoinRoot.mk_self (f := p))
    refine ⟨L, inferInstance, inferInstance, inferInstance, Classical.decEq L, Or.inr hL, ?_⟩
    exact hP (L := L) (AdjoinRoot.root p) hr

/-- The restriction map on the registered Tate-Shafarevich groups. Its
kernel is annihilated by the degree, as follows from restriction and
corestriction in continuous Galois cohomology after checking local functoriality. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : Type) [Field L] [NumberField L] [Algebra ℚ L],
    (Module.finrank ℚ L = 1 ∨ Module.finrank ℚ L = 3) →
    ∃ r : E.tateShafarevich →+ (E.baseChange L).tateShafarevich,
      ∀ x, r x = 0 → Module.finrank ℚ L • x = 0

/-- The residual no-tower claim for base changes of the specified rational
curves to fields of degree one or three with a rational 2-isogeny. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (L : Type) [Field L] [NumberField L] [Algebra ℚ L] [DecidableEq L],
    (Module.finrank ℚ L = 1 ∨ Module.finrank ℚ L = 3) → E.j ≠ 1728 →
    (∃ P : (E.baseChange L).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ¬ ∃ x : ℕ → (E.baseChange L).tateShafarevich, x 0 ≠ 0 ∧ (2 : ℕ) • x 0 = 0 ∧
      ∀ n, (2 : ℕ) • x (n+1) = x n

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2.H1 := by
  intro hres htarget E _ hj ⟨x, hx, htwo, hnext⟩
  obtain ⟨L, hfield, hnf, halg, hdec, hd, hP⟩ := exists_odd_field_two_torsion E
  obtain ⟨r, hr⟩ := hres E L hd
  apply htarget E L hd hj hP
  refine ⟨fun n ↦ r (x n), ?_, ?_, ?_⟩
  · intro h0
    apply hx
    have hk := hr (x 0) h0
    rcases hd with h | h
    · simpa only [h, one_nsmul] using hk
    · simpa only [h, show (3 : ℕ) = 2 + 1 by decide, add_nsmul, one_nsmul, htwo, zero_add] using hk
  · rw [← map_nsmul, htwo, map_zero]
  · intro n
    rw [← map_nsmul, hnext]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1

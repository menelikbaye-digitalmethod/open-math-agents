import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3

/-! Separate bounded Sha from the construction of small cocycle representatives. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2
-- Credit: @perturbedmuffin

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2

open CategoryTheory ContinuousCohomology TopRep

/-- A finite layer contains the whole two-primary Tate–Shafarevich group. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ e : ℕ, Finite {x : E.tateShafarevich // (2 ^ e : ℕ) • x = 0} ∧
      ∀ (x : E.tateShafarevich) (m : ℕ), (2 ^ m : ℕ) • x = 0 → (2 ^ e : ℕ) • x = 0

/-- Kummer normalization: a class killed by `2^e` has a representative with image
contained in the geometric `2^e` torsion, which has cardinality `2^(2*e)`. Only
the resulting finite image bound is needed. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (e : ℕ)
    (x : E.tateShafarevich), (2 ^ e : ℕ) • x = 0 →
    ∃ z : cocycles E.galoisRepresentation 1,
      π E.galoisRepresentation 1 z = x.val ∧
      let image := Set.range (((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1)
      image.Finite ∧ Nat.card image ≤ 2 ^ (2 * e)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3.H2 := by
  intro finite_primary normalize E _
  classical
  obtain ⟨e, finite_layer, bound⟩ := finite_primary E
  let Upper := {x : E.tateShafarevich // (2 ^ (2 * e + 1) : ℕ) • x = 0}
  let Bounded := {x : E.tateShafarevich // (2 ^ e : ℕ) • x = 0}
  let lower (x : Upper) : Bounded := ⟨x.val, bound x.val _ x.property⟩
  let : Finite Bounded := finite_layer
  let : Finite Upper := Finite.of_injective lower
    (fun _ _ h ↦ Subtype.ext (congrArg (fun y : Bounded ↦ y.val) h))
  let : Fintype Upper := Fintype.ofFinite Upper
  let : Nonempty Upper := ⟨⟨0, smul_zero _⟩⟩
  refine ⟨2 * e, (Finset.univ : Finset Upper), ?_, ?_⟩
  · rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    change Nat.card Upper < 2 * Nat.card Upper
    have hpositive : 0 < Nat.card Upper := Nat.card_pos
    omega
  · intro x _
    obtain ⟨z, hclass, hfinite, hcard⟩ := normalize E e x.val (bound x.val _ x.property)
    refine ⟨z, hclass, fun hdvd ↦ ?_⟩
    let value := ((homogeneousCochains E.galoisRepresentation).iCycles 1 z).1 1
    let : Finite (Set.range value) := Set.finite_coe_iff.mpr hfinite
    let : Nonempty (Set.range value) := ⟨⟨value 1, Set.mem_range_self 1⟩⟩
    have hpositive : 0 < Nat.card (Set.range value) := Nat.card_pos
    have hlarge := Nat.le_of_dvd hpositive hdvd
    have hstrict : (2 : ℕ) ^ (2 * e) < 2 ^ (2 * e + 1) :=
      Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    exact hstrict.not_ge (hlarge.trans hcard)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2

import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1

/-! Finiteness of the 2-primary subgroup from finite characters detecting its order-two classes. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H1
-- Credit: @Whamp

open scoped Classical

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R1

/-- The first layer is finite, as predicted by finite-level 2-descent. -/
def H1 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    (Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 3) →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      (∃ P : (E.baseChange K).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      {x : (E.baseChange K).tateShafarevich | (2 : ℕ) • x = 0}.Finite

/-- Each nonzero order-two class admits its own finite 2-power character. -/
def H2 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    (Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 3) →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      (∃ P : (E.baseChange K).Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
      ∀ x : (E.baseChange K).tateShafarevich, (2 : ℕ) • x = 0 → x ≠ 0 →
        ∃ k : ℕ, ∃ χ : (E.baseChange K).tateShafarevich →+ ZMod (2^k), χ x ≠ 0

/-- A finite family of characters detecting the elements of order two separates
the full 2-primary subgroup, even if there is no exponent bound in advance. -/
lemma finite_primary_of_characters {A : Type*} [AddCommGroup A]
    (finite_two : {x : A | (2 : ℕ) • x = 0}.Finite)
    (detect : ∀ x : A, (2 : ℕ) • x = 0 → x ≠ 0 →
      ∃ k : ℕ, ∃ χ : A →+ ZMod (2^k), χ x ≠ 0) :
    {x : A | ∃ n : ℕ, (2^n : ℕ) • x = 0}.Finite := by
  classical
  let T := {x : A // (2 : ℕ) • x = 0 ∧ x ≠ 0}
  have : Finite T := finite_two.subset (fun _ hx => hx.1 : {x : A | (2 : ℕ) • x = 0 ∧ x ≠ 0} ⊆ _)
  choose k χ detects using fun i : T => detect i.val i.property.1 i.property.2
  let eval : A →+ ∀ i : T, ZMod (2^(k i)) := AddMonoidHom.pi χ
  have faithful (n : ℕ) (x : A) (hx : (2^n : ℕ) • x = 0) (he : eval x = 0) : x = 0 := by
    induction n generalizing x with
    | zero => simpa using hx
    | succ n ih =>
      have h₂ : (2 : ℕ) • x = 0 := ih (2 • x)
        (by rwa [← mul_smul, ← pow_succ])
        (by rw [map_nsmul, he, smul_zero])
      by_contra hn
      let i : T := ⟨x,h₂,hn⟩
      exact detects i (congrFun he i)
  let S := AddCommGroup.primaryComponent A 2
  change Finite S
  apply Finite.of_injective (fun x : S => eval x.val)
  intro x y h
  change eval x.val = eval y.val at h
  obtain ⟨n,hn⟩ := (x-y : S).property
  apply Subtype.ext
  exact sub_eq_zero.mp (faithful n (x.val-y.val) hn (by rw [map_sub,h,sub_self]))

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1.H1 := by
  intro first characters K _ degree E _ point
  exact finite_primary_of_characters (first K degree E point) (characters K degree E point)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R1

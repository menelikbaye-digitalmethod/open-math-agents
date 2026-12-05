import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2
-- Credit: @PetrouilFan

/-!
# Bounded finite torsion layers force stabilization

The step counts the 2^n-torsion of the Tate-Shafarevich group of an elliptic curve
over the rationals. `H1` asks that the layer counts are bounded, and `H2` asks that
each layer is a finite type. Neither restates the step, and neither mentions an
answer. The glue discharges the step outright from both hypotheses: the layers form
an increasing chain (an injective inclusion of subtypes, using `pow_succ'` and
`Nat.card_le_card_of_injective`), every layer contains zero, and the imported
bounded-monotone lemma of the parent reduction forces stabilization. At a later
index the common value is nonzero and two consecutive layers agree.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2

/-- Open core: the 2^n-torsion layer counts are bounded. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ B, ∀ n, Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} ≤ B

/-- Open core: every 2^n-torsion layer is a finite type. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ),
    Finite {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.H2 := by
  intro hBound hFinite
  intro E hE
  let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
  change ∃ N, ∀ n, N ≤ n → s n ≠ 0 ∧ s (n + 1) = s n
  have hne : ∀ n, s n ≠ 0 := by
    intro n
    haveI : Finite {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} := hFinite E n
    haveI : Nonempty {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} := ⟨⟨0, by simp⟩⟩
    exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
  have hsucc : ∀ n, s n ≤ s (n + 1) := by
    intro n
    haveI : Finite {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0} := hFinite E (n + 1)
    let f : {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} →
        {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0} := fun x =>
      ⟨x.1, by
        rw [pow_succ']
        rw [mul_smul, x.2, smul_zero]⟩
    exact Nat.card_le_card_of_injective f (fun a b h =>
      Subtype.ext (congrArg (fun z : {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0} => z.1) h))
  have hmono : Monotone s := monotone_nat_of_le_succ hsucc
  obtain ⟨B, hBraw⟩ := hBound E
  have hB : ∀ n, s n ≤ B := by
    intro n
    exact hBraw n
  obtain ⟨N, hN⟩ := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1.eventually_const_of_monotone_of_le
    s hmono B hB
  refine ⟨N, fun n hn => ?_⟩
  constructor
  · exact hne n
  · have hn_eq := hN n hn
    have hn1_eq := hN (n + 1) (by omega)
    exact hn1_eq.trans hn_eq.symm

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2

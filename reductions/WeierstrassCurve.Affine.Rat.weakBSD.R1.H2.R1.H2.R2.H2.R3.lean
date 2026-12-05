import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2

/-! The Selmer and Mordell–Weil parity comparisons force the dyadic divisible
corank to be even. A single descent layer with at most one nonzero surviving
order-two class then rules out a positive corank. The depth can depend on the
curve. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3

open WeierstrassCurve

/-- Analytic continuation with finite central order of the same parity as the
Mordell–Weil rank. -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
  ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
    meromorphicOrderAt L 1 = a ∧ a % 2 = Module.finrank ℤ E.Point % 2

/-- The 2-primary Selmer parity comparison, with the Selmer corank expressed
using the Mordell–Weil rank and the persistent order-two classes. The arithmetic
parity theorem is Dokchitser–Dokchitser, Annals 172 (2010), Theorem 4.19. -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
  HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
  let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
    ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
  a % 2 = (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2

/-- At some finite depth, at most one nonzero order-two class still has a
division witness within the Tate–Shafarevich group. -/
def H3 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic],
  ∃ n : ℕ, ∀ x y : E.tateShafarevich, x ≠ 0 → y ≠ 0 →
    (2 : ℕ) • x = 0 → (2 : ℕ) • y = 0 →
    (∃ u : E.tateShafarevich, (2 ^ n : ℕ) • u = x) →
    (∃ v : E.tateShafarevich, (2 ^ n : ℕ) • v = y) → x = y

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2.H2 := by
  intro mwParity selmerParity bound E hE
  obtain ⟨L, a, hL, ha, hmw⟩ := mwParity E
  obtain ⟨n, hbound⟩ := bound E
  rintro ⟨x, hx, hx₂, hxdiv⟩
  let V := {z : E.tateShafarevich // (2 : ℕ) • z = 0 ∧
    ∀ j : ℕ, ∃ u : E.tateShafarevich, (2 ^ j : ℕ) • u = z}
  let zeroClass : V := ⟨0, nsmul_zero _, fun _ => ⟨0, nsmul_zero _⟩⟩
  let xClass : V := ⟨x, hx₂, hxdiv⟩
  let classify : Bool → V := fun b => if b then xClass else zeroClass
  have hclassify : Function.Bijective classify := by
    constructor
    · intro b c hbc
      cases b <;> cases c
      · rfl
      · exfalso
        exact hx (congrArg Subtype.val hbc).symm
      · exfalso
        exact hx (congrArg Subtype.val hbc)
      · rfl
    · intro z
      by_cases hz : z.val = 0
      · exact ⟨false, Subtype.ext hz.symm⟩
      · exact ⟨true, Subtype.ext (hbound x z.val hx hz hx₂ z.property.1
          (hxdiv n) (z.property.2 n))⟩
  have hcard : Nat.card V = 2 := by
    simpa using (Nat.card_congr (Equiv.ofBijective classify hclassify)).symm
  have hsel := selmerParity E L a hL ha
  change a % 2 = (Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)) % 2 at hsel
  rw [hcard, show Nat.log 2 2 = 1 by decide] at hsel
  omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R2_H2_R3

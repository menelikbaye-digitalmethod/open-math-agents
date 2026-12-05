import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R2.H1
-- Credit: @scott-cmd11

/-!
Reduces the uniform bound on `Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}` to three
distinct arithmetic inputs:
1. `H1`: existence of a meromorphic continuation `L` of the Hasse–Weil L-function of `E / ℚ`.
2. `H2`: Gross–Zagier–Kolyvagin finiteness of `E.tateShafarevich` when `meromorphicOrderAt L 1 ∈ {0, 1}`.
3. `H3`: finiteness of the 2-primary torsion subgroup `{x : E.tateShafarevich // ∃ k : ℕ, 2 ^ k • x = 0}`
   when `meromorphicOrderAt L 1 ∉ {0, 1}`.

The bridge lemma `exists_bound_of_finite_two_primary` shows unconditionally that finiteness of the
2-primary torsion subgroup of any `AddCommGroup` yields a uniform upper bound on all `2 ^ n`-torsion
layer cardinalities.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1

private theorem exists_bound_of_finite_two_primary {A : Type*} [AddCommGroup A]
    (hfin : Finite {x : A // ∃ k : ℕ, 2 ^ k • x = 0}) :
    ∃ B, ∀ n, Nat.card {x : A // (2 ^ n : ℕ) • x = 0} ≤ B := by
  let T2 := {x : A // ∃ k : ℕ, 2 ^ k • x = 0}
  have : Finite T2 := hfin
  refine ⟨Nat.card T2, fun n => ?_⟩
  let ι : {x : A // (2 ^ n : ℕ) • x = 0} → T2 := fun x => ⟨x.1, ⟨n, x.2⟩⟩
  have hι : Function.Injective ι := fun _ _ h => Subtype.ext (congrArg (fun z : T2 => z.1) h)
  exact Nat.card_le_card_of_injective ι hι

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1) →
    Finite E.tateShafarevich

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ 0 →
    meromorphicOrderAt L 1 ≠ 1 →
    Finite {x : E.tateShafarevich // ∃ k : ℕ, 2 ^ k • x = 0}

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2.H1 := by
  intro h1 h2 h3 E hE
  obtain ⟨L, hL⟩ := h1 E
  by_cases hlow : meromorphicOrderAt L 1 = 0 ∨ meromorphicOrderAt L 1 = 1
  · have : Finite E.tateShafarevich := h2 E L hL hlow
    exact exists_bound_of_finite_two_primary Subtype.finite
  · push_neg at hlow
    exact exists_bound_of_finite_two_primary (h3 E L hL hlow.1 hlow.2)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R2_H1_R1

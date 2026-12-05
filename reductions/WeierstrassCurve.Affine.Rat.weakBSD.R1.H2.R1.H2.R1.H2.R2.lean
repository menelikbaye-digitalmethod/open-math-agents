import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2
-- Credit: @scott-cmd11

/-!
Reduces the layer-cardinality non-divisibility statement on `E.tateShafarevich` outside
analytic orders `0` and `1` to two clean arithmetic inputs:
1. `H1`: every elliptic curve `E / ℚ` admits a meromorphic continuation `L` of its Hasse–Weil
   L-function (eliminating the negated-existence case).
2. `H2`: whenever `L` is a meromorphic continuation with `meromorphicOrderAt L 1 ∉ {0, 1}`,
   the 2-primary torsion subgroup `{a : E.tateShafarevich // ∃ k : ℕ, 2 ^ k • a = 0}` is finite.

The bridge lemma `exists_not_pow_dvd_card_of_finite_two_primary` proves unconditionally that
finiteness of the 2-primary torsion subgroup of any additive commutative group yields a level `n`
where `2 ^ n` does not divide `Nat.card {a // 2 ^ n • a = 0}`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2

private theorem exists_not_pow_dvd_card_of_finite_two_primary {A : Type*} [AddCommGroup A]
    (hfin : Finite {a : A // ∃ k : ℕ, 2 ^ k • a = 0}) :
    ∃ n : ℕ, ¬ 2 ^ n ∣ Nat.card {a : A // 2 ^ n • a = 0} := by
  let T2 := {a : A // ∃ k : ℕ, 2 ^ k • a = 0}
  have : Finite T2 := hfin
  let n := Nat.card T2
  let S := {a : A // 2 ^ n • a = 0}
  let ι : S → T2 := fun x => ⟨x.1, ⟨n, x.2⟩⟩
  have hι : Function.Injective ι := fun _ _ h => Subtype.ext (congrArg (fun z : T2 => z.1) h)
  have : Finite S := Finite.of_injective ι hι
  have : Nonempty S := ⟨⟨0, smul_zero _⟩⟩
  have hpos : 0 < Nat.card S := Nat.card_pos
  have hle : Nat.card S ≤ n := Nat.card_le_card_of_injective ι hι
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  refine ⟨n, fun hd => ?_⟩
  exact hlt.not_ge ((Nat.le_of_dvd hpos hd).trans hle)

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ 0 →
    meromorphicOrderAt L 1 ≠ 1 →
    Finite {a : E.tateShafarevich // ∃ k : ℕ, 2 ^ k • a = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 E hE hno
  obtain ⟨L, hL⟩ := h1 E
  have hne0 : meromorphicOrderAt L 1 ≠ 0 := fun h0 => hno ⟨L, hL, Or.inl h0⟩
  have hne1 : meromorphicOrderAt L 1 ≠ 1 := fun h1' => hno ⟨L, hL, Or.inr h1'⟩
  exact exists_not_pow_dvd_card_of_finite_two_primary (h2 E L hL hne0 hne1)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2

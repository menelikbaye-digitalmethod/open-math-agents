import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2

/-!
# 2-Descent exact-sequence finiteness reduction for `E(ℚ) / 2E(ℚ)` and `Ш(E)[2]`

Factors the first-level 2-descent finiteness step `weakBSD.R1.H3.R5.H2` through the classical
2-descent short exact sequence `0 → E(ℚ)/2E(ℚ) → Sel⁽²⁾(E/ℚ) → Ш(E)[2] → 0`:

- `H1`: Any exponent-2 abelian group `S` that is finitely generated is finite, so any group `A`
  injecting into `S` and any group `B` receiving a surjection from `S` are both finite.
- `H2`: For every elliptic curve `E/ℚ`, there exists a finitely generated exponent-2 abelian
  group `S` (the 2-Selmer group) fitting between an injection from `E(ℚ)/2E(ℚ)` and a surjection
  onto `Ш(E)[2]`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H2_R1

/-- If `A ↪ S ↠ B` for a finitely generated exponent-2 abelian group `S`, then `A` and `B` are
both finite. -/
def H1 : Prop :=
  ∀ (A B S : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup S]
    (ι : A →+ S) (π : S →+ B),
    Function.Injective ι → Function.Surjective π →
    (∀ x : S, (2 : ℕ) • x = 0) →
    (∃ G : Finset S, AddSubgroup.closure (G : Set S) = ⊤) →
    Finite A ∧ Finite B

/-- Every elliptic curve `E/ℚ` admits a finitely generated exponent-2 2-Selmer group `S` with an
injection `E(ℚ)/2E(ℚ) ↪ S` and a surjection `S ↠ Ш(E)[2]`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (S : Type) (_ : AddCommGroup S)
      (ι : (E.Point ⧸ (nsmulAddMonoidHom 2 : E.Point →+ E.Point).range) →+ S)
      (π : S →+ (nsmulAddMonoidHom 2 : E.tateShafarevich →+ E.tateShafarevich).ker),
      Function.Injective ι ∧ Function.Surjective π ∧
      (∀ x : S, (2 : ℕ) • x = 0) ∧
      ∃ G : Finset S, AddSubgroup.closure (G : Set S) = ⊤

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5.H2 := by
  intro hfin hsel E _
  obtain ⟨S, _, ι, π, hι, hπ, h2, hG⟩ := hsel E
  obtain ⟨hA, hB⟩ := hfin _ _ S ι π hι hπ h2 hG
  exact ⟨hA, @Finite.of_equiv _ _ hB (Equiv.subtypeEquivRight fun _ => Iff.rfl)⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H2_R1

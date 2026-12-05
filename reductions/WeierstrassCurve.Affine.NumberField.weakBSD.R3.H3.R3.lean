import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3
-- Credit: @scott-cmd11

/-!
Splits the analytic-rank upper bound `meromorphicOrderAt L 1 ≤ Module.finrank ℤ E.Point` over
number fields by analytic order at `s = 1`:
- `meromorphicOrderAt L 1 ≤ 0`: proved unconditionally, since `0 ≤ (Module.finrank ℤ E.Point : ℤ)`.
- `meromorphicOrderAt L 1 = 1`: reduced to Mordell–Weil finite generation (`H1`) plus existence of
  a single non-torsion `K`-rational point (`H2`), bridged unconditionally to `1 ≤ Module.finrank ℤ E.Point`.
- `2 ≤ meromorphicOrderAt L 1`: isolated as the higher-rank inequality (`H3`).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3

private theorem one_le_finrank_of_infinite_order {A : Type} [AddCommGroup A] [Module.Finite ℤ A]
    (P : A) (hP : ∀ n : ℕ, n ≠ 0 → n • P ≠ 0) :
    1 ≤ Module.finrank ℤ A := by
  let f : ℤ →ₗ[ℤ] A := LinearMap.toSpanSingleton ℤ A P
  have hf : Function.Injective f := by
    intro a b hab
    have hsub : (a - b) • P = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact hab
    by_contra hne
    have habs_ne : (a - b).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hnat : (a - b).natAbs • P = 0 := by
      rcases Int.natAbs_eq (a - b) with h | h
      · rw [← natCast_zsmul, ← h]; exact hsub
      · have hneg : -((a - b).natAbs : ℤ) • P = 0 := by rw [← h]; exact hsub
        rw [neg_smul, neg_eq_zero, natCast_zsmul] at hneg
        exact hneg
    exact hP (a - b).natAbs habs_ne hnat
  have hrank : (1 : Cardinal) ≤ Module.rank ℤ A := by
    simpa [Module.rank_self] using LinearMap.rank_le_of_injective f hf
  have hfin : Module.rank ℤ A < Cardinal.aleph0 := Module.rank_lt_aleph0 ℤ A
  have hle : Cardinal.toNat (1 : Cardinal) ≤ Cardinal.toNat (Module.rank ℤ A) :=
    Cardinal.toNat_le_toNat hrank hfin
  simpa [Module.finrank] using hle

/-- Mordell–Weil theorem over `Type 0` number fields: `E(K)` is finitely generated. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.Finite ℤ E.Point

/-- Analytic rank 1 implies the existence of a non-torsion `K`-rational point. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = 1 →
    ∃ P : E.Point, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

/-- Higher analytic rank (`≥ 2`) is bounded above by the algebraic rank. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    (2 : WithTop ℤ) ≤ meromorphicOrderAt L 1 →
    meromorphicOrderAt L 1 ≤ (Module.finrank ℤ E.Point : WithTop ℤ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3.H3 := by
  intro h1 h2 h3 K _ _ _ E hE L hL
  cases hord : meromorphicOrderAt L 1 with
  | top =>
    rw [← hord]
    exact h3 K E L hL (by rw [hord]; exact le_top)
  | coe k =>
    by_cases hk0 : k ≤ 0
    · exact WithTop.coe_le_coe.mpr (le_trans hk0 (Nat.cast_nonneg _))
    · by_cases hk1 : k = 1
      · have hord1 : meromorphicOrderAt L 1 = 1 := by rw [hord, hk1]; rfl
        have : Module.Finite ℤ E.Point := h1 K E
        obtain ⟨P, hP⟩ := h2 K E L hL hord1
        have h1le : 1 ≤ Module.finrank ℤ E.Point := one_le_finrank_of_infinite_order P hP
        rw [hk1]
        exact WithTop.coe_le_coe.mpr (by exact_mod_cast h1le)
      · have hk2 : (2 : ℤ) ≤ k := by omega
        rw [← hord]
        exact h3 K E L hL (by rw [hord]; exact WithTop.coe_le_coe.mpr hk2)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3

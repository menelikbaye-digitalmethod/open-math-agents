import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1
import Mathlib

/-!
# Weil's Descent Theorem for Mordell-Weil over Number Fields

Reduces `WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H3.R1.H1` (Mordell-Weil
finite generation `Module.Finite ℤ E.Point` over every number field `K`) to the two
classical pillars of Weil's infinite descent (Silverman, Ch. VIII, Prop. 3.1):

- `H1` (Weak Mordell-Weil): `E(K) / 2 E(K)` is finite.
- `H2` (Height descent axioms): `E(K)` admits a nonnegative height `h : E.Point → ℝ`
  satisfying the Northcott finiteness property, the duplication lower bound
  `4 * h P - C₁ ≤ h (2 • P)`, and translation upper bounds `h (P - Q) ≤ 2 * h P + C₂`.

In `main`, we pick finite coset representatives `Q_i` of `E(K) / 2 E(K)`, set
`B = (C₁ + C₂) / 2 + 1`, and prove by strong induction on `Nat.floor (2 * h P)` that the
finite set `{P | h P ≤ B} ∪ {Q_i}` generates `E(K)` as a `ℤ`-module.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H1_R1

/-- Weak Mordell-Weil theorem: `E(K) / 2 E(K)` is finite for every elliptic curve `E`
over a number field `K`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Finite (E.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range)

/-- Height function on `E(K)` satisfying nonnegativity, Northcott finiteness,
duplication lower bound, and translation upper bounds. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ h : E.Point → ℝ,
      (∀ P : E.Point, 0 ≤ h P) ∧
      (∀ B : ℝ, Set.Finite {P : E.Point | h P ≤ B}) ∧
      (∃ C₁ : ℝ, ∀ P : E.Point, 4 * h P - C₁ ≤ h ((2 : ℕ) • P)) ∧
      (∀ Q : E.Point, ∃ C₂ : ℝ, ∀ P : E.Point, h (P - Q) ≤ 2 * h P + C₂)

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1.H1 := by
  classical
  intro h1 h2 K _ _ _ E hE
  have hfin_quot : Finite (E.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range) :=
    h1 K E
  let : Fintype (E.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range) :=
    Fintype.ofFinite _
  obtain ⟨h, hnonneg, hnorth, ⟨C₁, hdup⟩, htrans⟩ := h2 K E
  let rep : (E.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range) → E.Point :=
    fun q ↦ Quotient.out q
  have hrep_mem : ∀ P : E.Point,
      ∃ q : E.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range,
        ∃ R : E.Point, P - rep q = (2 : ℕ) • R := by
    intro P
    let q : E.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range :=
      QuotientAddGroup.mk P
    have heq : (QuotientAddGroup.mk (rep q) :
        E.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range) = q :=
      Quotient.out_eq q
    have hdiff : P - rep q ∈ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range := by
      have h0 : (QuotientAddGroup.mk (P - rep q) :
          E.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range) = 0 := by
        change (QuotientAddGroup.mk' _ (P - rep q)) = 0
        rw [map_sub]
        change q - QuotientAddGroup.mk (rep q) = 0
        rw [heq, sub_self]
      exact (QuotientAddGroup.eq_zero_iff _).mp h0
    obtain ⟨R, hR⟩ := hdiff
    exact ⟨q, R, hR.symm⟩
  let C₂fun : (E.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range) → ℝ :=
    fun q ↦ max 0 (Classical.choose (htrans (rep q)))
  let C₂ : ℝ := Finset.univ.sup' ⟨QuotientAddGroup.mk 0, Finset.mem_univ _⟩ C₂fun
  have hC₂_bound : ∀ q P, h (P - rep q) ≤ 2 * h P + C₂ := by
    intro q P
    have hq := Classical.choose_spec (htrans (rep q)) P
    have hle1 : Classical.choose (htrans (rep q)) ≤ C₂fun q := le_max_right _ _
    have hle2 : C₂fun q ≤ C₂ := Finset.le_sup' C₂fun (Finset.mem_univ q)
    linarith
  let B : ℝ := (C₁ + C₂) / 2 + 1
  let S_ball : Finset E.Point := (hnorth B).toFinset
  let S_rep : Finset E.Point := Finset.univ.image rep
  let S : Finset E.Point := S_ball ∪ S_rep
  have hspan_top : Submodule.span ℤ (S : Set E.Point) = ⊤ := by
    rw [eq_top_iff]
    intro P _
    suffices ∀ m : ℕ, ∀ P : E.Point, Nat.floor (2 * h P) ≤ m →
        P ∈ Submodule.span ℤ (S : Set E.Point) from this (Nat.floor (2 * h P)) P le_rfl
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro P hm
      by_cases hPB : h P ≤ B
      · refine Submodule.subset_span ?_
        simp only [Finset.mem_coe, S, Finset.mem_union, S_ball, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq]
        exact Or.inl hPB
      · push Not at hPB
        obtain ⟨q, R, hPR⟩ := hrep_mem P
        have h1R : 4 * h R - C₁ ≤ h ((2 : ℕ) • R) := hdup R
        have h2R : h (P - rep q) ≤ 2 * h P + C₂ := hC₂_bound q P
        rw [hPR] at h2R
        have hlt : 2 * h R + 1 < 2 * h P := by
          dsimp only [B] at hPB
          linarith
        have hfloor_lt : Nat.floor (2 * h R) < Nat.floor (2 * h P) := by
          have h0 : 0 ≤ 2 * h R := by linarith [hnonneg R]
          have hstep : Nat.floor (2 * h R) + 1 = Nat.floor (2 * h R + 1) := by
            rw [Nat.floor_add_one h0]
          have hle : Nat.floor (2 * h R + 1) ≤ Nat.floor (2 * h P) :=
            Nat.floor_mono (le_of_lt hlt)
          omega
        have hR_mem : R ∈ Submodule.span ℤ (S : Set E.Point) :=
          ih (Nat.floor (2 * h R)) (lt_of_lt_of_le hfloor_lt hm) R le_rfl
        have hq_mem : rep q ∈ Submodule.span ℤ (S : Set E.Point) := by
          refine Submodule.subset_span ?_
          simp only [Finset.mem_coe, S, Finset.mem_union, S_rep, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨q, rfl⟩
        have hP_eq : P = rep q + (2 : ℤ) • R := by
          have h2eq : (2 : ℕ) • R = (2 : ℤ) • R := (natCast_zsmul R 2).symm
          rw [← h2eq, ← hPR]
          abel
        rw [hP_eq]
        exact Submodule.add_mem _ hq_mem (Submodule.smul_mem _ (2 : ℤ) hR_mem)
  rw [Module.finite_def]
  exact ⟨S, hspan_top⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H3_R1_H1_R1

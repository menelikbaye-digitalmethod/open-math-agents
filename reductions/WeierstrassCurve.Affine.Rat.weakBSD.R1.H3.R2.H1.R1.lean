import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H1.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H1
-- Credit: @meat-daemon-404

/-!
# Mordell-Weil Descent Theorem (Silverman VIII.3.1)

Reduces the Mordell-Weil theorem (`Module.Finite ℤ E.Point` for every elliptic curve
`E` over `ℚ`) to its two classical independent components:

1. `H1` (Weak Mordell-Weil): `E(ℚ) / 2 E(ℚ)` is finite.
2. `H2` (Height machine): `E(ℚ)` admits a non-negative height function `h : E.Point → ℝ`
   with finite sublevel sets `{P | h P ≤ B}`, satisfying the translation bound
   `h (P + Q) ≤ 2 * h P + C₁(Q)` and the doubling lower bound `4 * h P - C₂ ≤ h (2 • P)`.

In `main` we prove unconditionally that `H1` and `H2` imply `Module.Finite ℤ E.Point`
by strong induction on `⌊4 * h P⌋₊`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H1_R1

/-- Weak Mordell-Weil theorem: `E(ℚ) / 2 E(ℚ)` is finite for every elliptic curve over `ℚ`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range)

/-- Existence of a height function on `E(ℚ)` satisfying the descent axioms of Silverman VIII.3.1. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ h : E.Point → ℝ,
      (∀ P : E.Point, 0 ≤ h P) ∧
      (∀ B : ℝ, {P : E.Point | h P ≤ B}.Finite) ∧
      (∀ Q : E.Point, ∃ C₁ : ℝ, ∀ P : E.Point, h (P + Q) ≤ 2 * h P + C₁) ∧
      (∃ C₂ : ℝ, ∀ P : E.Point, 4 * h P - C₂ ≤ h ((2 : ℕ) • P))

theorem descent_finite {A : Type*} [AddCommGroup A]
    (hweak : Finite (A ⧸ (nsmulAddMonoidHom (α := A) 2).range))
    (h : A → ℝ)
    (h_nonneg : ∀ P : A, 0 ≤ h P)
    (h_fin : ∀ B : ℝ, {P : A | h P ≤ B}.Finite)
    (h_add : ∀ Q : A, ∃ C₁ : ℝ, ∀ P : A, h (P + Q) ≤ 2 * h P + C₁)
    (h_dbl : ∃ C₂ : ℝ, ∀ P : A, 4 * h P - C₂ ≤ h ((2 : ℕ) • P)) :
    Module.Finite ℤ A := by
  classical
  let K : AddSubgroup A := (nsmulAddMonoidHom (α := A) 2).range
  let : Fintype (A ⧸ K) := Fintype.ofFinite (A ⧸ K)
  let rep : A ⧸ K → A := fun q => Quotient.out q
  let Qset : Finset A := Finset.univ.image rep
  have hrep : ∀ P : A, ∃ Q ∈ Qset, ∃ R : A, P - Q = (2 : ℕ) • R := by
    intro P
    let q : A ⧸ K := QuotientAddGroup.mk P
    refine ⟨rep q, Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩, ?_⟩
    have hmk : (QuotientAddGroup.mk (rep q) : A ⧸ K) = q := Quotient.out_eq q
    have hmem : -rep q + P ∈ K := (QuotientAddGroup.eq).mp hmk
    obtain ⟨R, hR⟩ := hmem
    refine ⟨R, ?_⟩
    have : P - rep q = -rep q + P := by abel
    rw [this, ← hR]
    rfl
  choose C₁ hC₁ using fun Q : A => h_add (-Q)
  let C₁_max : ℝ := ∑ Q ∈ Qset, max 0 (C₁ Q)
  have hC₁_le : ∀ Q ∈ Qset, ∀ P : A, h (P - Q) ≤ 2 * h P + C₁_max := by
    intro Q hQ P
    have h1 : h (P - Q) ≤ 2 * h P + C₁ Q := by
      simpa only [sub_eq_add_neg] using hC₁ Q P
    have h2 : C₁ Q ≤ C₁_max :=
      (le_max_right 0 (C₁ Q)).trans
        (Finset.single_le_sum (f := fun Q => max 0 (C₁ Q))
          (fun _ _ => le_max_left 0 _) hQ)
    linarith
  obtain ⟨C₂, hC₂⟩ := h_dbl
  let B : ℝ := max 0 (C₁_max + C₂) + 1
  let S : Finset A := Qset ∪ (h_fin B).toFinset
  have hspan : Submodule.span ℤ (S : Set A) = ⊤ := by
    rw [eq_top_iff]
    intro P _
    suffices ∀ n : ℕ, ∀ P : A, ⌊4 * h P⌋₊ ≤ n → P ∈ Submodule.span ℤ (S : Set A) from
      this ⌊4 * h P⌋₊ P le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hPn
      by_cases hPB : h P ≤ B
      · refine Submodule.subset_span ?_
        rw [Finset.mem_coe, Finset.mem_union]
        exact Or.inr ((Set.Finite.mem_toFinset (h_fin B)).mpr hPB)
      · push Not at hPB
        obtain ⟨Q, hQ, R, hPR⟩ := hrep P
        have hstep1 : 4 * h R - C₂ ≤ h (P - Q) := by
          rw [hPR]; exact hC₂ R
        have hstep2 : h (P - Q) ≤ 2 * h P + C₁_max := hC₁_le Q hQ P
        have hdrop : 4 * h R + 1 ≤ 4 * h P := by
          have hBge : C₁_max + C₂ + 1 ≤ B := by
            dsimp only [B]; linarith [le_max_right 0 (C₁_max + C₂)]
          have hBpos : 0 ≤ B := by
            dsimp only [B]; linarith [le_max_left 0 (C₁_max + C₂)]
          linarith
        have hfl_lt : ⌊4 * h R⌋₊ < ⌊4 * h P⌋₊ := by
          have h1 : ⌊4 * h R⌋₊ + 1 = ⌊4 * h R + 1⌋₊ :=
            (Nat.floor_add_one (by linarith [h_nonneg R])).symm
          have h2 : ⌊4 * h R + 1⌋₊ ≤ ⌊4 * h P⌋₊ := Nat.floor_mono hdrop
          omega
        have hRmem : R ∈ Submodule.span ℤ (S : Set A) :=
          ih ⌊4 * h R⌋₊ (lt_of_lt_of_le hfl_lt hPn) R le_rfl
        have hQmem : Q ∈ Submodule.span ℤ (S : Set A) := by
          refine Submodule.subset_span ?_
          rw [Finset.mem_coe, Finset.mem_union]
          exact Or.inl hQ
        have hPeq : P = Q + (2 : ℤ) • R := by
          have h1 : P = Q + (2 : ℕ) • R := eq_add_of_sub_eq' hPR
          simpa [two_smul] using h1
        rw [hPeq]
        exact Submodule.add_mem _ hQmem (Submodule.smul_mem _ (2 : ℤ) hRmem)
  exact Module.Finite.of_fg_top ⟨S, hspan⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2.H1 := by
  intro hweak hheight E hE
  obtain ⟨h, h_nonneg, h_fin, h_add, h_dbl⟩ := @hheight E hE
  exact descent_finite (@hweak E hE) h h_nonneg h_fin h_add h_dbl

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H1_R1

import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1

/-! Separating the two known theorems (modularity, finiteness of the finite-level
descent groups) from the single open growth bound. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @jwiedeman

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-- Analytic input (a known theorem: modularity of elliptic curves over `ℚ`
together with non-vanishing of the `L`-function as a function): the Hasse–Weil
`L`-function has a continuation whose order at `s = 1` is a natural number. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a

/-- Arithmetic finiteness (known theorems: weak Mordell–Weil and finiteness of
the `m`-torsion of the Tate–Shafarevich group, i.e. finiteness of Selmer
groups): at every `2`-power level both counts are positive. No `L`-function
is involved. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (n : ℕ),
    0 < Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) ∧
    0 < Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0}

/-- The open core: for a continuation of order `a ≥ 2` at `s = 1`, the
finite-level descent count is `O(2^(a n))` along unboundedly many levels.
Positivity is no longer part of this statement. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a → 2 ≤ a →
    ∃ C : ℕ, ∀ B : ℕ, ∃ n ≥ B,
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2^n) : E.Point →+ E.Point).range) *
        Nat.card {x : E.tateShafarevich // (2^n : ℕ) • x = 0} ≤ C * 2^(a*n)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro hmod hfin hgrow E _ hhigh
  obtain ⟨L, a, hL, ha⟩ := hmod E
  have htwo : 2 ≤ a := by
    by_contra! hlt
    have h : a = 0 ∨ a = 1 := by omega
    rcases h with h | h
    · exact hhigh ⟨L, hL, Or.inl (by simpa [h] using ha)⟩
    · exact hhigh ⟨L, hL, Or.inr (by simpa [h] using ha)⟩
  obtain ⟨C, hC⟩ := hgrow E L a hL ha htwo
  refine ⟨L, a, C, hL, ha, fun B => ?_⟩
  obtain ⟨n, hn, hle⟩ := hC B
  exact ⟨n, hn, Nat.mul_pos (hfin E n).1 (hfin E n).2, hle⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R1_H1_R1

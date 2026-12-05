import Mathlib

/-!
# Cuspidality from Fourier–Jacobi coefficients

Soumya Das, "Fourier coefficients and cuspidality of modular forms: a new
approach", Conjecture 1.3, https://arxiv.org/abs/2407.15222.

We use `s = n - r` and `r`, both positive. The weight is written as `k / 2`
for a natural number `k`, as in Section 2. Rational Fourier frequencies absorb
the cusp width. At infinity the width is the level `N`, so an index `M` occurs
at the frequency `M / N`. The coefficient at `M` is cuspidal when the Fourier
expansions of its Jacobi slash transforms are supported on positive-definite
full indices. These transforms are obtained by embedding the lower-genus
symplectic group and taking the same bottom-right block of the resulting
Fourier expansion, as in Lemma 4.1 and (4.2)–(4.3).
-/

namespace OMA.S_arxiv_2407_15222

open Matrix
open scoped Matrix.Norms.Elementwise

abbrev Square (ι R : Type*) := Matrix ι ι R
abbrev SpMatrix (ι R : Type*) := Square (ι ⊕ ι) R

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def siegelSet : Set (Square ι ℂ) :=
  {Z | Z.IsSymm ∧ (Z.map Complex.im).PosDef}

def integralSymplectic (N : ℕ) (Γ : Subgroup (symplecticGroup ι ℤ)) : Prop :=
  ∀ g : symplecticGroup ι ℤ,
    (∀ i j, (N : ℤ) ∣ ((g : SpMatrix ι ℤ) - 1) i j) → g ∈ Γ

noncomputable def denominator (g : SpMatrix ι ℚ) (Z : Square ι ℂ) : Square ι ℂ :=
  g.toBlocks₂₁.map Rat.cast * Z + g.toBlocks₂₂.map Rat.cast

noncomputable def mobius (g : SpMatrix ι ℚ) (Z : Square ι ℂ) : Square ι ℂ :=
  (g.toBlocks₁₁.map Rat.cast * Z + g.toBlocks₁₂.map Rat.cast) * (denominator g Z)⁻¹

noncomputable def factor (k : ℕ) (j : SpMatrix ι ℚ → Square ι ℂ → ℂ)
    (g : SpMatrix ι ℚ) (Z : Square ι ℂ) : ℂ :=
  (denominator g Z).det ^ (k / 2) * if k % 2 = 0 then 1 else j g Z

def HalfIntegral (T : Square ι ℚ) : Prop :=
  T.PosSemidef ∧ (∀ a, ∃ x : ℤ, T a a = x) ∧
    ∀ a b, ∃ x : ℤ, 2 * T a b = x

noncomputable def exponential (T : Square ι ℚ) (Z : Square ι ℂ) : ℂ :=
  Complex.exp ((2 : ℂ) * Real.pi * Complex.I * (T.map Rat.cast * Z).trace)

/-- Slash factors for integral weight and their metaplectic lifts for odd `k`.
The roots at rational cusps may be chosen up to sign. The roots on the
congruence subgroup give the chosen splitting there. -/
def SlashData (k : ℕ) (Γ : Subgroup (symplecticGroup ι ℤ))
    (j : SpMatrix ι ℚ → Square ι ℂ → ℂ) : Prop :=
  k % 2 = 1 →
    (∀ g ∈ symplecticGroup ι ℚ, AnalyticOnNhd ℂ (j g) siegelSet ∧
      ∀ Z ∈ siegelSet, j g Z ^ 2 = (denominator g Z).det) ∧
    (∀ g h : Γ, ∀ Z ∈ siegelSet,
      j (((↑(g * h) : symplecticGroup ι ℤ) : SpMatrix ι ℤ).map Int.cast) Z =
      j (((↑g : symplecticGroup ι ℤ) : SpMatrix ι ℤ).map Int.cast)
        (mobius (((↑h : symplecticGroup ι ℤ) : SpMatrix ι ℤ).map Int.cast) Z) *
      j (((↑h : symplecticGroup ι ℤ) : SpMatrix ι ℤ).map Int.cast) Z)

/-- The Fourier expansion of `F` and those of its slash transforms at all
rational cusps. The transformation law is the one in Section 2. -/
def IsModularForm (N k : ℕ) (Γ : Subgroup (symplecticGroup ι ℤ))
    (j : SpMatrix ι ℚ → Square ι ℂ → ℂ) (F : Square ι ℂ → ℂ)
    (a : SpMatrix ι ℚ → Square ι ℚ → ℂ) : Prop :=
  SlashData k Γ j ∧ AnalyticOnNhd ℂ F siegelSet ∧
  (∀ g : Γ, ∀ Z ∈ siegelSet,
    let γ : SpMatrix ι ℚ := ((↑g : symplecticGroup ι ℤ) : SpMatrix ι ℤ).map Int.cast
    F (mobius γ Z) = factor k j γ Z * F Z) ∧
  (∀ g ∈ symplecticGroup ι ℚ, ∃ w : ℕ, 0 < w ∧
    (g = 1 → w = N) ∧ (∀ T, a g T ≠ 0 → HalfIntegral ((w : ℚ) • T)) ∧
    ∀ Z ∈ siegelSet, HasSum (fun T => a g T * exponential T Z)
      ((factor k j g Z)⁻¹ * F (mobius g Z)))

def SiegelCuspidal (a : SpMatrix ι ℚ → Square ι ℚ → ℂ) : Prop :=
  ∀ g ∈ symplecticGroup ι ℚ, ∀ T, a g T ≠ 0 → T.PosDef

end

abbrev Genus (s r : ℕ) := Fin s ⊕ Fin r

def embedded {s r : ℕ} (g : SpMatrix (Fin s) ℚ) : SpMatrix (Genus s r) ℚ :=
  fromBlocks (fromBlocks g.toBlocks₁₁ 0 0 1) (fromBlocks g.toBlocks₁₂ 0 0 0)
    (fromBlocks g.toBlocks₂₁ 0 0 0) (fromBlocks g.toBlocks₂₂ 0 0 1)

def JacobiCuspidal {s r : ℕ} (N : ℕ)
    (a : SpMatrix (Genus s r) ℚ → Square (Genus s r) ℚ → ℂ)
    (M : Square (Fin r) ℚ) : Prop :=
  ∀ g ∈ symplecticGroup (Fin s) ℚ, ∀ T, (N : ℚ) • T.toBlocks₂₂ = M →
    a (embedded (r := r) g) T ≠ 0 → T.PosDef

def SameIndexClass {r : ℕ} (A B : Square (Fin r) ℚ) : Prop :=
  ∃ U : Square (Fin r) ℤ, IsUnit U.det ∧
    B = (U.map (Int.cast : ℤ → ℚ))ᵀ * A * U.map (Int.cast : ℤ → ℚ)

theorem main :
    ∀ (s r N k : ℕ), 0 < s → 0 < r → 0 < N →
      ∀ (Γ : Subgroup (symplecticGroup (Genus s r) ℤ)), integralSymplectic N Γ →
      ∀ (j : SpMatrix (Genus s r) ℚ → Square (Genus s r) ℂ → ℂ)
        (F : Square (Genus s r) ℂ → ℂ)
        (a : SpMatrix (Genus s r) ℚ → Square (Genus s r) ℚ → ℂ),
        IsModularForm N k Γ j F a →
        (∃ E : Finset (Square (Fin r) ℚ), ∀ M, HalfIntegral M →
          (∀ B ∈ E, ¬ SameIndexClass B M) → JacobiCuspidal N a M) →
        SiegelCuspidal a := by
  sorry

end OMA.S_arxiv_2407_15222

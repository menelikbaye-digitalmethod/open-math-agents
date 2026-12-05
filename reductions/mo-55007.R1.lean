import OMAStatements.S_mo_55007

/-!
# Complementary Fourier minors and triple products

Evaluation at roots of unity diagonalizes multiplication in each group algebra.
For the Fourier matrix F, Jacobi's identity identifies the minor at (S,E) with
the complementary minor at (−Sᶜ,Eᶜ), up to det(F)/M^(M−N) and permutation
signs. The column sign is absorbed in s(E), leaving one sign per evaluation
coordinate. A repeated evaluation coordinate annihilates antisymmetric functions.
This explains the condition e³=e in H3.
-/

namespace OMA.R_mo_55007_R1

open OMA.S_mo_55007

/-- Evaluation characters separate elements in a finite abelian group algebra. -/
def H1 : Prop := ∀ M k : ℕ, 0 < M → ∀ u v : R M k,
    (∀ χ : R M k →ₐ[ℂ] ℂ, χ u = χ v) → u = v

/-- The product of three antisymmetric elements is antisymmetric. -/
def H2 : Prop := ∀ M k : ℕ, ∀ f g h : R M k,
    Antisym M k f → Antisym M k g → Antisym M k h → Antisym M k (f*g*h)

/-- On antisymmetric elements the map acts by a coordinate change and a sign,
with scalar zero allowed at repeated evaluation coordinates. -/
def H3 : Prop := ∀ M N : ℕ, 1 ≤ N → N < M →
  ∃ s : Finset ℕ → ℂ, (∀ E, s E ≠ 0) ∧ ∀ χ : R M (M-N) →ₐ[ℂ] ℂ,
    ∃ ρ : R M N →ₐ[ℂ] ℂ, ∃ e : ℂ, e^3 = e ∧
      ∀ f : R M N, Antisym M N f → χ (phi M N s f) = e * ρ f

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_55007.main := by
  intro sep anti signed M N hN hM
  obtain ⟨s,hs,heval⟩ := signed M N hN hM
  refine ⟨s,hs,?_⟩
  intro f g h hf hg hh
  apply sep M (M-N) (by omega)
  intro χ
  obtain ⟨ρ,e,he,hev⟩ := heval χ
  rw [hev _ (anti M N f g h hf hg hh)]
  simp only [map_mul, hev f hf, hev g hg, hev h hh]
  linear_combination -(ρ f * ρ g * ρ h) * he

end OMA.R_mo_55007_R1

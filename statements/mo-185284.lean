import Mathlib

namespace OMA.S_mo_185284

abbrev Domain (k : ℕ) := Fin k → ℝ
abbrev Values (n : ℕ) := Fin n → ℝ
abbrev Coeffs (k : ℕ) := MvPolynomial (Fin k ⊕ Fin k) ℝ

noncomputable def polyMap {k n : ℕ} (p : Fin n → MvPolynomial (Fin k) ℝ)
    (x : Domain k) : Values n :=
  fun i => MvPolynomial.eval x (p i)

noncomputable def lineSymbol {k : ℕ} (p : MvPolynomial (Fin k) ℝ) :
    Polynomial (Coeffs k) :=
  MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
    (fun j => Polynomial.C (MvPolynomial.X (Sum.inl j)) +
      Polynomial.X * Polynomial.C (MvPolynomial.X (Sum.inr j))) p

noncomputable def secant {k n : ℕ} (p : Fin n → MvPolynomial (Fin k) ℝ)
    (z : Domain k × Domain k × ℝ) : Values n :=
  fun i => (lineSymbol (p i)).divX.eval₂ (MvPolynomial.eval (Sum.elim z.1 z.2.1)) z.2.2

def secantDomain {k : ℕ} (S : Set (Domain k)) (D : ℝ) : Set (Domain k × Domain k × ℝ) :=
  {z | z.1 ∈ S ∧ ‖z.2.1‖ = 1 ∧ z.2.2 ∈ Set.Icc 0 D ∧ z.1 + z.2.2 • z.2.1 ∈ S}

theorem main : ∀ (k n : ℕ) (p : Fin n → MvPolynomial (Fin k) ℝ),
    Continuous (secant p) ∧
    (∀ x v : Domain k, ∀ h : ℝ,
      polyMap p (x + h • v) - polyMap p x = h • secant p (x,v,h)) ∧
    (∀ (x v : Domain k) (i : Fin n),
      HasDerivAt (fun h : ℝ => polyMap p (x + h • v) i) (secant p (x,v,0) i) 0) ∧
    (∀ (x v : Domain k) (L : Domain k →L[ℝ] Values n),
      HasFDerivAt (polyMap p) L x → secant p (x,v,0) = L v) ∧
    (∀ (S : Set (Domain k)) (D : ℝ) (v₀ : Domain k),
      IsCompact S → S.Nonempty → 0 ≤ D → ‖v₀‖ = 1 →
      (∀ x ∈ S, ∀ y ∈ S, ‖y - x‖ ≤ D) →
      ∃ δ : ℝ, 0 ≤ δ ∧
        (∃ z ∈ secantDomain S D, δ = ‖secant p z‖) ∧
        (∀ x ∈ S, ∀ y ∈ S, δ * ‖y - x‖ ≤ ‖polyMap p y - polyMap p x‖) ∧
        (δ = 0 ↔
          (∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ polyMap p x = polyMap p y) ∨
          ∃ x ∈ S, ∃ v : Domain k, ‖v‖ = 1 ∧ secant p (x,v,0) = 0)) := by
  sorry

end OMA.S_mo_185284

import FormalConjectures.GreensOpenProblems.«68»
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! A bounded-degree approximation would reduce Green's blocking set problem to skew lines. -/

-- Reduction Green68.green_68.variants.blocking_set.R1 of Ben Green's Open Problem 68 — blocking set
-- Credit: @perturbedmuffin

namespace OMA.R_Green68_green_68_variants_blocking_set_R1

/-- Approximate a bounded-secant point set by a curve of degree independent of the error.
Rational line components can be removed at a cost of at most 1000 points per component. -/
def H1 : Prop :=
  ∃ d : ℕ, ∀ ε : ℝ, 0 < ε → ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ B : Set (Projectivization (ZMod p) (Fin 3 → ZMod p)),
      (∀ W : Submodule (ZMod p) (Fin 3 → ZMod p), Module.finrank (ZMod p) W = 2 →
        Set.ncard {x ∈ B | x.submodule ≤ W} ≤ 1000) →
      ∃ (F : MvPolynomial (Fin 3) (ZMod p)) (e : ℕ),
        F ≠ 0 ∧ e ≤ d ∧ F.IsHomogeneous e ∧
        (∀ W : Submodule (ZMod p) (Fin 3 → ZMod p), Module.finrank (ZMod p) W = 2 →
          ∃ x : Projectivization (ZMod p) (Fin 3 → ZMod p),
            x.submodule ≤ W ∧ MvPolynomial.eval x.rep F ≠ 0) ∧
        (Set.ncard {x ∈ B | MvPolynomial.eval x.rep F ≠ 0} : ℝ) ≤ ε * p

/-- Uniform skew-line bound from Asgarli, Ghioca and Yip, Theorem 3.1 and its proof.
The line condition excludes rational line components. Use the reduced curve with the same zeros. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    ∀ (F : MvPolynomial (Fin 3) (ZMod p)) (e : ℕ),
      F ≠ 0 → e ≤ d → F.IsHomogeneous e →
      (∀ W : Submodule (ZMod p) (Fin 3 → ZMod p), Module.finrank (ZMod p) W = 2 →
        ∃ x : Projectivization (ZMod p) (Fin 3 → ZMod p),
          x.submodule ≤ W ∧ MvPolynomial.eval x.rep F ≠ 0) →
      δ * (p : ℝ) ^ 2 ≤
        (Set.ncard {W : Submodule (ZMod p) (Fin 3 → ZMod p) |
          Module.finrank (ZMod p) W = 2 ∧
          ∀ x : Projectivization (ZMod p) (Fin 3 → ZMod p),
            x.submodule ≤ W → MvPolynomial.eval x.rep F ≠ 0} : ℝ)

/-- A point is in a pencil of p+1 lines. A union of pencils covers at most their total size. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime]
    (E : Set (Projectivization (ZMod p) (Fin 3 → ZMod p)))
    (L : Set (Submodule (ZMod p) (Fin 3 → ZMod p))),
      (∀ W ∈ L, Module.finrank (ZMod p) W = 2 ∧ ∃ x ∈ E, x.submodule ≤ W) →
      L.ncard ≤ E.ncard * (p + 1)

theorem main : H1 → H2 → H3 → type_of% @Green68.green_68.variants.blocking_set := by
  intro hApprox hSkew hPencils
  obtain ⟨d, hApprox⟩ := hApprox
  obtain ⟨δ, hδ, pSkew, hSkew⟩ := hSkew d
  obtain ⟨pApprox, hApprox⟩ := hApprox (δ / 4) (by positivity)
  refine ⟨max pApprox pSkew, ?_⟩
  intro p _ hp hBlocking
  obtain ⟨B, hB⟩ := hBlocking
  obtain ⟨F, e, hF, hed, hHom, hNoLine, hFew⟩ :=
    hApprox p ((le_max_left _ _).trans hp) B fun W hW => (hB W hW).2
  let E := {x ∈ B | MvPolynomial.eval x.rep F ≠ 0}
  let L := {W : Submodule (ZMod p) (Fin 3 → ZMod p) |
    Module.finrank (ZMod p) W = 2 ∧
    ∀ x : Projectivization (ZMod p) (Fin 3 → ZMod p),
      x.submodule ≤ W → MvPolynomial.eval x.rep F ≠ 0}
  have hMany : δ * (p : ℝ) ^ 2 ≤ (L.ncard : ℝ) :=
    hSkew p ((le_max_right _ _).trans hp) F e hF hed hHom hNoLine
  have hEvery : ∀ W ∈ L, Module.finrank (ZMod p) W = 2 ∧ ∃ x ∈ E, x.submodule ≤ W := by
    intro W hW
    change Module.finrank (ZMod p) W = 2 ∧
      ∀ x : Projectivization (ZMod p) (Fin 3 → ZMod p),
        x.submodule ≤ W → MvPolynomial.eval x.rep F ≠ 0 at hW
    refine ⟨hW.1, ?_⟩
    have hNonempty : {x ∈ B | x.submodule ≤ W}.Nonempty := by
      by_contra hEmpty
      have heq : {x ∈ B | x.submodule ≤ W} = ∅ := Set.not_nonempty_iff_eq_empty.mp hEmpty
      simpa [heq] using (hB W hW.1).1
    obtain ⟨x, hxB, hxW⟩ := hNonempty
    exact ⟨x, ⟨hxB, hW.2 x hxW⟩, hxW⟩
  have hUpper : (L.ncard : ℝ) ≤ (E.ncard : ℝ) * ((p : ℝ) + 1) := by
    exact_mod_cast hPencils p E L hEvery
  have hpOne : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hTwo : (p : ℝ) + 1 ≤ 2 * (p : ℝ) := by linarith
  have hProduct : (E.ncard : ℝ) * ((p : ℝ) + 1) ≤ (δ / 4 * p) * (2 * p) :=
    mul_le_mul hFew hTwo (by positivity) (by positivity)
  have hPositive : 0 < δ * (p : ℝ) ^ 2 := by positivity
  nlinarith [hMany.trans (hUpper.trans hProduct)]

end OMA.R_Green68_green_68_variants_blocking_set_R1

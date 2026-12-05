import Mathlib

/-! The finitely generated discrete case of Conjecture 1.2 in Perl and Yadin,
*Polynomially growing harmonic functions on connected groups* (arXiv:1906.04971). -/

namespace OMA.S_arxiv_1906_04971

/-- Word length with respect to a finite symmetric generating set. -/
noncomputable def wordLength {G : Type*} [Group G] (S : Finset G) (x : G) : ℕ :=
  sInf {n | ∃ w : List G, w.length = n ∧ (∀ s ∈ w, s ∈ S) ∧ w.prod = x}

/-- A probability mass function on the discrete group, with generating support,
inversion symmetry, and a finite exponential moment of word length. -/
def admissible {G : Type*} [Group G] (S : Finset G) (μ : G → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ HasSum μ 1 ∧
  Subgroup.closure {x | 0 < μ x} = ⊤ ∧ (∀ x, μ x⁻¹ = μ x) ∧
  ∃ ε : ℝ, 0 < ε ∧ Summable (fun x => μ x * Real.exp (ε * wordLength S x))

/-- Real harmonic functions of at most linear growth, with increments on the right. -/
def harmonicFunctions {G : Type*} [Group G] (S : Finset G) (μ : G → ℝ) :
    Set (G → ℝ) :=
  {f | (∀ x, HasSum (fun s => μ s * f (x * s)) (f x)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ x, |f x| ≤ C * (1 + (wordLength S x : ℝ))}

/-- Polynomial growth of the cardinalities of word balls. -/
def polynomialGrowth {G : Type*} [Group G] (S : Finset G) : Prop :=
  ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (({x : G | wordLength S x ≤ n}.ncard : ℕ) : ℝ) ≤ C * (n : ℝ) ^ d

theorem main :
    ∀ (G : Type) [Group G] (S : Finset G),
    (∀ s ∈ S, s⁻¹ ∈ S) → Subgroup.closure (S : Set G) = ⊤ →
    ∀ μ : G → ℝ, admissible S μ →
    (polynomialGrowth S ↔ FiniteDimensional ℝ (Submodule.span ℝ (harmonicFunctions S μ))) := by
  sorry

end OMA.S_arxiv_1906_04971

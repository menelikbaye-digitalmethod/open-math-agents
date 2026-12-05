import Mathlib

/-!
# Toric structure of staged tree models

Source: https://arxiv.org/abs/2107.04516, Conjecture 7.2.
Credit: @marcusbuffett

Each internal vertex uses the ordered labels of its stage. The final label
is determined by the sum-to-one condition, so the other labels are free
real parameters. The model ideal is taken in the paper's homogeneous
coordinates. Its polynomials vanish on all scalar multiples of the path
probabilities.
-/

namespace OMA.S_arxiv_2107_04516

open MvPolynomial

noncomputable section

/-- The number of outgoing edges at stage `s` is `arity s + 1`. -/
inductive StagedTree (arity : ℕ → ℕ) where
  | leaf
  | node (s : ℕ) (children : Fin (arity s + 1) → StagedTree arity)

/-- Edges are identified by a stage and their position within that stage. -/
abbrev Edge (arity : ℕ → ℕ) := Σ s : ℕ, Fin (arity s + 1)

/-- All paths from the root to a leaf, in leaf order. -/
def StagedTree.paths {arity : ℕ → ℕ} : StagedTree arity → List (List (Edge arity))
  | .leaf => [[]]
  | .node s children =>
      (List.ofFn fun i => (children i).paths.map (fun p => ⟨s, i⟩ :: p)).flatten

/-- The independent coordinates for the stage labels. -/
abbrev Parameters (arity : ℕ → ℕ) := ∀ s : ℕ, Fin (arity s) → ℝ

def label {arity : ℕ → ℕ} (θ : Parameters arity) (e : Edge arity) : ℝ :=
  Fin.lastCases (1 - ∑ i, θ e.1 i) (θ e.1) e.2

def StagedTree.cone {arity : ℕ → ℕ} (t : StagedTree arity) :
    Set (Fin t.paths.length → ℝ) :=
  {x | ∃ (θ : Parameters arity) (z : ℝ),
    x = z • fun i => ((t.paths.get i).map (label θ)).prod}

def binomials (n : ℕ) : Set (MvPolynomial (Fin n) ℝ) :=
  {f | ∃ a b : Fin n →₀ ℕ, ∃ c d : ℝ, f = monomial a c - monomial b d}

def hasToricStructure {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (B : Set (MvPolynomial (Fin n) ℝ)),
    B ⊆ binomials n ∧
    ∀ f, (∀ x ∈ S, eval (e x) f = 0) ↔ f ∈ Ideal.span B

theorem main : ∀ (arity : ℕ → ℕ) (t : StagedTree arity), hasToricStructure t.cone := by
  sorry

end

end OMA.S_arxiv_2107_04516

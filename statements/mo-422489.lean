import Mathlib

/-!
# Partial sums of the unitary Weingarten function

Source: https://mathoverflow.net/questions/422489/partial-sum-of-weingarten-functions-over-symmetric-group
Credit: @romechenko

A block assignment describes a Young subgroup. Taking equal block sizes
gives the examples in the question. We use the Moore–Penrose normalization
of the unitary Weingarten matrix, which also applies when the dimension
is smaller than the permutation degree.
-/

namespace OMA.S_mo_422489

open scoped BigOperators

abbrev PermMatrix (k : ℕ) := Matrix (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)) ℚ

def weingartenGram (d k : ℕ) : PermMatrix k :=
  Matrix.of fun σ τ => (d : ℚ) ^ ((σ⁻¹ * τ).partition.parts.card)

def IsPseudoinverse {k : ℕ} (G W : PermMatrix k) : Prop :=
  G * W * G = G ∧ W * G * W = W ∧
    (G * W).transpose = G * W ∧ (W * G).transpose = W * G

def shapeOf {k : ℕ} (p : Nat.Partition k) : YoungDiagram :=
  YoungDiagram.ofRowLens (p.parts.sort (· ≥ ·))
    (Multiset.pairwise_sort _ _).sortedGE

def hookLength (s : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (s.rowLen c.1 - (c.2 + 1)) + (s.colLen c.2 - (c.1 + 1)) + 1

noncomputable def kostka {r : ℕ} (s : YoungDiagram) (weight : Fin r → ℕ) : ℕ :=
  Nat.card {T : SemistandardYoungTableau s //
    (∀ c ∈ s.cells, T c.1 c.2 < r) ∧
    ∀ j : Fin r, (s.cells.filter (fun c => T c.1 c.2 = j.val)).card = weight j}

theorem main :
    ∀ d k : ℕ, 0 < d →
      ∃ W : PermMatrix k, IsPseudoinverse (weingartenGram d k) W ∧
        ∀ (r : ℕ) (block : Fin k → Fin r),
          let weight := fun j => (Finset.univ.filter (fun i => block i = j)).card
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) =>
            ∀ i, block (σ i) = block i), W 1 σ) =
          (∏ j : Fin r, ((weight j).factorial : ℚ)) *
            ∑ p ∈ Finset.univ.filter (fun p : Nat.Partition k => (shapeOf p).colLen 0 ≤ d),
              (kostka (shapeOf p) weight : ℚ) /
                (∏ c ∈ (shapeOf p).cells,
                  (hookLength (shapeOf p) c : ℚ) * ((d : ℚ) + c.2 - c.1)) := by
  sorry

end OMA.S_mo_422489

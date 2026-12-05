import Mathlib

/-!
# Growth models with lookahead on the square grid

James Propp gives a probability prediction for a uniform random connected edge
ordering of a finite square-grid patch, grown from one horizontal edge.
The two horizontal neighbors should have the same limiting probability p,
and the four vertical neighbors the same limiting probability q, uniformly
over patches containing an arbitrarily large square around the seed.

Edges are encoded by their lower or left endpoint and orientation. A patch
is a finite edge set. A complete growth order exists exactly when this edge
set is connected to the seed. Drawing uniformly from the complete orders
gives the probability in the question.

Source: https://mathoverflow.net/questions/300699/growth-models-with-lookahead
Credit: @romius
-/

namespace OMA.S_mo_300699

abbrev Vertex := ℤ × ℤ

/-- The Boolean is true for an edge pointing right and false for an edge pointing up. -/
abbrev Edge := Vertex × Bool

def tip (e : Edge) : Vertex :=
  if e.2 then (e.1.1 + 1, e.1.2) else (e.1.1, e.1.2 + 1)

def seed : Edge := ((0, 0), true)

def touches (e f : Edge) : Bool :=
  e.1 == f.1 || e.1 == tip f || tip e == f.1 || tip e == tip f

/-- Each new edge must meet a previously present edge at a vertex. -/
noncomputable def grows (seen : Finset Edge) : List Edge → Bool
  | [] => true
  | e :: rest =>
    decide ((seen.filter (fun f => touches e f = true)).Nonempty) &&
      grows (insert e seen) rest

/-- All complete edge orderings with connected prefixes, after the fixed initial edge. -/
noncomputable def orders (G : Finset Edge) : Finset (List Edge) :=
  ((G.erase seed).toList.permutations.toFinset).filter (fun order => grows {seed} order = true)

/-- Doubled coordinates give an exact square of side N centered at the midpoint of the seed. -/
def inSquare (N : ℕ) (v : Vertex) : Prop :=
  |2 * v.1 - 1| ≤ (N : ℤ) ∧ |2 * v.2| ≤ (N : ℤ)

def containsSquare (G : Finset Edge) (N : ℕ) : Prop :=
  ∀ e : Edge, inSquare N e.1 → inSquare N (tip e) → e ∈ G

/-- The first-edge probability for the uniform distribution on complete orders. -/
noncomputable def firstProbability (G : Finset Edge) (e : Edge) : ℝ :=
  (((orders G).filter (fun order => order.head? = some e)).card : ℝ) / ((orders G).card : ℝ)

/-- Uniform boundary insensitivity for the two horizontal and four vertical choices. -/
theorem main :
    ∃ p q : ℝ, p ∈ Set.Icc 0 1 ∧ q ∈ Set.Icc 0 1 ∧ 2*p + 4*q = 1 ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 3 ≤ N ∧
        ∀ G : Finset Edge, seed ∈ G → (orders G).Nonempty → containsSquare G N →
          ∀ e : Edge, e ≠ seed → touches e seed = true →
            |firstProbability G e - (if e.2 then p else q)| < ε := by
  sorry

end OMA.S_mo_300699


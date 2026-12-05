import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Emergence and disappearance of finite components in square and cubic bond percolation

Source: https://mathoverflow.net/questions/108265
Credit: @davidNbreslauer

Use the free box with side length L, with each nearest-neighbor bond retained
independently with probability p(L). A rooted component below is the whole
connected component of the root in this finite random graph. In the dense
regime we count components of size at most half the box volume to exclude the
giant. The powers specify threshold scales, with limits asserted on both sides
of each scale.
-/

namespace OMA.S_mo_108265

open Filter
open scoped Topology BigOperators

abbrev Vertex (d L : ℕ) := Fin d → Fin L

/-- Free lattice adjacency changes one coordinate by one lattice unit. -/
def lattice (d L : ℕ) : SimpleGraph (Vertex d L) where
  Adj v w := ∃ i, ((v i).val + 1 = (w i).val ∨ (w i).val + 1 = (v i).val) ∧ ∀ j, j ≠ i → v j = w j
  symm := ⟨by
    intro v w h
    obtain ⟨i, hi, hrest⟩ := h
    exact ⟨i, hi.symm, fun j hj => (hrest j hj).symm⟩⟩
  loopless := ⟨by intro v; simp⟩

/-- A bond configuration has its Bernoulli product probability, including all absent edges. -/
noncomputable def eventProbability (d L : ℕ) (p : ℝ) (E : SimpleGraph (Vertex d L) → Prop) : ℝ := by
  classical
  let bonds := (lattice d L).edgeFinset
  exact ∑ s ∈ bonds.powerset, if E (SimpleGraph.fromEdgeSet (s : Set (Sym2 (Vertex d L))))
    then p^s.card * (1-p)^(bonds.card-s.card) else 0

/-- Every vertex reachable from the root, including the root itself. -/
noncomputable def component {d L : ℕ} (G : SimpleGraph (Vertex d L)) (v : Vertex d L) :
    Finset (Vertex d L) := by
  classical exact Finset.univ.filter (G.Reachable v)

/-- The cycle-space dimension of the connected component rooted at v. -/
noncomputable def rank {d L : ℕ} (G : SimpleGraph (Vertex d L)) (v : Vertex d L) : ℕ := by
  classical
  exact (G.induce (component G v : Set (Vertex d L))).edgeFinset.card + 1 - (component G v).card

inductive Kind
  | tree | unicycle | multicycle

def Kind.matches : Kind → ℕ → Prop
  | .tree, r => r = 0
  | .unicycle, r => r = 1
  | .multicycle, r => 2 ≤ r

/-- Existence of a whole component with the stated cycle class and cardinality selection. -/
def occurs {d L : ℕ} (k : Kind) (size : ℕ → Prop) (G : SimpleGraph (Vertex d L)) : Prop :=
  ∃ v, k.matches (rank G v) ∧ size (component G v).card

/-- For the sparse regime, the smallest witnesses use 4 and 7 open edges. -/
def sparseExponent : Kind → ℕ
  | .tree => 0
  | .unicycle => 4
  | .multicycle => 7

/-- Minimum dense-regime closed-bond exponents for the three cycle classes. -/
def denseExponent (d : ℕ) : Kind → ℕ
  | .tree => if d = 2 then 4 else 6
  | .unicycle => if d = 2 then 8 else 16
  | .multicycle => if d = 2 then 10 else 22

/-- A threshold with control variable L^d times the designated bond probability to the exponent. -/
def threshold (d : ℕ) (u : ℕ → ℝ) (e : ℕ) (P : ℕ → ℝ) : Prop :=
  let scale := fun L : ℕ => (L : ℝ)^d * (u L)^e
  (Tendsto scale atTop (𝓝 0) → Tendsto P atTop (𝓝 0)) ∧
  (Tendsto scale atTop atTop → Tendsto P atTop (𝓝 1))

/-- Existence probability for the specified component class in each successive box. -/
noncomputable def occurrence (d : ℕ) (p : ℕ → ℝ) (k : Kind) (size : ℕ → ℕ → Prop) (L : ℕ) : ℝ :=
  eventProbability d L (p L) (occurs k (size L))

theorem main : ∀ d : ℕ, d = 2 ∨ d = 3 → ∀ p : ℕ → ℝ, (∀ L, 0 ≤ p L ∧ p L ≤ 1) →
    (Tendsto p atTop (𝓝 0) →
      (∀ k : Kind, k ≠ .tree →
        threshold d p (sparseExponent k) (occurrence d p k (fun _ _ => True))) ∧
      (∀ t : ℕ, 2 ≤ t →
        threshold d p (t-1) (occurrence d p .tree (fun _ size => size=t)))) ∧
    (Tendsto p atTop (𝓝 1) → ∀ k : Kind,
      threshold d (fun L => 1-p L) (denseExponent d k)
        (occurrence d p k (fun L size => 2*size ≤ L^d))) ∧
    ((∃ ε : ℝ, 0 < ε ∧ ∀ᶠ L in atTop, ε ≤ p L ∧ p L ≤ 1-ε) →
      ∀ k : Kind, Tendsto (occurrence d p k (fun L size => 2*size ≤ L^d)) atTop (𝓝 1)) := by
  sorry

end OMA.S_mo_108265

import Mathlib

/-!
# The trace-reinforced ants process does not find shortest paths

Daniel Kious, Cécile Mailler, and Bruno Schapira,
https://arxiv.org/abs/2106.10559, §1.1, Conjecture 1.1.
The transition probabilities are realized by inverse transform sampling from
independent uniforms, one per ant and per step.
-/

namespace OMA.S_arxiv_2106_10559

open Filter Set MeasureTheory
open scoped Topology unitInterval

structure Graph (n k : ℕ) where
  left : Fin k → Fin n
  right : Fin k → Fin n
  loopless : ∀ e, left e ≠ right e

namespace Graph
open Classical

variable {n k : ℕ}

def incident (G : Graph n k) (v : Fin n) (e : Fin k) : Prop :=
  G.left e = v ∨ G.right e = v

def adjacent (G : Graph n k) (v w : Fin n) : Prop :=
  ∃ e, G.left e = v ∧ G.right e = w ∨ G.right e = v ∧ G.left e = w

def intoFoodSimple (G : Graph n k) (f : Fin n) : Prop :=
  ∀ e e', G.incident f e → G.incident f e' →
    ({G.left e, G.right e} : Set (Fin n)) = {G.left e', G.right e'} → e = e'

def opposite (G : Graph n k) (v : Fin n) (e : Fin k) : Fin n :=
  if G.left e = v then G.right e else G.left e

noncomputable def pick (G : Graph n k) (f v : Fin n) (w : Fin k → ℕ)
    (u : I) : Option (Fin k) := by
  classical
  exact if v = f then none else
    let edges := Finset.univ.filter (G.incident v)
    let total := ∑ e ∈ edges, (w e : ℝ)
    let below := edges.filter fun e =>
      (u : ℝ) * total < ∑ j ∈ edges.filter (· ≤ e), (w j : ℝ)
    if h : below.Nonempty then some (below.min' h)
    else if h : edges.Nonempty then some (edges.min' h) else none

noncomputable def walk (G : Graph n k) (s f : Fin n) (w : Fin k → ℕ)
    (u : ℕ → I) : ℕ → Fin n
  | 0 => s
  | t + 1 =>
    let v := G.walk s f w u t
    match G.pick f v w (u t) with
    | none => v
    | some e => G.opposite v e

noncomputable def reinforced (G : Graph n k) (s f : Fin n) (u : ℕ × ℕ → I) :
    ℕ → Fin k → ℕ
  | 0 => fun _ => 1
  | a + 1 => fun e =>
    let w := G.reinforced s f u a
    let draws := fun t => u (a,t)
    w e + if ∃ t, G.pick f (G.walk s f w draws t) w (draws t) = some e then 1 else 0

end Graph

noncomputable def samples : Measure (ℕ × ℕ → I) :=
  Measure.infinitePi fun _ => (volume : Measure I)

/-- The normalized edge weights converge almost surely to deterministic
limits, which are all positive when the food is at distance at least two. -/
theorem main :
    ∀ (n k : ℕ) (G : Graph n k) (s f : Fin n), s ≠ f →
      (∀ v v', Relation.ReflTransGen G.adjacent v v') →
      G.intoFoodSimple f →
      ∃ χ : Fin k → ℝ,
        (∀ᵐ u ∂samples, ∀ e,
          Tendsto (fun a : ℕ => (G.reinforced s f u a e : ℝ) / a) atTop (𝓝 (χ e))) ∧
        (¬ G.adjacent s f → ∀ e, 0 < χ e) := by
  sorry

end OMA.S_arxiv_2106_10559

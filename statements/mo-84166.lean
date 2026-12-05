import Mathlib

/-!
Source: https://mathoverflow.net/questions/84166

Does requiring a small cut to be inclusion-minimal reduce the worst-case
number of cuts? The endpoints of each edge are listed in either order. A
two-coloring gives the set of edges across a vertex bipartition. Connectivity
c means every nonconstant coloring has at least c crossing edges and at least
one attains c. Minimality is inclusion-minimality among nonempty cut sets.

For each fixed α at least one, the upper bound has degree floor of 2α in the
number of vertices. The second assertion supplies arbitrarily large simple
graphs with a matching power, even among inclusion-minimal cuts: there are k
internally disjoint paths of equal length, where k is the floor of 2α. Thus at
integer or half-integer α the exponent in Karger's bound cannot be improved.
There was no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_84166

noncomputable def cut {V E : Type} [Fintype E] (a b : E → V) (x : V → ZMod 2) : Finset E := by
  classical
  exact Finset.univ.filter fun e => x (a e) ≠ x (b e)

def connectivity {V E : Type} [Fintype E] (a b : E → V) (c : ℕ) : Prop :=
  (∀ x : V → ZMod 2, (∃ u v, x u ≠ x v) → c ≤ (cut a b x).card) ∧
    ∃ x : V → ZMod 2, (∃ u v, x u ≠ x v) ∧ (cut a b x).card = c

noncomputable def minimalCuts {V E : Type} [Fintype V] [Fintype E]
    (a b : E → V) (B : ℝ) : Finset (Finset E) := by
  classical
  let F := Finset.univ.image (cut a b)
  exact F.filter fun s => s.Nonempty ∧ (s.card:ℝ) ≤ B ∧ ∀ t ∈ F, t.Nonempty → t ⊆ s → t = s

theorem main : ∀ α : ℝ, 1 ≤ α → ∀ k : ℕ, (k:ℝ) ≤ 2*α → 2*α < (k:ℝ)+1 →
    (∃ C : ℝ, 0 < C ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (a b : E → V) (c : ℕ),
      0 < c → connectivity a b c →
      ((minimalCuts a b (α*c)).card : ℝ) ≤ C*(Fintype.card V : ℝ)^k) ∧
    (∀ m : ℕ, 0 < m → ∃ (V E : Type) (fv : Fintype V) (fe : Fintype E) (a b : E → V),
      @Fintype.card V fv = 2+k*m ∧ (∀ e, a e ≠ b e) ∧
      Function.Injective (fun e => s(a e,b e)) ∧ @connectivity V E fe a b 2 ∧
      (m+1)^k ≤ (@minimalCuts V E fv fe a b (2*α)).card) := by
  sorry

end OMA.S_mo_84166

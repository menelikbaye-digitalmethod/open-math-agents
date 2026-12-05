import Mathlib

/-!
# Recovering the Ising partition function from its gradient

Source: https://mathoverflow.net/questions/41520

An undirected edge is listed once, in either orientation. Two gradient evaluations, one
for the original graph and one after adjoining a fixed disjoint gadget, recover the
partition function at the same parameters. Use an isolated vertex when the field is
nonzero, or a single edge when only the coupling is nonzero. At the origin each spin
configuration has weight one. The formulas give the precision loss explicitly through
the gadget value and its derivative.
-/

open scoped BigOperators

namespace OMA.S_mo_41520

def spin (s : Bool) : ℝ := if s then 1 else -1

noncomputable def energy {V : Type*} (E : Finset (V × V)) (s : V → Bool) : ℝ :=
  ∑ e ∈ E, spin (s e.1) * spin (s e.2)

noncomputable def magnetization {V : Type*} [Fintype V] (s : V → Bool) : ℝ :=
  ∑ v, spin (s v)

noncomputable def partition {V : Type*} [Fintype V]
    (E : Finset (V × V)) (J h : ℝ) : ℝ := by
  classical
  exact ∑ s : V → Bool, Real.exp (J * energy E s + h * magnetization s)

noncomputable def disjoint {V W : Type*} (E : Finset (V × V)) (F : Finset (W × W)) :
    Finset ((V ⊕ W) × (V ⊕ W)) := by
  classical
  exact E.map ((Function.Embedding.inl : V ↪ V ⊕ W).prodMap Function.Embedding.inl) ∪
    F.map ((Function.Embedding.inr : W ↪ V ⊕ W).prodMap Function.Embedding.inr)

noncomputable def isolated {V : Type*} (E : Finset (V × V)) :=
  disjoint E (∅ : Finset (Unit × Unit))

noncomputable def oneEdge {V : Type*} (E : Finset (V × V)) :=
  disjoint E ({(false, true)} : Finset (Bool × Bool))

theorem main : ∀ (V : Type) [Fintype V] (E : Finset (V × V)),
    (∀ J h : ℝ, h ≠ 0 →
      partition E J h =
        (deriv (partition (isolated E) J) h -
          (Real.exp h + Real.exp (-h)) * deriv (partition E J) h) /
        (Real.exp h - Real.exp (-h))) ∧
    (∀ J : ℝ, J ≠ 0 →
      partition E J 0 =
        (deriv (fun x => partition (oneEdge E) x 0) J -
          (2 * Real.exp J + 2 * Real.exp (-J)) * deriv (fun x => partition E x 0) J) /
        (2 * Real.exp J - 2 * Real.exp (-J))) ∧
    partition E 0 0 = 2 ^ Fintype.card V := by
  sorry

end OMA.S_mo_41520

import Mathlib

/-!
# Homomorphism of devil's trees and another look at ordinals

Source: https://mathoverflow.net/questions/300457
Credit: @xor2k

The question (MathOverflow 300457) defines:
  The term tree below stands for a triple (A, u, f), where: A is a nonempty set; u is an element
  of A, called the tree's root; f : A \ {u} -> A is a function satisfying the following property:
  the sequence of its iterations on any initial x in A ultimately ends in u. In other words,
  for all x in A there is n in N_0 with f^n(x) = u, where N_0 is the set of nonnegative
  integers, f^0(x) = x.
  If there are two trees, tau = (A, u, f) and theta = (B, v, g), then tau is said to be
  embeddable in theta, that is denoted by tau ≼ theta, if there is a function h : A -> B
  such that: x = u <-> h(x) = v; for all x in A \ {u}: h(f(x)) = g(h(x)).
and then states:
  It is not hard to show that ≼ is reflexive and transitive, i.e. it is a preorder on the
  class of all trees. But it turns out that
  Theorem 1. ≼ is a total preorder, i.e. for any two trees, tau and theta:
  (tau ≼ theta) or (theta ≼ tau).
and asks: What approach would you use to prove the above statements? [...] There is a chance
that I've made a mistake and one or more of the above statements are wrong, so point this out
too.

What is stated: Theorem 1, the totality of ≼ on all trees (devil's trees and divine trees
alike, as in the question). Reflexivity and transitivity are called not hard by the asker and
are not stated. Theorem 2 (the unique gapless rank function into the ordinals) is a separate
statement with further notions (the sets Upsilon_B and Omega_B) and is not stated here; the
questions whether something similar is known are requests for references.

Conventions:
* A tree on a type `A` is a structure `RTree A`: a root `root : A`, the map
  `parent : {x : A // x ≠ root} → A` (the function f on A \ {u}), and the property that
  iterating f from any vertex reaches the root after finitely many steps. To speak of the
  iterates f^n(x) of a map defined only off the root, `RTree.step` extends f by sending the
  root to itself; f^n(x) = u for some n holds exactly when `step^[n] x = root` for some n.
  The base set A is the whole type `A` (nonempty because it contains the root).
* `Embeds τ θ` is the relation ≼: a function `h : A → B` with x = root ↔ h x = root for all x,
  and h (f x) = g (h x) for every non-root x; the right side is written with the proof that
  h x is not the root of θ (which follows from the first condition).
* The two trees live on types of the same universe (any two sets of the question do).
-/

namespace OMA.S_mo_300457

universe u

open Classical in
/-- A rooted tree `(A, u, f)` in the sense of the question: `parent` is the function `f`
on the non-root vertices, and its iterates reach the root from every vertex. -/
structure RTree (A : Type u) where
  root : A
  parent : {x : A // x ≠ root} → A
  reach : ∀ x : A, ∃ n : ℕ, (fun y : A => if hy : y = root then root else parent ⟨y, hy⟩)^[n] x
    = root

open Classical in
/-- The function `f` extended to the root by `f u = u`, used only to write the iterates. -/
noncomputable def RTree.step {A : Type u} (τ : RTree A) (x : A) : A :=
  if hx : x = τ.root then τ.root else τ.parent ⟨x, hx⟩

/-- `τ ≼ θ`: there is a map `h` sending exactly the root to the root and commuting with the
parent maps on the non-root vertices. -/
def Embeds {A B : Type u} (τ : RTree A) (θ : RTree B) : Prop :=
  ∃ h : A → B, (∀ x : A, x = τ.root ↔ h x = θ.root) ∧
    ∀ (x : A) (hx : x ≠ τ.root) (hy : h x ≠ θ.root), h (τ.parent ⟨x, hx⟩) = θ.parent ⟨h x, hy⟩

/-- Theorem 1 of the question: the relation ≼ is total, any two trees are comparable. -/
theorem main : ∀ {A B : Type u} (τ : RTree A) (θ : RTree B), Embeds τ θ ∨ Embeds θ τ := by
  sorry

end OMA.S_mo_300457

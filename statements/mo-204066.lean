import Mathlib

/-!
# Logarithmic girth of a non-abelian Cayley graph

Source: https://mathoverflow.net/questions/204066 (Student, 27 April 2015).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> Can someone point out references (or explain!) which give techniques of being able to prove for
> any Cayley graph this property of having a girth logarithmic in size of the group? [...]
> Given a non-Abelian group proving that (1) there exists a set of generators with this property
> will possibly entail a totally different proof than proving that (2) any arbitrarily picked
> large enough symmetric generating set or (3) a symmetric generating set picked uniformly at
> random has this logarithmic girth property.

The upvoted answer (A. Valette) gives scenario (1) via Margulis' explicit construction
(G. A. Margulis, Combinatorica 2 (1982); see also the appendix of Davidoff-Sarnak-Valette):
in `SL(2, 𝔽_p)` the images of `A = [[1,2],[0,1]]` and `B = [[1,0],[2,1]]` and their inverses
give Cayley graphs whose girth is at least a constant times `log p`. This file states that
theorem.

Reading choices (for the reviewer):

* The family: for each prime `p`, the group `SL(2, ZMod p)` (Mathlib's
  `Matrix.SpecialLinearGroup`) with the symmetric set `gens p = {A, A⁻¹, B, B⁻¹}` reduced mod
  `p`, and the Cayley graph is Mathlib's `SimpleGraph.mulCayley (gens p)` (vertices `u ≠ v`
  adjacent when `u⁻¹ * v` or `v⁻¹ * u` lies in `gens p`).
* Girth at least `f` is stated as: every cycle (`Walk.IsCycle`) has length at least `f`.
  This is the same as `egirth ≥ f`, and avoids the `girth = 0` convention for acyclic graphs.
  (For `p = 2` both generators are the identity, the graph has no edges, and the bound is vacuous.)
* Logarithmic in the size of the group: the bound is `c * log |SL(2, ZMod p)|` with `c > 0`
  independent of `p`, where `|·|` is `Nat.card`.
* Only the lower bound is stated: it is the nontrivial content of Margulis' theorem (an
  `O(log |G|)` upper bound holds for every 4-regular graph by the Moore bound).
* Not formalized: scenarios (2) and (3) of the question, and the fact that `gens p` generates
  `SL(2, ZMod p)` for odd `p` (not needed for the girth bound).
-/

namespace OMA.S_mo_204066

/-- The image of `A = [[1,2],[0,1]]` in `SL(2, ZMod p)`. -/
def genA (p : ℕ) : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨!![1, 2; 0, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The image of `B = [[1,0],[2,1]]` in `SL(2, ZMod p)`. -/
def genB (p : ℕ) : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) :=
  ⟨!![1, 0; 2, 1], by simp [Matrix.det_fin_two_of]⟩

/-- Margulis' symmetric generating set `{A, A⁻¹, B, B⁻¹}` mod `p`. -/
def gens (p : ℕ) : Set (Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :=
  {genA p, (genA p)⁻¹, genB p, (genB p)⁻¹}

/-- Margulis (1982): there is `c > 0` such that for every prime `p`, every cycle in the Cayley
graph of `SL(2, ZMod p)` with respect to `{A, A⁻¹, B, B⁻¹}` has length at least
`c * log |SL(2, ZMod p)|`, i.e. these Cayley graphs have logarithmic girth. -/
theorem main : ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime →
    ∀ (v : Matrix.SpecialLinearGroup (Fin 2) (ZMod p))
      (w : (SimpleGraph.mulCayley (gens p)).Walk v v), w.IsCycle →
      c * Real.log (Nat.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod p))) ≤ w.length := by
  sorry

end OMA.S_mo_204066

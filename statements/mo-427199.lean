import Mathlib

/-!
# Hereditarily disconnected subspaces `H_D` of the Hilbert cube

Source: https://mathoverflow.net/questions/427199

A space is hereditarily disconnected if every connected subspace has at most one point, and
totally disconnected if any two distinct points are separated by a clopen set. Let `𝕀 = [0, 1]`
and `𝕀^{<ω} = ⋃_n 𝕀^n`. For a family `D = (D_s)_{s ∈ 𝕀^{<ω}}` of dense subsets of `𝕀` let
`H_D = {x ∈ 𝕀^ω : x(n) ∉ D_{x↾n} for every n}`, where `x↾n = (x(0), ..., x(n-1))`. Every `H_D` is
hereditarily disconnected. For `D_s = 𝕀 ∩ ℚ` it is `(𝕀 ∖ ℚ)^ω`, which is zero-dimensional, and the
post describes a family `D` for which `H_D` is not totally disconnected.

Question: is there a family `D` of dense subsets of `𝕀` such that `H_D` is not the union of
countably many totally disconnected subspaces? `main` states that there is one. A disproof shows
that every such `H_D` is a countable union of totally disconnected subspaces.

Formalization: `𝕀` is `unitInterval` and `𝕀^ω` is `ℕ → unitInterval` with the product topology.
Finite sequences are lists, `x↾n` is `List.ofFn (fun i : Fin n => x i)`, and `D_s` is `D s`, a
dense subset of `unitInterval`. Totally disconnected in the sense of the post (distinct points are
separated by clopen sets) is Mathlib's `TotallySeparatedSpace`, applied to each piece with its
subspace topology; Mathlib's `TotallyDisconnectedSpace` is hereditary disconnectedness. A
countable union is indexed by `ℕ`, and empty pieces are allowed.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_427199

def HD (D : List unitInterval → Set unitInterval) : Set (ℕ → unitInterval) :=
  {x | ∀ n : ℕ, x n ∉ D (List.ofFn fun i : Fin n => x i)}

theorem main : ∃ D : List unitInterval → Set unitInterval, (∀ s, Dense (D s)) ∧
    ¬ ∃ T : ℕ → Set (ℕ → unitInterval),
      (⋃ n, T n) = HD D ∧ ∀ n, TotallySeparatedSpace (T n) := by
  sorry

end OMA.S_mo_427199

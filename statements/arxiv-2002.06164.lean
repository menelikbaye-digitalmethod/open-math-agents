import Mathlib

/-!
# T-duality on decorated permutations shifts the number of anti-excedances by one

Source: https://arxiv.org/abs/2002.06164, Lemma (label `lem:hat`) with Definition (label
`hatmap`) (Tomasz Łukowski, Matteo Parisi and Lauren K. Williams, "The positive tropical
Grassmannian, the hypersimplex, and the m=2 amplituhedron")

The T-duality map sends a loopless decorated permutation `π = (a_1, ..., a_n)` (list notation)
on `[n]` to `π̂ = (a_n, a_1, ..., a_{n-1})`, that is `π̂(i) = π(i - 1)` with indices mod `n`,
where every fixed point of `π̂` is declared a loop. An anti-excedance of a decorated permutation
is a position `i` with `π(i) < i`, or `π(i) = i` and `i` a coloop. The lemma: `π ↦ π̂` is a
bijection between the loopless permutations on `[n]` with `k + 1` anti-excedances and the
coloopless permutations on `[n]` with `k` anti-excedances.

Encoding. In a loopless decorated permutation every fixed point is a coloop, and in a coloopless
one every fixed point is a loop, so in both cases the decoration is forced and the objects are
the plain permutations: a loopless one has the anti-excedances `{i | π i ≤ i}`, a coloopless one
`{i | π i < i}`. Positions are `Fin n` with `n = m + 1 ≥ 1` (position `i + 1` of the paper is
`i : Fin (m + 1)`, which does not change any comparison), and `π̂ = π * (finRotate n)⁻¹`, since
`finRotate n` sends `i` to `i + 1` mod `n`. (The definition in the paper also writes
`π̂ = π_0 ∘ π` with `π_0 = (n, 1, 2, ..., n - 1)`; stated here is the list form, which its
proof uses.) Stated are the count identity of the proof (the number of anti-excedances drops
by exactly one) and the bijection.

Credit: @yhay81

Not stated: the equivalent form for positroid cells of `Gr_{k+1,n}^{≥0}` and `Gr_{k,n}^{≥0}`, and
the paper's results on the hypersimplex and the `m = 2` amplituhedron.
-/

namespace OMA.S_arxiv_2002_06164

/-- The T-duality map `π̂(i) = π(i - 1)`, on permutations of `Fin n`. -/
def hat {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) := σ * (finRotate n)⁻¹

/-- The number of anti-excedances of a loopless decorated permutation (fixed points are
coloops). -/
def aeLoopless {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i => σ i ≤ i).card

/-- The number of anti-excedances of a coloopless decorated permutation (fixed points are
loops). -/
def aeColoopless {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i => σ i < i).card

theorem main : ∀ m : ℕ,
    (∀ σ : Equiv.Perm (Fin (m + 1)), aeColoopless (hat σ) + 1 = aeLoopless σ) ∧
    ∀ k : ℕ, Set.BijOn hat {σ : Equiv.Perm (Fin (m + 1)) | aeLoopless σ = k + 1}
      {τ | aeColoopless τ = k} := by
  sorry

end OMA.S_arxiv_2002_06164

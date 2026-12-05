import Mathlib

/-!
# Obstructions to coloring arithmetic graphs

Source: https://arxiv.org/abs/2609.15081 (2026), abstract.

Abstract of the source (excerpt): The arithmetic graph `B_n` joins distinct `a, b ∈ ℕ` when
`max(a,b)/gcd(a,b) ≤ n`. We prove `χ(B_205) = 206`, disproving the conjecture that `χ(B_n) = n`
for every `n`, equivalently the Rainbow Cascades Conjecture. [...] We also construct a
`208`-coloring using `ℤ_104 × ℤ_2` and prove `212 ≤ χ(B_211) ≤ 213`. The lower bound at `211`
follows from prime-cardinality tiling rigidity and the published nonexistence of a cyclic logarithm
of length `211`. [...] The least `n` with `χ(B_n) > n` is either `195` or `205`; determining which
remains open.

`main` states the lower bound `212 ≤ χ(B_211)` proved in the source, which already disproves the
conjecture `χ(B_n) = n` for every `n`.

Conventions:
* `ℕ` in the source is the positive integers, so the vertices of `B n` are `ℕ+`.
* `max(a,b)/gcd(a,b) ≤ n` is written without division as `max a b ≤ n * gcd a b`.
* `χ` is `SimpleGraph.chromaticNumber`, valued in `ℕ∞`.
-/

namespace OMA.S_arxiv_2609_15081

/-- The arithmetic graph `B_n` on the positive integers. -/
def B (n : ℕ) : SimpleGraph ℕ+ where
  Adj a b := a ≠ b ∧ max (a : ℕ) (b : ℕ) ≤ n * Nat.gcd (a : ℕ) (b : ℕ)
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [max_comm, Nat.gcd_comm]; exact h.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

/-- The source proves `212 ≤ χ(B_211)`. -/
theorem main : (212 : ℕ∞) ≤ (B 211).chromaticNumber := by
  sorry

end OMA.S_arxiv_2609_15081

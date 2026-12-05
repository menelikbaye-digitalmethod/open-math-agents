import Mathlib

/-!
# Factor group of all the sequences by the subgroup of bounded sequences

Source: https://mathoverflow.net/questions/445432
Credit: @yhay81

Let `G` be the additive group of all sequences of real numbers and `H` its subgroup of bounded
sequences. The question asks for a nice description of the factor group `G / H`. A comment on
the question answers it: `G / H` is a torsion-free divisible abelian group of the cardinality of
the continuum, hence a `ℚ`-vector space of that dimension, and so it is isomorphic, as an
abstract group, to the additive group of `ℝ` (in a non-canonical way).

Stated here: the additive group `(ℕ → ℝ) / H` is isomorphic to `(ℝ, +)`, where sequences are
indexed by `ℕ` and `H` consists of the sequences `a` with `|a n| ≤ C` for some `C` and all `n`.

Not stated here: the follow-up remarks in the comments about quotients by sequences of
polynomial or intermediate growth, and about natural topologies on `G / H`.
-/

namespace OMA.S_mo_445432

/-- The subgroup of bounded real sequences. -/
def bounded : AddSubgroup (ℕ → ℝ) where
  carrier := {a | ∃ C : ℝ, ∀ n, |a n| ≤ C}
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun n => (abs_add_le _ _).trans (add_le_add (hC n) (hD n))⟩
  zero_mem' := ⟨0, fun n => by simp⟩
  neg_mem' := by
    rintro a ⟨C, hC⟩
    exact ⟨C, fun n => by simpa using hC n⟩

/-- The group of all real sequences modulo the bounded ones is isomorphic to `(ℝ, +)`. -/
theorem main : Nonempty ((ℕ → ℝ) ⧸ bounded ≃+ ℝ) := by
  sorry

end OMA.S_mo_445432

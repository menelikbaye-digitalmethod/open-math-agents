import Mathlib

/-!
# Rota's basis conjecture over a fixed field

Dominic van der Zypen asks whether the conjecture for vector spaces over a
fixed field implies it over every field, naming the reals and the field with
two elements. We record the two proposed implications separately.

Source: https://mathoverflow.net/questions/265679
Formalization: @alexwcraig (Codex)
Row-permutation formulation: https://gowers.wordpress.com/2017/02/24/timothy-chow-starts-polymath12/
-/

namespace OMA.S_mo_265679

universe u

/-- Rota's basis conjecture over `K`. We use the coordinate space `Fin n → K`:
any space with an `n`-element basis is linearly equivalent to it. Each row
gets its own permutation, and the same permutations must work for all columns. -/
def RotaOver (K : Type u) [Field K] : Prop :=
  ∀ (n : ℕ) (row : Fin n → Module.Basis (Fin n) K (Fin n → K)),
    ∃ perm : Fin n → Equiv.Perm (Fin n), ∀ j : Fin n,
      ∃ col : Module.Basis (Fin n) K (Fin n → K),
        ∀ i : Fin n, col i = row i (perm i j)

/-- An affirmative answer for each of the two fields named in the question. -/
theorem main :
    (RotaOver ℝ → ∀ (K : Type u) [Field K], RotaOver K) ∧
    (RotaOver (ZMod 2) → ∀ (K : Type u) [Field K], RotaOver K) := by
  sorry

end OMA.S_mo_265679

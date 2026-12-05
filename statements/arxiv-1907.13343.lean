import Mathlib

/-!
# Fractal classes of matroids

Source: https://arxiv.org/abs/1907.13343, Definition 1.1 and Conjecture 1.2.
Credit: @xdaybreakerx
-/

namespace OMA.S_arxiv_1907_13343

/-- Any representation on at most (n) elements can be placed in (K^n). Independence is
tested on subsets of the ground set, which may be smaller than the ambient type for a minor. -/
def representable (K : Type*) [Field K] {n : ℕ} (M : Matroid (Fin n)) : Prop :=
  ∃ v : Fin n → Fin n → K, ∀ I : Set (Fin n), I ⊆ M.E →
    (M.Indep I ↔ LinearIndependent K (fun i : I => v i))

/-- An excluded minor is outside the class and all of its proper minors are in the class. -/
def excludedMinor (K : Type*) [Field K] {n : ℕ} (M : Matroid (Fin n)) : Prop :=
  ¬ representable K M ∧
    ∀ N : Matroid (Fin n), N.IsStrictMinor M → representable K N

/-- Count the isomorphism classes on an (n)-element ground set. Permutations of
the full ground set implement matroid isomorphism through Mathlib's relabeling map. -/
noncomputable def classCount (n : ℕ) (P : Matroid (Fin n) → Prop) : ℕ :=
  Nat.card (Quot fun M N : {M : Matroid (Fin n) // M.E = Set.univ ∧ P M} =>
    ∃ e : Equiv.Perm (Fin n), M.val.mapEquiv e = N.val)

/-- Mayhew, Newman and Whittle's conjecture for representability over an infinite field. -/
theorem main : ∀ (K : Type*) [Field K] [Infinite K],
    Filter.Tendsto
      (fun n : ℕ =>
        let m := classCount n (representable K)
        let x := classCount n (excludedMinor K)
        (x : ℝ) / ((m : ℝ) + (x : ℝ)))
      Filter.atTop (nhds (1 : ℝ)) := by
  sorry

end OMA.S_arxiv_1907_13343

import OMAStatements.S_oeis_a388408

-- Reduction oeis-a388408.R1 of A388408: Numbers k such that 128 * 3^k + 1 is prime.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The conjecture is that k = 2 is the only k for which 128 * 3^k + 1 and 128 * 3^k - 1 are
-- both prime, i.e. the only twin-prime centre of the form 2^7 * 3^k. The split is the usual
-- witness/exclusion seam: H2 is the finite half, that k = 2 really is such a k, and is proved
-- here; H1 is the open half, that no other k is. The OEIS entry sketches a covering system
-- for H1 and reports a search to k = 254000.

namespace OMA.R_oeis_a388408_R1

/-- The open half: no `k` other than 2 gives a twin pair `128 * 3^k ± 1`. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≠ 2 →
    ¬ (_root_.OMA.S_oeis_a388408.IsTerm k ∧ _root_.OMA.S_oeis_a388408.IsTermMinus k)

/-- The finite half: `k = 2` does, i.e. 1153 and 1151 are both prime. -/
def H2 : Prop :=
  _root_.OMA.S_oeis_a388408.IsTerm 2 ∧ _root_.OMA.S_oeis_a388408.IsTermMinus 2

/-- H2 is a finite check. -/
lemma h2_true : H2 := by
  constructor
  · show Nat.Prime (128 * 3 ^ 2 + 1)
    norm_num
  · show Nat.Prime (128 * 3 ^ 2 - 1)
    norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a388408.main := by
  intro h1 h2
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · intro hk
    by_contra hne
    exact h1 k hne hk
  · rintro rfl
    exact h2

end OMA.R_oeis_a388408_R1

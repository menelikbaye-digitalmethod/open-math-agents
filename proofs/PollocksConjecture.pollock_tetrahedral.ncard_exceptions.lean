import FormalConjectures.Wikipedia.PollocksConjecture

/-!
Shortened version of the proof by @Genbox (the incumbent, credited there as the solver).

Argument. `s B t n` is the bitwise or of the shifts of `B` by `t k`, `k < n`; applying it four times with
`t = tetrahedral`, `n = 127` gives a mask of the sums of four tetrahedral numbers, so its complement `M` below `2 ^ 343868`
is the mask of the exceptions up to 343867 (lemma `v`). The function `g` reads off the set bits of `M` from
the top using `Nat.log 2`, so the list of 241 exceptions is not written out; the kernel checks that `M` is the or of the
bits `g 0, ..., g 240` and that these are 241 distinct numbers. Hence exactly 241 exceptions are at most 343867,
and 343867 is one of them; both directions then follow by comparing the set with its part in `Set.Iic 343867`.

Reused from the incumbent by @Genbox: the mask `sOr` and its `testBit` lemma (here `s`, `u`), the four-fold
iteration with bound 127, the bound on tetrahedral indices by `gcongr`, the membership characterisation through
`![a, b, c, d]` and `Fin.sum_univ_four`, the single `decide +kernel` comparison of the complement with a mask of the
exceptions, the kernel check that there are 241 of them, and the final two directions (monotonicity of membership, and
`Set.eq_of_subset_of_ncard_le` with `Set.finite_of_ncard_ne_zero`). New: no explicit list, the exceptions are computed
by `g`; one mask function serves both purposes; and the intersection with `Set.Iic` merges the final facts.
-/

open PollocksConjecture Nat Set

def s (B : ℕ) (t : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => s B t k ||| B <<< t k

theorem u B t n N : (s B t n).testBit N ↔ ∃ k < n, t k ≤ N ∧ B.testBit (N - t k) := by
  induction n <;> simp [s, *]; grind

def M n := 2 ^ (n + 1) - ((s · tetrahedral 127)^[4] 1 % 2 ^ (n + 1) + 1)

theorem v n N (_ : n ≤ 343867) : (M n).testBit N ↔ N ≤ n ∧ N ∈ NotSumOfFourTetrahedral := by
  rw [M, testBit_two_pow_sub_succ (mod_lt _ (by simp))]
  simp
  intro q
  simp [q.not_gt, u, testBit_one_eq_true_iff_self_eq_zero, Nat.sub_eq_zero_iff_le, -Bool.not_eq_true, ← Bool.not_eq_true, NotSumOfFourTetrahedral, Fin.sum_univ_four]
  have t x (_ : tetrahedral x ≤ n) : x < 127 := by
    by_contra
    have : 127 * 128 * 129 / 6 ≤ tetrahedral x := by unfold tetrahedral; gcongr <;> omega
    omega
  exact ⟨fun h f _ => by
    refine (h (f 0) ?_ ?_ (f 1) ?_ ?_ (f 2) ?_ ?_ (f 3) ?_ ?_).not_ge ?_ <;> (try apply t) <;> omega,
    fun h a _ _ b _ _ c _ _ d _ _ => by
    have := h ![a, b, c, d]
    simp at this
    omega⟩

def g k := log 2 ((fun m => m - 2 ^ log 2 m)^[k] (M 343867))

theorem OMA.solution : type_of% @PollocksConjecture.pollock_tetrahedral.ncard_exceptions := by
  have h : Iic 343867 ∩ NotSumOfFourTetrahedral = ((Finset.range 241).image g : Finset ℕ) := by
    ext N
    have i := u 1 g 241 N
    rw [← (by decide +kernel : M 343867 = s 1 g 241), v _ _ le_rfl] at i
    simpa [testBit_one_eq_true_iff_self_eq_zero, Nat.sub_eq_zero_iff_le, ← le_antisymm_iff] using i
  have c := (congrArg ncard h).trans <| (ncard_coe_finset _).trans (by decide +kernel : _ = 241)
  exact ⟨fun h => by rwa [inter_eq_right.2] at c; exact h.2, fun d => ⟨(h.ge (Finset.mem_coe.2 (by decide +kernel))).2,
    inter_eq_right.1 (eq_of_subset_of_ncard_le inter_subset_right (d.trans c.symm).le (finite_of_ncard_ne_zero (by omega)))⟩⟩

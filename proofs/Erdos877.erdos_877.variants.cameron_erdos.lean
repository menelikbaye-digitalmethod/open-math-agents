import FormalConjectures.ErdosProblems.«877»

/-! Erdős Problem 877, lower bound `2 ^ (n / 4) < fm n` (Cameron and Erdős [CaEr90]).

Argument. Write `n = 20 + r + 4q` with `r < 4` and `k = q + 5`. For `s` in `{k, k + 1}` fix `s ∈ M`
and, for every `x` in an interval just above `2s`, choose exactly one of `x`, `x + s` (the set `T` of
the `x` chosen decides). All chosen elements exceed `2s`, so such a seed is sum-free, and it extends to
a maximal sum-free `M` from which `T = M ∩ (2s, 2s + l]` is recovered, as `s ∈ M` forbids both `x` and `x + s`.
Taking `s = k`, `l = k` gives `2 ^ k` sets containing `k`. Taking `s = k + 1`, `l = k + r - 3` with `3s`
also placed in the seed gives `2 ^ l - 1` (nonempty `T`) sets not containing `k`: if `x = min T` and `k ∈ M`,
then `x - 1 + s = x + k` lies in `M`, contradicting sum-freeness. The total exceeds `2 ^ (n / 4)`.

Reused from the previous proof (the incumbent solution in this repository): the general scheme of
encoding subsets `T` as one-from-each-pair choices, extending each seed to a maximal sum-free set
with `Finset.exists_le_maximal`, recovering `T` from the extension by sum-freeness, combining two families
whose overlap is controlled by an argument on the minimum of `T`, the use of `isSumFree_iff`, and the final
reduction to fourth powers (`lt_of_pow_lt_pow_left₀ 4`, `rpow_mul_natCast`, `rpow_natCast`, the `n % 4` case
split with `2 ^ q` factored out). New here: the pairs `x`, `x + s` in place of pairs of odd numbers with an
even sum, the disjoint split by `k ∈ M`, and one surjection count in place of choice, injectivity and
inclusion-exclusion. -/
open Filter Erdos877 Finset Real

theorem OMA.solution : type_of% @Erdos877.erdos_877.variants.cameron_erdos := by
  classical
  refine eventually_atTop.2 ⟨20, fun n _ => ?_⟩
  obtain ⟨q, r, hr, hn⟩ : ∃ q r, r < 4 ∧ 20 + r + q * 4 = n := ⟨n / 4 - 5, n % 4, by omega⟩
  let I s l := Ioc (2 * s) (2 * s + l)
  have key s d l T (h : 0 < s ∧ d < 2 ∧ l < s + d ∧ 3 * s + l ≤ n) (hT : T ⊆ I s l) :
      ∃ M, IsMaximalSumFree n M ∧ s ∈ M ∧ M ∩ I s l = T ∧ ∀ t ∉ T, 2 * s + d ≤ t → t ≤ 2 * s + l → t + s ∈ M := by
    obtain ⟨M, hB, hM, hm⟩ := ((Icc 1 n).powerset.filter fun A : Finset ℕ => IsSumFree (A : Set ℕ)).exists_le_maximal
      (a := (Icc 1 n).filter fun y => y = s ∨ y ∈ T ∨ 3 * s + d ≤ y ∧ y ≤ 3 * s + l ∧ y - s ∉ T) (by
        simp [I, isSumFree_iff, subset_iff] at *
        grind)
    simp at hM
    have hs : s ∈ M := hB (by simp; omega)
    refine ⟨M, ⟨hM.1, hM.2, fun A _ _ h => h.antisymm (hm (by simp [*]) h)⟩, hs, ?_, fun t _ _ _ => hB (by simp [*]; omega)⟩
    ext x
    have := @hT x
    have := @hB x
    have := @hB (s + x)
    have := isSumFree_iff.1 hM.2 s hs x
    simp [I] at *
    grind
  have h : _ ≤ fm n := card_le_card_of_surjOn (t := (I (q + 5) (q + 5)).powerset.disjSum ((I (q + 6) (q + 2 + r)).powerset.erase ∅))
    (fun M => if q + 5 ∈ M then .inl (M ∩ I (q + 5) (q + 5)) else .inr (M ∩ I (q + 6) (q + 2 + r))) (by
      rintro (T | T) hT <;> simp at hT
      · obtain ⟨M, hM, hs, hi, -⟩ := key (q + 5) 1 _ T (by omega) hT
        exact ⟨M, by simp [hM, hM.1], by simp [hs, hi]⟩
      · obtain ⟨M, hM, hs, hi, ht⟩ := key (q + 6) 0 _ T (by omega) hT.2
        obtain ⟨x, hx, hm⟩ := T.exists_minimal (nonempty_iff_ne_empty.2 hT.1)
        have := mem_Ioc.1 (hT.2 hx)
        have := ht (x - 1) (by grind) (by omega) (by omega)
        have := isSumFree_iff.1 hM.2.1 x (by grind) (q + 5)
        exact ⟨M, by simp [hM, hM.1], by simp [hi]; grind⟩)
  simp [I, pow_add] at h
  refine lt_of_pow_lt_pow_left₀ 4 (by simp) ?_
  rw [← rpow_mul_natCast zero_le_two, show (n / 4 * (4 : ℕ) : ℝ) = n by ring, rpow_natCast]
  norm_cast
  refine (Nat.pow_le_pow_left (?_ : (31 + 4 * 2 ^ r) * 2 ^ q ≤ _) 4).trans_lt' ?_
  · have := q.two_pow_pos
    interval_cases r <;> omega
  · rw [← hn, mul_pow, pow_add, pow_mul]
    gcongr
    interval_cases r <;> simp

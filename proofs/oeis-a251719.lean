import OMAStatements.S_oeis_a251719
import Mathlib

/-!
Proof of the conditional claim on OEIS A251719. Write `f = A250474`. Assuming `f` is strictly
increasing on `n ≥ 1`, and using `f 1 = 4` (computed), `a m = j` for `j ≥ 1` holds exactly when
`m < f j` and `f k ≤ m` for all `1 ≤ k < j`; by monotonicity the second condition is
`f (j - 1) ≤ m` when `j ≥ 2`. So the indices `m` with `a m = n` (for `n ≥ 2`) form the interval
`[f (n - 1), f n)`, and everything follows.
-/

namespace OMA.A251719Proof

open OMA.S_oeis_a251719

theorem f_one : A250474 1 = 4 := by
  rw [A250474, prime, show 1 - 1 = 0 from rfl, Nat.nth_prime_zero_eq_two]; decide

/-- Characterization of `a m = j` through the least-element property of `sInf`. -/
theorem a_eq_iff (m j : ℕ) (hj : 1 ≤ j) :
    a m = j ↔ m < A250474 j ∧ ∀ k, 1 ≤ k → k < j → A250474 k ≤ m := by
  constructor
  · intro h
    have hne : ({k : ℕ | 1 ≤ k ∧ m < A250474 k} : Set ℕ).Nonempty := by
      by_contra hn
      rw [Set.not_nonempty_iff_eq_empty] at hn
      have : a m = 0 := by rw [a, hn, Nat.sInf_empty]
      omega
    have hmem := Nat.sInf_mem hne
    rw [← a, h] at hmem
    refine ⟨hmem.2, fun k hk1 hk2 => ?_⟩
    by_contra hlt
    have : a m ≤ k := Nat.sInf_le ⟨hk1, by omega⟩
    omega
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · exact Nat.sInf_le ⟨hj, h1⟩
    · refine le_csInf ⟨j, hj, h1⟩ ?_
      rintro k ⟨hk1, hk2⟩
      by_contra hlt
      exact absurd (h2 k hk1 (by omega)) (by omega)

theorem mono (hf : ∀ n, 1 ≤ n → A250474 n < A250474 (n + 1)) :
    ∀ i j, 1 ≤ i → i ≤ j → A250474 i ≤ A250474 j := by
  intro i j hi hij
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact ih.trans (hf j (by omega)).le

/-- With monotone `f`, `a m = j` (for `j ≥ 2`) iff `f (j-1) ≤ m < f j`. -/
theorem a_eq_iff' (hf : ∀ n, 1 ≤ n → A250474 n < A250474 (n + 1)) (m j : ℕ) (hj : 2 ≤ j) :
    a m = j ↔ A250474 (j - 1) ≤ m ∧ m < A250474 j := by
  rw [a_eq_iff m j (by omega)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2 (j - 1) (by omega) (by omega), h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun k hk1 hk2 => (mono hf k (j - 1) hk1 (by omega)).trans h1⟩

end OMA.A251719Proof

open OMA.S_oeis_a251719 OMA.A251719Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a251719.main := by
  intro hf
  have f1 := f_one
  have a_small : ∀ m, m < 4 → a m = 1 := fun m hm =>
    (a_eq_iff m 1 le_rfl).2 ⟨by omega, fun k hk1 hk2 => by omega⟩
  -- `a (f n) = n + 1` for `n ≥ 1`
  have hit : ∀ n, 1 ≤ n → a (A250474 n) = n + 1 := fun n hn =>
    (a_eq_iff' hf _ (n + 1) (by omega)).2 ⟨by simp, hf n hn⟩
  refine ⟨⟨?_, ?_⟩, ⟨a_small 1 (by omega), a_small 2 (by omega), a_small 3 (by omega), ?_⟩, ?_⟩
  · intro n _
    have hgrow : ∀ j, 1 ≤ j → j + 3 ≤ A250474 j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => omega
      | succ j hj ih => have := hf j hj; omega
    have hne : ({k : ℕ | 1 ≤ k ∧ n + 1 < A250474 k} : Set ℕ).Nonempty :=
      ⟨n + 2, by omega, by have := hgrow (n + 2) (by omega); omega⟩
    have hmem : 1 ≤ a (n + 1) ∧ n + 1 < A250474 (a (n + 1)) := Nat.sInf_mem hne
    exact Nat.sInf_le ⟨hmem.1, by omega⟩
  · intro m hm
    rcases Nat.lt_or_ge m 2 with h | h
    · exact ⟨1, le_rfl, by rw [a_small 1 (by omega)]; omega⟩
    · have := mono hf 1 (m - 1) le_rfl (by omega)
      refine ⟨A250474 (m - 1), by omega, ?_⟩
      rw [hit (m - 1) (by omega)]
      omega
  · intro n hn
    refine ⟨hit n hn, fun m _ hm h => ?_⟩
    rw [a_eq_iff' hf m (n + 1) (by omega)] at h
    simp at h
    omega
  · intro n hn
    have hset : {m : ℕ | 1 ≤ m ∧ a m = n} = ↑(Finset.Ico (A250474 (n - 1)) (A250474 n)) := by
      ext m
      simp only [Finset.coe_Ico, Set.mem_Ico]
      change 1 ≤ m ∧ a m = n ↔ _
      rw [a_eq_iff' hf m n hn]
      have := mono hf 1 (n - 1) le_rfl (by omega)
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨by omega, h⟩
    rw [hset, Set.ncard_coe_finset, Nat.card_Ico, A251723, show n - 1 + 1 = n by omega]
    have := hf (n - 1) (by omega)
    rw [show n - 1 + 1 = n by omega] at this
    push_cast [this.le]
    ring

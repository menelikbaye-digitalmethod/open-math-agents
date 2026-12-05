import OMAStatements.S_oeis_a353075
import Mathlib

-- Reduction oeis-a353075.R1 of A353075: a(1) = 1, a(2) = 2; for n > 2, a(n) is the smallest positive number that has not appeared that shares a factor with a(n-1) * a(n-2
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
`main` proves everything except surjectivity:
* the greedy step is always defined. The two newest terms `x ≠ y` are positive, so
  `M = x * y + |x - y| ≥ 2`, and `M * (sum + 1)` is an admissible candidate (`adm_nonempty`). Hence
  `next` picks a positive number not used before (`next_spec`, `terms_inv`);
* hence every term is positive and the terms are distinct (`a_pos`, `a_inj`), which gives
  `Set.MapsTo` and `Set.InjOn`.
Surjectivity is split at 30. `H1`: every `m ≤ 30` occurs; numerically all of them occur among the
first 96 terms. `H2`: every `m > 30` occurs, which is the open part.
-/

namespace OMA.R_oeis_a353075_R1

open OMA.S_oeis_a353075

/-- The finite range of the permutation claim: every `m` in `[1, 30]` occurs. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → m ≤ 30 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- The open tail of the permutation claim: every `m > 30` occurs. -/
def H2 : Prop := ∀ m : ℕ, 30 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- Two distinct positive numbers give `x * y + |x - y| ≥ 2`. -/
theorem key_ge_two {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    2 ≤ x * y + Int.natAbs ((x : ℤ) - y) := by
  have h : 2 ≤ x * y := by
    rcases Nat.lt_or_ge x 2 with h | h
    · have hx1 : x = 1 := by omega
      subst hx1
      omega
    · nlinarith
  omega

/-- When the key value is at least `2`, the candidate set of `next` is nonempty. -/
theorem adm_nonempty (l : List ℕ)
    (h2 : 2 ≤ l.getD 0 0 * l.getD 1 0 + Int.natAbs ((l.getD 0 0 : ℤ) - l.getD 1 0)) :
    {k : ℕ | 0 < k ∧ k ∉ l ∧
      1 < Nat.gcd k (l.getD 0 0 * l.getD 1 0 + Int.natAbs ((l.getD 0 0 : ℤ) - l.getD 1 0))}.Nonempty := by
  set M := l.getD 0 0 * l.getD 1 0 + Int.natAbs ((l.getD 0 0 : ℤ) - l.getD 1 0) with hM
  refine ⟨M * (l.sum + 1), ?_, ?_, ?_⟩
  · have : 0 < l.sum + 1 := by omega
    positivity
  · intro hmem
    have h1 := List.le_sum_of_mem hmem
    have h3 : 2 * (l.sum + 1) ≤ M * (l.sum + 1) := Nat.mul_le_mul_right _ h2
    omega
  · rw [Nat.gcd_eq_right (Dvd.intro _ rfl)]
    omega

theorem next_spec (l : List ℕ)
    (h2 : 2 ≤ l.getD 0 0 * l.getD 1 0 + Int.natAbs ((l.getD 0 0 : ℤ) - l.getD 1 0)) :
    0 < next l ∧ next l ∉ l ∧
      1 < Nat.gcd (next l) (l.getD 0 0 * l.getD 1 0 + Int.natAbs ((l.getD 0 0 : ℤ) - l.getD 1 0)) := by
  unfold next
  exact Nat.sInf_mem (adm_nonempty l h2)

theorem terms_succ (k : ℕ) : terms (k + 1) = next (terms k) :: terms k := rfl

/-- The invariant: no repetitions, positive entries, `k + 2` entries. -/
theorem terms_inv (k : ℕ) :
    (terms k).Nodup ∧ (∀ z ∈ terms k, 0 < z) ∧ (terms k).length = k + 2 := by
  induction k with
  | zero => simp [terms]
  | succ k ih =>
    obtain ⟨hnd, hpos, hlen⟩ := ih
    have h2 : 2 ≤ (terms k).getD 0 0 * (terms k).getD 1 0 +
        Int.natAbs (((terms k).getD 0 0 : ℤ) - (terms k).getD 1 0) := by
      have hdec : ∃ x y t, terms k = x :: y :: t := by
        rcases hk : terms k with _ | ⟨x, _ | ⟨y, t⟩⟩
        · rw [hk] at hlen; simp at hlen
        · rw [hk] at hlen; simp at hlen
        · exact ⟨x, y, t, rfl⟩
      obtain ⟨x, y, t, ht⟩ := hdec
      rw [ht] at hnd hpos ⊢
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      have hx := hpos x (by simp)
      have hy := hpos y (by simp)
      have hxy : x ≠ y := by
        intro e
        subst e
        simp at hnd
      exact key_ge_two hx hy hxy
    have hs := next_spec (terms k) h2
    refine ⟨?_, ?_, ?_⟩
    · rw [terms_succ]
      exact List.nodup_cons.mpr ⟨hs.2.1, hnd⟩
    · intro z hz
      rw [terms_succ] at hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hs.1
      · exact hpos z hz
    · rw [terms_succ, List.length_cons, hlen]

theorem terms_rev_succ (k : ℕ) :
    (terms (k + 1)).reverse = (terms k).reverse ++ [next (terms k)] := by
  rw [terms_succ, List.reverse_cons]

theorem rev_getD_succ (k i : ℕ) (h : i < k + 2) :
    (terms (k + 1)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  rw [terms_rev_succ, List.getD_append _ _ _ _
    (by rw [List.length_reverse, (terms_inv k).2.2]; exact h)]

theorem rev_getD_le (k K i : ℕ) (hk : k ≤ K) (h : i < k + 2) :
    (terms K).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  induction K with
  | zero =>
    have : k = 0 := by omega
    rw [this]
  | succ K ih =>
    rcases Nat.lt_or_ge K k with hK | hK
    · have : k = K + 1 := by omega
      rw [this]
    · rw [rev_getD_succ K i (by omega), ih hK]

theorem a_eq (n K : ℕ) (hn : 1 ≤ n) (hK : n ≤ K) : a n = (terms K).reverse.getD (n - 1) 0 := by
  unfold a
  rw [if_neg (by omega), rev_getD_le n K (n - 1) hK (by omega)]

theorem getD_mem_rev (K i : ℕ) (h : i < K + 2) : (terms K).reverse.getD i 0 ∈ terms K := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse, (terms_inv K).2.2]; exact h)]
  exact List.mem_reverse.mp (List.getElem_mem _)

theorem a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  rw [a_eq n n hn le_rfl]
  exact (terms_inv n).2.1 _ (getD_mem_rev n (n - 1) (by omega))

theorem a_inj (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  set K := max i j
  rw [a_eq i K hi (by omega), a_eq j K hj (by omega)] at h
  have hlen : (terms K).reverse.length = K + 2 := by
    rw [List.length_reverse, (terms_inv K).2.2]
  have hiK : i - 1 < (terms K).reverse.length := by rw [hlen]; omega
  have hjK : j - 1 < (terms K).reverse.length := by rw [hlen]; omega
  rw [List.getD_eq_getElem _ _ hiK, List.getD_eq_getElem _ _ hjK] at h
  have hnd : (terms K).reverse.Nodup := List.nodup_reverse.mpr (terms_inv K).1
  have := (List.Nodup.getElem_inj_iff hnd).mp h
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353075.main := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    exact a_pos n hn
  · intro i hi j hj h
    exact a_inj i j hi hj h
  · intro m hm
    have hm1 : 1 ≤ m := hm
    rcases Nat.lt_or_ge 30 m with h | h
    · obtain ⟨n, hn, e⟩ := h2 m h
      exact ⟨n, hn, e⟩
    · obtain ⟨n, hn, e⟩ := h1 m hm1 h
      exact ⟨n, hn, e⟩

end OMA.R_oeis_a353075_R1

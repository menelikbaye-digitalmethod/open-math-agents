import OMAStatements.S_oeis_a073842
import Mathlib

/-!
Proof that A073842 is a rearrangement of the positive integers.

Following Franklin T. Adams-Watters, let `f` be the involution with `f (m^(2^k)) = m^(2^(k+1))`
for even `k` and `m^(2^(k-1))` for odd `k`, `m` not a square, defined here by recursion on
`Nat.sqrt`. By strong induction the earlier terms `a(1), ..., a(n-1)` are `f 1, ..., f (n-1)`,
so a value `r` is used iff `f r < n`. Every root `r` of `n` other than `f n` has `f r < n`,
hence is used; so the greedy step returns `f n`, either as the only free root or, when no root
is free, as the power `n^2`. An involution of the positive integers is a bijection.
-/


namespace OMA.A073842Proof

open OMA.S_oeis_a073842

/-- Adams-Watters's closed form of A073842: either `n * n` or the square root of `n`. -/
def f (n : ℕ) : ℕ :=
  if h : n ≤ 1 then n
  else if Nat.sqrt n * Nat.sqrt n = n then
    (if f (Nat.sqrt n) = n then Nat.sqrt n else n * n)
  else n * n
termination_by n
decreasing_by exact Nat.sqrt_lt_self (by omega)

theorem f_eq (n : ℕ) : f n = if n ≤ 1 then n
    else if Nat.sqrt n * Nat.sqrt n = n then
      (if f (Nat.sqrt n) = n then Nat.sqrt n else n * n)
    else n * n := by
  rw [f]; simp only [dite_eq_ite]

theorem f_le_one {n : ℕ} (h : n ≤ 1) : f n = n := by
  rw [f_eq]; simp [h]

theorem f_sq {s : ℕ} (hs : 2 ≤ s) :
    f (s * s) = if f s = s * s then s else s * s * (s * s) := by
  rw [f_eq (s * s)]
  have h1 : ¬ s * s ≤ 1 := by nlinarith
  rw [if_neg h1, Nat.sqrt_eq, if_pos rfl]

theorem f_nonsq {n : ℕ} (h1 : 2 ≤ n) (h2 : ∀ s, s * s ≠ n) : f n = n * n := by
  rw [f_eq, if_neg (by omega), if_neg (h2 _)]

/-- Every `n ≥ 2` is either a non-square or `s * s` with `s ≥ 2`. -/
theorem cases_sq (n : ℕ) (h : 2 ≤ n) : (∀ s, s * s ≠ n) ∨ ∃ s, 2 ≤ s ∧ s * s = n := by
  by_cases hs : ∃ s, s * s = n
  · right
    obtain ⟨s, rfl⟩ := hs
    refine ⟨s, ?_, rfl⟩
    by_contra hc
    interval_cases s <;> omega
  · left; push_neg at hs; exact hs

/-- For `n ≥ 2`, `f n` is `n * n` or a square root of `n` that is at least 2. -/
theorem f_shape (n : ℕ) (h : 2 ≤ n) : f n = n * n ∨ (2 ≤ f n ∧ f n * f n = n) := by
  rcases cases_sq n h with hn | ⟨s, hs, rfl⟩
  · left; exact f_nonsq h hn
  · rw [f_sq hs]
    split_ifs
    · right; exact ⟨hs, rfl⟩
    · left; rfl

theorem f_invol (n : ℕ) : f (f n) = n := by
  by_cases h : n ≤ 1
  · rw [f_le_one h, f_le_one h]
  push_neg at h
  rcases cases_sq n h with hn | ⟨s, hs, rfl⟩
  · rw [f_nonsq h hn, f_sq h, f_nonsq h hn, if_pos rfl]
  · rw [f_sq hs]
    by_cases hfs : f s = s * s
    · rw [if_pos hfs, hfs]
    · rw [if_neg hfs]
      have h2 : 2 ≤ s * s := by nlinarith
      rw [f_sq h2, if_pos]
      rw [f_sq hs, if_neg hfs]

theorem f_pos {n : ℕ} (h : 1 ≤ n) : 1 ≤ f n := by
  by_cases h1 : n ≤ 1
  · rw [f_le_one h1]; exact h
  · rcases f_shape n (by omega) with h2 | ⟨h2, _⟩
    · rw [h2]; nlinarith
    · omega

/-- A root `r ≠ f n` of `n` was produced earlier: `f r < n`. -/
theorem root_lt {n r j : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) (hrn : r ≠ n) (hj : r ^ j = n)
    (hne : r ≠ f n) : f r < n := by
  have hr2 : 2 ≤ r := by
    by_contra hc
    have : r = 1 := by omega
    subst this; simp at hj; omega
  have hj2 : 2 ≤ j := by
    by_contra hc
    interval_cases j <;> simp at hj <;> omega
  have hrr : r * r ≤ n := by
    rw [← hj]
    calc r * r = r ^ 2 := by ring
      _ ≤ r ^ j := Nat.pow_le_pow_right (by omega) hj2
  rcases f_shape r hr2 with h | ⟨h1, h2⟩
  · rw [h]
    rcases lt_or_eq_of_le hrr with h3 | h3
    · exact h3
    · exfalso
      apply hne
      rw [← h3, f_sq hr2, if_pos h]
  · have : f r < r := by nlinarith
    have : r < n := by
      have : r < r * r := by nlinarith
      omega
    omega

/-- The general first-hit lemma for `find?` over `List.range`. -/
theorem find_range (p : ℕ → Bool) (m x : ℕ) (hx : x < m) (hp : p x = true)
    (hlt : ∀ y < x, p y = false) : (List.range m).find? p = some x := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.find?_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | h
    · rw [ih h]; rfl
    · subst h
      have : (List.range x).find? p = none := by
        rw [List.find?_eq_none]
        intro y hy
        simp only [List.mem_range] at hy
        simp [hlt y hy]
      rw [this]; simp [hp]

def pre (n : ℕ) : List ℕ := (List.range n).map (fun i => f (i + 1))

theorem mem_pre {n r : ℕ} (hr : 1 ≤ r) : r ∈ pre n ↔ f r ≤ n := by
  simp only [pre, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [f_invol]; omega
  · intro h
    have := f_pos hr
    refine ⟨f r - 1, by omega, ?_⟩
    rw [show f r - 1 + 1 = f r by omega, f_invol]

theorem next_pre (n : ℕ) (hn : 1 ≤ n) : next n (pre (n - 1)) = f n := by
  unfold next
  by_cases h1 : n = 1
  · subst h1; simp [f_le_one]
  rw [if_neg h1]
  have hn2 : 2 ≤ n := by omega
  rcases f_shape n hn2 with hf | ⟨hf1, hf2⟩
  · -- no root is free; the square is
    have hnone : (List.range (n + 1)).find? (fun r =>
        decide (1 ≤ r ∧ r ≠ n ∧ (∃ j < n + 1, r ^ j = n) ∧ r ∉ pre (n - 1))) = none := by
      rw [List.find?_eq_none]
      intro r _
      simp only [decide_eq_true_eq, not_and, not_not]
      rintro hr hrn ⟨j, _, hj⟩
      rw [mem_pre hr]
      have : r ≠ f n := by
        rw [hf]
        intro h
        have : r ≤ n := by
          rcases Nat.eq_zero_or_pos j with h0 | h0
          · subst h0; simp at hj; omega
          · rw [← hj]; exact Nat.le_self_pow (by omega) r
        nlinarith
      have := root_lt hn2 hr hrn hj this
      omega
    rw [hnone]
    have hsome : (List.range (n + 2)).find? (fun k => decide (2 ≤ k ∧ n ^ k ∉ pre (n - 1)))
        = some 2 := by
      apply find_range _ _ _ (by omega)
      · simp only [decide_eq_true_eq]
        refine ⟨le_rfl, ?_⟩
        have hpos : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
        rw [mem_pre hpos, show n ^ 2 = n * n by ring, ← hf, f_invol]
        omega
      · intro y hy
        simp only [decide_eq_false_iff_not, not_and]
        intro h; omega
    rw [hsome]
    simp only
    rw [hf]; ring
  · -- the square root `f n` is the only free root
    have hsome : (List.range (n + 1)).find? (fun r =>
        decide (1 ≤ r ∧ r ≠ n ∧ (∃ j < n + 1, r ^ j = n) ∧ r ∉ pre (n - 1))) = some (f n) := by
      have hlt : f n < n := by nlinarith
      apply find_range _ _ _ (by omega)
      · simp only [decide_eq_true_eq]
        refine ⟨by omega, by omega, ⟨2, by omega, by rw [sq]; exact hf2⟩, ?_⟩
        rw [mem_pre (by omega), f_invol]
        omega
      · intro y hy
        simp only [decide_eq_false_iff_not, not_and, not_not]
        rintro hr hrn ⟨j, _, hj⟩
        rw [mem_pre hr]
        have := root_lt hn2 hr hrn hj (by omega)
        omega
    rw [hsome]

theorem terms_eq (n : ℕ) : terms n = pre n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [terms, ih, next_pre' n]
    simp [pre, List.range_succ]
where
  next_pre' (n : ℕ) : next (n + 1) (pre n) = f (n + 1) := next_pre (n + 1) (by omega)

theorem a_eq (n : ℕ) (hn : 1 ≤ n) : a n = f n := by
  rw [a, terms_eq]; exact next_pre n hn

end OMA.A073842Proof

open OMA.A073842Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a073842.main := by
  refine ⟨fun n hn => by rw [a_eq n hn]; exact f_pos hn, fun m hm => ⟨f m, ⟨f_pos hm, ?_⟩, ?_⟩⟩
  · rw [a_eq _ (f_pos hm), f_invol]
  · rintro n ⟨hn, h⟩
    rw [a_eq n hn] at h
    rw [← h, f_invol]

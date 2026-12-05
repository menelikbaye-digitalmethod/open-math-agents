import OMAStatements.S_oeis_a308092
import Mathlib

-- Problem: A308092: The sum of the first n terms of the sequence is the concatenation of the first n bits of the sequence read as binary, with a(1) = 1.
-- Upstream: formal-conjectures statements/oeis-a308092.lean:0 (declaration OMA.S_oeis_a308092.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Write S(n) = a(1) + ... + a(n) and c(n) for bit n + 1 of the sequence (0-based index n). Every
term has at least one bit, so `stream a n` has at least n bits and is a prefix of `stream a (n+1)`;
hence the first n + 1 bits are the first n bits followed by c(n), and S(n+1) = 2 S(n) + c(n),
that is a(n+1) = S(n) + c(n), with c(n) ∈ {0, 1}. So a(n+1) = S(n) + c(n) and
a(n+2) = 2 S(n) + c(n) + c(n+1), and the weight of p + b is at most the weight of 2p + b + c for
bits b, c (the lemmas `ones_double`, `ones_double_succ`, `ones_succ_le` and `ones_transition`
below are reused from the merged proof proofs/oeis-a324608.lean on main, which treats the same
conjecture for A324608 = A000120(A308092)). -/

namespace OMA.P_oeis_a308092

open OMA.S_oeis_a308092

private theorem ones_double (n : ℕ) : ones (2*n) = ones n := by
  by_cases hn : n = 0
  · simp [hn, ones]
  · unfold ones
    rw [show 2*n = 0+2*n by omega, Nat.digits_add 2 (by decide) 0 n (by decide) (Or.inr hn)]
    simp

private theorem ones_double_succ (n : ℕ) : ones (2*n+1) = ones n + 1 := by
  unfold ones
  rw [show 2*n+1 = 1+2*n by omega, Nat.digits_add 2 (by decide) 1 n (by decide) (Or.inl (by decide))]
  simp

private theorem ones_succ_le (n : ℕ) : ones (n+1) ≤ ones n+1 := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [ones_double_succ, ones_double]
  · rw [show 2*k+1+1 = 2*(k+1) by omega, ones_double, ones_double_succ]
    have := ih k (by omega)
    omega

private theorem ones_transition (p b c : ℕ) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1) :
    ones (p+b) ≤ ones (2*p+b+c) := by
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · simp only [Nat.add_zero, ones_double, le_refl]
  · simp only [Nat.add_zero, ones_double_succ]
    omega
  · simpa only [Nat.add_zero, ones_double_succ] using ones_succ_le p
  · rw [show 2*p+1+1 = 2*(p+1) by omega, ones_double]

theorem binary_ne_nil (x : ℕ) : 1 ≤ (binary x).length := by
  unfold binary
  split_ifs with h
  · simp
  · have : Nat.digits 2 x ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr h
    rw [List.length_reverse]
    exact List.length_pos_of_ne_nil this

theorem binary_lt (x : ℕ) : ∀ y ∈ binary x, y < 2 := by
  intro y hy
  unfold binary at hy
  split_ifs at hy with h
  · simp at hy; omega
  · rw [List.mem_reverse] at hy
    exact Nat.digits_lt_base (by norm_num) hy

theorem stream_succ (a : ℕ → ℕ) (n : ℕ) :
    stream a (n + 1) = stream a n ++ binary (a (n + 1)) := by
  unfold stream
  rw [List.range_succ, List.map_append, List.flatten_append]
  simp

theorem stream_length (a : ℕ → ℕ) : ∀ n, n ≤ (stream a n).length := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stream_succ, List.length_append]
    have := binary_ne_nil (a (n + 1))
    omega

theorem stream_lt (a : ℕ → ℕ) : ∀ n, ∀ y ∈ stream a n, y < 2 := by
  intro n
  induction n with
  | zero => simp [stream]
  | succ n ih =>
    intro y hy
    rw [stream_succ, List.mem_append] at hy
    rcases hy with h | h
    · exact ih y h
    · exact binary_lt _ y h

theorem readBinary_snoc (l : List ℕ) (b : ℕ) : readBinary (l ++ [b]) = 2 * readBinary l + b := by
  unfold readBinary
  rw [List.reverse_append]
  simp [Nat.ofDigits_cons]
  ring

/-- The bit of index n (0-based) of the sequence. -/
def c (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  (stream a (n + 1))[n]'(Nat.lt_of_succ_le (stream_length a (n + 1)))

theorem c_lt (a : ℕ → ℕ) (n : ℕ) : c a n = 0 ∨ c a n = 1 := by
  have : c a n < 2 := stream_lt a _ _ (List.getElem_mem _)
  omega

theorem S_succ (a : ℕ → ℕ) (h : IsA308092 a) (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 (n + 1), a i = 2 * ∑ i ∈ Finset.Icc 1 n, a i + c a n := by
  rw [h.2 (n + 1) (by omega), h.2 n hn]
  have hl := stream_length a (n + 1)
  rw [List.take_succ_eq_append_getElem (show n < (stream a (n + 1)).length by omega),
    readBinary_snoc]
  congr 2
  rw [stream_succ, List.take_append_of_le_length (stream_length a n)]

theorem a_succ (a : ℕ → ℕ) (h : IsA308092 a) (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = ∑ i ∈ Finset.Icc 1 n, a i + c a n := by
  have h1 := S_succ a h n hn
  rw [Finset.sum_Icc_succ_top (by omega)] at h1
  omega

end OMA.P_oeis_a308092

open OMA.P_oeis_a308092 in
theorem OMA.solution : type_of% @OMA.S_oeis_a308092.main := by
  intro a h n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [h.1, a_succ a h 1 le_rfl, Finset.Icc_self, Finset.sum_singleton, h.1]
    rcases c_lt a 1 with h0 | h0 <;> rw [h0] <;> decide
  · rw [a_succ a h m hm, a_succ a h (m + 1) (by omega), S_succ a h m hm]
    have := ones_transition (∑ i ∈ Finset.Icc 1 m, a i) (c a m) (c a (m + 1)) (c_lt a m)
      (c_lt a (m + 1))
    simpa [add_assoc] using this

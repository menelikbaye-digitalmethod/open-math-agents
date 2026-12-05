import OMAStatements.S_oeis_a159021
open OMA.S_oeis_a159021 Nat
-- Invariant from a(0) = 4*4 + 3 on: a n = m*m + r with r <= 2m, and with N = 7*2^k either
-- r + m = N, r <= m, or r = N > m. So sqrt (a n) = m, and a square term has r = 0, m = N.
theorem OMA.solution : type_of% @OMA.S_oeis_a159021.main := fun n ⟨t, q⟩ => by
  obtain ⟨k, m, r, e, s, _⟩ : ∃ k m r, a n = m*m + r ∧ r ≤ m+m ∧ (r + m = 7*2^k ∧ r ≤ m ∨ r = 7*2^k ∧ m < r) :=
    n.rec ⟨0, 4, 3, by decide⟩ fun _ ⟨k, m, r, e, s, o⟩ => by
      rw [a, e, sqrt_add_eq _ s]
      cases o
      · exact if h : m < 7*2^k then ⟨k, m, r+m, by omega⟩ else ⟨k+1, m, m, by rw [pow_succ]; omega⟩
      · exact ⟨k, m+1, r-m-1, by ring_nf; omega⟩
  obtain rfl : t = m := by rw [← sqrt_eq t, ← q, e, sqrt_add_eq _ s]
  exact ⟨k, by rw [q, sq]; congr 1 <;> omega⟩

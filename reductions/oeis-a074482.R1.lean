import OMAStatements.S_oeis_a074482

-- Reduction oeis-a074482.R1 of A074482: the differences of b(k,n) are eventually constant
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A074482: eventual constancy reduced to one index where quotient and remainder agree

Write `M = k + n` for the modulus used at index `k`, so that `b(k+1,n) = b(k,n) + (b(k,n) mod M)`.
Call an index `k ≥ 1` a *hit* when `b(k,n) mod M = b(k,n) div M`.

* `H1`: for every `n ≤ 15` there is a hit at some index `k ≤ 400`. This is a finite, decidable
  statement (the search finds the hits at `k = 397, 396, 395, 4, 11, 10, 25, 24, 29, 14, 5, 26,
  25, 10, 7, 16`).
* `H2`: for every `n ≥ 16` there is a hit. This is the open rest.

The reduction proves that a single hit forces the conjecture: if `b(k,n) = c * M + c` with
`c < M`, then `b(k+1,n) = c * M + 2 * c = c * (M + 1) + c` and `c < M + 1`, so by induction
`b(k+i,n) = c * (M + i) + c` for all `i`; the remainder is `c` at every later index and all later
differences equal `c`.
-/

namespace OMA.R_oeis_a074482_R1

open OMA.S_oeis_a074482

/-- For `n ≤ 15` a hit occurs at an index at most `400`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 15 → ∃ j : ℕ, j < 400 ∧ b n (j + 1) % (j + 1 + n) = b n (j + 1) / (j + 1 + n)

/-- For `n ≥ 16` a hit occurs. -/
def H2 : Prop :=
  ∀ n : ℕ, 16 ≤ n → ∃ j : ℕ, b n (j + 1) % (j + 1 + n) = b n (j + 1) / (j + 1 + n)

lemma b_succ (n k : ℕ) : b n (k + 2) = b n (k + 1) + b n (k + 1) % (k + 1 + n) := rfl

/-- After a hit `b n (j + 1) = c * M + c` with `c < M = j + 1 + n`, the same shape persists. -/
lemma stable (n j c : ℕ) (hc : c < j + 1 + n) (h : b n (j + 1) = c * (j + 1 + n) + c) (i : ℕ) :
    b n (j + i + 1) = c * (j + i + 1 + n) + c := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have e : j + (i + 1) + 1 = (j + i) + 2 := by omega
    rw [e, b_succ, ih]
    have hlt : c < j + i + 1 + n := by omega
    have hmod : (c * (j + i + 1 + n) + c) % (j + i + 1 + n) = c := by
      rw [Nat.mul_add_mod_self_right]
      exact Nat.mod_eq_of_lt hlt
    rw [hmod]
    ring

/-- A hit forces eventually constant differences. -/
lemma of_hit (n : ℕ)
    (h : ∃ j : ℕ, b n (j + 1) % (j + 1 + n) = b n (j + 1) / (j + 1 + n)) :
    ∃ x N : ℕ, ∀ k : ℕ, N ≤ k → b n (k + 1) = b n k + x := by
  obtain ⟨j, hj⟩ := h
  have hpos : 0 < j + 1 + n := by omega
  have hc : b n (j + 1) / (j + 1 + n) < j + 1 + n := by
    rw [← hj]
    exact Nat.mod_lt _ hpos
  have hb : b n (j + 1) = b n (j + 1) / (j + 1 + n) * (j + 1 + n) + b n (j + 1) / (j + 1 + n) := by
    have := Nat.div_add_mod (b n (j + 1)) (j + 1 + n)
    rw [hj] at this
    rw [Nat.mul_comm] at this
    exact this.symm
  refine ⟨b n (j + 1) / (j + 1 + n), j + 1, ?_⟩
  intro k hk
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, k = j + i + 1 := ⟨k - (j + 1), by omega⟩
  have h1 := stable n j _ hc hb i
  have h2 := stable n j _ hc hb (i + 1)
  have e : j + (i + 1) + 1 = j + i + 1 + 1 := by omega
  rw [e] at h2
  rw [h2, h1]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a074482.main := by
  intro h1 h2 n
  apply of_hit
  by_cases hn : n ≤ 15
  · obtain ⟨j, -, hj⟩ := h1 n hn
    exact ⟨j, hj⟩
  · exact h2 n (by omega)

end OMA.R_oeis_a074482_R1

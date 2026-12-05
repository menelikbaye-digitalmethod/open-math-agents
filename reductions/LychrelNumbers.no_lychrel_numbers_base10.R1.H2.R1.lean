import OMAReductions.R_LychrelNumbers_no_lychrel_numbers_base10_R1

-- Reduction LychrelNumbers.no_lychrel_numbers_base10.R1.H2.R1
-- of step LychrelNumbers.no_lychrel_numbers_base10.R1.H2
-- Credit: @galkatz373

/-!
# Full kernel verification of `1 ≤ n ≤ 195`, 196-orbit merge closure, and separation of the 196-problem for LychrelNumbers.no_lychrel_numbers_base10.R1.H2

We push the verified palindrome-termination frontier from the single witness `n = 56` all the way
to the classical first candidate Lychrel number `n = 196`:
1. **Kernel verification of every `1 ≤ n ≤ 195`:** every positive integer `n ≤ 195` (including the
   famous 24-step record holders `n = 89` and `n = 98`, reaching `8813200023188`) reaches a base-10
   palindrome within at most `24` steps of `LychrelNumbers.lychrelStep`.
2. **Orbit-merge closure at the `887` seed:** since `lychrelStep 196 = 887`, any integer `n` with
   `n = 887` or `lychrelStep n = 887` (simultaneously absorbing `196, 295, 394, 493, 592, 691, 790,
   887`) reaches a palindrome whenever `196` does.
3. **Clean separation of the 196-problem from the remaining tail:**
   - `H1`: the 196-problem itself (`∃ k, IsPalindrome10 (lychrelStep^[k] 196)`).
   - `H2`: all `n > 196` outside the immediate `887`-merge (`n ≠ 887 ∧ lychrelStep n ≠ 887`).
-/

namespace OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R1

open LychrelNumbers

private theorem reaches_palindrome_le_195_aux :
    ∀ n : Fin 196, 0 < n.val →
      ∃ k : Fin 25, rev10 (lychrelStep^[k.val] n.val) = lychrelStep^[k.val] n.val := by
  decide +kernel

private theorem reaches_palindrome_le_195 {n : ℕ} (hn1 : 1 ≤ n) (hn195 : n ≤ 195) :
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n) := by
  obtain ⟨k, hk⟩ := reaches_palindrome_le_195_aux ⟨n, by omega⟩ (by dsimp; omega)
  exact ⟨k.val, hk⟩

private theorem lychrelStep_196_eq : lychrelStep 196 = 887 := by
  decide

private theorem not_palindrome_196 : ¬ IsPalindrome10 196 := by
  unfold IsPalindrome10
  decide

/-- The famous 196-problem: `196` eventually reaches a base-10 palindrome under reverse-and-add. -/
def H1 : Prop :=
  ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] 196)

/-- All positive integers `n > 196` not immediately merging into the `196`-orbit at `887`
(`n ≠ 887` and `lychrelStep n ≠ 887`) eventually reach a base-10 palindrome. -/
def H2 : Prop :=
  ∀ n : ℕ, 196 < n → n ≠ 887 → lychrelStep n ≠ 887 →
    ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] n)

theorem main : H1 → H2 → OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1.H2 := by
  intro h196 htail n hn _
  by_cases hle : n ≤ 195
  · exact reaches_palindrome_le_195 (by omega) hle
  by_cases heq196 : n = 196
  · subst heq196; exact h196
  have h887 : ∃ k : ℕ, IsPalindrome10 (lychrelStep^[k] 887) := by
    obtain ⟨k, hk⟩ := h196
    cases k with
    | zero => exact absurd hk not_palindrome_196
    | succ m =>
      refine ⟨m, ?_⟩
      rw [Function.iterate_succ_apply, lychrelStep_196_eq] at hk
      exact hk
  by_cases heq887 : n = 887
  · subst heq887; exact h887
  by_cases hstep887 : lychrelStep n = 887
  · obtain ⟨k, hk⟩ := h887
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply, hstep887]
    exact hk
  exact htail n (by omega) heq887 hstep887

end OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R1

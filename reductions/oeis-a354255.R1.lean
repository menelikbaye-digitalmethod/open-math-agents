import OMAStatements.S_oeis_a354255

-- Reduction oeis-a354255.R1 of A354255: Even numbers in A090252 in order of appearance.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# oeis-a354255: even terms block a doubling window, and the open doubling step

The target says the even terms of A090252 sit exactly at the indices `3 * 2 ^ (m - 1) - 1 = 2, 5, 11, 23, ...`.

* `H1` (provable): if `b n` is even then `b m` is odd for `n < m ≤ 2 n`. The coprimality window of `b m` is
  `b ⌈m/2⌉, ..., b (m - 1)`, which contains `b n` exactly for `n < m ≤ 2 n`, and `b m` is coprime to it.
* `H2` (open): if `b n` is even then `b (2 n + 1)` is even. At `m = 2 n + 1` the window is all odd, and the term is
  the next power of two unless some unused odd number is coprime to the whole window.

`main` proves the target from them. `b 1 = 1` and `b 2 = 2` by evaluating `sInf`; `H2` gives evenness along
`e (k + 1) = 2 e k + 1` from `e 1 = 2`; and an even `b n` with `n` not of that form would lie strictly between some
`e k` and `e (k + 1) = 2 e k + 1`, contradicting `H1`.
-/

namespace OMA.R_oeis_a354255_R1

open OMA.S_oeis_a354255

/-- An even term forces odd terms on the next doubling window. -/
def H1 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → Even (OMA.S_oeis_a354255.b n) → n < m → m ≤ 2 * n → ¬ Even (OMA.S_oeis_a354255.b m)

/-- An even term at `n` gives an even term at `2 n + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Even (OMA.S_oeis_a354255.b n) → Even (OMA.S_oeis_a354255.b (2 * n + 1))

lemma next_nil : next [] = 1 := by
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le ⟨by norm_num, by simp, by simp⟩
  · exact le_csInf ⟨1, by norm_num, by simp, by simp⟩ (fun m hm => hm.1)

lemma next_one : next [1] = 2 := by
  unfold next
  apply le_antisymm
  · exact Nat.sInf_le ⟨by norm_num, by simp, by simp⟩
  · refine le_csInf ⟨2, by norm_num, by simp, by simp⟩ (fun m hm => ?_)
    obtain ⟨h0, h1, -⟩ := hm
    simp only [List.mem_singleton] at h1
    omega

lemma terms_one : terms 1 = [1] := by
  show [] ++ [next []] = [1]
  rw [next_nil]
  rfl

lemma b_one : b 1 = 1 := by
  show (terms 1).getD 0 0 = 1
  rw [terms_one]
  rfl

lemma b_two : b 2 = 2 := by
  show (terms 1 ++ [next (terms 1)]).getD 1 0 = 2
  rw [terms_one, next_one]
  rfl

lemma e_succ (k : ℕ) (hk : 1 ≤ k) : 3 * 2 ^ (k + 1 - 1) - 1 = 2 * (3 * 2 ^ (k - 1) - 1) + 1 := by
  have h : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
  rw [h]
  omega

lemma e_ge (k : ℕ) (hk : 1 ≤ k) : k + 1 ≤ 3 * 2 ^ (k - 1) - 1 := by
  have h := Nat.lt_two_pow_self (n := k - 1)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a354255.main := by
  intro h1 h2
  have he : ∀ k, 1 ≤ k → Even (b (3 * 2 ^ (k - 1) - 1)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp [b_two]
    | succ k hk ih =>
      rw [e_succ k hk]
      exact h2 _ (by have := e_ge k hk; omega) ih
  intro n hn
  constructor
  · intro heven
    by_contra hno
    have hno' : ∀ k, 1 ≤ k → n ≠ 3 * 2 ^ (k - 1) - 1 := fun k hk h => hno ⟨k, hk, h⟩
    have hn2 : 2 ≤ n := by
      by_contra h
      obtain rfl : n = 1 := by omega
      rw [b_one] at heven
      exact absurd heven (by decide)
    have hall : ∀ k, 1 ≤ k → 3 * 2 ^ (k - 1) - 1 ≤ n := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simpa using hn2
      | succ k hk ih =>
        rw [e_succ k hk]
        have hlt : 3 * 2 ^ (k - 1) - 1 < n := lt_of_le_of_ne ih (fun h => hno' k hk h.symm)
        by_contra hle
        exact h1 _ n (by have := e_ge k hk; omega) (he k hk) hlt (by omega) heven
    have := hall n (by omega)
    have := e_ge n (by omega)
    omega
  · rintro ⟨m, hm, rfl⟩
    exact he m hm

end OMA.R_oeis_a354255_R1

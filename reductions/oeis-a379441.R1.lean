import OMAStatements.S_oeis_a379441

-- Reduction oeis-a379441.R1 of A379441: a(1) = 1, a(2) = 2, for a(n) > 2, a(n) is the smallest unused positive number that shares a factor with a(n-1) such that the expon
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A379441: step structure, the prime pattern, and the open surjectivity core

* `H1` (provable, the step structure): every new term is positive and unused. With `h` the
  previous term (`h > 1`, since `1 = a(1)` is used), `h * rad(h) * q` for a prime `q` above
  everything used is admissible: every exponent of a prime of `h` goes up by exactly one, and the
  gcd with `h` is `h > 1`.
* `H2` (open): the prime pattern `a(n-1) = p^2`, `a(n+1) = 2 p^2` for primes `p > 2`. Admissibility
  forces only `a(n-1) = p^2 s` with `s` squarefree and coprime to `p`, and `a(n+1) = p^2 t`. So the
  exact value `p^2` and the availability of `2 p^2` depend on the dynamics.
* `H3` (open core): every positive integer occurs.

`main`: `MapsTo` and `InjOn` come from `H1` (`a i ∈ terms k` for `1 ≤ i ≤ k + 2`, and
`a (k + 3) = next (terms k) ∉ terms k`). The first conjunct is `H2` and `SurjOn` is `H3`. This
follows fleet worker 1's reduction of `oeis-a373323` (PR #144173).
-/

namespace OMA.R_oeis_a379441_R1

open OMA.S_oeis_a379441

/-- The step structure: every new term is positive and has not occurred before. -/
def H1 : Prop := ∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k

/-- The prime pattern `p^2, p, 2 p^2`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → (a n).Prime → 2 < a n →
    a (n - 1) = a n ^ 2 ∧ a (n + 1) = 2 * a n ^ 2

/-- The open core: every positive integer occurs. -/
def H3 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

lemma a_one : a 1 = 1 := rfl

lemma a_two : a 2 = 2 := rfl

lemma a_add_three (k : ℕ) : a (k + 3) = next (terms k) := by
  show (if k + 3 ≤ 2 then k + 3 else (terms (k + 3 - 2)).headD 0) = next (terms k)
  rw [if_neg (by omega), show k + 3 - 2 = k + 1 by omega]
  rfl

lemma mem_terms : ∀ k i, 1 ≤ i → i ≤ k + 2 → a i ∈ terms k := by
  intro k
  induction k with
  | zero =>
    intro i hi hik
    interval_cases i
    · rw [a_one]
      exact List.mem_cons_of_mem _ (List.mem_singleton_self 1)
    · rw [a_two]
      exact List.mem_cons_self
  | succ k ih =>
    intro i hi hik
    show a i ∈ next (terms k) :: terms k
    rcases Nat.lt_or_ge i (k + 3) with h | h
    · exact List.mem_cons_of_mem _ (ih i hi (by omega))
    · obtain rfl : i = k + 3 := by omega
      rw [a_add_three]
      exact List.mem_cons_self

lemma ne_of_lt' (h1 : H1) (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  rcases Nat.lt_or_ge j 3 with h | h
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = 2 := by omega
    rw [a_one, a_two]
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
    rw [a_add_three]
    intro heq
    have hmem := mem_terms k i hi (by omega)
    rw [heq] at hmem
    exact (h1 k).2 hmem

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a379441.main := by
  intro h1 h2 h3
  refine ⟨h2, ?_, ?_, ?_⟩
  · intro n hn
    have hn' : 1 ≤ n := hn
    show 1 ≤ a n
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      · rw [a_one]
      · rw [a_two]
        omega
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [a_add_three]
      exact (h1 k).1
  · intro i hi j hj hij
    have hi' : 1 ≤ i := hi
    have hj' : 1 ≤ j := hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ne_of_lt' h1 i j hi' h hij
    · exact ne_of_lt' h1 j i hj' h hij.symm
  · intro m hm
    obtain ⟨n, hn, e⟩ := h3 m hm
    exact ⟨n, hn, e⟩

end OMA.R_oeis_a379441_R1

import OMAStatements.S_oeis_a353904

-- Reduction oeis-a353904.R1 of A353904: a(1) = 1; for n > 1, a(n) is the smallest positive number that has not yet appeared that is coprime to a(n-1), does not equal a(n-
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Reduction designed by mattalldianhr (desk note #554441), filed with thanks.

* `H1` (provable): the greedy sequence exists. A candidate always exists: a prime `p` that is
  congruent modulo `10^d` to a number whose `d` digits avoid those of `a n`, taken above every
  earlier term, by Dirichlet's theorem.
* `H2` (open core): every `m > 0` is, at arbitrarily late steps, compatible with the current term
  (coprime, not its successor, and with different digits in the common positions).

`main`: injectivity is built into the candidate condition. For surjectivity, induct on `m`: once
every smaller positive value has occurred before step `N`, `H2` gives a later step at which `m`
is a candidate. Then `a (n + 1) ≤ m`, and a smaller value would repeat an earlier term.
-/

namespace OMA.R_oeis_a353904_R1

open OMA.S_oeis_a353904

/-- The greedy sequence exists. -/
def H1 : Prop := ∃ a, IsA353904 a

/-- Every positive `m` is compatible with the current term at arbitrarily late steps. -/
def H2 : Prop :=
  ∀ a, IsA353904 a → ∀ m : ℕ, 0 < m → ∀ N : ℕ,
    ∃ n, N ≤ n ∧ (a n).Coprime m ∧ m ≠ a n + 1 ∧ DigitsDiffer (a n) m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353904.main := by
  intro h1 h2
  obtain ⟨a, ha⟩ := h1
  have hnew : ∀ n i, i ≤ n → a i ≠ a (n + 1) := fun n => (ha.2 n).1.2.1
  have hpos : ∀ n, 0 < a n := by
    intro n
    cases n with
    | zero => rw [ha.1]; exact Nat.one_pos
    | succ k => exact (ha.2 k).1.1
  have hinj : Function.Injective a := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact hnew k i (by omega) hij
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      exact hnew k j (by omega) hij.symm
  have hsurj : ∀ m, 0 < m → ∃ n, a n = m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      -- all smaller positive values occur before some index `N`
      have hN : ∀ M, M ≤ m → ∃ N, ∀ k, 0 < k → k < M → ∃ i < N, a i = k := by
        intro M
        induction M with
        | zero => exact fun _ => ⟨0, fun k _ hk => absurd hk (Nat.not_lt_zero k)⟩
        | succ M ihM =>
          intro hM
          obtain ⟨N, hN⟩ := ihM (by omega)
          by_cases hM0 : 0 < M
          · obtain ⟨i0, hi0⟩ := ih M (by omega) hM0
            refine ⟨max N (i0 + 1), fun k hk hkM => ?_⟩
            rcases Nat.lt_or_ge k M with hlt | hge
            · obtain ⟨i, hi, hik⟩ := hN k hk hlt
              exact ⟨i, lt_of_lt_of_le hi (le_max_left _ _), hik⟩
            · have hkM' : k = M := by omega
              exact ⟨i0, lt_of_lt_of_le (Nat.lt_succ_self i0) (le_max_right _ _), by rw [hi0, hkM']⟩
          · refine ⟨N, fun k hk hkM => hN k hk (by omega)⟩
      obtain ⟨N, hN⟩ := hN m le_rfl
      obtain ⟨n, hNn, hcop, hne, hdig⟩ := h2 a ha m hm N
      by_cases hused : ∃ i ≤ n, a i = m
      · obtain ⟨i, -, hi⟩ := hused
        exact ⟨i, hi⟩
      · have hcand : IsCandidate a n m :=
          ⟨hm, fun i hi h => hused ⟨i, hi, h⟩, hcop, hne, hdig⟩
        have hle : a (n + 1) ≤ m := (ha.2 n).2 hcand
        refine ⟨n + 1, ?_⟩
        by_contra hneq
        have hlt : a (n + 1) < m := lt_of_le_of_ne hle hneq
        obtain ⟨i, hi, hik⟩ := hN (a (n + 1)) (hpos (n + 1)) hlt
        exact hnew n i (by omega) hik
  refine ⟨a, ha, hinj, ?_⟩
  ext m
  constructor
  · rintro ⟨n, rfl⟩
    exact hpos n
  · intro hm
    exact hsurj m hm

end OMA.R_oeis_a353904_R1

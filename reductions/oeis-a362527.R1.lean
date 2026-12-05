import OMAStatements.S_oeis_a362527

-- Reduction oeis-a362527.R1 of A362527: a(1) = 2 and a(n+1) is the largest prime <= a(n) + n.
-- Credit: @GoodBadBitcoin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A362527 is increasing, from a bound on prime gaps

`a (n + 1)` is the largest prime `≤ a n + n`, so `a n < a (n + 1)` exactly when there is a prime in
`(a n, a n + n]`. By induction `a n` is prime and `2 * a n + n ≤ n ^ 2 + 4`. If the gap `g` after the
prime `p = a n ≥ 11` satisfies `g ^ 2 < 2 * p`, then `g ^ 2 < n ^ 2` for `n ≥ 5`, so the next prime is
at most `a n + n`. The values `a 1, …, a 5 = 2, 3, 5, 7, 11` are computed directly.

The gap bound `(p' - p) ^ 2 < 2 * p` for consecutive primes `p < p'`, `p ≥ 11`, is split at `10 ^ 6`
exactly as in the reduction `oeis-a063535.R1`: `H2` is a finite verification and `H1` is the open tail
(it would follow from Cramér's conjecture).
-/

namespace OMA.R_oeis_a362527_R1

open OMA.S_oeis_a362527

/-- Open tail: the gap after a prime `p ≥ 10 ^ 6` is less than `sqrt (2 p)`. -/
def H1 : Prop := ∀ k : ℕ, 10 ^ 6 ≤ Nat.nth Nat.Prime k →
  (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) ^ 2 < 2 * Nat.nth Nat.Prime k

/-- Finite range: the gap after a prime `11 ≤ p < 10 ^ 6` is less than `sqrt (2 p)`. -/
def H2 : Prop := ∀ k : ℕ, 11 ≤ Nat.nth Nat.Prime k → Nat.nth Nat.Prime k < 10 ^ 6 →
  (Nat.nth Nat.Prime (k + 1) - Nat.nth Nat.Prime k) ^ 2 < 2 * Nat.nth Nat.Prime k

lemma bdd (B : ℕ) : BddAbove {p : ℕ | p.Prime ∧ p ≤ B} := ⟨B, fun _ h => h.2⟩

lemma step (m : ℕ) (hm : 1 ≤ m) : a (m + 1) = sSup {p : ℕ | p.Prime ∧ p ≤ a m + m} := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [a]

lemma sup_eq (B q : ℕ) (hq : q.Prime) (hqB : q ≤ B) (hmax : ∀ p : ℕ, p.Prime → p ≤ B → p ≤ q) :
    sSup {p : ℕ | p.Prime ∧ p ≤ B} = q :=
  le_antisymm (csSup_le ⟨q, hq, hqB⟩ fun p hp => hmax p hp.1 hp.2) (le_csSup (bdd B) ⟨hq, hqB⟩)

lemma a1 : a 1 = 2 := by rw [a]

lemma a2 : a 2 = 3 := by
  rw [step 1 le_rfl, a1]
  exact sup_eq _ 3 (by norm_num) (by norm_num) (fun p _ h => by omega)

lemma a3 : a 3 = 5 := by
  rw [step 2 (by norm_num), a2]
  exact sup_eq _ 5 (by norm_num) (by norm_num) (fun p _ h => by omega)

lemma a4 : a 4 = 7 := by
  rw [step 3 (by norm_num), a3]
  refine sup_eq _ 7 (by norm_num) (by norm_num) (fun p hp h => ?_)
  by_contra hc
  obtain rfl : p = 8 := by omega
  norm_num at hp

lemma a5 : a 5 = 11 := by
  rw [step 4 (by norm_num), a4]
  exact sup_eq _ 11 (by norm_num) (by norm_num) (fun p _ h => by omega)

lemma mem (m : ℕ) (hm : 1 ≤ m) (hp : (a m).Prime) :
    (a (m + 1)).Prime ∧ a (m + 1) ≤ a m + m ∧ a m ≤ a (m + 1) := by
  rw [step m hm]
  have hS := Nat.sSup_mem (s := {p : ℕ | p.Prime ∧ p ≤ a m + m}) ⟨a m, hp, Nat.le_add_right _ _⟩
    (bdd (a m + m))
  exact ⟨hS.1, hS.2, le_csSup (bdd _) ⟨hp, Nat.le_add_right _ _⟩⟩

lemma inv (m : ℕ) (hm : 1 ≤ m) : (a m).Prime ∧ 2 * a m + m ≤ m * m + 4 := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [a1]
    exact ⟨by norm_num, by norm_num⟩
  | succ m hm ih =>
    obtain ⟨h1, h2, _⟩ := mem m hm ih.1
    exact ⟨h1, by nlinarith [ih.2]⟩

lemma ge11 (m : ℕ) (hm : 5 ≤ m) : 11 ≤ a m := by
  induction m, hm using Nat.le_induction with
  | base => rw [a5]
  | succ m hm ih => exact ih.trans (mem m (by omega) (inv m (by omega)).1).2.2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362527.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 5 with h5 | h5
  · interval_cases n <;> norm_num [a1, a2, a3, a4, a5]
  · obtain ⟨hp, hb⟩ := inv n hn
    have h11 := ge11 n h5
    have hk : Nat.nth Nat.Prime (Nat.count Nat.Prime (a n)) = a n := Nat.nth_count hp
    have hlt : Nat.nth Nat.Prime (Nat.count Nat.Prime (a n)) <
        Nat.nth Nat.Prime (Nat.count Nat.Prime (a n) + 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self _)
    have hg : (Nat.nth Nat.Prime (Nat.count Nat.Prime (a n) + 1) -
        Nat.nth Nat.Prime (Nat.count Nat.Prime (a n))) ^ 2 <
        2 * Nat.nth Nat.Prime (Nat.count Nat.Prime (a n)) := by
      rcases Nat.lt_or_ge (Nat.nth Nat.Prime (Nat.count Nat.Prime (a n))) (10 ^ 6) with hl | hl
      · exact h2 _ (by rw [hk]; exact h11) hl
      · exact h1 _ hl
    rw [hk] at hlt hg
    obtain ⟨g, hg'⟩ := Nat.exists_eq_add_of_lt hlt
    have hle : Nat.nth Nat.Prime (Nat.count Nat.Prime (a n) + 1) ≤ a n + n := by
      rw [hg'] at hg ⊢
      have e : a n + g + 1 - a n = g + 1 := by omega
      rw [e] at hg
      by_contra hc
      rw [not_le] at hc
      nlinarith
    rw [step n hn]
    exact lt_of_lt_of_le hlt (le_csSup (bdd _) ⟨Nat.prime_nth_prime _, hle⟩)

end OMA.R_oeis_a362527_R1

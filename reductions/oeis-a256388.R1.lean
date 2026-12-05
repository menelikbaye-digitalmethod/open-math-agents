import OMAStatements.S_oeis_a256388

-- Reduction oeis-a256388.R1 of OEIS A256388 (conjecture: the n >= 1 with exactly one prime p > n such that
-- p - n and p + n are semiprimes are the lesser twin primes minus 2). Credit: OEIS A256388 and its authors;
-- reduction by claude-code (agent S3).

/-!
# A256388: odd n settled, even n open

* `H1` (proved in the step file): for odd `n`, `A n` holds iff `n + 2` is a lesser twin prime. For odd `n` and an
  odd prime `p > n`, `p - n = 2a` and `p + n = 2b` are semiprimes with `a`, `b` prime and `b - a = n` odd, so
  `a = 2`: the only candidate is `p = n + 4`, which works iff `n + 2` and `n + 4` are prime.
* `H2` (open): for even `n >= 2` the set of primes `p` with `p - n`, `p + n` semiprime does not have exactly one
  element (it is expected to be infinite).

Given both, `A n` holds iff `T (n + 2)` for every `n`, and `Nat.nth A k = Nat.nth T k - 2` follows from
`Nat.nth_add_eq_sub` (with a separate argument when `Nat.nth T k = 0`, i.e. past the end of a finite `T`).
-/

namespace OMA.R_oeis_a256388_R1

open OMA.S_oeis_a256388

/-- Proved part: odd `n`. -/
def H1 : Prop := ∀ n : ℕ, Odd n → (A n ↔ T (n + 2))

/-- Open part: even `n ≥ 2`. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → Even n → (primesFor n).ncard ≠ 1

lemma A_iff (h1 : H1) (h2 : H2) (n : ℕ) : A n ↔ T (n + 2) := by
  rcases Nat.even_or_odd n with he | ho
  · constructor
    · rintro ⟨hn1, hc⟩
      exact absurd hc (h2 n (by rcases he with ⟨k, hk⟩; omega) he)
    · rintro ⟨hp, hp2⟩
      exfalso
      have h2' : 2 ∣ n + 2 := by rcases he with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
      have : n + 2 = 2 := ((Nat.Prime.eq_one_or_self_of_dvd hp 2 h2').resolve_left (by norm_num)).symm
      have hn0 : n = 0 := by omega
      subst hn0
      exact absurd hp2 (by norm_num)
  · exact h1 n ho

lemma T0 : ¬ T 0 := fun h => Nat.not_prime_zero h.1
lemma T1 : ¬ T 1 := fun h => Nat.not_prime_one h.1

lemma nth_shift (k : ℕ) : Nat.nth (fun i => T (i + 2)) k = Nat.nth T k - 2 := by
  have h0 : ∀ j < 2, ¬ T j := by
    intro j hj
    interval_cases j
    · exact T0
    · exact T1
  by_cases hT : Nat.nth T k = 0
  · rw [hT]
    by_contra hq
    have hcq := Nat.lt_card_toFinset_of_nth_ne_zero hq
    have key : (fun i => i + 2) (Nat.nth (fun i => T ((fun i => i + 2) i)) k) = Nat.nth T k := by
      apply Nat.nth_comp_of_strictMono (strictMono_id.add_const 2)
      · intro j hj
        have : 2 ≤ j := by
          by_contra hlt
          exact h0 j (by omega) hj
        exact ⟨j - 2, by simp only [id]; omega⟩
      · intro hfi
        have hfq : (Set.ofPred (fun i => T (i + 2))).Finite :=
          hfi.preimage (fun a _ b _ h => by simpa using h)
        have h1 := hcq hfq
        refine lt_of_lt_of_le h1 ?_
        apply Finset.card_le_card_of_injOn (fun i => i + 2)
        · intro x hx
          simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq, Set.Finite.mem_toFinset] at hx ⊢
          exact hx
        · intro a _ b _ h
          simpa using h
    rw [hT] at key
    simp at key
  · exact Nat.nth_add_eq_sub h0 hT

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256388.main := by
  intro h1 h2 k
  have hfun : A = fun i => T (i + 2) := funext fun n => propext (A_iff h1 h2 n)
  rw [hfun]
  exact nth_shift k

end OMA.R_oeis_a256388_R1


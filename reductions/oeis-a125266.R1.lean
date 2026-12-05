import OMAStatements.S_oeis_a125266

-- Reduction oeis-a125266.R1 of A125266: Number of repetitions in A007918.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Prime gaps and twin primes

`a n` counts the `m ≤ p_n` whose least prime `≥ m` is `p_n` (with `p_1 = 2`). For `n ≥ 2` these
are exactly the `m` in `(p_(n-1), p_n]`, so `a n` is the prime gap `p_n - p_(n-1)`.

* `H1` (provable): the gap identification `a n = p_n - p_(n-1)` for `n ≥ 2`, written with
  `Nat.nth Nat.Prime` (0-indexed).
* `H2` (open): the twin prime conjecture.

`main` derives both conjuncts. For `n ≥ 3` the gap is a difference of two odd primes, so it is
even. A twin prime `p` gives the index `n = count Prime p + 2`, where `p_(n-1) = p + 2` and
`p_(n-2) = p` because `p + 1` is even and composite. This map is injective, so infinitely many
twin primes give infinitely many `n` with `a n = 2`.
-/

namespace OMA.R_oeis_a125266_R1

open OMA.S_oeis_a125266

/-- The prime-gap identification: for `n ≥ 2`, `a n` is the gap between the `n`-th and the
`(n-1)`-th prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → a n = Nat.nth Nat.Prime (n - 1) - Nat.nth Nat.Prime (n - 2)

/-- The twin prime conjecture. -/
def H2 : Prop :=
  Set.Infinite {p : ℕ | p.Prime ∧ (p + 2).Prime}

theorem nth_prime_odd (k : ℕ) (hk : 1 ≤ k) : Odd (Nat.nth Nat.Prime k) := by
  apply (Nat.prime_nth_prime k).odd_of_ne_two
  have h : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime k :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  rw [Nat.nth_prime_zero_eq_two] at h
  omega

theorem gap_of_twin (h1 : H1) (p : ℕ) (hp : p.Prime) (hp2 : (p + 2).Prime) :
    a (Nat.count Nat.Prime p + 2) = 2 := by
  have hne : p ≠ 2 := by
    rintro rfl
    norm_num at hp2
  have hp1 : ¬ (p + 1).Prime := by
    intro h
    have heven : Even (p + 1) := (hp.odd_of_ne_two hne).add_one
    have h2 := (Nat.Prime.even_iff h).mp heven
    have := hp.two_le
    omega
  have hc : Nat.count Nat.Prime (p + 2) = Nat.count Nat.Prime p + 1 := by
    show Nat.count Nat.Prime (p + 1 + 1) = _
    rw [Nat.count_succ, Nat.count_succ]
    simp [hp, hp1]
  rw [h1 _ (by omega)]
  have e1 : Nat.count Nat.Prime p + 2 - 1 = Nat.count Nat.Prime (p + 2) := by omega
  have e2 : Nat.count Nat.Prime p + 2 - 2 = Nat.count Nat.Prime p := by omega
  rw [e1, e2, Nat.nth_count hp2, Nat.nth_count hp]
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a125266.main := by
  intro h1 h2
  refine ⟨?_, ?_⟩
  · intro n hn
    rw [h1 n (by omega)]
    exact Nat.Odd.sub_odd (nth_prime_odd _ (by omega)) (nth_prime_odd _ (by omega))
  · have hinj : Set.InjOn (fun p => Nat.count Nat.Prime p + 2)
        {p : ℕ | p.Prime ∧ (p + 2).Prime} := by
      intro x hx y hy hxy
      have hc : Nat.count Nat.Prime x = Nat.count Nat.Prime y :=
        Nat.add_right_cancel (hxy : Nat.count Nat.Prime x + 2 = Nat.count Nat.Prime y + 2)
      have h := congrArg (Nat.nth Nat.Prime) hc
      rwa [Nat.nth_count hx.1, Nat.nth_count hy.1] at h
    refine Set.Infinite.mono ?_ (h2.image hinj)
    rintro n ⟨p, ⟨hp, hp2⟩, rfl⟩
    refine ⟨?_, gap_of_twin h1 p hp hp2⟩
    show 1 ≤ Nat.count Nat.Prime p + 2
    omega

end OMA.R_oeis_a125266_R1

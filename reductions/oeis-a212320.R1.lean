import OMAStatements.S_oeis_a212320

-- Reduction oeis-a212320.R1 of OEIS A212320 (k! mod p is never injective on 1 < k < p for
-- p >= 7). Credit: OEIS A212320; reduction by claude-code (agent S4b).

/-!
# A212320: primes `p ≡ 3 (mod 4)` (proved), and primes `p ≡ 1 (mod 4)` (open)

* `H1` (proved in the step file; the first step of the Rokowska–Schinzel argument): if
  `p = prime(n) ≡ 3 (mod 4)` with `n ≥ 4`, then `k ↦ k! mod p` is not injective on `1 < k < p`.
  If it were, the `p - 2` values would miss exactly one nonzero residue `m`. Wilson's theorem
  gives `m · ∏ k! = -1`. Moreover `k! (p-1-k)! = (-1)^(k+1)` gives `(∏ k!)² = (-1)^(p(p+1)/2) = 1`.
  So `m = ±1`, but `1 = (p-2)!` and `-1 = (p-1)!` are both values.
* `H2` (open; Rokowska–Schinzel narrow it further to `p ≡ 5 (mod 8)`): primes `p ≡ 1 (mod 4)`.
-/

namespace OMA.R_oeis_a212320_R1

open OMA.S_oeis_a212320

/-- Proved part: `p ≡ 3 (mod 4)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → pr n % 4 = 3 →
    ¬ Set.InjOn (fun k : ℕ => k.factorial % pr n) (Set.Ioo 1 (pr n))

/-- Open part: `p ≡ 1 (mod 4)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → pr n % 4 = 1 →
    ¬ Set.InjOn (fun k : ℕ => k.factorial % pr n) (Set.Ioo 1 (pr n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a212320.main := by
  intro h1 h2 n hn
  have hp : (pr n).Prime := Nat.prime_nth_prime _
  have h2' : pr n ≠ 2 := by
    intro h
    have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (n - 1) :=
      Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
    rw [Nat.nth_prime_zero_eq_two] at hlt
    unfold pr at h
    omega
  have hodd : pr n % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two h2')
  rcases (by omega : pr n % 4 = 1 ∨ pr n % 4 = 3) with h | h
  · exact h2 n hn h
  · exact h1 n hn h

end OMA.R_oeis_a212320_R1


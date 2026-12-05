import Mathlib

/-!
# OEIS A322906: number of zeros in the fundamental Pisano period of the 3-Fibonacci numbers mod n

Source: https://oeis.org/A322906
Credit: Sudharsan Rajendiran

A322906(n) is the number of zeros in the fundamental Pisano period of the 3-Fibonacci numbers
A006190 modulo `n`. Jianing Song (Jan 2019) conjectures: for primes `p ≡ 1, 9, 17, 25, 49, 81
(mod 104)`, the probability of `a(p^e)` taking on the value 1, 2, 4 is 1/6, 2/3, 1/6, respectively;
for primes `p ≡ 29, 53, 61, 69, 77, 101 (mod 104)`, the probability of `a(p^e)` taking on the value
1, 4 is 1/2, 1/2, respectively.

We read probability as relative natural density: for every exponent `e ≥ 1`, among the primes in
the first (resp. second) set of residue classes mod 104, ordered by size, the proportion of those
with `a(p^e) = v` tends to the stated value.

Conventions: `x(0) = 0`, `x(1) = 1`, `x(n+2) = 3 x(n+1) + x(n)`. The fundamental period mod `n` is
the least `k > 0` with `x(k) ≡ 0` and `x(k+1) ≡ 1 (mod n)`, and `a(n)` counts the `i < k` with
`n ∣ x(i)` (this gives `a(1) = 1`). Relative density is the limit, as `N → ∞`, of the ratio of the
counts of such primes up to `N`.
-/

namespace OMA.S_oeis_a322906

/-- The 3-Fibonacci numbers A006190. -/
def fib3 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 3 * fib3 (n + 1) + fib3 n

/-- The fundamental Pisano period of the 3-Fibonacci numbers mod `n`. -/
noncomputable def per (n : ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ fib3 k % n = 0 ∧ fib3 (k + 1) % n = 1 % n}

/-- A322906(n): the number of zeros in the fundamental period. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range (per n)).filter (fun i => n ∣ fib3 i)).card

/-- The first set of residue classes mod 104. -/
def C1 : Finset ℕ := {1, 9, 17, 25, 49, 81}

/-- The second set of residue classes mod 104. -/
def C2 : Finset ℕ := {29, 53, 61, 69, 77, 101}

/-- The number of primes `p ≤ N` with `p mod 104` in `C` and `a(p^e) = v`. -/
noncomputable def cnt (C : Finset ℕ) (e v N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun p => p.Prime ∧ p % 104 ∈ C ∧ a (p ^ e) = v)).card

/-- The number of primes `p ≤ N` with `p mod 104` in `C`. -/
def tot (C : Finset ℕ) (N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun p => p.Prime ∧ p % 104 ∈ C)).card

/-- The relative density of the primes with residue in `C` and `a(p^e) = v` is `c`. -/
def RelDens (C : Finset ℕ) (e v : ℕ) (c : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ => (cnt C e v N : ℝ) / tot C N) Filter.atTop (nhds c)

theorem main :
    ∀ e : ℕ, 1 ≤ e →
      (RelDens C1 e 1 (1 / 6) ∧ RelDens C1 e 2 (2 / 3) ∧ RelDens C1 e 4 (1 / 6)) ∧
      (RelDens C2 e 1 (1 / 2) ∧ RelDens C2 e 4 (1 / 2)) := by
  sorry

end OMA.S_oeis_a322906

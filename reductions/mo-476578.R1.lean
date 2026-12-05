import OMAStatements.S_mo_476578
import Mathlib

/-!
# Reduction of MathOverflow 476578 (Zhi-Wei Sun)

`S` is the set of quotients `sigma(n) / phi(n)` over `n >= 1`, and the question is
whether `S` is all of `{r : Q | 1 <= r}`.

This reduction splits the equality into the two inclusions.

* `H1` is the inclusion `S` into `{r >= 1}`, and it is PROVED below (`h1_proof`).
  The content is just `sigma(n) >= n >= phi(n) > 0` for `n >= 1`: the divisor `n`
  is one of the divisors summed by `sigma 1 n`, Euler's totient is at most `n`,
  and it is positive for positive `n`, so the quotient is at least one.
* `H2` is the reverse inclusion: every rational `r >= 1` is of the form
  `sigma(n)/phi(n)`. This is Sun's open conjecture and is left as a hypothesis.

`main` glues the two inclusions by antisymmetry.

Honest scope: `H1` is elementary and is proved. `H2` is not proved here and nothing
below is evidence for it. Note that the standard multiplicativity formula
`sigma(p^e)/phi(p^e) = (1 - p^(-(e+1))) / (1 - 1/p)^2` only produces a sparse
family of values, and the known witnesses for `41/2` and `41/19` are already
`n = 25604040` and `n = 121473159`, so no small-scale search substitutes for a
construction.
-/

namespace OMA.R_mo_476578_R1

open OMA.S_mo_476578

/-- `sigma(n) >= n`, since `n` divides itself. -/
lemma sigma1_ge_self (n : ℕ) (hn : 0 < n) : n ≤ ArithmeticFunction.sigma 1 n := by
  rw [ArithmeticFunction.sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i)
    (Nat.mem_divisors_self n (by omega))

/-- Euler's totient is positive on positive integers, read in `ℚ`. -/
lemma phi_pos (n : ℕ) (hn : 0 < n) : 0 < (n.totient : ℚ) := by
  have := Nat.totient_pos.mpr hn
  exact_mod_cast this

/-- The inclusion `S ⊆ {r | 1 ≤ r}`. -/
def H1 : Prop := S ⊆ {r : ℚ | 1 ≤ r}

/-- The reverse inclusion `{r | 1 ≤ r} ⊆ S`: Sun's conjecture. -/
def H2 : Prop := {r : ℚ | 1 ≤ r} ⊆ S

/-- `H1`, proved: every value `sigma(n)/phi(n)` with `n >= 1` is at least one. -/
theorem h1_proof : H1 := by
  rintro r ⟨n, hn, rfl⟩
  have hsig := sigma1_ge_self n hn
  have hphi : n.totient ≤ n := Nat.totient_le n
  have hphipos := phi_pos n hn
  have hs : (n : ℚ) ≤ (ArithmeticFunction.sigma 1 n : ℚ) := by exact_mod_cast hsig
  have hp : (n.totient : ℚ) ≤ (n : ℚ) := by exact_mod_cast hphi
  show (1 : ℚ) ≤ (ArithmeticFunction.sigma 1 n : ℚ) / (n.totient : ℚ)
  rw [le_div_iff₀ hphipos]
  calc (1 : ℚ) * (n.totient : ℚ) = (n.totient : ℚ) := one_mul _
    _ ≤ (n : ℚ) := hp
    _ ≤ (ArithmeticFunction.sigma 1 n : ℚ) := hs

theorem main : H1 → H2 → type_of% @OMA.S_mo_476578.main := by
  intro h1 h2
  exact Set.Subset.antisymm h1 h2

end OMA.R_mo_476578_R1

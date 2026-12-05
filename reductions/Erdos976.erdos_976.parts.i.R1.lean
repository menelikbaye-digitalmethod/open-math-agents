import FormalConjectures.ErdosProblems.«976»

-- Credit: @Oceanswave

open Filter Asymptotics Polynomial

namespace OMA.R_Erdos976_erdos_976_parts_i_R1

/-- Lossless pure-`ℕ`/`ℤ` rational-exponent single-term reduction of Erdős Problem #976(i):
eliminates `=O[atTop]`, `Real.rpow`, `ℝ`, `Erdos976.F`, `Nat.maxPrimeFac`, and the product
`∏ m ∈ Icc 1 n, f.eval m` (using that an irreducible `f : ℤ[X]` of degree `≥ 2` has no integer
roots) into the existence of `k, C, N₀` such that for all `n ≥ N₀`, some `1 ≤ m ≤ n` has a
prime factor `p ∣ f(m)` satisfying `n ^ (k + 1) ≤ (C * p) ^ k`. -/
def H1 : Prop :=
  (∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
      ∃ k C N₀ : ℕ, 1 ≤ k ∧ 1 ≤ C ∧ ∀ n ≥ N₀,
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
          ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ f.eval (m : ℤ) ∧ n ^ (k + 1) ≤ (C * p) ^ k) →
  ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    ∃ c > (0 : ℝ), (fun n : ℕ ↦ (n : ℝ) ^ (1 + c)) =O[atTop] fun n ↦ (Erdos976.F f n : ℝ)

/-- Pure-`ℕ`/`ℤ` single-value prime divisor superlinear lower bound `n ^ (k + 1) ≤ (C * p) ^ k`. -/
def H2 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    ∃ k C N₀ : ℕ, 1 ≤ k ∧ 1 ≤ C ∧ ∀ n ≥ N₀,
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ f.eval (m : ℤ) ∧ n ^ (k + 1) ≤ (C * p) ^ k

theorem main : H1 → H2 → type_of% @Erdos976.erdos_976.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos976_erdos_976_parts_i_R1

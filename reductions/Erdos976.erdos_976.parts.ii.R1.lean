import FormalConjectures.ErdosProblems.«976»

open Filter Polynomial

namespace OMA.R_Erdos976_erdos_976_parts_ii_R1

/-- Proving that every irreducible polynomial `f : ℤ[X]` of degree `≥ 2` has no integer roots
(hence `∏_{1 ≤ m ≤ n} f(m) ≠ 0`) eliminates `Erdos976.F`, `Finset.prod`, `natAbs`,
`Nat.maxPrimeFac`, `=O[atTop]`, and `ℝ`, reducing Erdős Problem 976(ii) to finding for every
large `n` an integer `1 ≤ m ≤ n` and prime `p ∣ f(m)` with `n ^ f.natDegree ≤ C * p`. -/
def H1 : Prop :=
  (∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
      ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n →
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ f.eval (m : ℤ) ∧
          n ^ f.natDegree ≤ C * p) →
  ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    (fun n : ℕ ↦ (n : ℝ) ^ f.natDegree) =O[atTop] fun n ↦ (Erdos976.F f n : ℝ)

/-- For every irreducible `f : ℤ[X]` of degree `≥ 2`, there exist `C ≥ 1` and `N₀` such that for
every `n ≥ N₀` there are `1 ≤ m ≤ n` and a prime `p` with `(p : ℤ) ∣ f.eval m` and
`n ^ f.natDegree ≤ C * p`. -/
def H2 : Prop :=
  ∀ f : ℤ[X], Irreducible f → 2 ≤ f.natDegree →
    ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ f.eval (m : ℤ) ∧
        n ^ f.natDegree ≤ C * p

theorem main : H1 → H2 → type_of% @Erdos976.erdos_976.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos976_erdos_976_parts_ii_R1

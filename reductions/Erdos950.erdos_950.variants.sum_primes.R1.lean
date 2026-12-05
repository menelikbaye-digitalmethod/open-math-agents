import FormalConjectures.ErdosProblems.«950»

/-! Reduction of Erdős Problem 950's prime-restricted second moment.  This is complementary to
the moment-stability reduction R2.  Centering `f(p)` at `1` gives the exact identity
`sum f(p)^2 = π(x) + 2 sum(f(p)-1) + sum(f(p)-1)^2`.  H1 is the normalized mean-deviation core,
H2 the normalized mean-square-deviation core, and H3 the algebraic asymptotic transfer. -/

namespace OMA.R_Erdos950_erdos_950_variants_sum_primes_R1

open Filter Asymptotics
open scoped Topology Nat.Prime

/-- Centered first-moment core: the mean deviation of `f(p)` from `1` over primes below `x` is
negligible relative to `π(x)`. -/
def H1 : Prop :=
  Tendsto (fun x : ℕ ↦
    (∑ p ∈ (Finset.range x).filter Prime, (Erdos950.f p - 1)) / (π x : ℝ)) atTop (𝓝 0)

/-- Centered second-moment core: the mean squared deviation of `f(p)` from `1` over primes below
`x` is negligible relative to `π(x)`. -/
def H2 : Prop :=
  Tendsto (fun x : ℕ ↦
    (∑ p ∈ (Finset.range x).filter Prime, (Erdos950.f p - 1) ^ 2) / (π x : ℝ)) atTop (𝓝 0)

/-- Algebraic asymptotic transfer: the exact centered-square identity turns the two deviation
estimates into the claimed second-moment asymptotic. -/
def H3 : Prop :=
  Tendsto (fun x : ℕ ↦
    (∑ p ∈ (Finset.range x).filter Prime, (Erdos950.f p - 1)) / (π x : ℝ)) atTop (𝓝 0) →
  Tendsto (fun x : ℕ ↦
    (∑ p ∈ (Finset.range x).filter Prime, (Erdos950.f p - 1) ^ 2) / (π x : ℝ)) atTop (𝓝 0) →
  (fun x : ℕ ↦ ∑ p ∈ (Finset.range x).filter Prime, (Erdos950.f p) ^ 2) ~[atTop]
    fun x ↦ (π x : ℝ)

theorem main : H1 → H2 → H3 → type_of% @Erdos950.erdos_950.variants.sum_primes := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos950_erdos_950_variants_sum_primes_R1

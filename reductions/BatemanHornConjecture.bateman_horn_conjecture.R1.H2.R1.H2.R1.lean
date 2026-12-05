import OMAReductions.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Bateman–Horn Series Convergence: Abel Summation Reduction to Prime Ideal Theorem Error Bound

`BatemanHornConjecture.bateman_horn_conjecture.R1.H2.R1.H2` asks for the finite prime-window Cauchy
tail `k * |∑ p ∈ Nat.primesBelow n \ Nat.primesBelow m, ((OmegaP {f} p : ℝ) - 1) / p| ≤ 1` for
every irreducible polynomial `f : ℤ[X]` satisfying `BunyakovskyCondition f` with `2 ≤ f.natDegree`.

This reduction applies **Abel summation (summation by parts)** to reduce the reciprocal-weighted
finite-window Cauchy bound to the unconditional Landau / Prime Ideal Theorem counting error bound:
`|∑ p ∈ Nat.primesBelow N, ((OmegaP {f} p : ℝ) - 1)| ≤ C * N / (Real.log N) ^ 2` for `N ≥ 3`.

Using exact partial summation on `Finset.Ico m n` together with the elementary inequality
`1 / (j * (log (j + 1)) ^ 2) ≤ 2 * (1 / log j - 1 / log (j + 1))` (from `log (j / (j + 1)) ≤
-1 / (j + 1)`), any `O(N / (log N) ^ 2)` bound on `E(N) = ∑_{p < N} a p` yields
`|∑_{m ≤ p < n} a p / p| ≤ 5 * C / log m`, giving the Cauchy window bound for `5 * C * k ≤ log M`.

* `H1`: General Abel-summation bridge: for any `a : ℕ → ℝ`, `|∑_{p < N} a p| ≤ C * N / (log N)^2`
  (`N ≥ 3`) implies the finite prime-window Cauchy bound for `∑ a p / p`.
* `H2`: Prime Ideal Theorem / Landau cancellation bound for irreducible `f : ℤ[X]` of degree `≥ 2`:
  `∃ C ≥ 0, ∀ N ≥ 3, |∑ p ∈ Nat.primesBelow N, ((OmegaP {f} p : ℝ) - 1)| ≤ C * N / (log N) ^ 2`.
-/

namespace OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H2_R1_H2_R1

/-- General Abel-summation bridge: an `O(N / (log N)^2)` bound on unweighted prime partial sums
`∑_{p < N} a p` implies the finite prime-window Cauchy tail for `∑ a p / p`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℝ, ∀ C : ℝ, 0 ≤ C →
    (∀ N : ℕ, 3 ≤ N →
      |∑ p ∈ Nat.primesBelow N, a p| ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) →
    ∀ k : ℕ, 1 ≤ k → ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n →
      (k : ℝ) * |∑ p ∈ Nat.primesBelow n \ Nat.primesBelow m, a p / (p : ℝ)| ≤ 1

/-- Prime Ideal Theorem / Landau–Chebotarev counting error bound for irreducible `f : ℤ[X]` of
degree `≥ 2`: the unweighted prime discrepancy `∑_{p < N} (ω_f(p) - 1)` is `O_f(N / (log N)^2)`. -/
def H2 : Prop :=
  ∀ f : Polynomial ℤ, BunyakovskyCondition f → 2 ≤ f.natDegree →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N →
      |∑ p ∈ Nat.primesBelow N, ((BatemanHornConjecture.OmegaP {f} p : ℝ) - 1)| ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ 2

theorem main : H1 → H2 → OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 f hf hdeg k hk
  obtain ⟨C, hC, hbound⟩ := h2 f hf hdeg
  exact h1 (fun p => (BatemanHornConjecture.OmegaP {f} p : ℝ) - 1) C hC hbound k hk

end OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R1_H2_R1_H2_R1

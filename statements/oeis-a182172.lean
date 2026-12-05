import Mathlib

/-!
# OEIS A182172: asymptotics of standard Young tableaux with at most k rows

Source: https://oeis.org/A182172
Credit: @max-otc

Claim (Kotesovec's conjecture): for fixed k, as n → ∞,
A(n,k) ~ k^n / π^(k/2) * (k/n)^(k(k-1)/4) * ∏_{j=1..k} Γ(j/2).
Conventions: A(n,k) is the number of length-n words over a k-letter alphabet in which every prefix
has letter counts weakly decreasing (the OEIS comment, equivalent to SYT with n cells and height ≤ k).
k is fixed (all k ≥ 0 are covered) and n → ∞; real powers and Real.Gamma are used on the right side.
-/

namespace OMA.S_oeis_a182172

/-- Number of length-n words over `Fin k` such that for every prefix, the count of letter `j`
is at most the count of letter `i` whenever `i ≤ j`. -/
noncomputable def A (n k : ℕ) : ℕ :=
  Set.ncard {w : Fin n → Fin k | ∀ m ≤ n, ∀ i j : Fin k, i ≤ j →
    (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t = j)).card ≤
    (Finset.univ.filter (fun t : Fin n => t.val < m ∧ w t = i)).card}

theorem main : ∀ k : ℕ, Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (A n k : ℝ))
    (fun n : ℕ => (k : ℝ) ^ n / Real.pi ^ ((k : ℝ) / 2) *
      (((k : ℝ) / (n : ℝ)) ^ ((k : ℝ) * ((k : ℝ) - 1) / 4)) *
      ∏ j ∈ Finset.Icc 1 k, Real.Gamma ((j : ℝ) / 2)) := by
  sorry

end OMA.S_oeis_a182172

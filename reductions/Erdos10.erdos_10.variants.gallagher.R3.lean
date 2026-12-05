import FormalConjectures.ErdosProblems.«10»
import Mathlib

-- Reduction Erdos10.erdos_10.variants.gallagher.R3 of Erdős Problem 10 — gallagher
-- Credit: @hafidh561
-- H1 is Gallagher's mean square theorem (Theorem 1, display (3), p.125 of Invent. Math. 29
-- (1975) 125-142, base g = 2): the count r(k,N,n) of representations n = p + 2^v_1 + ... + 2^v_k
-- with p prime and 1 <= v_i <= log_2 N has an L2 bound. H2 is the elementary variance/parity
-- transfer from that bound to lower density of primes plus k+1 powers of 2. H3 is log^2(2k)/k -> 0.
-- H1 is formalised without sorry in sthubbar/goldbach-lean entries/gallagher1975
-- (LeanLab.Linnik.Gallagher1975.Theorem1, Lean 4.35.0-rc3); H2 and H3 are elementary.

open Finset Filter Erdos10

namespace OMA.R_Erdos10_erdos_10_variants_gallagher_R3

def H1 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k → ∃ Nk : ℕ, ∀ N : ℕ, Nk ≤ N →
    (∑ n ∈ (Finset.range (N + 1)).filter Odd, ((((Finset.range (n + 1) ×ˢ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 (Nat.log 2 N))).filter (fun x => x.1.Prime ∧ n = x.1 + ∑ i : Fin k, 2 ^ (x.2 i))).card : ℝ) - 2 * ((Nat.log 2 N : ℝ)) ^ k / Real.log (N : ℝ)) ^ 2) ≤ C * (Real.log (2 * (k : ℝ))) ^ 2 / (k : ℝ) * (N : ℝ) * ((Nat.log 2 N : ℝ)) ^ (2 * k - 2)

def H2 : Prop :=
  ∀ (k : ℕ) (C : ℝ), 1 ≤ k → 0 ≤ C →
    (∀ᶠ N : ℕ in atTop, (∑ n ∈ (Finset.range (N + 1)).filter Odd, ((((Finset.range (n + 1) ×ˢ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 (Nat.log 2 N))).filter (fun x => x.1.Prime ∧ n = x.1 + ∑ i : Fin k, 2 ^ (x.2 i))).card : ℝ) - 2 * ((Nat.log 2 N : ℝ)) ^ k / Real.log (N : ℝ)) ^ 2) ≤ C * (Real.log (2 * (k : ℝ))) ^ 2 / (k : ℝ) * (N : ℝ) * ((Nat.log 2 N : ℝ)) ^ (2 * k - 2)) →
    ∀ ε : ℝ, 0 < ε → 8 * C * (Real.log (2 * (k : ℝ))) ^ 2 * (Real.log 2) ^ 2 / (k : ℝ) ≤ ε →
      1 - ε ≤ (sumPrimeAndTwoPows (k + 1)).lowerDensity

def H3 : Prop :=
  ∀ (C : ℝ) (ε : ℝ), 0 ≤ C → 0 < ε → ∃ k : ℕ, 1 ≤ k ∧ 8 * C * (Real.log (2 * (k : ℝ))) ^ 2 * (Real.log 2) ^ 2 / (k : ℝ) ≤ ε

theorem main : H1 → H2 → H3 → type_of% @Erdos10.erdos_10.variants.gallagher := by
  intro h1 h2 h3 ε hε
  obtain ⟨C, hC0, hC⟩ := h1
  obtain ⟨k, hk1, hkε⟩ := h3 C ε hC0 hε
  obtain ⟨Nk, hN⟩ := hC k hk1
  exact ⟨k + 1, h2 k C hk1 hC0 (Filter.eventually_atTop.2 ⟨Nk, hN⟩) ε hε hkε⟩

end OMA.R_Erdos10_erdos_10_variants_gallagher_R3

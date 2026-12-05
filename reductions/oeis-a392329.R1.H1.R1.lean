import OMAReductions.R_oeis_a392329_R1

-- Reduction oeis-a392329.R1.H1.R1 of step oeis-a392329.R1.H1
-- Credit: @Alewawa

namespace OMA.R_oeis_a392329_R1_H1_R1

open OMA.S_oeis_a392329

/-- The orbit of each prime congruent to 1 modulo 6 is bounded. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 6 = 1 → ∃ B : ℕ, ∀ n : ℕ, g^[n] p ≤ B

/-- Every cycle reached from a prime congruent to 1 modulo 6 meets the interval from 1 to 47. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 6 = 1 → ∀ i j : ℕ,
    i < j → g^[i] p = g^[j] p →
      ∃ t : ℕ, i ≤ t ∧ t < j ∧ 0 < g^[t] p ∧ g^[t] p ≤ 47

private theorem smallReach :
    ∀ p : Fin 48, 0 < p.val →
      ∃ k : Fin 23, g^[k.val] p.val = 13 ∨ g^[k.val] p.val = 47 := by
  decide +kernel

theorem main : H1 → H2 → OMA.R_oeis_a392329_R1.H1 := by
  intro hbounded hcycles x _ hprime
  have hfirst : g x = 6 * x + 1 := by
    simp [g, gpf, hprime.primeFactors]
  have hfirstPrime : (g x).Prime := by rwa [hfirst]
  have hfirstMod : g x % 6 = 1 := by
    rw [hfirst]
    omega
  obtain ⟨B, hB⟩ := hbounded (g x) hfirstPrime hfirstMod
  obtain ⟨i, j, hij, heq⟩ := (Set.finite_Iic B).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => g^[n] (g x)) hB
  obtain ⟨t, _, _, htpos, htbound⟩ := hcycles (g x) hfirstPrime hfirstMod i j hij heq
  obtain ⟨k, hk⟩ := smallReach ⟨_, Nat.lt_succ_of_le htbound⟩ htpos
  refine ⟨(k.val + t) + 1, ?_⟩
  simpa only [Function.iterate_succ_apply, Function.iterate_add_apply] using hk

end OMA.R_oeis_a392329_R1_H1_R1

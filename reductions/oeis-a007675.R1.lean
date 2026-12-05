import OMAStatements.S_oeis_a007675
import Mathlib

-- Reduction oeis-a007675.R1 of A007675: for every prime p, p# - 1, p# and p# + 1 are squarefree.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A007675 to the two neighbours of the primorial
Credit: @loopstudioapp

Proved here: p# is squarefree, being a product of distinct primes, which are pairwise coprime.
Left: p# - 1 is squarefree (H1) and p# + 1 is squarefree (H2).
-/

namespace OMA.R_oeis_a007675_R1

open OMA.S_oeis_a007675

def H1 : Prop := ∀ p : ℕ, Nat.Prime p → Squarefree (OMA.S_oeis_a007675.primorial p - 1)

def H2 : Prop := ∀ p : ℕ, Nat.Prime p → Squarefree (OMA.S_oeis_a007675.primorial p + 1)

lemma sqf_primorial (p : ℕ) : Squarefree (OMA.S_oeis_a007675.primorial p) := by
  unfold OMA.S_oeis_a007675.primorial
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    simp only [Function.onFun, id]
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes ha.2 hb.2).mpr hab)
  · intro a ha
    simp only [Finset.mem_filter] at ha
    exact ha.2.prime.squarefree

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007675.main := by
  intro h1 h2 p hp
  exact ⟨h1 p hp, sqf_primorial p, h2 p hp⟩

end OMA.R_oeis_a007675_R1

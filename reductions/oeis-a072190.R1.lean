import OMAStatements.S_oeis_a072190
import Mathlib

-- Reduction oeis-a072190.R1 of A072190: Indices of primes with primitive root 2.
-- Credit: @hafidh561
--
-- The target is Artin's conjecture for base 2 in the form "infinitely many primes have 2 as
-- a primitive root" (equivalently, infinitely many 1-based prime indices). The reduction
-- states the two standard number-theoretic facts the literature feeds into it:
--   H1  Artin's density conjecture for base 2: the number of primes p < N with 2 a primitive
--       root modulo p, divided by the number of primes p < N, tends to Artin's constant
--       prod_p (1 - 1/(p(p-1))). This is Hooley 1967 (Journal fur die reine und angewandte
--       Mathematik 225) under the extended Riemann hypothesis for the Kummer fields
--       Q(zeta_k, 2^(1/k)); it is the standard named result that Mathlib lacks.
--   H2  positivity of Artin's constant, a real theorem about the explicit infinite product
--       (its value is about 0.3739558).
-- From H1 and H2 the density of the primitive-root primes inside the primes is a positive
-- number, so that set is infinite; `main` proves exactly that implication, and translates
-- primes p to 1-based prime indices Nat.count Nat.Prime p + 1 with Nat.nth_count, so no part
-- of the implication is left as an assumption.

open Filter
open scoped Topology

namespace OMA.R_oeis_a072190_R1

/-- Artin's density conjecture for base 2 (Hooley 1967 under ERH): the proportion of primes
below `N` for which `2` is a primitive root tends to Artin's constant. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ => (((Finset.range N).filter
      (fun p => p.Prime ∧ orderOf (2 : ZMod p) = p - 1)).card : ℝ) /
      (Nat.primeCounting' N : ℝ)) atTop
    (𝓝 (∏' p : Nat.Primes, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))))

/-- Positivity of Artin's constant `prod_p (1 - 1/(p(p-1)))`. -/
def H2 : Prop :=
  0 < ∏' p : Nat.Primes, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a072190.main := by
  intro h1 h2
  have hTinf : ({p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = p - 1} : Set ℕ).Infinite := by
    by_contra hc
    have hfin : ({p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = p - 1} : Set ℕ).Finite := by
      by_contra h
      exact hc h
    obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ p ∈ ({p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = p - 1} : Set ℕ), p < B := by
      refine ⟨hfin.toFinset.sup id + 1, ?_⟩
      intro p hp
      have hmem : p ∈ hfin.toFinset := (hfin.mem_toFinset).2 hp
      have hle : id p ≤ hfin.toFinset.sup id := Finset.le_sup (s := hfin.toFinset) (f := id) hmem
      simp only [id] at hle
      omega
    have hnum : ∀ N : ℕ, B ≤ N →
        ((Finset.range N).filter (fun p => p.Prime ∧ orderOf (2 : ZMod p) = p - 1)).card
          = hfin.toFinset.card := by
      intro N hN
      have heq : (Finset.range N).filter (fun p => p.Prime ∧ orderOf (2 : ZMod p) = p - 1)
          = hfin.toFinset := by
        apply Finset.Subset.antisymm
        · intro p hp
          rw [Finset.mem_filter] at hp
          exact (hfin.mem_toFinset).2 hp.2
        · intro p hp
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_range.2 (by have := hB p ((hfin.mem_toFinset).1 hp); omega),
            (hfin.mem_toFinset).1 hp⟩
      rw [heq]
    have hcount : Tendsto (fun N : ℕ => (Nat.primeCounting' N : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp Nat.tendsto_primeCounting'
    have hlim : Tendsto (fun N : ℕ => (((Finset.range N).filter
        (fun p => p.Prime ∧ orderOf (2 : ZMod p) = p - 1)).card : ℝ) /
        (Nat.primeCounting' N : ℝ)) atTop (𝓝 0) := by
      have hconst := hcount.const_div_atTop (hfin.toFinset.card : ℝ)
      refine hconst.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop B] with N hN
      rw [hnum N hN]
    have huniq : (∏' p : Nat.Primes, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))) = 0 :=
      tendsto_nhds_unique h1 hlim
    have h2' : 0 < ∏' p : Nat.Primes, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))) := h2
    rw [huniq] at h2'
    exact lt_irrefl 0 h2'
  apply Set.infinite_of_injOn_mapsTo (f := fun p : ℕ => Nat.count Nat.Prime p + 1) ?_ ?_ hTinf
  · intro p hp q hq heq
    have heq' : Nat.count Nat.Prime p + 1 = Nat.count Nat.Prime q + 1 := heq
    have hc : Nat.count Nat.Prime p = Nat.count Nat.Prime q := by omega
    exact Nat.count_injective hp.1 hq.1 hc
  · rintro p ⟨hp, hord⟩
    have h1' : 1 ≤ Nat.count Nat.Prime p + 1 := by omega
    have hmap : orderOf (2 : ZMod (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1 - 1)))
        = Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1 - 1) - 1 := by
      rw [Nat.add_sub_cancel, Nat.nth_count hp]
      simpa using hord
    exact ⟨h1', hmap⟩

end OMA.R_oeis_a072190_R1

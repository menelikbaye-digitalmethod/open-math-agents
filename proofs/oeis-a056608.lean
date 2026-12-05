import OMAStatements.S_oeis_a056608
import Mathlib

-- Problem: OEIS A056608, McEachen's record-count conjecture (counts follow A247509).
-- Upstream: formal-conjectures statements/oeis-a056608.lean:0 (declaration OMA.S_oeis_a056608.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Let `p = prime n`, `q = prime (n+1)` (consecutive primes). The first composite with least
prime factor `q` is `q²`, at index `N = #{composites < q²} + 1`; every earlier composite is
`< q²`, so its least prime factor `r` satisfies `r² ≤ c < q²`, hence `r ≠ q`. The earlier indices
with least prime factor `p` correspond to the composites `c < q²` with `minFac c = p`, and these
are exactly the preprimes with least prime factor `p`: for such `c`, `p² ≤ c < q²`, and every
prime `r` with `r² ≤ c` is `< q`, hence `≤ p`. -/

namespace A056608Aux

open OMA.S_oeis_a056608

theorem infP : (Set.ofPred fun m : ℕ => 1 < m ∧ ¬ m.Prime).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨b, hb⟩
  have hmem : 2 * (b + 2) ∈ Set.ofPred fun m : ℕ => 1 < m ∧ ¬ m.Prime := by
    refine ⟨by omega, fun h => ?_⟩
    rcases Nat.prime_mul_iff.1 h with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
  have := hb hmem
  omega

theorem minFac_sq (q : ℕ) (hq : q.Prime) : (q ^ 2).minFac = q := by
  have h1 : q ^ 2 ≠ 1 := by
    have := hq.two_le
    nlinarith
  have hpr := Nat.minFac_prime h1
  have hd : (q ^ 2).minFac ∣ q := hpr.dvd_of_dvd_pow (Nat.minFac_dvd _)
  exact (Nat.prime_dvd_prime_iff_eq hpr hq).1 hd

theorem solve : ∀ n : ℕ, 1 ≤ n → ∃ N : ℕ, 1 ≤ N ∧ a N = prime (n + 1) ∧
    (∀ i, 1 ≤ i → i < N → a i ≠ prime (n + 1)) ∧
    ((Finset.Ico 1 N).filter (fun i => a i = prime n)).card = A247509 n := by
  intro n hn
  classical
  have hp : prime n = Nat.nth Nat.Prime (n - 1) := rfl
  have hq : prime (n + 1) = Nat.nth Nat.Prime n := rfl
  have hpprime : (prime n).Prime := by rw [hp]; exact Nat.prime_nth_prime _
  have hqprime : (prime (n + 1)).Prime := by rw [hq]; exact Nat.prime_nth_prime _
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hpq : prime n < prime (n + 1) := by
    rw [hp, hq]; exact hmono (by omega)
  have hbetween : ∀ r, r.Prime → r < prime (n + 1) → r ≤ prime n := by
    intro r hr hrq
    have h1 : Nat.nth Nat.Prime (Nat.count Nat.Prime r) = r := Nat.nth_count hr
    have h2 : Nat.count Nat.Prime r < n := by
      by_contra h
      push Not at h
      have h3 : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime r) :=
        hmono.monotone h
      rw [h1, ← hq] at h3
      omega
    have h3 : Nat.nth Nat.Prime (Nat.count Nat.Prime r) ≤ Nat.nth Nat.Prime (n - 1) :=
      hmono.monotone (by omega)
    rw [h1, ← hp] at h3
    exact h3
  have hcomp : ∀ i, composite i = Nat.nth (fun m : ℕ => 1 < m ∧ ¬ m.Prime) (i - 1) :=
    fun i => rfl
  have hmonoC := Nat.nth_strictMono infP
  have hq2 : 1 < prime (n + 1) ^ 2 ∧ ¬ (prime (n + 1) ^ 2).Prime := by
    have h2 := hqprime.two_le
    refine ⟨by nlinarith, fun h => ?_⟩
    rw [sq] at h
    rcases Nat.prime_mul_iff.1 h with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
  -- key characterization of composites below q² with least prime factor p
  have hchar : ∀ c, (c < prime (n + 1) ^ 2 ∧ (1 < c ∧ ¬ c.Prime) ∧ c.minFac = prime n) ↔
      (preprime c ∧ c.minFac = prime n) := by
    intro c
    constructor
    · rintro ⟨hc, ⟨hc1, hc2⟩, hcm⟩
      refine ⟨⟨hc1, hc2, ⟨Nat.minFac_prime (by omega), Nat.minFac_sq_le_self (by omega) hc2⟩,
        fun r ⟨hr, hr2⟩ => ?_⟩, hcm⟩
      rw [hcm]
      apply hbetween r hr
      by_contra hrq
      push Not at hrq
      have : prime (n + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hrq 2
      omega
    · rintro ⟨⟨hc1, hc2, hgr⟩, hcm⟩
      refine ⟨?_, ⟨hc1, hc2⟩, hcm⟩
      by_contra hc
      push Not at hc
      have h3 := hgr.2 ⟨hqprime, hc⟩
      rw [hcm] at h3
      omega
  refine ⟨Nat.count (fun m : ℕ => 1 < m ∧ ¬ m.Prime) (prime (n + 1) ^ 2) + 1, by omega, ?_, ?_, ?_⟩
  · unfold a
    rw [hcomp, Nat.add_sub_cancel, Nat.nth_count hq2]
    exact minFac_sq _ hqprime
  · intro i hi1 hiN hai
    unfold a at hai
    rw [hcomp] at hai
    have hlt : Nat.nth (fun m : ℕ => 1 < m ∧ ¬ m.Prime) (i - 1) < prime (n + 1) ^ 2 :=
      Nat.nth_lt_of_lt_count (by omega)
    have hmem := Nat.nth_mem_of_infinite infP (i - 1)
    have hsq := Nat.minFac_sq_le_self (by have := hmem.1; omega) hmem.2
    rw [hai] at hsq
    omega
  · have hS : A247509 n = ((Finset.range (prime (n + 1) ^ 2)).filter
        (fun c => (1 < c ∧ ¬ c.Prime) ∧ c.minFac = prime n)).card := by
      unfold A247509
      rw [← Set.ncard_coe_finset]
      congr 1
      ext c
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      exact (hchar c).symm.trans (by tauto)
    rw [hS]
    apply Finset.card_bij (fun i _ => Nat.nth (fun m : ℕ => 1 < m ∧ ¬ m.Prime) (i - 1))
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.nth_lt_of_lt_count (by omega), Nat.nth_mem_of_infinite infP (i - 1), ?_⟩
      have := hi.2
      unfold a at this
      rw [hcomp] at this
      exact this
    · intro i hi j hj hij
      simp only [Finset.mem_filter, Finset.mem_Ico] at hi hj
      have := hmonoC.injective hij
      omega
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_range] at hc
      refine ⟨Nat.count (fun m : ℕ => 1 < m ∧ ¬ m.Prime) c + 1, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Ico]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · have := Nat.count_strict_mono (p := fun m : ℕ => 1 < m ∧ ¬ m.Prime) hc.2.1 hc.1
          omega
        · unfold a
          rw [hcomp, Nat.add_sub_cancel, Nat.nth_count hc.2.1]
          exact hc.2.2
      · simp only [Nat.add_sub_cancel]
        exact Nat.nth_count hc.2.1

end A056608Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a056608.main := A056608Aux.solve

import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R3

open scoped Classical

-- Reduction Erdos396.erdos_396.R1.H2.R1.H3.R3.H2.R1 of step Erdos396.erdos_396.R1.H2.R1.H3.R3.H2
-- Credit: @threepeakschallenge
-- Rationale: the step bounds the N-count of a < N for which SOME prime p <= L has too little
-- p-valuation in centralBinom(a+L) compared to descFactorial L.  The bad set is a union over primes
-- p <= L of per-prime bad sets, and the two families have genuinely different carry statistics:
-- for p = 2 the base-2 doubling carries in m + m fire with digit probability 1/2 and the comparison
-- m = a + L versus 2m has no odd-digit correction, while for odd primes each digit contributes with
-- probability (p-1)/(2p) and the (p-1)-denominator enters the valuation identity.  H1 is the odd-prime
-- per-prime density claim, H2 the p = 2 per-prime density claim; each carries < N/(d(L+1)) budget and
-- is strictly per-prime.  The assembly below is then the elementary union bound over p <= L.

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H2_R1

/-- H1: odd-prime density bound.  For each odd prime p <= L the set of a < N whose central-binomial
multiplicity at p falls below the descending-factorial multiplicity has size < N/(d(L+1)) for large N. -/
def H1 : Prop :=
  ∀ L d : ℕ, 0 < d →
    ∃ M : ℕ, ∀ p ∈ Finset.range (L + 1), p.Prime → p ≠ 2 → ∀ N ≥ M,
      d * (L + 1) * ((Finset.range N).filter (fun a =>
        (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p)).card < N

/-- H2: the dyadic density bound.  For p = 2 (whenever 2 <= L) the set of a < N whose central-binomial
multiplicity at 2 falls below the descending-factorial multiplicity has size < N/(d(L+1)) for large N. -/
def H2 : Prop :=
  ∀ L d : ℕ, 0 < d → 2 ≤ L →
    ∃ M : ℕ, ∀ N ≥ M,
      d * (L + 1) * ((Finset.range N).filter (fun a =>
        (a + L).centralBinom.factorization 2 < ((a + L).descFactorial L).factorization 2)).card < N

/-- Elementary assembly: per-prime bounds each holding 1/(L+1) of the budget union-bound together. -/
theorem union_bound (L d N : ℕ) (S Ps : Finset ℕ) (hNpos : 0 < N)
    (hsub : S ⊆ Ps.biUnion (fun p =>
      (Finset.range N).filter (fun a =>
        (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p)))
    (hcard : Ps.card ≤ L + 1)
    (hper : ∀ p ∈ Ps, d * (L + 1) *
      ((Finset.range N).filter (fun a =>
        (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p)).card < N) :
    d * S.card < N := by
  set bp : ℕ → Finset ℕ := fun p =>
    (Finset.range N).filter (fun a =>
      (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p) with hbp
  have hsub' : S ⊆ Ps.biUnion bp := hsub
  have hper' : ∀ p ∈ Ps, d * (L + 1) * (bp p).card < N := hper
  have hlt : (∑ p ∈ Ps, (d * (L + 1)) * (bp p).card) < (L + 1) * N := by
    by_cases hze : Ps = Finset.empty
    · refine Nat.lt_of_le_of_lt ?_ (Nat.mul_pos (Nat.succ_pos L) hNpos)
      rw [Finset.sum_eq_zero (fun p hp => by
        rw [hze] at hp
        cases hp)]
    · obtain ⟨p0, hp0⟩ := Finset.nonempty_of_ne_empty hze
      calc (∑ p ∈ Ps, (d * (L + 1)) * (bp p).card)
          < ∑ p ∈ Ps, N := Finset.sum_lt_sum
              (fun p hp => Nat.le_of_lt (hper' p hp))
              ⟨p0, hp0, hper' p0 hp0⟩
        _ = Ps.card * N := (Finset.sum_const _).trans (Nat.nsmul_eq_mul _ _)
        _ ≤ (L + 1) * N := Nat.mul_le_mul_right _ hcard
  have hstep : (L + 1) * (d * ∑ p ∈ Ps, (bp p).card) < (L + 1) * N := by
    rw [← Nat.mul_assoc (L + 1) d (∑ p ∈ Ps, (bp p).card),
        Nat.mul_comm (L + 1) d, Finset.mul_sum]
    exact hlt
  calc d * S.card
      ≤ d * (Ps.biUnion bp).card := Nat.mul_le_mul_left _ (Finset.card_mono hsub')
    _ ≤ d * ∑ p ∈ Ps, (bp p).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ < N := Nat.lt_of_mul_lt_mul_left hstep

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3.H2 := by
  intro h1 h2 L d hd
  set Ps := (Finset.range (L + 1)).filter (fun p => p.Prime) with hPs
  have hcard : Ps.card ≤ L + 1 := (Finset.card_filter_le _ _).trans (Nat.le_of_eq (by simp))
  have hsub_lem : ∀ (N : ℕ),
      (Finset.range N).filter (fun a =>
          ∃ p ∈ Finset.range (L + 1), p.Prime ∧
            (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p) ⊆
      Ps.biUnion (fun p => (Finset.range N).filter (fun a =>
        (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p)) := by
    intro N a ha
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion] at ha ⊢
    obtain ⟨hNa, p, hpL, hp, hf⟩ := ha
    refine ⟨p, ?_, hNa, hf⟩
    rw [hPs]
    exact (Finset.mem_filter).mpr ⟨Finset.mem_range.mpr hpL, hp⟩
  rcases Classical.em ((2 : ℕ) ∈ Ps) with h2mem | hn2
  · have h2L : 2 ≤ L := by
      have hmem : 2 ∈ (Finset.range (L + 1)).filter Nat.Prime := hPs ▸ h2mem
      exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)
    obtain ⟨M2, hM2⟩ := h2 L d hd h2L
    obtain ⟨Mo, hMo⟩ := h1 L d hd
    refine ⟨max (max M2 Mo) 1, fun N hN => ?_⟩
    have hNpos : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_max_right _ _) hN)
    have hM2N : M2 ≤ N := Nat.le_trans (Nat.le_max_left M2 Mo) (Nat.le_trans (Nat.le_max_left (max M2 Mo) 1) hN)
    have hMoN : Mo ≤ N := Nat.le_trans (Nat.le_max_right M2 Mo) (Nat.le_trans (Nat.le_max_left (max M2 Mo) 1) hN)
    have hper : ∀ p ∈ Ps, d * (L + 1) *
        ((Finset.range N).filter (fun a =>
          (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p)).card < N := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpL, hp'⟩
      by_cases heq : p = 2
      · subst heq
        exact hM2 N hM2N
      · exact hMo p hpL hp' heq N hMoN
    exact union_bound L d N _ Ps hNpos (hsub_lem N) hcard hper
  · obtain ⟨M, hM⟩ := h1 L d hd
    by_cases hempty : Ps = Finset.empty
    · refine ⟨1, fun N hN => ?_⟩
      have hNpos : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one hN
      classical
      have hne0 : ¬((Finset.range N).filter (fun a =>
            ∃ p ∈ Finset.range (L + 1), p.Prime ∧
              (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p)).Nonempty := by
        intro hne
        rcases hne with ⟨a, ha⟩
        simp only [Finset.mem_filter, Finset.mem_range] at ha
        obtain ⟨_, p, hpL, hp, _⟩ := ha
        have hmem : p ∈ Ps := by rw [hPs]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpL, hp⟩
        rw [hempty] at hmem
        cases hmem
      have hcard0 : ((Finset.range N).filter (fun a =>
            ∃ p ∈ Finset.range (L + 1), p.Prime ∧
              (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p)).card = 0 :=
        Finset.card_eq_zero.mpr ((Finset.not_nonempty_iff_eq_empty).mp hne0)
      rw [hcard0, Nat.mul_zero]
      exact hNpos
    · refine ⟨max M 1, fun N hN => ?_⟩
      have hNpos : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_max_right M 1) hN)
      have hMN : M ≤ N := Nat.le_trans (Nat.le_max_left _ _) hN
      have hper : ∀ p ∈ Ps, d * (L + 1) *
          ((Finset.range N).filter (fun a =>
            (a + L).centralBinom.factorization p < ((a + L).descFactorial L).factorization p)).card < N := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpL, hp'⟩
        have hne2 : p ≠ 2 := by intro heq; subst heq; exact hn2 hp
        exact hM p hpL hp' hne2 N hMN
      exact union_bound L d N _ Ps hNpos (hsub_lem N) hcard hper

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R3_H2_R1

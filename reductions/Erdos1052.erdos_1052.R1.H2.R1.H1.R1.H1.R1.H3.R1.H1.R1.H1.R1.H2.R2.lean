import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2
-- Credit: @ChristFollower873461

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1 hiding H1 H2 main

-- The high two-adic shifts (including repeated prime 3 only as a harmless base).
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 ≠ 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ q ∈ n.primeFactors, 4 ∣ q+1 → q ≤ A

-- The odd composite half-shifts. Prime half-shifts require no hypothesis.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 ≠ 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ q ∈ n.primeFactors, ¬4 ∣ q+1 → ¬((q+1)/2).Prime → q ≤ A

-- A Cunningham chain of the second kind starting at an odd prime cannot
-- run past the Fermat exponent of its first term.
def H3 : Prop := ∀ p k : ℕ, 3 ≤ p → p.Prime →
    (∀ i ≤ k, (2^i * (p-1) + 1).Prime) → k < p

theorem chain_representation (P : Finset ℕ) (B : ℕ)
    (hP : ∀ q ∈ P, q.Prime)
    (step : ∀ q ∈ P, B < q → ∃ r ∈ P, 3 ≤ r ∧ r < q ∧ q+1 = 2*r)
    {q : ℕ} (hq : q ∈ P) (hq3 : 3 ≤ q) :
    ∃ p k : ℕ, 3 ≤ p ∧ p ≤ B ∧ p.Prime ∧
      q = 2^k * (p-1) + 1 ∧ ∀ i ≤ k, (2^i * (p-1) + 1).Prime := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases hc : q ≤ B
    · refine ⟨q, 0, hq3, hc, hP q hq, by simp; omega, ?_⟩
      intro i hi
      have : i = 0 := by omega
      simpa [this, Nat.sub_add_cancel (by omega : 1 ≤ q)] using hP q hq
    · obtain ⟨r, hr, hr3, hrq, heq⟩ := step q hq (by omega)
      obtain ⟨p,k,hp3,hpb,hpp,hform,hchain⟩ := ih r hrq hr hr3
      have hnext : q = 2^(k+1) * (p-1) + 1 := by rw [pow_succ, Nat.mul_right_comm (2^k) 2 (p-1)]; omega
      refine ⟨p, k+1, hp3, hpb, hpp, hnext, ?_⟩
      intro i hi
      by_cases hs : i ≤ k
      · exact hchain i hs
      · rw [show i = k+1 by omega, ← hnext]
        exact hP q hq

theorem only_prime_half {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (hq : q ∈ n.primeFactors) (hq3 : 3 < q) (hr : ((q+1)/2).Prime) :
    ∃ r ∈ n.primeFactors, 3 ≤ r ∧ r < q ∧ q+1 = 2*r := by
  let r := (q+1)/2
  have hp := Nat.prime_of_mem_primeFactors hq
  have ho := hp.eq_two_or_odd.resolve_left (by omega)
  have he : q+1 = 2*r := by dsimp [r]; omega
  have hn0 := (sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have hnsq : ¬ q^2 ∣ n := fun hd => (by
    have := (hrep q).1 ⟨hp, by omega, hd⟩
    omega)
  have ha := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hq)
  have hb : ¬2 ≤ n.factorization q := fun h => hnsq ((hp.pow_dvd_iff_le_factorization hn0).2 h)
  have hf : n.factorization q = 1 := by omega
  have hdiv := Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hq
  rw [prod_eq_two_mul hn, hf, pow_one, Nat.add_comm 1 q, he] at hdiv
  have hrn := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdiv
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨hr,hrn,hn0⟩, by omega, by omega, he⟩

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  classical
  rintro ⟨U,hU⟩ ⟨V,hV⟩ hlength
  let B := max 3 (max U V)
  let K := 2^B * B + 2
  have fin := (Set.finite_Iic K).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A,hA⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn hrep he he4 hE hA1 hA2
  have h3B : 3 ≤ B := le_max_left _ _
  have hUB : U ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hVB : V ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have step : ∀ q ∈ n.primeFactors, B < q →
      ∃ r ∈ n.primeFactors, 3 ≤ r ∧ r < q ∧ q+1 = 2*r := by
    intro q hq hbig
    have h4 : ¬4 ∣ q+1 := fun h => (not_lt_of_ge ((hU n hn hrep he he4 hE hA1 hA2 q hq h).trans hUB)) hbig
    have hr : ((q+1)/2).Prime := by
      by_contra h
      exact (not_lt_of_ge ((hV n hn hrep he he4 hE hA1 hA2 q hq h4 h).trans hVB)) hbig
    exact only_prime_half hn hrep hq (h3B.trans_lt hbig) hr
  have hbound : n.primeFactors ⊆ Finset.range K := by
    intro q hq
    apply Finset.mem_range.mpr
    by_cases hq3 : 3 ≤ q
    · obtain ⟨p,k,hp3,hpb,hpp,hform,hchain⟩ := chain_representation _ B
        (fun _ hm => Nat.prime_of_mem_primeFactors hm) step hq hq3
      have hk := hlength p k hp3 hpp hchain
      have hpow : 2^k ≤ 2^B := Nat.pow_le_pow_right (by decide) (hk.le.trans hpb)
      have hprod := Nat.mul_le_mul hpow (le_trans (Nat.sub_le p 1) hpb)
      rw [hform]; exact Nat.lt_succ_of_le (Nat.add_le_add_right hprod 1)
    · have hpos : 0 < 2^B * B := Nat.mul_pos (by positivity) (by omega)
      change q < 2^B * B + 2
      omega
  have hk : n.primeFactors.card ≤ K := by simpa using Finset.card_le_card hbound
  exact hA ⟨n, Set.mem_iUnion.mpr ⟨n.primeFactors.card, Set.mem_iUnion.mpr ⟨hk, hn, rfl⟩⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2

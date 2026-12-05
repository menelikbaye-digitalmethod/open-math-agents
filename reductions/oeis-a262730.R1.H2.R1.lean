import OMAReductions.R_oeis_a262730_R1

namespace OMA.R_oeis_a262730_R1_H2_R1

private noncomputable def squareRankPrime (p : ℕ) : ℕ :=
  Nat.nth Nat.Prime (p ^ 2 - 1)

open scoped Classical in
private noncomputable def candidates (n : ℕ) : Finset ℕ :=
  (Finset.Ioc n (2 * n)).filter fun p =>
    p.Prime ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ squareRankPrime p + 3 = x ^ 3 + y ^ 3

private noncomputable def twinCandidates (n : ℕ) : Finset ℕ :=
  (candidates n).filter fun p => (squareRankPrime p + 2).Prime

def H1 : Prop :=
  ∀ B : ℕ, ∃ n > B, n ≤ ((candidates n).card * (Nat.log 2 n) ^ 2) ^ 3

def H2 : Prop :=
  ∃ B : ℕ, ∀ n > B, ((twinCandidates n).card * (Nat.log 2 n) ^ 2) ^ 3 < n

private theorem count_at_shift {p : ℕ} (hp : p.Prime)
    (hTwin : ¬ (squareRankPrime p + 2).Prime) :
    Nat.primeCounting (squareRankPrime p + 3) = p ^ 2 := by
  let q := squareRankPrime p
  have hpSq : 2 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp.two_le 2
  have hqLarge : 2 < q := by
    have h := Nat.add_two_le_nth_prime (p ^ 2 - 1)
    change p ^ 2 - 1 + 2 ≤ q at h
    omega
  have hqPrime : q.Prime := Nat.prime_nth_prime (p ^ 2 - 1)
  have hqOdd : q % 2 = 1 := hqPrime.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have h1 : ¬ (q + 1).Prime := by
    intro h
    rcases h.eq_two_or_odd with h | h <;> omega
  have h3 : ¬ (q + 3).Prime := by
    intro h
    rcases h.eq_two_or_odd with h | h <;> omega
  have hqCount : Nat.count Nat.Prime q = p ^ 2 - 1 :=
    Nat.primeCounting'_nth_eq (p ^ 2 - 1)
  change Nat.count Nat.Prime (q + 3 + 1) = p ^ 2
  change ¬ (q + 2).Prime at hTwin
  rw [Nat.count_succ, if_neg h3]
  rw [show q + 3 = q + 2 + 1 by omega, Nat.count_succ, if_neg hTwin]
  rw [show q + 2 = q + 1 + 1 by omega, Nat.count_succ, if_neg h1]
  rw [Nat.count_succ, if_pos hqPrime, hqCount]
  omega

theorem main : H1 → H2 → OMA.R_oeis_a262730_R1.H2 := by
  intro h1 h2
  change OMA.S_oeis_a262730.T.Infinite
  apply Set.infinite_iff_exists_gt.mpr
  intro b
  obtain ⟨B, hUpper⟩ := h2
  obtain ⟨n, hn, hMany⟩ := h1 (max B b)
  have hFew := hUpper n (lt_of_le_of_lt (le_max_left B b) hn)
  have hb : b < n := lt_of_le_of_lt (le_max_right B b) hn
  classical
  have hCard : (twinCandidates n).card < (candidates n).card := by
    apply lt_of_not_ge
    intro h
    have hScaled :
        ((candidates n).card * (Nat.log 2 n) ^ 2) ^ 3 ≤
          ((twinCandidates n).card * (Nat.log 2 n) ^ 2) ^ 3 := by
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right ((Nat.log 2 n) ^ 2) h) 3
    exact (not_lt_of_ge (hMany.trans hScaled)) hFew
  obtain ⟨p, hp, hNotTwin⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard
  rw [twinCandidates, Finset.mem_filter] at hNotTwin
  have hTwin : ¬ (squareRankPrime p + 2).Prime :=
    fun h => hNotTwin ⟨hp, h⟩
  rw [candidates, Finset.mem_filter, Finset.mem_Ioc] at hp
  obtain ⟨⟨hnp, _⟩, hpPrime, x, y, hx, hy, hxy⟩ := hp
  refine ⟨p, ?_, hb.trans hnp⟩
  exact ⟨hpPrime, x, y, hx, hy, by rw [← hxy, count_at_shift hpPrime hTwin]⟩

end OMA.R_oeis_a262730_R1_H2_R1

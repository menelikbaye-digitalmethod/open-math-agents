import OMAStatements.S_oeis_a361914

-- Reduction oeis-a361914.R1 of A361914: Primes that are repunits with three or more digits for exactly one base b >= 2.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write R_k(b) = 1 + b + ... + b^(k-1) (the base-b repunit with k digits).
-- Proved here, for a prime p = R_k(b) = R_l(c) with b, c >= 2, b /= c and k, l >= 3:
-- * k and l are prime. Algebraic factorisation: R_(r*s)(b) = R_r(b) * R_s(b^r), and both
--   factors are at least 2 when r, s >= 2, so a composite length gives a composite repunit.
-- * k /= l, because R_k is strictly increasing in the base for k >= 2.
-- Left open: the case where one length is 3 and the other a prime >= 5 (H1; the two known
-- solutions 31 = R_3(5) = R_5(2) and 8191 = R_3(90) = R_13(2) live here), and the case of two
-- different prime lengths both >= 5 (H2; the Goormaghtigh conjecture predicts no solutions).

namespace OMA.R_oeis_a361914_R1

/-- One length is 3, the other a prime at least 5: the prime is 31 or 8191. -/
def H1 : Prop :=
  ∀ p b c l : ℕ, p.Prime → 2 ≤ b → 2 ≤ c → l.Prime → 5 ≤ l →
    p = ∑ i ∈ Finset.range 3, b ^ i → p = ∑ i ∈ Finset.range l, c ^ i → p = 31 ∨ p = 8191

/-- Two different prime lengths, both at least 5: no prime is a repunit for both. -/
def H2 : Prop :=
  ∀ p b c k l : ℕ, p.Prime → 2 ≤ b → 2 ≤ c → k.Prime → l.Prime → 5 ≤ k → k < l →
    p = ∑ i ∈ Finset.range k, b ^ i → p = ∑ i ∈ Finset.range l, c ^ i → False

lemma rep_mul (b r s : ℕ) :
    ∑ i ∈ Finset.range (r * s), b ^ i =
      (∑ i ∈ Finset.range r, b ^ i) * ∑ j ∈ Finset.range s, (b ^ r) ^ j := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    rw [← pow_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [pow_add, mul_comm]

lemma rep_ge (b r : ℕ) (hb : 1 ≤ b) (hr : 2 ≤ r) : 2 ≤ ∑ i ∈ Finset.range r, b ^ i := by
  have hsub : Finset.range 2 ⊆ Finset.range r := Finset.range_subset_range.mpr hr
  have h2 : ∑ i ∈ Finset.range 2, b ^ i ≤ ∑ i ∈ Finset.range r, b ^ i :=
    Finset.sum_le_sum_of_subset hsub
  have h3 : ∑ i ∈ Finset.range 2, b ^ i = 1 + b := by
    simp [Finset.sum_range_succ]
  omega

lemma rep_prime (b k : ℕ) (hb : 2 ≤ b) (hk : 2 ≤ k)
    (hp : (∑ i ∈ Finset.range k, b ^ i).Prime) : k.Prime := by
  by_contra hnk
  have hk1 : k ≠ 1 := by omega
  have hmp : k.minFac.Prime := Nat.minFac_prime hk1
  have hr2 : 2 ≤ k.minFac := hmp.two_le
  have hne : k.minFac ≠ k := by
    intro h
    exact hnk (h ▸ hmp)
  have hdvd : k.minFac ∣ k := Nat.minFac_dvd k
  obtain ⟨s, hs⟩ := hdvd
  have hrle : k.minFac ≤ k := Nat.minFac_le (by omega)
  have hs2 : 2 ≤ s := by
    rcases Nat.lt_or_ge s 2 with h | h
    · interval_cases s
      · omega
      · omega
    · exact h
  rw [hs, rep_mul] at hp
  have hA := rep_ge b k.minFac (by omega) hr2
  have hB := rep_ge (b ^ k.minFac) s (Nat.one_le_pow _ _ (by omega)) hs2
  rcases Nat.prime_mul_iff.mp hp with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

lemma rep_strict (k b c : ℕ) (hk : 2 ≤ k) (hbc : b < c) :
    ∑ i ∈ Finset.range k, b ^ i < ∑ i ∈ Finset.range k, c ^ i := by
  apply Finset.sum_lt_sum
  · intro i _
    exact Nat.pow_le_pow_left hbc.le i
  · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hbc⟩

lemma ge5 (k : ℕ) (hk : k.Prime) (h3 : 3 ≤ k) (hne : k ≠ 3) : 5 ≤ k := by
  have h4 : k ≠ 4 := by
    rintro rfl
    exact absurd hk (by norm_num)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a361914.main := by
  intro H1 H2 p b c k l hp hb hc hbc hk hl hpb hpc
  have kp : k.Prime := rep_prime b k hb (by omega) (by rw [← hpb]; exact hp)
  have lp : l.Prime := rep_prime c l hc (by omega) (by rw [← hpc]; exact hp)
  have hkl : k ≠ l := by
    rintro rfl
    rcases Nat.lt_or_gt_of_ne hbc with h | h
    · have := rep_strict k b c (by omega) h
      omega
    · have := rep_strict k c b (by omega) h
      omega
  by_cases k3 : k = 3
  · subst k3
    exact H1 p b c l hp hb hc lp (ge5 l lp hl (fun h => hkl h.symm)) hpb hpc
  by_cases l3 : l = 3
  · subst l3
    exact H1 p c b k hp hc hb kp (ge5 k kp hk k3) hpc hpb
  have k5 := ge5 k kp hk k3
  have l5 := ge5 l lp hl l3
  rcases Nat.lt_or_gt_of_ne hkl with h | h
  · exact (H2 p b c k l hp hb hc kp lp k5 h hpb hpc).elim
  · exact (H2 p c b l k hp hc hb lp kp l5 h hpc hpb).elim

end OMA.R_oeis_a361914_R1

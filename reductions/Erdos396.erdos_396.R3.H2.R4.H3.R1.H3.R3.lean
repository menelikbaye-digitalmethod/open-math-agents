import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R1

-- Reduction Erdos396.erdos_396.R3.H2.R4.H3.R1.H3.R3 of step Erdos396.erdos_396.R3.H2.R4.H3.R1.H3
-- Credit: @Alewawa

namespace OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R3

open Finset

/-- A short offset from a prime-power multiple controls that prime's valuation. -/
def H1 : Prop :=
  ∀ p n i : ℕ, p.Prime → 0 < n → 0 < i → p ^ (2 * i) ∣ n + i →
    n.factorization p ≤ n.centralBinom.factorization p

/-- In a window before an aligned endpoint, large prime divisors have enough
carries when their cofactors are doubled. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ N : ℕ, K < N ∧ K.factorial ^ (2 * K) ∣ N ∧
    ∀ i : ℕ, 0 < i → i ≤ K → ∀ p : ℕ, p.Prime → K < p → p ∣ N - i →
      let n := N - i
      let e := n.factorization p
      let m := n / p ^ e
      ∃ b : ℕ, e ≤ ((Ico 1 b).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card

/-- The local hypothesis follows from the carries at positions `i + 1` through `2 * i`. -/
theorem small_prime_bound : H1 := by
  intro p n i hp hn hi hmod
  have hpi : i < p ^ i := Nat.lt_pow_self hp.one_lt
  have hval : n.factorization p ≤ i := by
    by_contra! h
    have hdn := (hp.pow_dvd_iff_le_factorization hn.ne').mpr (show i ≤ n.factorization p by omega)
    have hsum : p ^ i ∣ n + i := (Nat.pow_dvd_pow p (by omega)).trans hmod
    exact (not_le_of_gt hpi) (Nat.le_of_dvd hi ((Nat.dvd_add_iff_right hdn).mpr hsum))
  let B := Nat.log p (n + n) + 2 * i + 1
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (b := B) hp (by dsimp [B]; omega)]
  have hcard : (Ico (i + 1) (2 * i + 1)).card = i := by
    rw [Nat.card_Ico]
    omega
  rw [← hcard] at hval
  refine hval.trans (card_le_card ?_)
  intro r hr
  obtain ⟨hlo, hhi⟩ := mem_Ico.mp hr
  have hq : 2 * i < p ^ r := calc
    2 * i < 2 * p ^ i := by omega
    _ ≤ p ^ (i + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hp.two_le
    _ ≤ p ^ r := Nat.pow_le_pow_right hp.pos hlo
  have hdiv : p ^ r ∣ n + i := (Nat.pow_dvd_pow p (by omega)).trans hmod
  have hsum := Nat.mod_add_mod_eq (a := n) (b := i) (c := p ^ r)
  rw [Nat.mod_eq_zero_of_dvd hdiv, Nat.mod_eq_of_lt (show i < p ^ r by omega)] at hsum
  have hrem : 0 ≤ n % p ^ r := Nat.zero_le _
  have hres : n % p ^ r + i = p ^ r := by split at hsum <;> omega
  have hcarry : p ^ r ≤ n % p ^ r + n % p ^ r := by omega
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by dsimp [B]; omega⟩, hcarry⟩

private theorem cofactor_carries_le {p e m b : ℕ} (hp : p.Prime) :
    ((Ico 1 b).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card ≤
      (p ^ e * m).centralBinom.factorization p := by
  let n := p ^ e * m
  let B := Nat.log p (n + n) + e + b + 1
  change _ ≤ n.centralBinom.factorization p
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' (b := B) hp (by dsimp [B]; omega)]
  refine card_le_card_of_injOn (fun r => e + r) ?_ ?_
  · intro r hr
    obtain ⟨hrange, hcarry⟩ := mem_filter.mp hr
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hrange
    have hlow : 1 ≤ e + r := by omega
    have hhigh : e + r < B := by dsimp [B]; omega
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hlow, hhigh⟩, by
      simp only [n, pow_add p e r, Nat.mul_mod_mul_left, ← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by simpa only [two_mul] using hcarry)⟩
  · intro r _ s _ heq
    exact Nat.add_left_cancel heq

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1.H3 := by
  intro hsmall hlarge K
  obtain ⟨N, hNK, hmod, hcarry⟩ := hlarge K
  refine ⟨N - K - 1, ?_⟩
  intro j hj
  let i := K - j
  let n := N - i
  have hi : 0 < i := by dsimp [i]; omega
  have hiK : i ≤ K := Nat.sub_le _ _
  have hn : 0 < n := by dsimp [n]; omega
  have hindex : N - K - 1 + 1 + j = n := by dsimp [n, i]; omega
  rw [hindex, ← Nat.factorization_le_iff_dvd hn.ne' (Nat.centralBinom_ne_zero n),
    Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · by_cases hpK : p ≤ K
    · apply hsmall p n i hp hn hi
      have hpow : p ^ (2 * i) ∣ K.factorial ^ (2 * K) :=
        pow_dvd_pow_of_dvd_of_le (hp.dvd_factorial.mpr hpK) (by omega)
      have hsum : n + i = N := by dsimp [n]; omega
      rw [hsum]
      exact hpow.trans hmod
    · by_cases hpn : p ∣ n
      · obtain ⟨b, hb⟩ := hcarry i hi hiK p hp (lt_of_not_ge hpK) hpn
        refine hb.trans ?_
        simpa only [Nat.ordProj_mul_ordCompl_eq_self] using
          (cofactor_carries_le (e := n.factorization p) (m := n / p ^ n.factorization p)
            (b := b) hp)
      · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
        exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R3

import OMAReductions.R_Erdos396_erdos_396_R4
import Mathlib

/-!
# Higher-Digit Kummer Carry Reduction for Erdos Problem 396

Settles `k = 0` (`n = 1`) and `k = 1` (`n = 1599`, using explicit `j >= 2` carries for
`{3, 13, 41, 17, 47}`) unconditionally, proves the middle-prime elimination lemma for
`k + 1 < p <= 2 * k` when `p | n + 1`, and proves that `j >= 2` base-`p` Kummer carries of
`2 * n` lower-bound `(Nat.centralBinom n).factorization p`, reducing `H2` to finite small-index
witnesses (`2 <= k <= 4`) and the asymptotic `5 <= k` core.
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1

theorem kummer_ge2_le_centralBinom {p n : ℕ} (hp : p.Prime) :
    ((Finset.Icc 2 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card ≤
      (Nat.centralBinom n).factorization p := by
  by_cases hn0 : n = 0
  · subst hn0
    simp
  · rw [Nat.centralBinom, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
    refine Finset.card_le_card fun j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, ← two_mul] at hj ⊢
    exact ⟨⟨by omega, Nat.lt_succ_of_le hj.1.2⟩, hj.2⟩

theorem middle_prime_factorization_zero {k n p i : ℕ} (hkn : k < n) (_hp : p.Prime)
    (hpk : k + 1 < p) (hdvd : p ∣ n + 1) (hi : i ≤ k) :
    (n - i).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hni
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hd_i1 : p ∣ i + 1 := (Nat.dvd_add_iff_right hni).mpr (hsum ▸ hdvd)
  have hle : p ≤ i + 1 := Nat.le_of_dvd (by omega) hd_i1
  omega

theorem case_k0 :
    ∃ n : ℕ, 0 < n ∧
      (∀ p : ℕ, p.Prime → p ≤ 0 + 1 → p ^ (0 + 1) ∣ n + 1) ∧
      (∀ p : ℕ, p.Prime → 0 + 1 < p → ∀ i : ℕ, i ≤ 0 →
        (n - i).factorization p ≤ (Nat.centralBinom n).factorization p) := by
  refine ⟨1, by omega, ?_, ?_⟩
  · intro p hp hp1
    exfalso
    have := hp.two_le
    omega
  · intro p _ _ i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp

theorem factorization_le_one_of_not_sq_dvd {m p : ℕ} (hp : p.Prime) (hm0 : m ≠ 0)
    (hnsq : ¬ p ^ 2 ∣ m) : m.factorization p ≤ 1 := by
  by_contra hgt
  exact hnsq ((hp.pow_dvd_iff_le_factorization hm0).mpr (by omega))

theorem carry_witness_1599 {p j : ℕ} (hp : p.Prime) (hj2 : 2 ≤ j)
    (hjpow : p ^ j ≤ 3198) (hcarry : p ^ j ≤ 2 * (1599 % p ^ j)) :
    1 ≤ (Nat.centralBinom 1599).factorization p := by
  have hjlog : j ≤ Nat.log p (2 * 1599) :=
    (Nat.le_log_iff_pow_le hp.one_lt (by norm_num)).mpr (by omega)
  have hmem : j ∈ (Finset.Icc 2 (Nat.log p (2 * 1599))).filter
      (fun j => p ^ j ≤ 2 * (1599 % p ^ j)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj2, hjlog⟩, hcarry⟩
  exact Nat.le_trans (Finset.card_pos.mpr ⟨j, hmem⟩) (kummer_ge2_le_centralBinom hp)

theorem case_k1 :
    ∃ n : ℕ, 1 < n ∧
      (∀ p : ℕ, p.Prime → p ≤ 1 + 1 → p ^ (1 + 1) ∣ n + 1) ∧
      (∀ p : ℕ, p.Prime → 1 + 1 < p → ∀ i : ℕ, i ≤ 1 →
        (n - i).factorization p ≤ (Nat.centralBinom n).factorization p) := by
  refine ⟨1599, by omega, ?_, ?_⟩
  · intro p hp hp2
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hp_eq2 : p = 2 := by omega
    subst hp_eq2
    norm_num
  · intro p hp hp2 i hi
    by_cases hpdvd : p ∣ 1599 - i
    · have hi01 : i = 0 ∨ i = 1 := by omega
      rcases hi01 with rfl | rfl
      · have hfac : (1599 - 0).factorization p ≤ 1 := by
          have hmem : p = 3 ∨ p = 13 ∨ p = 41 := by
            have h3 : p ∣ 3 * (13 * 41) := by simpa using hpdvd
            rcases hp.dvd_mul.mp h3 with h1 | h23
            · exact Or.inl ((Nat.dvd_prime (by norm_num)).mp h1 |>.resolve_left hp.ne_one)
            · rcases hp.dvd_mul.mp h23 with h2 | h3'
              · exact Or.inr (Or.inl ((Nat.dvd_prime (by norm_num)).mp h2 |>.resolve_left hp.ne_one))
              · exact Or.inr (Or.inr ((Nat.dvd_prime (by norm_num)).mp h3' |>.resolve_left hp.ne_one))
          rcases hmem with rfl | rfl | rfl <;>
            exact factorization_le_one_of_not_sq_dvd hp (by norm_num) (by norm_num)
        have hcb : 1 ≤ (Nat.centralBinom 1599).factorization p := by
          have hmem : p = 3 ∨ p = 13 ∨ p = 41 := by
            have h3 : p ∣ 3 * (13 * 41) := by simpa using hpdvd
            rcases hp.dvd_mul.mp h3 with h1 | h23
            · exact Or.inl ((Nat.dvd_prime (by norm_num)).mp h1 |>.resolve_left hp.ne_one)
            · rcases hp.dvd_mul.mp h23 with h2 | h3'
              · exact Or.inr (Or.inl ((Nat.dvd_prime (by norm_num)).mp h2 |>.resolve_left hp.ne_one))
              · exact Or.inr (Or.inr ((Nat.dvd_prime (by norm_num)).mp h3' |>.resolve_left hp.ne_one))
          rcases hmem with rfl | rfl | rfl
          · exact carry_witness_1599 hp (j := 2) (by norm_num) (by norm_num) (by norm_num)
          · exact carry_witness_1599 hp (j := 3) (by norm_num) (by norm_num) (by norm_num)
          · exact carry_witness_1599 hp (j := 2) (by norm_num) (by norm_num) (by norm_num)
        exact hfac.trans hcb
      · have hp_ne2 : p ≠ 2 := by omega
        have h1598 : p ∣ 17 * 47 := by
          have h2 : p ∣ 2 * (17 * 47) := by simpa using hpdvd
          exact (hp.dvd_mul.mp h2).resolve_left fun hp2' =>
            hp_ne2 ((Nat.dvd_prime Nat.prime_two).mp hp2' |>.resolve_left hp.ne_one)
        have hmem : p = 17 ∨ p = 47 := by
          rcases hp.dvd_mul.mp h1598 with h1 | h2
          · exact Or.inl ((Nat.dvd_prime (by norm_num)).mp h1 |>.resolve_left hp.ne_one)
          · exact Or.inr ((Nat.dvd_prime (by norm_num)).mp h2 |>.resolve_left hp.ne_one)
        rcases hmem with rfl | rfl
        · exact (factorization_le_one_of_not_sq_dvd hp (by norm_num) (by norm_num)).trans
            (carry_witness_1599 hp (j := 2) (by norm_num) (by norm_num) (by norm_num))
        · exact (factorization_le_one_of_not_sq_dvd hp (by norm_num) (by norm_num)).trans
            (carry_witness_1599 hp (j := 2) (by norm_num) (by norm_num) (by norm_num))
    · rw [Nat.factorization_eq_zero_of_not_dvd hpdvd]
      exact Nat.zero_le _

/-- Finite small-index higher-digit carry witnesses (`2 <= k <= 4`). -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 4 → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → p ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Icc 2 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card)

/-- Asymptotic higher-digit carry obligation (`5 <= k`). -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → p ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k →
      (n - i).factorization p ≤
        ((Finset.Icc 2 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card)

/-- Combines explicit `k = 0, 1` witnesses, middle-prime elimination, and higher-digit carries. -/
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4.H2 := by
  intro h1 h2 k
  rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
  · obtain rfl : k = 0 := by omega
    exact case_k0
  · exact case_k1
  · have hk_ge2 : 2 ≤ k := by omega
    have hpair : ∃ n : ℕ, k < n ∧
        (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
        (∀ p : ℕ, p.Prime → k + 1 < p → p ≤ 2 * k → p ∣ n + 1) ∧
        (∀ p : ℕ, p.Prime → 2 * k < p → ∀ i : ℕ, i ≤ k →
          (n - i).factorization p ≤
            ((Finset.Icc 2 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card) := by
      by_cases hk4 : k ≤ 4
      · exact h1 k hk_ge2 hk4
      · exact h2 k (by omega)
    obtain ⟨n, hkn, hsmall, hmid, hlarge⟩ := hpair
    refine ⟨n, hkn, hsmall, fun p hp hpk i hi => ?_⟩
    by_cases hp2k : p ≤ 2 * k
    · rw [middle_prime_factorization_zero hkn hp hpk (hmid p hp hpk hp2k) hi]
      exact Nat.zero_le _
    · exact (hlarge p hp (by omega) i hi).trans (kummer_ge2_le_centralBinom hp)

end OMA.R_Erdos396_erdos_396_R4_H2_R1

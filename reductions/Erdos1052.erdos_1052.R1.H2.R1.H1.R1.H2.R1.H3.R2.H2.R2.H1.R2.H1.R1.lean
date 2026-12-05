import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H2.R2.H1.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H2.R2.H1.R2.H1
-- Credit: @eilamc14

/-! The fixed factor at 313 forces the rest of its simple-prime chain. The
binary residue exclusions then separate the small dyadic layer from the high ones. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2_H1_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    4 ∣ n.factorization 5 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) →
    (∀ d ∈ ({68, 116, 128, 148, 172, 188, 236, 320, 428, 436, 448, 512, 548, 596, 692, 704, 716, 724, 772} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    n.factorization 5 % 8 = 4 →
    313 ∈ n.primeFactors → 157 ∈ n.primeFactors → 79 ∈ n.primeFactors →
    padicValNat 2 n % 4 = 2 → 5 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 41 ≤ n.factorization 5 →
    (∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    Even (padicValNat 2 n) → Even (n.factorization 5) →
    3 ∈ n.primeFactors → 7 ∈ n.primeFactors →
    (13 ∈ n.primeFactors ∨ 19 ∈ n.primeFactors ∨ 31 ∈ n.primeFactors) →
    (∀ r ∈ ({3, 7} : Finset ℕ), ∃! q, q ∈ n.primeFactors ∧ q ≠ 2 ∧ q ≠ 5 ∧ r ∣ q + 1) →
    4 ∣ n.factorization 5 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + 5 ^ n.factorization 5 → r % 24 = 1) →
    (∀ d ∈ ({68, 116, 128, 148, 172, 188, 236, 320, 428, 436, 448, 512, 548, 596, 692, 704, 716, 724, 772} : Finset ℕ),
      n.factorization 5 % (2 * d) ≠ d) →
    n.factorization 5 % 8 = 4 →
    313 ∈ n.primeFactors → 157 ∈ n.primeFactors → 79 ∈ n.primeFactors →
    2 ^ 20 ∣ padicValNat 2 n → padicValNat 2 n ≤ A

set_option maxHeartbeats 700000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hsole he hd hdyad haeven heeven h3 h7 h131931 huniq h4e hrs hds he8
  have hp5 : 5 ∈ n.primeFactors := by
    have h := (hsole 5).mpr rfl
    exact Nat.mem_primeFactors.mpr ⟨h.1, (by decide : 5 ∣ 5 ^ 2).trans h.2.2, hn.2.ne'⟩
  have supplies {q r : ℕ} (hq : q ∈ n.primeFactors) (hr : r.Prime) (hc : r.Coprime 2)
      (hd : r ∣ 1 + q ^ n.factorization q) : r ∈ n.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hr, hc.dvd_of_dvd_mul_left ?_, hn.2.ne'⟩
    rw [← prod_eq_two_mul hn]
    exact hd.trans (Finset.dvd_prod_of_mem _ hq)
  have simple {q : ℕ} (hq : q ∈ n.primeFactors) (h2 : q ≠ 2) (h5 : q ≠ 5) :
      n.factorization q = 1 := by
    obtain ⟨hp, hqdiv, _⟩ := Nat.mem_primeFactors.mp hq
    have hpos := hp.factorization_pos_of_dvd hn.2.ne' hqdiv
    by_contra hne
    have hpow := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega : 2 ≤ n.factorization q)
    exact h5 ((hsole q).mp ⟨hp, h2, hpow⟩)
  have h313 : 313 ∈ n.primeFactors :=
    supplies hp5 (by norm_num) (by decide)
      ((by decide : 313 ∣ 1 + 5 ^ 4).trans (one_add_pow_dvd_of_odd_mul (e0 := 4) he8))
  have h157 : 157 ∈ n.primeFactors :=
    supplies h313 (by norm_num) (by decide) (by rw [simple h313 (by decide) (by decide)]; decide)
  have h79 : 79 ∈ n.primeFactors :=
    supplies h157 (by norm_num) (by decide) (by rw [simple h157 (by decide) (by decide)]; decide)
  by_cases hlow : padicValNat 2 n % 4 = 2
  · have h5seed : 5 ∣ 2 ^ padicValNat 2 n + 1 := by
      rw [add_comm]
      exact (by decide : 5 ∣ 1 + 2 ^ 2).trans (one_add_pow_dvd_of_odd_mul (e0 := 2) hlow)
    exact (hA n hn hsole he hd hdyad haeven heeven h3 h7 h131931 huniq h4e hrs hds he8
      h313 h157 h79 hlow h5seed).trans (le_max_left _ _)
  have h4 : 2 ^ 2 ∣ padicValNat 2 n := by
    have hp := Nat.even_iff.mp haeven
    exact Nat.dvd_of_mod_eq_zero (by norm_num; omega)
  have lift (r : ℕ)
      (hr : r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ))
      (hdiv : 2 ^ r ∣ padicValNat 2 n) : 2 ^ (r + 1) ∣ padicValNat 2 n := by
    let s : ℕ := 2 ^ r
    have hs : 0 < s := by positivity
    have hm : padicValNat 2 n % (s * 2) % s = 0 :=
      (Nat.mod_mod_of_dvd _ (dvd_mul_right s 2)).trans (Nat.mod_eq_zero_of_dvd hdiv)
    have hb : padicValNat 2 n % (s * 2) < s * 2 := Nat.mod_lt _ (by omega)
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hm
    have ht2 : t < 2 := by
      by_contra! h
      have hle := Nat.mul_le_mul_left s h
      omega
    have hne := hdyad r hr
    rw [pow_succ] at hne ⊢
    change padicValNat 2 n % (s * 2) ≠ s at hne
    apply Nat.dvd_of_mod_eq_zero
    change padicValNat 2 n % (s * 2) = 0
    interval_cases t
    · simpa only [Nat.mul_zero] using ht
    · exact False.elim (hne (by simpa only [Nat.mul_one] using ht))
  have hlevels (k : ℕ) (hk : 2 ≤ k) (hmax : k ≤ 20) :
      2 ^ k ∣ padicValNat 2 n := by
    revert hmax
    induction k, hk using Nat.le_induction with
    | base => exact fun _ => h4
    | succ k hk ih =>
      intro hmax
      have hk19 : k ≤ 19 := by omega
      exact lift k (by interval_cases k <;> decide) (ih (by omega))
  have hlarge := hlevels 20 (by decide) (by decide)
  exact (hB n hn hsole he hd hdyad haeven heeven h3 h7 h131931 huniq h4e hrs hds he8
    h313 h157 h79 hlarge).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H2_R2_H1_R2_H1_R1

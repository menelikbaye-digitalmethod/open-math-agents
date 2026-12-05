import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1

/-!
Simplify the simple-prime dyadic-band carry inequality in `Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R3.H3.R1.H1`:
1. On `P n`, every prime satisfies `(n - i).factorization p = 1` and `Nat.log 2 p = b`, so the RHS
   collapses to `b * ∑ n ∈ T, (P n).card` and the LHS filter collapses to
   `2 * i < p ∧ ¬ p ∣ (n - i).centralBinom` (eliminating `centralBinom.factorization` and the `if`).
2. Every band with `b < 4` (since `19 ≤ L < p`) or `J < d * b` (since `2^(d*b) ≤ p^d ≤ n - i < 2^(J+1)`)
   has `P n = ∅` for all `n ∈ T` and is closed unconditionally.
3. The remaining bands `4 ≤ b ∧ d * b ≤ J` are split into `2 * d * b ≤ J` (`H1`, together with
   `T.Nonempty`) and the top octave `J < 2 * d * b ∧ d * b ≤ J` (`H2`, for all large `d, J`).
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1_H1_R1

open Finset
open scoped Classical

private lemma P_eq_empty_of_b_lt_four {L i b n : ℕ} (hL : 19 ≤ L) (hb : b < 4) :
    (((n - i).primeFactors.filter (fun p => L < p)).filter (fun p => Nat.log 2 p = b)).filter
      (fun p => (n - i).factorization p = 1) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  simp only [mem_filter] at hp
  have h16 : 2 ^ 4 ≤ p := by omega
  have hlog : 4 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) h16
  omega

private lemma P_eq_empty_of_J_lt_mul {L d J i b n : ℕ}
    (hn_lt : n < 2 ^ (J + 1)) (hsm : ∀ p ∈ (n - i).primeFactors, L < p →
      p ^ (d * (n - i).factorization p) ≤ n - i) (hJ : J < d * b) :
    (((n - i).primeFactors.filter (fun p => L < p)).filter (fun p => Nat.log 2 p = b)).filter
      (fun p => (n - i).factorization p = 1) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  simp only [mem_filter] at hp
  rcases hp with ⟨⟨⟨hpf, hLp⟩, hlog⟩, hfac⟩
  have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hpf).pos
  have h2b : 2 ^ b ≤ p := by
    rw [← hlog]
    exact Nat.pow_log_le_self 2 hp_pos.ne'
  have hpd : p ^ d ≤ n - i := by
    have h1 := hsm p hpf hLp
    simpa [hfac] using h1
  have h2db : 2 ^ (d * b) ≤ p ^ d := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h2b d
  have hlt : 2 ^ (d * b) < 2 ^ (J + 1) := by omega
  have hle : d * b < J + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

private lemma rhs_eq_mul_card {L i b n : ℕ} :
    let P := (((n - i).primeFactors.filter (fun p => L < p)).filter
      (fun p => Nat.log 2 p = b)).filter (fun p => (n - i).factorization p = 1)
    ∑ p ∈ P, (n - i).factorization p * Nat.log 2 p = b * P.card := by
  intro P
  have hsum : ∑ p ∈ P, (n - i).factorization p * Nat.log 2 p = ∑ _p ∈ P, b := by
    apply sum_congr rfl
    intro p hp
    simp only [P, mem_filter] at hp
    rw [hp.2, hp.1.2, one_mul]
  rw [hsum, sum_const, smul_eq_mul, Nat.mul_comm]

private lemma lhs_filter_eq {L i b n : ℕ} :
    let P := (((n - i).primeFactors.filter (fun p => L < p)).filter
      (fun p => Nat.log 2 p = b)).filter (fun p => (n - i).factorization p = 1)
    P.filter (fun p =>
      (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
        (n - i).factorization p) =
    P.filter (fun p => 2 * i < p ∧ ¬ p ∣ (n - i).centralBinom) := by
  intro P
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hpP, hlt⟩
    refine ⟨hpP, ?_⟩
    have hpf : p ∈ (n - i).primeFactors := by
      simp only [P, mem_filter] at hpP
      exact hpP.1.1.1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpf
    have hfac : (n - i).factorization p = 1 := by
      simp only [P, mem_filter] at hpP
      exact hpP.2
    rw [hfac] at hlt
    have h2i : 2 * i < p := by
      by_contra hle
      have hle' : p ≤ 2 * i := by omega
      simp [hle'] at hlt
    have hcb0 : (n - i).centralBinom.factorization p = 0 := by
      have hnot : ¬ p ≤ 2 * i := by omega
      simp [hnot] at hlt
      exact hlt
    have hndvd : ¬ p ∣ (n - i).centralBinom := by
      intro hdvd
      have hpos := hp_prime.factorization_pos_of_dvd (Nat.centralBinom_ne_zero _) hdvd
      omega
    exact ⟨h2i, hndvd⟩
  · rintro ⟨hpP, h2i, hndvd⟩
    refine ⟨hpP, ?_⟩
    have hfac : (n - i).factorization p = 1 := by
      simp only [P, mem_filter] at hpP
      exact hpP.2
    have hcb0 : (n - i).centralBinom.factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd hndvd
    have hnot : ¬ p ≤ 2 * i := by omega
    rw [hfac, hcb0]
    simp [hnot]

def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → (∃ m : ℕ, m.descFactorial (k + 1) ∣ m.centralBinom) →
    let L := k + 2
    let M := L.factorial * ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p
    ∀ d₀ : ℕ, ∃ d ≥ d₀, ∀ J₀ : ℕ, ∃ J ≥ J₀,
      let T := (Ico (2 ^ J) (2 ^ (J + 1))).filter fun n : ℕ => L ≤ n ∧ M ∣ n + 1 ∧
        ∀ i ∈ range L, ∀ p ∈ (n - i).primeFactors, L < p →
          p ^ (d * (n - i).factorization p) ≤ n - i
      T.Nonempty ∧ ∀ i ∈ range L, ∀ b : ℕ, 4 ≤ b → 2 * d * b ≤ J →
        let P := fun n : ℕ => (((n - i).primeFactors.filter (fun p => L < p)).filter
          (fun p => Nat.log 2 p = b)).filter (fun p => (n - i).factorization p = 1)
        (2 * L * (J + 1)) * (∑ n ∈ T, ((P n).filter fun p =>
          2 * i < p ∧ ¬ p ∣ (n - i).centralBinom).card) ≤
        b * (∑ n ∈ T, (P n).card)

def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → (∃ m : ℕ, m.descFactorial (k + 1) ∣ m.centralBinom) →
    let L := k + 2
    let M := L.factorial * ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p
    ∃ d₁ : ℕ, ∀ d ≥ d₁, ∃ J₁ : ℕ, ∀ J ≥ J₁,
      let T := (Ico (2 ^ J) (2 ^ (J + 1))).filter fun n : ℕ => L ≤ n ∧ M ∣ n + 1 ∧
        ∀ i ∈ range L, ∀ p ∈ (n - i).primeFactors, L < p →
          p ^ (d * (n - i).factorization p) ≤ n - i
      ∀ i ∈ range L, ∀ b : ℕ, 4 ≤ b → J < 2 * d * b → d * b ≤ J →
        let P := fun n : ℕ => (((n - i).primeFactors.filter (fun p => L < p)).filter
          (fun p => Nat.log 2 p = b)).filter (fun p => (n - i).factorization p = 1)
        (2 * L * (J + 1)) * (∑ n ∈ T, ((P n).filter fun p =>
          2 * i < p ∧ ¬ p ∣ (n - i).centralBinom).card) ≤
        b * (∑ n ∈ T, (P n).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1.H1 := by
  intro h1 h2 k hk hm L M d₀
  obtain ⟨d₁, hd₁⟩ := h2 k hk hm
  obtain ⟨d, hdge, hJ⟩ := h1 k hk hm (max d₀ d₁)
  refine ⟨d, le_trans (le_max_left d₀ d₁) hdge, ?_⟩
  obtain ⟨J₁, hJ₁⟩ := hd₁ d (le_trans (le_max_right d₀ d₁) hdge)
  intro J₀
  obtain ⟨J, hJge, hTne, hlow⟩ := hJ (max J₀ J₁)
  refine ⟨J, le_trans (le_max_left J₀ J₁) hJge, hTne, ?_⟩
  intro i hi b hb Q P
  let T := (Ico (2 ^ J) (2 ^ (J + 1))).filter fun n : ℕ => L ≤ n ∧ M ∣ n + 1 ∧
    ∀ i ∈ range L, ∀ p ∈ (n - i).primeFactors, L < p →
      p ^ (d * (n - i).factorization p) ≤ n - i
  have hL19 : 19 ≤ L := by omega
  by_cases hb4 : b < 4
  · have hP0 : ∀ n ∈ T, P n = ∅ := fun n _ => P_eq_empty_of_b_lt_four hL19 hb4
    have hlhs : ∑ n ∈ T, ((P n).filter fun p =>
        (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
        (n - i).factorization p).card = 0 := by
      apply sum_eq_zero
      intro n hn
      simp [hP0 n hn]
    change (2 * L * (J + 1)) * (∑ n ∈ T, ((P n).filter fun p =>
      (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
      (n - i).factorization p).card) ≤ _
    rw [hlhs, mul_zero]
    exact Nat.zero_le _
  · by_cases hdb : J < d * b
    · have hP0 : ∀ n ∈ T, P n = ∅ := by
        intro n hn
        simp only [T, mem_filter, mem_Ico] at hn
        exact P_eq_empty_of_J_lt_mul hn.1.2 (hn.2.2.2 i hi) hdb
      have hlhs : ∑ n ∈ T, ((P n).filter fun p =>
          (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
          (n - i).factorization p).card = 0 := by
        apply sum_eq_zero
        intro n hn
        simp [hP0 n hn]
      change (2 * L * (J + 1)) * (∑ n ∈ T, ((P n).filter fun p =>
        (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
        (n - i).factorization p).card) ≤ _
      rw [hlhs, mul_zero]
      exact Nat.zero_le _
    · have hb4' : 4 ≤ b := by omega
      have hdb' : d * b ≤ J := by omega
      have hsimp_lhs :
          ∑ n ∈ T, ((P n).filter fun p =>
            (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
            (n - i).factorization p).card =
          ∑ n ∈ T, ((P n).filter fun p => 2 * i < p ∧ ¬ p ∣ (n - i).centralBinom).card := by
        apply sum_congr rfl
        intro n _
        exact congrArg Finset.card lhs_filter_eq
      have hsimp_rhs :
          ∑ n ∈ T, ∑ p ∈ P n, (n - i).factorization p * Nat.log 2 p =
          b * ∑ n ∈ T, (P n).card := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        exact rhs_eq_mul_card
      change (2 * L * (J + 1)) * (∑ n ∈ T, ((P n).filter fun p =>
        (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
        (n - i).factorization p).card) ≤
        ∑ n ∈ T, ∑ p ∈ P n, (n - i).factorization p * Nat.log 2 p
      rw [hsimp_lhs, hsimp_rhs]
      by_cases h2db : 2 * d * b ≤ J
      · exact hlow i hi b hb4' h2db
      · exact hJ₁ J (le_trans (le_max_right J₀ J₁) hJge) i hi b hb4' (by omega) hdb'

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1_H1_R1

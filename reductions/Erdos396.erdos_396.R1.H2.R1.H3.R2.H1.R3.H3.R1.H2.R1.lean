import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1

/-!
Decompose the repeated-prime dyadic-band carry inequality in
`Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R3.H3.R1.H2`:
1. Every `p ∈ P n` satisfies `2 ≤ (n - i).factorization p`, which closes all bands with `b < 4`
   or `J < 2 * d * b` unconditionally (`P n = ∅`).
2. Split `P n` disjointly into exact prime squares `P₂ n` (`factorization p = 2`) and higher prime
   powers `P₃ n` (`3 ≤ factorization p`):
   - `H1` handles `P₂ n` on `4 ≤ b ∧ 2 * d * b ≤ J`, collapsing the RHS to `2 * b * ∑ n ∈ T, (P₂ n).card`.
   - `H2` handles `P₃ n` on `4 ≤ b ∧ 3 * d * b ≤ J` (closing `J < 3 * d * b` unconditionally) and
     factors `b = Nat.log 2 p` out of the RHS sum.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1_H2_R1

open Finset
open scoped Classical

private lemma Q_filter_empty_of_b_lt_four {L i b n : ℕ} (P : ℕ → Prop) (hL : 19 ≤ L) (hb : b < 4) :
    (((n - i).primeFactors.filter (fun p => L < p)).filter (fun p => Nat.log 2 p = b)).filter P =
      ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  simp only [mem_filter] at hp
  have h16 : 2 ^ 4 ≤ p := by omega
  have hlog : 4 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) h16
  omega

private lemma Q_filter_empty_of_J_lt_mul {L d J i b n r : ℕ} (P : ℕ → Prop)
    (hn_lt : n < 2 ^ (J + 1))
    (hsm : ∀ p ∈ (n - i).primeFactors, L < p → p ^ (d * (n - i).factorization p) ≤ n - i)
    (hr : ∀ p ∈ (n - i).primeFactors, P p → r ≤ (n - i).factorization p)
    (hJ : J < r * d * b) :
    (((n - i).primeFactors.filter (fun p => L < p)).filter (fun p => Nat.log 2 p = b)).filter P =
      ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro p hp
  simp only [mem_filter] at hp
  rcases hp with ⟨⟨⟨hpf, hLp⟩, hlog⟩, hP⟩
  have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hpf).pos
  have h2b : 2 ^ b ≤ p := by
    rw [← hlog]
    exact Nat.pow_log_le_self 2 hp_pos.ne'
  have hfac : r ≤ (n - i).factorization p := hr p hpf hP
  have hexp : r * d ≤ d * (n - i).factorization p := by
    rw [Nat.mul_comm r d]
    exact Nat.mul_le_mul_left d hfac
  have hp_rd : p ^ (r * d) ≤ n - i :=
    le_trans (Nat.pow_le_pow_right hp_pos hexp) (hsm p hpf hLp)
  have h2rdb : 2 ^ (r * d * b) ≤ p ^ (r * d) := by
    rw [Nat.mul_comm (r * d) b, pow_mul]
    exact Nat.pow_le_pow_left h2b (r * d)
  have hlt : 2 ^ (r * d * b) < 2 ^ (J + 1) := by omega
  have hle : r * d * b < J + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  omega

private lemma two_le_fac_of_ne_one {m p : ℕ} (hpf : p ∈ m.primeFactors)
    (hne : m.factorization p ≠ 1) : 2 ≤ m.factorization p := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpf
  have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpf
  have hne0 : m ≠ 0 := by
    intro h0
    simp [h0] at hpf
  have hpos : 0 < m.factorization p := hp.factorization_pos_of_dvd hne0 hdvd
  omega

def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → (∃ m : ℕ, m.descFactorial (k + 1) ∣ m.centralBinom) →
    let L := k + 2
    let M := L.factorial * ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p
    ∃ d₁ : ℕ, ∀ d ≥ d₁, ∃ J₁ : ℕ, ∀ J ≥ J₁,
      let T := (Ico (2 ^ J) (2 ^ (J + 1))).filter fun n : ℕ => L ≤ n ∧ M ∣ n + 1 ∧
        ∀ i ∈ range L, ∀ p ∈ (n - i).primeFactors, L < p →
          p ^ (d * (n - i).factorization p) ≤ n - i
      ∀ i ∈ range L, ∀ b : ℕ, 4 ≤ b → 2 * d * b ≤ J →
        let P2 := fun n : ℕ => (((n - i).primeFactors.filter (fun p => L < p)).filter
          (fun p => Nat.log 2 p = b)).filter (fun p => (n - i).factorization p = 2)
        (2 * L * (J + 1)) * (∑ n ∈ T, ((P2 n).filter fun p =>
          (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) < 2).card) ≤
        2 * b * (∑ n ∈ T, (P2 n).card)

def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k → (∃ m : ℕ, m.descFactorial (k + 1) ∣ m.centralBinom) →
    let L := k + 2
    let M := L.factorial * ∏ p ∈ (Ioc (L / 2) L).filter Nat.Prime, p
    ∃ d₂ : ℕ, ∀ d ≥ d₂, ∃ J₂ : ℕ, ∀ J ≥ J₂,
      let T := (Ico (2 ^ J) (2 ^ (J + 1))).filter fun n : ℕ => L ≤ n ∧ M ∣ n + 1 ∧
        ∀ i ∈ range L, ∀ p ∈ (n - i).primeFactors, L < p →
          p ^ (d * (n - i).factorization p) ≤ n - i
      ∀ i ∈ range L, ∀ b : ℕ, 4 ≤ b → 3 * d * b ≤ J →
        let P3 := fun n : ℕ => (((n - i).primeFactors.filter (fun p => L < p)).filter
          (fun p => Nat.log 2 p = b)).filter (fun p => 3 ≤ (n - i).factorization p)
        (2 * L * (J + 1)) * (∑ n ∈ T, ((P3 n).filter fun p =>
          (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
            (n - i).factorization p).card) ≤
        b * (∑ n ∈ T, ∑ p ∈ P3 n, (n - i).factorization p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1.H2 := by
  intro h1 h2 k hk hm L M
  obtain ⟨d₁, hd₁⟩ := h1 k hk hm
  obtain ⟨d₂, hd₂⟩ := h2 k hk hm
  refine ⟨max d₁ d₂, ?_⟩
  intro d hd
  obtain ⟨J₁, hJ₁⟩ := hd₁ d (le_trans (le_max_left d₁ d₂) hd)
  obtain ⟨J₂, hJ₂⟩ := hd₂ d (le_trans (le_max_right d₁ d₂) hd)
  refine ⟨max J₁ J₂, ?_⟩
  intro J hJ T i hi b hb Q P
  have hL19 : 19 ≤ L := by omega
  by_cases hb4 : b < 4
  · have hP0 : ∀ n ∈ T, P n = ∅ := fun n _ => by
      convert Q_filter_empty_of_b_lt_four (i := i) (n := n)
        (fun p => (n - i).factorization p ≠ 1) hL19 hb4
    have hlhs : ∑ n ∈ T, ((P n).filter fun p =>
        (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
        (n - i).factorization p).card = 0 := by
      apply sum_eq_zero
      intro n hn
      simp [hP0 n hn]
    rw [hlhs, mul_zero]
    exact Nat.zero_le _
  · by_cases h2db : J < 2 * d * b
    · have hP0 : ∀ n ∈ T, P n = ∅ := by
        intro n hn
        simp only [T, mem_filter, mem_Ico] at hn
        convert Q_filter_empty_of_J_lt_mul (fun p => (n - i).factorization p ≠ 1)
          hn.1.2 (hn.2.2.2 i hi) (fun p hpf hne => two_le_fac_of_ne_one hpf hne) h2db
      have hlhs : ∑ n ∈ T, ((P n).filter fun p =>
          (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
          (n - i).factorization p).card = 0 := by
        apply sum_eq_zero
        intro n hn
        simp [hP0 n hn]
      rw [hlhs, mul_zero]
      exact Nat.zero_le _
    · have hb4' : 4 ≤ b := by omega
      have h2db' : 2 * d * b ≤ J := by omega
      let P2 := fun n : ℕ => (Q n).filter (fun p => (n - i).factorization p = 2)
      let P3 := fun n : ℕ => (Q n).filter (fun p => 3 ≤ (n - i).factorization p)
      have hdisj : ∀ n : ℕ, Disjoint (P2 n) (P3 n) := by
        intro n
        rw [disjoint_left]
        intro p hp2 hp3
        simp only [P2, P3, mem_filter] at hp2 hp3
        omega
      have hunion : ∀ n : ℕ, P n = P2 n ∪ P3 n := by
        intro n
        ext p
        simp only [P, P2, P3, Q, mem_union, mem_filter]
        constructor
        · rintro ⟨⟨⟨hpf, hLp⟩, hlog⟩, hne1⟩
          have h2 : 2 ≤ (n - i).factorization p := two_le_fac_of_ne_one hpf hne1
          by_cases hEq2 : (n - i).factorization p = 2
          · exact Or.inl ⟨⟨⟨hpf, hLp⟩, hlog⟩, hEq2⟩
          · exact Or.inr ⟨⟨⟨hpf, hLp⟩, hlog⟩, by omega⟩
        · rintro (⟨hQ, hEq2⟩ | ⟨hQ, hge3⟩)
          · exact ⟨hQ, by omega⟩
          · exact ⟨hQ, by omega⟩
      have hlhs_split :
          ∑ n ∈ T, ((P n).filter fun p =>
            (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
            (n - i).factorization p).card =
          (∑ n ∈ T, ((P2 n).filter fun p =>
            (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) < 2).card) +
          (∑ n ∈ T, ((P3 n).filter fun p =>
            (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
            (n - i).factorization p).card) := by
        rw [← sum_add_distrib]
        apply sum_congr rfl
        intro n _
        rw [hunion n, filter_union, card_union_of_disjoint]
        · congr 1
          apply congrArg Finset.card
          ext p
          simp only [P2, mem_filter]
          constructor
          · rintro ⟨⟨hQ, h2⟩, hlt⟩
            rw [h2] at hlt
            exact ⟨⟨hQ, h2⟩, hlt⟩
          · rintro ⟨⟨hQ, h2⟩, hlt⟩
            exact ⟨⟨hQ, h2⟩, by rwa [h2]⟩
        · exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hdisj n)
      have hrhs_split :
          ∑ n ∈ T, ∑ p ∈ P n, (n - i).factorization p * Nat.log 2 p =
          2 * b * (∑ n ∈ T, (P2 n).card) +
          b * (∑ n ∈ T, ∑ p ∈ P3 n, (n - i).factorization p) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro n _
        rw [hunion n, sum_union (hdisj n)]
        congr 1
        · have h2sum : ∑ p ∈ P2 n, (n - i).factorization p * Nat.log 2 p =
              ∑ _p ∈ P2 n, 2 * b := by
            apply sum_congr rfl
            intro p hp
            simp only [P2, Q, mem_filter] at hp
            rw [hp.2, hp.1.2]
          rw [h2sum, sum_const, smul_eq_mul, Nat.mul_comm]
        · rw [mul_sum]
          apply sum_congr rfl
          intro p hp
          simp only [P3, Q, mem_filter] at hp
          rw [hp.1.2, Nat.mul_comm]
      have hbound2 :
          (2 * L * (J + 1)) * (∑ n ∈ T, ((P2 n).filter fun p =>
            (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) < 2).card) ≤
          2 * b * (∑ n ∈ T, (P2 n).card) :=
        hJ₁ J (le_trans (le_max_left J₁ J₂) hJ) i hi b hb4' h2db'
      have hbound3 :
          (2 * L * (J + 1)) * (∑ n ∈ T, ((P3 n).filter fun p =>
            (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
            (n - i).factorization p).card) ≤
          b * (∑ n ∈ T, ∑ p ∈ P3 n, (n - i).factorization p) := by
        by_cases h3db : J < 3 * d * b
        · have hP3_0 : ∀ n ∈ T, P3 n = ∅ := by
            intro n hn
            simp only [T, mem_filter, mem_Ico] at hn
            convert Q_filter_empty_of_J_lt_mul (fun p => 3 ≤ (n - i).factorization p)
              hn.1.2 (hn.2.2.2 i hi) (fun _ _ h3 => h3) h3db
          have h0 : ∑ n ∈ T, ((P3 n).filter fun p =>
              (n - i).centralBinom.factorization p + (if p ≤ 2 * i then 1 else 0) <
              (n - i).factorization p).card = 0 := by
            apply sum_eq_zero
            intro n hn
            simp [hP3_0 n hn]
          rw [h0, mul_zero]
          exact Nat.zero_le _
        · exact hJ₂ J (le_trans (le_max_right J₁ J₂) hJ) i hi b hb4' (by omega)
      rw [hlhs_split, hrhs_split, Nat.mul_add]
      exact Nat.add_le_add hbound2 hbound3

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R3_H3_R1_H2_R1

import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R3.H3.R1
-- Restricts t + 1 = B! * (u + 1) with B ≥ 35:
-- (1) every prime p ≤ B divides B! and hence divides q + 1, so every p ∈ q.primeFactors satisfies B < p;
-- (2) Squarefree q collapses q.factorization p to 1;
-- (3) any single carry witness a ≥ 2 with p^a ≤ 2*(n % p^a) automatically lies in Ico 1 (Nat.log p (2n) + 1),
--     so 1 ≤ card.
-- Decouples into H1 (positive-density squarefree sqrt(2n)-smooth parameters) and H2 (carry survivor).

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R1

open Finset
open scoped Classical

private lemma gt_of_dvd_mul_factorial_sub_one {B K u p : ℕ} (hp : p.Prime)
    (hK : 1 ≤ K) (hdvd : p ∣ K * (B.factorial * (u + 1)) - 1) :
    B < p := by
  by_contra hle
  push Not at hle
  have hpB : p ∣ B.factorial := Nat.dvd_factorial hp.pos hle
  have hpprod : p ∣ K * (B.factorial * (u + 1)) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpB (u + 1)) K
  have hpos : 1 ≤ K * (B.factorial * (u + 1)) :=
    Nat.mul_pos hK (Nat.mul_pos (Nat.factorial_pos B) (Nat.succ_pos u))
  have h1 : p ∣ 1 := by
    have hsub := (Nat.dvd_sub_iff_right hpos hpprod).mp hdvd
    exact hsub
  exact hp.ne_one (Nat.dvd_one.mp h1)

private lemma factorization_eq_one_of_squarefree {q p : ℕ} (hsq : Squarefree q)
    (hp : p ∈ q.primeFactors) :
    q.factorization p = 1 := by
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ q := Nat.dvd_of_mem_primeFactors hp
  have hqne : q ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  have hge1 : 1 ≤ q.factorization p := by
    rw [Nat.Prime.dvd_iff_one_le_factorization hpprime hqne] at hpdvd
    exact hpdvd
  have hle1 : q.factorization p ≤ 1 := by
    by_contra hgt
    have hge2 : 2 ≤ q.factorization p := by omega
    have hp2 : p ^ 2 ∣ q :=
      (hpprime.pow_dvd_iff_le_factorization hqne).mpr hge2
    rw [sq] at hp2
    exact hpprime.ne_one (Nat.isUnit_iff.mp (hsq p hp2))
  omega

private lemma carry_card_ge_one {p n a : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hc : p ^ a ≤ n % p ^ a + n % p ^ a) :
    1 ≤ ((Ico 1 (Nat.log p (n + n) + 1)).filter fun a =>
      p ^ a ≤ n % p ^ a + n % p ^ a).card := by
  have hle : p ^ a ≤ n + n :=
    hc.trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _))
  have hlog : a ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt hle
  have hmem : a ∈ (Ico 1 (Nat.log p (n + n) + 1)).filter fun a =>
      p ^ a ≤ n % p ^ a + n % p ^ a :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, Nat.lt_succ_of_le hlog⟩, hc⟩
  exact Finset.card_pos.mpr ⟨a, hmem⟩

def H1 : Prop :=
  ∃ B : ℕ, 35 ≤ B ∧
    let M := 2431 * Nat.factorial 18
    ∃ T : ℕ,
      T / B <
        ((range T).filter (fun u =>
          let n := M * (B.factorial * (u + 1)) - 1
          ∀ i ∈ range 18,
            let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
            Squarefree q ∧
            ∀ p : ℕ, p.Prime → B < p → p ∣ q → p ^ 2 ≤ n + n)).card

def H2 : Prop :=
  ∀ B : ℕ, 35 ≤ B →
    let M := 2431 * Nat.factorial 18
    ∀ T : ℕ,
      let S := (range T).filter (fun u =>
        let n := M * (B.factorial * (u + 1)) - 1
        ∀ i ∈ range 18,
          let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
          Squarefree q ∧
          ∀ p : ℕ, p.Prime → B < p → p ∣ q → p ^ 2 ≤ n + n)
      T / B < S.card →
      ∃ u ∈ S,
        let n := M * (B.factorial * (u + 1)) - 1
        ∀ i ∈ range 18,
          let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
          ∀ p : ℕ, p.Prime → B < p → p ∣ q →
            ∃ a : ℕ, 2 ≤ a ∧ p ^ a ≤ n % p ^ a + n % p ^ a

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3.H3 := by
  intro h1 h2 _hwin _hleg
  obtain ⟨B, hB35, T, hScard⟩ := h1
  obtain ⟨u, huS, hcarry⟩ := h2 B hB35 T hScard
  have huProps := (Finset.mem_filter.mp huS).2
  let M := 2431 * Nat.factorial 18
  have hprod_pos : 1 ≤ B.factorial * (u + 1) :=
    Nat.mul_pos (Nat.factorial_pos B) (Nat.succ_pos u)
  refine ⟨B.factorial * (u + 1) - 1, ?_⟩
  have ht1 : B.factorial * (u + 1) - 1 + 1 = B.factorial * (u + 1) :=
    Nat.sub_add_cancel hprod_pos
  dsimp only
  rw [ht1]
  intro i hi p hp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpdvd : p ∣ M / (i + 1) * (B.factorial * (u + 1)) - 1 := Nat.dvd_of_mem_primeFactors hp
  have hMdiv_pos : 1 ≤ M / (i + 1) := by
    have hi18 : i + 1 ≤ 18 := by
      have := Finset.mem_range.mp hi
      omega
    have hle : i + 1 ≤ M := by
      have hf : 18 ≤ Nat.factorial 18 := by decide
      have : 18 ≤ M := by
        dsimp only [M]
        omega
      omega
    exact Nat.div_pos hle (Nat.succ_pos i)
  have hBp : B < p := gt_of_dvd_mul_factorial_sub_one hpprime hMdiv_pos hpdvd
  have hsq : Squarefree (M / (i + 1) * (B.factorial * (u + 1)) - 1) := (huProps i hi).1
  have hfac : (M / (i + 1) * (B.factorial * (u + 1)) - 1).factorization p = 1 :=
    factorization_eq_one_of_squarefree hsq hp
  obtain ⟨a, ha2, hca⟩ := hcarry i hi p hpprime hBp hpdvd
  rw [hfac]
  exact carry_card_ge_one hpprime ha2 hca

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R3_H3_R1

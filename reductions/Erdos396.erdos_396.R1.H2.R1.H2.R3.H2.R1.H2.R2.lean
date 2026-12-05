import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R1.H2.R2
-- Uses: #243327
-- Eliminates Nat.log via carry_le_log (p^j ≤ 2*(n % p^j) ≤ 2n implies j ≤ Nat.log p (2n)) and
-- decouples the target into:
-- (1) H1: positive-density 18-consecutive sqrt(2n)-smooth runs (independent of d and base-p carries);
-- (2) H2: carry-retention bound on the full 18-smooth set for N ≥ 34^d (where N < p^d forces p > 34,
--     so only j ≥ 2 carries can occur), bounding carry failures by at most S.card / 2.

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2

open Finset
open scoped Classical

private lemma carry_le_log {p n j : ℕ} (hp : p.Prime)
    (hc : p ^ j ≤ 2 * (n % p ^ j)) :
    j ≤ Nat.log p (2 * n) := by
  have hle : p ^ j ≤ 2 * n := hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
  exact Nat.le_log_of_pow_le hp.one_lt hle

def H1 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ L : ℕ, ∃ N ≥ L,
    N < c * ((range N).filter (fun n => 18 ≤ n ∧
      ∀ i < 18, ∀ p : ℕ, p.Prime → 34 < p → p ∣ n - i → p ^ 2 ≤ 2 * n)).card

def H2 : Prop :=
  ∀ c : ℕ, 1 ≤ c → ∀ d₀ : ℕ, ∃ d ≥ max d₀ (2 * c),
    ∀ N : ℕ, 34 ^ d ≤ N →
      let S := (range N).filter (fun n => 18 ≤ n ∧
        ∀ i < 18, ∀ p : ℕ, p.Prime → 34 < p → p ∣ n - i → p ^ 2 ≤ 2 * n)
      N < c * S.card →
      (S.filter (fun n => ¬ ∀ p : ℕ, p.Prime → N < p ^ d → ∀ i < 18, p ∣ n - i →
        ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j))).card ≤ S.card / 2

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 d₀
  obtain ⟨c, hc1, hH1⟩ := h1
  obtain ⟨d, hd, hH2⟩ := h2 c hc1 d₀
  have hd0 : d₀ ≤ d := le_trans (le_max_left d₀ (2 * c)) hd
  have h2c : 2 * c ≤ d := le_trans (le_max_right d₀ (2 * c)) hd
  refine ⟨d, hd0, ?_⟩
  intro L
  obtain ⟨N, hNmax, hScard⟩ := hH1 (max L (34 ^ d))
  have hNL : L ≤ N := le_trans (le_max_left L (34 ^ d)) hNmax
  have hN34 : 34 ^ d ≤ N := le_trans (le_max_right L (34 ^ d)) hNmax
  let S := (range N).filter (fun n => 18 ≤ n ∧
    ∀ i < 18, ∀ p : ℕ, p.Prime → 34 < p → p ∣ n - i → p ^ 2 ≤ 2 * n)
  let P : ℕ → Prop := fun n =>
    ∀ p : ℕ, p.Prime → N < p ^ d → ∀ i < 18, p ∣ n - i →
      ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)
  have hBad : (S.filter (fun n => ¬ P n)).card ≤ S.card / 2 := hH2 N hN34 hScard
  let G := S.filter P
  have hpart : G.card + (S.filter (fun n => ¬ P n)).card = S.card := by
    have hdisj : Disjoint G (S.filter (fun n => ¬ P n)) := by
      apply Finset.disjoint_left.mpr
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hunion : G ∪ S.filter (fun n => ¬ P n) = S := by
      ext x
      simp only [G, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hS_le_2G : S.card ≤ 2 * G.card := by omega
  have hNG : N < d * G.card := by
    calc N < c * S.card := hScard
      _ ≤ c * (2 * G.card) := Nat.mul_le_mul_left c hS_le_2G
      _ = (2 * c) * G.card := by ring
      _ ≤ d * G.card := Nat.mul_le_mul_right G.card h2c
  have hsub : G ⊆ (range N).filter (fun n => 18 ≤ n ∧
      ∀ p : ℕ, p.Prime → N < p ^ d → ∀ i < 18, p ∣ n - i →
        ∃ j : ℕ, 1 ≤ j ∧ j ≤ Nat.log p (2 * n) ∧ p ^ j ≤ 2 * (n % p ^ j)) := by
    intro n hn
    obtain ⟨hnS, hnP⟩ := Finset.mem_filter.mp hn
    obtain ⟨hnR, hn18, _⟩ := Finset.mem_filter.mp hnS
    refine Finset.mem_filter.mpr ⟨hnR, hn18, ?_⟩
    intro p hp hNpd i hi hpdvd
    obtain ⟨j, hj2, hcj⟩ := hnP p hp hNpd i hi hpdvd
    exact ⟨j, by omega, carry_le_log hp hcj, hcj⟩
  refine ⟨N, hNL, lt_of_lt_of_le hNG (Nat.mul_le_mul_left d (Finset.card_le_card hsub))⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R1_H2_R2

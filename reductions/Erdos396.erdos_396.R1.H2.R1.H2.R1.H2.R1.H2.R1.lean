import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Uses: #253495, #255272
-- Decouples the 18-form carry-density target into:
-- (1) H1: pure sqrt(2n)-smoothness density on [0, T) for some B ≥ 60 (avoiding the B ≤ 58
--     single-form tail obstruction), requiring > 36 * (T / B + sqrt(M * B! * T) + 1) smooth parameters;
-- (2) H2: carry-failure exception bound on the full smooth set in [0, T), showing at most half of
--     the smooth parameters fail the p^a ≤ 2*(n % p^a) carry condition (with Nat.log eliminated,
--     since p^a ≤ 2*(n % p^a) ≤ 2n automatically implies a ∈ Ico 2 (Nat.log p (2n) + 1)).

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped Classical

private lemma carry_mem_Ico {p n a : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hc : p ^ a ≤ n % p ^ a + n % p ^ a) :
    a ∈ Ico 2 (Nat.log p (n + n) + 1) := by
  have hle : p ^ a ≤ n + n :=
    hc.trans (Nat.add_le_add (Nat.mod_le _ _) (Nat.mod_le _ _))
  have hlog : a ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt hle
  exact Finset.mem_Ico.mpr ⟨ha, Nat.lt_succ_of_le hlog⟩

def H1 : Prop :=
  ∃ B : ℕ, 60 ≤ B ∧
    let M := 2431 * Nat.factorial 18
    ∃ T : ℕ,
      36 * (T / B + Nat.sqrt (M * B.factorial * T) + 1) <
        ((range T).filter (fun u =>
          let n := M * (B.factorial * (u + 1)) - 1
          ∀ i ∈ range 18,
            let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
            ∀ p : ℕ, p.Prime → B < p → p ∣ q → p ^ 2 ≤ n + n)).card

def H2 : Prop :=
  ∀ B : ℕ, 60 ≤ B →
    let M := 2431 * Nat.factorial 18
    ∀ T : ℕ,
      let S := (range T).filter (fun u =>
        let n := M * (B.factorial * (u + 1)) - 1
        ∀ i ∈ range 18,
          let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
          ∀ p : ℕ, p.Prime → B < p → p ∣ q → p ^ 2 ≤ n + n)
      36 * (T / B + Nat.sqrt (M * B.factorial * T) + 1) < S.card →
      (S.filter (fun u =>
        let n := M * (B.factorial * (u + 1)) - 1
        ¬ ∀ i ∈ range 18,
          let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
          ∀ p : ℕ, p.Prime → B < p → p ∣ q →
            ∃ a : ℕ, 2 ≤ a ∧ p ^ a ≤ n % p ^ a + n % p ^ a)).card ≤ S.card / 2

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨B, hB60, T, hScard⟩ := h1
  let M := 2431 * Nat.factorial 18
  let S := (range T).filter (fun u =>
    let n := M * (B.factorial * (u + 1)) - 1
    ∀ i ∈ range 18,
      let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
      ∀ p : ℕ, p.Prime → B < p → p ∣ q → p ^ 2 ≤ n + n)
  let P : ℕ → Prop := fun u =>
    let n := M * (B.factorial * (u + 1)) - 1
    ∀ i ∈ range 18,
      let q := M / (i + 1) * (B.factorial * (u + 1)) - 1
      ∀ p : ℕ, p.Prime → B < p → p ∣ q →
        ∃ a : ℕ, 2 ≤ a ∧ p ^ a ≤ n % p ^ a + n % p ^ a
  have hBad : (S.filter (fun u => ¬ P u)).card ≤ S.card / 2 := h2 B hB60 T hScard
  let G := S.filter P
  have hpart : G.card + (S.filter (fun u => ¬ P u)).card = S.card := by
    have hdisj : Disjoint G (S.filter (fun u => ¬ P u)) := by
      apply Finset.disjoint_left.mpr
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hunion : G ∪ S.filter (fun u => ¬ P u) = S := by
      ext x
      simp only [G, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hGcard : 18 * (T / B + Nat.sqrt (M * B.factorial * T) + 1) < G.card := by
    change 36 * (T / B + Nat.sqrt (M * B.factorial * T) + 1) < S.card at hScard
    omega
  refine ⟨B, by omega, T, G, ?_, hGcard, ?_⟩
  · exact (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  · dsimp only
    intro u hu i hi p hp hBp hpq
    have hPu : P u := (Finset.mem_filter.mp hu).2
    obtain ⟨a, ha2, hcarry⟩ := hPu i hi p hp hBp hpq
    exact ⟨a, carry_mem_Ico hp ha2 hcarry, hcarry⟩

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1

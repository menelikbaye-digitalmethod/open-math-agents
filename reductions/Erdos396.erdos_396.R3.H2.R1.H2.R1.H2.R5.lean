import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1

-- Reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R5 of step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2

/-!
# Primorial Prefix Elimination and Pomerance AP Squarefree Sieve for `R3.H2.R1.H2.R1.H2` (`R5`)

Reduces `OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1.H2` into three substantial components:
1. `H1`: Arbitrary-cutoff `B` primorial prefix elimination on `M = (k + 1)! * ∏_{q ≤ B} q`:
   `L p = padicValNat p (k + 1)! + 1` satisfies `p ^ L p ∣ n + 1` and
   `∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ L p` for all `p ≤ B` and every `n = M * (t + 1) - 1`.
2. `H2`: Pomerance AP squarefree sieve bounding the number of `t < T` for which the window sum
   `∑ i ∈ range (k + 1), padicValNat p ((M * (t + 1) - 1) - i)` exceeds `1` at any prime `p > B`.
3. `H3`: Remaining cofinal single-carry density core above cutoff `B`.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R5

open Finset

/-- Arbitrary-`B` primorial smoothness and small-prime prefix elimination on `n = M * (t + 1) - 1`. -/
def H1 : Prop :=
  ∀ k B : ℕ, 2 ≤ B → k < B →
    let M := (k + 1).factorial * (∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q)
    k + 1 < M ∧
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) ∧
    ∀ t : ℕ,
      let n := M * (t + 1) - 1
      k < n ∧
      ∀ p : ℕ, p.Prime → p ≤ B →
        p ^ (padicValNat p (k + 1).factorial + 1) ∣ n + 1 ∧
        ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ padicValNat p (k + 1).factorial + 1

/-- Pomerance AP squarefree sieve for the `padicValNat` window sum above cutoff `B`. -/
def H2 : Prop :=
  ∀ k B M T : ℕ, 2 ≤ B → k < B → k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, t ∉ bad → ∀ p : ℕ, p.Prime → B < p →
        ∑ i ∈ Finset.range (k + 1), padicValNat p ((M * (t + 1) - 1) - i) ≤
          if ∃ i ≤ k, p ∣ (M * (t + 1) - 1) - i then 1 else 0

/-- Remaining cofinal single-carry density core above cutoff `B`. -/
def H3 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ B : ℕ, 2 ≤ B ∧ k < B ∧
    let M := (k + 1).factorial * (∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q)
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p →
        (∃ i ≤ k, p ∣ (M * (t + 1) - 1) - i) →
        ∃ j ∈ Finset.Ico 1 (2 * (M * (t + 1) - 1) + 1),
          p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 K
  obtain ⟨k, hkK, B, hB2, hkB, T, G, hGT, hGcard, hG⟩ := h3 K
  let M := (k + 1).factorial * (∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q)
  obtain ⟨hMlt, hMsm, hMprop⟩ := h1 k B hB2 hkB
  obtain ⟨bad, hbad_card, hbad⟩ := h2 k B M T hB2 hkB hMlt hMsm
  obtain ⟨t, htG, ht_not_bad⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hbad_card hGcard)
  have htT : t < T := Finset.mem_range.mp (hGT htG)
  let n := M * (t + 1) - 1
  obtain ⟨hkn, hsmall⟩ := hMprop t
  refine ⟨k, hkK, B, n, hkn, fun p => padicValNat p (k + 1).factorial + 1, hsmall, ?_⟩
  intro p hp hBp
  have hsq := hbad t htT ht_not_bad p hp hBp
  by_cases hex : ∃ i ≤ k, p ∣ n - i
  · have hex' : ∃ i ≤ k, p ∣ (M * (t + 1) - 1) - i := hex
    rw [if_pos hex'] at hsq
    obtain ⟨j, hjI, hjc⟩ := hG t htG p hp hBp hex'
    have hcard :
        1 ≤ ((Finset.Ico 1 (2 * n + 1)).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjI, hjc⟩⟩
    exact hsq.trans hcard
  · have hex' : ¬ ∃ i ≤ k, p ∣ (M * (t + 1) - 1) - i := hex
    rw [if_neg hex'] at hsq
    exact hsq.trans (Nat.zero_le _)

end OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R5

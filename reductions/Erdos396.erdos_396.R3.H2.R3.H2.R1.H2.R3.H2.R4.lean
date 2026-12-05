import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3

-- Reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2.R4 of step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R3.H2

/-!
# Primorial Elimination, Pomerance AP Squarefree Sieve, and Digit Criterion for `R3.H2.R3.H2.R1.H2.R3.H2` (`R4`)

Reduces `OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3.H2` into four distinct components:
1. `H1`: Arbitrary-`B` primorial elimination on `M = (k + 1)! * ∏_{q ≤ B} q`: for every `t` and
   `n = M * (t + 1) - 1`, every prime `p ≤ B` satisfies
   `∑ i ∈ range (k + 1), padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p`.
2. `H2`: Pomerance AP squarefree sieve bounding the number of `t < T` for which the `padicValNat`
   window sum exceeds `1` at any prime `p > B`.
3. `H3`: Base-`p` upper-half digit criterion: existence of `r` with `p ≤ 2 * ((n / p ^ r) % p)`
   implies `1 ≤ (Nat.centralBinom n).factorization p`.
4. `H4`: Remaining single-digit density core above cutoff `B`.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R4

open Finset

/-- Arbitrary-`B` primorial elimination for the `padicValNat` window sum up to `B`. -/
def H1 : Prop :=
  ∀ k B : ℕ, 2 ≤ B → k < B →
    let M := (k + 1).factorial * (∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q)
    k + 1 < M ∧
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) ∧
    ∀ t : ℕ,
      let n := M * (t + 1) - 1
      k < n ∧
      ∀ p : ℕ, p.Prime → p ≤ B →
        ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ (Nat.centralBinom n).factorization p

/-- Pomerance AP squarefree sieve for the `padicValNat` window sum above cutoff `B`. -/
def H2 : Prop :=
  ∀ k B M T : ℕ, 2 ≤ B → k < B → k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ bad : Finset ℕ, bad.card ≤ (k + 1) * (T / B + Nat.sqrt (M * T) + 1) ∧
      ∀ t < T, t ∉ bad → ∀ p : ℕ, p.Prime → B < p →
        ∑ i ∈ Finset.range (k + 1), padicValNat p ((M * (t + 1) - 1) - i) ≤ 1

/-- Any upper-half base-`p` digit of `n` yields `1 ≤ (Nat.centralBinom n).factorization p`. -/
def H3 : Prop :=
  ∀ p n : ℕ, p.Prime → (∃ r : ℕ, p ≤ 2 * ((n / p ^ r) % p)) →
    1 ≤ (Nat.centralBinom n).factorization p

/-- Remaining single-digit density core above cutoff `B`. -/
def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧
    let M := (k + 1).factorial * (∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q)
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p →
        (∃ i ≤ k, p ∣ (M * (t + 1) - 1) - i) →
        ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p ^ r) % p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, hB2, hkB, T, G, hGT, hGcard, hG⟩ := h4 k
  let M := (k + 1).factorial * (∏ q ∈ (Finset.range (B + 1)).filter Nat.Prime, q)
  obtain ⟨hMlt, hMsm, hMprop⟩ := h1 k B hB2 hkB
  obtain ⟨bad, hbad_card, hbad⟩ := h2 k B M T hB2 hkB hMlt hMsm
  obtain ⟨t, htG, ht_not_bad⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hbad_card hGcard)
  have htT : t < T := Finset.mem_range.mp (hGT htG)
  let n := M * (t + 1) - 1
  obtain ⟨hkn, hsmall⟩ := hMprop t
  refine ⟨n, hkn, fun p hp hex => ?_⟩
  by_cases hpB : p ≤ B
  · exact hsmall p hp hpB
  · have hBp : B < p := by omega
    have hsq := hbad t htT ht_not_bad p hp hBp
    have hdig := hG t htG p hp hBp hex
    exact hsq.trans (h3 p n hp hdig)

end OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R3_H2_R4

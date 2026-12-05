import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R2

/-! Split the window count at a variable prime-power cutoff. -/
namespace OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R2_H2_R2

open Finset

/-- Count windows passing the residue tests for primes with few digits.
The exponent can be chosen after the factorial modulus is fixed. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * (k + 1) ≤ B ∧ ∀ d L : ℕ, ∃ T ≥ L,
    let M := B.factorial ^ 2
    ∃ S : Finset ℕ, S ⊆ range T ∧
      2 * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < S.card ∧
      ∀ t ∈ S, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        let n := M * (t + 1) - 1
        2 * M * T < p ^ d → p ∣ n - i →
          ∃ j ∈ Ico 1 (2 * n + 1), p ^ j ≤ 2 * (n % p ^ j)

/-- Small primes with carry-free expansions have a small combined exceptional
set on a fixed factorial progression, once the digit cutoff is large. -/
def H2 : Prop :=
  ∀ k B : ℕ, 2 * (k + 1) ≤ B → ∃ d L : ℕ, ∀ T ≥ L,
    let M := B.factorial ^ 2
    ∃ E : Finset ℕ, E.card ≤ (k + 1) * (T / B) ∧
      ∀ t < T, ∀ i ≤ k, ∀ p : ℕ, p.Prime → B < p →
        let n := M * (t + 1) - 1
        p ^ d ≤ 2 * M * T → p ∣ n - i →
          (∀ j ∈ Ico 1 (2 * n + 1), 2 * (n % p ^ j) < p ^ j) → t ∈ E

lemma dvd_of_carry {p n j : ℕ} (hp : p.Prime) (hj : j ∈ Ico 1 (2 * n + 1))
    (hc : p ^ j ≤ 2 * (n % p ^ j)) : p ∣ n.centralBinom := by
  let : Fact p.Prime := ⟨hp⟩
  have hv : 1 ≤ padicValNat p n.centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose, padicValNat_choose (by omega : n ≤ 2 * n)
      (Nat.lt_succ_of_le (Nat.log_le_self p (2 * n))), show 2 * n - n = n by omega]
    apply Finset.card_pos.mpr
    exact ⟨j, mem_filter.mpr ⟨hj, by simpa [two_mul] using hc⟩⟩
  simpa using (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero n)).mpr hv

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R2.H2 := by
  intro hlarge hsmall k
  obtain ⟨B, hB, hmany⟩ := hlarge k
  obtain ⟨d, L, hrare⟩ := hsmall k B hB
  obtain ⟨T, hT, S, hST, hsize, htest⟩ := hmany d L
  obtain ⟨E, hE, hbad⟩ := hrare T hT
  refine ⟨B, T, hB, S \ E, sdiff_subset.trans hST, ?_, ?_⟩
  · have h := Finset.le_card_sdiff E S
    have hb := Nat.mul_le_mul_left (k + 1)
      (show T / B ≤ T / B + Nat.sqrt (B.factorial ^ 2 * T) + 1 by omega)
    omega
  · intro t ht i hi p hp hBp n hdvd
    obtain ⟨hs, he⟩ := mem_sdiff.mp ht
    by_cases h : 2 * B.factorial ^ 2 * T < p ^ d
    · obtain ⟨j, hj, hc⟩ := htest t hs i hi p hp hBp h hdvd
      exact dvd_of_carry hp hj hc
    · by_contra hn
      apply he
      apply hbad t (mem_range.mp (hST hs)) i hi p hp hBp (by omega) hdvd
      intro j hj
      exact lt_of_not_ge fun hc => hn (dvd_of_carry hp hj hc)

end OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R2_H2_R2

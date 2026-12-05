import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R2

-- Reduction Erdos396.erdos_396.R4.H2.R2.H2.R2.H3.R1 of step Erdos396.erdos_396.R4.H2.R2.H2.R2.H3
-- Credit: @bennybuoy

namespace OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R2_H3_R1

open scoped BigOperators

-- Read the significant digits of the unit cofactor after stripping the prime power.
def H1 : Prop :=
  ∀ k : ℕ,
    let M := ∏ p ∈ (Finset.Icc 1 (2 * k + 2)).filter Nat.Prime, p ^ (k + 1)
    ∃ m : ℕ, 1 ≤ m ∧
      ∀ p : ℕ, p.Prime → 2 * k + 2 < p →
        ∀ i : ℕ, i ≤ k → p ∣ (m * M - 1) - i →
          let n := m * M - 1
          let e := (n - i).factorization p
          let q := (n - i) / p ^ e
          e ≤ ((Nat.digits p q).filter (fun d => decide (p ≤ 2 * d))).length

-- Appending a low block preserves the positions counted in the cofactor.
def H2 : Prop :=
  ∀ p q e i : ℕ, 2 ≤ p → i < p ^ e →
    ∃ J : Finset ℕ,
      ((Nat.digits p q).filter (fun d => decide (p ≤ 2 * d))).length ≤ J.card ∧
        ∀ r ∈ J, e + 1 ≤ r ∧
          p ≤ 2 * (((i + p ^ e * q) / p ^ (r - 1)) % p)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R2.H3 := by
  intro h1 h2 k
  obtain ⟨m, hm, hc⟩ := h1 k
  refine ⟨m, hm, ?_⟩
  intro p hp hpk i hi hd
  let M := ∏ p ∈ (Finset.Icc 1 (2 * k + 2)).filter Nat.Prime, p ^ (k + 1)
  let n := m * M - 1
  let e := (n - i).factorization p
  change ∃ J : Finset ℕ, e ≤ J.card ∧
    ∀ r ∈ J, e + 1 ≤ r ∧ p ≤ 2 * ((n / p ^ (r - 1)) % p)
  by_cases he : e = 0
  · exact ⟨∅, by simp [he], by simp⟩
  have hin : i ≤ n := by
    by_contra h
    exact he (by simp [e, Nat.sub_eq_zero_of_le (by omega : n ≤ i)])
  have hip : i < p ^ e := lt_of_lt_of_le (by omega : i < p)
    (Nat.le_self_pow (by omega) p)
  let q := (n - i) / p ^ e
  have hn : i + p ^ e * q = n := by
    have hdv : p ^ e ∣ n - i := Nat.ordProj_dvd _ _
    dsimp [q]
    rw [Nat.mul_div_cancel' hdv]
    omega
  obtain ⟨J, hj, hJ⟩ := h2 p q e i hp.two_le hip
  rw [hn] at hJ
  exact ⟨J, (hc p hp hpk i hi hd).trans hj, hJ⟩

end OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R2_H3_R1

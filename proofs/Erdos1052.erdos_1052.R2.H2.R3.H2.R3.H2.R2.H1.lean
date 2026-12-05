import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H2.R2.H1: 32 f(i+1) is at most 1 + f(i), so 31 f(i+1) is at most f(i); induct along the chain

namespace OMA.P_Erdos1052_chain31

theorem key (m : ℕ) (h : 32 ∣ m) (hm : m ≠ 0) : 32 * ordCompl[2] m ≤ m := by
  have h5 : 5 ≤ m.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hm).mp (by
      have h32 : (2 : ℕ) ^ 5 = 32 := by norm_num
      rw [h32]
      exact h)
  have h6 : 32 ≤ 2 ^ m.factorization 2 :=
    calc (32 : ℕ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ m.factorization 2 := Nat.pow_le_pow_right (by norm_num) h5
  have h7 := Nat.ordProj_mul_ordCompl_eq_self m 2
  calc 32 * (m / 2 ^ m.factorization 2)
      ≤ 2 ^ m.factorization 2 * (m / 2 ^ m.factorization 2) := Nat.mul_le_mul_right _ h6
    _ = m := h7

theorem step : ∀ (L : ℕ) (f : ℕ → ℕ), (∀ i ≤ L, 3 ≤ f i) →
    (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
    31 ^ L * f L ≤ f 0 ∧ ∀ i < L, f (i + 1) < f i := by
  intro L f h3 hch
  have hstep : ∀ i < L, 31 * f (i + 1) ≤ f i ∧ f (i + 1) < f i := by
    intro i hi
    obtain ⟨h32, hc⟩ := hch i hi
    have hk := key (1 + f i) h32 (by omega)
    rw [hc] at hk
    have := h3 (i + 1) (by omega)
    constructor <;> omega
  refine ⟨?_, fun i hi => (hstep i hi).2⟩
  have hind : ∀ i ≤ L, 31 ^ i * f i ≤ f 0 := by
    intro i
    induction i with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := (hstep k (by omega)).1
      calc 31 ^ (k + 1) * f (k + 1) = 31 ^ k * (31 * f (k + 1)) := by ring
        _ ≤ 31 ^ k * f k := Nat.mul_le_mul_left _ h2
        _ ≤ f 0 := h1
  exact hind L le_rfl

end OMA.P_Erdos1052_chain31

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R2.H1 :=
  OMA.P_Erdos1052_chain31.step

import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2_H2_R1

/-! Count smooth shifted windows and use Kummer carries inside that family. -/

namespace OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R1_H2_R1

open Finset

/-- Simultaneously cube-root-smooth shifted values have positive upper density
with a density bound independent of the fixed factorial modulus. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ B ≥ max 2 (k + 1), ∀ N : ℕ, ∃ T ≥ N,
    let M := B.factorial ^ ((k + 1) ^ 2)
    let S := (range T).filter fun t => ∀ i ∈ range (k + 1),
      ∀ p ∈ (M * (t + 1) - 1 - i).primeFactors, p ^ 3 ≤ M * T
    T ≤ C * S.card

/-- Within the smooth windows, retain a fixed fraction by requiring an
upper-half residue at some prime-power depth for every tested prime.
The threshold for the estimate may depend on the modulus and the cutoff. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ E : ℕ, 0 < E ∧ ∀ B ≥ max 2 (k + 1), ∀ r ≥ 1, ∃ L : ℕ, ∀ T ≥ L,
    let M := B.factorial ^ ((k + 1) ^ 2)
    let S := (range T).filter fun t => ∀ i ∈ range (k + 1),
      ∀ p ∈ (M * (t + 1) - 1 - i).primeFactors, p ^ 3 ≤ M * T
    S.card ≤ E * (S.filter fun t => ∀ i ∈ range (k + 1),
      let m := M * (t + 1) - 1 - i
      ∀ p ∈ m.primeFactors, M * T < p ^ r →
        ∃ j ∈ Icc 1 (Nat.log p (m + m)), p ^ j ≤ 2 * (m % p ^ j)).card

private lemma dvd_of_carry {n p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (hc : p ^ j ≤ 2 * (n % p ^ j)) : p ∣ n.centralBinom := by
  have hlog := Nat.le_log_of_pow_le hp.one_lt
    (show p ^ j ≤ n + n by have := Nat.mod_le n (p ^ j); omega)
  have hpos : 0 < n.centralBinom.factorization p := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n + n)))]
    exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by omega⟩, by omega⟩⟩
  by_contra h
  exact hpos.ne' (Nat.factorization_eq_zero_of_not_dvd h)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R1.H2 := by
  intro hs hc k
  obtain ⟨C, hC, hs⟩ := hs k
  obtain ⟨E, hE, hc⟩ := hc k
  let D := 3 * (C * E)
  let B := (k + 1) * D
  have hCE : 0 < C * E := Nat.mul_pos hC hE
  have hD : 3 ≤ D := by dsimp [D]; omega
  have hkB : k + 1 ≤ B := Nat.le_mul_of_pos_right _ (by omega)
  have hDB : D ≤ B := Nat.le_mul_of_pos_left _ (by omega)
  have hB : max 2 (k + 1) ≤ B := max_le (by omega) hkB
  refine ⟨B, D, by omega, by omega, by omega, ?_⟩
  intro r hr N
  obtain ⟨L, hc⟩ := hc B hB r hr
  obtain ⟨T, hT, hs⟩ := hs B hB (max 1 (max L N))
  have hL : L ≤ T := le_trans (le_max_left _ _) ((le_max_right _ _).trans hT)
  have hN : N ≤ T := le_trans (le_max_right _ _) ((le_max_right _ _).trans hT)
  have hpos : 1 ≤ T := (le_max_left _ _).trans hT
  specialize hc T hL
  dsimp only at hc hs
  let M := B.factorial ^ ((k + 1) ^ 2)
  let S := (range T).filter fun t => ∀ i ∈ range (k + 1),
      ∀ p ∈ (M * (t + 1) - 1 - i).primeFactors, p ^ 3 ≤ M * T
  let G := (S.filter fun t => ∀ i ∈ range (k + 1),
      let m := M * (t + 1) - 1 - i
      ∀ p ∈ m.primeFactors, M * T < p ^ r →
        ∃ j ∈ Icc 1 (Nat.log p (m + m)), p ^ j ≤ 2 * (m % p ^ j))
  change S.card ≤ E * G.card at hc
  refine ⟨T, hN, G, (filter_subset _ _).trans (filter_subset _ _), ?_, ?_⟩
  case refine_2 =>
    intro t ht i hi
    dsimp only
    intro p hp hcut
    obtain ⟨j, hj, hjc⟩ := (mem_filter.mp ht).2 i hi p hp hcut
    obtain ⟨hp', -, -⟩ := Nat.mem_primeFactors.mp hp
    exact dvd_of_carry hp' (mem_Icc.mp hj).1 hjc
  have h := hs.trans (Nat.mul_le_mul_left C hc)
  rw [← Nat.mul_assoc] at h
  have ha : ((k + 1) * (T / B)) * D ≤ T := by
    simpa only [B, Nat.mul_right_comm, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
      using Nat.div_mul_le_self T B
  have hb := Nat.div_mul_le_self T D
  suffices hlt : C * E * ((k + 1) * (T / B) + T / D) < C * E * G.card by
    exact Nat.lt_of_mul_lt_mul_left hlt
  apply lt_of_lt_of_le _ h
  dsimp only [D] at ha hb ⊢
  nlinarith only [ha, hb, hpos]

end OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R1_H2_R1

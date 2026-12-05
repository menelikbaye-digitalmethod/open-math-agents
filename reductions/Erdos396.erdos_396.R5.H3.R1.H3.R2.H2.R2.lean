import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1_H3_R2

namespace OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H2_R2

open Finset

-- A marginal density bound uniform in the fixed progression and cutoff exponent.
def H1 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ k B m : ℕ, k < B → 2 ≤ B → 2 ≤ m →
    ∃ L : ℕ, ∀ Y ≥ L, ∀ i ≤ k,
      let S := (range (Y ^ m)).filter fun t =>
        let s := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1 - i
        ∀ p ∈ s.primeFactors, Y < p → p ∣ (s / p).centralBinom
      Y ^ m ≤ C * S.card

-- Along arbitrarily large scales the joint density is at least a fixed
-- fraction of the product of the marginal densities, uniformly in B and m.
open Classical in
def H2 : Prop :=
  ∀ k : ℕ, ∃ A : ℕ, 0 < A ∧ ∀ B m : ℕ, k < B → 2 ≤ B → 2 ≤ m →
    ∀ N : ℕ, ∃ Y ≥ N,
      let T := Y ^ m
      let S := fun i : ℕ => (range T).filter fun t =>
        let s := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1 - i
        ∀ p ∈ s.primeFactors, Y < p → p ∣ (s / p).centralBinom
      (∏ i ∈ range (k + 1), (S i).card) ≤
        A * T ^ k * ((range T).filter fun t => ∀ i ∈ range (k + 1), t ∈ S i).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2.H2 := by
  classical
  rintro ⟨C, hC, marginal⟩ joint k
  obtain ⟨A, hA, corr⟩ := joint k
  let D := 4 * (A * C ^ (k + 1))
  let B := (k + 1) * D
  have hD : 4 ≤ D := by
    have : 0 < A * C ^ (k+1) := by positivity
    dsimp [D]
    omega
  have hk : k < B := by dsimp [B]; nlinarith
  have hB : 2 ≤ B := by dsimp [B]; nlinarith
  refine ⟨B, D, hB, hk, by omega, ?_⟩
  intro m hm N
  obtain ⟨L, hL⟩ := marginal k B m hk hB hm
  obtain ⟨Y, hY, hprod⟩ := corr B m hk hB hm (max (max B N) L)
  let T := Y ^ m
  let P := fun (i t : ℕ) =>
    let s := B.factorial ^ ((k + 1) ^ 2) * (t + 1) - 1 - i
    ∀ p ∈ s.primeFactors, Y < p → p ∣ (s / p).centralBinom
  let S := fun i => (range T).filter (P i)
  let Q := fun t => ∀ i ∈ range (k + 1), t ∈ S i
  let G := (range T).filter Q
  have hp : (∏ i ∈ range (k + 1), (S i).card) ≤ A * T ^ k * G.card := by simpa [G, Q, S, P, T] using hprod
  have h := Finset.prod_le_prod' (s := range (k+1)) (f := fun _ => T)
    (g := fun i => C * (S i).card) (fun i hi => by simpa [S, P, T] using hL Y (by omega) i (by simpa using hi))
  simp only [prod_const, card_range, prod_mul_distrib] at h
  have ht : 0 < T := by dsimp [T]; exact pow_pos (by omega) _
  have bound : T ≤ A * C ^ (k+1) * G.card := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos ht k)
    calc
      T ^ k * T = T ^ (k+1) := (pow_succ _ _).symm
      _ ≤ _ := h
      _ ≤ _ := Nat.mul_le_mul_left _ hp
      _ = _ := by ring
  refine ⟨Y, le_trans (le_max_left _ _) hY, G, filter_subset Q (range T), ?_, ?_⟩
  · have hb := Nat.div_mul_le_self T B
    have hd := Nat.div_mul_le_self T D
    change (k+1) * (T / B) + T / D < G.card
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    calc
      D * ((k+1) * (T / B) + T / D) = T / B * B + T / D * D := by dsimp [B]; ring
      _ ≤ T + T := Nat.add_le_add hb hd
      _ < D * G.card := by dsimp [D]; nlinarith
  · intro t ht i hi
    have hq : Q t := (mem_filter.mp (show t ∈ (range T).filter Q from ht)).2
    have hs : t ∈ (range T).filter (P i) := hq i (mem_range.mpr (Nat.lt_succ_of_le hi))
    exact (mem_filter.mp hs).2

end OMA.R_Erdos396_erdos_396_R5_H3_R1_H3_R2_H2_R2

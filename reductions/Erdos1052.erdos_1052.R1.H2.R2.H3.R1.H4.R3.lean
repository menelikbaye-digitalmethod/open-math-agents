import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1_H4_R3

-- A primitive divisor of the Mersenne number at exponent 2 * a
-- divides the plus factor and is congruent to one modulo 2 * a.
def H1 : Prop :=
  ∀ a : ℕ, 4 ≤ a → 4 ∣ a →
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 ^ a + 1 ∧
      orderOf (2 : ZMod q) = 2 * a ∧ 2 * a ∣ q - 1

-- Bound the least primitive prime divisor occurring in the odd part.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    ¬ Squarefree (n / 2 ^ a) → 4 ≤ a → 4 ∣ a →
    ∀ q : ℕ, q.Prime → q ∣ n / 2 ^ a → q ∣ 2 ^ a + 1 →
      orderOf (2 : ZMod q) = 2 * a →
      (∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 →
        orderOf (2 : ZMod p) = 2 * a → 2 * a ∣ p - 1 → q ≤ p) → q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1.H4 := by
  classical
  intro hprim hbound
  obtain ⟨B, hB⟩ := hbound
  refine ⟨B, ?_⟩
  intro n hn hns _ hfour _ _ _ S R _ ha _ hdvd _
  let a := padicValNat 2 n
  let P := fun q : ℕ => q.Prime ∧ q ∣ 2 ^ a + 1 ∧ orderOf (2 : ZMod q) = 2 * a ∧ 2 * a ∣ q - 1
  obtain ⟨r, hr, hrd, hro, hcong⟩ := hprim a ha hfour
  have hex : ∃ q, P q := ⟨r, hr, hrd, hro, hcong⟩
  let q := Nat.find hex
  obtain ⟨hq, hqd, hqo, hd⟩ : P q := Nat.find_spec hex
  have hsmall := hB n hn hns ha hfour q hq (dvd_trans hqd hdvd) hqd hqo
    (fun p hp hpdiv ho hc => Nat.find_min' hex (show P p from ⟨hp, hpdiv, ho, hc⟩))
  have hle := Nat.le_of_dvd (show 0 < q - 1 by have := hq.two_le; omega) hd
  change a ≤ B
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R1_H4_R3

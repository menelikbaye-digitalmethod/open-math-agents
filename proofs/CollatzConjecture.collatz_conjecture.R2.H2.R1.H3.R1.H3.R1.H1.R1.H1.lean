import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Proof of `CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R1.H3.R1.H1.R1.H1`

Certifies the 19 mod-262144 Collatz stopping-time classes via `from_pairs` and kernel-verified
29-step parity counts.
-/

namespace OMA.CollatzMod262144H1

open CollatzConjecture

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private lemma cert18 :
    ∀ p ∈ ([(42015, 29), (44063, 29), (48159, 29), (53279, 29), (56351, 29), (95263, 29),
      (98335, 29), (101407, 29), (102431, 29), (110623, 29), (150559, 29), (152607, 29),
      (155679, 29), (161823, 29), (201759, 29), (204831, 29), (210975, 29), (219167, 29),
      (261151, 29)] : List (ℕ × ℕ)),
      ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card ≤ 18 ∧
        3001 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card <
          2 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 0)).card *
          1000 ^ ((Finset.range p.2).filter (fun i => collatzStep^[i] p.1 % 2 = 1)).card := by
  decide +kernel

set_option maxRecDepth 100000 in
private lemma map18 :
    ([(42015, 29), (44063, 29), (48159, 29), (53279, 29), (56351, 29), (95263, 29),
      (98335, 29), (101407, 29), (102431, 29), (110623, 29), (150559, 29), (152607, 29),
      (155679, 29), (161823, 29), (201759, 29), (204831, 29), (210975, 29), (219167, 29),
      (261151, 29)] : List (ℕ × ℕ)).map Prod.fst =
    ([42015, 44063, 48159, 53279, 56351, 95263, 98335, 101407, 102431, 110623, 150559,
      152607, 155679, 161823, 201759, 204831, 210975, 219167, 261151] : List ℕ) := by
  decide +kernel

end OMA.CollatzMod262144H1

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro n h18
  rw [← OMA.CollatzMod262144H1.map18] at h18
  exact OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R1_H3_R1.from_pairs n 18 _
    OMA.CollatzMod262144H1.cert18
    (by rw [show (2 : ℕ) ^ 18 = 262144 by norm_num]; exact h18)

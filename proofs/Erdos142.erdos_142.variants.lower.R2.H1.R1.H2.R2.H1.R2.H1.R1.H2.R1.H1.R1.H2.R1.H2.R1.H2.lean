import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open Finset

namespace A9E142P

theorem four_pow_dvd (m d : ℕ) (hd : 0 < d)
    (h : ∀ (i : Fin m) (t : ℕ), d ≠ (2*t+1)*(2*4^i.val) ∧ 2*d ≠ (2*t+1)*(2*4^i.val)) :
    4^m ∣ d := by
  obtain ⟨k, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  obtain ⟨t, rfl⟩ := ho
  have hk : 2 * m ≤ k := by
    by_contra hlt
    push Not at hlt
    rcases Nat.even_or_odd k with ⟨i, hi⟩ | ⟨i, hi⟩
    · have him : i < m := by omega
      apply (h ⟨i, him⟩ t).2
      subst hi
      rw [show i + i = 2 * i by ring, pow_mul]
      norm_num
      ring
    · have him : i < m := by omega
      apply (h ⟨i, him⟩ t).1
      subst hi
      rw [pow_succ, pow_mul]
      norm_num
      ring
  have : 4^m ∣ 2^k := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]
    exact Nat.pow_dvd_pow 2 hk
  exact this.mul_right _

theorem card_triple (a d : ℕ) : ({a, a+d, a+2*d} : Finset ℕ).card ≤ 3 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
    (by rw [Finset.card_singleton])))

theorem solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  dsimp only [OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2]
  intro N A m hT P hP hdisj
  obtain ⟨B, hBA, hB12, hhit⟩ := hT
  have hpick : ∀ X ∈ P, ∃ x ∈ X, x ∈ B := by
    intro X hX
    obtain ⟨_, a, d, hd, hN, rfl, hs⟩ := hP X hX
    exact hhit a d hN (four_pow_dvd m d hd hs) (hP _ hX).1
  choose! f hfX hfB using hpick
  have hinj : Set.InjOn f (P : Set (Finset ℕ)) := by
    intro X hX Y hY hXY
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj X hX Y hY hne) (hfX X hX) (hXY ▸ hfX Y hY)
  have hPB : P.card ≤ B.card :=
    Finset.card_le_card_of_injOn f (fun X hX => hfB X hX) hinj
  have hU : (P.biUnion id).card ≤ 3 * P.card := by
    calc (P.biUnion id).card ≤ ∑ X ∈ P, (id X).card := Finset.card_biUnion_le
      _ ≤ ∑ _X ∈ P, 3 := by
          apply Finset.sum_le_sum
          intro X hX
          obtain ⟨_, a, d, _, _, rfl, _⟩ := hP X hX
          exact card_triple a d
      _ = 3 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

end A9E142P

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := A9E142P.solution

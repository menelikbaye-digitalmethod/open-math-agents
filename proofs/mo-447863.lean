import OMAStatements.S_mo_447863
import Mathlib.GroupTheory.GroupAction.CardCommute
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

open OMA.S_mo_447863 WeierstrassCurve

private lemma mass_mul_card (p : ℕ) [Fact p.Prime] (N : ℤ) :
    (Fintype.card (VariableChange (ZMod p)) : ℚ) * ellipticMass p N = (models p N).card := by
  classical
  let G := VariableChange (ZMod p)
  let X := modelAction p N
  let : Fintype (curveClasses p N) := Fintype.ofFinite _
  let (x : X) : Fintype (MulAction.stabilizer G x) := Fintype.ofFinite _
  calc
    (Fintype.card G : ℚ) * ellipticMass p N =
        ∑ c : curveClasses p N, (Fintype.card G : ℚ) / Fintype.card (MulAction.stabilizer G c.out) := by
      rw [ellipticMass, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [Nat.card_eq_fintype_card, div_eq_mul_inv]
    _ = ∑ c : curveClasses p N,
        ((Fintype.card G / Fintype.card (MulAction.stabilizer G c.out) : ℕ) : ℚ) := by
      apply Finset.sum_congr rfl
      intro c _
      have hdvd := Subgroup.card_subgroup_dvd_card (MulAction.stabilizer G c.out)
      simp only [Nat.card_eq_fintype_card] at hdvd
      rw [Nat.cast_div hdvd]
      exact_mod_cast (Fintype.card_pos_iff.mpr (inferInstance : Nonempty (MulAction.stabilizer G c.out))).ne'
    _ = (models p N).card := by
      rw [← Nat.cast_sum, ← MulAction.card_eq_sum_card_group_div_card_stabilizer G X]
      exact_mod_cast (Fintype.card_coe (models p N))

private def fixedTally (p : ℕ) [Fact p.Prime] (N : ℤ) : ℕ :=
  ∑ g : VariableChange (ZMod p), ((models p N).filter fun W => g • W = W).card

private lemma fixedTally_eq (p : ℕ) [Fact p.Prime] (N : ℤ) :
    fixedTally p N = Nat.card (curveClasses p N) * Fintype.card (VariableChange (ZMod p)) := by
  classical
  let G := VariableChange (ZMod p)
  let X := modelAction p N
  let : Fintype (curveClasses p N) := Fintype.ofFinite _
  let (g : G) : Fintype (MulAction.fixedBy X g) := Fintype.ofFinite _
  calc
    fixedTally p N = ∑ g : G, Fintype.card (MulAction.fixedBy X g) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [← Fintype.card_coe]
      apply Fintype.card_congr
      exact {
        toFun := fun W => ⟨⟨W.val, (Finset.mem_filter.mp W.property).1⟩,
          Subtype.ext (Finset.mem_filter.mp W.property).2⟩
        invFun := fun W => ⟨W.val.val,
          Finset.mem_filter.mpr ⟨W.val.property, congrArg Subtype.val W.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    _ = Nat.card (curveClasses p N) * Fintype.card G := by
      rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, Nat.card_eq_fintype_card]

private lemma results_of_counts (p : ℕ) [Fact p.Prime] (a : ℤ) (count : ℕ)
    (hm : ((models p ((p : ℤ) + 1 - a)).card : ℚ) =
      (Fintype.card (VariableChange (ZMod p)) : ℚ) / 2 * hurwitz (a ^ 2 - 4 * (p : ℤ)))
    (hc : fixedTally p ((p : ℤ) + 1 - a) = count * Fintype.card (VariableChange (ZMod p))) :
    ((p : ℚ) - 1) * ellipticMass p ((p : ℤ) + 1 - a) =
      ((p : ℚ) - 1) / 2 * hurwitz (a ^ 2 - 4 * (p : ℤ)) ∧
    Nat.card (curveClasses p ((p : ℤ) + 1 - a)) = count := by
  have hcard : 0 < Fintype.card (VariableChange (ZMod p)) := Fintype.card_pos_iff.mpr ⟨1⟩
  have hcardq : (Fintype.card (VariableChange (ZMod p)) : ℚ) ≠ 0 := by exact_mod_cast hcard.ne'
  rw [fixedTally_eq] at hc
  refine ⟨?_, Nat.eq_of_mul_eq_mul_right hcard hc⟩
  rw [← mass_mul_card] at hm
  have h := mul_left_cancel₀ hcardq (show
    (Fintype.card (VariableChange (ZMod p)) : ℚ) * ellipticMass p ((p : ℤ) + 1 - a) =
      (Fintype.card (VariableChange (ZMod p)) : ℚ) * (hurwitz (a ^ 2 - 4 * (p : ℤ)) / 2) by
    rw [hm]; ring)
  rw [h]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private lemma casesTwo (a : ℤ) (ha : a ^ 2 ≤ 4 * (2 : ℤ)) :
    ((2 : ℚ) - 1) * ellipticMass 2 ((2 : ℤ) + 1 - a) =
      ((2 : ℚ) - 1) / 2 * hurwitz (a ^ 2 - 4 * (2 : ℤ)) ∧
    Nat.card (curveClasses 2 ((2 : ℤ) + 1 - a)) = 1 := by
  have hl : -2 ≤ a := by
    by_contra! h
    have h' : a ≤ -3 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -a - 3 by omega) (show 0 ≤ -a + 3 by omega)]
  have hr : a ≤ 2 := by
    by_contra! h
    have h' : 3 ≤ a := by omega
    nlinarith [mul_nonneg (show 0 ≤ a - 3 by omega) (show 0 ≤ a + 3 by omega)]
  apply results_of_counts 2 a 1 <;> interval_cases a <;> decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma casesThree (a : ℤ) (ha : a ^ 2 ≤ 4 * (3 : ℤ)) :
    ((3 : ℚ) - 1) * ellipticMass 3 ((3 : ℤ) + 1 - a) =
      ((3 : ℚ) - 1) / 2 * hurwitz (a ^ 2 - 4 * (3 : ℤ)) ∧
    Nat.card (curveClasses 3 ((3 : ℤ) + 1 - a)) = (if a = 0 then 2 else 1) := by
  have hl : -3 ≤ a := by
    by_contra! h
    have h' : a ≤ -4 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -a - 4 by omega) (show 0 ≤ -a + 4 by omega)]
  have hr : a ≤ 3 := by
    by_contra! h
    have h' : 4 ≤ a := by omega
    nlinarith [mul_nonneg (show 0 ≤ a - 4 by omega) (show 0 ≤ a + 4 by omega)]
  apply results_of_counts 3 a (if a = 0 then 2 else 1) <;> interval_cases a <;> decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_447863.main := by
  refine ⟨?_, ?_⟩
  · rintro p hp (rfl | rfl) a ha
    · simpa using casesTwo a ha
    · simpa using casesThree a ha
  · change (Nat.card (curveClasses 2 ((2 : ℤ) + 1 - 0)) : ℚ) ≠
      ((2 : ℚ) - 1) / 2 * hurwitz (-8)
    rw [(casesTwo 0 (by decide)).2]
    decide +kernel

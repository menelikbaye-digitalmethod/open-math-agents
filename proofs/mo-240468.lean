import OMAStatements.S_mo_240468
import Mathlib

namespace OMA.P_mo_240468

open OMA.S_mo_240468

private theorem two_differentials {G A : Type*} [AddGroup G] [AddCommGroup A]
    (f : G → G → A) (a b c d : G) :
    differentialThree (differentialTwo f) a b c d = 0 := by
  simp only [differentialThree, differentialTwo, add_assoc]
  abel

private theorem normalize {G A : Type*} [AddGroup G] [AddCommGroup A]
    (f : G → G → G → A) (hf : ∀ a b c d, differentialThree f a b c d = 0) :
    ∃ b : G → G → A,
      let F := fun x y z => f x y z - differentialTwo b x y z
      (∀ x y z w, differentialThree F x y z w = 0) ∧
      (∀ y z, F 0 y z = 0) ∧ (∀ x z, F x 0 z = 0) ∧ (∀ x y, F x y 0 = 0) := by
  classical
  let b (x y : G) := if x = 0 then f 0 0 y else if y = 0 then -f x 0 0 else 0
  have hzero : f 0 0 0 = 0 := by simpa [differentialThree] using hf 0 0 0 0
  have hleft (x : G) : b 0 x = f 0 0 x := by simp [b]
  have hright (x : G) : b x 0 = -f x 0 0 := by
    by_cases hx : x = 0
    · subst x
      simp [b, hzero]
    · simp [b, hx]
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · intro x y z w
    calc
      _ = differentialThree f x y z w -
          differentialThree (differentialTwo b) x y z w := by
        simp only [differentialThree]
        abel
      _ = 0 := by rw [hf, two_differentials b, sub_zero]
  · intro y z
    apply sub_eq_zero.2
    calc
      f 0 y z = differentialTwo b 0 y z + differentialThree f 0 0 y z := by
        simp only [differentialTwo, differentialThree, zero_add, hleft]
        abel
      _ = _ := by rw [hf, add_zero]
  · intro x z
    apply sub_eq_zero.2
    calc
      f x 0 z = differentialTwo b x 0 z - differentialThree f x 0 0 z := by
        simp only [differentialTwo, differentialThree, zero_add, add_zero, hleft, hright]
        abel
      _ = _ := by rw [hf, sub_zero]
  · intro x y
    apply sub_eq_zero.2
    calc
      f x y 0 = differentialTwo b x y 0 + differentialThree f x y 0 0 := by
        simp only [differentialTwo, differentialThree, add_zero, hright]
        abel
      _ = _ := by rw [hf, add_zero]

private theorem inversion_normalized {A : Type*} [AddCommGroup A]
    (F : ZMod 3 → ZMod 3 → ZMod 3 → A)
    (h : ∀ a b c d, differentialThree F a b c d = 0)
    (hleft : ∀ b c, F 0 b c = 0) (hmiddle : ∀ a c, F a 0 c = 0)
    (hright : ∀ a b, F a b 0 = 0) :
    ∃ g : ZMod 3 → ZMod 3 → A,
      ∀ a b c, F (-a) (-b) (-c) - F a b c = differentialTwo g a b c := by
  have add11 : (1 : ZMod 3) + 1 = 2 := by decide
  have add12 : (1 : ZMod 3) + 2 = 0 := by decide
  have add21 : (2 : ZMod 3) + 1 = 0 := by decide
  have add22 : (2 : ZMod 3) + 2 = 1 := by decide
  have neg1 : -(1 : ZMod 3) = 2 := by decide
  have neg2 : -(2 : ZMod 3) = 1 := by decide
  have zero_ne_one : (0 : ZMod 3) ≠ 1 := by decide
  have zero_ne_two : (0 : ZMod 3) ≠ 2 := by decide
  have one_ne_two : (1 : ZMod 3) ≠ 2 := by decide
  let p := F 2 2 2 - F 1 1 1
  let q := F 2 2 1 - F 1 1 2
  have hmiddle_diff : F 2 1 2 - F 1 2 1 = -p := by
    calc
      _ = -p + (differentialThree F 1 2 2 2 - differentialThree F 1 1 1 2) := by
        simp only [p, differentialThree, add11, add12, add22, hleft, hright]
        abel
      _ = _ := by simp only [h, sub_zero, add_zero]
  have hside_diff : F 2 1 1 - F 1 2 2 = -q := by
    calc
      _ = -q + (differentialThree F 2 1 1 1 - differentialThree F 1 1 1 2) := by
        simp only [q, differentialThree, add11, add12, add21, hleft, hright]
        abel
      _ = _ := by simp only [h, sub_zero, add_zero]
  have hp : p = q + q := by
    calc
      _ = q + q + (differentialThree F 1 1 2 1 - differentialThree F 1 1 1 1 -
          differentialThree F 2 2 1 1) := by
        simp only [p, q, differentialThree, add11, add12, add21, add22, hmiddle, hright]
        abel
      _ = _ := by simp only [h, sub_zero, add_zero]
  have hpq : p - q = q := by
    rw [hp]
    abel
  have hmiddle_rev : F 1 2 1 - F 2 1 2 = p := by
    simpa only [neg_sub, neg_neg] using congrArg Neg.neg hmiddle_diff
  have hside_rev : F 1 2 2 - F 2 1 1 = q := by
    simpa only [neg_sub, neg_neg] using congrArg Neg.neg hside_diff
  let g (a b : ZMod 3) :=
    if b = 2 then if a = 1 then p else if a = 2 then p - q else 0 else 0
  refine ⟨g, ?_⟩
  intro a b c
  by_cases ha : a = 0
  · subst a
    simp [differentialTwo, g, zero_ne_one, zero_ne_two, hleft]
  by_cases hb : b = 0
  · subst b
    simp [differentialTwo, g, zero_ne_one, zero_ne_two, hmiddle]
  by_cases hc : c = 0
  · subst c
    simp [differentialTwo, g, zero_ne_two, hright]
  have allCases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases (allCases a).resolve_left ha with rfl | rfl <;>
    rcases (allCases b).resolve_left hb with rfl | rfl <;>
    rcases (allCases c).resolve_left hc with rfl | rfl <;>
    simp only [differentialTwo, g, add11, add12, add21, add22, neg1, neg2,
      if_true, if_pos rfl, if_neg zero_ne_one, if_neg zero_ne_two, if_neg one_ne_two,
      if_neg one_ne_two.symm, sub_zero, zero_add, add_zero, sub_self, zero_sub]
  all_goals
    first
    | rfl
    | exact hmiddle_diff
    | exact hmiddle_rev
    | (change q = p - (p - q); abel)
    | (rw [hside_diff]; abel)
    | (rw [hside_rev, hpq]; done)
    | (rw [hpq]; simp only [q, neg_sub]; done)
    | (simp only [p]; abel)

private theorem inversion_difference {A : Type*} [AddCommGroup A]
    (f : ZMod 3 → ZMod 3 → ZMod 3 → A)
    (hf : ∀ a b c d, differentialThree f a b c d = 0) :
    ∃ g : ZMod 3 → ZMod 3 → A,
      ∀ a b c, f (-a) (-b) (-c) - f a b c = differentialTwo g a b c := by
  obtain ⟨base, hF, hleft, hmiddle, hright⟩ := normalize f hf
  let F := fun a b c => f a b c - differentialTwo base a b c
  obtain ⟨g, hg⟩ := inversion_normalized F hF hleft hmiddle hright
  let corrected (a b : ZMod 3) := g a b + base (-a) (-b) - base a b
  refine ⟨corrected, ?_⟩
  intro a b c
  calc
    _ = (F (-a) (-b) (-c) - F a b c) +
        (differentialTwo base (-a) (-b) (-c) - differentialTwo base a b c) := by
      dsimp only [F]
      abel
    _ = _ := by
      rw [hg]
      simp only [differentialTwo, corrected, neg_add]
      abel

end OMA.P_mo_240468

open OMA.P_mo_240468

theorem OMA.solution : type_of% @OMA.S_mo_240468.main := by
  refine ⟨ZMod 3, inferInstance, ?_⟩
  refine ⟨inferInstance, AddEquiv.neg (ZMod 3), ?_, ?_⟩
  · rintro ⟨z, hz⟩
    have h := hz (1 : ZMod 3)
    change -(1 : ZMod 3) = z + 1 - z at h
    have hone : z + 1 - z = 1 := by abel
    rw [hone] at h
    exact (by decide : -(1 : ZMod 3) ≠ 1) h
  · intro f hf
    exact inversion_difference f hf

import OMAStatements.S_mo_296523
import Mathlib
open OMA.S_mo_296523 OMA.S_mo_296523.F
private abbrev V := Fin 3
private def mul (x y : V) : V := if x=0 ∨ y=0 then 0 else max x y
private def arr (x y : V) : V := if x=0 then 2 else if x≤y then y else 0
private def j (x : V) : V := if x=0 then 0 else 2
private def v : F → V
| atom _ => 1
| bot => 0
| imp a b => arr (v a) (v b)
| disj a b => max (v a) (v b)
| circ a => j (v a)
private instance : Std.Associative mul := ⟨by decide⟩
private instance : Std.Commutative mul := ⟨by decide⟩
private def w (g : C) := (g.map v).fold mul 1
private theorem wz : w 0 = 1 := rfl
private theorem wc (a : F) (g : C) : w (a ::ₘ g) = mul (v a) (w g) := by simp [w,Multiset.fold_cons_left]
private theorem wa (g h : C) : w (g+h) = mul (w g) (w h) := by
 induction g using Multiset.induction_on with
 | empty => simp [wz, show ∀ x : V, mul 1 x = x by decide]
 | cons a g ih => simp [Multiset.cons_add,wc,ih,Std.Associative.assoc]
private theorem sound {g a} (h : S g a) : w g ≤ v a := by
 induction h with
 | id a => change w (a ::ₘ 0) ≤ v a; rw [wc,wz,show ∀ x : V, mul x 1 = x by decide]
 | cut _ _ i k => rw [wc] at k; rw [wa]; exact (show ∀ x y z t : V, x ≤ y → mul y z ≤ t → mul x z ≤ t by decide) _ _ _ _ i k
 | il _ _ i k => rw [wc] at k; rw [wc,wa]; exact (show ∀ d a b g c : V, d ≤ a → mul b g ≤ c → mul (arr a b) (mul g d) ≤ c by decide) _ _ _ _ _ i k
 | ir _ i => rw [wc] at i; exact (show ∀ a g b : V, mul a g ≤ b → g ≤ arr a b by decide) _ _ _ i
 | mr _ i => exact (show ∀ g a : V, g ≤ a → g ≤ j a by decide) _ _ i
 | ml _ i => rw [wc] at i ⊢; exact (show ∀ a g b : V, mul a g ≤ j b → mul (j a) g ≤ j b by decide) _ _ _ i
 | em a => exact (show ∀ x : V, 1 ≤ max x (arr x 0) by decide) _
 | nb => decide
 | dl _ _ i k => rw [wc] at i k ⊢; exact (show ∀ a b g c : V, mul a g ≤ c → mul b g ≤ c → mul (max a b) g ≤ c by decide) _ _ _ _ i k
 | dr₁ _ i => exact le_trans i (le_max_left _ _)
 | dr₂ _ i => exact le_trans i (le_max_right _ _)
 | bl => rw [wc]; exact (show ∀ g c : V, mul 0 g ≤ c by decide) _ _
private theorem swap (a b : F) : a ::ₘ {b} = b ::ₘ {a} := Multiset.cons_swap a b 0
theorem OMA.solution : type_of% @OMA.S_mo_296523.main := by
 have ev (a b : F) : M (imp a b ::ₘ {a}) {b} := by
  simpa using (M.il (g := {a}) (h := 0) (d := 0) (e := {b}) (M.id a) (M.id b))
 constructor
 · intro a
   constructor
   · have p : M (a ::ₘ {neg a}) {circ bot} := by rw [swap]; exact M.mr (d := 0) (ev a bot)
     have q := M.ml (d := 0) p
     have r : M {circ bot} {bot} := by simpa using (M.cut (h := {circ bot}) (d := 0) M.nb (ev (circ bot) bot))
     have t : M {circ bot} 0 := by simpa using (M.cut (h := 0) (d := 0) r M.bl)
     have u : M (neg a ::ₘ {circ a}) 0 := by rw [swap]; simpa using (M.cut (h := 0) (d := 0) q t)
     apply M.ir (d := 0)
     simpa using (M.cut (by rw [swap]; exact M.em a : M 0 (neg a ::ₘ {a})) u)
   · exact M.ir (M.mr (d := 0) (M.id a))
 · refine ⟨fun a => S.ir (S.mr (S.id a)), ?_⟩
   intro h
   exact (by decide : ¬ w 0 ≤ v (imp (circ (atom 0)) (atom 0))) (sound (h (atom 0)))

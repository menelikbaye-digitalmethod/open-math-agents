import OMAStatements.S_mo_271427
import Mathlib
open OMA.S_mo_271427
theorem OMA.solution : type_of% @OMA.S_mo_271427.main := by
 intro K _ _ S T F _ hf a b ha hb d _ _ _ x y _ hx hy
 dsimp only
 refine ⟨fun i j => add_div .., ?_, ?_⟩
 · intro k hk h
   have hn : k ∉ T := fun ht => h (hf ⟨hk, ht⟩)
   have hr := fun j => hb k j (Or.inl hn)
   have hc := fun i => hb i k (Or.inr hn)
   constructor
   · intro i j
     by_cases hi : i = k
     · subst i; simp [mutate, hr]
     by_cases hj : j = k
     · subst j; simp [mutate, hc]
     simp [mutate, hi, hj, hr, hc, add_assoc, add_comm, add_left_comm]
   · intro i
     by_cases hi : i = k
     · subst i; simp [xm, hy k hn]
     simp [xm, hi, hc, hy k hn, mul_assoc, mul_comm, mul_left_comm]
 · intro k hk h
   have hn : k ∉ S := fun hs => h (hf ⟨hs, hk⟩)
   have hr := fun j => ha k j (Or.inl hn)
   have hc := fun i => ha i k (Or.inr hn)
   constructor
   · intro i j
     by_cases hi : i = k
     · subst i; simp [mutate, hr]
     by_cases hj : j = k
     · subst j; simp [mutate, hc]
     simp [mutate, hi, hj, hr, hc, add_assoc]
   · intro i
     by_cases hi : i = k
     · subst i; simp [xm, hx k hn]
     simp [xm, hi, hc, hx k hn, mul_assoc]

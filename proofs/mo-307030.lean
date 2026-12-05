import OMAStatements.S_mo_307030
import Mathlib
open OMA.S_mo_307030
private theorem orientEq {n} (w u : Weight n) (same : ∀ a b c d, [a,b,c,d].Nodup → (maxPair u a b c d ↔ maxPair w a b c d)) : orientable u ↔ orientable w := by
  have nd (m : V n → V n) (hi : Function.Involutive m) (hf : ∀ x, m x ≠ x) (x y : V n) (h : x ≠ y) (g : m x ≠ y) : [x,m x,y,m y].Nodup ∧ [x,y,m x,m y].Nodup := by
    have inj := hi.injective
    have e : x ≠ m y := fun k => g (by rw [k,hi y])
    simp [hf,Ne.symm (hf x),Ne.symm (hf y),h,g,Ne.symm g,e,inj.ne h]
  have ac (m) : acceptable u m ↔ acceptable w m := by
    constructor <;> rintro ⟨hi,hf,h⟩ <;> refine ⟨hi,hf,fun x y e g => ?_⟩ <;> specialize h x y e g <;> have hh := same _ _ _ _ (nd m hi hf x y e g).1 <;> tauto
  have rr (m) (ha : acceptable w m) : remAdj u m = remAdj w m := by
    funext x y; apply propext; unfold remAdj
    by_cases e : x = y
    · simp [e]
    by_cases g : m x = y
    · simp [g]
    rw [same _ _ _ _ (nd m ha.1 ha.2.1 x y e g).2]
  unfold orientable
  simp_rw [ac]
  constructor <;> intro h m hm <;> specialize h m hm <;> simpa only [rr m hm] using h
theorem OMA.solution : type_of% @OMA.S_mo_307030.main := by
  intro n hn _ w hw t
  let B := (∑ x, ∑ y, w x y) + 1
  let p := fun x => B * (t.symm x).val
  let u := fun x y => if x = y then 0 else w x y + p x + p y
  refine ⟨u, ⟨?_, ?_, ?_⟩, orientEq w u ?_, ?_, ?_⟩
  · intro x y; simp only [u, eq_comm (a := x) (b := y), hw.1 x y]; ring_nf
  · intro x; simp [u]
  · intro x y h; simp only [u, if_neg h]; have := hw.2.2 x y h; omega
  · intro a b c d h; simp at h; simp [maxPair,u,h.1.1,h.1.2.1,h.1.2.2,h.2.1.1,h.2.1.2,h.2.2]; omega
  · refine ⟨(∑ x, p x) + ∑ x, p x, fun s => ?_⟩
    have rot (i : Fin n) : i ≠ finRotate n i := by
      haveI : NeZero n := ⟨by omega⟩
      aesop
    simp only [cost,u, s.injective.eq_iff, if_neg (rot _), Finset.sum_add_distrib]
    rw [Equiv.sum_comp s p, Equiv.sum_comp (finRotate n) (fun i => p (s i)), Equiv.sum_comp s p]; omega
  · intro i j h
    haveI : NeZero n := ⟨by omega⟩
    have r : (finRotate n i).val = i.val + 1 := by rw [finRotate_apply]; simp [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (show 1 < n by omega),Nat.mod_eq_of_lt (show i.val + 1 < n by omega)]
    have e : i ≠ finRotate n i := by intro he; have := congrArg Fin.val he; omega
    have g : i ≠ j := by intro he; subst j; omega
    have b : w (t i) (t (finRotate n i)) < B := by
      have a := Finset.single_le_sum (f := w (t i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (t (finRotate n i)))
      have c := Finset.single_le_sum (f := fun x => ∑ y, w x y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (t i))
      dsimp [B]; omega
    have k := Nat.mul_le_mul_left B (show (finRotate n i).val + 1 ≤ j.val by omega)
    simp only [u,t.injective.eq_iff, if_neg e, if_neg g,p,Equiv.symm_apply_apply,Nat.mul_add,Nat.mul_one] at *; omega

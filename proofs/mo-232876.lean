import OMAStatements.S_mo_232876
import Mathlib
open OMA.S_mo_232876
namespace OMA.Proof232876
variable {m : ℕ} {f : A m → A m → A m}
private theorem rowInd (h : Laver m f) {P : A m → Prop} (hz : P 0) (hs : ∀ i, i.val+1 < 2^m → P i → P (f i 0)) (y : A m) : P y := by
  obtain ⟨v,hv⟩ := y
  induction v with
  | zero => exact hz
  | succ v ih =>
    let i : A m := ⟨v,by omega⟩
    have e : f i 0 = ⟨v+1,hv⟩ := by apply Fin.ext; rw [h.1,Nat.mod_eq_of_lt hv]
    rw [← e]; exact hs i hv (ih _)
private theorem topid (h : Laver m f) (a : A m) (ha : ¬ a.val+1 < 2^m) (b : A m) : f a b = b := by
  have e : f a 0 = 0 := by apply Fin.ext; rw [h.1,show a.val+1 = 2^m by have := a.isLt; omega,Nat.mod_self]; rfl
  apply rowInd h (P := fun b => f a b = b) e _ b
  intro i _ hi; rw [h.2,hi,e]
private theorem growth (h : Laver m f) (x y : A m) (hx : x.val+1 < 2^m) : x.val < (f x y).val := by
  induction x using (measure (fun x : A m => 2^m-x.val)).wf.induction generalizing y with
  | h x ih =>
    apply rowInd h (P := fun y => x.val < (f x y).val) _ _ y
    · rw [h.1, Nat.mod_eq_of_lt hx]; omega
    · intro i _ hi
      rw [h.2]
      by_cases ht : (f x i).val+1 < 2^m
      · exact lt_trans hi (ih _ (by change 2^m-(f x i).val < 2^m-x.val; have := (f x i).isLt; omega) _ ht)
      · rw [topid h _ ht, h.1, Nat.mod_eq_of_lt hx]; omega
private def good (s : List (A m)) := ∀ a ∈ s, a.val+1 < 2^m
private def code : List (A m) → ℕ
| [] => 0
| a::s => a.val*(2^m)^s.length + code s
private theorem bound (s : List (A m)) : code s < (2^m)^s.length := by
  induction s with
  | nil => simp [code]
  | cons a s ih => simp only [code, List.length_cons, pow_succ]; have := Nat.mul_le_mul_right ((2^m)^s.length) (show a.val+1 ≤ 2^m from a.isLt); nlinarith
private theorem step (h : Laver m f) {s t} (w : Move f s t) (g : good t) : good s ∧ s.length=t.length ∧ code s < code t := by
  induction w with
  | head a b s =>
    simp only [good, List.mem_cons, forall_eq_or_imp] at g ⊢
    obtain ⟨hab,ha,hs⟩ := g
    have inc := growth h a b ha
    have hb : b.val+1 < 2^m := by
      by_contra hn
      have e := topid h b hn 0
      have eq := h.2 a b 0
      rw [e] at eq
      have gr := growth h (f a b) (f a 0) hab
      rw [← eq, h.1, Nat.mod_eq_of_lt ha] at gr
      omega
    refine ⟨⟨ha,hb,hs⟩,rfl,?_⟩
    have := bound (b::s)
    have hh := Nat.mul_le_mul_right ((2^m)^(s.length+1)) (show a.val+1 ≤ (f a b).val from inc)
    rw [Nat.add_mul,one_mul] at hh
    simp only [code, List.length_cons] at *
    omega
  | tail a w ih =>
    simp only [good, List.mem_cons, forall_eq_or_imp] at g ⊢
    obtain ⟨hs,hl,hc⟩ := ih g.2
    exact ⟨⟨g.1,hs⟩,by simp [hl],by simp only [code,hl]; omega⟩
private theorem path (h : Laver m f) {k s t} (w : Word f k s t) (g : good t) : good s ∧ s.length=t.length ∧ code s+k ≤ code t := by
  induction w with
  | nil => exact ⟨g,rfl,by omega⟩
  | cons v _ ih => specialize ih g; have z := step h v ih.1; exact ⟨z.1,z.2.1.trans ih.2.1,by have := z.2.2; have := ih.2.2; omega⟩
end OMA.Proof232876
theorem OMA.solution : type_of% @OMA.S_mo_232876.main := by
  intro n m f h k s t hl w g
  have z := OMA.Proof232876.path h w g
  have b := OMA.Proof232876.bound t
  rw [← z.2.1,hl] at b
  have := z.2.2
  omega

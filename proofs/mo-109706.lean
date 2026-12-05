import OMAStatements.S_mo_109706
import Mathlib
open scoped NNReal
open OMA.S_mo_109706
private theorem dc (x : List ℂ) : ‖x.sum‖₊ ≤ peak x := by
  cases x with
  | nil => simp
  | cons a as =>
    let x := a :: as
    let k : Fin x.length := ⟨0, by simp [x]⟩
    have h : coeff x k = x.sum := by
      simp only [coeff, k, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
      rw [← List.sum_ofFn, List.ofFn_getElem]
    exact h ▸ (Finset.le_sup (f := fun i => ‖coeff x i‖₊) (Finset.mem_univ k))
private theorem search_ok {α : Type*} (f : α → ℝ≥0) (P : α → Prop) (s : α → Bool)
    (hs : ∀ a b, s a = true → P b → f a ≤ f b)
    (l : List α) (a : α) (ha : P a) (hl : ∀ b ∈ l, P b) :
    let w := search s (fun b a => decide (f b < f a)) a l
    P w ∧ f w ≤ f a ∧ ∀ b ∈ l, f w ≤ f b := by
  induction l generalizing a with
  | nil => simp [search, ha]
  | cons b bs ih =>
    have hb := hl b (by simp)
    have hbs : ∀ c ∈ bs, P c := fun c hc => hl c (by simp [hc])
    by_cases stop : s a = true
    · simp only [search, stop, if_true]
      exact ⟨ha, le_rfl, fun c hc => hs a c stop (hl c hc)⟩
    by_cases h : f b < f a
    · simp only [search, stop, if_false, h, decide_true, if_true]
      obtain ⟨hp, hw, ht⟩ := ih b hb hbs
      exact ⟨hp, hw.trans h.le, fun c hc => (List.mem_cons.mp hc).elim (fun e => e ▸ hw) (ht c)⟩
    · simp only [search, stop, h, decide_false, Bool.false_eq_true, if_false]
      obtain ⟨hp, hw, ht⟩ := ih a ha hbs
      exact ⟨hp, hw, fun c hc => (List.mem_cons.mp hc).elim (fun e => e ▸ hw.trans (le_of_not_gt h)) (ht c)⟩
private theorem opt {α : Type*} (g : List α → List ℂ) (x : List α) (hg : ∀ y, y.Perm x → (g y).Perm (g x)) :
  (arrange g x).Perm x ∧ ∀ y : List α, y.Perm x → peak (g (arrange g x)) ≤ peak (g y) := by
  let s := fun a => decide (peak (g a) ≤ ‖(g x).sum‖₊)
  have hs : ∀ a (b : List α), s a = true → b.Perm x → peak (g a) ≤ peak (g b) := by
    intro a b h hb
    have H : peak (g a) ≤ ‖(g x).sum‖₊ := of_decide_eq_true h
    rw [← (hg b hb).sum_eq] at H
    exact H.trans (dc _)
  obtain ⟨hp, _, hm⟩ := search_ok (fun y => peak (g y)) (fun y => y.Perm x) s hs x.permutations x (.refl _) (fun _ h => List.mem_permutations.mp h)
  exact ⟨hp, fun _ h => hm _ (List.mem_permutations.mpr h)⟩
theorem OMA.solution : type_of% @OMA.S_mo_109706.main := by
  exact ⟨fun x _ => opt id x (fun _ h => h), fun B _ _ => opt List.flatten B (fun _ h => h.flatten)⟩

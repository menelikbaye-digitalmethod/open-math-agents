import OMAStatements.S_oeis_a269467
import Mathlib

/-!
Proof of the empirical column recurrences of OEIS A269467 for k = 1..7 (in fact for every k ≥ 1).

Method: build the arrays from the right, prepending one value at a time. Up to a renaming of the
values, a valid array is in one of four states: empty, no repeated value yet, its first value equal
to its first repeated value, or its first value different from it. The number of values that can be
prepended, and the state reached, depend only on the state; with q = k + 1 values the counts B, C, D
of the last three states satisfy B' = (q-1)B, C' = B + 2D, D' = (q-1)C + (q-2)D. Eliminating gives the
recurrence T(n) = (2q-3)T(n-1) - (q-1)(q-4)T(n-2) - 2(q-1)^2 T(n-3).
-/

namespace OMA.Helpers_a269467

open Finset OMA.S_oeis_a269467

variable {q : ℕ}

theorem reps_nil : reps ([] : List (Fin q)) = [] := rfl
theorem reps_single (v : Fin q) : reps [v] = [] := rfl
theorem reps_cons2 (v u : Fin q) (l : List (Fin q)) :
    reps (v :: u :: l) = (if v = u then [v] else []) ++ reps (u :: l) := by
  unfold reps
  simp only [List.tail_cons, List.zip_cons_cons, List.filter_cons, decide_eq_true_eq]
  split_ifs <;> simp

def valid (l : List (Fin q)) : Prop := (reps l).IsChain (· ≠ ·)

instance : DecidablePred (@valid q) := fun l => by unfold valid; infer_instance

/-- the state of an array: 0 empty, 1 no repeat, 2 first value = first repeated value, 3 otherwise -/
def cls : List (Fin q) → ℕ
  | [] => 0
  | u :: l => match reps (u :: l) with
    | [] => 1
    | r :: _ => if u = r then 2 else 3

/-- the number of values that can be prepended to an array of state c to reach state c' -/
def w (q : ℕ) : ℕ → ℕ → ℕ
  | 0, 1 => q
  | 1, 1 => q - 1
  | 1, 2 => 1
  | 2, 3 => q - 1
  | 3, 2 => 2
  | 3, 3 => q - 2
  | _, _ => 0

theorem valid_tail (v : Fin q) (l : List (Fin q)) (h : valid (v :: l)) : valid l := by
  unfold valid at *
  cases l with
  | nil => exact List.IsChain.nil
  | cons u l =>
    rw [reps_cons2] at h
    split_ifs at h
    · exact h.tail
    · simpa using h

theorem cls_le (l : List (Fin q)) : cls l ≤ 3 := by
  unfold cls
  split
  · omega
  · split
    · omega
    · split_ifs <;> omega

theorem card_two (u r : Fin q) (h : u ≠ r) : (univ.filter fun v : Fin q => v = u ∨ v = r).card = 2 := by
  rw [show (univ.filter fun v : Fin q => v = u ∨ v = r) = {u, r} by ext v; simp]
  rw [card_insert_of_notMem (by simp [h]), card_singleton]

theorem card_ne1 (u : Fin q) : (univ.filter fun v : Fin q => v ≠ u).card = q - 1 := by
  rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

theorem card_ne2 (u r : Fin q) (h : u ≠ r) : (univ.filter fun v : Fin q => v ≠ u ∧ v ≠ r).card = q - 2 := by
  have : (univ.filter fun v : Fin q => v ≠ u ∧ v ≠ r) = (univ.erase u).erase r := by ext v; simp [and_comm]
  rw [this, card_erase_of_mem (by simp [Ne.symm h]), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  omega

theorem valid_cons2 (v u : Fin q) (l : List (Fin q)) :
    valid (v :: u :: l) ↔ valid (u :: l) ∧ (v = u → ∀ r ∈ (reps (u :: l)).head?, v ≠ r) := by
  unfold valid
  rw [reps_cons2]
  by_cases h : v = u
  · simp only [h, if_true, List.singleton_append, true_implies]
    cases hr : reps (u :: l) with
    | nil => simp
    | cons r R => simp [List.isChain_cons_cons, and_comm]
  · simp [h]

theorem cls_cons (u : Fin q) (l : List (Fin q)) :
    cls (u :: l) = match reps (u :: l) with
      | [] => 1
      | r :: _ => if u = r then 2 else 3 := rfl

theorem cls_cons2 (v u : Fin q) (l : List (Fin q)) :
    cls (v :: u :: l) = if v = u then 2 else (match reps (u :: l) with
      | [] => 1
      | r :: _ => if v = r then 2 else 3) := by
  rw [cls_cons, reps_cons2]
  by_cases h : v = u
  · simp [h]
  · simp only [h, if_false, List.nil_append]

theorem ext_count (l : List (Fin q)) (c' : ℕ) :
    (univ.filter fun v : Fin q => valid (v :: l) ∧ cls (v :: l) = c').card =
      if valid l then w q (cls l) c' else 0 := by
  cases l with
  | nil =>
    have hv : ∀ v : Fin q, (valid [v] ∧ cls [v] = c') ↔ c' = 1 := by
      intro v
      have h1 : valid [v] := List.IsChain.nil
      have h2 : cls [v] = 1 := rfl
      rw [h2]; exact ⟨fun h => h.2.symm, fun h => ⟨h1, h.symm⟩⟩
    have h0 : valid ([] : List (Fin q)) := List.IsChain.nil
    simp only [hv, if_pos h0, show cls ([] : List (Fin q)) = 0 from rfl]
    rcases Nat.lt_or_ge c' 4 with hc | hc
    · interval_cases c' <;> simp [w]
    · rw [filter_false_of_mem (fun v _ => by omega), card_empty]
      unfold w; split <;> first | rfl | omega
  | cons u l =>
    by_cases hl : valid (u :: l)
    · rw [if_pos hl]
      simp only [valid_cons2, hl, true_and, cls_cons2]
      cases hr : reps (u :: l) with
      | nil =>
        have hc : cls (u :: l) = 1 := by rw [cls_cons, hr]
        rw [hc]
        simp only [List.head?_nil, Option.mem_def, reduceCtorEq, false_implies, implies_true, true_and]
        rcases Nat.lt_or_ge c' 4 with hc' | hc'
        · interval_cases c'
          · rw [filter_false_of_mem (fun v _ => by split_ifs <;> simp)]; rfl
          · rw [show (univ.filter fun v : Fin q => (if v = u then 2 else 1) = 1) = univ.filter fun v => v ≠ u by
              ext v; simp only [mem_filter, mem_univ, true_and]; split_ifs <;> simp_all]
            rw [card_ne1]; rfl
          · rw [show (univ.filter fun v : Fin q => (if v = u then 2 else 1) = 2) = {u} by
              ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]; split_ifs <;> simp_all]
            rfl
          · rw [filter_false_of_mem (fun v _ => by split_ifs <;> simp)]; rfl
        · rw [filter_false_of_mem (fun v _ => by split_ifs <;> omega), card_empty]
          unfold w; split <;> first | rfl | omega
      | cons r R =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
        by_cases hur : u = r
        · subst hur
          have hc : cls (u :: l) = 2 := by rw [cls_cons, hr]; simp
          rw [hc]
          have e : ∀ v : Fin q, ((v = u → v ≠ u) ∧ (if v = u then 2 else if v = u then 2 else 3) = c') ↔
              (v ≠ u ∧ c' = 3) := by
            intro v; by_cases hv : v = u <;> simp [hv, eq_comm]
          simp only [e]
          rcases Nat.lt_or_ge c' 4 with hc' | hc'
          · interval_cases c' <;> simp [w, card_ne1]
          · rw [filter_false_of_mem (fun v _ h => by omega), card_empty]
            unfold w; split <;> first | rfl | omega
        · have hc : cls (u :: l) = 3 := by rw [cls_cons, hr]; simp [hur]
          rw [hc]
          have e : ∀ v : Fin q, ((v = u → v ≠ r) ∧ (if v = u then 2 else if v = r then 2 else 3) = c') ↔
              ((v = u ∨ v = r) ∧ c' = 2) ∨ ((v ≠ u ∧ v ≠ r) ∧ c' = 3) := by
            intro v
            by_cases hv : v = u
            · subst hv; simp [hur]; omega
            · by_cases hv' : v = r <;> simp [hv, hv'] <;> omega
          simp only [e]
          rcases Nat.lt_or_ge c' 4 with hc' | hc'
          · interval_cases c'
            · rw [filter_false_of_mem (fun v _ h => by omega)]; rfl
            · rw [filter_false_of_mem (fun v _ h => by omega)]; rfl
            · simp only [and_true, show ¬ (2 = 3) by omega, and_false, or_false]
              rw [card_two u r hur]; rfl
            · simp only [and_true, show ¬ (3 = 2) by omega, and_false, false_or]
              rw [card_ne2 u r hur]; rfl
          · rw [filter_false_of_mem (fun v _ h => by omega), card_empty]
            unfold w; split <;> first | rfl | omega
    · rw [if_neg hl, card_eq_zero, filter_eq_empty_iff]
      intro v _ h
      exact hl (valid_tail v _ h.1)


/-- the lists of length n -/
def LL (q : ℕ) : ℕ → Finset (List (Fin q))
  | 0 => {[]}
  | n + 1 => (LL q n ×ˢ univ).image fun p => p.2 :: p.1

theorem mem_LL (n : ℕ) : ∀ l : List (Fin q), l ∈ LL q n ↔ l.length = n := by
  induction n with
  | zero => intro l; simp [LL, List.length_eq_zero_iff]
  | succ n ih =>
    intro l
    simp only [LL, mem_image, mem_product, mem_univ, and_true, Prod.exists, ih]
    constructor
    · rintro ⟨l', v, h1, rfl⟩; simp [h1]
    · intro h
      cases l with
      | nil => simp at h
      | cons v l' => exact ⟨l', v, by simpa using h, rfl⟩

def cnt (q n c : ℕ) : ℕ := ((LL q n).filter fun l => valid l ∧ cls l = c).card

theorem sum_by_cls (n : ℕ) (f : List (Fin q) → ℕ) (g : ℕ → ℕ) (hf : ∀ l, f l = if valid l then g (cls l) else 0) :
    ∑ l ∈ LL q n, f l = ∑ c ∈ range 4, g c * cnt q n c := by
  rw [← sum_fiberwise_of_maps_to (g := cls) (t := range 4) (fun l _ => by simp only [mem_range]; have := cls_le l; omega)]
  refine sum_congr rfl fun c _ => ?_
  rw [cnt, card_eq_sum_ones, mul_sum, mul_one, sum_filter, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  rw [hf]
  by_cases h1 : cls l = c <;> by_cases h2 : valid l <;> simp [h1, h2]

theorem cnt_succ (n c' : ℕ) : cnt q (n + 1) c' = ∑ c ∈ range 4, w q c c' * cnt q n c := by
  have h1 : cnt q (n + 1) c' = ∑ l ∈ LL q n, (univ.filter fun v : Fin q => valid (v :: l) ∧ cls (v :: l) = c').card := by
    unfold cnt
    rw [LL, filter_image, card_image_of_injective _ (fun p p' h => by
      simp only [List.cons.injEq] at h; exact Prod.ext h.2 h.1), card_filter, sum_product]
    refine sum_congr rfl fun l _ => ?_
    rw [card_filter]
  rw [h1]
  exact sum_by_cls n _ _ (fun l => ext_count l c')

theorem T_eq (n k : ℕ) : T n k = ∑ c ∈ range 4, cnt (k + 1) n c := by
  have h : T n k = ((LL (k + 1) n).filter fun l => valid l).card := by
    unfold T
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun l => by
      rw [Finset.mem_filter, mem_LL]; rfl)
  rw [h, card_eq_sum_ones, sum_filter]
  rw [sum_by_cls n _ (fun _ => 1) (fun l => rfl)]
  simp


theorem rE (k n : ℕ) : cnt (k + 1) (n + 1) 0 = 0 := by
  rw [cnt_succ]; simp [Finset.sum_range_succ, w]

theorem rB (k n : ℕ) : (cnt (k + 1) (n + 1) 1 : ℤ) = (k + 1) * cnt (k + 1) n 0 + k * cnt (k + 1) n 1 := by
  rw [cnt_succ]; simp [Finset.sum_range_succ, w]

theorem rC (k n : ℕ) : (cnt (k + 1) (n + 1) 2 : ℤ) = cnt (k + 1) n 1 + 2 * cnt (k + 1) n 3 := by
  rw [cnt_succ]; simp [Finset.sum_range_succ, w]

theorem rD (k n : ℕ) (hk : 1 ≤ k) :
    (cnt (k + 1) (n + 1) 3 : ℤ) = k * cnt (k + 1) n 2 + (k - 1) * cnt (k + 1) n 3 := by
  have h : cnt (k + 1) (n + 1) 3 = k * cnt (k + 1) n 2 + (k + 1 - 2) * cnt (k + 1) n 3 := by
    rw [cnt_succ]; simp [Finset.sum_range_succ, w]
  rw [h, show k + 1 - 2 = k - 1 by omega]
  push_cast [Nat.cast_sub hk]
  ring

theorem gen_rec (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    (T (j + 4) k : ℤ) = (2 * k - 1) * T (j + 3) k - k * (k - 3) * T (j + 2) k - 2 * k ^ 2 * T (j + 1) k := by
  simp only [T_eq, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  push_cast
  have e1 := rE k j; have e2 := rE k (j + 1); have e3 := rE k (j + 2); have e4 := rE k (j + 3)
  have b2 := rB k (j + 1); have b3 := rB k (j + 2); have b4 := rB k (j + 3)
  have c2 := rC k (j + 1); have c3 := rC k (j + 2); have c4 := rC k (j + 3)
  have d2 := rD k (j + 1) hk; have d3 := rD k (j + 2) hk; have d4 := rD k (j + 3) hk
  rw [e1] at b2; rw [e2] at b3; rw [e3] at b4
  rw [e1, e2, e3, e4, b4, c4, d4, b3, c3, d3, b2, c2, d2]
  push_cast
  ring

end OMA.Helpers_a269467

open OMA.Helpers_a269467 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269467.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 4 := ⟨n - 4, by omega⟩
  simp only [show j + 4 - 1 = j + 3 by omega, show j + 4 - 2 = j + 2 by omega, show j + 4 - 3 = j + 1 by omega]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := gen_rec 1 (by norm_num) j
    push_cast at this
    linear_combination this
  · have := gen_rec 2 (by norm_num) j
    push_cast at this
    linear_combination this
  · have := gen_rec 3 (by norm_num) j
    push_cast at this
    linear_combination this
  · have := gen_rec 4 (by norm_num) j
    push_cast at this
    linear_combination this
  · have := gen_rec 5 (by norm_num) j
    push_cast at this
    linear_combination this
  · have := gen_rec 6 (by norm_num) j
    push_cast at this
    linear_combination this
  · have := gen_rec 7 (by norm_num) j
    push_cast at this
    linear_combination this

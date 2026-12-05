import OMAStatements.S_mo_242940
import Mathlib
open Finset

/-!
MathOverflow 242940. The coefficient of `X ^ n` in the generating polynomial is the number of
allowed subsets of weight `n`. For `m ≤ base` the only subset is the empty one. For `base ≤ m`
the allowed subsets of `{base + 1, ..., m + 1}` split by whether they contain `m + 1`: those
that do not are the allowed subsets `S` of `{base + 1, ..., m}` with `weight S ≤ cutoff (m + 1)`
(the new condition at the omitted index `m + 1`), and those that do are the sets
`insert (m + 1) S'` with `S'` allowed, whose weight is `weight S' + (m + 1)`. This is the
recurrence defining `count`.
-/

namespace OMA.MO242940

open OMA.S_mo_242940 Finset

lemma mem_allowed (base m : ℕ) (S : Finset ℕ) :
    S ∈ allowedSubsets base m ↔ S ⊆ Finset.Icc (base + 1) m ∧ Allowed base m S := by
  classical
  unfold allowedSubsets
  simp only [mem_filter, mem_powerset]

lemma weight_empty : weight ∅ = 0 := by simp [weight]

lemma allowed_small (base m : ℕ) (h : m ≤ base) : allowedSubsets base m = {∅} := by
  ext S
  rw [mem_allowed, mem_singleton]
  have he : Finset.Icc (base + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
  rw [he, subset_empty]
  constructor
  · exact fun h => h.1
  · rintro rfl
    refine ⟨rfl, ?_⟩
    intro i hi
    rw [he] at hi
    simp at hi

lemma cnt_small (base m n : ℕ) (h : m ≤ base) :
    ((allowedSubsets base m).filter (fun S => weight S = n)).card = if n = 0 then 1 else 0 := by
  classical
  rw [allowed_small base m h]
  by_cases hn : n = 0
  · subst hn
    rw [filter_singleton, if_pos weight_empty, card_singleton, if_pos rfl]
  · rw [if_neg hn, card_eq_zero, filter_eq_empty_iff]
    intro S hS
    rw [mem_singleton] at hS
    subst hS
    rw [weight_empty]
    exact fun h => hn h.symm

lemma count_small (base : ℕ) : ∀ m n : ℕ, m ≤ base → count base m n = if n = 0 then 1 else 0 := by
  intro m
  induction m with
  | zero =>
    intro n _
    rfl
  | succ m ih =>
    intro n h
    have hnot : ¬ base ≤ m := by omega
    have hdef : count base (m + 1) n =
        if base ≤ m then
          (if n ≤ cutoff (m + 1) then count base m n else 0) +
            (if m + 1 ≤ n then count base m (n - (m + 1)) else 0)
        else count base m n := rfl
    rw [hdef, if_neg hnot]
    exact ih n (by omega)

lemma weight_filter_le (S : Finset ℕ) (m : ℕ) (hS : ∀ x ∈ S, x ≤ m) :
    weight (S.filter (fun j => j ≤ m)) = weight S := by
  rw [filter_true_of_mem hS]

lemma allowed_succ_notMem (base m : ℕ) (hbm : base ≤ m) (S : Finset ℕ)
    (hS : S ⊆ Finset.Icc (base + 1) m) :
    Allowed base (m + 1) S ↔ Allowed base m S ∧ weight S ≤ cutoff (m + 1) := by
  have hle : ∀ x ∈ S, x ≤ m := fun x hx => (mem_Icc.mp (hS hx)).2
  have hle' : ∀ x ∈ S, x ≤ m + 1 := fun x hx => by have := hle x hx; omega
  have hnot : m + 1 ∉ S := fun h => by have := hle _ h; omega
  constructor
  · intro h
    constructor
    · intro i hi hiS
      have hi' := mem_Icc.mp hi
      exact h i (mem_Icc.mpr ⟨hi'.1, by omega⟩) hiS
    · have h1 := h (m + 1) (mem_Icc.mpr ⟨by omega, le_refl _⟩) hnot
      rwa [weight_filter_le S (m + 1) hle'] at h1
  · rintro ⟨h1, h2⟩ i hi hiS
    have hi' := mem_Icc.mp hi
    rcases Nat.lt_or_ge i (m + 1) with hlt | hge
    · exact h1 i (mem_Icc.mpr ⟨hi'.1, by omega⟩) hiS
    · have hi'' : i = m + 1 := by omega
      subst hi''
      rw [weight_filter_le S (m + 1) hle']
      exact h2

lemma allowed_succ_insert (base m : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.Icc (base + 1) m) :
    Allowed base (m + 1) (insert (m + 1) S) ↔ Allowed base m S := by
  have hfil : ∀ i, i ≤ m →
      (insert (m + 1) S).filter (fun j => j ≤ i) = S.filter (fun j => j ≤ i) := by
    intro i hi
    rw [filter_insert, if_neg (by omega)]
  constructor
  · intro h i hi hiS
    have hi' := mem_Icc.mp hi
    have h1 := h i (mem_Icc.mpr ⟨hi'.1, by omega⟩)
      (by rw [mem_insert, not_or]; exact ⟨by omega, hiS⟩)
    rwa [hfil i hi'.2] at h1
  · intro h i hi hiS
    have hi' := mem_Icc.mp hi
    rw [mem_insert, not_or] at hiS
    have him : i ≤ m := by omega
    rw [hfil i him]
    exact h i (mem_Icc.mpr ⟨hi'.1, him⟩) hiS.2

lemma cnt_succ (base m n : ℕ) (hbm : base ≤ m) :
    ((allowedSubsets base (m + 1)).filter (fun S => weight S = n)).card =
      (if n ≤ cutoff (m + 1) then
          ((allowedSubsets base m).filter (fun S => weight S = n)).card else 0) +
      (if m + 1 ≤ n then
          ((allowedSubsets base m).filter (fun S => weight S = n - (m + 1))).card else 0) := by
  classical
  rw [← card_filter_add_card_filter_not (fun S : Finset ℕ => m + 1 ∉ S)]
  congr 1
  · by_cases hn : n ≤ cutoff (m + 1)
    · rw [if_pos hn]
      congr 1
      ext S
      simp only [mem_filter, mem_allowed]
      constructor
      · rintro ⟨⟨⟨hsub, hall⟩, hw⟩, hnot⟩
        have hsub' : S ⊆ Finset.Icc (base + 1) m := by
          intro x hx
          have hx' := mem_Icc.mp (hsub hx)
          have hne : x ≠ m + 1 := fun h => hnot (h ▸ hx)
          exact mem_Icc.mpr ⟨hx'.1, by omega⟩
        exact ⟨⟨hsub', ((allowed_succ_notMem base m hbm S hsub').mp hall).1⟩, hw⟩
      · rintro ⟨⟨hsub, hall⟩, hw⟩
        have hsub' : S ⊆ Finset.Icc (base + 1) (m + 1) := by
          intro x hx
          have hx' := mem_Icc.mp (hsub hx)
          exact mem_Icc.mpr ⟨hx'.1, by omega⟩
        have hnot : m + 1 ∉ S := fun h => by
          have := (mem_Icc.mp (hsub h)).2
          omega
        exact ⟨⟨⟨hsub', (allowed_succ_notMem base m hbm S hsub).mpr ⟨hall, by omega⟩⟩, hw⟩, hnot⟩
    · rw [if_neg hn, card_eq_zero, filter_eq_empty_iff]
      intro S hS hnot
      rw [mem_filter, mem_allowed] at hS
      obtain ⟨⟨hsub, hall⟩, hw⟩ := hS
      have hsub' : S ⊆ Finset.Icc (base + 1) m := by
        intro x hx
        have hx' := mem_Icc.mp (hsub hx)
        have hne : x ≠ m + 1 := fun h => hnot (h ▸ hx)
        exact mem_Icc.mpr ⟨hx'.1, by omega⟩
      have := ((allowed_succ_notMem base m hbm S hsub').mp hall).2
      omega
  · by_cases hmn : m + 1 ≤ n
    · rw [if_pos hmn]
      apply card_bij (fun S _ => S.erase (m + 1))
      · intro S hS
        simp only [mem_filter, mem_allowed, not_not] at hS
        obtain ⟨⟨⟨hsub, hall⟩, hw⟩, hmem⟩ := hS
        have hsub' : S.erase (m + 1) ⊆ Finset.Icc (base + 1) m := by
          intro x hx
          have hx1 := mem_erase.mp hx
          have hx' := mem_Icc.mp (hsub hx1.2)
          exact mem_Icc.mpr ⟨hx'.1, by have := hx1.1; omega⟩
        have hins : insert (m + 1) (S.erase (m + 1)) = S := insert_erase hmem
        have hall' : Allowed base m (S.erase (m + 1)) := by
          rw [← allowed_succ_insert base m _ hsub', hins]
          exact hall
        have hsum : weight (S.erase (m + 1)) + (m + 1) = weight S := by
          unfold weight
          exact sum_erase_add S (fun j => j) hmem
        simp only [mem_filter, mem_allowed]
        exact ⟨⟨hsub', hall'⟩, by omega⟩
      · intro S₁ h₁ S₂ h₂ heq
        simp only [mem_filter, not_not] at h₁ h₂
        rw [← insert_erase h₁.2, ← insert_erase h₂.2, heq]
      · intro S' hS'
        simp only [mem_filter, mem_allowed] at hS'
        obtain ⟨⟨hsub, hall⟩, hw⟩ := hS'
        have hnot : m + 1 ∉ S' := fun h => by
          have := (mem_Icc.mp (hsub h)).2
          omega
        refine ⟨insert (m + 1) S', ?_, erase_insert hnot⟩
        simp only [mem_filter, mem_allowed, not_not]
        refine ⟨⟨⟨?_, (allowed_succ_insert base m S' hsub).mpr hall⟩, ?_⟩,
          mem_insert_self _ _⟩
        · intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact mem_Icc.mpr ⟨by omega, le_refl _⟩
          · have hx' := mem_Icc.mp (hsub hx)
            exact mem_Icc.mpr ⟨hx'.1, by omega⟩
        · have hsum : weight (insert (m + 1) S') = (m + 1) + weight S' := by
            unfold weight
            exact sum_insert hnot
          omega
    · rw [if_neg hmn, card_eq_zero, filter_eq_empty_iff]
      intro S hS hmem
      rw [not_not] at hmem
      rw [mem_filter] at hS
      have hle : m + 1 ≤ weight S := by
        unfold weight
        exact single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hmem
      omega

theorem cnt_eq (base : ℕ) : ∀ m n : ℕ,
    ((allowedSubsets base m).filter (fun S => weight S = n)).card = count base m n := by
  intro m
  induction m with
  | zero =>
    intro n
    rw [cnt_small base 0 n (Nat.zero_le _)]
    rfl
  | succ m ih =>
    intro n
    by_cases hbm : base ≤ m
    · rw [cnt_succ base m n hbm, ih n, ih (n - (m + 1))]
      have hdef : count base (m + 1) n =
          if base ≤ m then
            (if n ≤ cutoff (m + 1) then count base m n else 0) +
              (if m + 1 ≤ n then count base m (n - (m + 1)) else 0)
          else count base m n := rfl
      rw [hdef, if_pos hbm]
    · rw [cnt_small base (m + 1) n (by omega), count_small base (m + 1) n (by omega)]

end OMA.MO242940

open OMA.S_mo_242940 OMA.MO242940 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_242940.main := by
  classical
  intro base m n
  rw [← cnt_eq base m n]
  unfold generating
  rw [Polynomial.finsetSum_coeff, card_filter]
  apply sum_congr rfl
  intro S _
  rw [Polynomial.coeff_X_pow]
  by_cases h : weight S = n
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun h' => h h'.symm), if_neg h]

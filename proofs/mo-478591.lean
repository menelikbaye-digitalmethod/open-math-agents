import OMAStatements.S_mo_478591
import Mathlib

open OMA.S_mo_478591

namespace OMA.P_mo_478591

abbrev G := ZMod 4 × ℤ

def gens : Finset G := {(1, 0), (-1, 0), (0, 1), (0, -1)}

def hor (x : ZMod 4) : ℕ := if x = 0 then 0 else if x = 2 then 2 else 1

def len (x : G) : ℕ := hor x.1 + x.2.natAbs

def d (x y : G) : ℕ := len (-x + y)

lemma gens_neg (x : G) (hx : x ∈ gens) : -x ∈ gens := by
  simp only [gens, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> decide

lemma hor_add : ∀ a b : ZMod 4, hor (a + b) ≤ hor a + hor b := by decide

lemma len_add (x y : G) : len (x + y) ≤ len x + len y := by
  have h₁ := hor_add x.1 y.1
  have h₂ := Int.natAbs_add_le x.2 y.2
  change hor (x.1 + y.1) + (x.2 + y.2).natAbs ≤ _
  unfold len
  omega

lemma min_len (w : List G) (hw : UsesGenerators gens w) : len w.sum ≤ w.length := by
  induction w with
  | nil => decide
  | cons a w ih =>
    have ha : len a ≤ 1 := by
      have hm := hw a List.mem_cons_self
      simp only [gens, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> decide
    have ht := ih (fun x hx => hw x (List.mem_cons_of_mem a hx))
    have hadd := len_add a w.sum
    simp only [List.sum_cons, List.length_cons]
    omega

lemma word_hor (x : ZMod 4) :
    ∃ w : List G, UsesGenerators gens w ∧ w.sum = (x, 0) ∧ w.length = hor x := by
  have h : ∀ t : ZMod 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
  rcases h x with rfl | rfl | rfl | rfl
  · exact ⟨[], by simp [UsesGenerators], by decide, by decide⟩
  · exact ⟨[(1, 0)], by simp [UsesGenerators, gens], by decide, by decide⟩
  · exact ⟨[(1, 0), (1, 0)], by simp [UsesGenerators, gens], by decide, by decide⟩
  · exact ⟨[(-1, 0)], by simp [UsesGenerators, gens], by decide, by decide⟩

lemma word_vert (y : ℤ) :
    ∃ w : List G, UsesGenerators gens w ∧ w.sum = (0, y) ∧ w.length = y.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg y
  · refine ⟨List.replicate n (0, 1), ?_, ?_, by simp⟩
    · intro x hx
      rw [List.eq_of_mem_replicate hx]
      decide
    · simp [List.sum_replicate, Prod.smul_mk]
  · refine ⟨List.replicate n (0, -1), ?_, ?_, by simp⟩
    · intro x hx
      rw [List.eq_of_mem_replicate hx]
      decide
    · simp [List.sum_replicate, Prod.smul_mk]

lemma word_metric : IsWordMetric gens d := by
  intro x y
  let z := -x + y
  constructor
  · obtain ⟨w, hw, hsum, hlen⟩ := word_hor z.1
    obtain ⟨v, hv, hsum', hlen'⟩ := word_vert z.2
    refine ⟨w ++ v, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact hw a ha
      · exact hv a ha
    · rw [List.sum_append, hsum, hsum']
      change (z.1 + 0, 0 + z.2) = z
      simp
    · change (w ++ v).length = len z
      rw [List.length_append, hlen, hlen', len]
  · intro w hw hsum
    rw [d, ← hsum]
    exact min_len w hw

lemma d_eq (x y : G) : d x y = hor (y.1 - x.1) + (y.2 - x.2).natAbs := by
  simp [d, len, sub_eq_add_neg, add_comm]

lemma hor_le : ∀ a : ZMod 4, hor a ≤ 2 := by decide

lemma large_sets (T : Finset G) (D : ℕ) (hD : 3 < D)
    (hdiam : ∀ x ∈ T, ∀ y ∈ T, d x y ≤ D)
    (hattain : ∃ x ∈ T, ∃ y ∈ T, d x y = D) :
    ∃ g : G, (∀ s ∈ T, d g s ≤ D - 1) ∧ ∃ s₀ ∈ T, d g s₀ ≤ 1 := by
  obtain ⟨s₀, hs₀, hmin⟩ := T.exists_min_image Prod.snd (by
    obtain ⟨x, hx, _⟩ := hattain
    exact ⟨x, hx⟩)
  let g : G := (s₀.1, s₀.2 + 1)
  refine ⟨g, ?_, s₀, hs₀, ?_⟩
  · intro s hs
    have hmin' : s₀.2 ≤ s.2 := hmin s hs
    have hbound := hdiam s₀ hs₀ s hs
    rw [d_eq] at hbound
    rw [d_eq]
    change hor (s.1 - s₀.1) + (s.2 - (s₀.2 + 1)).natAbs ≤ D - 1
    by_cases h : s.2 = s₀.2
    · rw [h, show s₀.2 - (s₀.2 + 1) = -1 by omega]
      have hhor := hor_le (s.1 - s₀.1)
      norm_num
      omega
    · have h₁ := Int.natAbs_of_nonneg (show 0 ≤ s.2 - (s₀.2 + 1) by omega)
      have h₂ := Int.natAbs_of_nonneg (show 0 ≤ s.2 - s₀.2 by omega)
      omega
  · rw [d_eq]
    change hor (s₀.1 - s₀.1) + (s₀.2 - (s₀.2 + 1)).natAbs ≤ 1
    rw [sub_self, show s₀.2 - (s₀.2 + 1) = -1 by omega]
    decide

lemma balls_pair : ∀ a b : ZMod 4, ∃ x : ZMod 4, hor (a - x) ≤ 1 ∧ hor (b - x) ≤ 1 := by
  decide

lemma not_common (x : G) : ∃ i : ZMod 4, ¬ d x (i, 0) ≤ 1 := by
  refine ⟨x.1 + 2, ?_⟩
  rw [d_eq]
  change ¬ hor (x.1 + 2 - x.1) + (0 - x.2).natAbs ≤ 1
  rw [show x.1 + 2 - x.1 = 2 by abel, show hor 2 = 2 by decide]
  omega

end OMA.P_mo_478591

open OMA.P_mo_478591

theorem OMA.solution : type_of% @OMA.S_mo_478591.main := by
  refine ⟨G, inferInstance, gens, d, gens_neg, word_metric, ⟨3, large_sets⟩, 4,
    fun i => (i, 0), fun _ => 1, ?_, ?_⟩
  · intro i j
    obtain ⟨x, hx, hx'⟩ := balls_pair i j
    refine ⟨(x, 0), ?_, ?_⟩
    · simpa [d_eq] using hx
    · simpa [d_eq] using hx'
  · rintro ⟨x, hx⟩
    obtain ⟨i, hi⟩ := not_common x
    exact hi (hx i)

import OMAStatements.S_mo_390977
import Mathlib

/-! Proof. Generalize over the pool and the target: for every `weights`, `pool`, `n` there is a
finset of exactly the valid lists, of size `count weights pool n`. For `[]` the only candidate is
`[]`, valid iff `n = 0`. For `a :: as`, a valid list is `x :: xs` with `x ∈ pool`, `a ∣ x`,
`x ≤ n` and `xs` valid for `as`, `pool.erase x`, `n - x` (nodup-ness becomes `xs ⊆ pool.erase x`
and the sum condition becomes `sum xs = n - x`). So the finset is the disjoint union over such
`x` of the images under `cons x` of the inductive finsets, whose sizes add up to the recursion
defining `count`. -/

namespace OMA.P390977

open OMA.S_mo_390977

lemma valid_cons (a : ℕ) (as : List ℕ) (x : ℕ) (xs : List ℕ) (pool : Finset ℕ) (n : ℕ) :
    valid (a :: as) (x :: xs) pool n ↔
      (x ∈ pool ∧ a ∣ x ∧ x ≤ n) ∧ valid as xs (pool.erase x) (n - x) := by
  unfold valid
  simp only [List.forall₂_cons, List.nodup_cons, List.mem_cons, List.sum_cons, forall_eq_or_imp,
    Finset.mem_erase]
  constructor
  · rintro ⟨⟨hax, h2⟩, ⟨hxn, hnd⟩, ⟨hxp, hp⟩, hs⟩
    exact ⟨⟨hxp, hax, by omega⟩, h2, hnd, fun y hy => ⟨fun h => hxn (h ▸ hy), hp y hy⟩, by omega⟩
  · rintro ⟨⟨hxp, hax, hxn⟩, h2, hnd, hp, hs⟩
    exact ⟨⟨hax, h2⟩, ⟨fun hx => (hp x hx).1 rfl, hnd⟩, ⟨hxp, fun y hy => (hp y hy).2⟩, by omega⟩

theorem key : ∀ (weights : List ℕ) (pool : Finset ℕ) (n : ℕ), ∃ T : Finset (List ℕ),
    (∀ xs, xs ∈ T ↔ valid weights xs pool n) ∧ T.card = count weights pool n := by
  intro weights
  induction weights with
  | nil =>
    intro pool n
    refine ⟨if n = 0 then {[]} else ∅, ?_, ?_⟩
    · intro xs
      unfold valid
      constructor
      · intro h
        split_ifs at h with hn
        · rw [Finset.mem_singleton] at h
          subst h
          simp [hn]
        · simp at h
      · rintro ⟨h1, -, -, h4⟩
        rw [List.forall₂_nil_left_iff] at h1
        subst h1
        simp only [List.sum_nil] at h4
        simp [← h4]
    · simp only [count]
      split_ifs <;> simp
  | cons a as ih =>
    intro pool n
    choose T hT hc using ih
    refine ⟨(pool.filter (fun x => a ∣ x ∧ x ≤ n)).biUnion
      (fun x => (T (pool.erase x) (n - x)).image (List.cons x)), ?_, ?_⟩
    · intro xs
      rw [Finset.mem_biUnion]
      cases xs with
      | nil =>
        constructor
        · rintro ⟨y, -, hmem⟩
          rw [Finset.mem_image] at hmem
          obtain ⟨_, _, h⟩ := hmem
          exact absurd h (List.cons_ne_nil _ _)
        · rintro ⟨h, -⟩
          exact absurd (List.forall₂_nil_right_iff.mp h) (List.cons_ne_nil _ _)
      | cons x xs =>
        rw [valid_cons]
        constructor
        · rintro ⟨y, hy, hmem⟩
          rw [Finset.mem_image] at hmem
          obtain ⟨ys, hys, heq⟩ := hmem
          obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.mp heq
          rw [Finset.mem_filter] at hy
          exact ⟨⟨hy.1, hy.2.1, hy.2.2⟩, (hT _ _ _).mp hys⟩
        · rintro ⟨⟨hxp, hax, hxn⟩, hv⟩
          exact ⟨x, Finset.mem_filter.mpr ⟨hxp, hax, hxn⟩,
            Finset.mem_image.mpr ⟨xs, (hT _ _ _).mpr hv, rfl⟩⟩
    · rw [Finset.card_biUnion]
      · simp only [count]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.card_image_of_injective _ (List.cons_injective), hc]
      · intro x _ y _ hxy
        rw [Function.onFun, Finset.disjoint_left]
        intro l hl1 hl2
        rw [Finset.mem_image] at hl1 hl2
        obtain ⟨_, _, rfl⟩ := hl1
        obtain ⟨_, _, h⟩ := hl2
        exact hxy (List.cons_eq_cons.mp h).1.symm

end OMA.P390977

theorem OMA.solution : type_of% @OMA.S_mo_390977.main :=
  fun weights n => OMA.P390977.key weights (Finset.Icc 1 n) n

import OMAStatements.S_oeis_a239929
import Mathlib

open OMA.S_oeis_a239929

theorem a239_cons (r : ℕ → ℕ → Bool) (a b : ℕ) (m : List ℕ) (hab : r a b = true) :
    ((a :: b :: m).splitBy r).length = ((b :: m).splitBy r).length := by
  have hne : (b :: m).splitBy r ≠ [] := List.splitBy_ne_nil.2 (List.cons_ne_nil _ _)
  obtain ⟨g, gs, hg⟩ := List.exists_cons_of_ne_nil hne
  have hgne : g ≠ [] := List.ne_nil_of_mem_splitBy (m := g) (by rw [hg]; exact List.mem_cons_self)
  have hhead : g.head hgne = b := by
    have := List.head_head_splitBy r (l := b :: m) (List.cons_ne_nil _ _)
    simp only [hg, List.head_cons] at this
    exact this
  have key : (a :: b :: m).splitBy r = (a :: g) :: gs := by
    rw [List.splitBy_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := List.flatten_splitBy r (b :: m)
      rw [hg] at this
      simp only [List.flatten_cons, List.cons_append] at this ⊢
      rw [this]
    · have := List.nil_notMem_splitBy r (b :: m)
      rw [hg] at this
      simp only [List.mem_cons, not_or] at this ⊢
      exact ⟨fun h => List.cons_ne_nil _ _ h.symm, this.2⟩
    · intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have hc : g.IsChain fun x y => r x y = true :=
          List.isChain_of_mem_splitBy (l := b :: m) (by rw [hg]; exact List.mem_cons_self)
        obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hgne
        simp only [List.head_cons] at hhead
        subst hhead
        exact List.IsChain.cons_cons hab hc
      · exact List.isChain_of_mem_splitBy (l := b :: m) (by rw [hg]; exact List.mem_cons_of_mem _ hx)
    · have := List.isChain_getLast_head_splitBy r (b :: m)
      rw [hg] at this
      cases gs with
      | nil => exact List.isChain_singleton _
      | cons h hs =>
        rw [List.isChain_cons_cons] at this ⊢
        refine ⟨?_, this.2⟩
        obtain ⟨h1, h2, h3⟩ := this.1
        refine ⟨List.cons_ne_nil _ _, h2, ?_⟩
        rw [List.getLast_cons hgne]
        exact h3
  rw [key, hg]
  rfl

theorem a239_len (r : ℕ → ℕ → Bool) : ∀ (l : List ℕ) (a : ℕ),
    ((a :: l).splitBy r).length = 1 + ((a :: l).zip l).countP (fun p => !r p.1 p.2) := by
  intro l
  induction l with
  | nil => intro a; simp [List.splitBy, List.splitBy.loop]
  | cons b m ih =>
    intro a
    rw [List.zip_cons_cons, List.countP_cons]
    by_cases hab : r a b = true
    · rw [a239_cons r a b m hab, ih b]
      simp [hab]
    · rw [show a :: b :: m = [a] ++ b :: m from rfl, List.splitBy_append_cons]
      · rw [List.length_append, ih b]
        simp [hab, List.splitBy, List.splitBy.loop]
        omega
      · simpa using hab

theorem a239_K (D : Finset ℕ) (hD : ∀ y ∈ D, y % 2 = 0 → y / 2 ∈ D) : ∀ (l : List ℕ) (a : ℕ),
    (a :: l).Pairwise (· < ·) → a ∈ D → (∀ y ∈ l, y ∈ D) →
    (∀ y ∈ l, ∀ j ∈ D, j < y → j ≤ a ∨ j ∈ l) →
    ((a :: l).zip l).countP (fun p => !(decide (p.2 ≤ 2 * p.1))) =
      l.countP (fun d => decide (Odd d ∧ ∀ j ∈ D, j < d → 2 * j ≤ d)) := by
  intro l
  induction l with
  | nil => intro a _ _ _ _; simp
  | cons b m ih =>
    intro a hs ha hl hinv
    rw [List.zip_cons_cons, List.countP_cons, List.countP_cons]
    have hs' : (b :: m).Pairwise (· < ·) := hs.of_cons
    have hab : a < b := List.rel_of_pairwise_cons hs List.mem_cons_self
    have hbm : ∀ y ∈ m, b < y := fun y hy => List.rel_of_pairwise_cons hs' hy
    have hb : b ∈ D := hl b List.mem_cons_self
    rw [ih b hs' hb (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
    · congr 1
      have hlow : ∀ j ∈ D, j < b → j ≤ a := by
        intro j hj hjb
        rcases hinv b List.mem_cons_self j hj hjb with h | h
        · exact h
        · rw [List.mem_cons] at h
          rcases h with rfl | h
          · omega
          · have := hbm j h; omega
      by_cases hbr : b ≤ 2 * a
      · have : ¬ (Odd b ∧ ∀ j ∈ D, j < b → 2 * j ≤ b) := by
          rintro ⟨hodd, hall⟩
          have := hall a ha hab
          rw [Nat.odd_iff] at hodd
          omega
        rw [if_neg (by simpa using hbr), if_neg (by simpa using this)]
      · have : Odd b ∧ ∀ j ∈ D, j < b → 2 * j ≤ b := by
          refine ⟨?_, ?_⟩
          · rw [Nat.odd_iff]
            by_contra hev
            have h2 := hlow (b / 2) (hD b hb (by omega)) (by omega)
            omega
          · intro j hj hjb
            have := hlow j hj hjb
            omega
        rw [if_pos (by simpa using hbr), if_pos (decide_eq_true this)]
    · intro y hy j hj hjy
      rcases hinv y (List.mem_cons_of_mem _ hy) j hj hjy with h | h
      · left; omega
      · rw [List.mem_cons] at h
        rcases h with rfl | h
        · left; rfl
        · right; exact h

theorem a239_eq (k : ℕ) (hk : 1 ≤ k) : sigmaParts k = blockCount k := by
  unfold sigmaParts blockCount
  have hp : (k.divisors.sort).Pairwise (· < ·) :=
    ((Finset.pairwise_sort k.divisors (· ≤ ·)).and (Finset.sort_nodup k.divisors (· ≤ ·))).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have h1 : 1 ∈ k.divisors.sort := (Finset.mem_sort (· ≤ ·)).2 (Nat.one_mem_divisors.2 (by omega))
  obtain ⟨x, l, hxl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem h1)
  rw [hxl] at hp h1 ⊢
  have hmem : ∀ y, y ∈ x :: l ↔ y ∈ k.divisors := by
    intro y; rw [← hxl]; exact Finset.mem_sort (· ≤ ·)
  have hx1 : x = 1 := by
    rw [List.mem_cons] at h1
    rcases h1 with h | h
    · exact h.symm
    · have := List.rel_of_pairwise_cons hp h
      have hx := (hmem x).1 List.mem_cons_self
      have := Nat.pos_of_mem_divisors hx
      omega
  subst hx1
  rw [a239_len, List.countP_cons]
  rw [a239_K k.divisors ?_ l 1 hp ((hmem 1).1 List.mem_cons_self)
    (fun y hy => (hmem y).1 (List.mem_cons_of_mem _ hy)) ?_]
  · rw [if_pos (decide_eq_true ⟨odd_one, fun j _ hj => by omega⟩)]
    omega
  · intro y hy hev
    rw [Nat.mem_divisors] at hy ⊢
    refine ⟨?_, hy.2⟩
    exact (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hev)).trans hy.1
  · intro y hy j hj hjy
    have := (hmem j).2 hj
    rw [List.mem_cons] at this
    rcases this with h | h
    · left; omega
    · right; exact h

theorem OMA.solution : type_of% @OMA.S_oeis_a239929.main := by
  intro k hk
  rw [a239_eq k hk]

import OMAStatements.S_mo_489362
import Mathlib
open OMA.S_mo_489362
theorem OMA.solution : type_of% @OMA.S_mo_489362.main := by
  classical
  constructor
  · intro c q
    constructor
    · rintro ⟨x,h⟩
      unfold indicator at h
      split at h
      next hm =>
        obtain ⟨a, ha⟩ := hm
        refine Or.inr ⟨by exact_mod_cast h,a,?_⟩
        intro i j
        exact_mod_cast (ha i).1.trans (ha j).2
      next => exact Or.inl (by exact_mod_cast h)
    · rintro (hq | ⟨hq,a,ha⟩)
      · refine ⟨0,?_⟩
        have hh : (q : ℝ) < 0 := by exact_mod_cast hq
        unfold indicator
        split <;> linarith
      · let L : ℕ → ℝ := fun i => (c (seg a i)).1
        let U : ℕ → ℝ := fun i => (c (seg a i)).2
        have h : ∀ i j, L i ≤ U j := fun i j => by dsimp [L,U]; exact_mod_cast ha i j
        have hb : BddAbove (Set.range L) := ⟨U 0, by rintro _ ⟨i,rfl⟩; exact h i 0⟩
        have hm : member c (sSup (Set.range L)) := by
          refine ⟨a, fun n => ⟨le_csSup hb (Set.mem_range_self n), csSup_le (Set.range_nonempty L) ?_⟩⟩
          rintro _ ⟨i,rfl⟩
          exact h i n
        refine ⟨sSup (Set.range L),?_⟩
        rw [indicator, if_pos hm]
        exact_mod_cast hq
  · let F : Bool → ℚ × ℚ := fun b => if b then (0,1) else (1,0)
    refine ⟨F, fun T => ?_⟩
    constructor
    · rintro ⟨a,ha⟩
      have hm : member (fun s => F (T s)) 0 := ⟨a, fun n => by simp [ha n,F]⟩
      exact ⟨0, by simp [indicator,hm]⟩
    · rintro ⟨x,hx⟩
      unfold indicator at hx
      split at hx
      next hm =>
        obtain ⟨a,ha⟩ := hm
        refine ⟨a,fun n => ?_⟩
        cases he : T (seg a n) with
        | true => rfl
        | false =>
          have hh := ha n
          simp [F,he] at hh
          linarith [hh.1,hh.2]
      next => linarith

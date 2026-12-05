import OMAStatements.S_mo_504685
import Mathlib
open OMA.S_mo_504685
variable {n : Nat}
private theorem bits : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
private theorem cm (b : ZMod 2) (x : Fin n → ZMod 2) (m : Mon (n+1)) :
    ((cutM b m).map (valM x)).getD 0 = valM (Fin.cons b x) m := by
  induction m with
  | nil => rfl
  | cons i t ih =>
    induction i using Fin.cases with
    | zero =>
      rcases bits b with rfl | rfl
      · simp [cutM,valM]
      · simpa [cutM,valM] using ih
    | succ j =>
      cases he : cutM b t with
      | none =>
        simp only [he, Option.map_none, Option.getD_none, valM] at ih
        simp only [cutM, Fin.cases_succ, he, Option.map_none, Option.getD_none,
          valM, List.map_cons, List.prod_cons, Fin.cons_succ]
        rw [← ih, mul_zero]
      | some m =>
        simp only [he, Option.map_some, Option.getD_some, valM] at ih
        simp only [cutM, Fin.cases_succ, he, Option.map_some, Option.getD_some,
          valM, List.map_cons, List.prod_cons, Fin.cons_succ]
        rw [ih]
private theorem cp (b : ZMod 2) (x : Fin n → ZMod 2) (p : F2Poly (n+1)) :
    valP x (cutP b p) = valP (Fin.cons b x) p := by
  induction p with
  | nil => rfl
  | cons m t ih =>
    have h := cm b x m
    cases he : cutM b m <;> simp [cutP,he,valP] at h ih ⊢ <;> simp [← ih,← h]
private def OK {n : Nat} (u : Bool) (s : List (F2Poly n)) (x : Fin n → ZMod 2) := (u = true ∨ x ≠ 0) ∧ ∀ p ∈ s, valP x p = 0
private theorem step (b : ZMod 2) (u : Bool) (s : List (F2Poly (n+1))) (x : Fin n → ZMod 2) : OK (u || decide (b ≠ 0)) (s.map (cutP b)) x ↔ OK u s (Fin.cons b x) := by
  have hz : (Fin.cons b x : Fin (n+1) → ZMod 2) = 0 ↔ b = 0 ∧ x = 0 := by
    constructor
    · intro h; exact ⟨congrFun h 0, funext fun i => congrFun h i.succ⟩
    · rintro ⟨rfl,rfl⟩; funext i; induction i using Fin.cases <;> rfl
  simp [OK,cp,hz]; tauto
private theorem spec (n : Nat) (s : List (F2Poly n)) (u : Bool) :
    match solve n s u with
    | some x => OK u s x
    | none => ¬ ∃ x, OK u s x := by
  induction n generalizing u with
  | zero =>
    have hz : (Fin.elim0 : Fin 0 → ZMod 2) = 0 := Subsingleton.elim _ _
    have hiff : (u && s.all (fun p => decide (valP Fin.elim0 p = 0))) = true ↔ OK u s Fin.elim0 := by
      simp [OK,hz]
    by_cases h : (u && s.all (fun p => decide (valP Fin.elim0 p = 0))) = true
    · simpa only [solve, if_pos h] using hiff.mp h
    · rw [solve, if_neg h]
      rintro ⟨x,hx⟩
      have ex : x = Fin.elim0 := Subsingleton.elim _ _
      exact h (hiff.mpr (ex ▸ hx))
  | succ n ih =>
    by_cases h : s.contains [[]] = true
    · rw [solve, if_pos h]
      rintro ⟨x,hx⟩
      have hm : [[]] ∈ s := by simpa using h
      have := hx.2 _ hm; simp [valP,valM] at this
    · rw [solve, if_neg h]
      have h0 := ih (s.map (cutP 0)) u
      have h1 := ih (s.map (cutP 1)) true
      cases e : solve n (s.map (cutP 0)) u with
      | some x => simp only [e] at h0 ⊢; apply (step 0 u s x).mp; simpa using h0
      | none =>
        simp only [e] at h0 ⊢
        cases f : solve n (s.map (cutP 1)) true with
        | some x => simp only [f, Option.map_some] at h1 ⊢; apply (step 1 u s x).mp; simpa using h1
        | none =>
          simp only [f, Option.map_none] at h1 ⊢
          rintro ⟨x,hx⟩
          have he : Fin.cons (x 0) (fun i => x i.succ) = x := by funext i; induction i using Fin.cases <;> rfl
          have hh := (step (x 0) u s _).mpr (he.symm ▸ hx)
          rcases bits (x 0) with h|h
          · apply h0; exact ⟨fun i => x i.succ, by simpa [h] using hh⟩
          · apply h1; exact ⟨fun i => x i.succ, by simpa [h] using hh⟩
theorem OMA.solution : type_of% @OMA.S_mo_504685.main := by
  intro n s
  have hs := spec n s false
  cases h : solve n s false with
  | none =>
      have hs' : ¬ ∃ x, OK false s x := by simpa [h] using hs
      constructor
      · intro x hx
        cases hx
      · constructor
        · intro _ hg
          apply hs'
          rcases hg with ⟨x, hx⟩
          exact ⟨x, by simpa [OK, Good] using hx⟩
        · intro _
          trivial
  | some x =>
      have hs' : OK false s x := by simpa [h] using hs
      constructor
      · intro y hy
        injection hy with hxy
        subst y
        simpa [OK, Good] using hs'
      · constructor
        · intro hnone
          cases hnone
        · intro hn
          exfalso
          apply hn
          exact ⟨x, by simpa [OK, Good] using hs'⟩

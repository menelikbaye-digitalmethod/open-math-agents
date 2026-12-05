import OMAStatements.S_mo_445969
import Mathlib
open OMA.S_mo_445969
private theorem reach {A V : Type} [DecidableEq A] [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] (v : A → V) (l : List A) (h : l.Nodup) (y : V) : y ∈ table v l ↔ ∃ p : A → ZMod 2, y = ∑ i ∈ l.toFinset, p i • v i := by
  induction l generalizing y with
  | nil => simp [table]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp h
    have hn : i ∉ l.toFinset := by simpa using hi
    simp only [table, Finset.mem_union, Finset.mem_image, List.toFinset_cons, Finset.sum_insert hn]
    constructor
    · rintro (hy | ⟨z,hz,rfl⟩)
      · obtain ⟨p,rfl⟩ := (ih hl _).mp hy
        refine ⟨Function.update p i 0, ?_⟩
        simp only [Function.update_self, zero_smul, zero_add]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne]
        intro e
        exact hn (e ▸ hj)
      · obtain ⟨p,rfl⟩ := (ih hl _).mp hz
        refine ⟨Function.update p i 1, ?_⟩
        simp only [Function.update_self, one_smul]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [Function.update_of_ne]
        intro e
        exact hn (e ▸ hj)
    · rintro ⟨p,rfl⟩
      have ht := (ih hl _).mpr ⟨p,rfl⟩
      have cases2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
      rcases cases2 (p i) with e|e
      · left; simpa [e] using ht
      · right; exact ⟨_, ht, by simp [e]⟩
theorem OMA.solution : type_of% @OMA.S_mo_445969.main := by
  intro k n l hl hall
  classical
  let f := differential k n
  let v (a : C k n) (b : C (k+1) n) := entry b a
  have hu : l.toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa using hall)
  have he : (table v l : Set (C (k+1) n → ZMod 2)) = (f.range : Set _) := by
    ext y
    change y ∈ table v l ↔ ∃ p, f p = y
    rw [reach v l hl, hu]
    constructor <;> rintro ⟨p,rfl⟩ <;> refine ⟨p, ?_⟩ <;> ext b <;> simp [f, differential, Matrix.mulVec, dotProduct, v, mul_comm]
  have hc : (table v l).card = 2 ^ Module.finrank (ZMod 2) f.range := by
    calc
      _ = Nat.card ↥(table v l) := by simp
      _ = Nat.card ↥f.range := Nat.card_congr (Equiv.setCongr he)
      _ = _ := by rw [Module.natCard_eq_pow_finrank (K := ZMod 2)]; simp
  have hlen : l.length = Fintype.card (C k n) := by rw [← List.toFinset_card_of_nodup hl, hu, Finset.card_univ]
  change Module.finrank _ f.ker = l.length - Nat.log 2 (table v l).card
  rw [hc, Nat.log_pow (by decide : 1 < 2), hlen]
  have h := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h
  omega

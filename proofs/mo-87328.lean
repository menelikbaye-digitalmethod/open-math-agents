import OMAStatements.S_mo_87328
import Mathlib
open OMA.S_mo_87328
private def row (n : ℕ) : Part := ⟨fun i => if i = 0 then n else 0, by intro i j h; dsimp; split_ifs <;> omega, ⟨1, by intro i hi; simp [show i ≠ 0 by omega]⟩⟩
private theorem bounds {a n : ℕ} (x : cells (row a) (row n)) : x.val.1 = 0 ∧ a ≤ x.val.2 ∧ x.val.2 < n := by
  have h := x.property
  change x.val.2 < (if x.val.1 = 0 then n else 0) ∧ ¬ x.val.2 < (if x.val.1 = 0 then a else 0) at h
  split_ifs at h with e <;> omega
private def strip (a n : ℕ) : cells (row a) (row n) ≃ Fin (n-a) where
  toFun x := ⟨x.val.2 - a, by have := bounds x; omega⟩
  invFun j := ⟨(0,a+j.val), by
    have := j.isLt
    change a+j.val < n ∧ ¬ a+j.val < a
    omega⟩
  left_inv x := by
    have ⟨h₁,h₂,h₃⟩ := bounds x
    apply Subtype.ext
    apply Prod.ext
    · exact h₁.symm
    · dsimp; omega
  right_inv j := by apply Fin.ext; simp
private theorem card_zero {α : Type} (f : α → ℕ) (h : ∀ x, f x = 0) : Nat.card {x // f x = 0} = Nat.card α := by
  exact Nat.card_congr { toFun := Subtype.val, invFun := fun x => ⟨x,h x⟩, left_inv := fun x => Subtype.ext rfl, right_inv := fun _ => rfl }
private def fill (a d : ℕ) : LR (row a) (row d) (row (a+d)) where
  fits i := by simp [row]; split_ifs <;> omega
  entry _ := 0
  content k := by
    by_cases h : k = 0
    · subst k
      rw [card_zero _ (fun _ => rfl), Nat.card_congr (strip a (a+d))]
      simp [row]
    · simp [row, h, Ne.symm h]
  rows := by simp
  cols x y _ h := by have := (bounds x).1; have := (bounds y).1; omega
  ballot y k := by simp
private theorem width (a b : Part) (n : ℕ) (t : LR a b (row n)) : a.val 0 + b.val 0 = n := by
  have ha := t.fits 0
  change a.val 0 ≤ n at ha
  generalize hx : a.val 0 = A at *
  have eq : a = row A := by
    apply Subtype.ext
    funext i
    by_cases h : i = 0
    · subst i; simpa [row] using hx
    · have g := t.fits i
      change a.val i ≤ (if i = 0 then n else 0) at g
      simp [h] at g
      simpa [row,h] using g
  subst a
  have hz (x : cells (row A) (row n)) : t.entry x = 0 := by
    have bx := bounds x
    let y : cells (row A) (row n) := ⟨(0,n-1), by
      change n-1 < n ∧ ¬ n-1 < A
      omega⟩
    have hy : t.entry y = 0 := by
      by_contra h
      obtain ⟨k,hk⟩ : ∃ k, t.entry y = k+1 := ⟨t.entry y - 1, by omega⟩
      have only (z : cells (row A) (row n)) (hb : before z.val y.val) : z = y := by
        obtain ⟨h₁,h₂,h₃⟩ := bounds z
        change z.val.1 < 0 ∨ (z.val.1 = 0 ∧ n-1 ≤ z.val.2) at hb
        apply Subtype.ext
        exact Prod.ext h₁ (by dsimp [y]; omega)
      letI : IsEmpty {z : cells (row A) (row n) // before z.val y.val ∧ t.entry z = k} := ⟨fun z => by
        have hzy := only z.val z.property.1
        have hzk := z.property.2
        rw [hzy] at hzk
        omega⟩
      have hb := t.ballot y k
      have he : Nat.card {z : cells (row A) (row n) // before z.val y.val ∧ t.entry z = k} = 0 := Nat.card_of_isEmpty
      rw [he] at hb
      haveI : Finite (cells (row A) (row n)) := Finite.of_equiv _ (strip A n).symm
      haveI : Nonempty {z : cells (row A) (row n) // before z.val y.val ∧ t.entry z = k+1} := ⟨⟨y, Or.inr ⟨rfl, le_rfl⟩, hk⟩⟩
      have hp : 0 < Nat.card {z : cells (row A) (row n) // before z.val y.val ∧ t.entry z = k+1} := Nat.card_pos
      omega
    have hr := t.rows x y bx.1 (by dsimp [y]; omega)
    omega
  have hc := t.content 0
  rw [card_zero _ hz, Nat.card_congr (strip A n), Nat.card_fin] at hc
  omega
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_87328.main) := by
  intro H
  obtain ⟨e⟩ := H (row 1) (row 3) (row 2) (row 2)
  obtain ⟨s,t,u,v,w⟩ := e ⟨row 4,fill 1 3,fill 2 2⟩
  have ht := width _ _ _ t
  have hu := width _ _ _ u
  have hv := width _ _ _ v
  have hw := width _ _ _ w
  omega

import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R3
import Mathlib

/-! Disjoint empty windows from failed halves of the Oppermann intervals. -/

namespace OppermannWindows
open Finset Filter

def occupied (P : ℕ → Prop) (a b : ℕ) : Prop := ∃ p, a < p ∧ p < b ∧ P p
def good (P : ℕ → Prop) (x : ℕ) : Prop :=
  occupied P (x*(x-1)) (x^2) ∧ occupied P (x^2) (x*(x+1))

noncomputable def bad (P : ℕ → Prop) (h : ℕ) : Finset ℕ := by
  classical exact (Ico (2*h) (4*h)).filter (fun x => ¬ good P x)

noncomputable def emptyStarts (P : ℕ → Prop) (h : ℕ) : Finset ℕ := by
  classical
  exact (Ico (2*h*(2*h-1)) ((4*h)^2)).filter (fun a => ¬ ∃ p, a < p ∧ p ≤ a+h ∧ P p)

private noncomputable def start (P : ℕ → Prop) (x : ℕ) : ℕ := by
  classical exact if occupied P (x*(x-1)) (x^2) then x^2 else x*(x-1)

private lemma lower_add (x : ℕ) (hx : 1 ≤ x) : x*(x-1)+x = x^2 := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y+1 := ⟨x-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

private lemma bounds {P : ℕ → Prop} {x h j : ℕ} (hx : 2*h ≤ x) (hj : j < h) :
    x*(x-1) ≤ start P x+j ∧ start P x+j < x*(x+1) := by
  have he := lower_add x (by omega)
  have he' : x*(x+1)=x^2+x := by ring
  classical
  unfold start
  split <;> omega

private lemma separated {x y : ℕ} (hlt : x < y) : x*(x+1) ≤ y*(y-1) := by
  rw [Nat.mul_comm y]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem packing (P : ℕ → Prop) (h : ℕ) : (bad P h).card * h ≤ (emptyStarts P h).card := by
  classical
  let f : ℕ × ℕ → ℕ := fun z => start P z.1 + z.2
  have dom {x j : ℕ} (hz : (x,j) ∈ (bad P h) ×ˢ range h) :
      (2*h ≤ x ∧ x < 4*h) ∧ ¬ good P x ∧ j < h := by
    simpa [bad, and_assoc] using hz
  have hb : ∀ {x y i j : ℕ}, (x,i) ∈ (bad P h) ×ˢ range h →
      (y,j) ∈ (bad P h) ×ˢ range h → x < y → f (x,i) < f (y,j) := by
    intro x y i j hi hj hxy
    obtain ⟨⟨hx,_⟩,_,hi'⟩ := dom hi
    obtain ⟨⟨hy,_⟩,_,hj'⟩ := dom hj
    exact lt_of_lt_of_le (bounds (P:=P) hx hi').2
      ((separated hxy).trans (bounds (P:=P) hy hj').1)
  have hc := Finset.card_le_card_of_injOn (s := (bad P h) ×ˢ range h) (t := emptyStarts P h) f (by
    rintro ⟨x,j⟩ hz
    obtain ⟨⟨hx,hx'⟩,hbad,hj⟩ := dom hz
    have H := bounds (P:=P) hx hj
    have Hl : 2*h*(2*h-1) ≤ x*(x-1) := Nat.mul_le_mul hx (by omega)
    have Hu : x*(x+1) ≤ (4*h)^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    change start P x+j ∈ emptyStarts P h
    simp only [emptyStarts, mem_filter, mem_Ico]
    refine ⟨⟨Hl.trans H.1, lt_of_lt_of_le H.2 Hu⟩, ?_⟩
    rintro ⟨p,hp,hp',hP⟩
    have he := lower_add x (by omega)
    have he' : x*(x+1)=x^2+x := by ring
    unfold start at hp hp'
    by_cases h : occupied P (x*(x-1)) (x^2)
    · rw [if_pos h] at hp hp'
      exact hbad ⟨h, p, by omega, by omega, hP⟩
    · rw [if_neg h] at hp hp'
      exact h ⟨p, by omega, by omega, hP⟩) (by
    rintro ⟨x,i⟩ hx ⟨y,j⟩ hy he
    have eq : x = y := by
      rcases lt_trichotomy x y with h | h | h
      · exact False.elim ((hb hx hy h).ne he)
      · exact h
      · exact False.elim ((hb hy hx h).ne he.symm)
    subst y
    change start P x + i = start P x + j at he
    simp [Nat.add_left_cancel he])
  simpa using hc

end OppermannWindows

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R3.H2 := by
  unfold OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R3.H2
  intro h
  classical
  have E : OppermannWindows.emptyStarts Nat.Prime h =
      (Finset.Ico (2*h*(2*h-1)) ((4*h)^2)).filter
        (fun a => ¬ ∃ p ∈ Finset.Ioc a (a+h), Nat.Prime p) := by
    ext a
    simp only [OppermannWindows.emptyStarts, Finset.mem_filter, Finset.mem_Ioc, and_assoc]
  have B : OppermannWindows.bad Nat.Prime h = (Finset.Ico (2*h) (4*h)).filter
      (fun x => ¬ ((∃ p ∈ Finset.Ioo (x*(x-1)) (x^2), Nat.Prime p) ∧
                   (∃ p ∈ Finset.Ioo (x^2) (x*(x+1)), Nat.Prime p))) := by
    ext x
    unfold OppermannWindows.bad
    rw [@Finset.mem_filter _ _ _ _ _, @Finset.mem_filter _ _ _ _ _]
    simp only [OppermannWindows.good, OppermannWindows.occupied, Finset.mem_Ioo, and_assoc]
  simpa only [B, E] using OppermannWindows.packing Nat.Prime h

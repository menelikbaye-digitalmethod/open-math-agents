import OMAStatements.S_mo_442690
import Mathlib

open OMA.S_mo_442690

theorem mo442690_card : ∀ i S, Reach i S → S.card ≤ 2 ^ i := by
  intro i S h
  induction h with
  | zero => simp
  | step f _ _ ih =>
    calc _ ≤ _ + _ := Finset.card_union_le _ _
      _ ≤ _ + _ := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ 2 ^ _ + 2 ^ _ := Nat.add_le_add ih ih
      _ = _ := by ring

theorem mo442690_step {i : ℕ} {S T : Finset (ℤ × ℤ)} (f : ℤ × ℤ → ℤ × ℤ) (h : Reach i S)
    (ha : ∀ p ∈ S, |(f p).1 - p.1| + |(f p).2 - p.2| = 1) (hT : S ∪ S.image f = T) :
    Reach (i + 1) T := by
  subst hT
  exact Reach.step f h ha

def mo442690_f1 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + 1, p.2)
def mo442690_f2 (p : ℤ × ℤ) : ℤ × ℤ := (p.1, p.2 + 1)
def mo442690_f3 (p : ℤ × ℤ) : ℤ × ℤ := if p.2 = 0 then (p.1, p.2 - 1) else (p.1, p.2 + 1)
def mo442690_f4 (p : ℤ × ℤ) : ℤ × ℤ := if p.1 = 0 then (p.1 - 1, p.2) else (p.1 + 1, p.2)

theorem mo442690_r1 : Reach 1 {(0, 0), (1, 0)} :=
  mo442690_step mo442690_f1 Reach.zero (by decide) (by decide)

theorem mo442690_r2 : Reach 2 {(0, 0), (1, 0), (0, 1), (1, 1)} :=
  mo442690_step mo442690_f2 mo442690_r1 (by decide) (by decide)

theorem mo442690_r3 : Reach 3 {(0, -1), (1, -1), (0, 0), (1, 0), (0, 1), (1, 1), (0, 2), (1, 2)} :=
  mo442690_step mo442690_f3 mo442690_r2 (by decide) (by decide)

theorem mo442690_r4 : Reach 4 {(-1, -1), (0, -1), (1, -1), (2, -1), (-1, 0), (0, 0), (1, 0), (2, 0),
    (-1, 1), (0, 1), (1, 1), (2, 1), (-1, 2), (0, 2), (1, 2), (2, 2)} :=
  mo442690_step mo442690_f4 mo442690_r3 (by decide) (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_442690.main := by
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact ⟨⟨_, mo442690_r1, by decide⟩, mo442690_card 1⟩
  · exact ⟨⟨_, mo442690_r2, by decide⟩, mo442690_card 2⟩
  · exact ⟨⟨_, mo442690_r3, by decide⟩, mo442690_card 3⟩
  · exact ⟨⟨_, mo442690_r4, by decide⟩, mo442690_card 4⟩

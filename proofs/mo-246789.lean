import OMAStatements.S_mo_246789
import Mathlib
open OMA.S_mo_246789
private theorem bound {n} (w : W n) (i j : Fin n) : w i j ≤ row w i := Finset.le_sup (f := w i) (Finset.mem_univ j)
private theorem boundD {n} (w : W n) (i : Fin n) : row w i ≤ diam w := Finset.le_sup (f := row w) (Finset.mem_univ i)
private theorem validSmall {n} {w : W n} (hs : ∀ i j, w i j = w j i) (hz : ∀ i j, w i j = 0 ↔ i = j) (hb : ∀ i j, w i j ≤ 2) : Valid w := by
  refine ⟨hs,hz,?_⟩
  intro i j k
  by_cases h : i = j
  · subst j; omega
  by_cases g : j = k
  · subst k; omega
  have := mt (hz i j).mp h
  have := mt (hz j k).mp g
  have := hb i k
  omega
theorem OMA.solution : type_of% @OMA.S_mo_246789.main := by
  intro n hn
  constructor
  · intro w hw s
    refine ⟨boundD w s, Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_⟩
    have h := hw.2.2 i s j
    rw [hw.1 i s] at h
    have := bound w s i
    have := bound w s j
    omega
  constructor
  · apply validSmall
    · intro i j; simp [unitW, eq_comm]
    · intro i j; simp [unitW]
    · intro i j; unfold unitW; split <;> decide
  intro Q hc a b hab
  by_contra! h
  let v : W n := fun i j => if i = j then 0 else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 2 else 1
  have hv : Valid v := by
    apply validSmall
    · intro i j; simp only [v]; congr 1 <;> first | exact propext eq_comm | congr 1 <;> apply propext <;> tauto
    · intro i j; simp [v]; split <;> simp_all
    · intro i j; dsimp [v]; split <;> first | decide | split <;> decide
  have he := hc v hv (by
    rintro ⟨i,j⟩ hij
    have hg : ¬ ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp_all
    simp [v, unitW, hg])
  have hu : diam (@unitW n) ≤ 1 := Finset.sup_le fun i _ => Finset.sup_le fun j _ => by unfold unitW; split <;> decide
  have ht := (bound v a b).trans (boundD v a)
  rw [he] at ht
  simp [v,hab] at ht
  omega

import OMAStatements.S_mo_81302
import Mathlib

open OMA.S_mo_81302

theorem OMA.solution : type_of% @OMA.S_mo_81302.main := by
  have good (r t : Bool) : LocalDatum r t (datum t) := by
    rintro ⟨x,y⟩
    cases r <;> cases t <;> simp [topIdeal, regular, datum, horiz, vert, pair] <;> omega
  have unique (r t : Bool) (m : M) : LocalDatum r t m ↔ m = datum t := by
    refine ⟨fun hm => ?_, fun e => e ▸ good r t⟩
    have reg0 : regular r t 0 := by simp [regular, pair]
    have eqv (a : M) := (hm a).symm.trans (good r t a)
    have h₁ := (eqv (-m)).mp (by simpa using reg0)
    have h₂ := (eqv (-(datum t))).mpr (by simpa using reg0)
    obtain ⟨x,y⟩ := m
    cases r <;> cases t <;> simp [regular, pair, horiz, vert, datum] at h₁ h₂ ⊢ <;> constructor <;> omega
  refine ⟨unique, by norm_num [Lift], ?_⟩
  intro m m' u h h' hu
  rw [(unique _ _ _).mp h, (unique _ _ _).mp h']
  obtain ⟨_,hy⟩ := hu
  simp [datum, pair, hy]

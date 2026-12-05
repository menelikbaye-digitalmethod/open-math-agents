import OMAStatements.S_mo_430049
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_430049.main := by
  intro C _ P X R S
  constructor
  · intro Y h
    constructor
    · intro hh
      exact ⟨Y, h, 𝟙 Y, hh.1, by simpa using hh.2, by simp⟩
    · rintro ⟨Z, f, g, hf, hg, rfl⟩
      exact ⟨R.downward_closed hf g, hg⟩
  · intro hm hs x hx
    let y : Presieve.FamilyOfElements P (R ⊓ S).arrows := fun {_} f hf => x f hf.2
    have hy : y.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ he
      exact hx g₁ g₂ h₁.2 h₂.2 he
    obtain ⟨t, ht, hu⟩ := hm y hy
    have htS : x.IsAmalgamation t := by
      intro Y g hg
      let z : Presieve.FamilyOfElements P (R.pullback g).arrows :=
        fun {_} k _ => P.map k.op (x g hg)
      apply hs g hg z (P.map g.op t) (x g hg)
      · intro Z k hk
        change P.map k.op (P.map g.op t) = P.map k.op (x g hg)
        have hkg : (R ⊓ S) (k ≫ g) := ⟨hk, S.downward_closed hg k⟩
        have he := ht (k ≫ g) hkg
        have hc := hx k (𝟙 Z) hg hkg.2 (by simp)
        simpa [y, ← Functor.map_comp, ← comp_apply] using he.trans (by simpa using hc.symm)
      · intro Z k hk
        rfl
    refine ⟨t, htS, ?_⟩
    intro u huS
    apply hu u
    intro Y f hf
    exact huS f hf.2

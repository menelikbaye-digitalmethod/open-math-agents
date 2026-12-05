import OMAStatements.S_mo_289962
import Mathlib

namespace OMA

def Rg (p q : ℤ) : Prop := (p + q = 0 ∧ 0 ≤ p) ∨ (p + q = 1 ∧ 1 ≤ p)
instance instDecRg (p q : ℤ) : Decidable (Rg p q) := by unfold Rg; infer_instance
def S (p q : ℤ) : Submodule ℤ ℤ := if Rg p q then ⊤ else ⊥
abbrev C (p q : ℤ) : Type := S p q
def mapTo (p q p' q' : ℤ) : C p q →ₗ[ℤ] C p' q' :=
  if h : Rg p' q' then (LinearMap.codRestrict (S p' q') (S p q).subtype (fun x => by simp [S, h]))
  else 0

lemma C_sub (p q : ℤ) (h : ¬ Rg p q) (x : C p q) : x = 0 := by
  obtain ⟨x, hx⟩ := x; simp [S, h] at hx; subst hx; rfl

lemma mapTo_coe (p q p' q' : ℤ) (x : C p q) :
    ((mapTo p q p' q' x : C p' q') : ℤ) = if Rg p' q' then (x : ℤ) else 0 := by
  by_cases h : Rg p' q'
  · rw [if_pos h]; simp only [mapTo, dif_pos h]; rfl
  · rw [if_neg h]; simp only [mapTo, dif_neg h]; rfl

lemma comp_zero (a b c d e f : ℤ) (h : Rg a b → ¬ Rg e f) (x : C a b) :
    mapTo c d e f (mapTo a b c d x) = 0 := by
  by_cases ha : Rg a b
  · apply Subtype.ext; simp [mapTo_coe, h ha]
  · rw [C_sub a b ha x]; simp

lemma ex (a b c d e f : ℤ) (h : Rg c d → (¬Rg a b ∧ Rg e f) ∨ (Rg a b ∧ ¬Rg e f)) :
    Function.Exact (mapTo a b c d) (mapTo c d e f) := by
  intro y
  by_cases hm : Rg c d
  · rcases h hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · constructor
      · intro hy
        refine ⟨0, ?_⟩
        have := congrArg Subtype.val hy
        rw [mapTo_coe, if_pos h2] at this
        apply Subtype.ext
        rw [map_zero]
        exact this.symm
      · rintro ⟨x, rfl⟩
        rw [C_sub a b h1 x]; simp
    · constructor
      · intro _
        refine ⟨⟨(y : ℤ), by simp [S, h1]⟩, ?_⟩
        apply Subtype.ext
        rw [mapTo_coe, if_pos hm]
      · intro _
        apply Subtype.ext
        rw [mapTo_coe, if_neg h2]; rfl
  · rw [C_sub c d hm y]
    exact ⟨fun _ => ⟨0, map_zero _⟩, fun _ => map_zero _⟩

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289962.main) := by
  intro H
  have h1 : ∀ p q (x : OMA.C p q), OMA.mapTo (p+1) q (p+1+1) q (OMA.mapTo p q (p+1) q x) = 0 :=
    fun p q x => OMA.comp_zero _ _ _ _ _ _ (by unfold OMA.Rg; omega) x
  have h2 : ∀ p q (x : OMA.C p q), OMA.mapTo p (q+1) p (q+1+1) (OMA.mapTo p q p (q+1) x) = 0 :=
    fun p q x => OMA.comp_zero _ _ _ _ _ _ (by unfold OMA.Rg; omega) x
  have h3 : ∀ p q (x : OMA.C p q), OMA.mapTo (p+1) q (p+1) (q+1) (OMA.mapTo p q (p+1) q x)
      = OMA.mapTo p (q+1) (p+1) (q+1) (OMA.mapTo p q p (q+1) x) := by
    intro p q x
    rw [OMA.comp_zero _ _ _ _ _ _ (by unfold OMA.Rg; omega) x,
      OMA.comp_zero _ _ _ _ _ _ (by unfold OMA.Rg; omega) x]
  have h4 : ∀ p q, Function.Exact (OMA.mapTo p q (p+1) q) (OMA.mapTo (p+1) q (p+1+1) q) :=
    fun p q => OMA.ex _ _ _ _ _ _ (by unfold OMA.Rg; omega)
  have h5 : ∀ p q, q + 1 ≠ 0 → Function.Exact (OMA.mapTo p q p (q+1)) (OMA.mapTo p (q+1) p (q+1+1)) :=
    fun p q hq => OMA.ex _ _ _ _ _ _ (by unfold OMA.Rg; omega)
  have r1 : OMA.Rg (-1+1) (-1+1) := by decide
  let x : OMA.C (-1+1) (-1+1) := ⟨1, by rw [OMA.S, if_pos r1]; exact Submodule.mem_top⟩
  have r2 : OMA.Rg (-1+1+1) (-1) := by decide
  let y : OMA.C (-1+1+1) (-1) := ⟨1, by rw [OMA.S, if_pos r2]; exact Submodule.mem_top⟩
  obtain ⟨z, w, -, hx⟩ := H ℤ OMA.C (fun p q => OMA.mapTo p q (p+1) q) (fun p q => OMA.mapTo p q p (q+1))
    h1 h2 h3 h4 h5 (-1) (-1) x
    (OMA.C_sub _ _ (by decide) _)
    ⟨y, by
      apply Subtype.ext
      rw [OMA.mapTo_coe, OMA.mapTo_coe, if_pos (by decide)]⟩
  rw [OMA.C_sub _ _ (by decide) z, OMA.C_sub _ _ (by decide) w, map_zero, map_zero, add_zero] at hx
  have := congrArg Subtype.val hx
  simp [x] at this

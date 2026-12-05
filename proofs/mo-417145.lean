import OMAStatements.S_mo_417145
import Mathlib
open OMA.S_mo_417145
private noncomputable def cosetsBot (G : Type) [Group G] :
    G ≃ fixedCosets (⊥ : Subgroup G) ⊥ :=
  QuotientGroup.quotientBot.toEquiv.symm.trans
    (Equiv.subtypeUnivEquiv (fun x => by
      intro k
      have hk : (k : G) = 1 := k.property
      rw [hk, one_smul])).symm
private theorem classesBot (G : Type) [Group G] : Subsingleton (classes (⊥ : Subgroup G) ⊥) := by
  haveI : Subsingleton (conjugatesIn (⊥ : Subgroup G) ⊥) := ⟨by
    intro a b
    apply Subtype.ext
    exact (le_antisymm a.property.1 bot_le).trans (le_antisymm b.property.1 bot_le).symm⟩
  exact ⟨by
    intro a b
    induction a using Quot.inductionOn with
    | _ a =>
      induction b using Quot.inductionOn with
      | _ b => rw [Subsingleton.elim a b]⟩
private def classBotPoint (G : Type) [Group G] : classes (⊥ : Subgroup G) ⊥ :=
  Quot.mk _ ⟨⊥, le_rfl, 1, Subgroup.map_bot _⟩
private theorem obstruction (G : Type) [Group G] [Finite G] [Nontrivial G] :
    ¬ Nonempty ((fixedCosets (⊥ : Subgroup G) ⊥ → ℚ) ≃ₗ[ℚ]
      (classes (⊥ : Subgroup G) ⊥ → ℚ)) := by
  classical
  rintro ⟨e⟩
  letI := Fintype.ofFinite G
  letI := Fintype.ofEquiv G (cosetsBot G)
  letI : Subsingleton (classes (⊥ : Subgroup G) ⊥) := classesBot G
  letI : Unique (classes (⊥ : Subgroup G) ⊥) := ⟨⟨classBotPoint G⟩, fun _ => Subsingleton.elim _ _⟩
  letI := Fintype.ofFinite (classes (⊥ : Subgroup G) ⊥)
  have h := e.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
  have hu : Fintype.card (classes (⊥ : Subgroup G) ⊥) = 1 := Fintype.card_unique
  have hc := Fintype.card_congr (cosetsBot G)
  have hn : 1 < Fintype.card G := Fintype.one_lt_card
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417145.main) := by
  intro h
  exact obstruction (Multiplicative (ZMod 2)) (h _ ⊥ ⊥ le_rfl)

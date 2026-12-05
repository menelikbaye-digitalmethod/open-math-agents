import OMAStatements.S_mo_130950
import Mathlib

namespace OMA.P130950

open CategoryTheory

universe u

abbrev X : Type u := ULift.{u} (Fin 5)

abbrev grp : Groupoid.{u} X where
  Hom _ _ := PUnit.{u+1}
  id _ := ⟨⟩
  comp _ _ := ⟨⟩
  inv _ := ⟨⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

lemma fin_final (i j : Fin 5)
    (a1 : Equiv.swap (3 : Fin 5) 4 i = i) (a2 : Equiv.swap (2 : Fin 5) 4 j = j)
    (b1 : i ≠ 2) (b2 : j ≠ 3) (c1 : i ≠ 1) (c2 : j ≠ 1) (d : i ≠ j) : False := by
  revert i j
  decide

lemma sw (a b i : Fin 5) :
    (Equiv.swap (⟨a⟩ : X) ⟨b⟩ ⟨i⟩).down = Equiv.swap a b i := by
  simp only [Equiv.swap_apply_def, ULift.ext_iff]
  split_ifs <;> rfl

lemma key (G : Type u) [Group G] [MulAction G X]
    (ρ : Equiv.Perm X →* MulAut G)
    (uniq : ∀ (x y : X) (g g' : G), g • x = y → g' • x = y → g = g')
    (h1 : ∀ (γ : Equiv.Perm X) (g : G) (x : X), γ (g • x) = (ρ γ g) • (γ x))
    (g0 : G) (hg0 : g0 • (⟨0⟩ : X) = ⟨1⟩) : False := by
  have comm : ∀ γ : Equiv.Perm X, γ ⟨0⟩ = ⟨0⟩ → γ ⟨1⟩ = ⟨1⟩ →
      ∀ x : X, γ (g0 • x) = g0 • γ x := by
    intro γ h0 h1' x
    have e1 := h1 γ g0 ⟨0⟩
    rw [hg0, h0, h1'] at e1
    have e2 : ρ γ g0 = g0 := uniq ⟨0⟩ ⟨1⟩ _ _ e1.symm hg0
    have e3 := h1 γ g0 x
    rw [e2] at e3
    exact e3
  have nofix : ∀ x : X, g0 • x ≠ x := by
    intro x hx
    have : g0 = 1 := uniq x x _ _ hx (one_smul G x)
    rw [this, one_smul] at hg0
    exact absurd hg0 (by decide)
  have inj : ∀ x y : X, g0 • x = g0 • y → x = y := fun x y h => MulAction.injective g0 h
  have a1 := comm (Equiv.swap ⟨3⟩ ⟨4⟩) (by decide) (by decide) ⟨2⟩
  have a2 := comm (Equiv.swap ⟨2⟩ ⟨4⟩) (by decide) (by decide) ⟨3⟩
  rw [show (Equiv.swap (⟨3⟩ : X) ⟨4⟩) ⟨2⟩ = ⟨2⟩ by decide] at a1
  rw [show (Equiv.swap (⟨2⟩ : X) ⟨4⟩) ⟨3⟩ = ⟨3⟩ by decide] at a2
  have b1 := nofix ⟨2⟩
  have b2 := nofix ⟨3⟩
  have c1 : g0 • (⟨2⟩ : X) ≠ ⟨1⟩ := fun h => absurd (inj _ _ (h.trans hg0.symm)) (by decide)
  have c2 : g0 • (⟨3⟩ : X) ≠ ⟨1⟩ := fun h => absurd (inj _ _ (h.trans hg0.symm)) (by decide)
  have d : g0 • (⟨2⟩ : X) ≠ g0 • (⟨3⟩ : X) := fun h => absurd (inj _ _ h) (by decide)
  generalize g0 • (⟨2⟩ : X) = y2 at a1 b1 c1 d
  generalize g0 • (⟨3⟩ : X) = y3 at a2 b2 c2 d
  obtain ⟨i⟩ := y2
  obtain ⟨j⟩ := y3
  apply fin_final i j
  · exact (sw 3 4 i).symm.trans (congrArg ULift.down a1)
  · exact (sw 2 4 j).symm.trans (congrArg ULift.down a2)
  · simpa [ULift.ext_iff] using b1
  · simpa [ULift.ext_iff] using b2
  · simpa [ULift.ext_iff] using c1
  · simpa [ULift.ext_iff] using c2
  · simpa [ULift.ext_iff] using d

end OMA.P130950

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_130950.main) := by
  intro h
  obtain ⟨G, hG, a, ρ, e, h1, -, -, -⟩ := @h (Equiv.Perm OMA.P130950.X) OMA.P130950.X _
    OMA.P130950.grp (Equiv.Perm.applyMulAction _) ⟨⟨0⟩⟩ (fun _ _ => ⟨⟨⟩⟩) (fun _ _ _ _ => ⟨⟩)
    (fun _ _ _ => HEq.rfl) (fun _ _ _ _ _ => HEq.rfl) (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
  refine @OMA.P130950.key G hG a ρ ?_ h1 (e ⟨0⟩ ⟨1⟩ ⟨⟩).val (e ⟨0⟩ ⟨1⟩ ⟨⟩).property
  intro x y g g' hg hg'
  have := (e x y).symm.injective (a₁ := ⟨g, hg⟩) (a₂ := ⟨g', hg'⟩) rfl
  exact congrArg Subtype.val this

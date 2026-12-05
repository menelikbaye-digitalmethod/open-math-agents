import OMAStatements.S_mo_96858
import Mathlib

namespace OMA.Mo96858Aux

open Classical in
theorem key {V : Type} [Fintype V] (G : SimpleGraph V) (τ σ : Setoid V)
    (hτ : OMA.S_mo_96858.Equitable G τ) (hle : τ ≤ σ) (v w : V) (hvw : τ v w) (u : V) :
    ((G.neighborFinset v).filter (fun x => σ u x)).card =
      ((G.neighborFinset w).filter (fun x => σ u x)).card := by
  have fib : ∀ z : V, ∀ b : Quotient τ,
      (((G.neighborFinset z).filter (fun x => σ u x)).filter
        (fun a => Quotient.mk τ a = b)).card =
      if σ u (Quotient.out b) then
        ((G.neighborFinset z).filter (fun x => τ (Quotient.out b) x)).card else 0 := by
    intro z b
    have hb : ∀ a, Quotient.mk τ a = b ↔ τ (Quotient.out b) a := by
      intro a
      constructor
      · intro h
        have : Quotient.mk τ a = Quotient.mk τ (Quotient.out b) := by rw [h, Quotient.out_eq]
        exact τ.symm (Quotient.exact this)
      · intro h
        rw [← Quotient.out_eq b]
        exact (Quotient.sound (τ.symm h))
    split_ifs with hs
    · congr 1
      ext a
      simp only [Finset.mem_filter, hb]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, σ.trans hs (hle h3)⟩, h3⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha hab
      rw [hb] at hab
      simp only [Finset.mem_filter] at ha
      exact hs (σ.trans ha.2 (σ.symm (hle hab)))
  rw [Finset.card_eq_sum_card_fiberwise (f := Quotient.mk τ) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)),
    Finset.card_eq_sum_card_fiberwise (f := Quotient.mk τ) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
  apply Finset.sum_congr rfl
  intro b _
  rw [fib v b, fib w b]
  split_ifs
  · exact hτ v w hvw _
  · rfl

end OMA.Mo96858Aux

theorem OMA.solution : type_of% @OMA.S_mo_96858.main := by
  intro V _ G π
  let S : Set (Setoid V) := {τ | OMA.S_mo_96858.Equitable G τ ∧ τ ≤ π}
  have hmax : ∀ τ, OMA.S_mo_96858.Equitable G τ → τ ≤ π → τ ≤ sSup S :=
    fun τ h1 h2 => le_sSup ⟨h1, h2⟩
  have hle : sSup S ≤ π := sSup_le (fun τ hτ => hτ.2)
  have heq : OMA.S_mo_96858.Equitable G (sSup S) := by
    intro v w hvw u
    rw [Setoid.sSup_eq_eqvGen] at hvw
    change Relation.EqvGen _ v w at hvw
    induction hvw with
    | rel x y hxy =>
      obtain ⟨r, hr, hxy⟩ := hxy
      exact OMA.Mo96858Aux.key G r (sSup S) hr.1 (le_sSup hr) x y hxy u
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  refine ⟨sSup S, ⟨heq, hle, hmax⟩, ?_⟩
  rintro σ ⟨h1, h2, h3⟩
  exact le_antisymm (hmax σ h1 h2) (h3 _ heq hle)


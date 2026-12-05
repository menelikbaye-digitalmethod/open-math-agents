import OMAStatements.S_mo_515405
import Mathlib

namespace OrbitCounterexample

abbrev G := ZMod 2 × ZMod 8

abbrev groupOf (s : Finset G) (hs : (0 : G) ∈ s ∧ (∀ x ∈ s, ∀ y ∈ s, x+y ∈ s) ∧
    (∀ x ∈ s, -x ∈ s)) : AddSubgroup G where
  carrier := ↑s
  zero_mem' := hs.1
  add_mem' := fun ha hb => hs.2.1 _ ha _ hb
  neg_mem' := hs.2.2 _

abbrev as : Finset G := Finset.univ.filter (fun x => x.1 = 0)
abbrev bs : Finset G := {0, (1,0)}
abbrev cs : Finset G := {0, (1,2), (0,4), (1,6)}
abbrev fs : Finset G := {0, (0,4)}
abbrev A := groupOf as (by decide)
abbrev B := groupOf bs (by decide)
abbrev C := groupOf cs (by decide)
abbrev F := groupOf fs (by decide)
abbrev e : G := (0,2)
abbrev E := AddSubgroup.zmultiples e
abbrev Double (x : G) := ∃ t : G, t+t = x

lemma mapDouble (f : G ≃+ G) (x : G) : Double (f x) ↔ Double x := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨f.symm v, by simpa using congrArg f.symm h⟩
  · rintro ⟨v,rfl⟩
    exact ⟨f v, (map_add f _ _).symm⟩

end OrbitCounterexample

open OrbitCounterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515405.main) := by
  intro h
  obtain ⟨L, _, q, onto, cmp⟩ := h 2 Nat.prime_two G 4 (by
    rw [Nat.card_prod]; norm_num [Nat.card_eq_fintype_card, ZMod.card])
  have mono {U V : AddSubgroup G} (hu : U ≤ V) : q U ≤ q V :=
    (cmp U V).mpr ⟨AddEquiv.refl _, hu⟩
  have lower (V : AddSubgroup G) (h4 : ∀ z ∈ V, (4 : ℕ) • z = 0)
      (hf : ∀ z ∈ V, Double z → z ∈ F) : q A ⊓ q V ≤ q F := by
    obtain ⟨U, hu⟩ := onto (q A ⊓ q V)
    obtain ⟨f, hfa⟩ := (cmp U A).mp (hu ▸ inf_le_left)
    obtain ⟨g, hgv⟩ := (cmp U V).mp (hu ▸ inf_le_right)
    rw [← hu]
    refine (cmp U F).mpr ⟨g, fun u hx => hf _ (hgv u hx) ?_⟩
    have hz : (4 : ℕ) • u = 0 := g.injective (by rw [map_nsmul, map_zero]; exact h4 _ (hgv u hx))
    have ha : ∀ z ∈ as, (4 : ℕ) • z = 0 → Double z := by decide
    exact (mapDouble g u).mpr ((mapDouble f u).mp (ha _ (hfa u hx) (by rw [← map_nsmul, hz, map_zero])))
  have ab := lower B (show ∀ z ∈ bs, (4 : ℕ) • z = 0 by decide)
    (show ∀ z ∈ bs, Double z → z ∈ fs by decide)
  have ac := lower C (show ∀ z ∈ cs, (4 : ℕ) • z = 0 by decide)
    (show ∀ z ∈ cs, Double z → z ∈ fs by decide)
  have right : q E ≤ q B ⊔ q C := by
    obtain ⟨U, hu⟩ := onto (q B ⊔ q C)
    obtain ⟨f, hb⟩ := (cmp B U).mp (hu ▸ le_sup_left)
    obtain ⟨g, hc⟩ := (cmp C U).mp (hu ▸ le_sup_right)
    let b : G := (1,0)
    let c : G := (1,2)
    have h2 : (2 : ℕ) • f b = 0 := by rw [← map_nsmul, show (2 : ℕ) • b = 0 by decide, map_zero]
    have h4 : (4 : ℕ) • g c = 0 := by rw [← map_nsmul, show (4 : ℕ) • c = 0 by decide, map_zero]
    have hn : (2 : ℕ) • g c ≠ 0 := by
      intro he
      apply (show (2 : ℕ) • c ≠ (0 : G) by decide)
      exact g.injective (by rw [map_nsmul, map_zero]; exact he)
    have calcSum : ∀ u v : G, (2 : ℕ) • u = 0 → ¬Double u → (4 : ℕ) • v = 0 →
        (2 : ℕ) • v ≠ 0 → ¬Double v → u+v = e ∨ u+v = -e := by decide
    have he := calcSum (f b) (g c) h2 (fun h => (show ¬Double b by decide) ((mapDouble f b).mp h))
      h4 hn (fun h => (show ¬Double c by decide) ((mapDouble g c).mp h))
    have hy := U.add_mem (hb b (show b ∈ bs by decide)) (hc c (show c ∈ cs by decide))
    rw [← hu]
    apply mono
    apply AddSubgroup.zmultiples_le.mpr
    rcases he with he | he
    · rwa [he] at hy
    · exact U.neg_mem_iff.mp (he ▸ hy)
  have left : q E ≤ q A := mono (AddSubgroup.zmultiples_le.mpr (show e ∈ as by decide))
  have hf : q E ≤ q F := calc
    q E ≤ q A ⊓ (q B ⊔ q C) := le_inf left right
    _ = (q A ⊓ q B) ⊔ (q A ⊓ q C) := inf_sup_left _ _ _
    _ ≤ q F := sup_le ab ac
  obtain ⟨f, hmem⟩ := (cmp E F).mp hf
  have hf2 : ∀ z ∈ fs, z+z = 0 := by decide
  have hz := hf2 _ (hmem e (AddSubgroup.mem_zmultiples e))
  exact (show e+e ≠ 0 by decide) (f.injective (by rw [map_add, map_zero]; exact hz))

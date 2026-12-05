import OMAStatements.S_mo_461264
import Mathlib

open OMA.S_mo_461264

theorem OMA.solution : type_of% @OMA.S_mo_461264.main := by
  classical
  intro n k hk2 hkn
  constructor
  · intro hF
    by_contra hlt
    have hn : n ≤ k ^ 2 := not_lt.mp hlt
    let D : Finset (Fin k × Fin k) := Finset.univ.image (fun a : Fin k => (a, a))
    have hD : D.card = k := by
      rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]
      simp
    obtain ⟨T, hDT, hT⟩ := Finset.exists_superset_card_eq (s := D) (n := n)
      (by omega) (by simp; nlinarith)
    let e : Fin n ≃ T := (T.equivFinOfCardEq hT).symm
    let g : Fin n → Fin k × Fin k := fun i => (e i).val
    have hg : Function.Injective g := fun a b h => e.injective (Subtype.ext h)
    have hs1 : Function.Surjective (fun i => (g i).1) := by
      intro a
      have : (a, a) ∈ T := hDT (by simp [D])
      exact ⟨e.symm ⟨(a, a), this⟩, by simp [g]⟩
    have hs2 : Function.Surjective (fun i => (g i).2) := by
      intro a
      have : (a, a) ∈ T := hDT (by simp [D])
      exact ⟨e.symm ⟨(a, a), this⟩, by simp [g]⟩
    obtain ⟨x, y, hxy, hxy1⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (g i).1)
      (by simpa using hkn)
    obtain ⟨u, v, huv, hu1, hu2⟩ := hF (fun i => (g i).1) (fun i => (g i).2) hs1 hs2 (by
      intro hall
      have := (hall x y).mp hxy1
      exact hxy (hg (Prod.ext hxy1 this)))
    exact huv (hg (Prod.ext hu1 hu2))
  · intro hlt c₁ c₂ _ _ _
    obtain ⟨x, y, hxy, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i => (c₁ i, c₂ i))
      (by simpa [sq] using hlt)
    exact ⟨x, y, hxy, congrArg Prod.fst h, congrArg Prod.snd h⟩

import OMAStatements.S_mo_481252
import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_481252.main := by
  intro X Y f
  change _ ↔ Dense (Set.range ⇑f)
  rw [dense_iff_inter_open]
  constructor
  · intro h V hV hn
    let W : Y.Opens := ⟨V, hV⟩
    obtain ⟨v, hv⟩ := hn
    obtain ⟨p⟩ := h W W.ι inferInstance ⟨⟨v, hv⟩⟩
    let x := (pullback.fst f W.ι) p
    have hx : x ∈ Set.range ⇑(pullback.fst f W.ι) := ⟨p, rfl⟩
    rw [Scheme.Pullback.range_fst, Scheme.Opens.range_ι] at hx
    exact ⟨f x, hx, x, rfl⟩
  · intro h U g hg hU
    letI : Etale g := hg
    obtain ⟨u⟩ := hU
    obtain ⟨y, ⟨v, hv⟩, ⟨x, hx⟩⟩ := h (Set.range ⇑g) g.isOpenMap.isOpen_range ⟨g u, u, rfl⟩
    obtain ⟨p, _, _⟩ := Scheme.Pullback.exists_preimage_pullback x v (hx.trans hv.symm)
    exact ⟨p⟩

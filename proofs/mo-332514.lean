import OMAStatements.S_mo_332514
import Mathlib

namespace W254A

theorem key {R : Type} [CommRing R] {n : ℕ} {M : Type} [AddCommGroup M] [Module R M]
    (b : Module.Basis (Fin n) R M) (v : Fin n → M) :
    exteriorPower.ιMulti R n v = b.det v • exteriorPower.ιMulti R n b := by
  classical
  let B := b.exteriorPower n
  have hsub : ∀ s t : (Set.powersetCard (Fin n) n), s = t := by
    intro s t
    have hs : s.1 = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact s.2)
    have ht : t.1 = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact t.2)
    exact Subtype.ext (hs.trans ht.symm)
  let s0 : (Set.powersetCard (Fin n) n) := ⟨Finset.univ, by simp [Set.powersetCard]⟩
  let φ : Module.Dual R (⋀[R]^n M) := B.coord s0
  have hx : ∀ x : ⋀[R]^n M, x = φ x • B s0 := by
    intro x
    conv_lhs => rw [← B.sum_repr x]
    rw [Finset.sum_eq_single s0]
    · rfl
    · intro t _ h; exact absurd (hsub t s0) h
    · intro h; exact absurd (Finset.mem_univ _) h
  let g : M [⋀^Fin n]→ₗ[R] R := φ.compAlternatingMap (exteriorPower.ιMulti R n)
  have hg := g.eq_smul_basis_det b
  have hgv : φ (exteriorPower.ιMulti R n v) = φ (exteriorPower.ιMulti R n b) * b.det v := by
    have := congrArg (fun F : M [⋀^Fin n]→ₗ[R] R => F v) hg
    simpa [g, mul_comm] using this
  rw [hx (exteriorPower.ιMulti R n v), hgv]
  conv_rhs => rw [hx (exteriorPower.ιMulti R n b)]
  rw [smul_smul, mul_comm]

end W254A

theorem OMA.solution : type_of% @OMA.S_mo_332514.main := by
  intro R _ n M _ _ b
  refine ⟨fun f => ?_, fun S _ φ A => ?_⟩
  · apply exteriorPower.linearMap_ext
    ext v
    simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
      LinearMap.smul_apply, LinearMap.id_apply]
    rw [W254A.key b (⇑f ∘ v), W254A.key b v, b.det_comp, mul_smul]
  · ext
    simp [RingHom.map_det]

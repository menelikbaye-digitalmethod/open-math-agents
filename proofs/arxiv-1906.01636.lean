import OMAStatements.S_arxiv_1906_01636

open OMA.S_arxiv_1906_01636

private theorem int_hom_ext {G : Type*} [Group G] (f g : Multiplicative ℤ →* G)
    (h : f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1)) : f = g := by
  apply MonoidHom.ext
  intro z
  have he : (Multiplicative.ofAdd (1 : ℤ)) ^ z.toAdd = z := by
    apply (Equiv.refl ℤ).injective
    change ((Multiplicative.ofAdd (1 : ℤ)) ^ z.toAdd).toAdd = z.toAdd
    simp
  rw [← he, map_zpow, map_zpow, h]

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_01636.main := by
  constructor
  · intro G H _ _ f
    constructor
    · constructor
      · intro h y
        have hs : f.comp (1 : PUnit →* G) =
            (zpowersHom H y).comp (1 : PUnit →* Multiplicative ℤ) := by
          ext u
          cases u
          simp
        obtain ⟨l, _, hl⟩ := h _ _ hs
        exact ⟨l (Multiplicative.ofAdd 1), by
          simpa using DFunLike.congr_fun hl (Multiplicative.ofAdd 1)⟩
      · intro hf u v _
        obtain ⟨x, hx⟩ := hf (v (Multiplicative.ofAdd 1))
        refine ⟨zpowersHom G x, ?_, ?_⟩
        · apply MonoidHom.ext
          intro u'
          cases u'
          simp only [MonoidHom.comp_apply, MonoidHom.one_apply, map_one]
          exact (show u (1 : PUnit) = 1 from map_one u).symm
        · apply int_hom_ext
          simpa using hx
    · constructor
      · intro h
        apply (injective_iff_map_eq_one f).mpr
        intro x hx
        have hs : f.comp (zpowersHom G x) =
            (1 : PUnit →* H).comp (1 : Multiplicative ℤ →* PUnit) := by
          apply int_hom_ext
          simpa using hx
        obtain ⟨l, hl, _⟩ := h _ _ hs
        simpa using (DFunLike.congr_fun hl (Multiplicative.ofAdd 1)).symm
      · intro hi u v he
        refine ⟨1, ?_, ?_⟩
        · apply MonoidHom.ext
          intro z
          apply hi
          simpa using (DFunLike.congr_fun he z).symm
        · apply MonoidHom.ext
          intro z
          cases z
          simp only [MonoidHom.comp_apply, MonoidHom.one_apply, map_one]
          exact (show v (1 : PUnit) = 1 from map_one v).symm
  · intro G _
    constructor
    · intro h x y
      let u : FreeGroup Bool →* G := FreeGroup.lift fun b => if b then y else x
      have hc : (1 : G →* PUnit).comp u =
          (1 : Abelianization (FreeGroup Bool) →* PUnit).comp Abelianization.of :=
        MonoidHom.ext fun _ => Subsingleton.elim _ _
      obtain ⟨l, hl, _⟩ := h u 1 hc
      have hx : l (Abelianization.of (FreeGroup.of false)) = x := by
        simpa [u] using DFunLike.congr_fun hl (FreeGroup.of false)
      have hy : l (Abelianization.of (FreeGroup.of true)) = y := by
        simpa [u] using DFunLike.congr_fun hl (FreeGroup.of true)
      rw [← hx, ← hy, ← map_mul, ← map_mul l, mul_comm]
    · intro h
      let : CommGroup G := { ‹Group G› with mul_comm := h }
      intro u v _
      refine ⟨Abelianization.lift u, ?_, MonoidHom.ext fun _ => Subsingleton.elim _ _⟩
      exact MonoidHom.ext fun z => Abelianization.lift_apply_of u z

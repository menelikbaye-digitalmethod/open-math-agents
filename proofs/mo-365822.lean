import OMAStatements.S_mo_365822
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_365822.main := by
  intro k A B K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p m q
  classical
  -- the maps
  set Q : Fin m → (B →ₐ[k] k) := fun i => (q i).1 with hQ
  have hQinj : Function.Injective Q := fun i j h => q.injective (Subtype.ext h)
  have hQA : ∀ i a, Q i (algebraMap A B a) = p a := fun i a => (q i).2 a
  -- distinct elements of k
  let e : Fin m → k := fun i => (Infinite.natEmbedding k) i.val
  have he : Function.Injective e := by
    intro i j h
    exact Fin.ext ((Infinite.natEmbedding k).injective h)
  -- kernels
  let I : Fin m → Ideal B := fun i => RingHom.ker (Q i).toRingHom
  have hsurj : ∀ i, Function.Surjective (Q i).toRingHom := by
    intro i c
    exact ⟨algebraMap k B c, by simp⟩
  have hmax : ∀ i, (I i).IsMaximal := fun i => RingHom.ker_isMaximal_of_surjective _ (hsurj i)
  have hcop : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    have := hmax i
    have := hmax j
    apply Ideal.isCoprime_of_isMaximal
    intro hI
    apply hij
    apply hQinj
    ext b
    have hb : b - algebraMap k B (Q i b) ∈ I i := by
      simp [I, RingHom.mem_ker]
    rw [hI] at hb
    simp only [I, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hb
    exact (sub_eq_zero.mp hb).symm
  obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal hcop (fun i => algebraMap k B (e i))
  have hQr : ∀ i, Q i r = e i := by
    intro i
    have := hr i
    simp only [I, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at this
    exact sub_eq_zero.mp this
  have hint : IsIntegral A r := Algebra.IsIntegral.isIntegral r
  set f : Polynomial k := (minpoly A r).map (p : A →+* k) with hf
  have hmon : f.Monic := (minpoly.monic hint).map _
  have hroot : ∀ i, f.IsRoot (e i) := by
    intro i
    have hp : (p : A →+* k) = ((Q i).toRingHom).comp (algebraMap A B) := by
      ext a; simp [hQA]
    rw [Polynomial.IsRoot, hf, Polynomial.eval_map, hp, ← hQr i]
    have h0 : Polynomial.eval₂ (algebraMap A B) r (minpoly A r) = 0 := minpoly.aeval A r
    have := Polynomial.hom_eval₂ (minpoly A r) (algebraMap A B) ((Q i).toRingHom) r
    rw [h0, map_zero] at this
    exact this.symm
  have hsub : Finset.univ.image e ⊆ f.roots.toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hmon.ne_zero]
    exact hroot i
  have h1 : m = (Finset.univ.image e).card := by
    rw [Finset.card_image_of_injective _ he]; simp
  have h2 : f.natDegree = (minpoly K (algebraMap B L r)).natDegree := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions K L hint, hf,
      (minpoly.monic hint).natDegree_map, (minpoly.monic hint).natDegree_map]
  have h3 : (minpoly K (algebraMap B L r)).natDegree ≤ Module.finrank K L := minpoly.natDegree_le _
  calc m = (Finset.univ.image e).card := h1
    _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ ≤ Module.finrank K L := h2 ▸ h3

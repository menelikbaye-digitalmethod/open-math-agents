import OMAStatements.S_mo_160889

open Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_160889.main := by
  intro p hp D _ hDinf _
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let b := Module.Basis.ofVectorSpace (ZMod p) D
  let ι := Module.Basis.ofVectorSpaceIndex (ZMod p) D
  have hι_inf : Infinite ι := by
    by_contra hnot
    have : Finite ι := not_infinite_iff_finite.mp hnot
    have : Fintype ι := Fintype.ofFinite ι
    have : Finite D := Finite.of_equiv (ι → ZMod p) b.equivFun.toEquiv.symm
    exact not_finite D
  have : Infinite ι := hι_inf
  have : Nonempty ι := inferInstance
  have hcardD : #D = #ι := by
    have h1 : #D = #(ι →₀ ZMod p) := Cardinal.mk_congr b.repr.toEquiv
    rw [h1, Cardinal.mk_finsupp_of_infinite]
    have hfin : #(ZMod p) < ℵ₀ := Cardinal.lt_aleph0_of_finite (ZMod p)
    have hinf : ℵ₀ ≤ #ι := Cardinal.aleph0_le_mk ι
    exact max_eq_left (hfin.le.trans hinf)
  have hcardDual : #D < #(D →ₗ[ZMod p] ZMod p) := by
    have h1 : #(ι → ZMod p) = #(D →ₗ[ZMod p] ZMod p) :=
      Cardinal.mk_congr (b.constr (ZMod p)).toEquiv
    rw [← h1, hcardD, Cardinal.mk_arrow]
    simp only [Cardinal.lift_id]
    have h2le : (2 : Cardinal) ≤ #(ZMod p) := by
      rw [Cardinal.mk_fintype, ZMod.card p]
      exact_mod_cast hp.out.two_le
    exact (Cardinal.cantor #ι).trans_le (Cardinal.power_le_power_right h2le)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let h : D →ₗ[ZMod p] ZMod p := b.coord i₀
  have h_bi0 : h (b i₀) = 1 := by
    simp [h]
  let Φ : D → (D →ₗ[ZMod p] ZMod p) := fun c =>
    { toFun := fun z => h (c * z)
      map_add' := fun x y => by rw [mul_add, map_add]
      map_smul' := fun r x => by
        simp only [RingHom.id_apply]
        rw [Algebra.mul_smul_comm, map_smul] }
  have hnot_surj : ¬ Function.Surjective Φ := by
    intro hsurj
    exact not_le_of_gt hcardDual (Cardinal.mk_le_of_surjective hsurj)
  have hnot_all : ¬ ∀ g, ∃ c, Φ c = g := hnot_surj
  push Not at hnot_all
  obtain ⟨g, hg⟩ := hnot_all
  let φ : (D × D) →ₗ[ZMod p] ZMod p :=
    g.comp (LinearMap.fst (ZMod p) D D) + h.comp (LinearMap.snd (ZMod p) D D)
  refine ⟨LinearMap.ker φ, ?_, ?_⟩
  · have hsurj_φ : Function.Surjective φ := by
      intro r
      refine ⟨r • (0, b i₀), ?_⟩
      rw [map_smul]
      simp [φ, h_bi0]
    have heq := (φ.quotKerEquivOfSurjective hsurj_φ).finrank_eq
    rw [heq]
    exact Module.finrank_self (ZMod p)
  · intro U hU
    rw [Submodule.eq_bot_iff]
    intro z hz
    by_contra hzne
    have hkill : ∀ a : D, g (a * z.1) + h (a * z.2) = 0 := by
      intro a
      have haz : a • z ∈ U := U.smul_mem a hz
      have hmem : a • z ∈ LinearMap.ker φ := hU (a • z) haz
      simpa [φ, LinearMap.mem_ker] using hmem
    by_cases hx : z.1 = 0
    · have hy : z.2 ≠ 0 := by
        intro hy0
        apply hzne
        ext <;> assumption
      have h0 := hkill (b i₀ * z.2⁻¹)
      rw [hx, mul_zero, map_zero, zero_add, mul_assoc, inv_mul_cancel₀ hy, mul_one, h_bi0] at h0
      exact one_ne_zero h0
    · apply hg (-(z.2 * z.1⁻¹))
      ext w
      have h0 := hkill (w * z.1⁻¹)
      have h1 : w * z.1⁻¹ * z.1 = w := by
        rw [mul_assoc, inv_mul_cancel₀ hx, mul_one]
      rw [h1] at h0
      have h2 : -(z.2 * z.1⁻¹) * w = -(w * z.1⁻¹ * z.2) := by ring
      show h (-(z.2 * z.1⁻¹) * w) = g w
      rw [h2, map_neg]
      exact (eq_neg_of_add_eq_zero_left h0).symm

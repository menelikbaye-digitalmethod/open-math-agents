import OMAStatements.S_mo_275274
import Mathlib

open Polynomial Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_275274.main := by
  intro A _ _ _ q
  set n := Fintype.card A with hndef
  have hn : 0 < n := Fintype.card_pos
  set s : ℂ := ((Real.sqrt n : ℝ) : ℂ) with hsdef
  have hs2 : s * s = (n : ℂ) := by
    rw [hsdef, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp
  have hs : s ≠ 0 := by
    intro h
    rw [h, zero_mul] at hs2
    exact (Nat.cast_ne_zero.mpr hn.ne') hs2.symm
  set F := OMA.S_mo_275274.fourier q with hF
  let chi : A → AddChar A ℂ := fun c =>
    { toFun := fun b => q b c
      map_zero_eq_one' := by simp
      map_add_eq_mul' := by intro x y; simp }
  let τ : A → A := fun c => q.symm (chi c)
  have hτ : ∀ b c, q b c = q (τ c) b := by
    intro b c
    simp [τ, chi]
  have hτinj : Function.Injective τ := by
    intro c c' h
    have h1 : ∀ b, q b c = q b c' := by
      intro b; rw [hτ, hτ b c', h]
    have h2 : ∀ ψ : AddChar A ℂ, ψ (c - c') = 1 := by
      intro ψ
      have e := h1 (q.symm ψ)
      simp only [AddEquiv.apply_symm_apply] at e
      have hne : ψ c' ≠ 0 := by
        intro h0
        have := ψ.map_add_eq_mul c' (-c')
        rw [h0, zero_mul, add_neg_cancel, AddChar.map_zero_eq_one] at this
        exact one_ne_zero this
      have := ψ.map_add_eq_mul (c - c') c'
      rw [sub_add_cancel, e] at this
      exact (mul_eq_right₀ hne).mp this.symm
    by_contra hne
    have := (AddChar.exists_apply_ne_zero (a := c - c')).mpr (sub_ne_zero.mpr hne)
    obtain ⟨ψ, hψ⟩ := this
    exact hψ (h2 ψ)
  have hρinj : Function.Injective (fun c => -τ c) := by
    intro c c' h
    exact hτinj (neg_injective h)
  let σ : Equiv.Perm A := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hρinj)
  have hF2 : F ^ 2 = (σ⁻¹ : Equiv.Perm A).permMatrix ℂ := by
    ext a c
    rw [pow_two, Matrix.mul_apply]
    have e1 : ∀ b, F a b * F b c = q (a + τ c) b / (s * s) := by
      intro b
      show q a b / s * (q b c / s) = _
      rw [hτ b c, map_add, AddChar.add_apply]
      ring
    simp_rw [e1, ← Finset.sum_div, AddChar.sum_eq_ite, hs2]
    change _ = (σ⁻¹ : Equiv.Perm A).toPEquiv.toMatrix a c
    rw [PEquiv.toMatrix_apply]
    simp only [Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
    have key : (q (a + τ c) = 0) ↔ ((σ⁻¹ : Equiv.Perm A) a = c) := by
      rw [AddEquiv.map_eq_zero_iff, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
      simp only [σ, Equiv.ofBijective_apply]
      constructor
      · intro h; exact eq_neg_of_add_eq_zero_left h
      · intro h; rw [h]; exact neg_add_cancel _
    by_cases h : (σ⁻¹ : Equiv.Perm A) a = c
    · rw [if_pos (key.mpr h), if_pos h]
      exact div_self (Nat.cast_ne_zero.mpr hn.ne')
    · rw [if_neg (fun h' => h (key.mp h')), if_neg h, zero_div]
  set N := Fintype.card (Equiv.Perm A) with hN
  have hFN : F ^ (2 * N) = 1 := by
    have e : (σ⁻¹ : Equiv.Perm A).permMatrix ℂ = Matrix.permMatrixHom (R := ℂ) σ := rfl
    rw [pow_mul, hF2, e, ← map_pow, pow_card_eq_one, map_one]
  have hNpos : 0 < 2 * N := by
    have : 0 < N := Fintype.card_pos
    omega
  have hN' : 2 * N = 2 * n.factorial := by rw [hN, Fintype.card_perm]
  -- roots are roots of unity
  have hroots : ∀ z ∈ F.charpoly.roots, z ^ (2 * N) = 1 := by
    intro z hz
    have hz' : (Matrix.scalar A z - F).det = 0 := by
      rw [← Matrix.eval_charpoly]
      exact (Polynomial.mem_roots'.mp hz).2
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz'
    have hFv : F *ᵥ v = z • v := by
      rw [Matrix.sub_mulVec, sub_eq_zero] at hv
      rw [← hv]
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
    have hk : ∀ k : ℕ, (F ^ k) *ᵥ v = z ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hFv, Matrix.mulVec_smul, ih, smul_smul, pow_succ]
        ring_nf
    have e := hk (2 * N)
    rw [hFN, Matrix.one_mulVec] at e
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hcon
      exact hv0 (funext fun i => by by_contra h; exact hcon ⟨i, h⟩)
    have ei := congrFun e i
    simp only [Pi.smul_apply, smul_eq_mul] at ei
    exact (mul_eq_right₀ hi).mp ei.symm
  have htr : F.trace = ∑ a, q a a / s := by
    simp [Matrix.trace, hF, OMA.S_mo_275274.fourier, hsdef, hndef]
  have hsub : F.charpoly.roots.toFinset ⊆ nthRootsFinset (2 * n.factorial) (1 : ℂ) := by
    intro z hz
    rw [Multiset.mem_toFinset] at hz
    rw [Polynomial.mem_nthRootsFinset (by rw [← hN']; exact hNpos), ← hN']
    exact hroots z hz
  have hsum : F.trace = ∑ z ∈ nthRootsFinset (2 * n.factorial) (1 : ℂ),
      (rootMultiplicity z F.charpoly : ℂ) * z := by
    rw [Matrix.trace_eq_sum_roots_charpoly, Finset.sum_multiset_count_of_subset _ _ hsub]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Polynomial.count_roots, nsmul_eq_mul]
  rw [← hsum, htr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  field_simp


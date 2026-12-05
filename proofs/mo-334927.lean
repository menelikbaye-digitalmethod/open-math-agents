import OMAStatements.S_mo_334927
import Mathlib

/-!
Proof for MathOverflow 334927.

A finite set is bounded. Conversely, let `A = ℂ[X]/I` with `I ≠ ⊤` and take a Noether
normalization `ℂ[Y_0, …, Y_(s-1)] → A` (injective and integral). If `s = 0`, every coordinate
function is integral over `ℂ`, so it takes finitely many values on the zero locus. If `s ≥ 1`,
lift the image of `Y_0` to a polynomial `h`; for every `c ∈ ℂ` the maximal ideal of the point
`(c, 0, …, 0)` lies under a maximal ideal of `A` (lying over), which by the Nullstellensatz is a
point `x` of the zero locus with `h x = c`. So `h` is unbounded on the zero locus, which is
impossible on a bounded set since `h` is continuous.
-/

open MvPolynomial

private theorem key_unbounded {n s : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (g : MvPolynomial (Fin (s + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ I)
    (hinj : Function.Injective g) (hint : g.IsIntegral) :
    ∃ h : MvPolynomial (Fin n) ℂ, ∀ c : ℂ, ∃ x ∈ zeroLocus ℂ I, eval x h = c := by
  obtain ⟨h, hh⟩ := Ideal.Quotient.mk_surjective (g (X 0))
  refine ⟨h, fun c => ?_⟩
  let _ : Algebra (MvPolynomial (Fin (s + 1)) ℂ) (MvPolynomial (Fin n) ℂ ⧸ I) :=
    g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin (s + 1)) ℂ) (MvPolynomial (Fin n) ℂ ⧸ I) :=
    ⟨fun a => hint a⟩
  set pt : Fin (s + 1) → ℂ := fun j => if j = 0 then c else 0
  set P : Ideal (MvPolynomial (Fin (s + 1)) ℂ) := vanishingIdeal ℂ {pt}
  have hker : RingHom.ker (algebraMap (MvPolynomial (Fin (s + 1)) ℂ)
      (MvPolynomial (Fin n) ℂ ⧸ I)) ≤ P := by
    intro f hf
    rw [RingHom.mem_ker] at hf
    have : f = 0 := hinj (by rw [map_zero]; exact hf)
    rw [this]; exact P.zero_mem
  obtain ⟨Q, hQmax, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral P hker
  set Q' := Q.comap (Ideal.Quotient.mk I)
  have hQ'max : Q'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨x, hx⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hQ'max
  refine ⟨x, ?_, ?_⟩
  · rw [mem_zeroLocus_iff]
    intro p hp
    have : p ∈ Q' := by
      show Ideal.Quotient.mk I p ∈ Q
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hp]; exact Q.zero_mem
    rw [hx, mem_vanishingIdeal_singleton_iff] at this
    exact this
  · have hm : X 0 - C c ∈ P := by
      rw [mem_vanishingIdeal_singleton_iff]; simp [pt]
    rw [← hQ, Ideal.mem_comap] at hm
    have hmem : h - C c ∈ Q' := by
      show Ideal.Quotient.mk I (h - C c) ∈ Q
      convert hm using 1
      rw [RingHom.algebraMap_toAlgebra, map_sub, map_sub, hh]
      congr 1
      show _ = g (C c)
      have e1 : (C c : MvPolynomial (Fin (s + 1)) ℂ) = algebraMap ℂ _ c := rfl
      rw [e1, AlgHom.commutes]
      rfl
    rw [hx, mem_vanishingIdeal_singleton_iff] at hmem
    simpa [sub_eq_zero] using hmem

private theorem finite_of_s0 {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (g : MvPolynomial (Fin 0) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ ⧸ I) (hint : g.IsIntegral) :
    (zeroLocus ℂ I).Finite := by
  set e := isEmptyAlgEquiv ℂ (Fin 0)
  have hg : g.toRingHom = (algebraMap ℂ (MvPolynomial (Fin n) ℂ ⧸ I)).comp
      (e : MvPolynomial (Fin 0) ℂ →+* ℂ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.coe_comp, Function.comp_apply]
      have e1 : (C r : MvPolynomial (Fin 0) ℂ) = algebraMap ℂ _ r := rfl
      rw [e1]
      simp only [e, RingHom.coe_coe, AlgEquiv.commutes]
      exact g.commutes r
    · intro i; exact i.elim0
  have hq : ∀ i : Fin n, ∃ q : Polynomial ℂ, q.Monic ∧
      Polynomial.aeval (X i : MvPolynomial (Fin n) ℂ) q ∈ I := by
    intro i
    obtain ⟨p, hpm, hp⟩ := hint (Ideal.Quotient.mk I (X i))
    refine ⟨p.map (e : MvPolynomial (Fin 0) ℂ →+* ℂ), hpm.map _, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have e2 : Ideal.Quotient.mk I (Polynomial.aeval (X i : MvPolynomial (Fin n) ℂ)
        (p.map (e : MvPolynomial (Fin 0) ℂ →+* ℂ))) =
        Polynomial.aeval (Ideal.Quotient.mkₐ ℂ I (X i)) (p.map (e : MvPolynomial (Fin 0) ℂ →+* ℂ)) :=
      (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℂ I) _ _).symm
    rw [e2, Polynomial.aeval_def, Polynomial.eval₂_map, ← hg]
    exact hp
  choose q hqm hqI using hq
  refine (Set.Finite.pi (t := fun i => {z : ℂ | (q i).IsRoot z}) fun i => ?_).subset ?_
  · exact (Polynomial.finite_setOfPred_isRoot (hqm i).ne_zero)
  · intro x hx
    rw [mem_zeroLocus_iff] at hx
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, true_implies]
    intro i
    have := hx _ (hqI i)
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X] at this
    simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this

private theorem final334927 : ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)),
    Bornology.IsBounded (MvPolynomial.zeroLocus ℂ I) ↔
      (MvPolynomial.zeroLocus ℂ I).Finite := by
  intro n I
  constructor
  · intro hb
    by_cases hI : I = ⊤
    · rw [hI, zeroLocus_top]; exact Set.finite_empty
    obtain ⟨s, -, g, hinj, hint⟩ := exists_integral_inj_algHom_of_quotient I hI
    rcases s with _ | s
    · exact finite_of_s0 I g hint
    · exfalso
      obtain ⟨h, hh⟩ := key_unbounded I g hinj hint
      obtain ⟨B, hB⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
        (MvPolynomial.continuous_eval h).continuousOn
      obtain ⟨x, hx, hxe⟩ := hh ((B + 1 : ℝ) : ℂ)
      have h1 := hB x (subset_closure hx)
      rw [hxe, Complex.norm_real, Real.norm_eq_abs] at h1
      have h2 := le_abs_self (B + 1)
      linarith
  · intro hf
    exact hf.isBounded

theorem OMA.solution : type_of% @OMA.S_mo_334927.main := final334927

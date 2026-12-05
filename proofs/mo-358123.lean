import OMAStatements.S_mo_358123
import Mathlib
open scoped ComplexConjugate
open OMA.S_mo_358123 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_358123.main := by
  constructor
  · constructor
    · apply top_unique
      intro z _
      exact ⟨algebraMap ℂ _ z, integrated₂.commutes z⟩
    · rintro ⟨e⟩
      let p : G₂ → ℂ := fun _ => 1
      let m : G₂ → ℂ := fun x => if x = 0 then 1 else -1
      have pos (z : ℂ) : 0 ≤ (conj z * z).re := by rw [Complex.conj_mul']; norm_cast; positivity
      have hp : Sph₂ p := by
        refine ⟨⟨rfl, by simp [p]⟩, ?_⟩
        intro a b
        convert pos (a+b) using 1 <;> simp [p, add_mul, mul_add] <;> ring
      have h10 : (1 : G₂) ≠ 0 := one_ne_zero
      have h11 : (1 : G₂) + 1 = 0 := by decide
      have hm : Sph₂ m := by
        refine ⟨⟨by simp [m], ?_⟩, ?_⟩
        · intro x y
          have hc (z : G₂) : z = 0 ∨ z = 1 := by decide +revert
          rcases hc x with rfl | rfl <;> rcases hc y with rfl | rfl <;> simp [m, h10, h11]
        · intro a b
          convert pos (a-b) using 1 <;> simp [m, h10, sub_mul, mul_sub] <;> ring
      have he (x y : ℂ →ₐ[ℂ] ℂ) : x = y := by
        apply AlgHom.ext
        intro z
        exact (x.commutes z).trans (y.commutes z).symm
      have h := e.symm.injective (he (e.symm ⟨p,hp⟩) (e.symm ⟨m,hm⟩))
      have hh := congrFun (congrArg Subtype.val h) (1 : G₂)
      norm_num [p,m,h10] at hh
  · intro G H _ _ _ _ _ _ K κ _ μ _ τ T hT s
    have hnorm (f : G → ℂ) (hf : SphericalPD K κ f) (x : G) : ‖f x‖ ≤ 1 := by
      obtain ⟨_, h1, _, _, hi, hp⟩ := hf
      have hh := hp 2 ![1, x] ![1, -conj (f x)]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        inv_one, one_mul, mul_one, inv_mul_cancel, h1, hi, map_one, map_neg,
        Complex.conj_conj] at hh
      have hs : 0 ≤ (1 - conj (f x) * f x).re := by
        convert hh using 1 <;> ring
      rw [Complex.conj_mul', Complex.sub_re, Complex.one_re, ← Complex.ofReal_pow,
        Complex.ofReal_re] at hs
      nlinarith [norm_nonneg (f x)]
    have hb : ∀ r ∈ s, r ≤ 1 := by
      rintro r ⟨f,hf,rfl⟩
      simpa [pairing] using (norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := 1)
        (Filter.Eventually.of_forall (hnorm f hf)))
    have hmem : 1 ∈ s := by
      refine ⟨fun _ => 1, ?_, by simp [pairing]⟩
      refine ⟨continuous_const, rfl, by simp, by simp, by simp, ?_⟩
      intro n g c
      simp only [mul_one]
      have hsum : (∑ i, ∑ j, conj (c i) * c j) = conj (∑ i, c i) * (∑ j, c j) := by
        simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hsum, Complex.conj_mul']
      norm_cast
      positivity
    have hs : sSup s = 1 := le_antisymm (csSup_le ⟨1,hmem⟩ hb) (le_csSup ⟨1,hb⟩ hmem)
    refine ⟨hs, ?_⟩
    rw [hs]
    apply T.opNorm_le_bound zero_le_one
    intro v
    rw [hT v]
    simpa using (norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => τ x v) (C := ‖v‖)
      (Filter.Eventually.of_forall fun x => le_of_eq ((τ x).norm_map v)))

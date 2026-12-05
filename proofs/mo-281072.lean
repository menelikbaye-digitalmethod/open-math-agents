import OMAStatements.S_mo_281072
import Mathlib

open OMA.S_mo_281072

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281072.main) := by
  classical
  intro h
  let f : Chart ℝ 2 →ₐ[ℝ] ℝ := MvPolynomial.aeval (fun _ => 0)
  let g : Chart ℝ 2 →ₐ[ℝ] ℂ := MvPolynomial.aeval (fun j => if j = 0 then Complex.I else 0)
  have hf : Function.Surjective f := fun r => ⟨MvPolynomial.C r, MvPolynomial.aeval_C _ _⟩
  have hg : Function.Surjective g := by
    intro z
    refine ⟨MvPolynomial.C z.re + MvPolynomial.C z.im * MvPolynomial.X 0, ?_⟩
    simpa [g] using Complex.re_add_im z
  have hm := RingHom.ker_isMaximal_of_surjective f hf
  have hn := RingHom.ker_isMaximal_of_surjective g hg
  let p : PrimeSpectrum (Chart ℝ 2) := ⟨RingHom.ker f, hm.isPrime⟩
  let q : PrimeSpectrum (Chart ℝ 2) := ⟨RingHom.ker g, hn.isPrime⟩
  have E := h ℝ 2 (by decide) {p} {q}
    (by simpa using (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).2 hm)
    (by simpa using (PrimeSpectrum.isClosed_singleton_iff_isMaximal q).2 hn) (by simp)
  have hp : vanishing {p} = RingHom.ker f := by simp [vanishing, p]
  have hq : vanishing {q} = RingHom.ker g := by simp [vanishing, q]
  rw [hp, hq] at E
  obtain ⟨a⟩ := E
  let u := RingHom.quotientKerEquivOfSurjective (f := f.toRingHom) hf
  let v := RingHom.quotientKerEquivOfSurjective (f := g.toRingHom) hg
  let b : ℂ ≃+* ℝ := (v.symm.trans a.symm.toRingEquiv).trans u
  have hb := congrArg b Complex.I_mul_I
  simp only [map_mul, map_neg, map_one] at hb
  nlinarith [sq_nonneg (b Complex.I)]

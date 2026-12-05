import FormalConjectures.Wikipedia.WallSunSun

/-! # The discriminant of a squarefree quadratic field when d is not 1 mod 4 -/
-- Credit: @aquatulip

namespace OMA.QNotOne
open QuadraticAlgebra NumberField

variable {d : ℤ} [Fact (Squarefree d)] [Fact (d ≠ 1)]
abbrev K (d : ℤ) := QuadraticAlgebra ℚ (d : ℚ) 0

theorem tr (x : K d) : Algebra.trace ℚ (K d) x = 2 * x.re := by
  rw [Algebra.trace_eq_matrix_trace (basis _ _), Matrix.trace_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, basis]
  ring

theorem int_of_alg {q : ℚ} (h : IsIntegral ℤ (algebraMap ℚ (K d) q)) :
    ∃ z : ℤ, (z : ℚ) = q := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (algebraMap ℚ (K d)).injective).mp h)
  exact ⟨z, by simpa using hz⟩

theorem alg_eq (q : ℚ) : algebraMap ℚ (K d) q = ⟨q, 0⟩ := by
  rw [Algebra.algebraMap_eq_smul_one]; ext <;> simp

theorem main (hd₄ : ¬ d ≡ 1 [ZMOD 4]) : NumberField.discr (K d) = 4 * d := by
  let b := (integralBasis (K d)).reindex ((integralBasis (K d)).indexEquiv (basis (d : ℚ) 0))
  let v : Fin 2 → K d := ![1, QuadraticAlgebra.omega]
  have hv (j : Fin 2) : IsIntegral ℤ (v j) := by
    fin_cases j
    · exact isIntegral_one
    · refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
      change IsIntegral ℤ ((QuadraticAlgebra.omega : K d) ^ 2)
      have hsq : (QuadraticAlgebra.omega : K d) ^ 2 = algebraMap ℤ (K d) d := by
        ext <;> simp [sq]
      rw [hsq]; exact isIntegral_algebraMap
  let M := b.toMatrix v
  have hi (i j : Fin 2) : IsIntegral ℤ (M i j) := by
    let a : 𝓞 (K d) := ⟨v j, hv j⟩
    change IsIntegral ℤ (b.repr (algebraMap (𝓞 (K d)) (K d) a) i)
    rw [Module.Basis.repr_reindex_apply, integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.det hi)
  have hd_v : Algebra.discr ℚ v = 4 * (d : ℚ) := by
    simp [Algebra.discr_def, Matrix.det_fin_two, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, tr, v]
    ring
  have hmul : 4 * d = n ^ 2 * NumberField.discr (K d) := by
    have h := Algebra.discr_of_matrix_vecMul b M
    rw [b.toMatrix_map_vecMul v, hd_v, ← hn] at h
    simp only [b, Module.Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr] at h
    change (4 * d : ℚ) = (n : ℚ) ^ 2 * (NumberField.discr (K d) : ℚ) at h
    exact_mod_cast h
  have hb_int (i : Fin 2) : IsIntegral ℤ (b i) := by
    simp only [b, Module.Basis.coe_reindex, Function.comp_apply, integralBasis_apply]
    exact (RingOfIntegers.basis (K d) _).2
  set x := b 0
  set y := b 1
  have hx : IsIntegral ℤ x := hb_int 0
  have hy : IsIntegral ℤ y := hb_int 1
  have hsx : IsIntegral ℤ (star x) := hx.map (starRingEnd (K d)).toIntAlgHom
  have hsy : IsIntegral ℤ (star y) := hy.map (starRingEnd (K d)).toIntAlgHom
  have hxy : IsIntegral ℤ (x * star y) := hx.mul hsy
  obtain ⟨t, ht⟩ := int_of_alg (d := d) (q := QuadraticAlgebra.trace (x * star y)) (by
    rw [show algebraMap ℚ (K d) (QuadraticAlgebra.trace (x * star y)) =
        x * star y + star (x * star y) by rw [alg_eq]; ext <;> simp [trace_def] <;> ring]
    exact hxy.add (hxy.map (starRingEnd (K d)).toIntAlgHom))
  obtain ⟨nx, hnx⟩ := int_of_alg (d := d) (q := QuadraticAlgebra.norm x) (by
    rw [show algebraMap ℚ (K d) (QuadraticAlgebra.norm x) = x * star x by
      rw [alg_eq]; ext <;> simp [norm_def] <;> ring]
    exact hx.mul hsx)
  obtain ⟨ny, hny⟩ := int_of_alg (d := d) (q := QuadraticAlgebra.norm y) (by
    rw [show algebraMap ℚ (K d) (QuadraticAlgebra.norm y) = y * star y by
      rw [alg_eq]; ext <;> simp [norm_def] <;> ring]
    exact hy.mul hsy)
  have hD : NumberField.discr (K d) = t ^ 2 - 4 * nx * ny := by
    have hDq : (NumberField.discr (K d) : ℚ) = Algebra.discr ℚ b := by
      simp only [b, Module.Basis.coe_reindex, Algebra.discr_reindex, ← NumberField.coe_discr]
    have hident : Algebra.discr ℚ b =
        (QuadraticAlgebra.trace (x * star y)) ^ 2 -
          4 * QuadraticAlgebra.norm x * QuadraticAlgebra.norm y := by
      simp only [Algebra.discr_def, Matrix.det_fin_two, Algebra.traceMatrix_apply,
        Algebra.traceForm_apply, tr, trace_def, norm_def]
      change (2 * (x * x).re) * (2 * (y * y).re) - (2 * (x * y).re) * (2 * (y * x).re) = _
      simp
      ring
    rw [← hDq, ← ht, ← hnx, ← hny] at hident
    exact_mod_cast hident
  have hsf : Squarefree d := Fact.out
  by_cases h2n : (2 : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := h2n
    have hd_eq : d = m ^ 2 * NumberField.discr (K d) := by linarith
    have hum : IsUnit m := hsf m ⟨_, by simpa [sq] using hd_eq⟩
    have hm1 : m ^ 2 = 1 := by simpa [sq] using Int.isUnit_mul_self hum
    have hdt : d = t ^ 2 - 4 * nx * ny := by rw [hd_eq, hm1, one_mul, hD]
    rcases Int.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hu2 : IsUnit (2 : ℤ) := hsf 2 ⟨k ^ 2 - nx * ny, by linarith⟩
      rcases Int.isUnit_iff.mp hu2 with h | h <;> omega
    · exact absurd (Int.modEq_iff_dvd.mpr ⟨-(k ^ 2 + k - nx * ny), by linarith⟩) hd₄
  · have hcop : IsCoprime (n ^ 2) 4 := by
      have h1 : IsCoprime n 2 := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
          h2n (Int.natCast_dvd.mpr h)).symm
      simpa [show (4 : ℤ) = 2 ^ 2 by norm_num] using h1.pow (m := 2) (n := 2)
    have hdvd : n ^ 2 ∣ d := hcop.dvd_of_dvd_mul_left ⟨NumberField.discr (K d), hmul⟩
    have hun : IsUnit n := hsf n (by simpa [sq] using hdvd)
    have hn1 : n ^ 2 = 1 := by simpa [sq] using Int.isUnit_mul_self hun
    rw [hn1, one_mul] at hmul
    exact hmul.symm

end OMA.QNotOne

theorem OMA.solution : type_of% @QuadraticAlgebra.discr_rat_of_not_modEq_one := by
  intro d _ _ hd₄
  exact OMA.QNotOne.main hd₄

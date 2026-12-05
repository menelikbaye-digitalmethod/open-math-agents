import OMAStatements.S_mo_65348

namespace MO65348

private abbrev E := Module.End ℚ (ℕ → ℚ)
private abbrev A := ℚ × E

private def rightShift : E where
  toFun g k := if k = 0 then 0 else g (k - 1)
  map_add' g h := by ext k; by_cases hk : k = 0 <;> simp [hk]
  map_smul' c g := by ext k; by_cases hk : k = 0 <;> simp [hk]

private def leftShift : E := LinearMap.funLeft ℚ ℚ (fun k : ℕ => k + 1)

private theorem left_right : leftShift * rightShift = 1 := by
  ext g k
  simp [leftShift, rightShift, LinearMap.funLeft]

private theorem right_left_ne : rightShift * leftShift ≠ 1 := by
  intro h
  have h0 := congrArg (fun F : E => F (fun _ => (1 : ℚ)) 0) h
  simp [rightShift, leftShift, LinearMap.funLeft] at h0

private instance : InvariantBasisNumber A := by
  rw [invariantBasisNumber_iff_matrix]
  intro n m f g hfg hgf
  let proj := RingHom.fst ℚ E
  simpa using Matrix.square_of_invertible (f.map proj) (g.map proj)
    (by rw [← Matrix.map_mul, hfg, Matrix.map_one] <;> simp)
    (by rw [← Matrix.map_mul, hgf, Matrix.map_one] <;> simp)

end MO65348

open MO65348 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65348.main) := by
  intro h
  let _ : IsStablyFiniteRing A := isStablyFiniteRing_iff_injective_of_surjective.mpr
    fun n f hf => (h A n f hf).1
  let e := (Matrix.uniqueRingEquiv (m := Fin 1) (A := A)).symm
  let _ : IsDedekindFiniteMonoid A := .of_injective e.toRingHom e.injective
  have hf : ((1, leftShift) : A) * (1, rightShift) = 1 := by simp [left_right]
  exact right_left_ne (congrArg Prod.snd (mul_eq_one_comm.mp hf))

import OMAStatements.S_mo_295120
import Mathlib

open OMA.S_mo_295120

theorem OMA.solution : type_of% @OMA.S_mo_295120.main := by
  constructor
  · intro m dm r dr g z hr
    have hl (a b : ℝ) : HasDerivAt (fun s : ℝ => a+s*b) b 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a)
    have hn : HasDerivAt (fun s : ℝ => ∑ i, (m i+s*dm i)^2)
        (∑ i, 2*m i*dm i) 0 := by
      apply HasDerivAt.fun_sum (u := Finset.univ)
      intro i _
      have hi := (hl (m i) (dm i)).pow 2
      simpa only [Nat.reduceSub, Nat.cast_ofNat, zero_mul, add_zero, pow_one] using! hi
    have h := (hn.div ((hl r dr).const_mul 2) (by simpa using mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hr.ne')).add (((hl r dr).mul_const g).mul_const z)
    have h' : HasDerivAt (fun s : ℝ => energy (fun i => m i + s * dm i) (r+s*dr) g z)
      (((∑ i, 2*m i*dm i) * (2*r) - (∑ i, m i^2)*(2*dr))/(2*r)^2 + dr*g*z) 0 := by
      simpa only [zero_mul, add_zero] using! h
    convert h' using 1 <;> try rfl
    simp [Fin.sum_univ_three]
    field_simp [hr.ne']
    <;> ring
  · intro v vt dρ dp dz D ρ ρt g hρ
    have h (i : Fin 3) : momentumRhs v (fun j => ρ*v j) ρ D
            (fun j k => dρ j * v k + ρ * D j k)
            (fun k => g*dz k - ∑ j, v j * D k j) dp i =
          -(∑ j, v j * dρ j) * v i + ρ * (-(∑ j, v j * D j i) - g*dz i) - dp i := by
      simp [momentumRhs, Fin.sum_univ_three]
      ring
    have hrot (i : Fin 3) : -dp i / ρ - ((∑ j, v j * D i j) + g*dz i) +
          ∑ j, v j * (D i j - D j i) =
          -dp i / ρ - (∑ j, v j * D j i) - g*dz i := by
      simp [Fin.sum_univ_three]
      ring
    constructor
    · rintro ⟨hd, ht, he⟩
      refine ⟨hd, ht, fun i => ?_⟩
      rw [hrot]
      have hh := he i
      rw [h, ← ht] at hh
      apply (mul_right_inj' hρ.ne').mp
      field_simp [hρ.ne']
      linarith
    · rintro ⟨hd, ht, he⟩
      refine ⟨hd, ht, fun i => ?_⟩
      rw [h, ← ht, he i, hrot]
      field_simp [hρ.ne']
      <;> ring

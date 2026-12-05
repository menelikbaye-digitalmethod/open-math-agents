import OMAStatements.S_mo_419750

open OMA.S_mo_419750
open scoped ValuativeRel Pointwise

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_419750.main := by
  intro K _ _ _ _ π hπ
  classical
  have hp : (π : K) ≠ 0 := fun h => hπ.ne_zero (Subtype.ext h)
  have hw : (reflection (π : K)).det = 1 := by
    simp [reflection, Matrix.det_fin_three, hp]
  ext M
  constructor
  · rintro (⟨hd, u, rfl⟩ | ⟨_, ⟨L, ⟨hl, u, rfl⟩, _, rfl, rfl⟩, R, ⟨hr, v, rfl⟩, rfl⟩)
    · refine ⟨hd, !![u 0 0, u 0 1, π * u 0 2; u 1 0, u 1 1, u 1 2; u 2 0, u 2 1, u 2 2], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [shape, hp]
    · refine ⟨by simp [Matrix.det_mul, hl, hr, hw], ?_⟩
      refine ⟨!![
        π*u 0 2*v 0 0 + π*u 0 1*v 1 0 - u 0 0*v 2 0,
        π*u 0 2*v 0 1 + u 0 1*v 1 1 - u 0 0*v 2 1,
        π*π*u 0 2*v 0 2 + π*u 0 1*v 1 2 - u 0 0*v 2 2;
        u 1 2*v 0 0 + u 1 1*v 1 0 - u 1 0*v 2 0,
        π*u 1 2*v 0 1 + u 1 1*v 1 1 - π*u 1 0*v 2 1,
        π*u 1 2*v 0 2 + u 1 1*v 1 2 - u 1 0*v 2 2;
        u 2 2*v 0 0 + π*u 2 1*v 1 0 - u 2 0*v 2 0,
        u 2 2*v 0 1 + u 2 1*v 1 1 - u 2 0*v 2 1,
        π*u 2 2*v 0 2 + π*u 2 1*v 1 2 - u 2 0*v 2 2], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [shape, reflection, Matrix.mul_apply, Fin.sum_univ_three] <;>
        field_simp <;> ring
  · rintro ⟨hd, u, rfl⟩
    by_cases hc : π ∣ u 0 2
    · obtain ⟨v, hv⟩ := hc
      left
      refine ⟨hd, !![u 0 0, u 0 1, v; u 1 0, u 1 1, u 1 2; u 2 0, u 2 1, u 2 2], ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [shape, hv, hp]
    · right
      have hu : IsUnit (u 0 2) := by
        by_contra hn
        have hm : u 0 2 ∈ IsLocalRing.maximalIdeal (𝒪[K]) := hn
        rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
        exact hc hm
      obtain ⟨c, hcu⟩ := hu
      let t := u 2 2 * ↑c⁻¹
      have ht : (t : K) * (u 0 2 : K) = u 2 2 := by
        have h : t * u 0 2 = u 2 2 := by simp [t, ← hcu, mul_assoc]
        exact_mod_cast h
      let l : Matrix (Fin 3) (Fin 3) 𝒪[K] := !![1,0,0;0,1,0;t,0,1]
      let r : Matrix (Fin 3) (Fin 3) 𝒪[K] :=
        !![u 2 0 - t*u 0 0, u 2 1 - t*u 0 1, 0;
           u 1 0, u 1 1, u 1 2; -u 0 0, -u 0 1, -u 0 2]
      have hl : (shape π false l).det = 1 := by simp [shape, l, Matrix.det_fin_three]
      have fac : shape π false l * reflection (π : K) * shape π false r = shape π true u := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [shape, l, r, reflection, Matrix.mul_apply, Fin.sum_univ_three] <;>
          field_simp <;> ring <;> exact ht
      have hr := congrArg Matrix.det fac
      rw [Matrix.det_mul, Matrix.det_mul, hl, hw, one_mul, one_mul, hd] at hr
      exact ⟨_, ⟨_, ⟨hl, l, rfl⟩, _, rfl, rfl⟩, _, ⟨hr, r, rfl⟩, fac⟩

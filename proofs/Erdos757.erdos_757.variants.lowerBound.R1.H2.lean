import OMAReductions.R_Erdos757_erdos_757_variants_lowerBound_R1

/-! A rational linear functional separates the finitely many distinct differences.
Multiplying it by the common denominator of its values on the original set
gives the required integer-valued restriction. -/

open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos757_erdos_757_variants_lowerBound_R1.H2 := by
  classical
  intro A hA
  let D := A - A
  have hD : D.Finite := hA.sub hA
  let T := (D - D) \ ({0} : Set ℝ)
  have hT : T.Finite := (hD.sub hD).subset Set.diff_subset
  letI : Finite T := hT.to_subtype
  have hn (i : T) : (i : ℝ) ≠ 0 := by simpa using i.property.2
  obtain ⟨g, hg⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) (fun i : T => (i : ℝ)) hn
  let d : ℕ := ∏ x ∈ hA.toFinset, (g x).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (g x).den_nz
  let f : ℝ →+ ℝ :=
    { toFun := fun x => (((d : ℚ) * g x : ℚ) : ℝ)
      map_zero' := by simp
      map_add' := by intros; simp [mul_add] }
  refine ⟨f, ?_, ?_⟩
  · intro x hx y hy he
    by_contra hxy
    have hmem : x - y ∈ T := ⟨Set.sub_mem_sub hx hy, by simpa using sub_ne_zero.mpr hxy⟩
    have hne := hg ⟨x-y, hmem⟩
    change (((d : ℚ) * g x : ℚ) : ℝ) = (((d : ℚ) * g y : ℚ) : ℝ) at he
    have eq : (d : ℚ) * g x = (d : ℚ) * g y := by exact_mod_cast he
    have eg : g x = g y := mul_left_cancel₀ (by exact_mod_cast hd : (d : ℚ) ≠ 0) eq
    exact hne (by change g (x-y) = 0; rw [map_sub, eg, sub_self])
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ : (g x).den ∣ d := Finset.dvd_prod_of_mem
      (fun a => (g a).den) (hA.mem_toFinset.mpr hx)
    refine ⟨(k : ℤ) * (g x).num, ?_⟩
    have hq : (d : ℚ) * g x = (k : ℚ) * ((g x).num : ℚ) := by
      rw [hk, Nat.cast_mul, mul_comm ((g x).den : ℚ), mul_assoc, Rat.den_mul_eq_num]
    change (((k : ℤ) * (g x).num : ℤ) : ℝ) = (((d : ℚ) * g x : ℚ) : ℝ)
    rw [hq]
    push_cast
    rfl

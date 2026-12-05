import OMAStatements.S_mo_444974

open OMA.S_mo_444974

private theorem noHigherRank {K L : Type*} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    [Archimedean L] (v : K → L) : ¬ HigherRank v := by
  rintro ⟨x, y, hx, _, hy⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (v y) hx
  exact hn.not_gt (hy n)

private theorem ordinaryAbs (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    OrderedAbsoluteValue (abs : K → K) ∧ ¬ Ultrametric (abs : K → K) := by
  constructor
  · exact ⟨abs_nonneg, fun _ => abs_eq_zero, abs_one, abs_mul, abs_add_le⟩
  · intro h
    have h' := h (1 : K) 1
    have hp : (0 : K) ≤ 1 + 1 := by positivity
    rw [abs_of_nonneg hp, abs_one, max_self] at h'
    exact (lt_add_of_pos_right (1 : K) zero_lt_one).not_ge h'

private theorem hyperrealHigherRank : HigherRank (abs : Hyperreal → Hyperreal) := by
  have hTwo : (1 : Hyperreal) < 2 := one_lt_two
  have hInf : (1 : Hyperreal) < Hyperreal.omega := by exact_mod_cast Hyperreal.coe_lt_omega 1
  refine ⟨2, Hyperreal.omega, ?_, ?_, ?_⟩
  · simpa only [abs_of_pos (zero_lt_one.trans hTwo)] using hTwo
  · simpa only [Hyperreal.abs_omega] using hInf
  · intro n
    rw [abs_of_pos (zero_lt_one.trans hTwo), Hyperreal.abs_omega]
    have h := Hyperreal.coe_lt_omega ((2 : ℝ) ^ n)
    change Hyperreal.coeRingHom ((2 : ℝ) ^ n) < Hyperreal.omega at h
    rw [map_pow, map_ofNat] at h
    exact h

theorem OMA.solution : type_of% @OMA.S_mo_444974.main := by
  refine ⟨?_, ?_, hyperrealHigherRank⟩
  · intro K L _ _ _ _ v
    exact noHigherRank v
  · intro K _ _ _
    exact ordinaryAbs K

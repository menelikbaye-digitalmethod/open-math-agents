import OMAStatements.S_mo_144873

open OMA.S_mo_144873

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144873.main) := by
  classical
  intro allFlat
  let C := fun k : ℕ => ZMod (2 ^ (k+1))
  let R := (k : ℕ) → C k
  let f : Fin 2 → R := ![2, 1]
  have hspan : Ideal.span (Set.range f) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨1, rfl⟩) isUnit_one
  let B := (i : Fin 2) → PowerSeries (Localization.Away (f i))
  letI alg : Algebra (PowerSeries R) B := (coverMap f).toAlgebra
  haveI flat : Module.Flat (PowerSeries R) B := (allFlat R 2 f hspan).flat
  let e : ℕ → R := fun n k => if n = k then 1 else 0
  let s : PowerSeries R := PowerSeries.mk e
  let proj (k : ℕ) := PowerSeries.map (Pi.evalRingHom C k)
  have hs (k : ℕ) : proj k s = PowerSeries.X ^ k := by
    apply PowerSeries.ext
    intro n
    simp [proj, s, e, PowerSeries.coeff_X_pow]
  have hr : IsSMulRegular (PowerSeries R) s := by
    intro a b hab
    apply PowerSeries.ext
    intro n
    funext k
    have hh := congrArg (proj k) hab
    change proj k (s * a) = proj k (s * b) at hh
    rw [map_mul, map_mul, hs] at hh
    exact congrArg (PowerSeries.coeff n) (PowerSeries.X_pow_mul_injective hh)
  have hn : Nontrivial (Localization.Away (f 0)) := by
    apply not_subsingleton_iff_nontrivial.mp
    rw [IsLocalization.subsingleton_iff (M := Submonoid.powers (f 0))]
    rintro ⟨n, hn⟩
    have hh := congrFun hn n
    change (2 : ZMod (2 ^ (n+1))) ^ n = 0 at hh
    rw [← Nat.cast_ofNat (R := ZMod (2 ^ (n+1))) (n := 2), ← Nat.cast_pow,
      ZMod.natCast_eq_zero_iff] at hh
    exact (Nat.not_dvd_of_pos_of_lt (by positivity) (show 2^n < 2^(n+1) by exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))) hh
  have hz : coverMap f s 0 = 0 := by
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff n (PowerSeries.map (algebraMap R (Localization.Away (f 0))) s) = _
    rw [PowerSeries.coeff_map, show PowerSeries.coeff n s = e n from PowerSeries.coeff_mk _ _]
    rw [map_zero, IsLocalization.map_eq_zero_iff (Submonoid.powers (f 0))]
    refine ⟨⟨(f 0)^(n+1), ⟨n+1, rfl⟩⟩, ?_⟩
    funext k
    change (2 : C k) ^ (n+1) * (if n = k then 1 else 0) = 0
    split_ifs with h
    · subst k
      rw [mul_one]
      exact_mod_cast ZMod.natCast_self (2^(n+1))
    · exact mul_zero _
  let b : B := Pi.single 0 1
  have heq : (coverMap f s) * b = (coverMap f s) * 0 := by
    funext i
    change coverMap f s i * b i = coverMap f s i * 0
    by_cases h : i = 0
    · subst i
      rw [hz, zero_mul, zero_mul]
    · rw [show b i = 0 from Pi.single_eq_of_ne h _]
  have hb : b = 0 := (@IsSMulRegular.of_flat (PowerSeries R) B _ _ alg flat s hr) heq
  have bad := congrFun hb 0
  change b 0 = 0 at bad
  have hb0 : b 0 = 1 := Pi.single_eq_same _ _
  exact one_ne_zero (hb0.symm.trans bad)

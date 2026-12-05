import OMAStatements.S_mo_330037
import Mathlib

open OMA.S_mo_330037

theorem OMA.four_pow (k : ℕ) : ∃ m : ℕ, 4 ^ (3 ^ k) = 1 + 3 ^ (k + 1) * m ∧ ¬ 3 ∣ m := by
  induction k with
  | zero => exact ⟨1, by norm_num, by norm_num⟩
  | succ k ih =>
    obtain ⟨m, hm, h3⟩ := ih
    refine ⟨m + 3 * (3 ^ k * m ^ 2 + 3 ^ (2 * k) * m ^ 3), ?_, ?_⟩
    · have e : 4 ^ 3 ^ (k + 1) = (4 ^ 3 ^ k) ^ 3 := by rw [pow_succ, pow_mul]
      rw [e, hm]
      ring
    · rwa [Nat.dvd_add_left (dvd_mul_right 3 _)]

theorem OMA.unit_two : IsUnit (2 : ℤ_[3]) := by
  rw [PadicInt.isUnit_iff]
  apply le_antisymm (PadicInt.norm_le_one _)
  by_contra h
  push Not at h
  rw [PadicInt.norm_lt_one_iff_dvd] at h
  obtain ⟨c, hc⟩ := h
  have h2 := congrArg (PadicInt.toZMod (p := 3)) hc
  rw [map_mul, map_natCast, map_ofNat, ZMod.natCast_self, zero_mul] at h2
  exact absurd h2 (by decide)

theorem OMA.gen (n : ℕ) (hn : 0 < n) (u : (PadicInt 3)ˣ)
    (hu : (u : PadicInt 3) = ((2 : ℕ) : PadicInt 3)) :
    Subgroup.zpowers (unitResidue 3 n u) = ⊤ := by
  set x := unitResidue 3 n u with hx
  have hxv : (x : ZMod (3 ^ n)) = 2 := by
    rw [hx, unitResidue, Units.coe_map]
    simp [hu]
    exact map_ofNat _ 2
  have hpow : ∀ k : ℕ, x ^ k = 1 ↔ (2 : ZMod (3 ^ n)) ^ k = 1 := by
    intro k
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, hxv, Units.val_one]
  have hcard : Nat.card (ZMod (3 ^ n))ˣ = 3 ^ (n - 1) * 2 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime_pow Nat.prime_three hn]
  have hord : orderOf x = 3 ^ (n - 1) * 2 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
    · rw [← hcard]; exact pow_card_eq_one'
    · intro q hq hqd
      rw [Nat.Prime.dvd_mul hq] at hqd
      rcases hqd with hq3 | hq2
      · have hq' := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hq3)
        subst hq'
        obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := by
          rcases Nat.lt_or_ge n 2 with h | h
          · exfalso
            have : n - 1 = 0 := by omega
            rw [this, pow_zero] at hq3
            exact absurd hq3 (by norm_num)
          · exact ⟨n - 2, by omega⟩
        rw [show 3 ^ (j + 2 - 1) * 2 = 3 * (3 ^ j * 2) by
              rw [show j + 2 - 1 = j + 1 by omega, pow_succ]; ring,
            Nat.mul_div_cancel_left _ (by norm_num : 0 < 3), Ne, hpow]
        intro h4
        rw [pow_mul'] at h4
        obtain ⟨m, hm, h3m⟩ := OMA.four_pow j
        have h5 : ((4 ^ 3 ^ j : ℕ) : ZMod (3 ^ (j + 2))) = ((1 : ℕ) : ZMod (3 ^ (j + 2))) := by
          push_cast
          norm_num at h4 ⊢
          exact h4
        rw [ZMod.natCast_eq_natCast_iff, hm] at h5
        have h6 : 3 ^ (j + 1) * m ≡ 0 [MOD 3 ^ (j + 2)] := by
          have h5' : 1 + 3 ^ (j + 1) * m ≡ 1 + 0 [MOD 3 ^ (j + 2)] := by
            rw [add_zero]; exact h5
          exact Nat.ModEq.add_left_cancel' 1 h5'
        rw [Nat.modEq_zero_iff_dvd, show 3 ^ (j + 2) = 3 ^ (j + 1) * 3 by ring] at h6
        exact h3m (Nat.dvd_of_mul_dvd_mul_left (by positivity) h6)
      · have hq' := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
        subst hq'
        rw [Nat.mul_div_cancel _ (by norm_num : 0 < 2), Ne, hpow]
        intro h2
        have h3 : (3 : ℕ) ∣ 3 ^ n := dvd_pow_self 3 hn.ne'
        have h7 := congrArg (ZMod.castHom h3 (ZMod 3)) h2
        rw [map_pow, map_one, map_ofNat] at h7
        obtain ⟨k, hk⟩ : Odd (3 ^ (n - 1)) := Odd.pow (by decide)
        rw [hk, pow_succ, pow_mul] at h7
        have : (2 : ZMod 3) ^ 2 = 1 := by decide
        rw [this, one_pow, one_mul] at h7
        exact absurd h7 (by decide)
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_zpowers, hord, hcard]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_330037.main) := by
  intro h
  obtain ⟨u, hu⟩ : ∃ u : (PadicInt 3)ˣ, (u : PadicInt 3) = ((2 : ℕ) : PadicInt 3) :=
    ⟨OMA.unit_two.unit, by simp⟩
  have hgen : ∀ n : ℕ, 0 < n → Subgroup.zpowers (unitResidue 3 n u) = ⊤ :=
    fun n hn => OMA.gen n hn u hu
  have hlev : ∀ (χ : (ZMod (3 ^ 1))ˣ →* ZMod (3 ^ 1)),
      ∃ φ : CompletedGroupAlgebra 3 →+* ZMod (3 ^ 1), φ (sigma 3 u) = χ (unitResidue 3 1 u) := by
    intro χ
    refine ⟨(MonoidAlgebra.liftNCRingHom (PadicInt.toZModPow 1) χ
      (fun _ _ => Commute.all _ _)).comp
      ((Pi.evalRingHom (fun n => Layer 3 n) 1).comp (compatibleFamilies 3).subtype), ?_⟩
    change MonoidAlgebra.liftNC ((PadicInt.toZModPow 1 : ℤ_[3] →+* ZMod (3 ^ 1)) : ℤ_[3] →+ ZMod (3 ^ 1))
      χ (MonoidAlgebra.single (unitResidue 3 1 u) 1) = _
    rw [MonoidAlgebra.liftNC_single]
    simp
  have h01 : ¬ IsUnit (0 : ZMod (3 ^ 1)) := by
    rw [isUnit_zero_iff]; decide
  rcases h 3 2 u hu hgen with h1 | h1
  · obtain ⟨φ, hφ⟩ := hlev (Units.coeHom (ZMod (3 ^ 1)))
    have hv : φ (sigma 3 u) = 2 := by
      rw [hφ, Units.coeHom_apply, unitResidue, Units.coe_map]
      simp [hu]
      exact map_ofNat _ 2
    have := h1.map φ
    rw [map_sub, map_natCast, hv, Nat.cast_ofNat, sub_self] at this
    exact h01 this
  · obtain ⟨φ, hφ⟩ := hlev 1
    have hv : φ (sigma 3 u) = 1 := by
      rw [hφ, MonoidHom.one_apply]
    have := h1.map φ
    rw [map_sub, map_one, hv, sub_self] at this
    exact h01 this

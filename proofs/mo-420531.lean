import OMAStatements.S_mo_420531

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_420531.main := by
  intro K _ _ _ P Q R
  dsimp only
  let p := P % R
  let q := Q % R
  let d := (gcd P Q) % R
  change d = gcd p q ↔
    (R ∣ P ∧ R ∣ Q) ∨ (d.Monic ∧ d ∣ p ∧ d ∣ q ∧ IsCoprime (p / d) (q / d))
  have coprime_iff (a b : K[X]) : IsCoprime a b ↔ gcd a b = 1 := by
    rw [← gcd_isUnit_iff, ← normalize_eq_one, normalize_gcd]
  have factor (hm : d.Monic) (hp : d ∣ p) (hq : d ∣ q) :
      gcd p q = d * gcd (p / d) (q / d) := by
    calc
      gcd p q = gcd (d * (p / d)) (d * (q / d)) :=
        congrArg₂ gcd (EuclideanDomain.mul_div_cancel' hm.ne_zero hp).symm
          (EuclideanDomain.mul_div_cancel' hm.ne_zero hq).symm
      _ = d * gcd (p / d) (q / d) := by rw [gcd_mul_left, hm.normalize_eq_self]
  constructor
  · intro h
    by_cases hd : d = 0
    · have ⟨hp, hq⟩ := (gcd_eq_zero_iff p q).mp (h.symm.trans hd)
      exact Or.inl ⟨EuclideanDomain.mod_eq_zero.mp hp, EuclideanDomain.mod_eq_zero.mp hq⟩
    · have hm := (normalize_eq_self_iff_monic hd).mp (by rw [h, normalize_gcd])
      have hp : d ∣ p := h.symm ▸ gcd_dvd_left p q
      have hq : d ∣ q := h.symm ▸ gcd_dvd_right p q
      refine Or.inr ⟨hm, hp, hq, (coprime_iff _ _).mpr (mul_left_cancel₀ hd ?_)⟩
      rw [← factor hm hp hq, mul_one, h]
  · rintro (⟨hp, hq⟩ | ⟨hm, hp, hq, hc⟩)
    · have hd : d = 0 := EuclideanDomain.mod_eq_zero.mpr (dvd_gcd hp hq)
      rw [hd]
      exact ((gcd_eq_zero_iff p q).mpr ⟨EuclideanDomain.mod_eq_zero.mpr hp,
        EuclideanDomain.mod_eq_zero.mpr hq⟩).symm
    · rw [factor hm hp hq, (coprime_iff _ _).mp hc, mul_one]

import OMAStatements.S_mo_478375
import Mathlib

open Polynomial OMA.S_mo_478375

private lemma full_period {l : ℕ} (hl : Odd l) {ω : ℂ} (hω : IsPrimitiveRoot ω l) :
    ∏ j ∈ Finset.range l, (X + C (ω ^ j)) = (X ^ l + 1 : ℂ[X]) := by
  have h := X_pow_sub_C_eq_prod hω hl.pos (α := -1) hl.neg_one_pow
  simpa [sub_neg_eq_add] using h.symm

private lemma prod_period {l : ℕ} (hl : Odd l) {ω : ℂ} (hω : IsPrimitiveRoot ω l) (a c : ℕ) :
    ∏ j ∈ Finset.range (a * l + c), (X + C (ω ^ j)) =
      (X ^ l + 1 : ℂ[X]) ^ a * ∏ j ∈ Finset.range c, (X + C (ω ^ j)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show (a + 1) * l + c = l + (a * l + c) by ring, Finset.prod_range_add, full_period hl hω]
    simp_rw [pow_add, hω.pow_eq_one, one_mul]
    rw [ih]; ring

private lemma coeff_split {l : ℕ} (hl : 0 < l) (F h : ℂ[X]) (hh : h.natDegree < l) (u v : ℕ)
    (hv : v < l) : (expand ℂ l F * h).coeff (l * u + v) = F.coeff u * h.coeff v := by
  rw [coeff_mul, Finset.sum_eq_single (l * u, v)]
  · simp [coeff_expand hl, Nat.mul_div_cancel_left _ hl]
  · rintro ⟨i, j⟩ hij hne
    have hs : i + j = l * u + v := by simpa using hij
    by_cases hj : j < l
    · by_cases hd : l ∣ i
      · obtain ⟨t, rfl⟩ := hd
        have h1 : (l * t + j) % l = (l * u + v) % l := congrArg (· % l) hs
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hv] at h1
        subst h1
        have ht : t = u := Nat.mul_left_cancel hl (by omega)
        subst ht
        exact absurd rfl hne
      · simp [coeff_expand hl, hd]
    · simp [coeff_eq_zero_of_natDegree_lt (hh.trans_le (not_lt.mp hj))]
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_478375.main := by
  intro l hl1 hlodd q hq r s _
  have hl : 0 < l := hlodd.pos
  have hq0 : q ≠ 0 := hq.ne_zero hl.ne'
  have hω : IsPrimitiveRoot (q ^ 2) l := hq.pow_of_coprime 2
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hlodd.not_two_dvd_nat)
  have hdeg (c : ℕ) : (generating q c).natDegree ≤ c :=
    (natDegree_prod_le _ _).trans_eq <| by
      calc ∑ j ∈ Finset.range c, (X + C ((q ^ 2) ^ j) : ℂ[X]).natDegree
          = ∑ _ ∈ Finset.range c, 1 := Finset.sum_congr rfl fun _ _ => natDegree_X_add_C _
        _ = c := by simp
  have hkey : generating q r = expand ℂ l ((X + 1) ^ (r / l)) * generating q (r % l) := by
    unfold generating
    conv_lhs => rw [show r = (r / l) * l + r % l by rw [mul_comm]; exact (Nat.div_add_mod r l).symm]
    rw [prod_period hlodd hω]; simp
  have hgc : (generating q r).coeff s =
      ((r / l).choose (s / l) : ℂ) * (generating q (r % l)).coeff (s % l) := by
    conv_lhs => rw [hkey, show s = l * (s / l) + s % l from (Nat.div_add_mod s l).symm]
    rw [coeff_split hl _ _ ((hdeg _).trans_lt (Nat.mod_lt _ hl)) _ _ (Nat.mod_lt _ hl),
      coeff_X_add_one_pow]
  unfold quantumBinom
  rw [hgc]
  have hs : (s : ℤ) = l * ((s / l : ℕ) : ℤ) + ((s % l : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod s l).symm
  have hr : (r : ℤ) = l * ((r / l : ℕ) : ℤ) + ((r % l : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod r l).symm
  set A : ℤ := ((s / l : ℕ) : ℤ); set B : ℤ := ((r / l : ℕ) : ℤ)
  set v : ℤ := ((s % l : ℕ) : ℤ); set c : ℤ := ((r % l : ℕ) : ℤ)
  have hdvd : (l : ℤ) ∣ ((s : ℤ) - r) * ((r : ℤ) - 1) - (v - c) * (c - 1) :=
    ⟨(A - B) * (l * B + c - 1) + (v - c) * B, by rw [hs, hr]; ring⟩
  have he : q ^ (((s : ℤ) - r) * ((r : ℤ) - 1)) = q ^ ((v - c) * (c - 1)) := by
    have h1 := (hq.zpow_eq_one_iff_dvd _).mpr hdvd
    rwa [zpow_sub₀ hq0, div_eq_one_iff_eq (zpow_ne_zero _ hq0)] at h1
  rw [he]; ring

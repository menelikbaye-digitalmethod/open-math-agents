import OMAReductions.R_OeisA2326_conjecture2_R3

/-! Lehmer (1938): the half harmonic sum modulo p^2 in terms of the Fermat quotient of 2.
Proof: the exact identity prod_{i<=m} (p - i) = 2^m prod_{i<=m} (p - 2i), m = (p-1)/2, is expanded
to second order in ZMod (p^3); the sum of inverse squares vanishes modulo p, and dividing by p
gives the congruence in ZMod (p^2). -/

namespace OeisA2326Lehmer
open Finset


/-- Second-order expansion of a product when `P ^ 3 = 0`. -/
lemma expand {R ι : Type*} [CommRing R] [DecidableEq ι] (P : R) (hP : P ^ 3 = 0)
    (s : Finset ι) (t : ι → R) :
    2 * ∏ i ∈ s, (1 - P * t i) =
      2 - 2 * P * (∑ i ∈ s, t i) + P ^ 2 * ((∑ i ∈ s, t i) ^ 2 - ∑ i ∈ s, t i ^ 2) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, sum_insert ha]
    linear_combination (1 - P * t a) * ih - t a * ((∑ i ∈ s, t i) ^ 2 - ∑ i ∈ s, t i ^ 2) * hP

lemma odd_prod (m : ℕ) : (∏ i ∈ range m, (2 * i + 1)) * 2 ^ m * m.factorial = (2 * m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ, ← ih]
    ring

lemma desc_prod (m : ℕ) : (∏ i ∈ range m, (2 * m - i)) * m.factorial = (2 * m).factorial := by
  rw [← Nat.descFactorial_eq_prod_range]
  have := Nat.factorial_mul_descFactorial (show m ≤ 2 * m by omega)
  rw [show 2 * m - m = m by omega] at this
  rw [mul_comm]; exact this

lemma half_identity (m : ℕ) :
    ∏ i ∈ range m, (2 * m - i) = 2 ^ m * ∏ i ∈ range m, (2 * i + 1) := by
  have h1 := desc_prod m
  have h2 := odd_prod m
  have hf : 0 < m.factorial := Nat.factorial_pos m
  have : (∏ i ∈ range m, (2 * m - i)) * m.factorial =
      (2 ^ m * ∏ i ∈ range m, (2 * i + 1)) * m.factorial := by
    rw [h1, ← h2]; ring
  exact Nat.eq_of_mul_eq_mul_right hf this

/-- In `ZMod p` with `p > 3` prime, the sum of `(i+1)⁻²` over `i < (p-1)/2` vanishes. -/
lemma half_sum_inv_sq (p : ℕ) [hp : Fact p.Prime] (h3 : 3 < p) :
    ∑ i ∈ range ((p - 1) / 2), (((i + 1 : ℕ) : ZMod p)⁻¹) ^ 2 = 0 := by
  set m := (p - 1) / 2 with hm
  have hpm : p = 2 * m + 1 := by
    rcases hp.out.eq_two_or_odd with h | h
    · omega
    · omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have h4 : (4 : ZMod p)⁻¹ ≠ 1 := by
    intro h
    have h4' : (4 : ZMod p) = 1 := by
      have := congrArg (·⁻¹) h
      simpa using this
    have : ((3 : ℕ) : ZMod p) = 0 := by
      have : (4 : ZMod p) - 1 = 0 := by rw [h4']; ring
      push_cast; linear_combination this
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp this
    omega
  have hfull : ∑ x : ZMod p, (x⁻¹) ^ 2 = 0 := by
    have e := Equiv.sum_comp (Equiv.mulLeft₀ (2 : ZMod p) h2) (fun x => (x⁻¹) ^ 2)
    change ∑ x : ZMod p, (((2 : ZMod p) * x)⁻¹) ^ 2 = _ at e
    have : ∑ x : ZMod p, ((2 * x)⁻¹) ^ 2 = (4 : ZMod p)⁻¹ * ∑ x : ZMod p, (x⁻¹) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_inv, mul_pow]
      congr 1
      rw [inv_pow]; norm_num
    rw [this] at e
    have : ((4 : ZMod p)⁻¹ - 1) * ∑ x : ZMod p, (x⁻¹) ^ 2 = 0 := by
      linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) h4
    · exact h
  have hrange : ∑ j ∈ range p, (((j : ℕ) : ZMod p)⁻¹) ^ 2 = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
    refine Finset.sum_nbij' (fun j => (j : ZMod p)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
    · intro a _; simp
    · intro x _; simpa using ZMod.val_lt x
    · intro a ha; simpa using ZMod.val_cast_of_lt (by simpa using ha)
    · intro x _; simp
    · intro a _; rfl
  rw [hfull, show range p = range (2 * m + 1) by rw [← hpm], sum_range_succ', show 2 * m = m + m by ring, sum_range_add] at hrange
  have hsecond : ∑ x ∈ range m, (((m + x + 1 : ℕ) : ZMod p)⁻¹) ^ 2 =
      ∑ x ∈ range m, (((x + 1 : ℕ) : ZMod p)⁻¹) ^ 2 := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun x hx => ?_
    have hx' := mem_range.mp hx
    have : ((m + (m - 1 - x) + 1 : ℕ) : ZMod p) = -((x + 1 : ℕ) : ZMod p) := by
      have h1 : (m + (m - 1 - x) + 1 : ℕ) + (x + 1) = p := by omega
      have h2 : ((m + (m - 1 - x) + 1 : ℕ) : ZMod p) + ((x + 1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, h1, ZMod.natCast_self]
      linear_combination h2
    rw [this, inv_neg, neg_sq]
  simp only [Nat.cast_zero, inv_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] at hrange
  rw [hsecond] at hrange
  have h2' : (2 : ZMod p) * ∑ x ∈ range m, (((x + 1 : ℕ) : ZMod p)⁻¹) ^ 2 = 0 := by
    rw [← hrange]; ring
  rcases mul_eq_zero.mp h2' with h | h
  · exact absurd h h2
  · exact h

lemma cast_inv_eq {n k : ℕ} (hkn : k ∣ n) (a : ℕ) (ha : Nat.Coprime a n) :
    ZMod.castHom hkn (ZMod k) ((a : ZMod n)⁻¹) = (a : ZMod k)⁻¹ := by
  have h1 := ZMod.coe_mul_inv_eq_one a ha
  have h2 := congrArg (ZMod.castHom hkn (ZMod k)) h1
  rw [map_mul, map_natCast, map_one] at h2
  have h3 := ZMod.coe_mul_inv_eq_one a (Nat.Coprime.coprime_dvd_right hkn ha)
  linear_combination (a : ZMod k)⁻¹ * h2 - ZMod.castHom hkn (ZMod k) ((a : ZMod n)⁻¹) * h3

lemma sum_Icc_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (m : ℕ) :
    ∑ j ∈ Icc 1 m, f j = ∑ i ∈ range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

theorem lehmer (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    let q : ZMod (p^2) := (((2 ^ (p - 1) - 1) / p : ℕ) : ZMod (p^2))
    (∑ j ∈ Finset.Icc 1 ((p - 1) / 2), (j : ZMod (p^2))⁻¹) = -2*q + (p : ZMod (p^2))*q^2 := by
  intro q
  have := Fact.mk hp
  have : NeZero (p ^ 3) := ⟨pow_ne_zero _ hp.ne_zero⟩
  set m := (p - 1) / 2 with hm
  have hpm : p = 2 * m + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · omega
  have hQ : 2 ^ (p - 1) = 1 + p * ((2 ^ (p - 1) - 1) / p) := by
    have hd := OMA.R_OeisA2326_conjecture2_R3.dvd_two_pow_pred_sub_one (p := p) (by
      rcases hp.eq_two_or_odd with h | h
      · omega
      · exact Nat.odd_iff.mpr h)
    rw [Nat.mul_div_cancel' hd]
    have := Nat.one_le_two_pow (n := p - 1)
    omega
  have hcop : ∀ i ∈ range m, Nat.Coprime (i + 1) (p ^ 3) := by
    intro i hi
    have hi' := mem_range.mp hi
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hcop2 : Nat.Coprime 2 (p ^ 3) := by
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  set u : ℕ → ZMod (p ^ 3) := fun i => ((i + 1 : ℕ) : ZMod (p ^ 3))⁻¹ with hu_def
  have hu : ∀ i ∈ range m, ((i + 1 : ℕ) : ZMod (p ^ 3)) * u i = 1 :=
    fun i hi => ZMod.coe_mul_inv_eq_one _ (hcop i hi)
  set w : ZMod (p ^ 3) := ((2 : ℕ) : ZMod (p ^ 3))⁻¹ with hw_def
  have hw : (2 : ZMod (p ^ 3)) * w = 1 := by
    have := ZMod.coe_mul_inv_eq_one 2 hcop2
    rw [hw_def]
    simpa using this
  set P : ZMod (p ^ 3) := (p : ZMod (p ^ 3)) with hP_def
  have hP3 : P ^ 3 = 0 := by rw [hP_def, ← Nat.cast_pow, ZMod.natCast_self]
  -- the exact identity
  have hid := congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) (half_identity m)
  rw [Nat.cast_prod, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow] at hid
  have L : ∏ i ∈ range m, (((2 * m - i : ℕ)) : ZMod (p ^ 3)) =
      ∏ i ∈ range m, (P - ((i + 1 : ℕ) : ZMod (p ^ 3))) := by
    refine prod_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have : (2 * m - i) + (i + 1) = p := by omega
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, this]
  have Rt : ∏ i ∈ range m, ((2 * i + 1 : ℕ) : ZMod (p ^ 3)) =
      ∏ i ∈ range m, (P - 2 * ((i + 1 : ℕ) : ZMod (p ^ 3))) := by
    rw [← prod_range_reflect]
    refine prod_congr rfl fun i hi => ?_
    have hi' := mem_range.mp hi
    have : (2 * (m - 1 - i) + 1) + 2 * (i + 1) = p := by omega
    rw [eq_sub_iff_add_eq, hP_def, ← this]
    push_cast
    ring
  rw [L, Rt] at hid
  have F1 : ∀ i ∈ range m, P - ((i + 1 : ℕ) : ZMod (p ^ 3)) =
      (-((i + 1 : ℕ) : ZMod (p ^ 3))) * (1 - P * u i) := by
    intro i hi
    linear_combination (-P) * hu i hi
  have F2 : ∀ i ∈ range m, P - 2 * ((i + 1 : ℕ) : ZMod (p ^ 3)) =
      2 * ((-((i + 1 : ℕ) : ZMod (p ^ 3))) * (1 - P * (w * u i))) := by
    intro i hi
    linear_combination (-P) * hw + (-2 * P * w) * hu i hi
  rw [prod_congr rfl F1, prod_congr rfl F2, prod_mul_distrib, prod_mul_distrib, prod_mul_distrib,
    prod_const, card_range] at hid
  have hC : (∏ i ∈ range m, (-((i + 1 : ℕ) : ZMod (p ^ 3)))) * ∏ i ∈ range m, (-u i) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro i hi
    linear_combination hu i hi
  have h2pow : (2 : ZMod (p ^ 3)) ^ m * 2 ^ m = 1 + P * (((2 ^ (p - 1) - 1) / p : ℕ) : ZMod (p ^ 3)) := by
    rw [← pow_add, show m + m = p - 1 by omega, hP_def]
    exact_mod_cast congrArg (Nat.cast : ℕ → ZMod (p ^ 3)) hQ
  set X := ∏ i ∈ range m, (1 - P * u i) with hX
  set Y := ∏ i ∈ range m, (1 - P * (w * u i)) with hY
  set Qr : ZMod (p ^ 3) := (((2 ^ (p - 1) - 1) / p : ℕ) : ZMod (p ^ 3)) with hQr
  have hXY : X = (1 + P * Qr) * Y := by
    rw [← h2pow]
    linear_combination (∏ i ∈ range m, (-u i)) * hid - (X - 2 ^ m * 2 ^ m * Y) * hC
  have EX := expand P hP3 (range m) u
  have EY := expand P hP3 (range m) (fun i => w * u i)
  rw [← hX] at EX
  rw [← hY] at EY
  set h := ∑ i ∈ range m, u i with hh
  set S2 := ∑ i ∈ range m, u i ^ 2 with hS2
  have e1 : ∑ i ∈ range m, w * u i = w * h := by rw [hh, mul_sum]
  have e2 : ∑ i ∈ range m, (w * u i) ^ 2 = w ^ 2 * S2 := by
    rw [hS2, mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [e1, e2] at EY
  -- the square sum vanishes modulo p
  have hS : P ^ 2 * S2 = 0 := by
    have hk : p ∣ p ^ 3 := dvd_pow_self p (by norm_num)
    have himg : ZMod.castHom hk (ZMod p) S2 = 0 := by
      rw [hS2, map_sum]
      have := half_sum_inv_sq p h3
      rw [← this]
      refine sum_congr rfl fun i hi => ?_
      rw [map_pow, hu_def]
      simp only
      rw [cast_inv_eq hk _ (hcop i hi)]
    rw [← ZMod.natCast_zmod_val S2] at himg ⊢
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at himg
    obtain ⟨k, hk'⟩ := himg
    rw [hk', hP_def, ← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact ⟨k, by ring⟩
  have key : P * (-h - 2 * Qr + P * (h ^ 2 - w ^ 2 * h ^ 2 + Qr * h)) = 0 := by
    linear_combination (-1) * EX + (1 + P * Qr) * EY + 2 * hXY - (P * h + P ^ 2 * Qr * h) * hw
      + (1 - w ^ 2) * hS + Qr * w ^ 2 * (h ^ 2 - S2) * hP3
  -- descend to ZMod (p ^ 2)
  have hk2 : p ^ 2 ∣ p ^ 3 := pow_dvd_pow p (by norm_num)
  set φ := ZMod.castHom hk2 (ZMod (p ^ 2)) with hφ
  set X0 := -h - 2 * Qr + P * (h ^ 2 - w ^ 2 * h ^ 2 + Qr * h) with hX0
  have hdesc : φ X0 = 0 := by
    rw [← ZMod.natCast_zmod_val X0] at key ⊢
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
    rw [hP_def, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at key
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos (by rw [show p * p ^ 2 = p ^ 3 by ring]; exact key)
  have hφh : φ h = ∑ j ∈ Finset.Icc 1 m, (j : ZMod (p ^ 2))⁻¹ := by
    rw [hh, map_sum, sum_Icc_one (fun j => (j : ZMod (p ^ 2))⁻¹)]
    refine sum_congr rfl fun i hi => ?_
    rw [hu_def]
    simp only
    rw [hφ, cast_inv_eq hk2 _ (hcop i hi)]
  have hq : φ Qr = q := by rw [hQr, map_natCast]
  have hφP : φ P = (p : ZMod (p ^ 2)) := by rw [hP_def, map_natCast]
  have hW : 2 * φ w = 1 := by
    have := congrArg φ hw
    rwa [map_mul, map_ofNat, map_one] at this
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [hX0] at hdesc
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, hφh, hq, hφP] at hdesc
  set H' := ∑ j ∈ Finset.Icc 1 m, (j : ZMod (p ^ 2))⁻¹ with hH'
  set W := φ w with hWdef
  set p' := (p : ZMod (p ^ 2)) with hp'
  linear_combination (-(1 + p' * ((H' - 2 * q) * (1 - W ^ 2) + q))) * hdesc
    + (H' ^ 2 - W ^ 2 * H' ^ 2 + q * H') * ((H' - 2 * q) * (1 - W ^ 2) + q) * hp2
    - p' * q ^ 2 * (1 + 2 * W) * hW

end OeisA2326Lehmer

theorem OMA.solution : OMA.R_OeisA2326_conjecture2_R3.H1 := by
  intro p hp h3
  exact OeisA2326Lehmer.lehmer p hp h3

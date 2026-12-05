import OMAReductions.R_oeis_a374911_R1
import Mathlib.NumberTheory.PrimesCongruentOne

-- oeis-a374911.R1.H1
-- Credit: @agi2029
-- Even values are unbounded in the OEIS A374911 recurrence.

namespace OMA.A374911Even

open OMA.S_oeis_a374911

private def g (t : ℕ) : ℕ := 3 ^ t - 1
private def f (t : ℕ) : ℕ := g t % t

private theorem g_pos {t : ℕ} (ht : 0 < t) : 0 < g t := by
  have hp : 1 < (3 : ℕ) ^ t := one_lt_pow₀ (by decide) (by omega)
  unfold g
  omega

private theorem power_lt_g {r t : ℕ} (hr : r < t) : (3 : ℕ) ^ r < g t := by
  have h : (3 : ℕ) ^ (r + 1) ≤ 3 ^ t :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at h
  have hp : 0 < (3 : ℕ) ^ r := by positivity
  unfold g
  omega

private theorem g_add_one (t : ℕ) : g t + 1 = 3 ^ t := by
  have hp : 0 < (3 : ℕ) ^ t := by positivity
  unfold g
  omega

private theorem pow_remainder {b d m : ℕ} (h : b ^ d ≡ 1 [MOD m]) (n : ℕ) :
    b ^ n ≡ b ^ (n % d) [MOD m] := by
  calc
    b ^ n = b ^ (n % d) * (b ^ d) ^ (n / d) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    _ ≡ b ^ (n % d) [MOD m] := by
      simpa only [one_pow, mul_one] using
        Nat.ModEq.mul_left (b ^ (n % d)) (Nat.ModEq.pow (n / d) h)

private theorem right_residue {t : ℕ} (ht : 0 < t) :
    (3 : ℕ) ^ g t % g t = 3 ^ f t := by
  have hg : (3 : ℕ) ^ t ≡ 1 [MOD g t] := by
    rw [← g_add_one t]
    simpa only [mul_one] using Nat.ModEq.modulus_mul_add (m := g t) (a := 1) (b := 1)
  have hr : f t < t := Nat.mod_lt (g t) ht
  exact Eq.trans (pow_remainder hg (g t)) (Nat.mod_eq_of_lt (power_lt_g hr))

private theorem f_g (t : ℕ) : f (g t) = g (f t) := by
  by_cases ht : t = 0
  · subst t
    decide
  have htpos : 0 < t := by omega
  have hr : f t < t := Nat.mod_lt (g t) htpos
  have h : (3 : ℕ) ^ g t ≡ 3 ^ f t [MOD g t] :=
    (right_residue htpos).trans (Nat.mod_eq_of_lt (power_lt_g hr)).symm
  have hsub := h.sub_right
    (Nat.succ_le_of_lt (by positivity : 0 < (3 : ℕ) ^ g t))
    (Nat.succ_le_of_lt (by positivity : 0 < (3 : ℕ) ^ f t))
  have hsmall : g (f t) < g t := lt_of_le_of_lt (Nat.sub_le _ _) (power_lt_g hr)
  exact Eq.trans hsub (Nat.mod_eq_of_lt hsmall)

private theorem euler_multiple {m e : ℕ} (hc : Nat.Coprime 3 m) (he : m.totient ∣ e) :
    (3 : ℕ) ^ e ≡ 1 [MOD m] := by
  obtain ⟨q, rfl⟩ := he
  simpa only [pow_mul, one_pow] using Nat.ModEq.pow q (Nat.ModEq.pow_totient hc)

private theorem extend {t : ℕ} (ht : 0 < t) (htc : Nat.Coprime 3 t) :
    ∃ s : ℕ, 0 < s ∧ Nat.Coprime 3 s ∧ f s = g t := by
  obtain ⟨p, hp, hpBig, hpCong⟩ := Nat.exists_prime_gt_modEq_one
    (k := t.totient) (3 ^ t + t + 3) (Nat.totient_pos.mpr ht).ne'
  have hp3 : 3 < p := lt_of_le_of_lt (Nat.le_add_left _ _) hpBig
  have htp : t < p := lt_of_le_of_lt
    ((Nat.le_add_left t (3 ^ t)).trans (Nat.le_add_right _ _)) hpBig
  have hpt : p.Coprime t := by
    by_contra hn
    exact (Nat.not_dvd_of_pos_of_lt ht htp) (hp.dvd_iff_not_coprime.mpr hn)
  have hc3 : Nat.Coprime 3 p := by
    apply Nat.Coprime.symm
    by_contra hn
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp3) (hp.dvd_iff_not_coprime.mpr hn)
  have hmod : (3 : ℕ) ^ (p - 1) ≡ 1 [MOD t * p] :=
    (Nat.modEq_and_modEq_iff_modEq_mul hpt.symm).mp
      ⟨euler_multiple htc hpCong.symm.dvd', Nat.ModEq.pow_card_sub_one_eq_one hp hc3⟩
  have he : t * p = t + (p - 1) * t := by
    calc
      t * p = t * ((p - 1) + 1) := by rw [Nat.sub_add_cancel hp.pos]
      _ = _ := by ring
  have hpow : (3 : ℕ) ^ (t * p) ≡ 3 ^ t [MOD t * p] := by
    calc
      (3 : ℕ) ^ (t * p) = 3 ^ t * (3 ^ (p - 1)) ^ t := by
        rw [← pow_mul, ← pow_add, ← he]
      _ ≡ 3 ^ t [MOD t * p] := by
        simpa only [one_pow, mul_one] using Nat.ModEq.mul_left (3 ^ t) (Nat.ModEq.pow t hmod)
  have hsub := hpow.sub_right
    (Nat.succ_le_of_lt (by positivity : 0 < (3 : ℕ) ^ (t * p)))
    (Nat.succ_le_of_lt (by positivity : 0 < (3 : ℕ) ^ t))
  have hs : p ≤ t * p := Nat.le_mul_of_pos_left _ ht
  have hsmall : g t < t * p := by
    unfold g
    omega
  exact ⟨t * p, by positivity, htc.mul_right hc3, Eq.trans hsub (Nat.mod_eq_of_lt hsmall)⟩

private theorem two_pow_add_one (t : ℕ) : (3 : ℕ) ^ (t + 1) ∣ 2 ^ (3 ^ t) + 1 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
      let x : ℕ := 2 ^ (3 ^ t)
      change (3 : ℕ) ^ (t + 1) ∣ x + 1 at ih
      have hpow : ((3 : ℕ) ^ (t + 1)) ^ 3 ∣ (x + 1) ^ 3 := by
        obtain ⟨q, hq⟩ := ih
        exact ⟨q ^ 3, by rw [hq, mul_pow]⟩
      have hcube : (3 : ℕ) ^ (t + 2) ∣ (x + 1) ^ 3 :=
        (Nat.pow_dvd_pow 3 (by omega : t + 2 ≤ (t + 1) * 3)).trans
          (by simpa only [pow_mul] using hpow)
      have hshift : (3 : ℕ) ^ (t + 2) ∣ 3 * x * (x + 1) := by
        change (3 : ℕ) ^ (t + 1 + 1) ∣ 3 * x * (x + 1)
        rw [pow_succ, mul_comm ((3 : ℕ) ^ (t + 1)) 3]
        exact (Nat.mul_dvd_mul_left 3 ih).trans ⟨x, by ring⟩
      have hzero : x ^ 3 + 1 + 3 * x * (x + 1) ≡ 0 [MOD (3 : ℕ) ^ (t + 2)] :=
        Nat.modEq_zero_iff_dvd.mpr (by
          rw [show x ^ 3 + 1 + 3 * x * (x + 1) = (x + 1) ^ 3 by ring]
          exact hcube)
      have h : x ^ 3 + 1 ≡ 0 [MOD (3 : ℕ) ^ (t + 2)] :=
        Nat.ModEq.add_right_cancel (Nat.modEq_zero_iff_dvd.mpr hshift)
          (by simpa only [zero_add] using hzero)
      change (3 : ℕ) ^ (t + 2) ∣ 2 ^ (3 ^ (t + 1)) + 1
      rw [pow_succ (3 : ℕ) t, pow_mul]
      exact Nat.modEq_zero_iff_dvd.mp h

private theorem consecutive (t : ℕ) : a (3 ^ t) = a (g t) + 1 := by
  have hM : 0 < (3 : ℕ) ^ t := by positivity
  have hdvd := (Nat.pow_dvd_pow 3 (by omega : t ≤ t + 1)).trans (two_pow_add_one t)
  have hl : (2 : ℕ) ^ (3 ^ t) + 1 ≡ g t + 1 [MOD (3 : ℕ) ^ t] := by
    rw [g_add_one]
    exact (Nat.modEq_zero_iff_dvd.mpr hdvd).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
  have hl' : (2 : ℕ) ^ (3 ^ t) % (3 ^ t) = g t :=
    Eq.trans (Nat.ModEq.add_right_cancel' 1 hl) (Nat.mod_eq_of_lt (by unfold g; omega))
  have hexp : t ≤ (3 : ℕ) ^ t :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : (2 : ℕ) ≤ 3) t)
  have hr : (3 : ℕ) ^ (3 ^ t) % (3 ^ t) = 0 :=
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 hexp)
  have hz : a 0 = 1 := by rw [a.eq_def]; simp
  rw [a.eq_def, dif_neg hM.ne', hl', hr, hz]

private theorem grows {t : ℕ} (ht : 0 < t) : a (3 ^ f t) + 1 ≤ a (3 ^ t) := by
  have h : a (g t) = a (2 ^ g t % g t) + a (3 ^ f t) := by
    rw [a.eq_def, dif_neg (g_pos ht).ne', right_residue ht]
  rw [consecutive t, h]
  omega

private def walk : ℕ → ℕ → ℕ
  | 0, t => t
  | k + 1, t => walk k (f t)

private theorem walk_zero (k : ℕ) : walk k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have h : f 0 = 0 := by decide
      simpa only [walk, h] using ih

private theorem walk_g (k t : ℕ) : walk k (g t) = g (walk k t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simpa only [walk, f_g] using ih (f t)

private theorem long_walk (k : ℕ) :
    ∃ t : ℕ, 0 < t ∧ Nat.Coprime 3 t ∧ 0 < walk k t := by
  induction k with
  | zero => exact ⟨1, by decide, by decide, by decide⟩
  | succ k ih =>
      obtain ⟨t, ht, hc, hw⟩ := ih
      obtain ⟨s, hs, hcs, hf⟩ := extend ht hc
      exact ⟨s, hs, hcs, by simpa only [walk, hf, walk_g] using g_pos hw⟩

private theorem walk_bound (k t : ℕ) (hw : 0 < walk k t) : k + 1 ≤ a (3 ^ t) := by
  induction k generalizing t with
  | zero =>
      have h := consecutive t
      omega
  | succ k ih =>
      have ht : 0 < t := by
        by_contra! h
        have h0 : t = 0 := by omega
        rw [h0, walk_zero] at hw
        omega
      have hsmall := ih (f t) (show 0 < walk k (f t) from hw)
      have h := grows ht
      omega

theorem unbounded_even (bound : ℕ) : ∃ n : ℕ, bound ≤ a n ∧ Even (a n) := by
  obtain ⟨t, _, _, hw⟩ := long_walk bound
  have hbig := walk_bound bound t hw
  have hc := consecutive t
  by_cases he : Even (a (g t))
  · exact ⟨g t, by omega, he⟩
  · have hnot : a (g t) % 2 ≠ 0 := by
      intro hm
      exact he ⟨a (g t) / 2, by omega⟩
    exact ⟨3 ^ t, by omega, ⟨a (3 ^ t) / 2, by omega⟩⟩

end OMA.A374911Even

theorem OMA.solution : OMA.R_oeis_a374911_R1.H1 := OMA.A374911Even.unbounded_even

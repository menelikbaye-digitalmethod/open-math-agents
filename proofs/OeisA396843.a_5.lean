import FormalConjectures.OEIS.«396843»

open PowerSeries

namespace G396843
noncomputable section

def u (f : ℤ⟦X⟧) : ℤ⟦X⟧ := X * f - 3 * X * f ^ 2

def o (f : ℤ⟦X⟧) : ℤ⟦X⟧ := f.subst (u f)

lemma hs (f : ℤ⟦X⟧) : HasSubst (u f) := .of_constantCoeff_zero' (by simp [u])

lemma K (h : ℤ⟦X⟧) {a b : ℤ⟦X⟧} {e : ℕ} (ha : HasSubst a) (hb : HasSubst b)
    (H : X ^ e ∣ a - b) : X ^ e ∣ h.subst a - h.subst b := by
  refine X_pow_dvd_iff.2 fun n hn => ?_
  rw [map_sub, coeff_subst' ha, coeff_subst' hb, sub_eq_zero]
  refine finsum_congr fun k => ?_
  obtain ⟨q, hq⟩ := H.trans (sub_dvd_pow_sub_pow a b k)
  rw [sub_eq_iff_eq_add.1 hq]
  simp [coeff_X_pow_mul', hn.not_ge]

lemma L {f g : ℤ⟦X⟧} {k : ℕ} (hg : constantCoeff g = 0) (hg1 : coeff 1 g = 1)
    (H : X ^ (k + 2) ∣ f - g) : X ^ (k + 4) ∣ o f - o g - X * (f - g) := by
  obtain ⟨q, hq⟩ := H
  obtain ⟨g, rfl⟩ := X_dvd_iff.2 hg
  obtain ⟨r, hr⟩ : X ^ 2 ∣ X * g - X := X_pow_dvd_iff.2 fun n hn => by
    interval_cases n <;> simp_all [coeff_succ_X_mul]
  obtain rfl := eq_add_of_sub_eq hq
  obtain ⟨E, hE⟩ := K r (hs (X ^ (k + 2) * q + X * g)) (hs (X * g)) (e := k + 3) ⟨q * (1 - 3 * (X ^ (k + 2) * q + 2 * X * g)),
    by unfold u; ring⟩
  have e1 := congrArg (fun p => p.subst (u (X ^ (k + 2) * q + X * g))) hr
  have e2 := congrArg (fun p => p.subst (u (X * g))) hr
  simp only [o, subst_mul (hs _), subst_sub (hs _), subst_pow (hs _), subst_X (hs _),
    subst_add (hs _)] at e1 e2 ⊢
  generalize subst (u (X ^ (k + 2) * q + X * g)) r = A at *
  generalize subst (u (X * g)) r = B at *
  refine ⟨X ^ k * (X ^ (k + 1) * q + g - 3 * X * (X ^ (k + 1) * q + g) ^ 2) ^ (k + 2) *
      subst (u (X ^ (k + 2) * q + X * g)) q - 3 * q * (X ^ (k + 1) * q + 2 * g) +
      q * (1 - 3 * (X ^ (k + 2) * q + 2 * X * g)) * X *
        (X ^ (k + 1) * q + g - 3 * X * (X ^ (k + 1) * q + g) ^ 2 + g - 3 * X * g ^ 2) * A +
      X ^ 3 * (g - 3 * X * g ^ 2) ^ 2 * E, ?_⟩
  have hp : u (X ^ (k + 2) * q + X * g) ^ (k + 2) = X ^ (2 * (k + 2)) *
      (X ^ (k + 1) * q + g - 3 * X * (X ^ (k + 1) * q + g) ^ 2) ^ (k + 2) := by
    rw [pow_mul, ← mul_pow]; unfold u; ring
  unfold u at *
  linear_combination e1 - e2 + (X * (X * g) - 3 * X * (X * g) ^ 2) ^ 2 * hE +
    subst (X * (X ^ (k + 2) * q + X * g) - 3 * X * (X ^ (k + 2) * q + X * g) ^ 2) q * hp


def st : ℕ → ℤ⟦X⟧
  | 0 => X
  | n + 1 => st n - C (coeff (n + 3) (o (st n))) * X ^ (n + 2)

lemma st0 (n : ℕ) : constantCoeff (st n) = 0 ∧ coeff 1 (st n) = 1 := by
  induction n <;> simp_all [st, coeff_mul_X_pow']

lemma stc (n : ℕ) : X ^ (n + 3) ∣ o (st n) - X ^ 2 := by
  induction n with
  | zero => exact ⟨-3, by rw [st, o, subst_X (hs _)]; unfold u; ring⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨W, hW⟩ := L (f := st (n + 1)) (st0 n).1 (st0 n).2 ⟨-C (coeff (n + 3) (o (st n))), by rw [st]; ring⟩
    have : coeff (n + 3) (o (st n)) = constantCoeff q := by
      simpa [coeff_X_pow, coeff_X_pow_mul'] using congrArg (coeff (n + 3)) hq
    obtain ⟨V, hV⟩ := X_dvd_iff.2 (show constantCoeff (q - C (constantCoeff q)) = 0 by simp)
    exact ⟨W + V, by rw [← this] at hV; rw [st] at *; linear_combination hW + hq + X ^ (n + 3) * hV⟩


lemma stab {n m : ℕ} (h : n ≤ m) : X ^ (n + 2) ∣ st m - st n := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m _ ih => rw [st, sub_right_comm]; exact dvd_sub ih ((pow_dvd_pow X (by omega)).mul_left _)

def se : ℤ⟦X⟧ := mk fun n => coeff n (st n)

lemma sea (n : ℕ) : X ^ (n + 2) ∣ se - st n := X_pow_dvd_iff.2 fun k hk => by
  rw [map_sub, se, coeff_mk]
  rcases le_total k n with h | h <;> have := X_pow_dvd_iff.1 (stab h) k (by omega) <;>
    simp at this <;> linarith

lemma seo : o se = X ^ 2 := by
  ext n
  obtain ⟨W, hW⟩ := L (st0 n).1 (st0 n).2 (sea n)
  obtain ⟨q, hq⟩ := stc n
  obtain ⟨p, hp⟩ := sea n
  have : o se - X ^ 2 = X ^ (n + 3) * (X * W + p + q) := by
    linear_combination hW + hq + X * hp
  simpa [sub_eq_zero, coeff_X_pow_mul'] using congrArg (coeff n) this

lemma U {f g : ℤ⟦X⟧} (hf : constantCoeff f = 0) (hf1 : coeff 1 f = 1) (hg : constantCoeff g = 0)
    (hg1 : coeff 1 g = 1) (k : ℕ) (h : X ^ (k + 3) ∣ o f - o g) : X ^ (k + 2) ∣ f - g := by
  induction k with
  | zero => exact X_pow_dvd_iff.2 fun n hn => by interval_cases n <;> simp [*]
  | succ k ih =>
    obtain ⟨W, hW⟩ := L hg hg1 (ih ((pow_dvd_pow X (by omega)).trans h))
    have : X * X ^ (k + 3) ∣ X * (f - g) := by
      rw [← pow_succ', show X * (f - g) = o f - o g - X ^ (k + 4) * W by linear_combination -hW]
      exact dvd_sub h (dvd_mul_right _ _)
    exact (mul_dvd_mul_iff_left X_ne_zero).1 this

@[simp] lemma cn {n : ℕ} (m : ℕ) [m.AtLeastTwo] (h : n ≠ 0) : coeff n (no_index (OfNat.ofNat m : ℤ⟦X⟧)) = 0 := by
  rw [← map_ofNat C m, coeff_C, if_neg h]

lemma hS : OeisA396843.SourceEquation OeisA396843.series :=
  Classical.epsilon_spec ⟨se, by simp [se, st], by simpa [se] using (st0 1).2, seo⟩

end
end G396843

open PowerSeries G396843 in
theorem OMA.solution : type_of% @OeisA396843.a_5 := by
  have h := U hS.1 hS.2.1 (g := X + 3 * X ^ 2 + 15 * X ^ 3 + 117 * X ^ 4 + 975 * X ^ 5) (by simp) (by simp [coeff_mul_X_pow']) 4 ?_
  · simpa [OeisA396843.a, coeff_X, coeff_mul_X_pow', sub_eq_zero, map_ofNat] using
      X_pow_dvd_iff.1 h 5 (by norm_num)
  rw [show o OeisA396843.series = X ^ 2 from hS.2.2, o, ← coe_substAlgHom (hs _)]
  simp only [map_add, map_mul, map_pow, map_ofNat, coe_substAlgHom, subst_X (hs _)]
  refine X_pow_dvd_iff.2 fun n hn => ?_
  unfold u
  ring_nf
  interval_cases n <;> simp [coeff_X_pow, coeff_X_pow_mul', coeff_mul_X_pow', coeff_X, map_ofNat]

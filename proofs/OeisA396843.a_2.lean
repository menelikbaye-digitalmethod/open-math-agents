import FormalConjectures.OEIS.«396843»

/-! Retain an integral witness for the epsilon-defined series, then compare the
third coefficient of its defining equation with the normalized series X. -/

namespace A396843Proof
open PowerSeries
noncomputable section
variable {R : Type*} [CommRing R]

/-- The inner argument in Hanna's functional equation. -/
def argument (f : PowerSeries R) : PowerSeries R := X * f - 3 * X * f ^ 2

/-- The left side of Hanna's functional equation. -/
def output (f : PowerSeries R) : PowerSeries R := f.subst (argument f)

lemma argument_constant (f : PowerSeries R) : constantCoeff (argument f) = 0 := by
  simp [argument]

lemma argument_hasSubst (f : PowerSeries R) : HasSubst (argument f) :=
  .of_constantCoeff_zero' (argument_constant f)

lemma argument_dvd {f : PowerSeries R} (h : constantCoeff f = 0) : X ^ 2 ∣ argument f := by
  obtain ⟨q, rfl⟩ := X_dvd_iff.2 h
  exact ⟨q - 3 * X * q ^ 2, by dsimp [argument]; ring⟩

lemma coeff_eq_of_dvd {f g : PowerSeries R} {d n : ℕ}
    (h : X ^ d ∣ f - g) (hn : n < d) : coeff n f = coeff n g := by
  simpa [sub_eq_zero] using X_pow_dvd_iff.1 h n hn

/-- Via the geometric-sum factorisation $u^k - v^k = (u - v)\sum u^i v^{k-1-i}$. -/
lemma pow_difference_dvd {u v : PowerSeries R} {e k : ℕ}
    (hu : X ^ 2 ∣ u) (hv : X ^ 2 ∣ v) (he : X ^ e ∣ u - v) (hk : 2 ≤ k) :
    X ^ (e + 2) ∣ u ^ k - v ^ k := by
  rw [← geom_sum₂_mul, mul_comm, pow_add]
  refine mul_dvd_mul he (Finset.dvd_sum fun i _ => ?_)
  rcases i with _ | i
  · exact (hv.trans (dvd_pow_self v (by omega))).mul_left _
  · exact (hu.trans (dvd_pow_self u i.succ_ne_zero)).mul_right _

lemma subst_outer_dvd {f g u : PowerSeries R} {d : ℕ}
    (hu : constantCoeff u = 0) (hu2 : X ^ 2 ∣ u) (h : X ^ d ∣ f - g) :
    X ^ (2 * d) ∣ f.subst u - g.subst u := by
  have hs : HasSubst u := .of_constantCoeff_zero' hu
  obtain ⟨q, hq⟩ := h
  have he := congrArg (fun p : PowerSeries R => p.subst u) hq
  rw [subst_sub hs, subst_mul hs, subst_pow hs, subst_X hs] at he
  rw [he]
  exact (show X ^ (2 * d) ∣ u ^ d by simpa only [pow_mul] using pow_dvd_pow_of_dvd hu2 d).mul_right _

lemma subst_tail_dvd {f u v : PowerSeries R} {e : ℕ}
    (hf : coeff 1 f = 1) (hu : constantCoeff u = 0) (hv : constantCoeff v = 0)
    (hu2 : X ^ 2 ∣ u) (hv2 : X ^ 2 ∣ v) (he : X ^ e ∣ u - v) :
    X ^ (e + 2) ∣ f.subst u - f.subst v - (u - v) := by
  have hsu : HasSubst u := .of_constantCoeff_zero' hu
  have hsv : HasSubst v := .of_constantCoeff_zero' hv
  refine X_pow_dvd_iff.2 fun n hn => ?_
  have h : coeff n ((f - X).subst u) = coeff n ((f - X).subst v) := by
    rw [coeff_subst' hsu, coeff_subst' hsv]
    refine finsum_congr fun k => ?_
    rcases k with _ | _ | k
    · simp
    · simp [hf]
    · rw [coeff_eq_of_dvd (pow_difference_dvd hu2 hv2 he (by omega : 2 ≤ k + 2)) hn]
  rw [subst_sub hsu, subst_sub hsv, subst_X hsu, subst_X hsv] at h
  simp only [map_sub] at h ⊢
  linear_combination h

/-- Changing a normalized input in degree $d$ changes its output in degree $d+1$
by the same amount, with error divisible by $X^{d+2}$. -/
lemma output_linearization {f g : PowerSeries R} {d : ℕ} (hd : 2 ≤ d)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (hf1 : coeff 1 f = 1)
    (h : X ^ d ∣ f - g) :
    X ^ (d + 2) ∣ output f - output g - X * (f - g) := by
  have ha : X ^ (d + 1) ∣ argument f - argument g := by
    rw [pow_succ']
    convert (mul_dvd_mul_left X h).mul_right (1 - 3 * (f + g)) using 1
    dsimp [argument]; ring
  have hb : X ^ (d + 2) ∣ argument f - argument g - X * (f - g) := by
    convert ((mul_dvd_mul (mul_dvd_mul_left X h)
      (X_dvd_iff.2 (by simp [hf, hg] : constantCoeff (f + g) = 0))).mul_left (-3)) using 1 <;>
      (try dsimp [argument]) <;> ring
  have hi := subst_tail_dvd hf1 (argument_constant f) (argument_constant g)
    (argument_dvd hf) (argument_dvd hg) ha
  convert dvd_add (dvd_add ((pow_dvd_pow X (by omega : d + 2 ≤ d + 1 + 2)).trans hi)
    ((pow_dvd_pow X (by omega : d + 2 ≤ 2 * d)).trans
      (subst_outer_dvd (argument_constant g) (argument_dvd hg) h))) hb using 1
  dsimp [output]; ring

lemma normalized_difference {f g : PowerSeries R}
    (h0 : constantCoeff f = constantCoeff g) (h1 : coeff 1 f = coeff 1 g) :
    X ^ 2 ∣ f - g := by
  refine X_pow_dvd_iff.2 fun n hn => ?_
  interval_cases n <;> simp_all [coeff_zero_eq_constantCoeff]

lemma output_congr {f g : PowerSeries R} {d : ℕ} (hd : 2 ≤ d)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (hf1 : coeff 1 f = 1)
    (h : X ^ d ∣ f - g) : X ^ (d + 1) ∣ output f - output g := by
  have := dvd_add ((pow_dvd_pow X (by omega)).trans (output_linearization hd hf hg hf1 h))
    (by rw [pow_succ']; exact mul_dvd_mul_left X h : X ^ (d + 1) ∣ X * (f - g))
  simpa using this

lemma output_next {f g : PowerSeries R} {d : ℕ} (hd : 2 ≤ d)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0) (hf1 : coeff 1 f = 1)
    (h : X ^ d ∣ f - g) :
    coeff (d + 1) (output f) - coeff (d + 1) (output g) = coeff d f - coeff d g := by
  simpa only [map_sub, coeff_succ_X_mul, sub_eq_zero] using
    X_pow_dvd_iff.1 (output_linearization hd hf hg hf1 h) (d + 1) (by omega)

/-- The division-free correction sequence, beginning with $X$. -/
def stage : ℕ → PowerSeries R
  | 0 => X
  | n + 1 => stage n - C (coeff (n + 3) (output (stage n))) * X ^ (n + 2)

lemma stage_change (n : ℕ) :
    (X : PowerSeries R) ^ (n + 2) ∣ stage (n + 1) - stage n := by
  simp [stage]

lemma stage_stable {m n k : ℕ} (hmn : m ≤ n) (hk : k < m + 2) :
    coeff k (stage n : PowerSeries R) = coeff k (stage m : PowerSeries R) := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      exact (coeff_eq_of_dvd (stage_change n) (by omega)).trans ih

@[simp] lemma stage_constant (n : ℕ) : constantCoeff (stage n : PowerSeries R) = 0 := by
  simpa [stage] using stage_stable (R := R) n.zero_le (by omega : 0 < 0 + 2)

@[simp] lemma stage_linear (n : ℕ) : coeff 1 (stage n : PowerSeries R) = 1 := by
  simpa [stage] using stage_stable (R := R) n.zero_le (by omega : 1 < 0 + 2)

lemma stage_correct (n : ℕ) :
    (X : PowerSeries R) ^ (n + 3) ∣ output (stage n) - X ^ 2 := by
  induction n with
  | zero => exact ⟨-3, by rw [stage, output, subst_X (argument_hasSubst _), argument]; ring⟩
  | succ n ih =>
      have h2 : (X : PowerSeries R) ^ (n + 4) ∣ output (stage n) - X ^ 2 -
          C (coeff (n + 3) (output (stage n))) * X ^ (n + 3) := by
        refine X_pow_dvd_iff.2 fun j hj => ?_
        rcases (by omega : j < n + 3 ∨ j = n + 3) with h | rfl
        · simpa [coeff_C_mul_X_pow, h.ne] using X_pow_dvd_iff.1 ih j h
        · simp
      convert dvd_add (output_linearization (by omega) (stage_constant (n + 1))
        (stage_constant n) (stage_linear (n + 1)) (stage_change n)) h2 using 1
      rw [stage]; ring

/-- The integral series obtained by stabilizing each coefficient. -/
def series : PowerSeries R := mk fun n => coeff n (stage n)

lemma series_approximation (n : ℕ) :
    (X : PowerSeries R) ^ (n + 2) ∣ series - stage n := by
  refine X_pow_dvd_iff.2 fun k hk => ?_
  simp only [map_sub, coeff_mk, series, sub_eq_zero]
  exact (stage_stable (m := k) (n := max n k) (by omega) (by omega)).symm.trans
    (stage_stable (m := n) (n := max n k) (by omega) hk)

@[simp] lemma series_constant : constantCoeff (series : PowerSeries R) = 0 := by
  simpa using coeff_eq_of_dvd (series_approximation (R := R) 0) (by omega : 0 < 0 + 2)

@[simp] lemma series_linear : coeff 1 (series : PowerSeries R) = 1 := by
  simpa using coeff_eq_of_dvd (series_approximation (R := R) 0) (by omega : 1 < 0 + 2)

/-- Existence of an integral solution of the OEIS generating-function equation. -/
theorem series_equation : output (series : PowerSeries R) = X ^ 2 := by
  ext n
  exact (coeff_eq_of_dvd (output_congr (by omega : 2 ≤ n + 2) series_constant
    (stage_constant n) series_linear (series_approximation n)) (by omega)).trans
    (coeff_eq_of_dvd (stage_correct n) (by omega))

end
end A396843Proof

open PowerSeries A396843Proof in
theorem OMA.solution : type_of% @OeisA396843.a_2 := by
  have hs : OeisA396843.SourceEquation OeisA396843.series :=
    Classical.epsilon_spec (show ∃ A, OeisA396843.SourceEquation A from
      ⟨series, series_constant, series_linear, series_equation⟩)
  have he : output OeisA396843.series = X ^ 2 := hs.2.2
  have hx : output (X : PowerSeries ℤ) = X ^ 2 - 3 * X ^ 3 := by
    rw [output, subst_X (argument_hasSubst _), argument]; ring
  have h := output_next (d := 2) (by decide) hs.1
    (by simp : constantCoeff (X : PowerSeries ℤ) = 0) hs.2.1
    (normalized_difference (by simpa using hs.1) (by simpa using hs.2.1))
  rw [he, hx] at h
  norm_num at h
  simpa [OeisA396843.a, coeff_X, coeff_mul_X_pow', map_ofNat] using h.symm

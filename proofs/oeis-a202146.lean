import OMAStatements.S_oeis_a202146

namespace OMA.A202146Proof

open OMA.S_oeis_a202146
open PowerSeries

/-! ### Part 1: Truncated congruence on `PowerSeries ℤ` -/

private def e (N : ℕ) (f g : PowerSeries ℤ) : Prop :=
  ∀ d ≤ N, coeff d f = coeff d g

private lemma e.refl {N : ℕ} (f : PowerSeries ℤ) : e N f f :=
  fun _ _ => rfl

private lemma e.symm {N : ℕ} {f g : PowerSeries ℤ} (h : e N f g) : e N g f :=
  fun d hd => (h d hd).symm

private lemma e.trans {N : ℕ} {f g h : PowerSeries ℤ}
    (h1 : e N f g) (h2 : e N g h) : e N f h :=
  fun d hd => (h1 d hd).trans (h2 d hd)

private lemma e.add {N : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries ℤ}
    (h1 : e N f₁ g₁) (h2 : e N f₂ g₂) : e N (f₁ + f₂) (g₁ + g₂) := by
  intro d hd
  simp only [map_add, h1 d hd, h2 d hd]

private lemma e.sub {N : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries ℤ}
    (h1 : e N f₁ g₁) (h2 : e N f₂ g₂) : e N (f₁ - f₂) (g₁ - g₂) := by
  intro d hd
  simp only [map_sub, h1 d hd, h2 d hd]

private lemma e.neg {N : ℕ} {f g : PowerSeries ℤ} (h : e N f g) : e N (-f) (-g) := by
  intro d hd
  simp only [map_neg, h d hd]

private lemma e.mul {N : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries ℤ}
    (h1 : e N f₁ g₁) (h2 : e N f₂ g₂) : e N (f₁ * f₂) (g₁ * g₂) := by
  intro d hd
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h1 p.1 (by omega), h2 p.2 (by omega)]

private lemma e.sum {ι : Type*} {N : ℕ} (s : Finset ι) (f g : ι → PowerSeries ℤ)
    (h : ∀ i ∈ s, e N (f i) (g i)) : e N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro d hd
  simp only [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi d hd

private lemma e.prod {ι : Type*} {N : ℕ} (s : Finset ι) (f g : ι → PowerSeries ℤ)
    (h : ∀ i ∈ s, e N (f i) (g i)) : e N (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => exact e.refl 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma l {N m : ℕ} (hm : N < m) (f : PowerSeries ℤ) :
    e N (X ^ m * f) 0 := by
  intro d hd
  rw [coeff_X_pow_mul', if_neg (by omega), map_zero]

private lemma modEq_zero_of_const_zero_pow {N m : ℕ} (hm : N < m) {z : PowerSeries ℤ}
    (hz : constantCoeff z = 0) : e N (z ^ m) 0 := by
  have hdiv : ∀ k : ℕ, ∃ q : PowerSeries ℤ, z ^ k = X ^ k * q := by
    intro k
    induction k with
    | zero => exact ⟨1, by simp⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      obtain ⟨r, hr⟩ := X_dvd_iff.mpr hz
      refine ⟨r * q, ?_⟩
      rw [pow_succ, hq, hr]
      ring
  obtain ⟨q, hq⟩ := hdiv m
  rw [hq]
  exact l hm q

private lemma e.cancel_unit {N : ℕ} {u f g : PowerSeries ℤ}
    (hu : constantCoeff u = 1) (h : e N (u * f) (u * g)) : e N f g := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd
    have h0 := h d hd
    rw [coeff_mul, coeff_mul] at h0
    have split_sum : ∀ p : PowerSeries ℤ,
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d, coeff x.1 u * coeff x.2 p =
          coeff d p + ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (0, d), coeff x.1 u * coeff x.2 p := by
      intro p
      have hmem : (0, d) ∈ Finset.HasAntidiagonal.antidiagonal d := Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add d)
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      rw [coeff_zero_eq_constantCoeff, hu, one_mul]
    rw [split_sum f, split_sum g] at h0
    have hrest : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (0, d), coeff x.1 u * coeff x.2 f =
        ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal d).erase (0, d), coeff x.1 u * coeff x.2 g := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx1 : x ≠ (0, d) := (Finset.mem_erase.mp hx).1
      have hx2 : x.1 + x.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_erase.mp hx).2
      have hlt : x.2 < d := by
        by_contra hge
        have hx2d : x.2 = d := by omega
        have hx10 : x.1 = 0 := by omega
        exact hx1 (Prod.ext hx10 hx2d)
      rw [ih x.2 hlt (by omega)]
    linarith

/-! ### Part 2: `geom`, `t`, `v`, `ab` identities -/

private lemma o {m : ℕ} (hm : 0 < m) :
    (1 - X ^ m) * geom m = 1 := by
  ext d
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul']
  simp only [geom, coeff_mk, coeff_one]
  by_cases hmd : m ≤ d
  · rw [if_pos hmd]
    have hd0 : d ≠ 0 := by omega
    rw [if_neg hd0]
    have hdvd : m ∣ d ↔ m ∣ (d - m) := by
      constructor
      · intro h
        exact Nat.dvd_sub h (dvd_refl m)
      · intro h
        have := Nat.dvd_add h (dvd_refl m)
        rwa [Nat.sub_add_cancel hmd] at this
    by_cases h : m ∣ d
    · rw [if_pos h, if_pos (hdvd.mp h), sub_self]
    · rw [if_neg h, if_neg (mt hdvd.mpr h), sub_self]
  · rw [if_neg hmd, sub_zero]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · rw [if_neg hd0, if_neg]
      intro h
      exact hmd (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) h)

private noncomputable def t (a step n : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range n, (1 - X ^ (a + j * step))

private noncomputable def v (a step n : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range n, geom (a + j * step)

private lemma w {a step : ℕ} (ha : 0 < a) (n : ℕ) :
    t a step n * v a step n = 1 := by
  unfold t v
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  exact o (by omega)

private lemma qPoch_zero (a step : ℕ) : t a step 0 = 1 := by simp [t]
private lemma y (a step : ℕ) : v a step 0 = 1 := by simp [v]

private lemma qPoch_succ (a step n : ℕ) :
    t a step (n + 1) = t a step n * (1 - X ^ (a + n * step)) := by
  simp [t, Finset.prod_range_succ]

private lemma invQPoch_succ (a step n : ℕ) :
    v a step (n + 1) = v a step n * geom (a + n * step) := by
  simp [v, Finset.prod_range_succ]

private lemma aa {a step n : ℕ} (ha : 0 < a) :
    (1 - X ^ (a + n * step)) * v a step (n + 1) = v a step n := by
  rw [invQPoch_succ]
  calc (1 - X ^ (a + n * step)) * (v a step n * geom (a + n * step))
      = v a step n * ((1 - X ^ (a + n * step)) * geom (a + n * step)) := by ring
    _ = v a step n * 1 := by rw [o (by omega)]
    _ = v a step n := mul_one _

private noncomputable def ab (a : PowerSeries ℤ) (n : ℕ) : PowerSeries ℤ :=
  ∏ j ∈ Finset.range n, (1 - a * X ^ j)

private lemma sPoch_zero (a : PowerSeries ℤ) : ab a 0 = 1 := by simp [ab]

private lemma ac (a : PowerSeries ℤ) (n : ℕ) :
    ab a (n + 1) = ab a n * (1 - a * X ^ n) := by
  simp [ab, Finset.prod_range_succ]

private lemma ad (a : PowerSeries ℤ) (m n : ℕ) :
    ab a (m + n) = ab a m * ab (a * X ^ m) n := by
  induction n with
  | zero => simp [ab]
  | succ n ih =>
    rw [← Nat.add_assoc, ac, ih, ac]
    have hpow : a * X ^ (m + n) = a * X ^ m * X ^ n := by rw [pow_add, mul_assoc]
    rw [hpow]; ring

private lemma ae {a : PowerSeries ℤ} (ha : constantCoeff a = 0) (n : ℕ) :
    constantCoeff (ab a n) = 1 := by
  unfold ab
  rw [map_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  simp [ha]

private lemma sPoch_modEq_trunc {N : ℕ} {a : PowerSeries ℤ} (_ha : constantCoeff a = 0) (m : ℕ) :
    e N (ab a (N + 1 + m)) (ab a (N + 1)) := by
  rw [ad]
  have h1 : e N (ab (a * X ^ (N + 1)) m) 1 := by
    unfold ab
    calc e N (∏ j ∈ Finset.range m, (1 - a * X ^ (N + 1) * X ^ j))
          (∏ _j ∈ Finset.range m, (1 : PowerSeries ℤ)) := by
            refine e.prod _ _ _ fun j _ => ?_
            have h0 : e N (X ^ (N + 1) * (a * X ^ j)) 0 :=
              l (by omega) _
            have heq : 1 - a * X ^ (N + 1) * X ^ j = 1 - X ^ (N + 1) * (a * X ^ j) := by ring
            rw [heq]
            simpa using (e.refl 1).sub h0
      _ = 1 := by simp
  simpa using (e.refl (ab a (N + 1))).mul h1

private lemma af {N : ℕ} {a : PowerSeries ℤ} (ha : constantCoeff a = 0) (m : ℕ) :
    e N (ab a m * ab (a * X ^ m) (N + 1)) (ab a (N + 1)) := by
  rw [← ad, Nat.add_comm]
  exact sPoch_modEq_trunc ha m

private lemma ag (a n : ℕ) :
    ab (X ^ a) n = t a 1 n := by
  unfold ab t
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_add, mul_one]

/-! ### Part 3: Lemma 1 (Finite Bailey Pair via WZ Telescoping) -/

private noncomputable def ah (k : ℕ) : PowerSeries ℤ :=
  if k % 2 = 0 then
    C ((-1 : ℤ) ^ (k / 2)) * X ^ ((k / 2) * (3 * (k / 2) + 1))
  else
    C ((-1 : ℤ) ^ (k / 2 + 1)) * X ^ ((k / 2 + 1) * (3 * (k / 2) + 2))

private noncomputable def ai (n k : ℕ) : PowerSeries ℤ :=
  if k % 2 = 0 then
    C ((-1 : ℤ) ^ (k / 2)) * X ^ (3 * (k / 2) ^ 2 + 3 * (k / 2) + n + 1) * (1 - X ^ n)
  else
    C ((-1 : ℤ) ^ (k / 2)) * X ^ (3 * (k / 2) ^ 2 + 5 * (k / 2) + n + 2) * (1 - X ^ (2 * (k / 2) + 2))

private noncomputable def aj (n k : ℕ) : PowerSeries ℤ :=
  if k < n then
    ai n k * v 1 1 (n - k - 1) * v 2 1 (n + k)
  else 0

private lemma wz_step (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ n) :
    (1 - X ^ n) * (1 - X ^ (2 * n + 1)) * (ah k * v 1 1 (n - k) * v 2 1 (n + k)) -
      (if k < n then ah k * v 1 1 (n - 1 - k) * v 2 1 (n - 1 + k) else 0) =
    aj n k - (if k = 0 then 0 else aj n (k - 1)) := by
  have hden1 : (1 - X ^ (n - k)) * v 1 1 (n - k) =
      if k < n then v 1 1 (n - 1 - k) else 0 := by
    split_ifs with hlt
    · have hsub : n - k = (n - 1 - k) + 1 := by omega
      rw [hsub]
      have := aa (a := 1) (step := 1) (n := n - 1 - k) (by omega)
      have heq : 1 + (n - 1 - k) * 1 = n - 1 - k + 1 := by omega
      rwa [heq] at this
    · have : n - k = 0 := by omega
      rw [this]; simp
  have hden2 : (1 - X ^ (n + k + 1)) * v 2 1 (n + k) = v 2 1 (n - 1 + k) := by
    have hsub : n + k = (n - 1 + k) + 1 := by omega
    have h1 := aa (a := 2) (step := 1) (n := n - 1 + k) (by omega)
    have heq1 : 2 + (n - 1 + k) * 1 = n + k + 1 := by omega
    rw [heq1, ← hsub] at h1
    exact h1
  have hlhs_rw : (if k < n then ah k * v 1 1 (n - 1 - k) * v 2 1 (n - 1 + k) else 0) =
      ah k * ((1 - X ^ (n - k)) * (1 - X ^ (n + k + 1))) *
        (v 1 1 (n - k) * v 2 1 (n + k)) := by
    by_cases hlt : k < n
    · rw [if_pos hlt, ← hden2]
      have h1 : (1 - X ^ (n - k)) * v 1 1 (n - k) = v 1 1 (n - 1 - k) := by
        rwa [if_pos hlt] at hden1
      rw [← h1]; ring
    · rw [if_neg hlt]
      have : n - k = 0 := by omega
      rw [this]; simp
  have hwz1 : aj n k =
      (ai n k * (1 - X ^ (n - k))) * (v 1 1 (n - k) * v 2 1 (n + k)) := by
    unfold aj
    by_cases hlt : k < n
    · rw [if_pos hlt]
      have h1 : (1 - X ^ (n - k)) * v 1 1 (n - k) = v 1 1 (n - 1 - k) := by
        rwa [if_pos hlt] at hden1
      have hsub : n - k - 1 = n - 1 - k := by omega
      rw [hsub, ← h1]; ring
    · rw [if_neg hlt]
      have : n - k = 0 := by omega
      rw [this]; simp
  have hwz2 : (if k = 0 then 0 else aj n (k - 1)) =
      (if k = 0 then 0 else ai n (k - 1) * (1 - X ^ (n + k + 1))) *
        (v 1 1 (n - k) * v 2 1 (n + k)) := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · rw [if_neg hk0, if_neg hk0]
      unfold aj
      rw [if_pos (by omega)]
      have hsub1 : n - (k - 1) - 1 = n - k := by omega
      have hsub2 : n + (k - 1) = n - 1 + k := by omega
      rw [hsub1, hsub2, ← hden2]; ring
  rw [hlhs_rw, hwz1, hwz2]
  have hmain : (1 - X ^ n) * (1 - X ^ (2 * n + 1)) * ah k -
      ah k * ((1 - X ^ (n - k)) * (1 - X ^ (n + k + 1))) =
      ai n k * (1 - X ^ (n - k)) -
      (if k = 0 then 0 else ai n (k - 1) * (1 - X ^ (n + k + 1))) := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [ah, ai, Nat.zero_mod, ↓reduceIte, Nat.zero_div, pow_zero, map_one, one_mul,
        mul_zero, zero_add, Nat.sub_zero, sub_zero]
      have h2n1 : (X : PowerSeries ℤ) ^ (2 * n + 1) = X ^ n * X ^ (n + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [h2n1]; ring
    · rw [if_neg hk0]
      by_cases hev : k % 2 = 0
      · have hj : 1 ≤ k / 2 := by omega
        have hk2 : k = 2 * (k / 2) := by omega
        have hkm1_mod : (k - 1) % 2 ≠ 0 := by omega
        have hkm1_div : (k - 1) / 2 = k / 2 - 1 := by omega
        unfold ah ai
        rw [if_pos hev, if_pos hev, if_neg hkm1_mod, hkm1_div]
        generalize hjdef : k / 2 = j at hj hk2 ⊢
        have hpow_sgn : ((-1 : ℤ) ^ (j - 1)) = -((-1 : ℤ) ^ j) := by
          have : j = (j - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ]
          ring
        rw [hpow_sgn, map_neg]
        have h_e1 : (X : PowerSeries ℤ) ^ (3 * j ^ 2 + 3 * j + n + 1) =
            X ^ (j * (3 * j + 1)) * X ^ (n - 2 * j) * X ^ (2 * j) * X ^ (2 * j) * X := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_succ]; congr 1
          zify [show 2 * j ≤ n by omega]; ring
        have h_e2 : (X : PowerSeries ℤ) ^ (3 * (j - 1) ^ 2 + 5 * (j - 1) + n + 2) =
            X ^ (j * (3 * j + 1)) * X ^ (n - 2 * j) := by
          rw [← pow_add]; congr 1
          zify [hj, show 2 * j ≤ n by omega]; ring
        have h_e3 : 2 * (j - 1) + 2 = 2 * j := by omega
        have h2 : (X : PowerSeries ℤ) ^ (n - k) = X ^ (n - 2 * j) := by rw [hk2]
        have h3 : (X : PowerSeries ℤ) ^ (n + k + 1) =
            X ^ (n - 2 * j) * X ^ (2 * j) * X ^ (2 * j) * X := by
          rw [← pow_add, ← pow_add, ← pow_succ]; congr 1; omega
        have h4 : (X : PowerSeries ℤ) ^ n = X ^ (n - 2 * j) * X ^ (2 * j) := by
          rw [← pow_add]; congr 1; omega
        have h5 : (X : PowerSeries ℤ) ^ (2 * n + 1) =
            X ^ (n - 2 * j) * X ^ (2 * j) * X ^ (n - 2 * j) * X ^ (2 * j) * X := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_succ]; congr 1; omega
        rw [h_e1, h_e2, h_e3, h2, h3, h4, h5]
        ring
      · have hk2 : k = 2 * (k / 2) + 1 := by omega
        have hkm1_mod : (k - 1) % 2 = 0 := by omega
        have hkm1_div : (k - 1) / 2 = k / 2 := by omega
        unfold ah ai
        rw [if_neg hev, if_neg hev, if_pos hkm1_mod, hkm1_div]
        generalize hjdef : k / 2 = j at hk2 ⊢
        have hpow_sgn : ((-1 : ℤ) ^ (j + 1)) = -((-1 : ℤ) ^ j) := by rw [pow_succ]; ring
        rw [hpow_sgn, map_neg]
        have h_e1 : (X : PowerSeries ℤ) ^ (3 * j ^ 2 + 5 * j + n + 2) =
            X ^ ((j + 1) * (3 * j + 2)) * X ^ (n - (2 * j + 1)) * X ^ (2 * j + 1) := by
          rw [← pow_add, ← pow_add]; congr 1
          zify [show 2 * j + 1 ≤ n by omega]; ring
        have h_e2 : (X : PowerSeries ℤ) ^ (3 * j ^ 2 + 3 * j + n + 1) =
            X ^ ((j + 1) * (3 * j + 2)) * X ^ (n - (2 * j + 1)) := by
          rw [← pow_add]; congr 1
          zify [show 2 * j + 1 ≤ n by omega]; ring
        have h2 : (X : PowerSeries ℤ) ^ (n - k) = X ^ (n - (2 * j + 1)) := by rw [hk2]
        have h2j2 : (X : PowerSeries ℤ) ^ (2 * j + 2) = X ^ (2 * j + 1) * X := by
          rw [← pow_succ]
        have h3 : (X : PowerSeries ℤ) ^ (n + k + 1) =
            X ^ (n - (2 * j + 1)) * X ^ (2 * j + 1) * X ^ (2 * j + 1) * X := by
          rw [← pow_add, ← pow_add, ← pow_succ]; congr 1; omega
        have h4 : (X : PowerSeries ℤ) ^ n = X ^ (n - (2 * j + 1)) * X ^ (2 * j + 1) := by
          rw [← pow_add]; congr 1; omega
        have h5 : (X : PowerSeries ℤ) ^ (2 * n + 1) =
            X ^ (n - (2 * j + 1)) * X ^ (2 * j + 1) * X ^ (n - (2 * j + 1)) * X ^ (2 * j + 1) * X := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_succ]; congr 1; omega
        rw [h_e1, h_e2, h2, h2j2, h3, h4, h5]
        ring
  calc (1 - X ^ n) * (1 - X ^ (2 * n + 1)) * (ah k * v 1 1 (n - k) * v 2 1 (n + k)) -
        ah k * ((1 - X ^ (n - k)) * (1 - X ^ (n + k + 1))) *
          (v 1 1 (n - k) * v 2 1 (n + k))
      = ((1 - X ^ n) * (1 - X ^ (2 * n + 1)) * ah k -
          ah k * ((1 - X ^ (n - k)) * (1 - X ^ (n + k + 1)))) *
          (v 1 1 (n - k) * v 2 1 (n + k)) := by ring
    _ = (ai n k * (1 - X ^ (n - k)) -
          (if k = 0 then 0 else ai n (k - 1) * (1 - X ^ (n + k + 1)))) *
          (v 1 1 (n - k) * v 2 1 (n + k)) := by rw [hmain]
    _ = ai n k * (1 - X ^ (n - k)) * (v 1 1 (n - k) * v 2 1 (n + k)) -
        (if k = 0 then 0 else ai n (k - 1) * (1 - X ^ (n + k + 1))) *
          (v 1 1 (n - k) * v 2 1 (n + k)) := by ring

private lemma ak (n : ℕ) :
    v 1 1 n * v 3 2 n =
      ∑ k ∈ Finset.range (n + 1), ah k * v 1 1 (n - k) * v 2 1 (n + k) := by
  induction n with
  | zero => simp [v, ah]
  | succ n ih =>
    have hmul : (1 - X ^ (n + 1)) * (1 - X ^ (2 * (n + 1) + 1)) *
        (∑ k ∈ Finset.range (n + 2), ah k * v 1 1 (n + 1 - k) * v 2 1 (n + 1 + k)) =
        ∑ k ∈ Finset.range (n + 1), ah k * v 1 1 (n - k) * v 2 1 (n + k) := by
      have hdiff :
          (1 - X ^ (n + 1)) * (1 - X ^ (2 * (n + 1) + 1)) *
            (∑ k ∈ Finset.range (n + 2), ah k * v 1 1 (n + 1 - k) * v 2 1 (n + 1 + k)) -
          ∑ k ∈ Finset.range (n + 1), ah k * v 1 1 (n - k) * v 2 1 (n + k) = 0 := by
        have hrhs : ∑ k ∈ Finset.range (n + 1), ah k * v 1 1 (n - k) * v 2 1 (n + k) =
            ∑ k ∈ Finset.range (n + 2),
              (if k < n + 1 then ah k * v 1 1 (n + 1 - 1 - k) * v 2 1 (n + 1 - 1 + k) else 0) := by
          conv_rhs => rw [Finset.sum_range_succ, if_neg (by omega), add_zero]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [if_pos (Finset.mem_range.mp hk)]
          simp
        rw [hrhs, Finset.mul_sum, ← Finset.sum_sub_distrib]
        have hstep : ∑ k ∈ Finset.range (n + 2),
            ((1 - X ^ (n + 1)) * (1 - X ^ (2 * (n + 1) + 1)) *
              (ah k * v 1 1 (n + 1 - k) * v 2 1 (n + 1 + k)) -
            (if k < n + 1 then ah k * v 1 1 (n + 1 - 1 - k) * v 2 1 (n + 1 - 1 + k) else 0)) =
            ∑ k ∈ Finset.range (n + 2),
              (aj (n + 1) k - if k = 0 then 0 else aj (n + 1) (k - 1)) := by
          refine Finset.sum_congr rfl fun k hk =>
            wz_step (n + 1) (by omega) k (by have := Finset.mem_range.mp hk; omega)
        rw [hstep]
        have htel : ∀ m : ℕ, ∑ k ∈ Finset.range (m + 1),
            (aj (n + 1) k - if k = 0 then 0 else aj (n + 1) (k - 1)) = aj (n + 1) m := by
          intro m
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm, if_neg (by omega)]
            simp
        rw [htel (n + 1)]
        simp [aj]
      exact sub_eq_zero.mp hdiff
    rw [← ih] at hmul
    have h1 : (1 - X ^ (n + 1)) * v 1 1 (n + 1) = v 1 1 n := by
      have := aa (a := 1) (step := 1) (n := n) (by omega)
      have heq : 1 + n * 1 = n + 1 := by omega
      rwa [heq] at this
    have h2 : (1 - X ^ (2 * (n + 1) + 1)) * v 3 2 (n + 1) = v 3 2 n := by
      have := aa (a := 3) (step := 2) (n := n) (by omega)
      have heq : 3 + n * 2 = 2 * (n + 1) + 1 := by omega
      rwa [heq] at this
    have hmul2 : (1 - X ^ (n + 1)) * (1 - X ^ (2 * (n + 1) + 1)) *
        (v 1 1 (n + 1) * v 3 2 (n + 1)) =
        v 1 1 n * v 3 2 n := by
      calc (1 - X ^ (n + 1)) * (1 - X ^ (2 * (n + 1) + 1)) *
            (v 1 1 (n + 1) * v 3 2 (n + 1))
          = ((1 - X ^ (n + 1)) * v 1 1 (n + 1)) *
            ((1 - X ^ (2 * (n + 1) + 1)) * v 3 2 (n + 1)) := by ring
        _ = v 1 1 n * v 3 2 n := by rw [h1, h2]
    have heq := hmul2.trans hmul.symm
    have hinv1 := o (m := n + 1) (by omega)
    have hinv2 := o (m := 2 * (n + 1) + 1) (by omega)
    have hprod : (geom (n + 1) * geom (2 * (n + 1) + 1)) *
        ((1 - X ^ (n + 1)) * (1 - X ^ (2 * (n + 1) + 1))) = 1 := by
      calc (geom (n + 1) * geom (2 * (n + 1) + 1)) *
            ((1 - X ^ (n + 1)) * (1 - X ^ (2 * (n + 1) + 1)))
          = ((1 - X ^ (n + 1)) * geom (n + 1)) *
            ((1 - X ^ (2 * (n + 1) + 1)) * geom (2 * (n + 1) + 1)) := by ring
        _ = 1 * 1 := by rw [hinv1, hinv2]
        _ = 1 := one_mul 1
    calc v 1 1 (n + 1) * v 3 2 (n + 1)
        = (geom (n + 1) * geom (2 * (n + 1) + 1)) *
            ((1 - X ^ (n + 1)) * (1 - X ^ (2 * (n + 1) + 1)) *
              (v 1 1 (n + 1) * v 3 2 (n + 1))) := by
          rw [← mul_assoc, hprod, one_mul]
      _ = (geom (n + 1) * geom (2 * (n + 1) + 1)) *
            ((1 - X ^ (n + 1)) * (1 - X ^ (2 * (n + 1) + 1)) *
              (∑ k ∈ Finset.range (n + 2), ah k * v 1 1 (n + 1 - k) * v 2 1 (n + 1 + k))) := by
          rw [heq]
      _ = ∑ k ∈ Finset.range (n + 2), ah k * v 1 1 (n + 1 - k) * v 2 1 (n + 1 + k) := by
          rw [← mul_assoc, hprod, one_mul]

/-! ### Part 4: Formal q-Binomial Theorem, Heine q-Gauss, and Lemma 2 -/

private noncomputable def al (N : ℕ) (a z : PowerSeries ℤ) : PowerSeries ℤ :=
  ∑ n ∈ Finset.range (N + 1), ab a n * v 1 1 n * z ^ n

private lemma qBinomSum_step (N : ℕ) (a z : PowerSeries ℤ) (hz : constantCoeff z = 0) :
    e N ((1 - z) * al N a z) ((1 - a * z) * al N a (z * X)) := by
  have hdiff : e N ((1 - z) * al N a z - (1 - a * z) * al N a (z * X)) 0 := by
    have hsplit : (1 - z) * al N a z - (1 - a * z) * al N a (z * X) =
        (∑ n ∈ Finset.range (N + 1), ab a n * v 1 1 n * z ^ n * (1 - X ^ n)) -
        (∑ n ∈ Finset.range (N + 1), ab a n * v 1 1 n * z ^ (n + 1) * (1 - a * X ^ n)) := by
      unfold al
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_pow]; ring
    rw [hsplit]
    have hs1 : ∑ n ∈ Finset.range (N + 1), ab a n * v 1 1 n * z ^ n * (1 - X ^ n) =
        ∑ m ∈ Finset.range N, ab a (m + 1) * v 1 1 m * z ^ (m + 1) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, sub_self, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hm1 : (1 - X ^ (m + 1)) * v 1 1 (m + 1) = v 1 1 m := by
        have := aa (a := 1) (step := 1) (n := m) (by omega)
        have heq : 1 + m * 1 = m + 1 := by omega
        rwa [heq] at this
      calc ab a (m + 1) * v 1 1 (m + 1) * z ^ (m + 1) * (1 - X ^ (m + 1))
          = ab a (m + 1) * ((1 - X ^ (m + 1)) * v 1 1 (m + 1)) * z ^ (m + 1) := by ring
        _ = ab a (m + 1) * v 1 1 m * z ^ (m + 1) := by rw [hm1]
    have hs2 : ∑ n ∈ Finset.range (N + 1), ab a n * v 1 1 n * z ^ (n + 1) * (1 - a * X ^ n) =
        (∑ m ∈ Finset.range N, ab a (m + 1) * v 1 1 m * z ^ (m + 1)) +
        ab a N * v 1 1 N * z ^ (N + 1) * (1 - a * X ^ N) := by
      rw [Finset.sum_range_succ]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [ac]; ring
    rw [hs1, hs2, sub_add_eq_sub_sub, sub_self, zero_sub]
    have hz0 : e N (z ^ (N + 1)) 0 := modEq_zero_of_const_zero_pow (by omega) hz
    have hmul0 : e N (-(ab a N * v 1 1 N * z ^ (N + 1) * (1 - a * X ^ N))) 0 := by
      have : -(ab a N * v 1 1 N * z ^ (N + 1) * (1 - a * X ^ N)) =
          (-(ab a N * v 1 1 N * (1 - a * X ^ N))) * z ^ (N + 1) := by ring
      rw [this]
      have h0 := (e.refl (-(ab a N * v 1 1 N * (1 - a * X ^ N)))).mul hz0
      rwa [mul_zero] at h0
    exact hmul0
  intro d hd
  have h0 := hdiff d hd
  simp only [map_sub, map_zero] at h0
  linarith

private lemma am (N : ℕ) (a z : PowerSeries ℤ) (hz : constantCoeff z = 0) :
    e N (ab z (N + 1) * al N a z) (ab (a * z) (N + 1)) := by
  have hiter : ∀ M : ℕ,
      e N (ab z M * al N a z) (ab (a * z) M * al N a (z * X ^ M)) := by
    intro M
    induction M with
    | zero => simp [ab, e.refl]
    | succ M ih =>
      have hzM : constantCoeff (z * X ^ M) = 0 := by simp [hz]
      have hst := qBinomSum_step N a (z * X ^ M) hzM
      rw [ac, ac]
      have h1 : e N (ab z M * (1 - z * X ^ M) * al N a z)
          ((1 - z * X ^ M) * (ab z M * al N a z)) := by
        rw [show ab z M * (1 - z * X ^ M) * al N a z =
          (1 - z * X ^ M) * (ab z M * al N a z) by ring]
        exact e.refl _
      have h2 := (e.refl (1 - z * X ^ M)).mul ih
      have h3 : e N ((1 - z * X ^ M) * (ab (a * z) M * al N a (z * X ^ M)))
          (ab (a * z) M * ((1 - z * X ^ M) * al N a (z * X ^ M))) := by
        rw [show (1 - z * X ^ M) * (ab (a * z) M * al N a (z * X ^ M)) =
          ab (a * z) M * ((1 - z * X ^ M) * al N a (z * X ^ M)) by ring]
        exact e.refl _
      have h4 := (e.refl (ab (a * z) M)).mul hst
      have h5 : ab (a * z) M * ((1 - a * (z * X ^ M)) * al N a (z * X ^ M * X)) =
          ab (a * z) M * (1 - a * z * X ^ M) * al N a (z * X ^ (M + 1)) := by
        rw [pow_succ]; ring
      rw [h5] at h4
      exact ((h1.trans h2).trans h3).trans h4
  have hN := hiter (N + 1)
  have htriv : e N (al N a (z * X ^ (N + 1))) 1 := by
    unfold al
    rw [Finset.sum_range_succ']
    simp only [sPoch_zero, y, pow_zero, mul_one]
    have hrest : e N (∑ k ∈ Finset.range N, ab a (k + 1) * v 1 1 (k + 1) *
        (z * X ^ (N + 1)) ^ (k + 1)) 0 := by
      have : (0 : PowerSeries ℤ) = ∑ _k ∈ Finset.range N, (0 : PowerSeries ℤ) := by simp
      rw [this]
      refine e.sum _ _ _ fun k _ => ?_
      have heq : ab a (k + 1) * v 1 1 (k + 1) * (z * X ^ (N + 1)) ^ (k + 1) =
          X ^ (N + 1) * (ab a (k + 1) * v 1 1 (k + 1) * z ^ (k + 1) * (X ^ (N + 1)) ^ k) := by
        rw [mul_pow, pow_succ]; ring
      rw [heq]
      exact l (by omega) _
    simpa using hrest.add (e.refl 1)
  exact hN.trans (by simpa using (e.refl (ab (a * z) (N + 1))).mul htriv)

private lemma heine_q_gauss_modEq (N k : ℕ) :
    e N
      (ab (X ^ (2 * k + 3)) (N + 1) * ab (-X) (N + 1) *
        ∑ r ∈ Finset.range (N + 1),
          ab (X ^ (k + 1)) r * ab (-(X ^ (k + 1))) r *
            v 1 1 r * v (2 * k + 3) 1 r * (-X) ^ r)
      (ab (X ^ (k + 2)) (N + 1) * ab (-(X ^ (k + 2))) (N + 1)) := by
  set a : PowerSeries ℤ := X ^ (k + 1)
  set b : PowerSeries ℤ := -(X ^ (k + 1))
  set c : PowerSeries ℤ := X ^ (2 * k + 3)
  set z : PowerSeries ℤ := -X
  set d : PowerSeries ℤ := -(X ^ (k + 2))
  have hb0 : constantCoeff b = 0 := by simp [b]
  have hc0 : constantCoeff c = 0 := by simp [c]
  have hz0 : constantCoeff z = 0 := by simp [z]
  have hd0 : constantCoeff d = 0 := by simp [d]
  have hdb : d * b = c := by
    simp only [d, b, c]
    rw [neg_mul_neg, ← pow_add]; congr 1; omega
  have haz : a * z = d := by
    simp only [a, z, d]
    rw [mul_neg, ← pow_succ]
  have hbz : b * z = X ^ (k + 2) := by
    simp only [b, z]
    rw [neg_mul_neg, ← pow_succ]
  -- Cancel unit ab b (N + 1)
  refine e.cancel_unit (u := ab b (N + 1)) (ae hb0 (N + 1)) ?_
  -- Step 1: For each r, rewrite ab b r * (ab c (N+1) * v (2k+3) 1 r)
  have hterm : ∀ r ∈ Finset.range (N + 1),
      e N
        (ab b (N + 1) * (ab c (N + 1) * ab z (N + 1) *
          (ab a r * ab b r * v 1 1 r * v (2 * k + 3) 1 r * z ^ r)))
        (ab b (N + 1) * (ab z (N + 1) * (ab a r * v 1 1 r * z ^ r) *
          (ab b (N + 1) * al N d (b * X ^ r)))) := by
    intro r _
    have hcr : e N (ab c (N + 1) * v (2 * k + 3) 1 r) (ab (c * X ^ r) (N + 1)) := by
      have h1 : e N (ab c r * ab (c * X ^ r) (N + 1)) (ab c (N + 1)) :=
        af hc0 r
      have hinv : ab c r * v (2 * k + 3) 1 r = 1 := by
        rw [show ab c r = t (2 * k + 3) 1 r from ag (2 * k + 3) r]
        exact w (by omega) r
      have h2 := h1.symm.mul (e.refl (v (2 * k + 3) 1 r))
      have h3 : ab c r * ab (c * X ^ r) (N + 1) * v (2 * k + 3) 1 r =
          ab (c * X ^ r) (N + 1) := by
        calc ab c r * ab (c * X ^ r) (N + 1) * v (2 * k + 3) 1 r
            = (ab c r * v (2 * k + 3) 1 r) * ab (c * X ^ r) (N + 1) := by ring
          _ = 1 * ab (c * X ^ r) (N + 1) := by rw [hinv]
          _ = ab (c * X ^ r) (N + 1) := one_mul _
      rwa [h3] at h2
    have hqb : e N (ab (b * X ^ r) (N + 1) * al N d (b * X ^ r))
        (ab (c * X ^ r) (N + 1)) := by
      have := am N d (b * X ^ r) (by simp [hb0])
      rwa [← mul_assoc, hdb] at this
    have hbr : e N (ab b r * ab (c * X ^ r) (N + 1))
        (ab b (N + 1) * al N d (b * X ^ r)) := by
      have h1 := (e.refl (ab b r)).mul hqb.symm
      have h2 := (af (N := N) hb0 r).mul (e.refl (al N d (b * X ^ r)))
      have heq : ab b r * (ab (b * X ^ r) (N + 1) * al N d (b * X ^ r)) =
          ab b r * ab (b * X ^ r) (N + 1) * al N d (b * X ^ r) := by ring
      rw [heq] at h1
      exact h1.trans h2
    have hcomb : e N
        (ab b r * (ab c (N + 1) * v (2 * k + 3) 1 r))
        (ab b (N + 1) * al N d (b * X ^ r)) :=
      ((e.refl (ab b r)).mul hcr).trans hbr
    have hl : ab b (N + 1) * (ab c (N + 1) * ab z (N + 1) *
        (ab a r * ab b r * v 1 1 r * v (2 * k + 3) 1 r * z ^ r)) =
        ab b (N + 1) * (ab z (N + 1) * (ab a r * v 1 1 r * z ^ r)) *
          (ab b r * (ab c (N + 1) * v (2 * k + 3) 1 r)) := by ring
    have hr : ab b (N + 1) * (ab z (N + 1) * (ab a r * v 1 1 r * z ^ r) *
        (ab b (N + 1) * al N d (b * X ^ r))) =
        ab b (N + 1) * (ab z (N + 1) * (ab a r * v 1 1 r * z ^ r)) *
          (ab b (N + 1) * al N d (b * X ^ r)) := by ring
    rw [hl, hr]
    exact (e.refl _).mul hcomb
  -- Sum over r and swap sums
  have hstep1 : e N
      (ab b (N + 1) * (ab c (N + 1) * ab z (N + 1) *
        ∑ r ∈ Finset.range (N + 1),
          ab a r * ab b r * v 1 1 r * v (2 * k + 3) 1 r * z ^ r))
      (ab b (N + 1) * (ab b (N + 1) *
        ∑ m ∈ Finset.range (N + 1),
          ab d m * v 1 1 m * b ^ m * (ab z (N + 1) * al N a (z * X ^ m)))) := by
    have h1 : e N
        (∑ r ∈ Finset.range (N + 1),
          ab b (N + 1) * (ab c (N + 1) * ab z (N + 1) *
            (ab a r * ab b r * v 1 1 r * v (2 * k + 3) 1 r * z ^ r)))
        (∑ r ∈ Finset.range (N + 1),
          ab b (N + 1) * (ab z (N + 1) * (ab a r * v 1 1 r * z ^ r) *
            (ab b (N + 1) * al N d (b * X ^ r)))) :=
      e.sum _ _ _ hterm
    have hl : ab b (N + 1) * (ab c (N + 1) * ab z (N + 1) *
        ∑ r ∈ Finset.range (N + 1),
          ab a r * ab b r * v 1 1 r * v (2 * k + 3) 1 r * z ^ r) =
        ∑ r ∈ Finset.range (N + 1),
          ab b (N + 1) * (ab c (N + 1) * ab z (N + 1) *
            (ab a r * ab b r * v 1 1 r * v (2 * k + 3) 1 r * z ^ r)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have hr : (∑ r ∈ Finset.range (N + 1),
          ab b (N + 1) * (ab z (N + 1) * (ab a r * v 1 1 r * z ^ r) *
            (ab b (N + 1) * al N d (b * X ^ r)))) =
        ab b (N + 1) * (ab b (N + 1) *
          ∑ m ∈ Finset.range (N + 1),
            ab d m * v 1 1 m * b ^ m * (ab z (N + 1) * al N a (z * X ^ m))) := by
      simp only [al, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm r m]
      ring
    rw [hl, ← hr]
    exact h1
  -- Step 2: Evaluate inner al N a (z * X ^ m)
  have hstep2 : e N
      (∑ m ∈ Finset.range (N + 1),
        ab d m * v 1 1 m * b ^ m * (ab z (N + 1) * al N a (z * X ^ m)))
      (ab d (N + 1) * al N z b) := by
    have hinner : ∀ m ∈ Finset.range (N + 1),
        e N
          (ab d m * v 1 1 m * b ^ m * (ab z (N + 1) * al N a (z * X ^ m)))
          (ab d (N + 1) * (ab z m * v 1 1 m * b ^ m)) := by
      intro m _
      have hz_sh : e N (ab z (N + 1)) (ab z m * ab (z * X ^ m) (N + 1)) :=
        (af hz0 m).symm
      have hqb1 : e N (ab (z * X ^ m) (N + 1) * al N a (z * X ^ m))
          (ab (d * X ^ m) (N + 1)) := by
        have := am N a (z * X ^ m) (by simp [hz0])
        rwa [← mul_assoc, haz] at this
      have hd_sh : e N (ab d m * ab (d * X ^ m) (N + 1)) (ab d (N + 1)) :=
        af hd0 m
      have h1 : e N (ab z (N + 1) * al N a (z * X ^ m))
          (ab z m * ab (d * X ^ m) (N + 1)) := by
        have := hz_sh.mul (e.refl (al N a (z * X ^ m)))
        have h2 := (e.refl (ab z m)).mul hqb1
        have heq : ab z m * ab (z * X ^ m) (N + 1) * al N a (z * X ^ m) =
            ab z m * (ab (z * X ^ m) (N + 1) * al N a (z * X ^ m)) := by ring
        rw [heq] at this
        exact this.trans h2
      have h2 := (e.refl (ab d m * v 1 1 m * b ^ m)).mul h1
      have heq1 : ab d m * v 1 1 m * b ^ m * (ab z m * ab (d * X ^ m) (N + 1)) =
          (ab d m * ab (d * X ^ m) (N + 1)) * (ab z m * v 1 1 m * b ^ m) := by ring
      rw [heq1] at h2
      exact h2.trans (hd_sh.mul (e.refl _))
    have hsum := e.sum _ _ _ hinner
    unfold al
    rwa [Finset.mul_sum]
  -- Step 3: Evaluate ab b (N + 1) * al N z b
  have hstep3 : e N
      (ab b (N + 1) * (ab b (N + 1) * (ab d (N + 1) * al N z b)))
      (ab b (N + 1) * (ab (X ^ (k + 2)) (N + 1) * ab d (N + 1))) := by
    have hqb2 : e N (ab b (N + 1) * al N z b) (ab (X ^ (k + 2)) (N + 1)) := by
      have := am N z b hb0
      rwa [mul_comm z b, hbz] at this
    have heq : ab b (N + 1) * (ab b (N + 1) * (ab d (N + 1) * al N z b)) =
        ab b (N + 1) * ((ab b (N + 1) * al N z b) * ab d (N + 1)) := by ring
    rw [heq]
    exact (e.refl _).mul (hqb2.mul (e.refl _))
  exact (hstep1.trans ((e.refl _).mul ((e.refl _).mul hstep2))).trans hstep3

private noncomputable def an (N k : ℕ) : PowerSeries ℤ :=
  ∑ r ∈ Finset.range (N + 1),
    C ((-1 : ℤ) ^ r) * X ^ r * t 2 2 (k + r) * v 1 1 r * v 1 1 (2 * k + r + 1)

private lemma qPoch_two_two_split (k r : ℕ) :
    t 2 2 (k + r) = t 2 2 k * (ab (X ^ (k + 1)) r * ab (-(X ^ (k + 1))) r) := by
  unfold t ab
  rw [Finset.prod_range_add, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have h1 : ((1 : PowerSeries ℤ) - X ^ (k + 1) * X ^ j) * (1 - -(X ^ (k + 1)) * X ^ j) =
      1 - (X ^ (k + 1) * X ^ j) ^ 2 := by ring
  rw [h1, ← pow_add, ← pow_mul]
  congr 2
  omega

private lemma Dsum_recurrence (N k : ℕ) :
    e N (an N k + X ^ (2 * k + 3) * an N (k + 1)) 1 := by
  -- First combine the two sums into (1 - X^(2k+2)) * W
  set W : PowerSeries ℤ := ∑ r ∈ Finset.range (N + 1),
    C ((-1 : ℤ) ^ r) * X ^ r * t 2 2 (k + r) * v 1 1 r * v 1 1 (2 * k + r + 2)
  have hcomb : e N (an N k + X ^ (2 * k + 3) * an N (k + 1)) ((1 - X ^ (2 * k + 2)) * W) := by
    have hshift : e N (X ^ (2 * k + 3) * an N (k + 1))
        (∑ r ∈ Finset.range (N + 1),
          if r = 0 then 0 else
            C ((-1 : ℤ) ^ (r - 1)) * X ^ (2 * k + 3 + (r - 1)) * t 2 2 (k + r) *
              v 1 1 (r - 1) * v 1 1 (2 * k + r + 2)) := by
      unfold an
      rw [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero]
      have hlast : e N
          (X ^ (2 * k + 3) * (C ((-1 : ℤ) ^ N) * X ^ N * t 2 2 (k + 1 + N) *
            v 1 1 N * v 1 1 (2 * (k + 1) + N + 1))) 0 := by
        have heq : X ^ (2 * k + 3) * (C ((-1 : ℤ) ^ N) * X ^ N * t 2 2 (k + 1 + N) *
            v 1 1 N * v 1 1 (2 * (k + 1) + N + 1)) =
            X ^ (N + 2 * k + 3) * (C ((-1 : ℤ) ^ N) * t 2 2 (k + 1 + N) *
              v 1 1 N * v 1 1 (2 * (k + 1) + N + 1)) := by
          rw [show N + 2 * k + 3 = (2 * k + 3) + N by omega, pow_add]; ring
        rw [heq]
        exact l (by omega) _
      have heq_sum : ∑ x ∈ Finset.range N,
            X ^ (2 * k + 3) * (C ((-1 : ℤ) ^ x) * X ^ x * t 2 2 (k + 1 + x) *
              v 1 1 x * v 1 1 (2 * (k + 1) + x + 1)) =
          ∑ x ∈ Finset.range N,
            if x + 1 = 0 then 0 else
              C ((-1 : ℤ) ^ (x + 1 - 1)) * X ^ (2 * k + 3 + (x + 1 - 1)) * t 2 2 (k + (x + 1)) *
                v 1 1 (x + 1 - 1) * v 1 1 (2 * k + (x + 1) + 2) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [if_neg (by omega)]
        have h1 : x + 1 - 1 = x := by omega
        have h2 : k + 1 + x = k + (x + 1) := by omega
        have h3 : 2 * (k + 1) + x + 1 = 2 * k + (x + 1) + 2 := by omega
        rw [h1, h2, h3, pow_add]; ring
      rw [heq_sum]
      simpa using (e.refl _).add hlast
    have hadd := (e.refl (an N k)).add hshift
    have heqW : an N k + (∑ r ∈ Finset.range (N + 1),
          if r = 0 then 0 else
            C ((-1 : ℤ) ^ (r - 1)) * X ^ (2 * k + 3 + (r - 1)) * t 2 2 (k + r) *
              v 1 1 (r - 1) * v 1 1 (2 * k + r + 2)) =
        (1 - X ^ (2 * k + 2)) * W := by
      unfold an
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hd1 : (1 - X ^ (2 * k + r + 2)) * v 1 1 (2 * k + r + 2) = v 1 1 (2 * k + r + 1) := by
        have := aa (a := 1) (step := 1) (n := 2 * k + r + 1) (by omega)
        have heq : 1 + (2 * k + r + 1) * 1 = 2 * k + r + 2 := by omega
        rwa [heq] at this
      by_cases hr0 : r = 0
      · subst hr0
        rw [if_pos rfl, add_zero, ← hd1]; ring
      · rw [if_neg hr0]
        have hd2 : (1 - X ^ r) * v 1 1 r = v 1 1 (r - 1) := by
          have hr1 : r = (r - 1) + 1 := by omega
          conv_lhs => rw [hr1]
          have := aa (a := 1) (step := 1) (n := r - 1) (by omega)
          have heq : 1 + (r - 1) * 1 = r - 1 + 1 := by omega
          rwa [heq] at this
        have hsgn : (-1 : ℤ) ^ (r - 1) = -((-1 : ℤ) ^ r) := by
          have hr1 : r = (r - 1) + 1 := by omega
          conv_rhs => rw [hr1, pow_succ]
          ring
        have hpow : (X : PowerSeries ℤ) ^ (2 * k + 3 + (r - 1)) = X ^ r * X ^ (2 * k + 2) := by
          rw [← pow_add]; congr 1; omega
        have hpow2 : (X : PowerSeries ℤ) ^ (2 * k + r + 2) = X ^ r * X ^ (2 * k + 2) := by
          rw [← pow_add]; congr 1; omega
        rw [hsgn, map_neg, hpow, ← hd1, ← hd2, hpow2]
        ring
    rwa [heqW] at hadd
  -- Now prove e N ((1 - X^(2k+2)) * W) 1 via Heine q-Gauss!
  have hW : e N ((1 - X ^ (2 * k + 2)) * W) 1 := by
    have hhg := heine_q_gauss_modEq N k
    -- Rewrite W in terms of the q-Gauss sum
    have hW_rw : W = t 2 2 k * v 1 1 (2 * k + 2) *
        ∑ r ∈ Finset.range (N + 1),
          ab (X ^ (k + 1)) r * ab (-(X ^ (k + 1))) r *
            v 1 1 r * v (2 * k + 3) 1 r * (-X) ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [qPoch_two_two_split k r]
      have hinv_split : v 1 1 (2 * k + r + 2) = v 1 1 (2 * k + 2) * v (2 * k + 3) 1 r := by
        unfold v
        rw [show 2 * k + r + 2 = (2 * k + 2) + r by omega, Finset.prod_range_add]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        congr 1; omega
      have hnegX : (-X : PowerSeries ℤ) ^ r = C ((-1 : ℤ) ^ r) * X ^ r := by
        rw [show (-X : PowerSeries ℤ) = C (-1 : ℤ) * X by simp, mul_pow, map_pow]
      rw [hinv_split, hnegX]; ring
    -- Multiply both sides by u = t 1 1 (2k+2) * ab (X^(2k+3)) (N+1) * ab (-X) (N+1)
    set u : PowerSeries ℤ := t 1 1 (2 * k + 2) * ab (X ^ (2 * k + 3)) (N + 1) * ab (-X) (N + 1)
    have hu : constantCoeff u = 1 := by
      have h1 : constantCoeff (t 1 1 (2 * k + 2)) = 1 := by
        rw [← ag]
        exact ae (by simp) _
      have h2 := ae (a := X ^ (2 * k + 3)) (by simp) (N + 1)
      have h3 := ae (a := -X) (by simp) (N + 1)
      simp [u, h1, h2, h3]
    refine e.cancel_unit hu ?_
    rw [mul_one, hW_rw]
    have hcancel_inv : t 1 1 (2 * k + 2) * v 1 1 (2 * k + 2) = 1 :=
      w (by omega) _
    have hlhs : u * ((1 - X ^ (2 * k + 2)) * (t 2 2 k * v 1 1 (2 * k + 2) *
        ∑ r ∈ Finset.range (N + 1),
          ab (X ^ (k + 1)) r * ab (-(X ^ (k + 1))) r *
            v 1 1 r * v (2 * k + 3) 1 r * (-X) ^ r)) =
        (1 - X ^ (2 * k + 2)) * t 2 2 k *
          (ab (X ^ (2 * k + 3)) (N + 1) * ab (-X) (N + 1) *
            ∑ r ∈ Finset.range (N + 1),
              ab (X ^ (k + 1)) r * ab (-(X ^ (k + 1))) r *
                v 1 1 r * v (2 * k + 3) 1 r * (-X) ^ r) := by
      simp only [u]
      calc t 1 1 (2 * k + 2) * ab (X ^ (2 * k + 3)) (N + 1) * ab (-X) (N + 1) *
            ((1 - X ^ (2 * k + 2)) * (t 2 2 k * v 1 1 (2 * k + 2) *
              ∑ r ∈ Finset.range (N + 1),
                ab (X ^ (k + 1)) r * ab (-(X ^ (k + 1))) r *
                  v 1 1 r * v (2 * k + 3) 1 r * (-X) ^ r))
          = (t 1 1 (2 * k + 2) * v 1 1 (2 * k + 2)) *
              ((1 - X ^ (2 * k + 2)) * t 2 2 k *
                (ab (X ^ (2 * k + 3)) (N + 1) * ab (-X) (N + 1) *
                  ∑ r ∈ Finset.range (N + 1),
                    ab (X ^ (k + 1)) r * ab (-(X ^ (k + 1))) r *
                      v 1 1 r * v (2 * k + 3) 1 r * (-X) ^ r)) := by ring
        _ = _ := by rw [hcancel_inv, one_mul]
    rw [hlhs]
    have h1 := (e.refl ((1 - X ^ (2 * k + 2)) * t 2 2 k)).mul hhg
    -- Both sides equal ab X (N+1) * ab (-X) (N+1) mod X^(N+1)!
    have hrhs_eq : e N
        ((1 - X ^ (2 * k + 2)) * t 2 2 k *
          (ab (X ^ (k + 2)) (N + 1) * ab (-(X ^ (k + 2))) (N + 1)))
        (ab X (N + 1) * ab (-X) (N + 1)) := by
      have hprod1 : (1 - X ^ (2 * k + 2)) * t 2 2 k = t 2 2 (k + 1) := by
        rw [qPoch_succ]; ring_nf
      have hprod2 : ab (X ^ (k + 2)) (N + 1) * ab (-(X ^ (k + 2))) (N + 1) =
          ∏ j ∈ Finset.range (N + 1), (1 - X ^ (2 * (k + 1) + 2 + j * 2)) := by
        unfold ab
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have : ((1 : PowerSeries ℤ) - X ^ (k + 2) * X ^ j) * (1 - -(X ^ (k + 2)) * X ^ j) =
            1 - (X ^ (k + 2) * X ^ j) ^ 2 := by ring
        rw [this, ← pow_add, ← pow_mul]; congr 2; omega
      have hprod3 : t 2 2 (k + 1) * (∏ j ∈ Finset.range (N + 1), (1 - X ^ (2 * (k + 1) + 2 + j * 2))) =
          t 2 2 (k + 1 + (N + 1)) := by
        unfold t
        conv_rhs => rw [Finset.prod_range_add]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        congr 2; omega
      have hprod4 : ab X (N + 1) * ab (-X) (N + 1) = t 2 2 (N + 1) := by
        unfold ab t
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        have : ((1 : PowerSeries ℤ) - X * X ^ j) * (1 - -X * X ^ j) = 1 - (X * X ^ j) ^ 2 := by ring
        rw [this, ← pow_succ', ← pow_mul]; congr 2; omega
      rw [hprod1, hprod2, hprod3, hprod4]
      -- t 2 2 (k + 1 + (N + 1)) ≡ t 2 2 (N + 1) mod X^(N+1)
      have hsplit : t 2 2 (k + 1 + (N + 1)) =
          t 2 2 (N + 1) * ∏ j ∈ Finset.range (k + 1), (1 - X ^ (2 + (N + 1 + j) * 2)) := by
        unfold t
        rw [Nat.add_comm (k + 1) (N + 1), Finset.prod_range_add]
      rw [hsplit]
      have htail : e N (∏ j ∈ Finset.range (k + 1), (1 - X ^ (2 + (N + 1 + j) * 2))) 1 := by
        have : (1 : PowerSeries ℤ) = ∏ _j ∈ Finset.range (k + 1), (1 : PowerSeries ℤ) := by simp
        rw [this]
        refine e.prod _ _ _ fun j _ => ?_
        have h0 : e N (X ^ (2 + (N + 1 + j) * 2) * 1) 0 := l (by omega) 1
        simpa using (e.refl 1).sub h0
      simpa using (e.refl (t 2 2 (N + 1))).mul htail
    have hu_eq : e N u (ab X (N + 1) * ab (-X) (N + 1)) := by
      simp only [u]
      have h1 : t 1 1 (2 * k + 2) * ab (X ^ (2 * k + 3)) (N + 1) =
          ab X (2 * k + 2) * ab (X * X ^ (2 * k + 2)) (N + 1) := by
        rw [← ag 1 (2 * k + 2), pow_one, ← pow_succ']
      rw [h1]
      exact (af (a := X) (by simp) (2 * k + 2)).mul (e.refl _)
    exact (h1.trans hrhs_eq).trans hu_eq.symm
  exact hcomb.trans hW

private lemma Dsum_closed (N k : ℕ) :
    e N (an N k) (∑ m ∈ Finset.range (N + 1), C ((-1 : ℤ) ^ m) * X ^ (m ^ 2 + (2 * k + 2) * m)) := by
  have hind : ∀ M : ℕ, ∀ k' : ℕ,
      e N (an N k')
        ((∑ m ∈ Finset.range M, C ((-1 : ℤ) ^ m) * X ^ (m ^ 2 + (2 * k' + 2) * m)) +
          C ((-1 : ℤ) ^ M) * X ^ (M ^ 2 + (2 * k' + 2) * M) * an N (k' + M)) := by
    intro M
    induction M with
    | zero => intro k'; simp [e.refl]
    | succ M ih =>
      intro k'
      have hrec := Dsum_recurrence N k'
      have hstep : e N (an N k') (1 - X ^ (2 * k' + 3) * an N (k' + 1)) := by
        intro d hd
        have h0 := hrec d hd
        simp only [map_add, map_sub] at h0 ⊢
        linarith
      have hih := ih (k' + 1)
      have h1 := hstep.trans ((e.refl 1).sub ((e.refl (X ^ (2 * k' + 3))).mul hih))
      have h2 : 1 - X ^ (2 * k' + 3) *
          ((∑ m ∈ Finset.range M, C ((-1 : ℤ) ^ m) * X ^ (m ^ 2 + (2 * (k' + 1) + 2) * m)) +
            C ((-1 : ℤ) ^ M) * X ^ (M ^ 2 + (2 * (k' + 1) + 2) * M) * an N (k' + 1 + M)) =
          (∑ m ∈ Finset.range (M + 1), C ((-1 : ℤ) ^ m) * X ^ (m ^ 2 + (2 * k' + 2) * m)) +
            C ((-1 : ℤ) ^ (M + 1)) * X ^ ((M + 1) ^ 2 + (2 * k' + 2) * (M + 1)) * an N (k' + (M + 1)) := by
        rw [Finset.sum_range_succ']
        simp only [zero_pow (by norm_num : 2 ≠ 0), pow_zero, map_one, mul_zero, add_zero, mul_one]
        rw [mul_add, sub_add_eq_sub_sub, Finset.mul_sum]
        have hsum_eq : -∑ x ∈ Finset.range M,
              X ^ (2 * k' + 3) * (C ((-1 : ℤ) ^ x) * X ^ (x ^ 2 + (2 * (k' + 1) + 2) * x)) =
            ∑ x ∈ Finset.range M, C ((-1 : ℤ) ^ (x + 1)) * X ^ ((x + 1) ^ 2 + (2 * k' + 2) * (x + 1)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hs : (-1 : ℤ) ^ (x + 1) = -((-1 : ℤ) ^ x) := by rw [pow_succ]; ring
          rw [hs, map_neg]
          have hexp : (x + 1) ^ 2 + (2 * k' + 2) * (x + 1) =
              (2 * k' + 3) + (x ^ 2 + (2 * (k' + 1) + 2) * x) := by ring
          rw [hexp, pow_add]; ring
        have hrem_eq : -(X ^ (2 * k' + 3) *
              (C ((-1 : ℤ) ^ M) * X ^ (M ^ 2 + (2 * (k' + 1) + 2) * M) * an N (k' + 1 + M))) =
            C ((-1 : ℤ) ^ (M + 1)) * X ^ ((M + 1) ^ 2 + (2 * k' + 2) * (M + 1)) * an N (k' + (M + 1)) := by
          have hs : (-1 : ℤ) ^ (M + 1) = -((-1 : ℤ) ^ M) := by rw [pow_succ]; ring
          rw [hs, map_neg]
          have hexp : (M + 1) ^ 2 + (2 * k' + 2) * (M + 1) =
              (2 * k' + 3) + (M ^ 2 + (2 * (k' + 1) + 2) * M) := by ring
          have hk_eq : k' + 1 + M = k' + (M + 1) := by omega
          rw [hexp, pow_add, hk_eq]; ring
        calc 1 - ∑ x ∈ Finset.range M,
                X ^ (2 * k' + 3) * (C ((-1 : ℤ) ^ x) * X ^ (x ^ 2 + (2 * (k' + 1) + 2) * x)) -
              X ^ (2 * k' + 3) * (C ((-1 : ℤ) ^ M) * X ^ (M ^ 2 + (2 * (k' + 1) + 2) * M) * an N (k' + 1 + M))
            = (-∑ x ∈ Finset.range M,
                X ^ (2 * k' + 3) * (C ((-1 : ℤ) ^ x) * X ^ (x ^ 2 + (2 * (k' + 1) + 2) * x))) + 1 +
              -(X ^ (2 * k' + 3) * (C ((-1 : ℤ) ^ M) * X ^ (M ^ 2 + (2 * (k' + 1) + 2) * M) * an N (k' + 1 + M))) := by ring
          _ = _ := by rw [hsum_eq, hrem_eq]
      rwa [h2] at h1
  have hN := hind (N + 1) k
  have hrem0 : e N
      (C ((-1 : ℤ) ^ (N + 1)) * X ^ ((N + 1) ^ 2 + (2 * k + 2) * (N + 1)) * an N (k + (N + 1))) 0 := by
    have heq : C ((-1 : ℤ) ^ (N + 1)) * X ^ ((N + 1) ^ 2 + (2 * k + 2) * (N + 1)) * an N (k + (N + 1)) =
        X ^ ((N + 1) ^ 2 + (2 * k + 2) * (N + 1)) * (C ((-1 : ℤ) ^ (N + 1)) * an N (k + (N + 1))) := by ring
    rw [heq]
    refine l ?_ _
    nlinarith
  exact hN.trans (by simpa using (e.refl _).add hrem0)

/-! ### Part 5: Bailey Transform, Cancellation, and Mod 2 Reduction -/

private noncomputable def ao (N : ℕ) : PowerSeries ℤ :=
  ∑ n ∈ Finset.range (N + 1),
    C ((-1 : ℤ) ^ n) * X ^ n * t 2 2 n * v 1 1 n * v 3 2 n

private lemma altSeries_modEq (N : ℕ) :
    e N (ao N) ((1 - X) * ∑ j ∈ Finset.range (N + 1), C ((-1 : ℤ) ^ j) * X ^ (3 * j * (j + 1))) := by
  -- Step 1: Substitute ak and swap sums
  have hswap : ao N = ∑ k ∈ Finset.range (N + 1),
      ah k * (∑ n ∈ Finset.Icc k N,
        C ((-1 : ℤ) ^ n) * X ^ n * t 2 2 n * v 1 1 (n - k) * v 2 1 (n + k)) := by
    unfold ao
    have h1 : ∑ n ∈ Finset.range (N + 1),
          C ((-1 : ℤ) ^ n) * X ^ n * t 2 2 n * v 1 1 n * v 3 2 n =
        ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1),
          C ((-1 : ℤ) ^ n) * X ^ n * t 2 2 n * (ah k * v 1 1 (n - k) * v 2 1 (n + k)) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_assoc (C ((-1 : ℤ) ^ n) * X ^ n * t 2 2 n), ak n, Finset.mul_sum]
    rw [h1]
    have h2 : ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (n + 1),
          C ((-1 : ℤ) ^ n) * X ^ n * t 2 2 n * (ah k * v 1 1 (n - k) * v 2 1 (n + k)) =
        ∑ n ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
          if k ≤ n then
            C ((-1 : ℤ) ^ n) * X ^ n * t 2 2 n * (ah k * v 1 1 (n - k) * v 2 1 (n + k))
          else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k; simp only [Finset.mem_range, Finset.mem_filter]; omega
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun n _ => by ring
    ext n; simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]; omega
  -- Step 2: Each inner sum equals (1 - X) * (-1)^k * X^k * an N k mod X^(N+1)
  have hinner : ∀ k ∈ Finset.range (N + 1),
      e N
        (∑ n ∈ Finset.Icc k N,
          C ((-1 : ℤ) ^ n) * X ^ n * t 2 2 n * v 1 1 (n - k) * v 2 1 (n + k))
        ((1 - X) * C ((-1 : ℤ) ^ k) * X ^ k *
          ∑ m ∈ Finset.range (N + 1), C ((-1 : ℤ) ^ m) * X ^ (m ^ 2 + (2 * k + 2) * m)) := by
    intro k hk
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hreindex : ∑ n ∈ Finset.Icc k N,
          C ((-1 : ℤ) ^ n) * X ^ n * t 2 2 n * v 1 1 (n - k) * v 2 1 (n + k) =
        (1 - X) * C ((-1 : ℤ) ^ k) * X ^ k *
          ∑ r ∈ Finset.range (N - k + 1),
            C ((-1 : ℤ) ^ r) * X ^ r * t 2 2 (k + r) * v 1 1 r * v 1 1 (2 * k + r + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n - k) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
      · intro n1 hn1 n2 hn2 h; simp only [Finset.mem_Icc] at hn1 hn2; omega
      · intro r hr; simp only [Finset.mem_range] at hr
        exact ⟨k + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        have hkr : k + (n - k) = n := by omega
        have h2kr : 2 * k + (n - k) + 1 = n + k + 1 := by omega
        have hinv12 : (1 - X) * v 1 1 (n + k + 1) = v 2 1 (n + k) := by
          unfold v
          rw [Finset.prod_range_succ']
          have h1 : (1 - X) * geom (1 + 0 * 1) = 1 := by
            simpa using o (m := 1) (by omega)
          calc (1 - X) * ((∏ i ∈ Finset.range (n + k), geom (1 + (i + 1) * 1)) * geom (1 + 0 * 1))
              = (∏ i ∈ Finset.range (n + k), geom (1 + (i + 1) * 1)) * ((1 - X) * geom (1 + 0 * 1)) := by ring
            _ = ∏ i ∈ Finset.range (n + k), geom (1 + (i + 1) * 1) := by rw [h1, mul_one]
            _ = ∏ i ∈ Finset.range (n + k), geom (2 + i * 1) := by
                refine Finset.prod_congr rfl fun i _ => by congr 1; omega
        rw [hkr, h2kr]
        have hsgn : C ((-1 : ℤ) ^ k) * C ((-1 : ℤ) ^ (n - k)) = C ((-1 : ℤ) ^ n) := by
          rw [← map_mul, ← pow_add, hkr]
        have hX : (X : PowerSeries ℤ) ^ k * X ^ (n - k) = X ^ n := by rw [← pow_add, hkr]
        calc C ((-1 : ℤ) ^ n) * X ^ n * t 2 2 n * v 1 1 (n - k) * v 2 1 (n + k)
            = (C ((-1 : ℤ) ^ k) * C ((-1 : ℤ) ^ (n - k))) * (X ^ k * X ^ (n - k)) * t 2 2 n *
                v 1 1 (n - k) * ((1 - X) * v 1 1 (n + k + 1)) := by
              rw [hsgn, hX, hinv12]
          _ = (1 - X) * C ((-1 : ℤ) ^ k) * X ^ k *
                (C ((-1 : ℤ) ^ (n - k)) * X ^ (n - k) * t 2 2 n *
                  v 1 1 (n - k) * v 1 1 (n + k + 1)) := by ring
    rw [hreindex]
    -- Extend r-sum from N - k + 1 to N + 1 (extra terms have X^(k + r) with k + r > N)
    have hext : e N
        ((1 - X) * C ((-1 : ℤ) ^ k) * X ^ k *
          ∑ r ∈ Finset.range (N - k + 1),
            C ((-1 : ℤ) ^ r) * X ^ r * t 2 2 (k + r) * v 1 1 r * v 1 1 (2 * k + r + 1))
        ((1 - X) * C ((-1 : ℤ) ^ k) * X ^ k * an N k) := by
      unfold an
      have hsplit : ∑ r ∈ Finset.range (N + 1),
            C ((-1 : ℤ) ^ r) * X ^ r * t 2 2 (k + r) * v 1 1 r * v 1 1 (2 * k + r + 1) =
          (∑ r ∈ Finset.range (N - k + 1),
            C ((-1 : ℤ) ^ r) * X ^ r * t 2 2 (k + r) * v 1 1 r * v 1 1 (2 * k + r + 1)) +
          ∑ r ∈ Finset.range k,
            C ((-1 : ℤ) ^ (N - k + 1 + r)) * X ^ (N - k + 1 + r) * t 2 2 (k + (N - k + 1 + r)) *
              v 1 1 (N - k + 1 + r) * v 1 1 (2 * k + (N - k + 1 + r) + 1) := by
        rw [show N + 1 = (N - k + 1) + k by omega, Finset.sum_range_add]
      rw [hsplit, mul_add]
      have htail : e N
          ((1 - X) * C ((-1 : ℤ) ^ k) * X ^ k *
            ∑ r ∈ Finset.range k,
              C ((-1 : ℤ) ^ (N - k + 1 + r)) * X ^ (N - k + 1 + r) * t 2 2 (k + (N - k + 1 + r)) *
                v 1 1 (N - k + 1 + r) * v 1 1 (2 * k + (N - k + 1 + r) + 1)) 0 := by
        rw [Finset.mul_sum]
        have : (0 : PowerSeries ℤ) = ∑ _r ∈ Finset.range k, (0 : PowerSeries ℤ) := by simp
        rw [this]
        refine e.sum _ _ _ fun r _ => ?_
        have heq : (1 - X) * C ((-1 : ℤ) ^ k) * X ^ k *
              (C ((-1 : ℤ) ^ (N - k + 1 + r)) * X ^ (N - k + 1 + r) * t 2 2 (k + (N - k + 1 + r)) *
                v 1 1 (N - k + 1 + r) * v 1 1 (2 * k + (N - k + 1 + r) + 1)) =
            X ^ (k + (N - k + 1 + r)) * ((1 - X) * C ((-1 : ℤ) ^ k) * C ((-1 : ℤ) ^ (N - k + 1 + r)) *
              t 2 2 (k + (N - k + 1 + r)) * v 1 1 (N - k + 1 + r) *
                v 1 1 (2 * k + (N - k + 1 + r) + 1)) := by
          rw [pow_add]; ring
        rw [heq]
        exact l (by omega) _
      exact (by simpa using (e.refl _).add htail.symm)
    exact hext.trans ((e.refl _).mul (Dsum_closed N k))
  -- Step 3: Pair up k = 2j and k = 2j+1 and cancel!
  have h1 : e N (ao N)
      ((1 - X) * ∑ k ∈ Finset.range (2 * (N + 1)),
        ah k * C ((-1 : ℤ) ^ k) * X ^ k *
          ∑ m ∈ Finset.range (N + 1), C ((-1 : ℤ) ^ m) * X ^ (m ^ 2 + (2 * k + 2) * m)) := by
    rw [hswap]
    have hA : e N
        (∑ k ∈ Finset.range (N + 1),
          ah k * ∑ n ∈ Finset.Icc k N,
            C ((-1 : ℤ) ^ n) * X ^ n * t 2 2 n * v 1 1 (n - k) * v 2 1 (n + k))
        ((1 - X) * ∑ k ∈ Finset.range (N + 1),
          ah k * C ((-1 : ℤ) ^ k) * X ^ k *
            ∑ m ∈ Finset.range (N + 1), C ((-1 : ℤ) ^ m) * X ^ (m ^ 2 + (2 * k + 2) * m)) := by
      rw [Finset.mul_sum]
      refine e.sum _ _ _ fun k hk => ?_
      have := (e.refl (ah k)).mul (hinner k hk)
      have heq : ah k * ((1 - X) * C ((-1 : ℤ) ^ k) * X ^ k *
            ∑ m ∈ Finset.range (N + 1), C ((-1 : ℤ) ^ m) * X ^ (m ^ 2 + (2 * k + 2) * m)) =
          (1 - X) * (ah k * C ((-1 : ℤ) ^ k) * X ^ k *
            ∑ m ∈ Finset.range (N + 1), C ((-1 : ℤ) ^ m) * X ^ (m ^ 2 + (2 * k + 2) * m)) := by ring
      rwa [heq] at this
    -- Extend k-sum from N + 1 to 2 * (N + 1) (extra terms have X^k with k > N)
    have hB : e N
        (∑ k ∈ Finset.range (N + 1),
          ah k * C ((-1 : ℤ) ^ k) * X ^ k *
            ∑ m ∈ Finset.range (N + 1), C ((-1 : ℤ) ^ m) * X ^ (m ^ 2 + (2 * k + 2) * m))
        (∑ k ∈ Finset.range (2 * (N + 1)),
          ah k * C ((-1 : ℤ) ^ k) * X ^ k *
            ∑ m ∈ Finset.range (N + 1), C ((-1 : ℤ) ^ m) * X ^ (m ^ 2 + (2 * k + 2) * m)) := by
      conv_rhs => rw [show 2 * (N + 1) = (N + 1) + (N + 1) by omega, Finset.sum_range_add]
      have htail : e N
          (∑ k ∈ Finset.range (N + 1),
            ah (N + 1 + k) * C ((-1 : ℤ) ^ (N + 1 + k)) * X ^ (N + 1 + k) *
              ∑ m ∈ Finset.range (N + 1), C ((-1 : ℤ) ^ m) * X ^ (m ^ 2 + (2 * (N + 1 + k) + 2) * m)) 0 := by
        have : (0 : PowerSeries ℤ) = ∑ _k ∈ Finset.range (N + 1), (0 : PowerSeries ℤ) := by simp
        rw [this]
        refine e.sum _ _ _ fun k _ => ?_
        have heq : ah (N + 1 + k) * C ((-1 : ℤ) ^ (N + 1 + k)) * X ^ (N + 1 + k) *
              (∑ m ∈ Finset.range (N + 1), C ((-1 : ℤ) ^ m) * X ^ (m ^ 2 + (2 * (N + 1 + k) + 2) * m)) =
            X ^ (N + 1 + k) * (ah (N + 1 + k) * C ((-1 : ℤ) ^ (N + 1 + k)) *
              ∑ m ∈ Finset.range (N + 1), C ((-1 : ℤ) ^ m) * X ^ (m ^ 2 + (2 * (N + 1 + k) + 2) * m)) := by ring
        rw [heq]
        exact l (by omega) _
      have h0 := (e.refl (∑ k ∈ Finset.range (N + 1),
          ah k * C ((-1 : ℤ) ^ k) * X ^ k *
            ∑ m ∈ Finset.range (N + 1), C ((-1 : ℤ) ^ m) * X ^ (m ^ 2 + (2 * k + 2) * m))).add htail.symm
      rwa [add_zero] at h0
    exact hA.trans ((e.refl (1 - X)).mul hB)
  -- Now cancel even (2j) and odd (2j+1) terms!
  have hcancel : e N
      (∑ k ∈ Finset.range (2 * (N + 1)),
        ah k * C ((-1 : ℤ) ^ k) * X ^ k *
          ∑ m ∈ Finset.range (N + 1), C ((-1 : ℤ) ^ m) * X ^ (m ^ 2 + (2 * k + 2) * m))
      (∑ j ∈ Finset.range (N + 1), C ((-1 : ℤ) ^ j) * X ^ (3 * j * (j + 1))) := by
    have hpair : ∀ F : ℕ → PowerSeries ℤ,
        ∑ k ∈ Finset.range (2 * (N + 1)), F k =
          ∑ j ∈ Finset.range (N + 1), (F (2 * j) + F (2 * j + 1)) := by
      intro F
      induction (N + 1) with
      | zero => simp
      | succ M ih =>
        rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
          ih, Finset.sum_range_succ, add_assoc]
    rw [hpair]
    refine e.sum _ _ _ fun j _ => ?_
    have hev : (2 * j) % 2 = 0 := by omega
    have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
    have hdiv1 : (2 * j) / 2 = j := by omega
    have hdiv2 : (2 * j + 1) / 2 = j := by omega
    unfold ah
    rw [if_pos hev, if_neg hodd, hdiv1, hdiv2]
    have hpow2j : (-1 : ℤ) ^ (2 * j) = 1 := by rw [pow_mul]; simp
    have hpow2j1 : (-1 : ℤ) ^ (2 * j + 1) = -1 := by rw [pow_succ, hpow2j]; ring
    rw [hpow2j, hpow2j1, map_one, mul_one, map_neg, map_one]
    -- Split m-sum of even term into m = 0 and m = m' + 1
    conv_lhs =>
      arg 1
      rw [Finset.sum_range_succ']
    -- Split m-sum of odd term into m < N and m = N
    conv_lhs =>
      arg 2
      rw [Finset.sum_range_succ]
    simp only [zero_pow (by norm_num : 2 ≠ 0), pow_zero, map_one, mul_zero, add_zero, mul_one]
    have hev0 : C ((-1 : ℤ) ^ j) * X ^ (j * (3 * j + 1)) * X ^ (2 * j) * 1 =
        C ((-1 : ℤ) ^ j) * X ^ (3 * j * (j + 1)) := by
      rw [mul_one, mul_assoc, ← pow_add]; congr 2; ring
    have hcanc_sum :
        C ((-1 : ℤ) ^ j) * X ^ (j * (3 * j + 1)) * X ^ (2 * j) *
            (∑ x ∈ Finset.range N, C ((-1 : ℤ) ^ (x + 1)) * X ^ ((x + 1) ^ 2 + (2 * (2 * j) + 2) * (x + 1))) +
        C ((-1 : ℤ) ^ (j + 1)) * X ^ ((j + 1) * (3 * j + 2)) * -1 * X ^ (2 * j + 1) *
            (∑ x ∈ Finset.range N, C ((-1 : ℤ) ^ x) * X ^ (x ^ 2 + (2 * (2 * j + 1) + 2) * x)) = 0 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hs1 : (-1 : ℤ) ^ (x + 1) = -((-1 : ℤ) ^ x) := by rw [pow_succ]; ring
      have hs2 : (-1 : ℤ) ^ (j + 1) = -((-1 : ℤ) ^ j) := by rw [pow_succ]; ring
      rw [hs1, hs2, map_neg, map_neg]
      have hexp1 : (X : PowerSeries ℤ) ^ (j * (3 * j + 1)) * X ^ (2 * j) *
            X ^ ((x + 1) ^ 2 + (2 * (2 * j) + 2) * (x + 1)) =
          X ^ ((j + 1) * (3 * j + 2)) * X ^ (2 * j + 1) *
            X ^ (x ^ 2 + (2 * (2 * j + 1) + 2) * x) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
        congr 1; ring
      calc C ((-1 : ℤ) ^ j) * X ^ (j * (3 * j + 1)) * X ^ (2 * j) *
              (-C ((-1 : ℤ) ^ x) * X ^ ((x + 1) ^ 2 + (2 * (2 * j) + 2) * (x + 1))) +
            -C ((-1 : ℤ) ^ j) * X ^ ((j + 1) * (3 * j + 2)) * -1 * X ^ (2 * j + 1) *
              (C ((-1 : ℤ) ^ x) * X ^ (x ^ 2 + (2 * (2 * j + 1) + 2) * x))
          = -(C ((-1 : ℤ) ^ j) * C ((-1 : ℤ) ^ x)) *
              (X ^ (j * (3 * j + 1)) * X ^ (2 * j) *
                X ^ ((x + 1) ^ 2 + (2 * (2 * j) + 2) * (x + 1))) +
            (C ((-1 : ℤ) ^ j) * C ((-1 : ℤ) ^ x)) *
              (X ^ ((j + 1) * (3 * j + 2)) * X ^ (2 * j + 1) *
                X ^ (x ^ 2 + (2 * (2 * j + 1) + 2) * x)) := by ring
        _ = 0 := by rw [hexp1]; ring
    have hrem_odd : e N
        (C ((-1 : ℤ) ^ (j + 1)) * X ^ ((j + 1) * (3 * j + 2)) * -1 * X ^ (2 * j + 1) *
          (C ((-1 : ℤ) ^ N) * X ^ (N ^ 2 + (2 * (2 * j + 1) + 2) * N))) 0 := by
      have heq : C ((-1 : ℤ) ^ (j + 1)) * X ^ ((j + 1) * (3 * j + 2)) * -1 * X ^ (2 * j + 1) *
            (C ((-1 : ℤ) ^ N) * X ^ (N ^ 2 + (2 * (2 * j + 1) + 2) * N)) =
          X ^ ((j + 1) * (3 * j + 2) + (2 * j + 1) + (N ^ 2 + (2 * (2 * j + 1) + 2) * N)) *
            (C ((-1 : ℤ) ^ (j + 1)) * -1 * C ((-1 : ℤ) ^ N)) := by
        rw [pow_add, pow_add]; ring
      rw [heq]
      refine l ?_ _
      nlinarith
    have hrearr :
        C ((-1 : ℤ) ^ j) * X ^ (j * (3 * j + 1)) * X ^ (2 * j) *
            ((∑ x ∈ Finset.range N, C ((-1 : ℤ) ^ (x + 1)) * X ^ ((x + 1) ^ 2 + (2 * (2 * j) + 2) * (x + 1))) + 1) +
        C ((-1 : ℤ) ^ (j + 1)) * X ^ ((j + 1) * (3 * j + 2)) * -1 * X ^ (2 * j + 1) *
            ((∑ x ∈ Finset.range N, C ((-1 : ℤ) ^ x) * X ^ (x ^ 2 + (2 * (2 * j + 1) + 2) * x)) +
              C ((-1 : ℤ) ^ N) * X ^ (N ^ 2 + (2 * (2 * j + 1) + 2) * N)) =
        C ((-1 : ℤ) ^ j) * X ^ (3 * j * (j + 1)) +
        (C ((-1 : ℤ) ^ j) * X ^ (j * (3 * j + 1)) * X ^ (2 * j) *
            (∑ x ∈ Finset.range N, C ((-1 : ℤ) ^ (x + 1)) * X ^ ((x + 1) ^ 2 + (2 * (2 * j) + 2) * (x + 1))) +
          C ((-1 : ℤ) ^ (j + 1)) * X ^ ((j + 1) * (3 * j + 2)) * -1 * X ^ (2 * j + 1) *
            (∑ x ∈ Finset.range N, C ((-1 : ℤ) ^ x) * X ^ (x ^ 2 + (2 * (2 * j + 1) + 2) * x))) +
        C ((-1 : ℤ) ^ (j + 1)) * X ^ ((j + 1) * (3 * j + 2)) * -1 * X ^ (2 * j + 1) *
          (C ((-1 : ℤ) ^ N) * X ^ (N ^ 2 + (2 * (2 * j + 1) + 2) * N)) := by
      rw [← hev0]; ring
    rw [hrearr, hcanc_sum, add_zero]
    simpa using (e.refl _).add hrem_odd
  exact h1.trans ((e.refl (1 - X)).mul hcancel)

private lemma altSeries_mul_geom1 (k : ℕ) :
    coeff k (geom 1 * ao k) =
      coeff k (∑ j ∈ Finset.range (k + 1), C ((-1 : ℤ) ^ j) * X ^ (3 * j * (j + 1))) := by
  have h1 := ((e.refl (geom 1)).mul (altSeries_modEq k)) k (le_refl k)
  have hinv : geom 1 * (1 - X) = 1 := by
    rw [mul_comm]; simpa using o (m := 1) (by omega)
  rwa [← mul_assoc, hinv, one_mul] at h1

private lemma altSeries_term_eq (n : ℕ) :
    C ((-1 : ℤ) ^ n) * X ^ n * t 2 2 n * v 1 1 n * v 3 2 n =
      C ((-1 : ℤ) ^ n) * X ^ n * ∏ j ∈ Finset.Icc 1 n, ((1 + X ^ j) * geom (2 * j + 1)) := by
  have hq : t 2 2 n * v 1 1 n = ∏ j ∈ Finset.range n, (1 + X ^ (j + 1)) := by
    unfold t v
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hfac : (1 - X ^ (2 + j * 2) : PowerSeries ℤ) = (1 + X ^ (j + 1)) * (1 - X ^ (j + 1)) := by
      have : (X : PowerSeries ℤ) ^ (2 + j * 2) = (X ^ (j + 1)) ^ 2 := by
        rw [← pow_mul]; congr 1; omega
      rw [this]; ring
    have hinv : (1 - X ^ (j + 1)) * geom (1 + j * 1) = 1 := by
      have : 1 + j * 1 = j + 1 := by omega
      rw [this]; exact o (by omega)
    rw [hfac, mul_assoc, hinv, mul_one]
  have hprod : (∏ j ∈ Finset.range n, (1 + X ^ (j + 1))) * v 3 2 n =
      ∏ j ∈ Finset.Icc 1 n, ((1 + X ^ j) * geom (2 * j + 1)) := by
    unfold v
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Icc]; omega
    · intro j1 _ j2 _ h; omega
    · intro j hj; simp only [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j _; congr 2; omega
  calc C ((-1 : ℤ) ^ n) * X ^ n * t 2 2 n * v 1 1 n * v 3 2 n
      = C ((-1 : ℤ) ^ n) * X ^ n * ((t 2 2 n * v 1 1 n) * v 3 2 n) := by ring
    _ = C ((-1 : ℤ) ^ n) * X ^ n * ∏ j ∈ Finset.Icc 1 n, ((1 + X ^ j) * geom (2 * j + 1)) := by
      rw [hq, hprod]

private lemma a_cast_zmod2 (k : ℕ) :
    (a k : ZMod 2) = ((coeff (R := ℤ) k (geom 1 * ao k) : ℤ) : ZMod 2) := by
  set φ : PowerSeries ℤ →+* PowerSeries (ZMod 2) := PowerSeries.map (Int.castRingHom (ZMod 2))
  have hcoeff : ∀ f : PowerSeries ℤ, ((coeff (R := ℤ) k f : ℤ) : ZMod 2) = coeff (R := ZMod 2) k (φ f) := by
    intro f; simp [φ]
  rw [a, hcoeff, hcoeff]
  congr 1
  unfold ao
  rw [Finset.mul_sum, Finset.sum_range_succ']
  simp only [pow_zero, map_one, qPoch_zero, y, mul_one]
  rw [map_add, map_add, map_sum, map_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
  · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
  · intro n1 hn1 n2 hn2 h; simp only [Finset.mem_Icc] at hn1 hn2; omega
  · intro m hm; simp only [Finset.mem_range] at hm
    exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn1 : n - 1 + 1 = n := by omega
    rw [hn1, altSeries_term_eq n]
    simp only [map_mul, map_pow, map_prod, map_add, map_sub, map_one]
    have hneg1 : φ (C (-1 : ℤ)) = 1 := by
      simp only [φ, map_C]
      have : ((Int.castRingHom (ZMod 2)) (-1 : ℤ)) = 1 := by decide
      rw [this, map_one]
    have hneg_ps : (-1 : PowerSeries (ZMod 2)) = 1 := by
      ext d
      simp only [map_neg, coeff_one]
      split_ifs <;> decide
    have hsign : ∀ j : ℕ, (1 - φ X ^ j : PowerSeries (ZMod 2)) = 1 + φ X ^ j := by
      intro j
      rw [sub_eq_add_neg, ← neg_one_mul, hneg_ps, one_mul]
    rw [hneg1, one_pow, one_mul]
    have hprod_eq : ∏ x ∈ Finset.Icc 1 n, (1 - φ X ^ x) * φ (geom (2 * x + 1)) =
        ∏ x ∈ Finset.Icc 1 n, (1 + φ X ^ x) * φ (geom (2 * x + 1)) := by
      refine Finset.prod_congr rfl fun j _ => by rw [hsign j]
    rw [hprod_eq]
    ring

private lemma solve : ∀ k : ℕ, Odd (a k) ↔ ∃ n : ℕ, k = 3 * n * (n + 1) := by
  intro k
  have hodd_iff : ∀ z : ℤ, Odd z ↔ (z : ZMod 2) = 1 := by
    intro z
    constructor
    · rintro ⟨m, rfl⟩
      simp [show (2 : ZMod 2) = 0 by decide]
    · intro h
      have h2 : ¬ (2 : ℤ) ∣ z := by
        intro hd
        have : (z : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z 2).mpr hd
        rw [this] at h
        exact absurd h (by decide)
      exact Int.not_even_iff_odd.mp (fun ⟨m, hm⟩ => h2 ⟨m, by omega⟩)
  rw [hodd_iff, a_cast_zmod2 k, altSeries_mul_geom1 k]
  rw [map_sum]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      coeff k (C ((-1 : ℤ) ^ j) * X ^ (3 * j * (j + 1))) =
        if k = 3 * j * (j + 1) then (-1 : ℤ) ^ j else 0 := by
    intro j _
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hex : ∃ n : ℕ, k = 3 * n * (n + 1)
  · rcases hex with ⟨n, hn⟩
    have hn_mem : n ∈ Finset.range (k + 1) := by
      simp only [Finset.mem_range]
      nlinarith
    have hsum_eq : ∑ j ∈ Finset.range (k + 1), (if k = 3 * j * (j + 1) then (-1 : ℤ) ^ j else 0) =
        (-1 : ℤ) ^ n := by
      rw [Finset.sum_eq_single n]
      · rw [if_pos hn]
      · intro j _ hne
        rw [if_neg]
        intro hj
        have : j * (j + 1) = n * (n + 1) := by nlinarith
        have : j = n := by nlinarith
        exact hne this
      · intro h; exact absurd hn_mem h
    rw [hsum_eq]
    constructor
    · intro _; exact ⟨n, hn⟩
    · intro _
      simp [show (-1 : ZMod 2) = 1 by decide]
  · have hsum_eq : ∑ j ∈ Finset.range (k + 1), (if k = 3 * j * (j + 1) then (-1 : ℤ) ^ j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      intro hj
      exact hex ⟨j, hj⟩
    rw [hsum_eq]
    simp only [Int.cast_zero]
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; exact absurd h hex

end OMA.A202146Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a202146.main :=
  OMA.A202146Proof.solve

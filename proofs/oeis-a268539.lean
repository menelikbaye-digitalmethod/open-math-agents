import OMAStatements.S_oeis_a268539

namespace OMA.S_oeis_a268539_Proof

open PowerSeries Finset

section ModPowX

private lemma mod_refl (K : ℕ) (f : PowerSeries ℚ) : X ^ K ∣ f - f := by
  simp

private lemma bx {K : ℕ} {f g : PowerSeries ℚ} (h : X ^ K ∣ f - g) :
    X ^ K ∣ g - f := by
  have h1 : g - f = -(f - g) := by ring
  rw [h1]
  exact dvd_neg.mpr h

private lemma aq {K : ℕ} {f g h : PowerSeries ℚ}
    (h1 : X ^ K ∣ f - g) (h2 : X ^ K ∣ g - h) : X ^ K ∣ f - h := by
  have h3 : f - h = (f - g) + (g - h) := by ring
  rw [h3]
  exact dvd_add h1 h2

private lemma mod_add {K : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries ℚ}
    (h1 : X ^ K ∣ f₁ - g₁) (h2 : X ^ K ∣ f₂ - g₂) :
    X ^ K ∣ (f₁ + f₂) - (g₁ + g₂) := by
  have h3 : (f₁ + f₂) - (g₁ + g₂) = (f₁ - g₁) + (f₂ - g₂) := by ring
  rw [h3]
  exact dvd_add h1 h2

private lemma mod_sub {K : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries ℚ}
    (h1 : X ^ K ∣ f₁ - g₁) (h2 : X ^ K ∣ f₂ - g₂) :
    X ^ K ∣ (f₁ - f₂) - (g₁ - g₂) := by
  have h3 : (f₁ - f₂) - (g₁ - g₂) = (f₁ - g₁) - (f₂ - g₂) := by ring
  rw [h3]
  exact dvd_sub h1 h2

private lemma cw {K : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries ℚ}
    (h1 : X ^ K ∣ f₁ - g₁) (h2 : X ^ K ∣ f₂ - g₂) :
    X ^ K ∣ f₁ * f₂ - g₁ * g₂ := by
  have h3 : f₁ * f₂ - g₁ * g₂ = (f₁ - g₁) * f₂ + g₁ * (f₂ - g₂) := by ring
  rw [h3]
  exact dvd_add (dvd_mul_of_dvd_left h1 f₂) (dvd_mul_of_dvd_right h2 g₁)

private lemma ae {K : ℕ} (c : PowerSeries ℚ) {f g : PowerSeries ℚ}
    (h : X ^ K ∣ f - g) : X ^ K ∣ c * f - c * g :=
  cw (mod_refl K c) h

private lemma ct {K : ℕ} {f g : PowerSeries ℚ} (c : PowerSeries ℚ)
    (h : X ^ K ∣ f - g) : X ^ K ∣ f * c - g * c :=
  cw h (mod_refl K c)

private lemma cv {ι : Type*} {K : ℕ} (s : Finset ι) (f g : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, X ^ K ∣ f i - g i) :
    X ^ K ∣ (∑ i ∈ s, f i) - (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact mod_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma ay {K : ℕ} {u f g : PowerSeries ℚ}
    (hu : constantCoeff u ≠ 0) (h : X ^ K ∣ u * f - u * g) : X ^ K ∣ f - g := by
  have h1 : f - g = u⁻¹ * (u * f - u * g) := by
    calc
      f - g = 1 * (f - g) := by rw [one_mul]
      _ = (u⁻¹ * u) * (f - g) := by rw [PowerSeries.inv_mul_cancel u hu]
      _ = u⁻¹ * (u * f - u * g) := by ring
  rw [h1]
  exact dvd_mul_of_dvd_right h u⁻¹

private lemma ch {k : ℕ} {f g : PowerSeries ℚ}
    (h : X ^ (k + 1) ∣ f - g) : coeff k f = coeff k g := by
  rw [PowerSeries.X_pow_dvd_iff] at h
  have hk := h k (Nat.lt_succ_self k)
  rw [map_sub, sub_eq_zero] at hk
  exact hk

private lemma ar {n : ℕ} (hn : 1 ≤ n) : (X : PowerSeries ℚ) ∣ X ^ n :=
  dvd_pow_self X (by omega)

private lemma av {K n : ℕ} (hn : K ≤ n) : (X : PowerSeries ℚ) ^ K ∣ X ^ n :=
  pow_dvd_pow X hn

private lemma X_pow_dvd_mul_pow {K m : ℕ} {z : PowerSeries ℚ} (hz : X ∣ z) (hm : K ≤ m) :
    X ^ K ∣ z ^ m :=
  dvd_trans (av hm) (pow_dvd_pow_of_dvd hz m)

private lemma ag {a : PowerSeries ℚ} (ha : X ∣ a) :
    constantCoeff (1 - a) = 1 := by
  rw [PowerSeries.X_dvd_iff] at ha
  simp [map_sub, ha]

private lemma br {a : PowerSeries ℚ} (ha : X ∣ a) :
    constantCoeff (1 + a) = 1 := by
  rw [PowerSeries.X_dvd_iff] at ha
  simp [map_add, ha]

end ModPowX

section QPochhammer

private def aa {R : Type*} [CommRing R] (a Q : R) (m : ℕ) : R :=
  ∏ j ∈ Finset.range m, (1 - a * Q ^ j)

private lemma ao {R : Type*} [CommRing R] (a Q : R) : aa a Q 0 = 1 := by
  simp [aa]

private lemma ai {R : Type*} [CommRing R] (a Q : R) (m : ℕ) :
    aa a Q (m + 1) = aa a Q m * (1 - a * Q ^ m) := by
  simp [aa, Finset.prod_range_succ]

private lemma ax {R : Type*} [CommRing R] (a Q : R) (m : ℕ) :
    aa a Q (m + 1) = (1 - a) * aa (a * Q) Q m := by
  rw [aa, Finset.prod_range_succ', pow_zero, mul_one, mul_comm, aa]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pow_succ', mul_assoc]

private lemma al {R : Type*} [CommRing R] (a Q : R) (m n : ℕ) :
    aa a Q (m + n) = aa a Q m * aa (a * Q ^ m) Q n := by
  induction n with
  | zero => simp [ao]
  | succ n ih =>
    rw [← add_assoc, ai, ai, ih, mul_assoc]
    congr 2
    rw [pow_add, mul_assoc]

private lemma bv {a Q : PowerSeries ℚ} (ha : X ∣ a) (m : ℕ) :
    constantCoeff (aa a Q m) = 1 := by
  induction m with
  | zero => simp [ao]
  | succ m ih =>
    rw [ai, map_mul, ih, one_mul]
    exact ag (dvd_mul_of_dvd_left ha (Q ^ m))

private lemma ab {a Q : PowerSeries ℚ} (ha : X ∣ a) (m : ℕ) :
    constantCoeff (aa a Q m) ≠ 0 := by
  rw [bv ha m]
  exact one_ne_zero

private lemma ap {K : ℕ} {a : PowerSeries ℚ} (Q : PowerSeries ℚ)
    (ha : X ^ K ∣ a) (m : ℕ) : X ^ K ∣ aa a Q m - 1 := by
  induction m with
  | zero => simp [ao]
  | succ m ih =>
    rw [ai]
    have h1 : aa a Q m * (1 - a * Q ^ m) - 1 = (aa a Q m - 1) - aa a Q m * (a * Q ^ m) := by
      ring
    rw [h1]
    exact dvd_sub ih (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ha (Q ^ m)) _)

private lemma cb (m : ℕ) :
    aa (X : PowerSeries ℚ) X m * aa (-X) X m = aa (X ^ 2) (X ^ 2) m := by
  simp only [aa, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

private lemma cc (n : ℕ) :
    aa (X : PowerSeries ℚ) X (2 * n) = aa (X ^ 2) (X ^ 2) n * aa X (X ^ 2) n := by
  induction n with
  | zero => simp [ao]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, ai, ai, ih,
      ai, ai]
    ring

private lemma bn (m : ℕ) :
    aa (-X : PowerSeries ℚ) X m = ∏ k ∈ Finset.Icc 1 m, (1 + X ^ k) := by
  simp only [aa]
  refine Finset.prod_nbij' (fun j => j + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro j _
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    omega
  · intro j _
    rw [pow_succ']
    ring

end QPochhammer

section ModularGauss

private noncomputable def ac (K : ℕ) (a Q z : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ m ∈ Finset.range K, aa a Q m * (aa Q Q m)⁻¹ * z ^ m

private lemma cn (K : ℕ) (a Q z : PowerSeries ℚ) :
    (1 - a) * ac K (a * Q) Q z = ac K a Q z - a * ac K a Q (Q * z) := by
  simp only [ac, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hq : (1 - a) * aa (a * Q) Q m = aa a Q m * (1 - a * Q ^ m) := by
    rw [← ax, ai]
  calc
    (1 - a) * (aa (a * Q) Q m * (aa Q Q m)⁻¹ * z ^ m)
        = ((1 - a) * aa (a * Q) Q m) * (aa Q Q m)⁻¹ * z ^ m := by ring
    _ = (aa a Q m * (1 - a * Q ^ m)) * (aa Q Q m)⁻¹ * z ^ m := by rw [hq]
    _ = aa a Q m * (aa Q Q m)⁻¹ * z ^ m -
          a * (aa a Q m * (aa Q Q m)⁻¹ * (Q * z) ^ m) := by
        rw [mul_pow]; ring

private lemma cm (K : ℕ) (a Q z : PowerSeries ℚ) (hQ : X ∣ Q) (hz : X ∣ z) :
    X ^ K ∣ (ac K a Q z - ac K a Q (Q * z)) -
      z * (1 - a) * ac K (a * Q) Q z := by
  cases K with
  | zero => simp
  | succ K =>
    have hdiff : ac (K + 1) a Q z - ac (K + 1) a Q (Q * z) =
        ∑ m ∈ Finset.range K, aa a Q (m + 1) * (aa Q Q (m + 1))⁻¹ * z ^ (m + 1) *
          (1 - Q ^ (m + 1)) := by
      simp only [ac, ← Finset.sum_sub_distrib]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, ao, mul_one, sub_self, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow]
      ring
    have hterm : ∀ m : ℕ,
        aa a Q (m + 1) * (aa Q Q (m + 1))⁻¹ * z ^ (m + 1) * (1 - Q ^ (m + 1)) =
          z * (1 - a) * (aa (a * Q) Q m * (aa Q Q m)⁻¹ * z ^ m) := by
      intro m
      have hQ1 : constantCoeff (1 - Q ^ (m + 1)) ≠ 0 := by
        rw [ag (dvd_pow hQ (Nat.succ_ne_zero m))]
        exact one_ne_zero
      have hQm : constantCoeff (aa Q Q m) ≠ 0 := ab hQ m
      have hinv : (aa Q Q (m + 1))⁻¹ * (1 - Q ^ (m + 1)) = (aa Q Q m)⁻¹ := by
        calc
          (aa Q Q (m + 1))⁻¹ * (1 - Q ^ (m + 1))
              = (1 - Q ^ (m + 1))⁻¹ * (1 - Q ^ (m + 1)) * (aa Q Q m)⁻¹ := by
                rw [ai, ← pow_succ', PowerSeries.mul_inv_rev]; ring
          _ = (aa Q Q m)⁻¹ := by
                rw [PowerSeries.inv_mul_cancel _ hQ1, one_mul]
      calc
        aa a Q (m + 1) * (aa Q Q (m + 1))⁻¹ * z ^ (m + 1) * (1 - Q ^ (m + 1))
            = aa a Q (m + 1) * ((aa Q Q (m + 1))⁻¹ * (1 - Q ^ (m + 1))) * z ^ (m + 1) := by
                ring
        _ = aa a Q (m + 1) * (aa Q Q m)⁻¹ * z ^ (m + 1) := by rw [hinv]
        _ = ((1 - a) * aa (a * Q) Q m) * (aa Q Q m)⁻¹ * (z * z ^ m) := by
              rw [ax, pow_succ']
        _ = z * (1 - a) * (aa (a * Q) Q m * (aa Q Q m)⁻¹ * z ^ m) := by ring
    rw [hdiff]
    simp_rw [hterm, ← Finset.mul_sum]
    have hlast : ac K (a * Q) Q z - ac (K + 1) (a * Q) Q z =
        -(aa (a * Q) Q K * (aa Q Q K)⁻¹ * z ^ K) := by
      simp only [ac, Finset.sum_range_succ]
      ring
    have hrewrite :
        z * (1 - a) * (∑ m ∈ Finset.range K, aa (a * Q) Q m * (aa Q Q m)⁻¹ * z ^ m) -
          z * (1 - a) * ac (K + 1) (a * Q) Q z =
        -((1 - a) * aa (a * Q) Q K * (aa Q Q K)⁻¹ * z ^ (K + 1)) := by
      have h1 : (∑ m ∈ Finset.range K, aa (a * Q) Q m * (aa Q Q m)⁻¹ * z ^ m) =
          ac K (a * Q) Q z := rfl
      rw [h1, ← mul_sub, hlast, pow_succ]
      ring
    rw [hrewrite]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hz (K + 1)) _)

private lemma cl (K : ℕ) (a Q z : PowerSeries ℚ) (hQ : X ∣ Q) (hz : X ∣ z) :
    X ^ K ∣ ac K a Q z -
      (1 - a * z) * (1 - z)⁻¹ * ac K a Q (Q * z) := by
  have hz1 : constantCoeff (1 - z) ≠ 0 := by
    rw [ag hz]
    exact one_ne_zero
  have h0 := cm K a Q z hQ hz
  rw [mul_assoc z, cn] at h0
  have h1 : (ac K a Q z - ac K a Q (Q * z)) -
      z * (ac K a Q z - a * ac K a Q (Q * z)) =
      (1 - z) * ac K a Q z - (1 - a * z) * ac K a Q (Q * z) := by
    ring
  rw [h1] at h0
  have h2 : ac K a Q z - (1 - a * z) * (1 - z)⁻¹ * ac K a Q (Q * z) =
      (1 - z)⁻¹ * ((1 - z) * ac K a Q z - (1 - a * z) * ac K a Q (Q * z)) := by
    calc
      ac K a Q z - (1 - a * z) * (1 - z)⁻¹ * ac K a Q (Q * z)
          = ((1 - z)⁻¹ * (1 - z)) * ac K a Q z -
              (1 - z)⁻¹ * ((1 - a * z) * ac K a Q (Q * z)) := by
            rw [PowerSeries.inv_mul_cancel _ hz1, one_mul]
            ring
      _ = (1 - z)⁻¹ * ((1 - z) * ac K a Q z - (1 - a * z) * ac K a Q (Q * z)) := by
            ring
  rw [h2]
  exact dvd_mul_of_dvd_right h0 _

private lemma co (K : ℕ) (a Q z : PowerSeries ℚ) (hQ : X ∣ Q) (hz : X ∣ z) :
    ∀ j : ℕ, X ^ K ∣ ac K a Q z -
      aa (a * z) Q j * (aa z Q j)⁻¹ * ac K a Q (Q ^ j * z) := by
  intro j
  induction j with
  | zero => simp [ao]
  | succ j ih =>
    have hQz : X ∣ Q ^ j * z := dvd_mul_of_dvd_right hz (Q ^ j)
    have hstep := cl K a Q (Q ^ j * z) hQ hQz
    have hmul := ae (aa (a * z) Q j * (aa z Q j)⁻¹) hstep
    have h_eq : aa (a * z) Q j * (aa z Q j)⁻¹ *
        ((1 - a * (Q ^ j * z)) * (1 - Q ^ j * z)⁻¹ * ac K a Q (Q * (Q ^ j * z))) =
        aa (a * z) Q (j + 1) * (aa z Q (j + 1))⁻¹ * ac K a Q (Q ^ (j + 1) * z) := by
      rw [ai, ai, PowerSeries.mul_inv_rev, pow_succ']
      have h1 : 1 - a * (Q ^ j * z) = 1 - a * z * Q ^ j := by ring
      have h2 : 1 - Q ^ j * z = 1 - z * Q ^ j := by ring
      rw [h1, h2]
      ring
    rw [h_eq] at hmul
    exact aq ih hmul

private lemma bm (K : ℕ) (a Q z : PowerSeries ℚ) (hQ : X ∣ Q) (hz : X ∣ z) :
    X ^ K ∣ ac K a Q z - aa (a * z) Q K * (aa z Q K)⁻¹ := by
  cases K with
  | zero => simp
  | succ K =>
    have hit := co (K + 1) a Q z hQ hz (K + 1)
    have htail : X ^ (K + 1) ∣ ac (K + 1) a Q (Q ^ (K + 1) * z) - 1 := by
      simp only [ac]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, ao, mul_one, inv_one]
      have h1 : (∑ x ∈ Finset.range K, aa a Q (x + 1) * (aa Q Q (x + 1))⁻¹ *
          (Q ^ (K + 1) * z) ^ (x + 1)) + 1 - 1 =
          ∑ x ∈ Finset.range K, aa a Q (x + 1) * (aa Q Q (x + 1))⁻¹ *
            (Q ^ (K + 1) * z) ^ (x + 1) := by ring
      rw [h1]
      refine Finset.dvd_sum fun m _ => ?_
      have hpow : X ^ (K + 1) ∣ (Q ^ (K + 1) * z) ^ (m + 1) := by
        rw [mul_pow]
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow_of_dvd hQ (K + 1))
          (dvd_pow_self _ (Nat.succ_ne_zero m))) _
      exact dvd_mul_of_dvd_right hpow _
    have hmul := ae (aa (a * z) Q (K + 1) * (aa z Q (K + 1))⁻¹) htail
    rw [mul_one] at hmul
    exact aq hit hmul

private lemma cf (K : ℕ) {B C Q : PowerSeries ℚ}
    (hB : X ∣ B) (hC : X ∣ C) (hQ : X ^ K ∣ Q ^ K) (m : ℕ) :
    X ^ K ∣ aa B Q m * (aa C Q m)⁻¹ -
      (aa B Q K * (aa C Q K)⁻¹) * (aa (C * Q ^ m) Q K * (aa (B * Q ^ m) Q K)⁻¹) := by
  have hC_ne : constantCoeff (aa C Q m) ≠ 0 := ab hC m
  have hCK_ne : constantCoeff (aa C Q K) ≠ 0 := ab hC K
  have hBQ_ne : constantCoeff (aa (B * Q ^ m) Q K) ≠ 0 :=
    ab (dvd_mul_of_dvd_left hB _) K
  have hBQK_1 : X ^ K ∣ aa (B * Q ^ K) Q m - 1 :=
    ap Q (dvd_mul_of_dvd_right hQ B) m
  have hCQK_1 : X ^ K ∣ aa (C * Q ^ K) Q m - 1 :=
    ap Q (dvd_mul_of_dvd_right hQ C) m
  have h1 : X ^ K ∣ aa B Q (m + K) - aa B Q K := by
    rw [add_comm m K, al]
    have hm := ae (aa B Q K) hBQK_1
    rwa [mul_one] at hm
  have h2 : X ^ K ∣ aa C Q (m + K) - aa C Q K := by
    rw [add_comm m K, al]
    have hm := ae (aa C Q K) hCQK_1
    rwa [mul_one] at hm
  have h1' : X ^ K ∣ aa B Q m * aa (B * Q ^ m) Q K - aa B Q K := by
    rwa [← al]
  have h2' : X ^ K ∣ aa C Q m * aa (C * Q ^ m) Q K - aa C Q K := by
    rwa [← al]
  have hclear : X ^ K ∣
      (aa C Q m * aa C Q K * aa (B * Q ^ m) Q K) * (aa B Q m * (aa C Q m)⁻¹) -
      (aa C Q m * aa C Q K * aa (B * Q ^ m) Q K) *
        ((aa B Q K * (aa C Q K)⁻¹) * (aa (C * Q ^ m) Q K * (aa (B * Q ^ m) Q K)⁻¹)) := by
    have hL : (aa C Q m * aa C Q K * aa (B * Q ^ m) Q K) *
        (aa B Q m * (aa C Q m)⁻¹) =
        aa C Q K * (aa B Q m * aa (B * Q ^ m) Q K) := by
      calc
        _ = (aa C Q m * (aa C Q m)⁻¹) * aa C Q K *
              (aa B Q m * aa (B * Q ^ m) Q K) := by ring
        _ = aa C Q K * (aa B Q m * aa (B * Q ^ m) Q K) := by
              rw [PowerSeries.mul_inv_cancel _ hC_ne, one_mul]
    have hR : (aa C Q m * aa C Q K * aa (B * Q ^ m) Q K) *
        ((aa B Q K * (aa C Q K)⁻¹) * (aa (C * Q ^ m) Q K * (aa (B * Q ^ m) Q K)⁻¹)) =
        aa B Q K * (aa C Q m * aa (C * Q ^ m) Q K) := by
      calc
        _ = (aa C Q K * (aa C Q K)⁻¹) * (aa (B * Q ^ m) Q K * (aa (B * Q ^ m) Q K)⁻¹) *
              (aa B Q K * (aa C Q m * aa (C * Q ^ m) Q K)) := by ring
        _ = aa B Q K * (aa C Q m * aa (C * Q ^ m) Q K) := by
              rw [PowerSeries.mul_inv_cancel _ hCK_ne, PowerSeries.mul_inv_cancel _ hBQ_ne,
                one_mul, one_mul]
    rw [hL, hR]
    have ha := ae (aa C Q K) h1'
    have hb := ae (aa B Q K) (bx h2')
    rw [mul_comm (aa C Q K) (aa B Q K)] at ha
    exact aq ha hb
  refine ay ?_ hclear
  simp [map_mul, hC_ne, hCK_ne, hBQ_ne]

private lemma bq (K : ℕ) {U V Q : PowerSeries ℚ}
    (hU : X ∣ U) (hV : X ∣ V) (hQ : X ^ K ∣ Q ^ K) (i : ℕ) :
    X ^ K ∣ aa (U * Q ^ i) Q K * (aa (V * Q ^ i) Q K)⁻¹ -
      (aa U Q K * (aa V Q K)⁻¹) * (aa V Q i * (aa U Q i)⁻¹) := by
  have hVi_ne : constantCoeff (aa V Q i) ≠ 0 := ab hV i
  have hUi_ne : constantCoeff (aa U Q i) ≠ 0 := ab hU i
  have hVK_ne : constantCoeff (aa V Q K) ≠ 0 := ab hV K
  have hViK_ne : constantCoeff (aa (V * Q ^ i) Q K) ≠ 0 :=
    ab (dvd_mul_of_dvd_left hV _) K
  have h1 : X ^ K ∣ aa U Q i * aa (U * Q ^ i) Q K - aa U Q K := by
    rw [← al, add_comm i K, al]
    have hm := ae (aa U Q K) (ap Q (dvd_mul_of_dvd_right hQ U) i)
    rwa [mul_one] at hm
  have h2 : X ^ K ∣ aa V Q i * aa (V * Q ^ i) Q K - aa V Q K := by
    rw [← al, add_comm i K, al]
    have hm := ae (aa V Q K) (ap Q (dvd_mul_of_dvd_right hQ V) i)
    rwa [mul_one] at hm
  have hclear : X ^ K ∣
      (aa (V * Q ^ i) Q K * aa V Q K * aa U Q i) *
        (aa (U * Q ^ i) Q K * (aa (V * Q ^ i) Q K)⁻¹) -
      (aa (V * Q ^ i) Q K * aa V Q K * aa U Q i) *
        ((aa U Q K * (aa V Q K)⁻¹) * (aa V Q i * (aa U Q i)⁻¹)) := by
    have hL : (aa (V * Q ^ i) Q K * aa V Q K * aa U Q i) *
        (aa (U * Q ^ i) Q K * (aa (V * Q ^ i) Q K)⁻¹) =
        aa V Q K * (aa U Q i * aa (U * Q ^ i) Q K) := by
      calc
        _ = (aa (V * Q ^ i) Q K * (aa (V * Q ^ i) Q K)⁻¹) *
              aa V Q K * (aa U Q i * aa (U * Q ^ i) Q K) := by ring
        _ = aa V Q K * (aa U Q i * aa (U * Q ^ i) Q K) := by
              rw [PowerSeries.mul_inv_cancel _ hViK_ne, one_mul]
    have hR : (aa (V * Q ^ i) Q K * aa V Q K * aa U Q i) *
        ((aa U Q K * (aa V Q K)⁻¹) * (aa V Q i * (aa U Q i)⁻¹)) =
        aa U Q K * (aa V Q i * aa (V * Q ^ i) Q K) := by
      calc
        _ = (aa V Q K * (aa V Q K)⁻¹) * (aa U Q i * (aa U Q i)⁻¹) *
              (aa U Q K * (aa V Q i * aa (V * Q ^ i) Q K)) := by ring
        _ = aa U Q K * (aa V Q i * aa (V * Q ^ i) Q K) := by
              rw [PowerSeries.mul_inv_cancel _ hVK_ne, PowerSeries.mul_inv_cancel _ hUi_ne,
                one_mul, one_mul]
    rw [hL, hR]
    have ha := ae (aa V Q K) h1
    have hb := ae (aa U Q K) (bx h2)
    rw [mul_comm (aa V Q K) (aa U Q K)] at ha
    exact aq ha hb
  refine ay ?_ hclear
  simp [map_mul, hViK_ne, hVK_ne, hUi_ne]

private lemma cg (K : ℕ) {A B Q Z : PowerSeries ℚ}
    (_hA : X ∣ A) (hB : X ∣ B) (hQ : X ∣ Q) (hZ : X ∣ Z) :
    X ^ K ∣
      (∑ m ∈ Finset.range K,
        aa A Q m * aa B Q m * (aa Q Q m * aa (A * B * Z) Q m)⁻¹ * Z ^ m) -
      aa (B * Z) Q K * aa (A * Z) Q K * (aa (A * B * Z) Q K * aa Z Q K)⁻¹ := by
  have hQK : X ^ K ∣ Q ^ K := pow_dvd_pow_of_dvd hQ K
  have hABZ : X ∣ A * B * Z := dvd_mul_of_dvd_right hZ (A * B)
  have hAZ : X ∣ A * Z := dvd_mul_of_dvd_right hZ A
  have hstep1 : X ^ K ∣
      (∑ m ∈ Finset.range K,
        aa A Q m * aa B Q m * (aa Q Q m * aa (A * B * Z) Q m)⁻¹ * Z ^ m) -
      (aa B Q K * (aa (A * B * Z) Q K)⁻¹) *
        (∑ m ∈ Finset.range K,
          (aa A Q m * (aa Q Q m)⁻¹ * Z ^ m) *
            ac K (A * Z) Q (B * Q ^ m)) := by
    rw [Finset.mul_sum]
    refine cv (Finset.range K) _ _ fun m _ => ?_
    have hrat := cf K hB hABZ hQK m
    have hbin := bm K (A * Z) Q (B * Q ^ m) hQ (dvd_mul_of_dvd_left hB _)
    have hmul1 : X ^ K ∣ aa B Q m * (aa (A * B * Z) Q m)⁻¹ -
        (aa B Q K * (aa (A * B * Z) Q K)⁻¹) * ac K (A * Z) Q (B * Q ^ m) := by
      refine aq hrat (ae _ (bx ?_))
      rwa [show A * Z * (B * Q ^ m) = A * B * Z * Q ^ m by ring] at hbin
    have hmul2 := ae (aa A Q m * (aa Q Q m)⁻¹ * Z ^ m) hmul1
    have hL : aa A Q m * (aa Q Q m)⁻¹ * Z ^ m * (aa B Q m * (aa (A * B * Z) Q m)⁻¹) =
        aa A Q m * aa B Q m * (aa Q Q m * aa (A * B * Z) Q m)⁻¹ * Z ^ m := by
      rw [PowerSeries.mul_inv_rev]
      ring
    have hR : aa A Q m * (aa Q Q m)⁻¹ * Z ^ m *
        (aa B Q K * (aa (A * B * Z) Q K)⁻¹ * ac K (A * Z) Q (B * Q ^ m)) =
        aa B Q K * (aa (A * B * Z) Q K)⁻¹ *
          (aa A Q m * (aa Q Q m)⁻¹ * Z ^ m * ac K (A * Z) Q (B * Q ^ m)) := by
      ring
    rwa [hL, hR] at hmul2
  have hswap :
      (∑ m ∈ Finset.range K,
        (aa A Q m * (aa Q Q m)⁻¹ * Z ^ m) * ac K (A * Z) Q (B * Q ^ m)) =
      ∑ i ∈ Finset.range K,
        (aa (A * Z) Q i * (aa Q Q i)⁻¹ * B ^ i) * ac K A Q (Z * Q ^ i) := by
    simp only [ac, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow, mul_pow]
    ring
  have hstep2 : X ^ K ∣
      (∑ i ∈ Finset.range K,
        (aa (A * Z) Q i * (aa Q Q i)⁻¹ * B ^ i) * ac K A Q (Z * Q ^ i)) -
      (aa (A * Z) Q K * (aa Z Q K)⁻¹) * ac K Z Q B := by
    have hrhs : (aa (A * Z) Q K * (aa Z Q K)⁻¹) * ac K Z Q B =
        ∑ i ∈ Finset.range K, (aa (A * Z) Q K * (aa Z Q K)⁻¹) *
          (aa Z Q i * (aa Q Q i)⁻¹ * B ^ i) := by
      rw [ac, Finset.mul_sum]
    rw [hrhs]
    refine cv (Finset.range K) _ _ fun i _ => ?_
    have hbin2 := bm K A Q (Z * Q ^ i) hQ (dvd_mul_of_dvd_left hZ _)
    have hsh := bq K hAZ hZ hQK i
    have hcomb := aq hbin2 (by rwa [mul_assoc A Z (Q ^ i)] at hsh)
    have hmul := ae (aa (A * Z) Q i * (aa Q Q i)⁻¹ * B ^ i) hcomb
    have hAZi_ne : constantCoeff (aa (A * Z) Q i) ≠ 0 := ab hAZ i
    have hR : (aa (A * Z) Q i * (aa Q Q i)⁻¹ * B ^ i) *
        ((aa (A * Z) Q K * (aa Z Q K)⁻¹) * (aa Z Q i * (aa (A * Z) Q i)⁻¹)) =
        (aa (A * Z) Q K * (aa Z Q K)⁻¹) * (aa Z Q i * (aa Q Q i)⁻¹ * B ^ i) := by
      calc
        _ = (aa (A * Z) Q i * (aa (A * Z) Q i)⁻¹) *
              ((aa (A * Z) Q K * (aa Z Q K)⁻¹) *
                (aa Z Q i * (aa Q Q i)⁻¹ * B ^ i)) := by ring
        _ = _ := by rw [PowerSeries.mul_inv_cancel _ hAZi_ne, one_mul]
    rwa [hR] at hmul
  have hstep3 : X ^ K ∣
      (aa (A * Z) Q K * (aa Z Q K)⁻¹) * ac K Z Q B -
      (aa (A * Z) Q K * (aa Z Q K)⁻¹) * (aa (B * Z) Q K * (aa B Q K)⁻¹) := by
    have hbin3 := bm K Z Q B hQ hB
    rw [show Z * B = B * Z by ring] at hbin3
    exact ae _ hbin3
  have hcombine := aq hstep1 (ae (aa B Q K * (aa (A * B * Z) Q K)⁻¹)
    (by rw [hswap]; exact aq hstep2 hstep3))
  have hBK_ne : constantCoeff (aa B Q K) ≠ 0 := ab hB K
  have hfinal :
      (aa B Q K * (aa (A * B * Z) Q K)⁻¹) *
        ((aa (A * Z) Q K * (aa Z Q K)⁻¹) * (aa (B * Z) Q K * (aa B Q K)⁻¹)) =
      aa (B * Z) Q K * aa (A * Z) Q K * (aa (A * B * Z) Q K * aa Z Q K)⁻¹ := by
    calc
      _ = (aa B Q K * (aa B Q K)⁻¹) *
            (aa (B * Z) Q K * aa (A * Z) Q K *
              ((aa (A * B * Z) Q K)⁻¹ * (aa Z Q K)⁻¹)) := by ring
      _ = aa (B * Z) Q K * aa (A * Z) Q K * (aa (A * B * Z) Q K * aa Z Q K)⁻¹ := by
            rw [PowerSeries.mul_inv_cancel _ hBK_ne, one_mul, PowerSeries.mul_inv_rev,
              mul_comm (aa Z Q K)⁻¹ (aa (A * B * Z) Q K)⁻¹]
  rwa [hfinal] at hcombine

private lemma ca (r m : ℕ) :
    aa (X ^ 2 : PowerSeries ℚ) (X ^ 2) (r + m) =
      aa (X ^ 2) (X ^ 2) r * aa (X ^ (2 * r + 2)) (X ^ 2) m := by
  rw [al, ← pow_mul, ← pow_add, show 2 + 2 * r = 2 * r + 2 by omega]

private lemma cd (r m : ℕ) :
    aa (X : PowerSeries ℚ) (X ^ 2) (r + m) =
      aa X (X ^ 2) r * aa (X ^ (2 * r + 1)) (X ^ 2) m := by
  rw [al, ← pow_mul, ← pow_succ']

private lemma bz (r m : ℕ) :
    aa (X ^ 4 : PowerSeries ℚ) (X ^ 2) (2 * r + m) =
      aa (X ^ 4) (X ^ 2) (2 * r) * aa (X ^ (4 * r + 4)) (X ^ 2) m := by
  rw [al, ← pow_mul, ← pow_add, show 4 + 2 * (2 * r) = 4 * r + 4 by ring]

private lemma bailey_hIco (r K : ℕ) :
    (∑ n ∈ Finset.Ico r K,
      aa (X ^ 2 : PowerSeries ℚ) (X ^ 2) n * aa X (X ^ 2) n * X ^ n *
        (aa (X ^ 2) (X ^ 2) (n - r) * aa (X ^ 4) (X ^ 2) (n + r))⁻¹) =
    aa (X ^ 2) (X ^ 2) r * aa X (X ^ 2) r * (aa (X ^ 4) (X ^ 2) (2 * r))⁻¹ * X ^ r *
      ∑ m ∈ Finset.range (K - r),
        aa (X ^ (2 * r + 2)) (X ^ 2) m * aa (X ^ (2 * r + 1)) (X ^ 2) m *
          (aa (X ^ 2) (X ^ 2) m * aa (X ^ (4 * r + 4)) (X ^ 2) m)⁻¹ * X ^ m := by
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun n => n - r) (fun m => r + m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_range]
    omega
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Ico]
    omega
  · intro n hn
    rw [Finset.mem_Ico] at hn
    omega
  · intro m _
    omega
  · intro n hn
    rw [Finset.mem_Ico] at hn
    set m := n - r
    have hn_eq : n = r + m := by omega
    have hnr : n + r = 2 * r + m := by omega
    rw [hnr, hn_eq, ca r m, cd r m, bz r m, pow_add]
    simp only [PowerSeries.mul_inv_rev]
    ring

private lemma cu (K r : ℕ) (hr : r ≤ K) :
    (X : PowerSeries ℚ) ^ K ∣
      X ^ r * (∑ m ∈ Finset.range (K - r),
        aa (X ^ (2 * r + 2)) (X ^ 2) m * aa (X ^ (2 * r + 1)) (X ^ 2) m *
          (aa (X ^ 2) (X ^ 2) m * aa (X ^ (4 * r + 4)) (X ^ 2) m)⁻¹ * X ^ m) -
      X ^ r * (∑ m ∈ Finset.range K,
        aa (X ^ (2 * r + 2)) (X ^ 2) m * aa (X ^ (2 * r + 1)) (X ^ 2) m *
          (aa (X ^ 2) (X ^ 2) m * aa (X ^ (4 * r + 4)) (X ^ 2) m)⁻¹ * X ^ m) := by
  have hsplit : Finset.range K = Finset.range (K - r) ∪ Finset.Ico (K - r) K := by
    ext m
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (K - r)) (Finset.Ico (K - r) K) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_range] at hm1
    rw [Finset.mem_Ico] at hm2
    omega
  rw [hsplit, Finset.sum_union hdisj, mul_add]
  simp only [Finset.mul_sum]
  have hsub : ∀ a b : PowerSeries ℚ, a - (a + b) = -b := fun a b => by ring
  rw [hsub, dvd_neg]
  refine Finset.dvd_sum fun m hm => ?_
  rw [Finset.mem_Ico] at hm
  have hpow : (X : PowerSeries ℚ) ^ K ∣ X ^ r * X ^ m := by
    rw [← pow_add]
    exact av (by omega)
  have hrew : (X : PowerSeries ℚ) ^ r * (aa (X ^ (2 * r + 2)) (X ^ 2) m *
      aa (X ^ (2 * r + 1)) (X ^ 2) m *
      (aa (X ^ 2) (X ^ 2) m * aa (X ^ (4 * r + 4)) (X ^ 2) m)⁻¹ * X ^ m) =
      (aa (X ^ (2 * r + 2)) (X ^ 2) m * aa (X ^ (2 * r + 1)) (X ^ 2) m *
        (aa (X ^ 2) (X ^ 2) m * aa (X ^ (4 * r + 4)) (X ^ 2) m)⁻¹) * (X ^ r * X ^ m) := by
    ring
  rw [hrew]
  exact dvd_mul_of_dvd_right hpow _

private lemma cy (K r : ℕ) :
    (X : PowerSeries ℚ) ^ K ∣
      aa (X ^ 2) (X ^ 2) r * aa X (X ^ 2) r * (aa (X ^ 4) (X ^ 2) (2 * r))⁻¹ *
        (X ^ r * (aa (X ^ (2 * r + 2)) (X ^ 2) K * aa (X ^ (2 * r + 3)) (X ^ 2) K *
          (aa (X ^ (4 * r + 4)) (X ^ 2) K * aa X (X ^ 2) K)⁻¹)) -
      (1 - X ^ 2) * (1 - X ^ (2 * r + 1))⁻¹ * X ^ r := by
  have hA1 : aa (X ^ 2 : PowerSeries ℚ) (X ^ 2) r * aa (X ^ (2 * r + 2)) (X ^ 2) K =
      aa (X ^ 2) (X ^ 2) (r + K) :=
    (ca r K).symm
  have hA2 : aa (X : PowerSeries ℚ) (X ^ 2) r * aa (X ^ (2 * r + 3)) (X ^ 2) K *
      (1 - X ^ (2 * r + 1)) = aa X (X ^ 2) (r + 1 + K) := by
    have hsplit1 : aa (X : PowerSeries ℚ) (X ^ 2) (r + 1) =
        aa X (X ^ 2) r * (1 - X ^ (2 * r + 1)) := by
      rw [ai, ← pow_mul, ← pow_succ']
    calc
      aa (X : PowerSeries ℚ) (X ^ 2) r * aa (X ^ (2 * r + 3)) (X ^ 2) K *
          (1 - X ^ (2 * r + 1))
          = aa X (X ^ 2) (r + 1) * aa (X ^ (2 * r + 3)) (X ^ 2) K := by
            rw [hsplit1]; ring
      _ = aa X (X ^ 2) (r + 1 + K) := by
            rw [show 2 * r + 3 = 2 * (r + 1) + 1 by omega, ← cd (r + 1) K]
  have hA3 : aa (X ^ 4 : PowerSeries ℚ) (X ^ 2) (2 * r) * aa (X ^ (4 * r + 4)) (X ^ 2) K *
      (1 - X ^ 2) = aa (X ^ 2) (X ^ 2) (2 * r + K + 1) := by
    rw [← bz r K, show 2 * r + K + 1 = (2 * r + K) + 1 by omega, ax]
    rw [show (X ^ 2 : PowerSeries ℚ) * X ^ 2 = X ^ 4 by ring]
    ring
  have hmodA1 : (X : PowerSeries ℚ) ^ K ∣
      aa (X ^ 2) (X ^ 2) (r + K) - aa (X ^ 2) (X ^ 2) K := by
    rw [add_comm r K, al, ← pow_mul, ← pow_add, show 2 + 2 * K = 2 * K + 2 by omega]
    have hm := ae (aa (X ^ 2) (X ^ 2) K)
      (ap (X ^ 2) (av (by omega : K ≤ 2 * K + 2)) r)
    rwa [mul_one] at hm
  have hmodA2 : (X : PowerSeries ℚ) ^ K ∣
      aa X (X ^ 2) (r + 1 + K) - aa X (X ^ 2) K := by
    rw [add_comm (r + 1) K, al, ← pow_mul, ← pow_succ']
    have hm := ae (aa X (X ^ 2) K)
      (ap (X ^ 2) (av (by omega : K ≤ 2 * K + 1)) (r + 1))
    rwa [mul_one] at hm
  have hmodA3 : (X : PowerSeries ℚ) ^ K ∣
      aa (X ^ 2) (X ^ 2) (2 * r + K + 1) - aa (X ^ 2) (X ^ 2) K := by
    rw [show 2 * r + K + 1 = K + (2 * r + 1) by omega, al, ← pow_mul, ← pow_add,
      show 2 + 2 * K = 2 * K + 2 by omega]
    have hm := ae (aa (X ^ 2) (X ^ 2) K)
      (ap (X ^ 2) (av (by omega : K ≤ 2 * K + 2)) (2 * r + 1))
    rwa [mul_one] at hm
  let D : PowerSeries ℚ :=
    (aa (X ^ 4) (X ^ 2) (2 * r) * aa (X ^ (4 * r + 4)) (X ^ 2) K) *
      aa X (X ^ 2) K * (1 - X ^ (2 * r + 1))
  have h4r_ne : constantCoeff (aa (X ^ 4 : PowerSeries ℚ) (X ^ 2) (2 * r)) ≠ 0 :=
    ab (ar (by omega : 1 ≤ 4)) (2 * r)
  have h4K_ne : constantCoeff (aa (X ^ (4 * r + 4) : PowerSeries ℚ) (X ^ 2) K) ≠ 0 :=
    ab (ar (by omega : 1 ≤ 4 * r + 4)) K
  have hXK_ne : constantCoeff (aa (X : PowerSeries ℚ) (X ^ 2) K) ≠ 0 :=
    ab (dvd_rfl : (X : PowerSeries ℚ) ∣ X) K
  have h2r1_ne : constantCoeff (1 - X ^ (2 * r + 1) : PowerSeries ℚ) ≠ 0 := by
    rw [ag (ar (by omega : 1 ≤ 2 * r + 1))]
    exact one_ne_zero
  have hD_ne : constantCoeff D ≠ 0 := by
    simp [D, map_mul, h4r_ne, h4K_ne, hXK_ne]
  have hclear : (X : PowerSeries ℚ) ^ K ∣
      D * (aa (X ^ 2) (X ^ 2) r * aa X (X ^ 2) r * (aa (X ^ 4) (X ^ 2) (2 * r))⁻¹ *
        (X ^ r * (aa (X ^ (2 * r + 2)) (X ^ 2) K * aa (X ^ (2 * r + 3)) (X ^ 2) K *
          (aa (X ^ (4 * r + 4)) (X ^ 2) K * aa X (X ^ 2) K)⁻¹))) -
      D * ((1 - X ^ 2) * (1 - X ^ (2 * r + 1))⁻¹ * X ^ r) := by
    have hL : D * (aa (X ^ 2 : PowerSeries ℚ) (X ^ 2) r * aa X (X ^ 2) r *
        (aa (X ^ 4) (X ^ 2) (2 * r))⁻¹ *
        (X ^ r * (aa (X ^ (2 * r + 2)) (X ^ 2) K * aa (X ^ (2 * r + 3)) (X ^ 2) K *
          (aa (X ^ (4 * r + 4)) (X ^ 2) K * aa X (X ^ 2) K)⁻¹))) =
        X ^ r * (aa (X ^ 2) (X ^ 2) (r + K) * aa X (X ^ 2) (r + 1 + K)) := by
      have hcancel1 : (aa (X ^ 4 : PowerSeries ℚ) (X ^ 2) (2 * r) *
          (aa (X ^ 4) (X ^ 2) (2 * r))⁻¹) = 1 :=
        PowerSeries.mul_inv_cancel _ h4r_ne
      have hcancel2 : (aa (X ^ (4 * r + 4) : PowerSeries ℚ) (X ^ 2) K *
          (aa (X ^ (4 * r + 4)) (X ^ 2) K)⁻¹) = 1 :=
        PowerSeries.mul_inv_cancel _ h4K_ne
      have hcancel3 : (aa (X : PowerSeries ℚ) (X ^ 2) K * (aa X (X ^ 2) K)⁻¹) = 1 :=
        PowerSeries.mul_inv_cancel _ hXK_ne
      rw [PowerSeries.mul_inv_rev]
      have hassoc :
          D * (aa (X ^ 2 : PowerSeries ℚ) (X ^ 2) r * aa X (X ^ 2) r *
            (aa (X ^ 4) (X ^ 2) (2 * r))⁻¹ *
            (X ^ r * (aa (X ^ (2 * r + 2)) (X ^ 2) K * aa (X ^ (2 * r + 3)) (X ^ 2) K *
              ((aa X (X ^ 2) K)⁻¹ * (aa (X ^ (4 * r + 4)) (X ^ 2) K)⁻¹)))) =
          (aa (X ^ 4) (X ^ 2) (2 * r) * (aa (X ^ 4) (X ^ 2) (2 * r))⁻¹) *
            (aa (X ^ (4 * r + 4)) (X ^ 2) K * (aa (X ^ (4 * r + 4)) (X ^ 2) K)⁻¹) *
            (aa X (X ^ 2) K * (aa X (X ^ 2) K)⁻¹) *
            (X ^ r * ((aa (X ^ 2) (X ^ 2) r * aa (X ^ (2 * r + 2)) (X ^ 2) K) *
              (aa X (X ^ 2) r * aa (X ^ (2 * r + 3)) (X ^ 2) K *
                (1 - X ^ (2 * r + 1))))) := by
        dsimp only [D]
        ring
      rw [hassoc, hcancel1, hcancel2, hcancel3, one_mul, one_mul, one_mul, hA1, hA2]
    have hR : D * ((1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ (2 * r + 1))⁻¹ * X ^ r) =
        X ^ r * (aa (X ^ 2) (X ^ 2) (2 * r + K + 1) * aa X (X ^ 2) K) := by
      have hcancel : (1 - X ^ (2 * r + 1) : PowerSeries ℚ) * (1 - X ^ (2 * r + 1))⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ h2r1_ne
      have hassoc :
          D * ((1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ (2 * r + 1))⁻¹ * X ^ r) =
          ((1 - X ^ (2 * r + 1)) * (1 - X ^ (2 * r + 1))⁻¹) *
            (X ^ r * ((aa (X ^ 4) (X ^ 2) (2 * r) * aa (X ^ (4 * r + 4)) (X ^ 2) K *
              (1 - X ^ 2)) * aa X (X ^ 2) K)) := by
        dsimp only [D]
        ring
      rw [hassoc, hcancel, one_mul, hA3]
    rw [hL, hR]
    have hm1 := cw hmodA1 hmodA2
    have hm2 := ct (aa X (X ^ 2) K) (bx hmodA3)
    exact ae (X ^ r) (aq hm1 hm2)
  exact ay hD_ne hclear

private lemma bs (k r : ℕ) (hr : r ≤ k) :
    (X : PowerSeries ℚ) ^ (k + 1) ∣
      (∑ n ∈ Finset.Ico r (k + 1),
        aa (X ^ 2 : PowerSeries ℚ) (X ^ 2) n * aa X (X ^ 2) n * X ^ n *
          (aa (X ^ 2 : PowerSeries ℚ) (X ^ 2) (n - r) *
            aa (X ^ 4 : PowerSeries ℚ) (X ^ 2) (n + r))⁻¹) -
      (1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ (2 * r + 1))⁻¹ * X ^ r := by
  let K := k + 1
  have hIco := bailey_hIco r K
  have htrunc := cu K r (by omega)
  have hgauss := cg K (ar (by omega : 1 ≤ 2 * r + 2))
    (ar (by omega : 1 ≤ 2 * r + 1)) (ar (by omega : 1 ≤ 2))
    (dvd_rfl : (X : PowerSeries ℚ) ∣ X)
  have hmul_eq : (X ^ (2 * r + 2) : PowerSeries ℚ) * X ^ (2 * r + 1) * X = X ^ (4 * r + 4) := by
    rw [← pow_add, ← pow_succ, show 2 * r + 2 + (2 * r + 1) + 1 = 4 * r + 4 by omega]
  have hBZ : (X ^ (2 * r + 1) : PowerSeries ℚ) * X = X ^ (2 * r + 2) := by
    rw [← pow_succ]
  have hAZ : (X ^ (2 * r + 2) : PowerSeries ℚ) * X = X ^ (2 * r + 3) := by
    rw [← pow_succ]
  rw [hmul_eq, hBZ, hAZ] at hgauss
  have hstep_g := aq htrunc (ae (X ^ r) hgauss)
  have hpref := ae
    (aa (X ^ 2) (X ^ 2) r * aa X (X ^ 2) r * (aa (X ^ 4) (X ^ 2) (2 * r))⁻¹) hstep_g
  have hIco' :
      aa (X ^ 2 : PowerSeries ℚ) (X ^ 2) r * aa X (X ^ 2) r *
          (aa (X ^ 4) (X ^ 2) (2 * r))⁻¹ *
        (X ^ r * ∑ m ∈ Finset.range (K - r),
          aa (X ^ (2 * r + 2)) (X ^ 2) m * aa (X ^ (2 * r + 1)) (X ^ 2) m *
            (aa (X ^ 2) (X ^ 2) m * aa (X ^ (4 * r + 4)) (X ^ 2) m)⁻¹ * X ^ m) =
      ∑ n ∈ Finset.Ico r K,
        aa (X ^ 2 : PowerSeries ℚ) (X ^ 2) n * aa X (X ^ 2) n * X ^ n *
          (aa (X ^ 2) (X ^ 2) (n - r) * aa (X ^ 4) (X ^ 2) (n + r))⁻¹ := by
    rw [← mul_assoc, ← hIco]
  rw [hIco'] at hpref
  exact aq hpref (cy K r)

end ModularGauss

section QBinomialIdentity

private def qbin {R : Type*} [CommRing R] (Q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | i + 1, j + 1 => qbin Q i j + Q ^ (j + 1) * qbin Q i (j + 1)

private lemma aj {R : Type*} [CommRing R] (Q : R) (N : ℕ) : qbin Q N 0 = 1 := by
  cases N <;> rfl

private lemma az {R : Type*} [CommRing R] (Q : R) {N k : ℕ} (hk : N < k) :
    qbin Q N k = 0 := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ N ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [qbin]
      rw [ih (by omega), ih (by omega), mul_zero, add_zero]

private lemma bt {R : Type*} [CommRing R] (Q : R) (N : ℕ) : qbin Q N N = 1 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [qbin, ih, az Q (Nat.lt_succ_self N), mul_zero, add_zero]

private lemma qbin_rule_B {R : Type*} [CommRing R] (Q : R) (N : ℕ) :
    ∀ k ≤ N, qbin Q (N + 1) (k + 1) = Q ^ (N - k) * qbin Q N k + qbin Q N (k + 1) := by
  induction N with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [qbin]
  | succ N ih =>
    intro k hk
    cases k with
    | zero =>
      have h0 := ih 0 (Nat.zero_le N)
      simp only [Nat.sub_zero, aj, mul_one] at h0 ⊢
      conv_lhs => rw [qbin, aj, h0]
      conv_rhs => rw [qbin, aj]
      rw [pow_succ]
      ring
    | succ k =>
      by_cases hkN : k + 1 ≤ N
      · conv_lhs => rw [qbin, ih k (by omega), ih (k + 1) hkN]
        have heq1 : N - k = N - (k + 1) + 1 := by omega
        have heq2 : N + 1 - (k + 1) = N - k := by omega
        rw [heq2]
        conv_rhs =>
          arg 1; arg 2; rw [qbin]
        conv_rhs =>
          arg 2; rw [qbin]
        calc
          (Q ^ (N - k) * qbin Q N k + qbin Q N (k + 1)) +
              Q ^ (k + 1 + 1) * (Q ^ (N - (k + 1)) * qbin Q N (k + 1) + qbin Q N (k + 1 + 1))
              = Q ^ (N - k) * qbin Q N k +
                Q ^ (N - k) * Q ^ (k + 1) * qbin Q N (k + 1) + qbin Q N (k + 1) +
                Q ^ (k + 1 + 1) * qbin Q N (k + 1 + 1) := by
                  rw [heq1, pow_succ]
                  ring
          _ = Q ^ (N - k) * (qbin Q N k + Q ^ (k + 1) * qbin Q N (k + 1)) +
                (qbin Q N (k + 1) + Q ^ (k + 1 + 1) * qbin Q N (k + 1 + 1)) := by ring
      · have hkeq : k = N := by omega
        subst hkeq
        simp [bt, az]

private lemma qbin_symm {R : Type*} [CommRing R] (Q : R) (N : ℕ) :
    ∀ k ≤ N, qbin Q N (N - k) = qbin Q N k := by
  induction N with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ N ih =>
    intro k hk
    cases k with
    | zero => simp [aj, bt]
    | succ k =>
      by_cases hkN : k + 1 = N + 1
      · rw [hkN, Nat.sub_self, aj, bt]
      · have hklt : k < N := by omega
        have hsub : N + 1 - (k + 1) = (N - k - 1) + 1 := by omega
        rw [hsub, qbin_rule_B Q N (N - k - 1) (by omega), qbin,
          show N - (N - k - 1) = k + 1 by omega,
          show N - k - 1 + 1 = N - k by omega,
          ih k (by omega),
          show N - k - 1 = N - (k + 1) by omega,
          ih (k + 1) (by omega), add_comm]

private lemma ck {R : Type*} [CommRing R] (Q : R) (N : ℕ) :
    ∀ k ≤ N, qbin Q N k * aa Q Q k * aa Q Q (N - k) = aa Q Q N := by
  induction N with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [qbin, ao]
  | succ N ih =>
    intro k hk
    cases k with
    | zero => simp [aj, ao]
    | succ k =>
      by_cases hkN : k + 1 = N + 1
      · rw [hkN, Nat.sub_self, bt, ao, one_mul, mul_one]
      · have hklt : k + 1 ≤ N := by omega
        simp only [qbin, add_mul]
        have hsub1 : N + 1 - (k + 1) = N - k := by omega
        have hsub2 : N - k = (N - (k + 1)) + 1 := by omega
        rw [hsub1]
        have h1 : qbin Q N k * aa Q Q (k + 1) * aa Q Q (N - k) =
            (1 - Q ^ (k + 1)) * aa Q Q N := by
          rw [ai, ← pow_succ']
          calc
            qbin Q N k * (aa Q Q k * (1 - Q ^ (k + 1))) * aa Q Q (N - k)
                = (1 - Q ^ (k + 1)) * (qbin Q N k * aa Q Q k * aa Q Q (N - k)) := by ring
            _ = (1 - Q ^ (k + 1)) * aa Q Q N := by rw [ih k (by omega)]
        have h2 : Q ^ (k + 1) * qbin Q N (k + 1) * aa Q Q (k + 1) * aa Q Q (N - k) =
            Q ^ (k + 1) * (1 - Q ^ (N - k)) * aa Q Q N := by
          have hpN : aa Q Q (N - k) = aa Q Q (N - (k + 1)) * (1 - Q ^ (N - k)) := by
            rw [hsub2, ai, ← pow_succ', ← hsub2]
          rw [hpN]
          calc
            Q ^ (k + 1) * qbin Q N (k + 1) * aa Q Q (k + 1) *
                (aa Q Q (N - (k + 1)) * (1 - Q ^ (N - k)))
                = Q ^ (k + 1) * (1 - Q ^ (N - k)) *
                    (qbin Q N (k + 1) * aa Q Q (k + 1) * aa Q Q (N - (k + 1))) := by ring
            _ = Q ^ (k + 1) * (1 - Q ^ (N - k)) * aa Q Q N := by rw [ih (k + 1) hklt]
        rw [h1, h2, ai, ← pow_succ']
        have hpow : Q ^ (k + 1) * Q ^ (N - k) = Q ^ (N + 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc
          (1 - Q ^ (k + 1)) * aa Q Q N + Q ^ (k + 1) * (1 - Q ^ (N - k)) * aa Q Q N
              = (1 - Q ^ (k + 1) + Q ^ (k + 1) - Q ^ (k + 1) * Q ^ (N - k)) * aa Q Q N := by ring
          _ = aa Q Q N * (1 - Q ^ (N + 1)) := by
                rw [hpow]
                ring

private def ad {R : Type*} [CommRing R] (Q : R) (N : ℕ) (k : ℤ) : R :=
  if 0 ≤ k then qbin Q N k.toNat else 0

private lemma af {R : Type*} [CommRing R] (Q : R) (N : ℕ) {k : ℤ} (hk : k < 0) :
    ad Q N k = 0 := by
  simp [ad, show ¬(0 ≤ k) by omega]

private lemma ak {R : Type*} [CommRing R] (Q : R) (N : ℕ) {k : ℤ} (hk : (N : ℤ) < k) :
    ad Q N k = 0 := by
  simp only [ad]
  split_ifs with h0
  · exact az Q (by omega)
  · rfl

private lemma au {R : Type*} [CommRing R] (Q : R) (N : ℕ) (k : ℤ) :
    ad Q N ((N : ℤ) - k) = ad Q N k := by
  by_cases h0 : 0 ≤ k
  · by_cases hN : k ≤ N
    · simp only [ad, show 0 ≤ (N : ℤ) - k by omega, h0, ↓reduceIte]
      rw [show ((N : ℤ) - k).toNat = N - k.toNat by omega]
      exact qbin_symm Q N k.toNat (by omega)
    · rw [af Q N (by omega), ak Q N (by omega)]
  · rw [ak Q N (by omega), af Q N (by omega)]

private lemma bi {R : Type*} [CommRing R] (Q : R) (N : ℕ) (k : ℤ) :
    ad Q (N + 1) k = ad Q N (k - 1) + Q ^ k.toNat * ad Q N k := by
  by_cases hk0 : k < 0
  · rw [af Q (N + 1) hk0, af Q N (by omega), af Q N hk0]
    ring
  · by_cases hk00 : k = 0
    · subst hk00
      simp only [ad, le_refl, ↓reduceIte, Int.toNat_zero, aj, pow_zero, one_mul]
      rw [show (0 : ℤ) - 1 = -1 by omega, if_neg (by omega : ¬(0 ≤ (-1 : ℤ)))]
      simp
    · have hkpos : 1 ≤ k := by omega
      have hkm : 0 ≤ k - 1 := by omega
      simp only [ad, show 0 ≤ k by omega, hkm, ↓reduceIte]
      have hk_eq : k.toNat = (k - 1).toNat + 1 := by omega
      rw [hk_eq, qbin]

private lemma bp {R : Type*} [CommRing R] (Q : R) (N : ℕ) (k : ℤ) :
    ad Q (N + 1) k = Q ^ ((N : ℤ) + 1 - k).toNat * ad Q N (k - 1) + ad Q N k := by
  have h1 := bi Q N ((N : ℤ) + 1 - k)
  have hs1 : ad Q (N + 1) ((N : ℤ) + 1 - k) = ad Q (N + 1) k := by
    simpa [Nat.cast_add, Nat.cast_one] using au Q (N + 1) k
  have hs2 : ad Q N ((N : ℤ) + 1 - k - 1) = ad Q N k := by
    rw [show (N : ℤ) + 1 - k - 1 = (N : ℤ) - k by omega]
    exact au Q N k
  have hs3 : ad Q N ((N : ℤ) + 1 - k) = ad Q N (k - 1) := by
    rw [show (N : ℤ) + 1 - k = (N : ℤ) - (k - 1) by omega]
    exact au Q N (k - 1)
  rw [hs1, hs2, hs3] at h1
  rw [h1, add_comm]

private lemma sum_Icc_neg {R : Type*} [AddCommMonoid R] (M : ℤ) (f : ℤ → R) :
    ∑ j ∈ Finset.Icc (-M) M, f (-j) = ∑ j ∈ Finset.Icc (-M) M, f j := by
  refine Finset.sum_nbij' (fun j => -j) (fun j => -j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j _; omega
  · intro j _; omega
  · intro j _; rfl

private lemma bg {R : Type*} [AddCommMonoid R] (M : ℤ) (hM : 0 ≤ M)
    (f : ℤ → R) (h1 : f M = 0) (h2 : f (-M - 1) = 0) :
    ∑ j ∈ Finset.Icc (-M) M, f (-j - 1) = ∑ j ∈ Finset.Icc (-M) M, f j := by
  have hsplit : Finset.Icc (-M) M = insert M (Finset.Icc (-M) (M - 1)) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hmem : M ∉ Finset.Icc (-M) (M - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hmem, Finset.sum_insert hmem, h1, h2, zero_add, zero_add]
  refine Finset.sum_nbij' (fun j => -j - 1) (fun j => -j - 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j _; omega
  · intro j _; omega
  · intro j _; rfl

private noncomputable def ba {R : Type*} [CommRing R] (Q : R) (N : ℕ) (m M : ℤ) : R :=
  ∑ j ∈ Finset.Icc (-M) M,
    (ad Q N (m - 3 * j) * Q ^ (6 * j * j + j).toNat -
      ad Q N (m - 3 * j - 1) * Q ^ (6 * j * j + 5 * j + 1).toNat)

private noncomputable def bj {R : Type*} [CommRing R] (Q : R) (n : ℕ) (M : ℤ) : R :=
  ∑ j ∈ Finset.Icc (-M) M,
    (ad Q (2 * n + 1) ((n : ℤ) - 3 * j) - ad Q (2 * n + 1) ((n : ℤ) - 3 * j - 1)) *
      Q ^ (6 * j * j + 4 * j).toNat

private lemma ci {R : Type*} [CommRing R] (Q : R) (n : ℕ) (M : ℤ)
    (_hM : (2 * n : ℤ) + 4 ≤ M) :
    ba Q (2 * (n + 1)) (n + 1) M = ba Q (2 * n + 1) n M := by
  have hsplit : ba Q (2 * (n + 1)) (n + 1) M =
      ba Q (2 * n + 1) n M +
      ∑ j ∈ Finset.Icc (-M) M,
        (ad Q (2 * n + 1) ((n : ℤ) + 1 - 3 * j) *
          Q ^ (((n : ℤ) + 1 - 3 * j).toNat + (6 * j * j + j).toNat) -
         ad Q (2 * n + 1) ((n : ℤ) - 3 * j) *
          Q ^ (((n : ℤ) - 3 * j).toNat + (6 * j * j + 5 * j + 1).toNat)) := by
    simp only [ba, show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (n : ℤ) + 1 - 3 * j - 1 = (n : ℤ) - 3 * j by omega]
    rw [bi Q (2 * n + 1) ((n : ℤ) + 1 - 3 * j),
      bi Q (2 * n + 1) ((n : ℤ) - 3 * j)]
    rw [show (n : ℤ) + 1 - 3 * j - 1 = (n : ℤ) - 3 * j by omega, pow_add, pow_add]
    ring
  have hzero :
      (∑ j ∈ Finset.Icc (-M) M,
        ad Q (2 * n + 1) ((n : ℤ) - 3 * j) *
          Q ^ (((n : ℤ) - 3 * j).toNat + (6 * j * j + 5 * j + 1).toNat)) =
      ∑ j ∈ Finset.Icc (-M) M,
        ad Q (2 * n + 1) ((n : ℤ) + 1 - 3 * j) *
          Q ^ (((n : ℤ) + 1 - 3 * j).toNat + (6 * j * j + j).toNat) := by
    rw [← sum_Icc_neg M]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : 0 ≤ (n : ℤ) + 3 * j ∧ (n : ℤ) + 3 * j ≤ 2 * n + 1
    · have hj1 : 0 ≤ (n : ℤ) + 1 - 3 * j := by omega
      have hsymm : ad Q (2 * n + 1) ((n : ℤ) - 3 * (-j)) =
          ad Q (2 * n + 1) ((n : ℤ) + 1 - 3 * j) := by
        rw [show (n : ℤ) - 3 * (-j) = (2 * n + 1 : ℕ) - ((n : ℤ) + 1 - 3 * j) by omega]
        exact au Q (2 * n + 1) _
      have hexp :
          ((n : ℤ) - 3 * (-j)).toNat + (6 * (-j) * (-j) + 5 * (-j) + 1).toNat =
          ((n : ℤ) + 1 - 3 * j).toNat + (6 * j * j + j).toNat := by
        have hlin : 6 * (-j) * (-j) + 5 * (-j) + 1 = 6 * j * j + j - 6 * j + 1 := by ring
        have hp1 : 0 ≤ 6 * (-j) * (-j) + 5 * (-j) + 1 := by
          rcases (by omega : j = 0 ∨ j ≤ -1 ∨ 1 ≤ j) with rfl | h | h <;> nlinarith
        have hp2 : 0 ≤ 6 * j * j + j := by
          rcases (by omega : j = 0 ∨ j ≤ -1 ∨ 1 ≤ j) with rfl | h | h <;> nlinarith
        rw [hlin] at hp1 ⊢
        omega
      rw [hsymm, hexp]
    · have h0a : ad Q (2 * n + 1) ((n : ℤ) - 3 * (-j)) = 0 := by
        have hlt_or_gt : (n : ℤ) + 3 * j < 0 ∨ (2 * n + 1 : ℤ) < (n : ℤ) + 3 * j := by omega
        rcases hlt_or_gt with hlt | hgt
        · exact af Q (2 * n + 1) (by omega)
        · exact ak Q (2 * n + 1) (by omega)
      have h0b : ad Q (2 * n + 1) ((n : ℤ) + 1 - 3 * j) = 0 := by
        have hlt_or_gt : (n : ℤ) + 3 * j < 0 ∨ (2 * n + 1 : ℤ) < (n : ℤ) + 3 * j := by omega
        rcases hlt_or_gt with hlt | hgt
        · exact ak Q (2 * n + 1) (by omega)
        · exact af Q (2 * n + 1) (by omega)
      rw [h0a, h0b, zero_mul, zero_mul]
  rw [hsplit, Finset.sum_sub_distrib, hzero, sub_self, add_zero]

private lemma bl {R : Type*} [CommRing R] (Q : R) (n : ℕ) (M : ℤ)
    (hM : (2 * n : ℤ) + 4 ≤ M) :
    ba Q (2 * n + 1) n M = ba Q (2 * n) n M := by
  have hsplit : ba Q (2 * n + 1) n M =
      ba Q (2 * n) n M +
      ∑ j ∈ Finset.Icc (-M) M,
        (ad Q (2 * n) ((n : ℤ) - 3 * j - 1) *
          Q ^ (((n : ℤ) + 1 + 3 * j).toNat + (6 * j * j + j).toNat) -
         ad Q (2 * n) ((n : ℤ) - 3 * j - 2) *
          Q ^ (((n : ℤ) + 2 + 3 * j).toNat + (6 * j * j + 5 * j + 1).toNat)) := by
    simp only [ba]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bp Q (2 * n) ((n : ℤ) - 3 * j),
      bp Q (2 * n) ((n : ℤ) - 3 * j - 1)]
    have heq1 : ((2 * n : ℕ) : ℤ) + 1 - ((n : ℤ) - 3 * j) = (n : ℤ) + 1 + 3 * j := by omega
    have heq2 : ((2 * n : ℕ) : ℤ) + 1 - ((n : ℤ) - 3 * j - 1) = (n : ℤ) + 2 + 3 * j := by omega
    have heq3 : (n : ℤ) - 3 * j - 1 - 1 = (n : ℤ) - 3 * j - 2 := by omega
    rw [heq1, heq2, heq3, pow_add, pow_add]
    ring
  have hzero :
      (∑ j ∈ Finset.Icc (-M) M,
        ad Q (2 * n) ((n : ℤ) - 3 * j - 2) *
          Q ^ (((n : ℤ) + 2 + 3 * j).toNat + (6 * j * j + 5 * j + 1).toNat)) =
      ∑ j ∈ Finset.Icc (-M) M,
        ad Q (2 * n) ((n : ℤ) - 3 * j - 1) *
          Q ^ (((n : ℤ) + 1 + 3 * j).toNat + (6 * j * j + j).toNat) := by
    let g : ℤ → R := fun j =>
      ad Q (2 * n) ((n : ℤ) - 3 * j - 1) *
        Q ^ (((n : ℤ) + 1 + 3 * j).toNat + (6 * j * j + j).toNat)
    have hb1 : g M = 0 := by
      dsimp only [g]
      rw [af Q (2 * n) (by omega), zero_mul]
    have hb2 : g (-M - 1) = 0 := by
      dsimp only [g]
      rw [ak Q (2 * n) (by omega), zero_mul]
    rw [← bg M (by omega) g hb1 hb2]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g]
    by_cases hj : 0 ≤ (n : ℤ) - 3 * j - 2 ∧ (n : ℤ) - 3 * j - 2 ≤ 2 * n
    · have hj1 : 0 ≤ (n : ℤ) + 2 + 3 * j := by omega
      have hsymm : ad Q (2 * n) ((n : ℤ) - 3 * (-j - 1) - 1) =
          ad Q (2 * n) ((n : ℤ) - 3 * j - 2) := by
        rw [show (n : ℤ) - 3 * (-j - 1) - 1 = (2 * n : ℕ) - ((n : ℤ) - 3 * j - 2) by omega]
        exact au Q (2 * n) _
      have hexp :
          ((n : ℤ) + 1 + 3 * (-j - 1)).toNat + (6 * (-j - 1) * (-j - 1) + (-j - 1)).toNat =
          ((n : ℤ) + 2 + 3 * j).toNat + (6 * j * j + 5 * j + 1).toNat := by
        have hlin : 6 * (-j - 1) * (-j - 1) + (-j - 1) = 6 * j * j + 11 * j + 5 := by ring
        have hp1 : 0 ≤ 6 * (-j - 1) * (-j - 1) + (-j - 1) := by
          rcases (by omega : j = -1 ∨ j ≤ -2 ∨ 0 ≤ j) with rfl | h | h <;> nlinarith
        have hp2 : 0 ≤ 6 * j * j + 5 * j + 1 := by
          rcases (by omega : j = 0 ∨ j ≤ -1 ∨ 1 ≤ j) with rfl | h | h <;> nlinarith
        rw [hlin] at hp1 ⊢
        omega
      rw [hsymm, hexp]
    · have h0a : ad Q (2 * n) ((n : ℤ) - 3 * j - 2) = 0 := by
        have hlt_or_gt : (n : ℤ) - 3 * j - 2 < 0 ∨ (2 * n : ℤ) < (n : ℤ) - 3 * j - 2 := by omega
        rcases hlt_or_gt with hlt | hgt
        · exact af Q (2 * n) hlt
        · exact ak Q (2 * n) hgt
      have h0b : ad Q (2 * n) ((n : ℤ) - 3 * (-j - 1) - 1) = 0 := by
        have hlt_or_gt : (n : ℤ) - 3 * j - 2 < 0 ∨ (2 * n : ℤ) < (n : ℤ) - 3 * j - 2 := by omega
        rcases hlt_or_gt with hlt | hgt
        · exact ak Q (2 * n) (by omega)
        · exact af Q (2 * n) (by omega)
      rw [h0a, h0b, zero_mul, zero_mul]
  rw [hsplit, Finset.sum_sub_distrib, hzero, sub_self, add_zero]

private lemma E_sum_base {R : Type*} [CommRing R] (Q : R) (M : ℤ) (hM : 4 ≤ M) :
    ba Q 0 0 M = 1 := by
  have hzero : ∀ j ∈ Finset.Icc (-M) M, j ≠ 0 →
      ad Q 0 ((0 : ℤ) - 3 * j) * Q ^ (6 * j * j + j).toNat -
        ad Q 0 ((0 : ℤ) - 3 * j - 1) * Q ^ (6 * j * j + 5 * j + 1).toNat = 0 := by
    intro j _ hj
    have h1 : ad Q 0 ((0 : ℤ) - 3 * j) = 0 := by
      have hlt_or_gt : (0 : ℤ) - 3 * j < 0 ∨ (0 : ℤ) < (0 : ℤ) - 3 * j := by omega
      rcases hlt_or_gt with h | h
      · exact af Q 0 h
      · exact ak Q 0 h
    have h2 : ad Q 0 ((0 : ℤ) - 3 * j - 1) = 0 := by
      have hlt_or_gt : (0 : ℤ) - 3 * j - 1 < 0 ∨ (0 : ℤ) < (0 : ℤ) - 3 * j - 1 := by omega
      rcases hlt_or_gt with h | h
      · exact af Q 0 h
      · exact ak Q 0 h
    rw [h1, h2, zero_mul, zero_mul, sub_zero]
  rw [ba, Finset.sum_eq_single (0 : ℤ) hzero (by intro h; simp at h; omega)]
  simp [ad, aj]

private lemma bk {R : Type*} [CommRing R] (Q : R) :
    ∀ n : ℕ, ∀ M : ℤ, (2 * n : ℤ) + 4 ≤ M →
      ba Q (2 * n) n M = 1 ∧ ba Q (2 * n + 1) n M = 1 := by
  intro n
  induction n with
  | zero =>
    intro M hM
    have hev := E_sum_base Q M (by omega)
    have hodd := bl Q 0 M (by omega)
    exact ⟨by simpa using hev, by rw [hodd, show 2 * 0 = 0 by omega, Nat.cast_zero, hev]⟩
  | succ n ih =>
    intro M hM
    have hprev := (ih M (by omega)).2
    have hev : ba Q (2 * (n + 1)) (n + 1) M = 1 := by
      rw [ci Q n M (by omega), hprev]
    have hodd : ba Q (2 * (n + 1) + 1) (n + 1) M = 1 := by
      rw [← Nat.cast_succ n, bl Q (n + 1) M (by omega), Nat.cast_succ, hev]
    exact ⟨hev, hodd⟩

private lemma cz {R : Type*} [CommRing R] (Q : R) (n : ℕ) (M : ℤ)
    (hM : (2 * n : ℤ) + 4 ≤ M) :
    bj Q n M = Q ^ n := by
  have h1 : bj Q n M =
      Q ^ n *
        ((∑ j ∈ Finset.Icc (-M) M, ad Q (2 * n) ((n : ℤ) - 3 * j) * Q ^ (6 * j * j + j).toNat) -
         ∑ j ∈ Finset.Icc (-M) M,
          ad Q (2 * n) ((n : ℤ) - 3 * j - 2) * Q ^ (6 * j * j + 7 * j + 2).toNat) := by
    rw [bj, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [bi Q (2 * n) ((n : ℤ) - 3 * j),
      bp Q (2 * n) ((n : ℤ) - 3 * j - 1)]
    have heq1 : ((2 * n : ℕ) : ℤ) + 1 - ((n : ℤ) - 3 * j - 1) = (n : ℤ) + 2 + 3 * j := by omega
    have heq2 : (n : ℤ) - 3 * j - 1 - 1 = (n : ℤ) - 3 * j - 2 := by omega
    rw [heq1, heq2]
    have hp_A : ad Q (2 * n) ((n : ℤ) - 3 * j) * Q ^ ((n : ℤ) - 3 * j).toNat *
        Q ^ (6 * j * j + 4 * j).toNat =
        Q ^ n * (ad Q (2 * n) ((n : ℤ) - 3 * j) * Q ^ (6 * j * j + j).toNat) := by
      by_cases hj : 0 ≤ (n : ℤ) - 3 * j
      · have hpj : 0 ≤ 6 * j * j + 4 * j := by
          rcases (by omega : j = 0 ∨ j ≤ -1 ∨ 1 ≤ j) with rfl | h | h <;> nlinarith
        have hpj2 : 0 ≤ 6 * j * j + j := by
          rcases (by omega : j = 0 ∨ j ≤ -1 ∨ 1 ≤ j) with rfl | h | h <;> nlinarith
        calc
          ad Q (2 * n) ((n : ℤ) - 3 * j) * Q ^ ((n : ℤ) - 3 * j).toNat *
              Q ^ (6 * j * j + 4 * j).toNat
              = ad Q (2 * n) ((n : ℤ) - 3 * j) *
                  Q ^ (((n : ℤ) - 3 * j).toNat + (6 * j * j + 4 * j).toNat) := by
                rw [mul_assoc, ← pow_add]
          _ = ad Q (2 * n) ((n : ℤ) - 3 * j) * Q ^ (n + (6 * j * j + j).toNat) := by
              congr 2; omega
          _ = Q ^ n * (ad Q (2 * n) ((n : ℤ) - 3 * j) * Q ^ (6 * j * j + j).toNat) := by
              rw [pow_add]; ring
      · rw [af Q (2 * n) (by omega), zero_mul, zero_mul, zero_mul, mul_zero]
    have hp_B : ad Q (2 * n) ((n : ℤ) - 3 * j - 2) * Q ^ ((n : ℤ) + 2 + 3 * j).toNat *
        Q ^ (6 * j * j + 4 * j).toNat =
        Q ^ n * (ad Q (2 * n) ((n : ℤ) - 3 * j - 2) * Q ^ (6 * j * j + 7 * j + 2).toNat) := by
      by_cases hj : 0 ≤ (n : ℤ) - 3 * j - 2 ∧ (n : ℤ) - 3 * j - 2 ≤ 2 * n
      · have hpj : 0 ≤ 6 * j * j + 4 * j := by
          rcases (by omega : j = 0 ∨ j ≤ -1 ∨ 1 ≤ j) with rfl | h | h <;> nlinarith
        have hpj2 : 0 ≤ 6 * j * j + 7 * j + 2 := by
          rcases (by omega : j = 0 ∨ j ≤ -1 ∨ 1 ≤ j) with rfl | h | h <;> nlinarith
        calc
          ad Q (2 * n) ((n : ℤ) - 3 * j - 2) * Q ^ ((n : ℤ) + 2 + 3 * j).toNat *
              Q ^ (6 * j * j + 4 * j).toNat
              = ad Q (2 * n) ((n : ℤ) - 3 * j - 2) *
                  Q ^ (((n : ℤ) + 2 + 3 * j).toNat + (6 * j * j + 4 * j).toNat) := by
                rw [mul_assoc, ← pow_add]
          _ = ad Q (2 * n) ((n : ℤ) - 3 * j - 2) * Q ^ (n + (6 * j * j + 7 * j + 2).toNat) := by
              congr 2; omega
          _ = Q ^ n * (ad Q (2 * n) ((n : ℤ) - 3 * j - 2) *
                Q ^ (6 * j * j + 7 * j + 2).toNat) := by
              rw [pow_add]; ring
      · have h0 : ad Q (2 * n) ((n : ℤ) - 3 * j - 2) = 0 := by
          have hlt_or_gt : (n : ℤ) - 3 * j - 2 < 0 ∨ (2 * n : ℤ) < (n : ℤ) - 3 * j - 2 := by omega
          rcases hlt_or_gt with h | h
          · exact af Q (2 * n) h
          · exact ak Q (2 * n) h
        rw [h0, zero_mul, zero_mul, zero_mul, mul_zero]
    calc
      (ad Q (2 * n) ((n : ℤ) - 3 * j - 1) + Q ^ ((n : ℤ) - 3 * j).toNat *
            ad Q (2 * n) ((n : ℤ) - 3 * j) -
          (Q ^ ((n : ℤ) + 2 + 3 * j).toNat * ad Q (2 * n) ((n : ℤ) - 3 * j - 2) +
            ad Q (2 * n) ((n : ℤ) - 3 * j - 1))) *
          Q ^ (6 * j * j + 4 * j).toNat
          = ad Q (2 * n) ((n : ℤ) - 3 * j) * Q ^ ((n : ℤ) - 3 * j).toNat *
              Q ^ (6 * j * j + 4 * j).toNat -
            ad Q (2 * n) ((n : ℤ) - 3 * j - 2) * Q ^ ((n : ℤ) + 2 + 3 * j).toNat *
              Q ^ (6 * j * j + 4 * j).toNat := by ring
      _ = _ := by rw [hp_A, hp_B]
  have h2 :
      (∑ j ∈ Finset.Icc (-M) M,
        ad Q (2 * n) ((n : ℤ) - 3 * j - 2) * Q ^ (6 * j * j + 7 * j + 2).toNat) =
      ∑ j ∈ Finset.Icc (-M) M,
        ad Q (2 * n) ((n : ℤ) - 3 * j - 1) * Q ^ (6 * j * j + 5 * j + 1).toNat := by
    let g : ℤ → R := fun j =>
      ad Q (2 * n) ((n : ℤ) - 3 * j - 1) * Q ^ (6 * j * j + 5 * j + 1).toNat
    have hb1 : g M = 0 := by
      dsimp only [g]
      rw [af Q (2 * n) (by omega), zero_mul]
    have hb2 : g (-M - 1) = 0 := by
      dsimp only [g]
      rw [ak Q (2 * n) (by omega), zero_mul]
    rw [← bg M (by omega) g hb1 hb2]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g]
    have hsymm : ad Q (2 * n) ((n : ℤ) - 3 * (-j - 1) - 1) =
        ad Q (2 * n) ((n : ℤ) - 3 * j - 2) := by
      rw [show (n : ℤ) - 3 * (-j - 1) - 1 = (2 * n : ℕ) - ((n : ℤ) - 3 * j - 2) by omega]
      exact au Q (2 * n) _
    have hexp : (6 * (-j - 1) * (-j - 1) + 5 * (-j - 1) + 1).toNat =
        (6 * j * j + 7 * j + 2).toNat := by
      congr 1
      ring
    rw [hsymm, hexp]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hev := (bk Q n M hM).1
  rw [ba] at hev
  rw [hev, mul_one]

private noncomputable def am (r : ℕ) : PowerSeries ℚ :=
  let j := r / 3
  if r % 3 = 0 then
    X ^ (12 * j ^ 2 + 2 * j) * (1 - X ^ (6 * j + 1))
  else if r % 3 = 1 then
    X ^ (12 * j ^ 2 + 8 * j + 1) * (1 - X ^ (2 * j + 1)) * (1 - X ^ (6 * j + 3))
  else
    -(X ^ (12 * j ^ 2 + 16 * j + 5) * (1 - X ^ (6 * j + 5)))

private lemma cj (j : ℕ) :
    am (3 * j) = X ^ (12 * j ^ 2 + 2 * j) * (1 - X ^ (6 * j + 1)) := by
  simp [am, Nat.mul_div_right _ (by omega : 0 < 3), Nat.mul_mod_right]

private lemma cr (j : ℕ) :
    am (3 * j + 1) =
      X ^ (12 * j ^ 2 + 8 * j + 1) * (1 - X ^ (2 * j + 1)) * (1 - X ^ (6 * j + 3)) := by
  have hd : (3 * j + 1) / 3 = j := by omega
  have hm : (3 * j + 1) % 3 = 1 := by omega
  simp [am, hd, hm]

private lemma cq (j : ℕ) :
    am (3 * j + 2) = -(X ^ (12 * j ^ 2 + 16 * j + 5) * (1 - X ^ (6 * j + 5))) := by
  have hd : (3 * j + 2) / 3 = j := by omega
  have hm : (3 * j + 2) % 3 = 2 := by omega
  simp [am, hd, hm]

private lemma bu {R : Type*} [AddCommMonoid R] (K : ℕ) (f : ℕ → R) :
    ∑ r ∈ Finset.range (3 * K), f r =
      ∑ j ∈ Finset.range K, (f (3 * j) + f (3 * j + 1) + f (3 * j + 2)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 3 * (K + 1) = 3 * K + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    abel

private lemma ce {R : Type*} [AddCommMonoid R] (K : ℕ) (f : ℤ → R) :
    ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f j =
      (∑ m ∈ Finset.range K, (f m + f (-1 - m))) + f K := by
  have hsplit : Finset.Icc (-(K : ℤ)) (K : ℤ) =
      insert (K : ℤ) (Finset.Icc (-(K : ℤ)) ((K : ℤ) - 1)) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hm : (K : ℤ) ∉ Finset.Icc (-(K : ℤ)) ((K : ℤ) - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hinner : ∑ j ∈ Finset.Icc (-(K : ℤ)) ((K : ℤ) - 1), f j =
      ∑ m ∈ Finset.range K, (f m + f (-1 - m)) := by
    clear hsplit hm
    induction K with
    | zero => simp
    | succ K ih =>
      have hs : Finset.Icc (-(↑(K + 1) : ℤ)) ((↑(K + 1) : ℤ) - 1) =
          insert (K : ℤ) (insert (-(K : ℤ) - 1) (Finset.Icc (-(K : ℤ)) ((K : ℤ) - 1))) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hma : (K : ℤ) ∉ insert (-(K : ℤ) - 1) (Finset.Icc (-(K : ℤ)) ((K : ℤ) - 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hmb : -(K : ℤ) - 1 ∉ Finset.Icc (-(K : ℤ)) ((K : ℤ) - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hs, Finset.sum_insert hma, Finset.sum_insert hmb, ih, Finset.sum_range_succ]
      rw [show (-1 - (K : ℤ)) = -(K : ℤ) - 1 by omega]
      abel
  rw [hsplit, Finset.sum_insert hm, hinner, add_comm]

private lemma cs (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), qbin (X ^ 2) (2 * n + 1) (n - r) * am r =
      1 - X ^ (2 * n + 1) := by
  let K := 2 * n + 4
  let M : ℤ := K
  have hM : (2 * n : ℤ) + 4 ≤ M := le_rfl
  have hE := (bk (X ^ 2 : PowerSeries ℚ) n M hM).2
  have hO := cz (X ^ 2 : PowerSeries ℚ) n M hM
  have hEO : ba (X ^ 2 : PowerSeries ℚ) (2 * n + 1) n M -
      X * bj (X ^ 2 : PowerSeries ℚ) n M = 1 - X ^ (2 * n + 1) := by
    rw [hE, hO, ← pow_mul, ← pow_succ']
  have hr_ext :
      (∑ r ∈ Finset.range (n + 1), qbin (X ^ 2) (2 * n + 1) (n - r) * am r) =
      ∑ r ∈ Finset.range (3 * K), ad (X ^ 2) (2 * n + 1) ((n : ℤ) - r) * am r := by
    have hsub : Finset.range (n + 1) ⊆ Finset.range (3 * K) := by
      intro r hr
      rw [Finset.mem_range] at hr ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      simp only [ad, show 0 ≤ (n : ℤ) - r by omega, ↓reduceIte]
      rw [show ((n : ℤ) - r).toNat = n - r by omega]
    · intro r _ hrn
      rw [Finset.mem_range] at hrn
      rw [af _ _ (by omega), zero_mul]
  rw [hr_ext, bu K]
  have hL :
      ba (X ^ 2 : PowerSeries ℚ) (2 * n + 1) n M -
        X * bj (X ^ 2 : PowerSeries ℚ) n M =
      ∑ j ∈ Finset.Icc (-M) M,
        (ad (X ^ 2) (2 * n + 1) ((n : ℤ) - 3 * j) *
          ((X ^ 2) ^ (6 * j * j + j).toNat - X * (X ^ 2) ^ (6 * j * j + 4 * j).toNat) +
         ad (X ^ 2) (2 * n + 1) ((n : ℤ) - 3 * j - 1) *
          (X * (X ^ 2) ^ (6 * j * j + 4 * j).toNat - (X ^ 2) ^ (6 * j * j + 5 * j + 1).toNat)) := by
    simp only [ba, bj, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← hEO, hL, ce K]
  have hb3 : ad (X ^ 2 : PowerSeries ℚ) (2 * n + 1) ((n : ℤ) - 3 * M) = 0 :=
    af _ _ (by omega)
  have hb4 : ad (X ^ 2 : PowerSeries ℚ) (2 * n + 1) ((n : ℤ) - 3 * M - 1) = 0 :=
    af _ _ (by omega)
  rw [hb3, hb4]
  simp only [zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : ad (X ^ 2) (2 * n + 1) ((n : ℤ) - (3 * j : ℕ)) * am (3 * j) =
      ad (X ^ 2) (2 * n + 1) ((n : ℤ) - 3 * (j : ℤ)) *
        ((X ^ 2) ^ (6 * (j : ℤ) * j + j).toNat -
          X * (X ^ 2) ^ (6 * (j : ℤ) * j + 4 * j).toNat) := by
    rw [cj, show (n : ℤ) - (3 * j : ℕ) = (n : ℤ) - 3 * (j : ℤ) by push_cast; ring]
    congr 1
    have hp1 : (6 * (j : ℤ) * j + j).toNat = 6 * j ^ 2 + j := by
      have hsq : 6 * (j : ℤ) * j + j = ((6 * j ^ 2 + j : ℕ) : ℤ) := by push_cast; ring
      rw [hsq, Int.toNat_natCast]
    have hp2 : (6 * (j : ℤ) * j + 4 * j).toNat = 6 * j ^ 2 + 4 * j := by
      have hsq : 6 * (j : ℤ) * j + 4 * j = ((6 * j ^ 2 + 4 * j : ℕ) : ℤ) := by push_cast; ring
      rw [hsq, Int.toNat_natCast]
    rw [hp1, hp2, ← pow_mul, ← pow_mul, ← pow_succ', mul_sub, mul_one, ← pow_add,
      show 2 * (6 * j ^ 2 + j) = 12 * j ^ 2 + 2 * j by ring,
      show (12 * j ^ 2 + 2 * j) + (6 * j + 1) = 2 * (6 * j ^ 2 + 4 * j) + 1 by ring]
  have h2 : ad (X ^ 2) (2 * n + 1) ((n : ℤ) - (3 * j + 1 : ℕ)) * am (3 * j + 1) =
      ad (X ^ 2) (2 * n + 1) ((n : ℤ) - 3 * (j : ℤ) - 1) *
        (X * (X ^ 2) ^ (6 * (j : ℤ) * j + 4 * j).toNat -
          (X ^ 2) ^ (6 * (j : ℤ) * j + 5 * j + 1).toNat) +
      ad (X ^ 2) (2 * n + 1) ((n : ℤ) - 3 * (-1 - (j : ℤ)) - 1) *
        (X * (X ^ 2) ^ (6 * (-1 - (j : ℤ)) * (-1 - j) + 4 * (-1 - j)).toNat -
          (X ^ 2) ^ (6 * (-1 - (j : ℤ)) * (-1 - j) + 5 * (-1 - j) + 1).toNat) := by
    have hsymm : ad (X ^ 2 : PowerSeries ℚ) (2 * n + 1) ((n : ℤ) - 3 * (-1 - (j : ℤ)) - 1) =
        ad (X ^ 2 : PowerSeries ℚ) (2 * n + 1) ((n : ℤ) - (3 * j + 1 : ℕ)) := by
      rw [show (n : ℤ) - 3 * (-1 - (j : ℤ)) - 1 = (2 * n + 1 : ℕ) - ((n : ℤ) - (3 * j + 1 : ℕ))
        by omega]
      exact au _ _ _
    have hidx : (n : ℤ) - 3 * (j : ℤ) - 1 = (n : ℤ) - (3 * j + 1 : ℕ) := by omega
    rw [hsymm, hidx, cr, ← mul_add]
    congr 1
    have hp1 : (6 * (j : ℤ) * j + 4 * j).toNat = 6 * j ^ 2 + 4 * j := by
      have hsq : 6 * (j : ℤ) * j + 4 * j = ((6 * j ^ 2 + 4 * j : ℕ) : ℤ) := by push_cast; ring
      rw [hsq, Int.toNat_natCast]
    have hp2 : (6 * (j : ℤ) * j + 5 * j + 1).toNat = 6 * j ^ 2 + 5 * j + 1 := by
      have hsq : 6 * (j : ℤ) * j + 5 * j + 1 = ((6 * j ^ 2 + 5 * j + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [hsq, Int.toNat_natCast]
    have hp3 : (6 * (-1 - (j : ℤ)) * (-1 - j) + 4 * (-1 - j)).toNat = 6 * j ^ 2 + 8 * j + 2 := by
      have hsq : 6 * (-1 - (j : ℤ)) * (-1 - j) + 4 * (-1 - j) =
          ((6 * j ^ 2 + 8 * j + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hsq, Int.toNat_natCast]
    have hp4 : (6 * (-1 - (j : ℤ)) * (-1 - j) + 5 * (-1 - j) + 1).toNat = 6 * j ^ 2 + 7 * j + 2 := by
      have hsq : 6 * (-1 - (j : ℤ)) * (-1 - j) + 5 * (-1 - j) + 1 =
          ((6 * j ^ 2 + 7 * j + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hsq, Int.toNat_natCast]
    rw [hp1, hp2, hp3, hp4, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_succ']
    have ha1 : 2 * (6 * j ^ 2 + 4 * j) + 1 = 12 * j ^ 2 + 8 * j + 1 := by ring
    have ha2 : 2 * (6 * j ^ 2 + 5 * j + 1) = 12 * j ^ 2 + 10 * j + 2 := by ring
    have ha3 : 2 * (6 * j ^ 2 + 8 * j + 2) + 1 = 12 * j ^ 2 + 16 * j + 5 := by ring
    have ha4 : 2 * (6 * j ^ 2 + 7 * j + 2) = 12 * j ^ 2 + 14 * j + 4 := by ring
    rw [ha1, ha2, ha3, ha4]
    have hb1 : (12 * j ^ 2 + 8 * j + 1) + (2 * j + 1) = 12 * j ^ 2 + 10 * j + 2 := by ring
    have hb2 : (12 * j ^ 2 + 8 * j + 1) + (6 * j + 3) = 12 * j ^ 2 + 14 * j + 4 := by ring
    have hb3 : (12 * j ^ 2 + 10 * j + 2) + (6 * j + 3) = 12 * j ^ 2 + 16 * j + 5 := by
      ring
    calc
      (X : PowerSeries ℚ) ^ (12 * j ^ 2 + 8 * j + 1) * (1 - X ^ (2 * j + 1)) *
          (1 - X ^ (6 * j + 3))
          = (X : PowerSeries ℚ) ^ (12 * j ^ 2 + 8 * j + 1) -
              X ^ ((12 * j ^ 2 + 8 * j + 1) + (2 * j + 1)) -
              X ^ ((12 * j ^ 2 + 8 * j + 1) + (6 * j + 3)) +
              X ^ ((12 * j ^ 2 + 8 * j + 1) + (2 * j + 1) + (6 * j + 3)) := by
                rw [pow_add, pow_add, pow_add]
                ring
      _ = (X ^ (12 * j ^ 2 + 8 * j + 1) - X ^ (12 * j ^ 2 + 10 * j + 2)) +
            (X ^ (12 * j ^ 2 + 16 * j + 5) - X ^ (12 * j ^ 2 + 14 * j + 4)) := by
              rw [hb1, hb2, hb3]
              ring
  have h3 : ad (X ^ 2) (2 * n + 1) ((n : ℤ) - (3 * j + 2 : ℕ)) * am (3 * j + 2) =
      ad (X ^ 2) (2 * n + 1) ((n : ℤ) - 3 * (-1 - (j : ℤ))) *
        ((X ^ 2) ^ (6 * (-1 - (j : ℤ)) * (-1 - j) + (-1 - j)).toNat -
          X * (X ^ 2) ^ (6 * (-1 - (j : ℤ)) * (-1 - j) + 4 * (-1 - j)).toNat) := by
    have hsymm : ad (X ^ 2 : PowerSeries ℚ) (2 * n + 1) ((n : ℤ) - 3 * (-1 - (j : ℤ))) =
        ad (X ^ 2 : PowerSeries ℚ) (2 * n + 1) ((n : ℤ) - (3 * j + 2 : ℕ)) := by
      rw [show (n : ℤ) - 3 * (-1 - (j : ℤ)) = (2 * n + 1 : ℕ) - ((n : ℤ) - (3 * j + 2 : ℕ))
        by omega]
      exact au _ _ _
    rw [hsymm, cq]
    congr 1
    have hp1 : (6 * (-1 - (j : ℤ)) * (-1 - j) + (-1 - j)).toNat = 6 * j ^ 2 + 11 * j + 5 := by
      have hsq : 6 * (-1 - (j : ℤ)) * (-1 - j) + (-1 - j) =
          ((6 * j ^ 2 + 11 * j + 5 : ℕ) : ℤ) := by push_cast; ring
      rw [hsq, Int.toNat_natCast]
    have hp2 : (6 * (-1 - (j : ℤ)) * (-1 - j) + 4 * (-1 - j)).toNat = 6 * j ^ 2 + 8 * j + 2 := by
      have hsq : 6 * (-1 - (j : ℤ)) * (-1 - j) + 4 * (-1 - j) =
          ((6 * j ^ 2 + 8 * j + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hsq, Int.toNat_natCast]
    rw [hp1, hp2, ← pow_mul, ← pow_mul, ← pow_succ']
    have ha1 : 2 * (6 * j ^ 2 + 11 * j + 5) = 12 * j ^ 2 + 22 * j + 10 := by ring
    have ha2 : 2 * (6 * j ^ 2 + 8 * j + 2) + 1 = 12 * j ^ 2 + 16 * j + 5 := by ring
    have ha3 : (12 * j ^ 2 + 16 * j + 5) + (6 * j + 5) = 12 * j ^ 2 + 22 * j + 10 := by ring
    rw [ha1, ha2, mul_sub, mul_one, ← pow_add, ha3]
    ring
  rw [h1, h2, h3]
  ring

end QBinomialIdentity

section BridgeToPartialSum

private noncomputable def bw (r : ℕ) : PowerSeries ℚ :=
  am r * (1 - X)⁻¹

private noncomputable def bf (n : ℕ) : PowerSeries ℚ :=
  ∑ r ∈ Finset.range (n + 1),
    bw r * (aa (X ^ 2) (X ^ 2) (n - r) * aa (X ^ 4) (X ^ 2) (n + r))⁻¹

private lemma beta'_eq (n : ℕ) :
    bf n = (1 + X) * (aa X X (2 * n) * aa (-X) X (2 * n + 1))⁻¹ := by
  have h1mq : constantCoeff (1 - X : PowerSeries ℚ) ≠ 0 := by
    rw [ag dvd_rfl]; exact one_ne_zero
  have h1mq2 : constantCoeff (1 - X ^ 2 : PowerSeries ℚ) ≠ 0 := by
    rw [ag (ar (by omega : 1 ≤ 2))]; exact one_ne_zero
  have hq2_2n1 : constantCoeff (aa (X ^ 2 : PowerSeries ℚ) (X ^ 2) (2 * n + 1)) ≠ 0 :=
    ab (ar (by omega : 1 ≤ 2)) (2 * n + 1)
  have hden : constantCoeff (aa (X : PowerSeries ℚ) X (2 * n) * aa (-X) X (2 * n + 1)) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (ab dvd_rfl _)
      (ab (dvd_neg.mpr dvd_rfl) _)
  have hprod :
      (1 - X : PowerSeries ℚ) * aa (X ^ 2) (X ^ 2) (2 * n + 1) * bf n =
      (1 - X ^ 2) * (1 - X ^ (2 * n + 1)) := by
    rw [bf, Finset.mul_sum, ← cs n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hnr_ne : constantCoeff (aa (X ^ 2 : PowerSeries ℚ) (X ^ 2) (n - r)) ≠ 0 :=
      ab (ar (by omega : 1 ≤ 2)) (n - r)
    have h4nr_ne : constantCoeff (aa (X ^ 4 : PowerSeries ℚ) (X ^ 2) (n + r)) ≠ 0 :=
      ab (ar (by omega : 1 ≤ 4)) (n + r)
    have hshift : aa (X ^ 2 : PowerSeries ℚ) (X ^ 2) (n + r + 1) =
        (1 - X ^ 2) * aa (X ^ 4) (X ^ 2) (n + r) := by
      rw [ax]
      congr 1
      rw [show (X ^ 2 : PowerSeries ℚ) * X ^ 2 = X ^ 4 by ring]
    have hmulP : qbin (X ^ 2 : PowerSeries ℚ) (2 * n + 1) (n - r) *
        aa (X ^ 2) (X ^ 2) (n - r) * aa (X ^ 2) (X ^ 2) (n + r + 1) =
        aa (X ^ 2) (X ^ 2) (2 * n + 1) := by
      have hqm := ck (X ^ 2 : PowerSeries ℚ) (2 * n + 1) (n - r) (by omega)
      rwa [show 2 * n + 1 - (n - r) = n + r + 1 by omega] at hqm
    calc
      (1 - X : PowerSeries ℚ) * aa (X ^ 2) (X ^ 2) (2 * n + 1) *
          (bw r * (aa (X ^ 2) (X ^ 2) (n - r) * aa (X ^ 4) (X ^ 2) (n + r))⁻¹)
          = ((1 - X) * (1 - X)⁻¹) *
            (aa (X ^ 2) (X ^ 2) (n - r) * (aa (X ^ 2) (X ^ 2) (n - r))⁻¹) *
            (aa (X ^ 4) (X ^ 2) (n + r) * (aa (X ^ 4) (X ^ 2) (n + r))⁻¹) *
            (qbin (X ^ 2) (2 * n + 1) (n - r) * (1 - X ^ 2) * am r) := by
            rw [← hmulP, hshift, bw, PowerSeries.mul_inv_rev]
            ring
      _ = (1 - X ^ 2) * (qbin (X ^ 2) (2 * n + 1) (n - r) * am r) := by
            rw [PowerSeries.mul_inv_cancel _ h1mq, PowerSeries.mul_inv_cancel _ hnr_ne,
              PowerSeries.mul_inv_cancel _ h4nr_ne]
            ring
  have hrel :
      (aa (X : PowerSeries ℚ) X (2 * n) * aa (-X) X (2 * n + 1)) *
          ((1 - X) * aa (X ^ 2) (X ^ 2) (2 * n + 1)) * bf n =
      (aa X X (2 * n) * aa (-X) X (2 * n + 1)) * ((1 - X ^ 2) * (1 - X ^ (2 * n + 1))) := by
    rw [mul_assoc, hprod]
  have hrhs_eq :
      (aa (X : PowerSeries ℚ) X (2 * n) * aa (-X) X (2 * n + 1)) *
          ((1 - X ^ 2) * (1 - X ^ (2 * n + 1))) =
      ((1 - X) * aa (X ^ 2) (X ^ 2) (2 * n + 1)) * (1 + X) := by
    have hs : aa (X : PowerSeries ℚ) X (2 * n) * (1 - X ^ (2 * n + 1)) =
        aa X X (2 * n + 1) := by
      rw [ai, ← pow_succ']
    calc
      (aa (X : PowerSeries ℚ) X (2 * n) * aa (-X) X (2 * n + 1)) *
          ((1 - X ^ 2) * (1 - X ^ (2 * n + 1)))
          = (aa (X : PowerSeries ℚ) X (2 * n) * (1 - X ^ (2 * n + 1))) *
              aa (-X) X (2 * n + 1) * ((1 - X) * (1 + X)) := by ring
      _ = (1 - X : PowerSeries ℚ) * (aa X X (2 * n + 1) * aa (-X) X (2 * n + 1)) *
            (1 + X) := by
            rw [hs]; ring
      _ = ((1 - X : PowerSeries ℚ) * aa (X ^ 2) (X ^ 2) (2 * n + 1)) * (1 + X) := by
            rw [cb]
  rw [hrhs_eq] at hrel
  have hcancel :
      (aa (X : PowerSeries ℚ) X (2 * n) * aa (-X) X (2 * n + 1)) * bf n = 1 + X := by
    have hinv := congrArg (fun z =>
      ((1 - X : PowerSeries ℚ) * aa (X ^ 2) (X ^ 2) (2 * n + 1))⁻¹ * z) hrel
    have hc : ((1 - X : PowerSeries ℚ) * aa (X ^ 2) (X ^ 2) (2 * n + 1))⁻¹ *
        ((1 - X : PowerSeries ℚ) * aa (X ^ 2) (X ^ 2) (2 * n + 1)) = 1 := by
      rw [PowerSeries.inv_mul_cancel]
      simp [map_mul, hq2_2n1]
    calc
      (aa X X (2 * n) * aa (-X) X (2 * n + 1)) * bf n
          = 1 * ((aa X X (2 * n) * aa (-X) X (2 * n + 1)) * bf n) := by rw [one_mul]
      _ = ((1 - X) * aa (X ^ 2) (X ^ 2) (2 * n + 1))⁻¹ *
            ((1 - X) * aa (X ^ 2) (X ^ 2) (2 * n + 1)) *
            ((aa X X (2 * n) * aa (-X) X (2 * n + 1)) * bf n) := by rw [hc]
      _ = ((1 - X) * aa (X ^ 2) (X ^ 2) (2 * n + 1))⁻¹ *
            ((aa X X (2 * n) * aa (-X) X (2 * n + 1)) *
              ((1 - X) * aa (X ^ 2) (X ^ 2) (2 * n + 1)) * bf n) := by ring
      _ = ((1 - X) * aa (X ^ 2) (X ^ 2) (2 * n + 1))⁻¹ *
            (((1 - X) * aa (X ^ 2) (X ^ 2) (2 * n + 1)) * (1 + X)) := by rw [hinv]
      _ = 1 * (1 + X) := by rw [← mul_assoc, hc]
      _ = 1 + X := one_mul _
  calc
    bf n = 1 * bf n := by rw [one_mul]
    _ = ((aa X X (2 * n) * aa (-X) X (2 * n + 1))⁻¹ *
          (aa X X (2 * n) * aa (-X) X (2 * n + 1))) * bf n := by
          rw [PowerSeries.inv_mul_cancel _ hden]
    _ = (aa X X (2 * n) * aa (-X) X (2 * n + 1))⁻¹ *
          ((aa X X (2 * n) * aa (-X) X (2 * n + 1)) * bf n) := by ring
    _ = (1 + X) * (aa X X (2 * n) * aa (-X) X (2 * n + 1))⁻¹ := by
          rw [hcancel, mul_comm]

private noncomputable def bb (r : ℕ) : PowerSeries ℚ :=
  let j := r / 3
  if r % 3 = 0 then
    X ^ (12 * j ^ 2 + 5 * j)
  else if r % 3 = 1 then
    X ^ (12 * j ^ 2 + 11 * j + 2) - X ^ (12 * j ^ 2 + 13 * j + 3)
  else
    -(X ^ (12 * j ^ 2 + 19 * j + 7))

private lemma be (r : ℕ) : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega

private lemma termR_eq (r : ℕ) :
    bb r = X ^ r * am r * (1 - X ^ (2 * r + 1))⁻¹ := by
  have hne : constantCoeff (1 - X ^ (2 * r + 1) : PowerSeries ℚ) ≠ 0 := by
    rw [ag (ar (by omega : 1 ≤ 2 * r + 1))]
    exact one_ne_zero
  have hm : bb r * (1 - X ^ (2 * r + 1)) = X ^ r * am r := by
    rcases be r with hr | hr | hr
    · obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero hr
      have hd : (3 * j) / 3 = j := by omega
      simp only [bb, am, hd, hr, ↓reduceIte]
      have hp1 : 2 * (3 * j) + 1 = 6 * j + 1 := by omega
      have hp2 : 3 * j + (12 * j ^ 2 + 2 * j) = 12 * j ^ 2 + 5 * j := by ring
      rw [hp1, ← hp2, pow_add]
      ring
    · have hdiv : r = 3 * (r / 3) + 1 := by omega
      set j := r / 3
      simp only [bb, am, hr, Nat.one_ne_zero, ↓reduceIte]
      have h1 : ((X : PowerSeries ℚ) ^ (12 * j ^ 2 + 11 * j + 2) - X ^ (12 * j ^ 2 + 13 * j + 3)) *
          (1 - X ^ (2 * r + 1)) =
          X ^ (12 * j ^ 2 + 11 * j + 2) * (1 - X ^ (2 * j + 1)) * (1 - X ^ (6 * j + 3)) := by
        have hp1 : (12 * j ^ 2 + 11 * j + 2) + (2 * j + 1) = 12 * j ^ 2 + 13 * j + 3 := by ring
        have hp2 : 2 * r + 1 = 6 * j + 3 := by omega
        rw [hp2, ← hp1, pow_add]
        ring
      have hp3 : r + (12 * (r / 3) ^ 2 + 8 * (r / 3) + 1) = 12 * (r / 3) ^ 2 + 11 * (r / 3) + 2 := by
        calc
          r + (12 * (r / 3) ^ 2 + 8 * (r / 3) + 1)
              = (3 * (r / 3) + 1) + (12 * (r / 3) ^ 2 + 8 * (r / 3) + 1) := by
                rw [show 3 * (r / 3) + 1 = r by omega]
          _ = 12 * (r / 3) ^ 2 + 11 * (r / 3) + 2 := by ring
      rw [h1]
      calc
        (X : PowerSeries ℚ) ^ (12 * j ^ 2 + 11 * j + 2) * (1 - X ^ (2 * j + 1)) *
            (1 - X ^ (6 * j + 3))
            = (X ^ r * X ^ (12 * (r / 3) ^ 2 + 8 * (r / 3) + 1)) *
                (1 - X ^ (2 * (r / 3) + 1)) * (1 - X ^ (6 * (r / 3) + 3)) := by
              rw [← pow_add, hp3]
        _ = X ^ r * (X ^ (12 * (r / 3) ^ 2 + 8 * (r / 3) + 1) * (1 - X ^ (2 * (r / 3) + 1)) *
              (1 - X ^ (6 * (r / 3) + 3))) := by ring
    · have hdiv : r = 3 * (r / 3) + 2 := by omega
      set j := r / 3
      have hm1 : r % 3 ≠ 0 := by omega
      have hm2 : r % 3 ≠ 1 := by omega
      simp only [bb, am, hm1, hm2, ↓reduceIte]
      have hp1 : 2 * r + 1 = 6 * (r / 3) + 5 := by omega
      have hp2 : r + (12 * (r / 3) ^ 2 + 16 * (r / 3) + 5) = 12 * (r / 3) ^ 2 + 19 * (r / 3) + 7 := by
        calc
          r + (12 * (r / 3) ^ 2 + 16 * (r / 3) + 5)
              = (3 * (r / 3) + 2) + (12 * (r / 3) ^ 2 + 16 * (r / 3) + 5) := by
                rw [show 3 * (r / 3) + 2 = r by omega]
          _ = 12 * (r / 3) ^ 2 + 19 * (r / 3) + 7 := by ring
      rw [hp1, mul_neg, ← mul_assoc, ← pow_add, hp2]
      ring
  calc
    bb r = bb r * ((1 - X ^ (2 * r + 1)) * (1 - X ^ (2 * r + 1))⁻¹) := by
          rw [PowerSeries.mul_inv_cancel _ hne, mul_one]
    _ = (bb r * (1 - X ^ (2 * r + 1))) * (1 - X ^ (2 * r + 1))⁻¹ := by ring
    _ = X ^ r * am r * (1 - X ^ (2 * r + 1))⁻¹ := by rw [hm]

private lemma cp (k : ℕ) :
    X ^ (k + 1) ∣ OMA.S_oeis_a268539.partialSum k - ∑ r ∈ Finset.range (k + 1), bb r := by
  have h1px_ne : constantCoeff (1 + X : PowerSeries ℚ) ≠ 0 := by
    rw [br dvd_rfl]; exact one_ne_zero
  have h1mx_ne : constantCoeff (1 - X : PowerSeries ℚ) ≠ 0 := by
    rw [ag dvd_rfl]; exact one_ne_zero
  have hlhs :
      (1 + X : PowerSeries ℚ) * OMA.S_oeis_a268539.partialSum k =
      ∑ n ∈ Finset.range (k + 1),
        aa (X ^ 2) (X ^ 2) n * aa X (X ^ 2) n * X ^ n * bf n := by
    rw [OMA.S_oeis_a268539.partialSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← bn, beta'_eq, PowerSeries.mul_inv_rev, ← cc n]
    have hq2n : constantCoeff (aa (X : PowerSeries ℚ) X (2 * n)) ≠ 0 :=
      ab dvd_rfl (2 * n)
    have hid : (1 + X : PowerSeries ℚ) * (X ^ n * (aa (-X) X (2 * n + 1))⁻¹) =
        (aa X X (2 * n) * (aa X X (2 * n))⁻¹) *
          ((1 + X) * (X ^ n * (aa (-X) X (2 * n + 1))⁻¹)) := by
      rw [PowerSeries.mul_inv_cancel _ hq2n, one_mul]
    rw [hid]
    ring
  have hswap :
      (∑ n ∈ Finset.range (k + 1),
        aa (X ^ 2) (X ^ 2) n * aa X (X ^ 2) n * X ^ n * bf n) =
      ∑ r ∈ Finset.range (k + 1),
        bw r * ∑ n ∈ Finset.Ico r (k + 1),
          aa (X ^ 2) (X ^ 2) n * aa X (X ^ 2) n * X ^ n *
            (aa (X ^ 2) (X ^ 2) (n - r) * aa (X ^ 4) (X ^ 2) (n + r))⁻¹ := by
    simp only [bf, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
      omega
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
      omega
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; ring
  have hmod :
      X ^ (k + 1) ∣
        (1 + X) * OMA.S_oeis_a268539.partialSum k -
        (1 + X) * ∑ r ∈ Finset.range (k + 1), bb r := by
    rw [hlhs, hswap, Finset.mul_sum]
    refine cv (Finset.range (k + 1)) _ _ fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hin := ae (bw r) (bs k r (by omega))
    have heq : bw r * ((1 - X ^ 2) * (1 - X ^ (2 * r + 1))⁻¹ * X ^ r) =
        (1 + X) * bb r := by
      rw [bw, termR_eq]
      have h1mx_inv : (1 - X : PowerSeries ℚ)⁻¹ * (1 - X) = 1 :=
        PowerSeries.inv_mul_cancel _ h1mx_ne
      calc
        am r * (1 - X)⁻¹ * ((1 - X ^ 2) * (1 - X ^ (2 * r + 1))⁻¹ * X ^ r)
            = ((1 - X)⁻¹ * (1 - X)) * (1 + X) * (X ^ r * am r * (1 - X ^ (2 * r + 1))⁻¹) := by
              ring
        _ = (1 + X) * (X ^ r * am r * (1 - X ^ (2 * r + 1))⁻¹) := by
              rw [h1mx_inv, one_mul]
    rwa [heq] at hin
  exact ay h1px_ne hmod

end BridgeToPartialSum

section ArithmeticCharacterization

private lemma cx {r : ℕ} (hr : r < 24) (hsq : r * r % 48 = 25) :
    r = 5 ∨ r = 11 ∨ r = 13 ∨ r = 19 := by
  decide +revert

private lemma as (j : ℕ) :
    3 * j ≤ 12 * j ^ 2 + 5 * j ∧
    3 * j + 1 ≤ 12 * j ^ 2 + 11 * j + 2 ∧
    3 * j + 1 ≤ 12 * j ^ 2 + 13 * j + 3 ∧
    3 * j + 2 ≤ 12 * j ^ 2 + 19 * j + 7 := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma ah (j : ℕ) :
    48 * (12 * j ^ 2 + 5 * j) + 25 = (24 * j + 5) ^ 2 ∧
    48 * (12 * j ^ 2 + 11 * j + 2) + 25 = (24 * j + 11) ^ 2 ∧
    48 * (12 * j ^ 2 + 13 * j + 3) + 25 = (24 * j + 13) ^ 2 ∧
    48 * (12 * j ^ 2 + 19 * j + 7) + 25 = (24 * j + 19) ^ 2 := by
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma bd (k r : ℕ) :
    coeff k (bb r) =
      let j := r / 3
      if r % 3 = 0 then (if k = 12 * j ^ 2 + 5 * j then (1 : ℚ) else 0)
      else if r % 3 = 1 then
        (if k = 12 * j ^ 2 + 11 * j + 2 then (1 : ℚ) else 0) -
        (if k = 12 * j ^ 2 + 13 * j + 3 then (1 : ℚ) else 0)
      else -(if k = 12 * j ^ 2 + 19 * j + 7 then (1 : ℚ) else 0) := by
  rcases be r with hr | hr | hr
  · obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero hr
    have hd : (3 * j) / 3 = j := by omega
    simp [bb, hd, hr]
  · simp [bb, hr]
  · have hm0 : r % 3 ≠ 0 := by omega
    have hm1 : r % 3 ≠ 1 := by omega
    simp [bb, hm0, hm1]

private lemma bo (k : ℕ) :
    OMA.S_oeis_a268539.P k ↔
      ∃ j : ℕ,
        k = 12 * j ^ 2 + 5 * j ∨
        k = 12 * j ^ 2 + 11 * j + 2 ∨
        k = 12 * j ^ 2 + 13 * j + 3 ∨
        k = 12 * j ^ 2 + 19 * j + 7 := by
  constructor
  · rintro ⟨h, hh⟩
    have h48 : (h % 24) * (h % 24) % 48 = 25 := by
      have hdiv := Nat.div_add_mod h 24
      set q := h / 24
      set r := h % 24
      have hsq : h * h = 48 * (12 * q ^ 2 + q * r) + r * r := by
        rw [← hdiv]
        ring
      have hmod : h * h % 48 = 25 := by
        rw [← hh]
        omega
      rw [hsq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at hmod
      exact hmod
    have hr := cx (Nat.mod_lt h (by omega)) h48
    refine ⟨h / 24, ?_⟩
    have hdiv := Nat.div_add_mod h 24
    set q := h / 24
    set r := h % 24
    rcases hr with hr5 | hr11 | hr13 | hr19
    · left
      have heq : 48 * k + 25 = 48 * (12 * q ^ 2 + 5 * q) + 25 := by
        rw [hh, ← hdiv, hr5]; ring
      omega
    · right; left
      have heq : 48 * k + 25 = 48 * (12 * q ^ 2 + 11 * q + 2) + 25 := by
        rw [hh, ← hdiv, hr11]; ring
      omega
    · right; right; left
      have heq : 48 * k + 25 = 48 * (12 * q ^ 2 + 13 * q + 3) + 25 := by
        rw [hh, ← hdiv, hr13]; ring
      omega
    · right; right; right
      have heq : 48 * k + 25 = 48 * (12 * q ^ 2 + 19 * q + 7) + 25 := by
        rw [hh, ← hdiv, hr19]; ring
      omega
  · rintro ⟨j, hk | hk | hk | hk⟩
    · refine ⟨24 * j + 5, ?_⟩
      rw [hk]
      have hsq := (ah j).1
      linarith [hsq]
    · refine ⟨24 * j + 11, ?_⟩
      rw [hk]
      have hsq := (ah j).2.1
      linarith [hsq]
    · refine ⟨24 * j + 13, ?_⟩
      rw [hk]
      have hsq := (ah j).2.2.1
      linarith [hsq]
    · refine ⟨24 * j + 19, ?_⟩
      rw [hk]
      have hsq := (ah j).2.2.2
      linarith [hsq]

private lemma aw {h₁ h₂ : ℕ} (h : h₁ ^ 2 = h₂ ^ 2) : h₁ = h₂ :=
  Nat.pow_left_injective (by omega) h

private lemma bh {j₁ r₁ j₂ r₂ : ℕ} (hr1 : r₁ < 24) (hr2 : r₂ < 24)
    (h : 24 * j₁ + r₁ = 24 * j₂ + r₂) : j₁ = j₂ ∧ r₁ = r₂ := by
  omega

private lemma an {k r : ℕ} (hne : coeff k (bb r) ≠ 0) :
    ∃ rem ∈ ({5, 11, 13, 19} : Finset ℕ),
      48 * k + 25 = (24 * (r / 3) + rem) ^ 2 ∧
      (r % 3 = 0 ↔ rem = 5) ∧
      (r % 3 = 1 ↔ rem = 11 ∨ rem = 13) ∧
      (r % 3 = 2 ↔ rem = 19) := by
  rw [bd] at hne
  set j := r / 3
  rcases be r with hr | hr | hr
  · simp only [hr, ↓reduceIte] at hne
    have hk : k = 12 * j ^ 2 + 5 * j := by
      by_contra hc; simp [hc] at hne
    refine ⟨5, by decide, ?_, by omega, by omega, by omega⟩
    rw [hk]; exact (ah j).1
  · simp only [hr, ↓reduceIte] at hne
    by_cases h1 : k = 12 * j ^ 2 + 11 * j + 2
    · refine ⟨11, by decide, ?_, by omega, by omega, by omega⟩
      rw [h1]; exact (ah j).2.1
    · have h2 : k = 12 * j ^ 2 + 13 * j + 3 := by
        by_contra hc; simp [h1, hc] at hne
      refine ⟨13, by decide, ?_, by omega, by omega, by omega⟩
      rw [h2]; exact (ah j).2.2.1
  · have hm0 : r % 3 ≠ 0 := by omega
    have hm1 : r % 3 ≠ 1 := by omega
    simp only [hm0, hm1, ↓reduceIte] at hne
    have hk : k = 12 * j ^ 2 + 19 * j + 7 := by
      by_contra hc; simp [hc] at hne
    refine ⟨19, by decide, ?_, by omega, by omega, by omega⟩
    rw [hk]; exact (ah j).2.2.2

private lemma bc {k : ℕ} (hp : OMA.S_oeis_a268539.P k) :
    ∃ r₀ ∈ Finset.range (k + 1),
      coeff k (bb r₀) ≠ 0 ∧ ∀ r, coeff k (bb r) ≠ 0 → r = r₀ := by
  rw [bo] at hp
  rcases hp with ⟨j, hk | hk | hk | hk⟩
  · refine ⟨3 * j, ?_, ?_, ?_⟩
    · rw [Finset.mem_range]; have := (as j).1; omega
    · rw [bd, Nat.mul_div_right _ (by omega : 0 < 3), Nat.mul_mod_right]
      simp [hk]
    · intro r hr
      rcases an hr with ⟨rem, hmem, hsq, hm0, _, _⟩
      have hrem24 : rem < 24 := by fin_cases hmem <;> omega
      have hsq2 : (24 * j + 5) ^ 2 = (24 * (r / 3) + rem) ^ 2 := by
        rw [← (ah j).1, ← hk, hsq]
      obtain ⟨hj, hrem⟩ := bh (by omega) hrem24 (aw hsq2)
      have hmod : r % 3 = 0 := hm0.mpr hrem.symm
      omega
  · refine ⟨3 * j + 1, ?_, ?_, ?_⟩
    · rw [Finset.mem_range]; have := (as j).2.1; omega
    · rw [bd, show (3 * j + 1) / 3 = j by omega, show (3 * j + 1) % 3 = 1 by omega]
      dsimp only
      rw [if_neg (by omega : ¬(1 = 0)), if_pos rfl, if_pos hk,
        if_neg (by omega : k ≠ 12 * j ^ 2 + 13 * j + 3)]
      norm_num
    · intro r hr
      rcases an hr with ⟨rem, hmem, hsq, _, hm1, _⟩
      have hrem24 : rem < 24 := by fin_cases hmem <;> omega
      have hsq2 : (24 * j + 11) ^ 2 = (24 * (r / 3) + rem) ^ 2 := by
        rw [← (ah j).2.1, ← hk, hsq]
      obtain ⟨hj, hrem⟩ := bh (by omega) hrem24 (aw hsq2)
      have hmod : r % 3 = 1 := hm1.mpr (Or.inl hrem.symm)
      omega
  · refine ⟨3 * j + 1, ?_, ?_, ?_⟩
    · rw [Finset.mem_range]; have := (as j).2.2.1; omega
    · rw [bd, show (3 * j + 1) / 3 = j by omega, show (3 * j + 1) % 3 = 1 by omega]
      dsimp only
      rw [if_neg (by omega : ¬(1 = 0)), if_pos rfl,
        if_neg (by omega : k ≠ 12 * j ^ 2 + 11 * j + 2), if_pos hk]
      norm_num
    · intro r hr
      rcases an hr with ⟨rem, hmem, hsq, _, hm1, _⟩
      have hrem24 : rem < 24 := by fin_cases hmem <;> omega
      have hsq2 : (24 * j + 13) ^ 2 = (24 * (r / 3) + rem) ^ 2 := by
        rw [← (ah j).2.2.1, ← hk, hsq]
      obtain ⟨hj, hrem⟩ := bh (by omega) hrem24 (aw hsq2)
      have hmod : r % 3 = 1 := hm1.mpr (Or.inr hrem.symm)
      omega
  · refine ⟨3 * j + 2, ?_, ?_, ?_⟩
    · rw [Finset.mem_range]; have := (as j).2.2.2; omega
    · rw [bd, show (3 * j + 2) / 3 = j by omega, show (3 * j + 2) % 3 = 2 by omega]
      simp [hk]
    · intro r hr
      rcases an hr with ⟨rem, hmem, hsq, _, _, hm2⟩
      have hrem24 : rem < 24 := by fin_cases hmem <;> omega
      have hsq2 : (24 * j + 19) ^ 2 = (24 * (r / 3) + rem) ^ 2 := by
        rw [← (ah j).2.2.2, ← hk, hsq]
      obtain ⟨hj, hrem⟩ := bh (by omega) hrem24 (aw hsq2)
      have hmod : r % 3 = 2 := hm2.mpr hrem.symm
      omega

end ArithmeticCharacterization

end OMA.S_oeis_a268539_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a268539.main := by
  intro k
  open OMA.S_oeis_a268539_Proof in
  have hck : OMA.S_oeis_a268539.c k =
      ∑ r ∈ Finset.range (k + 1), PowerSeries.coeff k (bb r) := by
    rw [OMA.S_oeis_a268539.c, ch (cp k), map_sum]
  rw [hck]
  constructor
  · intro hne
    by_contra hnp
    apply hne
    refine Finset.sum_eq_zero fun r _ => ?_
    by_contra hcr
    rcases an hcr with ⟨rem, hmem, hsq, _⟩
    apply hnp
    exact ⟨24 * (r / 3) + rem, by rw [hsq, sq]⟩
  · intro hp
    rcases bc hp with ⟨r₀, hmem, hne, huniq⟩
    rw [Finset.sum_eq_single r₀ (fun r _ hr => by by_contra hcr; exact hr (huniq r hcr))
      (fun h => absurd hmem h)]
    exact hne


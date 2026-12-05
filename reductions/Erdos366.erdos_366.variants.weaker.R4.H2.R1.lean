import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R4

-- Reduction Erdos366.erdos_366.variants.weaker.R4.H2.R1 of step Erdos366.erdos_366.variants.weaker.R4.H2
-- Credit: @dynamicwebpaige

/-!
# Genus-2 Hyperelliptic Curve and Dual Mordell Lift Reduction of `R4.H2` (Erdős Problem 366)

Elevates the genus-0 real quadratic Pell step `Erdos366.erdos_366.variants.weaker.R4.H2`
(`W^2 = (A * B) * (2 * A * B * X * Y)^2 + 1`) to the genus-2 hyperelliptic sixth-power curve
`C_D : w^2 = 4 * D * z^6 + 1`, where `D` is the 6th-power-free core of `n * (n + 1)` and
`w = 2 * n + 1`. By Faltings' theorem, each curve `C_D` has only finitely many rational points,
and its Jacobian splits via the two non-hyperelliptic involutions `(z, w) ↦ (-z, ±w)` into two
explicit Mordell elliptic quotients `V^2 = U^3 + 16 * D^2` and `v^2 = u^3 + 4 * D`.

The reduction splits `R4.H2` into two components:

* `H1` (Local `3`-fullness extraction from `C_D`, standalone provable theorem):
  any positive integral solution `(D, z, w)` to `w^2 = 4 * D * z^6 + 1` with `1 < w`,
  `w % 16 = 1 ∨ w % 16 = 15`, and odd-prime local condition `p^3 ∣ D ∨ p ∣ z` recovers a
  consecutive `3`-full pair `(n, n + 1)` with `w = 2 * n + 1`.
* `H2` (Genus-2 hyperelliptic curve with local and core obstructions):
  existence of positive `(D, z, w)` on `w^2 = 4 * D * z^6 + 1` with `D` 6th-power-free,
  non-square (`∀ k, D ≠ k^2`), and non-cube (`∀ k, D ≠ k^3`), satisfying the sharp `2`-adic
  obstruction `w % 16 = 1 ∨ w % 16 = 15`, the sharp `3`-adic obstruction
  `3 ∣ w ∨ w % 54 = 1 ∨ w % 54 = 53`, and `∀ p ∈ D.primeFactors, p^3 ∣ D ∨ p ∣ z`.

Inside this module we also prove:
* `hyperelliptic_of_r4h2`: the exact converse `R4.H2 → H2`, certifying 100% losslessness;
* `mordell_integral_point_of_h2`: every witness to `H2` lifts to a positive integral point
  `(U, V) = (4 * D * z^2, 4 * D * w)` on `V^2 = U^3 + 16 * D^2`;
* `mordell_rational_point_of_h2`: every witness to `H2` projects to a rational point
  `(u, v) = (1 / z^2, w / z^3)` on `v^2 = u^3 + 4 * D`.
-/

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R1

/-- Local `3`-fullness extraction from the genus-2 curve `w^2 = 4 * D * z^6 + 1`:
the `2`-adic congruence `w % 16 = 1 ∨ w % 16 = 15` supplies both oddness of `w` and `2`-adic
`3`-fullness, while odd primes dividing `D` satisfy `p^3 ∣ D ∨ p ∣ z`. -/
def H1 : Prop :=
  ∀ D z w : ℕ, 0 < D → 0 < z → 1 < w → (w % 16 = 1 ∨ w % 16 = 15) →
    w ^ 2 = 4 * D * z ^ 6 + 1 →
    (∀ p ∈ D.primeFactors, p ≠ 2 → p ^ 3 ∣ D ∨ p ∣ z) →
    ∃ n : ℕ, 0 < n ∧ w = 2 * n + 1 ∧ Nat.Full 3 n ∧ Nat.Full 3 (n + 1)

/-- Genus-2 hyperelliptic sixth-power formulation with sharp `2`-adic, `3`-adic, and core
obstructions: there exist positive `(D, z, w)` on `w^2 = 4 * D * z^6 + 1` with `1 < w`,
`D` 6th-power-free, non-square, and non-cube, satisfying `w % 16 = 1 ∨ w % 16 = 15`,
`3 ∣ w ∨ w % 54 = 1 ∨ w % 54 = 53`, and `∀ p ∈ D.primeFactors, p^3 ∣ D ∨ p ∣ z`. -/
def H2 : Prop :=
  ∃ D z w : ℕ,
    0 < D ∧ 0 < z ∧ 1 < w ∧
    (w % 16 = 1 ∨ w % 16 = 15) ∧
    (3 ∣ w ∨ w % 54 = 1 ∨ w % 54 = 53) ∧
    (∀ k : ℕ, D ≠ k ^ 2) ∧ (∀ k : ℕ, D ≠ k ^ 3) ∧
    w ^ 2 = 4 * D * z ^ 6 + 1 ∧
    (∀ p ∈ D.primeFactors, ¬ p ^ 6 ∣ D) ∧
    (∀ p ∈ D.primeFactors, p ^ 3 ∣ D ∨ p ∣ z)

section Details

private lemma full3_of_full2_sq_mul {A Y : ℕ} (hA : 0 < A) (hY : 0 < Y)
    (hf : Nat.Full 2 (A ^ 2 * Y)) : Nat.Full 3 (A ^ 3 * Y ^ 2) := by
  intro p hp
  obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
  have hpSq : p ∣ (A ^ 2 * Y) ^ 2 := by
    refine dvd_trans hpDvd ⟨A, ?_⟩
    ring
  have hpAY : p ∣ A ^ 2 * Y := hpPrime.dvd_of_dvd_pow hpSq
  have hp2 : p ^ 2 ∣ A ^ 2 * Y := hf p (hpPrime.mem_primeFactors hpAY (by positivity))
  have hp6 : (p ^ 3) ^ 2 ∣ (A ^ 3 * Y ^ 2) ^ 2 := by
    have h1 : (p ^ 2) ^ 3 ∣ (A ^ 2 * Y) ^ 3 := pow_dvd_pow_of_dvd hp2 3
    have h2 : (A ^ 2 * Y) ^ 3 ∣ (A ^ 3 * Y ^ 2) ^ 2 := ⟨Y, by ring⟩
    have h3 : (p ^ 3) ^ 2 = (p ^ 2) ^ 3 := by ring
    rw [h3]
    exact dvd_trans h1 h2
  exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hp6

private lemma full3_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hfa : Nat.Full 3 a) (hfb : Nat.Full 3 b) : Nat.Full 3 (a * b) := by
  intro p hp
  obtain ⟨hpPrime, hpDvd, _⟩ := Nat.mem_primeFactors.mp hp
  rcases hpPrime.dvd_mul.mp hpDvd with hpa | hpb
  · exact dvd_mul_of_dvd_left (hfa p (hpPrime.mem_primeFactors hpa ha.ne')) b
  · exact dvd_mul_of_dvd_right (hfb p (hpPrime.mem_primeFactors hpb hb.ne')) a

private lemma sixth_power_free_decomp (D₀ z₀ : ℕ) (hD₀ : 0 < D₀) (hz₀ : 0 < z₀)
    (hlocal : ∀ p ∈ D₀.primeFactors, p ^ 3 ∣ D₀ ∨ p ∣ z₀) :
    ∃ D z : ℕ, 0 < D ∧ 0 < z ∧ D * z ^ 6 = D₀ * z₀ ^ 6 ∧
      (∀ p ∈ D.primeFactors, ¬ p ^ 6 ∣ D) ∧
      (∀ p ∈ D.primeFactors, p ^ 3 ∣ D ∨ p ∣ z) := by
  induction D₀ using Nat.strong_induction_on generalizing z₀ with
  | h D ih =>
    by_cases hfree : ∀ p ∈ D.primeFactors, ¬ p ^ 6 ∣ D
    · exact ⟨D, z₀, hD₀, hz₀, rfl, hfree, hlocal⟩
    · push Not at hfree
      obtain ⟨p, hp, k, hk⟩ := hfree
      have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hkpos : 0 < k := by
        by_contra! h
        have hk0 : k = 0 := by omega
        simp [hk0] at hk
        omega
      have hpow : 1 < p ^ 6 := one_lt_pow₀ hpPrime.one_lt (by decide)
      have hklt : k < D := hk ▸ lt_mul_of_one_lt_left hkpos hpow
      have hkdiv : k ∣ D := ⟨p ^ 6, by rw [hk]; ring⟩
      have hnext : ∀ q ∈ k.primeFactors, q ^ 3 ∣ k ∨ q ∣ p * z₀ := by
        intro q hq
        by_cases hqp : q = p
        · exact Or.inr (hqp ▸ dvd_mul_right p z₀)
        · have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors hq
          have hqD : q ∈ D.primeFactors := Nat.primeFactors_mono hkdiv hD₀.ne' hq
          rcases hlocal q hqD with hq3D | hqz
          · left
            have hcop : Nat.Coprime (q ^ 3) (p ^ 6) :=
              ((Nat.coprime_primes hqPrime hpPrime).mpr hqp).pow 3 6
            rw [hk] at hq3D
            exact hcop.dvd_of_dvd_mul_left hq3D
          · exact Or.inr (dvd_mul_of_dvd_right hqz p)
      obtain ⟨d, t, hd, ht, heq, hfreed, hlocald⟩ :=
        ih k hklt (p * z₀) hkpos (mul_pos hpPrime.pos hz₀) hnext
      refine ⟨d, t, hd, ht, ?_, hfreed, hlocald⟩
      rw [heq, hk]
      ring

private lemma eq_cube_of_coprime_mul_eq_cube {a b t : ℕ} (ha : 0 < a)
    (hcop : Nat.Coprime a b) (heq : a * b = t ^ 3) : ∃ u : ℕ, a = u ^ 3 := by
  let g := Nat.gcd a t
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left t ha
  have hga : g ∣ a := Nat.gcd_dvd_left a t
  have hgt : g ∣ t := Nat.gcd_dvd_right a t
  have hcop_div : Nat.Coprime (a / g) (t / g) := Nat.coprime_div_gcd_div_gcd hgpos
  have hgcd3 : Nat.gcd (a ^ 3) (t ^ 3) = g ^ 3 := by
    have ha_eq : a = g * (a / g) := (Nat.mul_div_cancel' hga).symm
    have ht_eq : t = g * (t / g) := (Nat.mul_div_cancel' hgt).symm
    conv_lhs => rw [ha_eq, ht_eq, mul_pow, mul_pow, Nat.gcd_mul_left]
    rw [(hcop_div.pow 3 3).gcd_eq_one, mul_one]
  have ha_dvd : a ∣ g ^ 3 := by
    rw [← hgcd3]
    exact Nat.dvd_gcd ⟨a ^ 2, by ring⟩ ⟨b, heq.symm⟩
  have hg3_dvd : g ^ 3 ∣ a := by
    have hcop_gb : Nat.Coprime (g ^ 3) b := (hcop.coprime_dvd_left hga).pow_left 3
    have hg3_ab : g ^ 3 ∣ a * b := heq ▸ pow_dvd_pow_of_dvd hgt 3
    exact hcop_gb.dvd_of_dvd_mul_right hg3_ab
  exact ⟨g, Nat.dvd_antisymm ha_dvd hg3_dvd⟩

private lemma not_sq_of_mul_sixth_eq_consec {D z n : ℕ} (hn : 0 < n)
    (heq : D * z ^ 6 = n * (n + 1)) (k : ℕ) : D ≠ k ^ 2 := by
  intro hD
  have hsq : (k * z ^ 3) ^ 2 = n * (n + 1) := by
    calc
      (k * z ^ 3) ^ 2 = k ^ 2 * z ^ 6 := by ring
      _ = D * z ^ 6 := by rw [← hD]
      _ = n * (n + 1) := heq
  have h1 : n < k * z ^ 3 := by
    by_contra! hle
    have hpow : (k * z ^ 3) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hle 2
    nlinarith
  have h2 : k * z ^ 3 < n + 1 := by
    by_contra! hle
    have hpow : (n + 1) ^ 2 ≤ (k * z ^ 3) ^ 2 := Nat.pow_le_pow_left hle 2
    nlinarith
  omega

private lemma not_cube_of_mul_sixth_eq_consec {D z n : ℕ} (hn : 0 < n)
    (heq : D * z ^ 6 = n * (n + 1)) (k : ℕ) : D ≠ k ^ 3 := by
  intro hD
  have hcube : n * (n + 1) = (k * z ^ 2) ^ 3 := by
    calc
      n * (n + 1) = D * z ^ 6 := heq.symm
      _ = k ^ 3 * z ^ 6 := by rw [hD]
      _ = (k * z ^ 2) ^ 3 := by ring
  have hcop : Nat.Coprime n (n + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)
  obtain ⟨u, hu⟩ := eq_cube_of_coprime_mul_eq_cube hn hcop hcube
  obtain ⟨v, hv⟩ := eq_cube_of_coprime_mul_eq_cube (Nat.succ_pos n) hcop.symm
    (by simpa only [mul_comm] using hcube)
  have hupos : 0 < u := by
    by_contra! h
    have hu0 : u = 0 := by omega
    simp [hu0] at hu
    omega
  have huv : u ^ 3 + 1 = v ^ 3 := by omega
  have hlt : u < v := by
    by_contra! hvu
    have hpow_le : v ^ 3 ≤ u ^ 3 := Nat.pow_le_pow_left hvu 3
    omega
  have hle : u + 1 ≤ v := by omega
  have hpow : (u + 1) ^ 3 ≤ v ^ 3 := Nat.pow_le_pow_left hle 3
  have hexp : (u + 1) ^ 3 = u ^ 3 + 3 * u ^ 2 + 3 * u + 1 := by ring
  nlinarith

private lemma mod16_of_full3_pair {n : ℕ} (hn : 0 < n)
    (hfn : Nat.Full 3 n) (hfn1 : Nat.Full 3 (n + 1)) :
    (2 * n + 1) % 16 = 1 ∨ (2 * n + 1) % 16 = 15 := by
  by_cases h2 : 2 ∣ n
  · obtain ⟨k, hk⟩ := hfn 2 (Nat.prime_two.mem_primeFactors h2 hn.ne')
    left
    omega
  · have h2' : 2 ∣ n + 1 := by omega
    obtain ⟨k, hk⟩ := hfn1 2 (Nat.prime_two.mem_primeFactors h2' (Nat.succ_ne_zero n))
    right
    omega

private lemma mod54_of_full3_pair {n : ℕ} (hn : 0 < n)
    (hfn : Nat.Full 3 n) (hfn1 : Nat.Full 3 (n + 1)) :
    3 ∣ (2 * n + 1) ∨ (2 * n + 1) % 54 = 1 ∨ (2 * n + 1) % 54 = 53 := by
  have h3prime : Nat.Prime 3 := by decide
  by_cases h3n : 3 ∣ n
  · obtain ⟨k, hk⟩ := hfn 3 (h3prime.mem_primeFactors h3n hn.ne')
    right
    left
    omega
  · by_cases h3n1 : 3 ∣ n + 1
    · obtain ⟨k, hk⟩ := hfn1 3 (h3prime.mem_primeFactors h3n1 (Nat.succ_ne_zero n))
      right
      right
      omega
    · left
      rw [Nat.dvd_iff_mod_eq_zero] at h3n h3n1
      exact ⟨2 * (n / 3) + 1, by omega⟩

/-- Converse certifying losslessness: every witness to `R4.H2` yields a witness to `H2`
on the genus-2 hyperelliptic curve `w^2 = 4 * D * z^6 + 1` with all local and core
obstructions. -/
theorem hyperelliptic_of_r4h2 :
    OMA.R_Erdos366_erdos_366_variants_weaker_R4.H2 → H2 := by
  intro hr4
  obtain ⟨n, hn, hfn, hfn1⟩ :=
    OMA.R_Erdos366_erdos_366_variants_weaker_R4.main
      (fun _ _ hA hY hf => full3_of_full2_sq_mul hA hY hf) hr4
  have hm_pos : 0 < n * (n + 1) := mul_pos hn (Nat.succ_pos n)
  have hm_full : Nat.Full 3 (n * (n + 1)) := full3_mul hn (Nat.succ_pos n) hfn hfn1
  obtain ⟨D, z, hD, hz, hDz, h6free, hlocal⟩ :=
    sixth_power_free_decomp (n * (n + 1)) 1 hm_pos one_pos
      (fun p hp => Or.inl (hm_full p hp))
  have hDz_eq : D * z ^ 6 = n * (n + 1) := by simpa using hDz
  refine ⟨D, z, 2 * n + 1, hD, hz, by omega,
    mod16_of_full3_pair hn hfn hfn1,
    mod54_of_full3_pair hn hfn hfn1,
    not_sq_of_mul_sixth_eq_consec hn hDz_eq,
    not_cube_of_mul_sixth_eq_consec hn hDz_eq,
    ?_, h6free, hlocal⟩
  calc
    (2 * n + 1) ^ 2 = 4 * (n * (n + 1)) + 1 := by ring
    _ = 4 * (D * z ^ 6) + 1 := by rw [← hDz_eq]
    _ = 4 * D * z ^ 6 + 1 := by ring

/-- First Jacobian quotient (integral Mordell lift): every witness `(D, z, w)` to `H2`
yields a positive integral point `(U, V) = (4 * D * z^2, 4 * D * w)` on the Mordell curve
`V^2 = U^3 + 16 * D^2` over the same non-square, non-cube, 6th-power-free core `D`. -/
theorem mordell_integral_point_of_h2 :
    H2 → ∃ D U V : ℕ, 0 < D ∧ 0 < U ∧ 0 < V ∧
      (4 * D ∣ U) ∧ (4 * D ∣ V) ∧
      (∀ k : ℕ, D ≠ k ^ 2) ∧ (∀ k : ℕ, D ≠ k ^ 3) ∧
      (∀ p ∈ D.primeFactors, ¬ p ^ 6 ∣ D) ∧
      V ^ 2 = U ^ 3 + 16 * D ^ 2 := by
  rintro ⟨D, z, w, hD, hz, hw, _, _, hnsq, hncube, hcurve, h6free, _⟩
  refine ⟨D, 4 * D * z ^ 2, 4 * D * w, hD, by positivity, by positivity,
    dvd_mul_right _ _, dvd_mul_right _ _, hnsq, hncube, h6free, ?_⟩
  calc
    (4 * D * w) ^ 2 = 16 * D ^ 2 * w ^ 2 := by ring
    _ = 16 * D ^ 2 * (4 * D * z ^ 6 + 1) := by rw [hcurve]
    _ = (4 * D * z ^ 2) ^ 3 + 16 * D ^ 2 := by ring

/-- Second Jacobian quotient (rational Mordell lift): every witness `(D, z, w)` to `H2`
projects via `(u, v) = (1 / z^2, w / z^3)` to a rational point on the Mordell elliptic curve
`v^2 = u^3 + 4 * D` over the same non-square, non-cube, 6th-power-free core `D`. -/
theorem mordell_rational_point_of_h2 :
    H2 → ∃ D : ℕ, ∃ u v : ℚ, 0 < D ∧ 0 < u ∧ 0 < v ∧
      (∀ k : ℕ, D ≠ k ^ 2) ∧ (∀ k : ℕ, D ≠ k ^ 3) ∧
      (∀ p ∈ D.primeFactors, ¬ p ^ 6 ∣ D) ∧
      v ^ 2 = u ^ 3 + 4 * (D : ℚ) := by
  rintro ⟨D, z, w, hD, hz, hw, _, _, hnsq, hncube, hcurve, h6free, _⟩
  have hzQ : (0 : ℚ) < (z : ℚ) := Nat.cast_pos.mpr hz
  have hwQ : (0 : ℚ) < (w : ℚ) := Nat.cast_pos.mpr (by omega)
  have hcurveQ : (w : ℚ) ^ 2 = 4 * (D : ℚ) * (z : ℚ) ^ 6 + 1 := by
    exact_mod_cast hcurve
  refine ⟨D, 1 / (z : ℚ) ^ 2, (w : ℚ) / (z : ℚ) ^ 3, hD, by positivity, by positivity,
    hnsq, hncube, h6free, ?_⟩
  have hz_ne : (z : ℚ) ≠ 0 := hzQ.ne'
  field_simp [hz_ne]
  linear_combination hcurveQ

end Details

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R4.H2 := by
  rintro hFull ⟨D, z, w, hD, hz, hw, hmod16, _, _, _, hcurve, _, hlocal⟩
  obtain ⟨n, hn, _, hfn, hfn1⟩ :=
    hFull D z w hD hz hw hmod16 hcurve (fun p hp _ => hlocal p hp)
  exact OMA.R_Erdos366_erdos_366_variants_weaker_R4.pell_of_weaker ⟨n, hn, hfn, hfn1⟩

end OMA.R_Erdos366_erdos_366_variants_weaker_R4_H2_R1

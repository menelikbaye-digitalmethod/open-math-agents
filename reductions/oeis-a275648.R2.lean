import OMAStatements.S_oeis_a275648
import Mathlib

-- Reduction oeis-a275648.R2. Credit: @minimumnz
-- Legendre proof reused from proofs/OeisA280831.conjecture.R1.H1.lean.

open MeasureTheory







namespace OMA280831H1


/-- Reduction of the three-square theorem to squarefree numbers. -/
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → (fun k : ℕ => ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) m) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → (fun k : ℕ => ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) k := by
  intro k hk
  obtain ⟨m, s, hsm, hm⟩ := Nat.sq_mul_squarefree k
  have hs : s % 2 = 1 := by
    by_contra hs
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have : k = 4 * (t ^ 2 * m) := by rw [← hsm]; ring
    omega
  have hs8 : s ^ 2 % 8 = 1 := by
    have h8 : s % 8 = 1 ∨ s % 8 = 3 ∨ s % 8 = 5 ∨ s % 8 = 7 := by omega
    rcases h8 with h | h | h | h <;> simp [Nat.pow_mod, h]
  have hmk : m % 8 = k % 8 := by
    rw [← hsm, Nat.mul_mod, hs8]; simp
  obtain ⟨x, y, z, hxyz⟩ := T m hm (by omega)
  exact ⟨s * x, s * y, s * z, by rw [← hsm, ← hxyz]; ring⟩



lemma dvd_of_dvd_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) (e y : ℤ)
    (h : (p : ℤ) ∣ e ^ 2 + m * y ^ 2) : (p : ℤ) ∣ e ∧ (p : ℤ) ∣ y := by
  have hm' : (m : ZMod p) = (R : ZMod p) ^ 2 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (m - R ^ 2) p).mpr hmR
    push_cast at h0
    linear_combination h0
  have hR : (R : ZMod p) ≠ 0 := by
    intro hR
    apply hpm
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hm', hR]
    simp
  have h' : (e : ZMod p) ^ 2 + (R : ZMod p) ^ 2 * (y : ZMod p) ^ 2 = 0 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (e ^ 2 + m * y ^ 2) p).mpr h
    push_cast at h0
    rw [hm'] at h0
    exact h0
  have hy : (y : ZMod p) = 0 := by
    by_contra hy
    have hRy : (R : ZMod p) * (y : ZMod p) ≠ 0 := mul_ne_zero hR hy
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(e : ZMod p) * ((R : ZMod p) * (y : ZMod p))⁻¹, ?_⟩
      field_simp
      linear_combination -h'
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp
  have he : (e : ZMod p) = 0 := by
    rw [hy] at h'
    simpa using h'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he,
    (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩

lemma even_padicValNat_sq_add (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (m R : ℤ)
    (hmR : (p : ℤ) ∣ m - R ^ 2) (hpm : ¬ (p : ℤ) ∣ m) :
    ∀ (N : ℕ) (e y : ℤ), (N : ℤ) = e ^ 2 + m * y ^ 2 → Even (padicValNat p N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro e y hN
    by_cases hN0 : N = 0
    · subst hN0; simp
    by_cases hpN : p ∣ N
    · have hpN' : (p : ℤ) ∣ e ^ 2 + m * y ^ 2 := by rw [← hN]; exact_mod_cast hpN
      obtain ⟨⟨e', rfl⟩, ⟨y', rfl⟩⟩ := dvd_of_dvd_sq_add p hp m R hmR hpm e y hpN'
      have hpp : p.Prime := Fact.out
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
      have hdvd : (p ^ 2 : ℕ) ∣ N := by
        have : ((p ^ 2 : ℕ) : ℤ) ∣ (N : ℤ) :=
          ⟨e' ^ 2 + m * y' ^ 2, by rw [hN]; push_cast; ring⟩
        exact_mod_cast this
      obtain ⟨N', rfl⟩ := hdvd
      have hN'0 : N' ≠ 0 := by rintro rfl; simp at hN0
      have hN' : (N' : ℤ) = e' ^ 2 + m * y' ^ 2 := by
        have h2 : (p : ℤ) ^ 2 * (N' : ℤ) = (p : ℤ) ^ 2 * (e' ^ 2 + m * y' ^ 2) := by
          have := hN; push_cast at this; linear_combination this
        exact mul_left_cancel₀ (pow_ne_zero 2 hp0) h2
      have hlt : N' < p ^ 2 * N' := by
        have h1 : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hpp.one_lt
        nlinarith [Nat.pos_of_ne_zero hN'0]
      have hev := ih N' hlt e' y' hN'
      rw [padicValNat.mul (pow_ne_zero 2 hpp.ne_zero) hN'0, padicValNat.prime_pow]
      exact Even.add even_two hev
    · rw [padicValNat.eq_zero_of_not_dvd hpN]; exact Even.zero

lemma form_is_two_squares (m Q : ℕ) (hQ0 : 0 < Q) (hm : Squarefree m) (hQm : m ∣ Q + 1)
    (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) (G : ℕ) (R e y : ℤ)
    (h1 : (m : ℤ) = R ^ 2 + G) (h2 : (Q : ℤ) * G = e ^ 2 + m * y ^ 2) (h3 : (m : ℤ) ∣ R - e) :
    ∃ u w : ℕ, G = u ^ 2 + w ^ 2 := by
  rw [Nat.eq_sq_add_sq_iff]
  intro p hp hp4
  obtain ⟨hpp, hpG, hG0⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hpG' : (p : ℤ) ∣ (G : ℤ) := by exact_mod_cast hpG
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
  have hp0 : (p : ℤ) ≠ 0 := hprime.ne_zero
  have hpm : ¬ (p : ℤ) ∣ m := by
    intro hpm
    have hpR : (p : ℤ) ∣ R := by
      have hR2 : (p : ℤ) ∣ R ^ 2 := by
        have : R ^ 2 = m - G := by linear_combination -h1
        rw [this]; exact dvd_sub hpm hpG'
      exact hprime.dvd_of_dvd_pow hR2
    have hpe : (p : ℤ) ∣ e := by
      have hRe : (p : ℤ) ∣ R - e := dvd_trans hpm h3
      have h := dvd_sub hpR hRe
      simpa using h
    obtain ⟨R', rfl⟩ := hpR
    obtain ⟨e', rfl⟩ := hpe
    obtain ⟨G', hG'⟩ := hpG'
    obtain ⟨m', hm'⟩ := hpm
    have e1 : m' = p * R' ^ 2 + G' := by
      apply mul_left_cancel₀ hp0
      rw [← hm', h1, hG']; ring
    have e2 : G' * (Q - y ^ 2) = p * (e' ^ 2 + R' ^ 2 * y ^ 2) := by
      apply mul_left_cancel₀ hp0
      have h2' := h2
      rw [hG', hm', e1] at h2'
      linear_combination h2'
    have hdvd : (p : ℤ) ∣ G' * (Q - y ^ 2) := ⟨_, e2⟩
    rcases hprime.dvd_or_dvd hdvd with hG'p | hQy
    · have hm'p : (p : ℤ) ∣ m' := by rw [e1]; exact dvd_add (dvd_mul_right _ _) hG'p
      obtain ⟨m'', rfl⟩ := hm'p
      have hsq : p * p ∣ m := by
        have : ((p * p : ℕ) : ℤ) ∣ (m : ℤ) := ⟨m'', by rw [hm']; push_cast; ring⟩
        exact_mod_cast this
      have hu := hm p hsq
      rw [Nat.isUnit_iff] at hu
      exact hpp.one_lt.ne' hu
    · have hQ1 : (p : ℤ) ∣ (Q : ℤ) + 1 := by
        have hmQ : (m : ℤ) ∣ ((Q + 1 : ℕ) : ℤ) := by exact_mod_cast hQm
        have hpm' : (p : ℤ) ∣ (m : ℤ) := ⟨m', hm'⟩
        have := dvd_trans hpm' hmQ
        simpa using this
      have hy1 : (p : ℤ) ∣ y ^ 2 + 1 := by
        have h := dvd_sub hQ1 hQy
        have e : (Q : ℤ) + 1 - (Q - y ^ 2) = y ^ 2 + 1 := by ring
        rwa [e] at h
      have hz : ((y : ZMod p)) ^ 2 + 1 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (y ^ 2 + 1) p).mpr hy1
        push_cast at h; exact h
      have hsq : IsSquare (-1 : ZMod p) := ⟨(y : ZMod p), by linear_combination -hz⟩
      exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) hp4
  have hmR : (p : ℤ) ∣ m - R ^ 2 := by
    have : (m : ℤ) - R ^ 2 = G := by linear_combination h1
    rw [this]; exact hpG'
  have hev := even_padicValNat_sq_add p hp4 m R hmR hpm (Q * G) e y (by push_cast; exact h2)
  rw [padicValNat.mul hQ0.ne' hG0, padicValNat.eq_zero_of_not_dvd (hQ p hpp hp4), zero_add] at hev
  exact hev



lemma mink (m Q : ℕ) (b : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) :
    ∃ x y z : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
      (Q : ℤ) * (Q * x + b * y + m * z) ^ 2 + (Q * x + b * y) ^ 2 + m * y ^ 2 < 2 * m * Q := by
  classical
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm0
  obtain ⟨a, ha0, ha2⟩ : ∃ a : ℝ, 0 < a ∧ a ^ 2 = Q :=
    ⟨Real.sqrt Q, Real.sqrt_pos.mpr hQr, Real.sq_sqrt hQr.le⟩
  obtain ⟨c, hc0, hc2⟩ : ∃ c : ℝ, 0 < c ∧ c ^ 2 = m :=
    ⟨Real.sqrt m, Real.sqrt_pos.mpr hmr, Real.sq_sqrt hmr.le⟩
  obtain ⟨r, hr0, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 2 * m * Q :=
    ⟨Real.sqrt (2 * m * Q), Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a * Q, a * b, a * m; Q, b, 0; 0, c, 0]
  have hdet : M.det = a * c * m * Q := by
    simp [M, Matrix.det_fin_three]
    ring
  let f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := Matrix.toLin' M
  have hfdet : LinearMap.det f = a * c * m * Q := by
    rw [LinearMap.det_toLin', hdet]
  have hdpos : 0 < a * c * m * Q := by positivity
  let g : (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap
  let B : Set (Fin 3 → ℝ) := g ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r)
  let s : Set (Fin 3 → ℝ) := f ⁻¹' B
  have hBvol : volume B = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
    have h1 := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := r)).nullMeasurableSet
    rw [EuclideanSpace.volume_ball_fin_three] at h1
    exact h1
  have hsvol : volume s =
      ENNReal.ofReal |(a * c * m * Q)⁻¹| * (ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)) := by
    have h1 := Measure.addHaar_preimage_linearMap (volume : Measure (Fin 3 → ℝ)) (f := f)
      (by rw [hfdet]; exact hdpos.ne') B
    rw [hfdet, hBvol] at h1
    exact h1
  have fund := ZSpan.isAddFundamentalDomain' (Pi.basisFun ℝ (Fin 3)) (volume : Measure (Fin 3 → ℝ))
  have hF : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) = 1 := by
    rw [ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
    simp
  have h_symm : ∀ v ∈ s, -v ∈ s := by
    intro v hv
    simp only [s, B, Set.mem_preimage, mem_ball_zero_iff, map_neg, norm_neg] at hv ⊢
    exact hv
  have h_conv : Convex ℝ s :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage g).linear_preimage f
  have hvol : volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3))) *
      2 ^ Module.finrank ℝ (Fin 3 → ℝ) < volume s := by
    rw [hF, hsvol, Module.finrank_fin_fun, one_mul, ← ENNReal.ofReal_pow hr0.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have h8 : (2 : ENNReal) ^ 3 = ENNReal.ofReal 8 := by norm_num
    rw [h8, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    rw [abs_of_pos (by positivity)]
    have hac : (a * c) ^ 2 = m * Q := by rw [mul_pow, ha2, hc2]; ring
    have hr3 : r ^ 3 = 2 * (a * c) ^ 2 * r := by
      have : r ^ 3 = r ^ 2 * r := by ring
      rw [this, hr2, hac]; ring
    have hrac : 14 / 10 * (a * c) < r := by
      have h0 : 0 < a * c := by positivity
      by_contra hcon
      have hcon' := not_lt.mp hcon
      have h1 : r ^ 2 ≤ (14 / 10 * (a * c)) ^ 2 := by gcongr
      have h2 : (14 / 10 * (a * c)) ^ 2 = 196 / 100 * ((m : ℝ) * Q) := by
        rw [mul_pow, hac]; norm_num
      have hmQ : 0 < (m : ℝ) * Q := by positivity
      rw [hr2, h2] at h1
      nlinarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hden : a * c * m * Q = (a * c) ^ 3 := by
      have : a * c * m * Q = (a * c) * (m * Q) := by ring
      rw [this, ← hac]; ring
    rw [hden, hr3]
    have h0 : 0 < a * c := by positivity
    rw [show ((a * c) ^ 3)⁻¹ * (2 * (a * c) ^ 2 * r * (Real.pi * 4 / 3)) =
      (8 * (r * Real.pi)) / (3 * (a * c)) by field_simp; ring]
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hcount : Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 3))))
    infer_instance
  obtain ⟨x, hx0, hxs⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund h_symm h_conv hvol
  have hxmem := x.2
  have hint := ((Pi.basisFun ℝ (Fin 3)).mem_span_iff_repr_mem ℤ (x : Fin 3 → ℝ)).mp hxmem
  obtain ⟨n0, hn0⟩ := hint 0
  obtain ⟨n1, hn1⟩ := hint 1
  obtain ⟨n2, hn2⟩ := hint 2
  rw [Pi.basisFun_repr] at hn0 hn1 hn2
  simp only [algebraMap_int_eq, eq_intCast] at hn0 hn1 hn2
  refine ⟨n0, n1, n2, ?_, ?_⟩
  · rintro ⟨h0, h1, h2⟩
    apply hx0
    apply Subtype.ext
    funext i
    fin_cases i
    · simp [← hn0, h0]
    · simp [← hn1, h1]
    · simp [← hn2, h2]
  · have hnorm : ‖g (f (x : Fin 3 → ℝ))‖ < r := by
      simpa [s, B] using hxs
    have hsq : ‖g (f (x : Fin 3 → ℝ))‖ ^ 2 < r ^ 2 := by
      gcongr
    rw [EuclideanSpace.real_norm_sq_eq, hr2, Fin.sum_univ_three] at hsq
    have e0 : (g (f (x : Fin 3 → ℝ))) 0 = a * Q * n0 + a * b * n1 + a * m * n2 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1, hn2]
    have e1 : (g (f (x : Fin 3 → ℝ))) 1 = Q * n0 + b * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn0, hn1]
    have e2 : (g (f (x : Fin 3 → ℝ))) 2 = c * n1 := by
      simp [g, f, M, dotProduct, Fin.sum_univ_three, hn1]
    rw [e0, e1, e2] at hsq
    have key : ((Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2) <
        2 * m * Q := by
      have : (a * Q * n0 + a * b * n1 + a * m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + (c * n1) ^ 2 =
          (Q : ℝ) * (Q * n0 + b * n1 + m * n2) ^ 2 + (Q * n0 + b * n1) ^ 2 + m * n1 ^ 2 := by
        rw [← ha2, ← hc2]; ring
      rw [← this]; exact hsq
    exact_mod_cast key

/-- The heart of the three-square theorem: from the auxiliary data `Q, b, h` to a
representation of the squarefree number `m`. -/
lemma three_squares_core (m Q : ℕ) (b h : ℤ) (hm0 : 0 < m) (hQ0 : 0 < Q) (hm : Squarefree m)
    (hQm : m ∣ Q + 1) (hQ : ∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q)
    (hb : (Q : ℤ) * h = b ^ 2 + m) : (fun k : ℕ => ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) m := by
  obtain ⟨x, y, z, hne, hlt⟩ := mink m Q b hm0 hQ0
  have hQz : (0 : ℤ) < Q := by exact_mod_cast hQ0
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm0
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = Q * x + b * y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℤ, R = e + m * z := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ Gi : ℤ, Gi = Q * x ^ 2 + 2 * b * x * y + h * y ^ 2 := ⟨_, rfl⟩
  have hlt' : (Q : ℤ) * R ^ 2 + e ^ 2 + m * y ^ 2 < 2 * m * Q := by
    rw [hR, he]; exact hlt
  have hQG : (Q : ℤ) * Gi = e ^ 2 + m * y ^ 2 := by
    rw [hGi, he]; linear_combination y ^ 2 * hb
  have hG0 : 0 ≤ Gi := by
    by_contra hneg
    have h1 : (Q : ℤ) * Gi < 0 := mul_neg_of_pos_of_neg hQz (lt_of_not_ge hneg)
    have h2 : 0 ≤ e ^ 2 + (m : ℤ) * y ^ 2 := by positivity
    linarith
  have hF2 : R ^ 2 + Gi < 2 * m := by
    by_contra hcon
    have h1 : (Q : ℤ) * (2 * m) ≤ Q * (R ^ 2 + Gi) :=
      mul_le_mul_of_nonneg_left (not_lt.mp hcon) hQz.le
    nlinarith
  have hFpos : 0 < R ^ 2 + Gi := by
    by_contra hcon
    have hR2 : R ^ 2 = 0 := by nlinarith [sq_nonneg R]
    have hGi0 : Gi = 0 := by nlinarith [sq_nonneg R]
    have hR0 : R = 0 := by simpa using hR2
    have hsum : e ^ 2 + (m : ℤ) * y ^ 2 = 0 := by rw [← hQG, hGi0]; ring
    have hy0 : y = 0 := by
      by_contra hy
      have h1 : 0 < y ^ 2 := by positivity
      have h2 : 0 < (m : ℤ) * y ^ 2 := mul_pos hmz h1
      nlinarith [sq_nonneg e]
    have he0 : e = 0 := by
      rw [hy0] at hsum
      have : e ^ 2 = 0 := by linarith
      simpa using this
    have hx0 : x = 0 := by
      rw [he0, hy0] at he
      have h1 : (Q : ℤ) * x = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hQz.ne'
      · exact h2
    have hz0 : z = 0 := by
      rw [hR0, he0] at hR
      have h1 : (m : ℤ) * z = 0 := by linarith
      rcases mul_eq_zero.mp h1 with h2 | h2
      · exact absurd h2 hmz.ne'
      · exact h2
    exact hne ⟨hx0, hy0, hz0⟩
  obtain ⟨k, hk⟩ := hQm
  have hk' : (Q : ℤ) + 1 = m * k := by exact_mod_cast hk
  have hmF : (m : ℤ) ∣ R ^ 2 + Gi := by
    have h1 : (m : ℤ) ∣ Q * (R ^ 2 + Gi) := by
      refine ⟨k * e ^ 2 + 2 * Q * e * z + Q * m * z ^ 2 + y ^ 2, ?_⟩
      rw [hR]
      linear_combination hQG + e ^ 2 * hk'
    have hcop : IsCoprime (m : ℤ) (Q : ℤ) := ⟨k, -1, by linear_combination -hk'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  have hFm : R ^ 2 + Gi = m := by
    obtain ⟨t, ht⟩ := hmF
    have ht0 : 0 < t := by
      by_contra hcon
      have : (m : ℤ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmz.le (not_lt.mp hcon)
      linarith
    have ht2 : t < 2 := by
      by_contra hcon
      have : (m : ℤ) * 2 ≤ m * t := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hmz.le
      linarith
    have ht1 : t = 1 := by omega
    rw [ht, ht1, mul_one]
  obtain ⟨G, hG⟩ : ∃ G : ℕ, (G : ℤ) = Gi := ⟨Gi.toNat, Int.toNat_of_nonneg hG0⟩
  obtain ⟨u, w, huw⟩ := form_is_two_squares m Q hQ0 hm ⟨k, hk⟩ hQ G R e y
    (by rw [hG]; exact hFm.symm) (by rw [hG]; exact hQG) ⟨z, by rw [hR]; ring⟩
  refine ⟨R.natAbs, u, w, ?_⟩
  have hcast : ((R.natAbs ^ 2 + u ^ 2 + w ^ 2 : ℕ) : ℤ) = (m : ℤ) := by
    have hG' : (G : ℤ) = (u : ℤ) ^ 2 + (w : ℤ) ^ 2 := by exact_mod_cast huw
    push_cast
    rw [sq_abs]
    linarith
  exact_mod_cast hcast

/-- A square root of `-m` modulo `q` gives an integer `b` with `q ∣ b ^ 2 + m`. -/
lemma exists_sq_add_dvd (q : ℕ) (m : ℤ) (hsq : IsSquare ((-m : ℤ) : ZMod q)) :
    ∃ b : ℤ, (q : ℤ) ∣ b ^ 2 + m := by
  obtain ⟨r, hr⟩ := hsq
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective r
  refine ⟨b, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at hr ⊢
  linear_combination -hr

/-- If `m ∣ a + 1` then the Jacobi symbols of `a` and `-1` over `m` agree. -/
lemma jacobi_eq_neg_one (a : ℤ) (m : ℕ) (hdvd : (m : ℤ) ∣ a + 1) :
    jacobiSym a m = jacobiSym (-1) m := by
  apply jacobiSym.mod_left'
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero]
  apply Int.emod_eq_zero_of_dvd
  have : a - -1 = a + 1 := by ring
  rw [this]; exact hdvd

/-- Case `m ≡ 1 (mod 4)`. -/
lemma exists_aux_one (m : ℕ) (hm4 : m % 4 = 1) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 1 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (8 * (j : ℤ) + 1) ((4 * (4 * j + 1) : ℕ) : ℤ) :=
    ⟨-(8 * j + 3), 4 * j + 1, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (4 * j + 1) * t := ⟨_, rfl⟩
  have hq4 : q % 4 = 1 := by
    have : (q : ℤ) = 8 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
    omega
  have hdvd : ((4 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 - 4 * t, by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (4 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 1 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 1 : ℕ) : ℤ) = (-1) * ((4 * j + 1 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4,
      jacobi_eq_neg_one _ _ hdvd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₄_nat_one_mod_four (by omega)]
    norm_num
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 1 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 2 (mod 4)`. -/
lemma exists_aux_two (m : ℕ) (hm4 : m % 4 = 2) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (4 * j + 2) : ℕ) : ℤ) :=
    ⟨4 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (2 * j + 1) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 8 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((4 * j + 2 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨1 - 4 * t, by push_cast; linear_combination -ht⟩
  have hdvd1 : ((2 * j + 1 : ℕ) : ℤ) ∣ (q : ℤ) + 1 :=
    ⟨2 * (1 - 4 * t), by push_cast; linear_combination -ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hm1odd : Odd (2 * j + 1) := Nat.odd_iff.mpr (by omega)
  have hJ : jacobiSym (-((4 * j + 2 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((4 * j + 2 : ℕ) : ℤ) = (-1) * (2 * ((2 * j + 1 : ℕ) : ℤ)) := by push_cast; ring
    rw [h1, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd,
      ZMod.χ₄_nat_one_mod_four hq4, jacobiSym.at_two hqodd,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm1odd hq4,
      jacobi_eq_neg_one _ _ hdvd1, jacobiSym.at_neg_one hm1odd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four]
    have hj : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hj with hj | hj
    · have e1 : q % 8 = 1 := by omega
      have e2 : (2 * j + 1) % 4 = 1 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
    · have e1 : q % 8 = 5 := by omega
      have e2 : (2 * j + 1) % 4 = 3 := by omega
      have e3 : q % 2 = 1 := by omega
      have e4 : (2 * j + 1) % 2 = 1 := by omega
      simp [e1, e2, e3, e4]
  obtain ⟨b, h, hbh⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  refine ⟨q, b, h, hq.pos, ?_, ?_, by rw [hbh]⟩
  · have : ((4 * j + 2 : ℕ) : ℤ) ∣ ((q + 1 : ℕ) : ℤ) := by push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    omega

/-- Case `m ≡ 3 (mod 8)`. -/
lemma exists_aux_three (m : ℕ) (hm8 : m % 8 = 3) :
    ∃ (Q : ℕ) (b h : ℤ), 0 < Q ∧ m ∣ Q + 1 ∧ (∀ p : ℕ, p.Prime → p % 4 = 3 → ¬ p ∣ Q) ∧
      (Q : ℤ) * h = b ^ 2 + m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 8 * j + 3 := ⟨m / 8, by omega⟩
  have hcop : IsCoprime (4 * (j : ℤ) + 1) ((4 * (8 * j + 3) : ℕ) : ℤ) :=
    ⟨8 * j + 1, -j, by push_cast; ring⟩
  obtain ⟨q, -, hq, hqc⟩ := Nat.forall_exists_prime_gt_and_zmodEq 0 (by omega) hcop
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hqc
  push_cast at ht
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = (8 * j + 3) * t := ⟨_, rfl⟩
  have hqT : (q : ℤ) = 4 * j + 1 - 4 * T := by rw [hT]; linear_combination -ht
  have hq4 : q % 4 = 1 := by omega
  have hdvd : ((8 * j + 3 : ℕ) : ℤ) ∣ 2 * (q : ℤ) + 1 :=
    ⟨1 - 8 * t, by push_cast; linear_combination -2 * ht⟩
  have : Fact q.Prime := ⟨hq⟩
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmodd : Odd (8 * j + 3) := Nat.odd_iff.mpr (by omega)
  have hJq : jacobiSym (q : ℤ) (8 * j + 3) = 1 := by
    have h2 : jacobiSym (2 * (q : ℤ)) (8 * j + 3) = jacobiSym (-1) (8 * j + 3) :=
      jacobi_eq_neg_one _ _ hdvd
    rw [jacobiSym.mul_left, jacobiSym.at_two hmodd, jacobiSym.at_neg_one hmodd,
      ZMod.χ₈_nat_eq_if_mod_eight, ZMod.χ₄_nat_eq_if_mod_four] at h2
    have e1 : (8 * j + 3) % 8 = 3 := by omega
    have e2 : (8 * j + 3) % 4 = 3 := by omega
    have e3 : (8 * j + 3) % 2 = 1 := by omega
    simp [e1, e2, e3] at h2
    linarith
  have hJ : jacobiSym (-((8 * j + 3 : ℕ) : ℤ)) q = 1 := by
    have h1 : -((8 * j + 3 : ℕ) : ℤ) = (-1) * ((8 * j + 3 : ℕ) : ℤ) := by ring
    rw [h1, jacobiSym.mul_left, jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four hq4,
      jacobiSym.quadratic_reciprocity_one_mod_four' hmodd hq4, hJq]
    norm_num
  obtain ⟨b0, hb0⟩ := exists_sq_add_dvd q _ (ZMod.isSquare_of_jacobiSym_eq_one hJ)
  -- make `b` odd
  obtain ⟨b, hbodd, hb⟩ : ∃ b : ℤ, b % 2 = 1 ∧ (q : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    by_cases hpar : b0 % 2 = 1
    · exact ⟨b0, hpar, hb0⟩
    · refine ⟨b0 + q, by omega, ?_⟩
      obtain ⟨c, hc⟩ := hb0
      exact ⟨c + 2 * b0 + q, by linear_combination hc⟩
  have h2dvd : (2 : ℤ) ∣ b ^ 2 + ((8 * j + 3 : ℕ) : ℤ) := by
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    exact ⟨2 * k ^ 2 + 2 * k + 4 * j + 2, by rw [hk]; push_cast; ring⟩
  have hcop2 : IsCoprime (2 : ℤ) (q : ℤ) := by
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (q : ℤ) = 2 * s + 1 := ⟨(q : ℤ) / 2, by omega⟩
    exact ⟨-s, 1, by rw [hs]; ring⟩
  obtain ⟨h, hh⟩ := hcop2.mul_dvd h2dvd hb
  refine ⟨2 * q, b, h, by have := hq.pos; omega, ?_, ?_, by push_cast at hh ⊢; linarith⟩
  · have : ((8 * j + 3 : ℕ) : ℤ) ∣ ((2 * q + 1 : ℕ) : ℤ) := by
      push_cast; push_cast at hdvd; exact hdvd
    exact_mod_cast this
  · intro p hp hp4 hpq
    rcases (Nat.Prime.dvd_mul hp).mp hpq with h2 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp h2
      omega

/-- **Legendre's three-square theorem** for squarefree numbers. -/
theorem three_squares_squarefree (m : ℕ) (hm : Squarefree m)
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : (fun k : ℕ => ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) m := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb


end OMA280831H1

/-! Exact descent and eventual constancy of Sun's representation count on even quartic-scaling towers. -/


namespace SunTower
open OMA.S_oeis_a275648

private theorem even_outer {x y z w m : ℕ} (hm : Even m)
    (h : x^2*(1+y^2+z^2)+w^2=4*m) : 2 ∣ x ∧ 2 ∣ w := by
  obtain ⟨q,rfl⟩ := hm
  have hr := congrArg (fun n : ℕ => (n : ZMod 8)) h
  push_cast at hr
  have hh : (x:ZMod 8)^2*(1+(y:ZMod 8)^2+(z:ZMod 8)^2)+(w:ZMod 8)^2=0 := by
    rw [hr]; change (4:ZMod 8)*(q+q)=0; linear_combination (q:ZMod 8)*(by decide : (8:ZMod 8)=0)
  have test : ∀ a b c d : ZMod 8, a^2*(1+b^2+c^2)+d^2=0 → 2 ∣ a.val ∧ 2 ∣ d.val := by decide
  obtain ⟨hx,hw⟩ := test _ _ _ _ hh
  rw [ZMod.val_natCast] at hx hw
  omega

theorem descent (m s : ℕ) (hm : Even m) :
    ((fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) (4*m) s).ncard = ((fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) m (2*s)).ncard := by
  symm
  apply Set.ncard_congr (fun p _ => (2*p.1,p.2.1,p.2.2.1,2*p.2.2.2))
  · rintro ⟨x,y,z,w⟩ ⟨hx,hy,hz,he⟩
    exact ⟨by dsimp at *; omega,hy,by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hz,
      by dsimp at *; nlinarith [he]⟩
  · rintro ⟨x,y,z,w⟩ ⟨X,Y,Z,W⟩ _ _ h
    change (2*x,y,z,2*w) = (2*X,Y,Z,2*W) at h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h1,h2,h3,h4⟩ := h
    exact ⟨by omega,h2,h3,by omega⟩
  · rintro ⟨x,y,z,w⟩ ⟨hx,hy,hz,he⟩
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := even_outer hm he
    change x = 2*u at hu
    change w = 2*v at hv
    subst x; subst w
    refine ⟨(u,y,z,v),⟨by dsimp at *; omega,hy,?_,?_⟩,rfl⟩
    · simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hz
    · dsimp at *; nlinarith [he]

theorem iterate (k m s : ℕ) (hm : Even m) :
    ((fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) (4^k*m) s).ncard = ((fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) m (2^k*s)).ncard := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc,descent _ _ (hm.mul_left _),ih,pow_succ]
    simp only [Nat.mul_assoc]

theorem at_level (k m : ℕ) (hm : Even m) :
    a (4^k*m) = ((fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) m (2^k)).ncard := by
  simpa [a] using iterate k m 1 hm

end SunTower


namespace SunTower
open OMA.S_oeis_a275648

theorem finite_reps (m s : ℕ) : ((fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) m s).Finite := by
  apply (((Set.finite_le_nat m).prod ((Set.finite_le_nat m).prod
    ((Set.finite_le_nat m).prod (Set.finite_le_nat m))))).subset
  rintro ⟨x,y,z,w⟩ ⟨hx,hy,hz,he⟩
  change x ≤ m ∧ y ≤ m ∧ z ≤ m ∧ w ≤ m
  dsimp at *
  have hx1 : 1 ≤ x^2 := by nlinarith
  have h := Nat.mul_le_mul_right (1+y^2+z^2) hx1
  have h' := Nat.mul_le_mul_left (x^2) (show 1 ≤ 1+y^2+z^2 by omega)
  constructor <;> [skip; constructor <;> [skip; constructor]] <;> nlinarith

theorem sorted_three {d : ℕ} (h : (fun k : ℕ => ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) d) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a^2+b^2+c^2=d := by
  obtain ⟨u,v,w,he⟩ := h
  have H : (u≤v ∧ v≤w) ∨ (u≤w ∧ w≤v) ∨ (v≤u ∧ u≤w) ∨
      (v≤w ∧ w≤u) ∨ (w≤u ∧ u≤v) ∨ (w≤v ∧ v≤u) := by omega
  rcases H with H|H|H|H|H|H
  all_goals first
    | exact ⟨u,v,w,H.1,H.2,by linarith⟩
    | exact ⟨u,w,v,H.1,H.2,by linarith⟩
    | exact ⟨v,u,w,H.1,H.2,by linarith⟩
    | exact ⟨v,w,u,H.1,H.2,by linarith⟩
    | exact ⟨w,u,v,H.1,H.2,by linarith⟩
    | exact ⟨w,v,u,H.1,H.2,by linarith⟩

theorem primitive_three {m : ℕ} (hm : Even m) (h8 : ¬8 ∣ m) :
    ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ 1+a^2+b^2+c^2=m := by
  obtain ⟨t,ht⟩ := hm
  obtain ⟨a,b,c,h₁,h₂,he⟩ := sorted_three (OMA280831H1.three_squares_of_squarefree
    OMA280831H1.three_squares_squarefree (m-1) (by omega))
  exact ⟨a,b,c,h₁,h₂,by omega⟩

end SunTower

namespace SunTower
open OMA.S_oeis_a275648

theorem normalize_even (n : ℕ) (hn : 0<n) (h : Even n) :
    ∃ k m : ℕ, n=4^k*m ∧ Even m ∧ ¬8 ∣ m := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : 8 ∣ n
    · obtain ⟨t,rfl⟩ := hd
      obtain ⟨k,m,he,hm,h8⟩ := ih (2*t) (by omega) (by omega) (even_two_mul t)
      exact ⟨k+1,m,by rw [pow_succ',Nat.mul_assoc,← he]; ring,hm,h8⟩
    · exact ⟨0,n,by simp,h,hd⟩

theorem positive_even {n : ℕ} (hn : 0<n) (h : Even n) : 0 < a n := by
  obtain ⟨k,m,rfl,hm,h8⟩ := normalize_even n hn h
  obtain ⟨u,v,w,hu,hv,he⟩ := primitive_three hm h8
  rw [at_level _ _ hm,Set.ncard_pos (finite_reps _ _)]
  have hs : 1 ≤ 2^k := Nat.one_le_two_pow
  exact ⟨(1,u,v,w),by norm_num,hu,hv.trans (by simpa using Nat.mul_le_mul_right w hs),
    by dsimp; nlinarith⟩


theorem legendre_regular (d : ℕ) (hr : ¬ ∃ j q : ℕ, d = 4^j*(8*q+7)) :
    (fun k : ℕ => ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hz : d=0
    · subst d; exact ⟨0,0,0,by norm_num⟩
    by_cases hd : 4 ∣ d
    · obtain ⟨t,rfl⟩ := hd
      have ht : ¬ ∃ j q : ℕ, t=4^j*(8*q+7) := by
        rintro ⟨j,q,h⟩
        exact hr ⟨j+1,q,by rw [pow_succ',Nat.mul_assoc,← h]⟩
      obtain ⟨u,v,w,he⟩ := ih t (by omega) ht
      exact ⟨2*u,2*v,2*w,by nlinarith⟩
    have h7 : d%8 ≠ 7 := by
      intro h
      exact hr ⟨0,d/8,by simp; omega⟩
    exact OMA280831H1.three_squares_of_squarefree OMA280831H1.three_squares_squarefree d (by omega)

theorem positive_regular {n : ℕ} (hn : 0 < n) (hr : ¬ ∃ j q : ℕ, n-1=4^j*(8*q+7)) :
    0 < a n := by
  obtain ⟨u,v,w,hu,hv,he⟩ := sorted_three (legendre_regular (n-1) hr)
  rw [show a n = ((fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) n 1).ncard by simp [a],Set.ncard_pos (finite_reps _ _)]
  exact ⟨(1,u,v,w),by norm_num,hu,by simpa using hv,by dsimp; nlinarith [show n-1+1=n by omega]⟩
end SunTower




namespace SunTower
open OMA.S_oeis_a275648

theorem two_outer {n u v : ℕ} (hn : Odd n) (hu : 0 < u) (hv : 0 < v)
    (he : n = u^2+v^2) : 1 < a n := by
  have hne : u ≠ v := by
    rintro rfl
    obtain ⟨t, ht⟩ := hn
    omega
  rw [show a n = ((fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) n 1).ncard by simp [a]]
  apply (Set.one_lt_ncard_iff (finite_reps _ _)).2
  exact ⟨(u,0,0,v),(v,0,0,u),⟨hu,le_rfl,by simp,by dsimp; nlinarith⟩,
    ⟨hv,le_rfl,by simp,by dsimp; nlinarith⟩,by simp; omega⟩

theorem two_outer_nonsquare {n : ℕ} (hn : Odd n) (hs : ¬IsSquare n)
    (hval : ∀ q ∈ n.primeFactors, q%4=3 → Even (padicValNat q n)) : 1 < a n := by
  obtain ⟨u,v,he⟩ := Nat.eq_sq_add_sq_iff.mpr hval
  have pos (u v : ℕ) (he : n = u^2+v^2) : 0 < u := by
    by_contra! h
    have hz : u=0 := by omega
    exact hs ⟨v,by simpa [hz,pow_two] using he⟩
  exact two_outer hn (pos u v he) (pos v u (by linarith)) he

theorem two_outer_square {n p : ℕ} (hn : Odd n) (hs : IsSquare n)
    (hp : p.Prime) (hc : p % 4 = 1) (hd : p ∣ n) : 1 < a n := by
  obtain ⟨t,ht⟩ := hs
  have hd' : p ∣ t^2 := by simpa [pow_two,← ht] using hd
  obtain ⟨d,hd⟩ := hp.dvd_of_dvd_pow hd'
  have hdpos : 0 < d := by
    obtain ⟨j,hj⟩ := hn
    by_contra! hh
    have : d=0 := by omega
    simp [this] at hd
    simp [hd] at ht
    omega
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,v,he⟩ := Nat.Prime.sq_add_sq (p:=p) (by omega)
  have hs' := (Nat.prime_iff.mp hp).not_isSquare
  have pos (x y : ℕ) (h : x^2+y^2=p) : 0 < x := by
    by_contra! h'
    have hz : x=0 := by omega
    exact hs' ⟨y,by simpa [hz,pow_two] using h.symm⟩
  have hu := pos u v he
  have hv := pos v u (by linarith)
  have hne : u ≠ v := by
    rintro rfl
    omega
  have result (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hxy : x<y)
      (hh : x^2+y^2=p) : 1 < a n := by
    have hsq : x^2 < y^2 := by nlinarith
    have hsub : (y^2-x^2) + x^2 = y^2 := by omega
    have hpos : 0 < y^2-x^2 := by omega
    apply two_outer hn (u:=d*(y^2-x^2)) (v:=d*(2*x*y)) (by positivity) (by positivity)
    rw [ht,hd,← hh]
    zify [hsq.le]
    ring
  rcases lt_or_gt_of_ne hne with h|h
  · exact result u v hu hv h he
  · exact result v u hv hu h (by linarith)

end SunTower

namespace SunTower
open OMA.S_oeis_a275648

/-- A unit first coordinate and a scaled unit first coordinate give different witnesses. -/
theorem multiple_square_lift {m d : ℕ} (hd : 1 < d) (hm : 0 < m)
    (h₁ : (fun k : ℕ => ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) (m-1)) (h₂ : (fun k : ℕ => ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) (d^2*m-1)) :
    1 < a (d^2*m) := by
  obtain ⟨u,v,w,hu,hv,he⟩ := sorted_three h₁
  obtain ⟨U,V,W,hU,hV,hE⟩ := sorted_three h₂
  have hn : 0 < d^2*m := by positivity
  have he' : 1+u^2+v^2+w^2=m := by omega
  have hE' : 1+U^2+V^2+W^2=d^2*m := by omega
  rw [show a (d^2*m) = ((fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) (d^2*m) 1).ncard by simp [a]]
  apply (Set.one_lt_ncard_iff (finite_reps _ _)).2
  refine ⟨(1,U,V,W),(d,u,v,d*w),⟨by norm_num,hU,by simpa using hV,by dsimp; nlinarith⟩,
    ⟨by dsimp; omega,hu,?_,?_⟩,by simp; omega⟩
  · simpa using hv.trans (by simpa using Nat.mul_le_mul_right w (show 1 ≤ d by omega))
  · dsimp
    rw [← he']
    ring

theorem multiple_three_mod_four {n : ℕ} (hn : n%4=3) (hs : ¬Squarefree n) : 1 < a n := by
  by_contra! h
  apply hs
  intro d hd
  obtain ⟨m,he⟩ := hd
  by_contra hunit
  have hd' : 1 < d := by
    by_contra! h'
    interval_cases d <;> simp_all
  have hdodd : Odd d := by
    by_contra! hh
    have hh' : Even d := Nat.not_odd_iff_even.mp hh
    obtain ⟨q,hq⟩ := hh'
    have h4 : 4 ∣ n := ⟨q*q*m,by rw [he,hq]; ring⟩
    omega
  obtain ⟨q,hq⟩ := hdodd
  have hm4 : m%4=3 := by
    have he' : n=4*((q*q+q)*m)+m := by rw [he,hq]; ring
    omega
  have hn' : n=d^2*m := by rw [he]; ring
  have hrep (b : ℕ) (hb : b%4=3) : (fun k : ℕ => ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) (b-1) :=
    OMA280831H1.three_squares_of_squarefree OMA280831H1.three_squares_squarefree (b-1) (by omega)
  have H := multiple_square_lift hd' (by omega : 0 < m) (hrep m hm4) (hn' ▸ hrep n hn)
  rw [← hn'] at H
  omega


theorem monotone_square {d : ℕ} (hd : 0 < d) (m : ℕ) : a m ≤ a (d^2*m) := by
  have level (n : ℕ) : a n = ((fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) n 1).ncard := by simp [a]
  rw [level,level]
  apply Set.ncard_le_ncard_of_injOn (fun p : ℕ × ℕ × ℕ × ℕ => (d*p.1,p.2.1,p.2.2.1,d*p.2.2.2)) _ _ (finite_reps _ _)
  · rintro ⟨x,y,z,w⟩ ⟨hx,hy,hz,he⟩
    dsimp at *
    refine ⟨Nat.mul_pos hd hx,hy,?_,?_⟩
    · simp at hz ⊢
      exact hz.trans (by simpa using Nat.mul_le_mul_right w (show 1 ≤ d by omega))
    · rw [← he]; ring
  · rintro ⟨x,y,z,w⟩ _ ⟨x',y',z',w'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    exact ⟨Nat.eq_of_mul_eq_mul_left hd h₁,h₂,h₃,Nat.eq_of_mul_eq_mul_left hd h₄⟩

theorem even_odd_square_multiple {d m : ℕ} (hd : Odd d) (hd' : 1 < d) (hm : Even m)
    (h8 : ¬8 ∣ m) (hdiv : d^2 ∣ m) (k : ℕ) : 1 < a (4^k*m) := by
  obtain ⟨t,he⟩ := hdiv
  have ht : Even t := by
    rcases Nat.even_or_odd t with ht | ht
    · exact ht
    · exact False.elim ((Nat.not_even_iff_odd.mpr ((hd.pow : Odd (d^2)).mul ht)) (he ▸ hm))
  have ht8 : ¬8 ∣ t := fun h => h8 (he ▸ dvd_mul_of_dvd_right h _)
  have rep (b : ℕ) (hb : Even b) (h8 : ¬8 ∣ b) : (fun k : ℕ => ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) (b-1) := by
    obtain ⟨q,hq⟩ := hb
    exact OMA280831H1.three_squares_of_squarefree OMA280831H1.three_squares_squarefree (b-1) (by omega)
  have H := multiple_square_lift hd' (by omega : 0 < t) (rep t ht ht8) (he ▸ rep m hm h8)
  rw [← he] at H
  have HH := monotone_square (d:=2^k) (by positivity) m
  rw [← pow_mul, Nat.mul_comm k 2, pow_mul] at HH
  exact H.trans_le HH

end SunTower

namespace SunTower
open OMA.S_oeis_a275648

theorem positive_two_outer {n : ℕ} (hn : 0 < n) (he : ∃ u v : ℕ, n=u^2+v^2) : 0 < a n := by
  obtain ⟨u,v,h⟩ := he
  rw [show a n = ((fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) n 1).ncard by simp [a],Set.ncard_pos (finite_reps _ _)]
  by_cases hu : 0 < u
  · exact ⟨(u,0,0,v),hu,le_rfl,by simp,by dsimp; nlinarith⟩
  have hv : 0 < v := by
    by_contra! h'
    obtain ⟨hu',hv'⟩ : u=0 ∧ v=0 := by omega
    simp_all
  exact ⟨(v,0,0,u),hv,le_rfl,by simp,by dsimp; nlinarith⟩

theorem reduce_existence
    (H : ∀ n : ℕ, Squarefree n → (∃ j q : ℕ, n=4^(j+1)*(8*q+7)+1) →
      (∃ p ∈ n.primeFactors, p%4=3) → 0 < a n) (n : ℕ) (hn : 0 < n) : 0 < a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hf : Squarefree n
    · by_cases h : Even n
      · exact positive_even hn h
      by_cases hr : ∃ j q : ℕ, n-1=4^j*(8*q+7)
      · by_cases hp : ∃ p ∈ n.primeFactors, p%4=3
        · apply H n hf _ hp
          obtain ⟨j,q,he⟩ := hr
          cases j with
          | zero => simp at he; exact False.elim (h ⟨4*q+4,by omega⟩)
          | succ j => exact ⟨j,q,by omega⟩
        exact positive_two_outer hn (Nat.eq_sq_add_sq_iff.mpr (fun p hq hc => False.elim (hp ⟨p,hq,hc⟩)))
      exact positive_regular hn hr
    · unfold Squarefree at hf
      push Not at hf
      obtain ⟨d,⟨m,he⟩,hu⟩ := hf
      have hd : 1 < d := by
        by_contra! hh
        interval_cases d <;> simp_all
      have hn' : n=d^2*m := by simpa [pow_two] using he
      have hm : 0 < m := by
        by_contra! h'
        have : m=0 := by omega
        simp_all
      have hlt : m<n := by rw [hn']; nlinarith [Nat.mul_le_mul_right m (show 2 ≤ d^2 by nlinarith)]
      exact (ih m hlt hm).trans_le (hn' ▸ monotone_square (by omega : 0 < d) m)

end SunTower

namespace SunTower
open OMA.S_oeis_a275648

private theorem alt_square {p x y z w : ℕ} (hx : 0 < x) (hy : y≤z) (hz : z≤w)
    (hw : 0 < w) (he : x^2*(1+y^2+z^2)+w^2=p^2) : 1 < a (p^2) := by
  have hp : 0 < p := by nlinarith
  rw [show a (p^2) = ((fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) (p^2) 1).ncard by simp [a]]
  apply (Set.one_lt_ncard_iff (finite_reps _ _)).2
  exact ⟨(p,0,0,0),(x,y,z,w),⟨hp,le_rfl,by simp,by simp⟩,
    ⟨hx,hy,by simpa using hz,he⟩,by simp; omega⟩

theorem square_three_mod_four {p : ℕ} (hp : p%4=3) : 1 < a (p^2) := by
  obtain ⟨u,v,w,hu,hv,hh⟩ := sorted_three (OMA280831H1.three_squares_of_squarefree
    OMA280831H1.three_squares_squarefree (p-1) (by omega))
  have he : p=1+u^2+v^2+w^2 := by omega
  have lift (s y z : ℕ) (hs : 0 < s) (hy : y≤z) (he : p=1+s^2+y^2+z^2)
      (hz : s^2+z ≤ 1+y^2+z^2) (hw : s^2 < 1+y^2+z^2) : 1 < a (p^2) := by
    let W := 1+y^2+z^2-s^2
    apply alt_square (x:=2*s) (y:=y) (z:=z) (w:=W) (by omega) hy (by dsimp [W]; omega)
      (by dsimp [W]; omega)
    dsimp [W]
    rw [he]
    zify [hw.le]
    ring
  by_cases hu0 : u=0
  · subst u
    have hv0 : 0 < v := by
      by_contra! h
      have hvz : v=0 := by omega
      have hmod := congrArg (fun n : ℕ => (n:ZMod 4)) he
      push_cast at hmod
      have hcast : (p:ZMod 4)=3 := by rw [← ZMod.natCast_mod p 4,hp]; rfl
      have impossible : ∀ t : ZMod 4, (3 : ZMod 4) ≠ 1+t^2 := by decide
      exact impossible w (by simpa [hvz,hcast] using hmod)
    by_cases heq : v=w
    · subst w
      have hh : p=1+2*v^2 := by nlinarith
      have hv1 : 1 ≤ v^2 := by nlinarith
      apply alt_square (x:=2*v) (y:=0) (z:=1) (w:=2*v^2-1) (by omega) (by decide)
        (by omega) (by omega)
      rw [hh]
      zify [show 1 ≤ 2*v^2 by nlinarith]
      ring
    have hh : v+1≤w := by omega
    have hmul := Nat.mul_self_le_mul_self hh
    apply lift v 0 w hv0 (by omega) (by nlinarith) _ _ <;> nlinarith
  have hs := Nat.mul_self_le_mul_self hu
  exact lift u v w (by omega) hv he (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) w]) (by nlinarith)

theorem square_multiple (p : ℕ) (hp : 1 < p) : 1 < a (p^2) := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by omega : p≠1)
  obtain ⟨d,hd⟩ := hd
  have hd0 : 0 < d := by
    by_contra! h
    have : d=0 := by omega
    simp_all
  have hq' : 1 < a (q^2) := by
    rcases hq.eq_two_or_odd with h|h
    · subst q
      exact alt_square (x:=1) (y:=1) (z:=1) (w:=1) (by decide) le_rfl le_rfl (by decide) (by decide)
    by_cases h4 : q%4=3
    · exact square_three_mod_four h4
    have ho : Odd q := Nat.odd_iff.mpr h
    have ⟨j,hj⟩ := ho
    exact two_outer_square (ho.pow : Odd (q^2)) ⟨q,by ring⟩ hq
      (by omega) (dvd_pow_self q (by decide : 2 ≠ 0))
  have hi := monotone_square hd0 (q^2)
  have he : d^2*q^2=p^2 := by rw [hd]; ring
  exact he ▸ hq'.trans_le hi

theorem multiple_seventyseven {d : ℕ} (hd : 3 ≤ d) : 1 < a (d^2*77) := by
  rw [show a (d^2*77) = ((fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) (d^2*77) 1).ncard by simp [a]]
  apply (Set.one_lt_ncard_iff (finite_reps _ _)).2
  exact ⟨(d,2,6,6*d),(d,6,6,2*d),⟨by dsimp; omega,by norm_num,by dsimp; omega,by dsimp; ring⟩,
    ⟨by dsimp; omega,le_rfl,by dsimp; omega,by dsimp; ring⟩,by simp⟩

end SunTower

namespace SunTower
open OMA.S_oeis_a275648

theorem squarefree_two_squares {n : ℕ} (h : 2 < n) (hf : Squarefree n)
    (hs : ∃ x y : ℕ, n=x^2+y^2) : 1 < a n := by
  obtain ⟨x,y,he⟩ := hs
  have pos (u v : ℕ) (hu : n=u^2+v^2) : 0 < u := by
    by_contra! h'
    have hz : u=0 := by omega
    have he' : n=v*v := by simpa [hz,pow_two] using hu
    have h1 := hf v (he' ▸ dvd_refl _)
    simp at h1
    rw [h1] at he'
    omega
  have hx := pos x y he
  have hy := pos y x (by linarith)
  have hxy : x≠y := by
    rintro rfl
    have hd : x*x ∣ n := ⟨2,by nlinarith⟩
    have hh := hf x hd
    simp at hh
    simp_all
  rw [show a n = ((fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) n 1).ncard by simp [a]]
  apply (Set.one_lt_ncard_iff (finite_reps _ _)).2
  exact ⟨(x,0,0,y),(y,0,0,x),⟨hx,le_rfl,by simp,by dsimp; nlinarith⟩,
    ⟨hy,le_rfl,by simp,by dsimp; nlinarith⟩,by simp; omega⟩

theorem multiple_four_odd {m : ℕ} (hm : Odd m) (ha : 0 < a m) : 1 < a (4*m) := by
  have level (n : ℕ) : a n=((fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) n 1).ncard := by simp [a]
  rw [level,Set.ncard_pos (finite_reps _ _)] at ha
  obtain ⟨⟨x,y,z,w⟩,hx,hy,hz,he⟩ := ha
  obtain ⟨t,ht⟩ := hm
  obtain ⟨u,v,W,hu,hv,hE⟩ := sorted_three (OMA280831H1.three_squares_of_squarefree
    OMA280831H1.three_squares_squarefree (4*m-1) (by omega))
  rw [level,Set.one_lt_ncard_iff (finite_reps _ _)]
  refine ⟨(1,u,v,W),(2*x,y,z,2*w),⟨by norm_num,hu,by simpa using hv,?_⟩,
    ⟨by dsimp at *; omega,hy,by dsimp at *; omega,?_⟩,by simp; omega⟩ <;> dsimp at * <;> nlinarith [he,show 4*m-1+1=4*m by omega]

theorem explicit_even_lifts :
    1 < a 24 ∧ 1 < a 56 ∧ 1 < a 2432 := by
  have pair (n : ℕ) (x y z w X Y Z W : ℕ) (h : (x,y,z,w) ∈ (fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) n 1)
      (H : (X,Y,Z,W) ∈ (fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) n 1) (h' : (x,y,z,w) ≠ (X,Y,Z,W)) : 1 < a n := by
    rw [show a n = ((fun (n s : ℕ) => {p : ℕ × ℕ × ℕ × ℕ | 0 < p.1 ∧ p.2.1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ s*p.2.2.2 ∧
  p.1^2*(1+p.2.1^2+p.2.2.1^2)+p.2.2.2^2=n}) n 1).ncard by simp [a],Set.one_lt_ncard_iff (finite_reps _ _)]
    exact ⟨_,_,h,H,h'⟩
  refine ⟨pair _ 2 0 1 4 2 0 2 2 ?_ ?_ ?_,pair _ 2 0 2 6 2 0 3 4 ?_ ?_ ?_,
    pair _ 8 0 1 48 8 0 6 8 ?_ ?_ ?_⟩ <;> norm_num [Set.mem_setOf_eq]

theorem any_higher {m k t : ℕ} (hkt : t≤k) (ht : 1 < a (4^t*m)) : 1 < a (4^k*m) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hkt
  have H := monotone_square (d:=2^j) (by positivity) (4^t*m)
  have he : (2^j)^2*(4^t*m) = 4^(t+j)*m := by
    rw [← pow_mul,Nat.mul_comm j 2,pow_mul,pow_add]; ring
  exact he ▸ ht.trans_le H
end SunTower


namespace OMA.R_oeis_a275648_R2
open OMA.S_oeis_a275648 SunTower

/-- Remaining existence cases after square descent and the two- and three-square theorems. -/
def H1 : Prop := ∀ n : ℕ, Squarefree n → (∃ j q : ℕ, n=4^(j+1)*(8*q+7)+1) →
  (∃ p ∈ n.primeFactors, p%4=3) → 0 < a n

/-- The only squarefree singleton candidates requiring classification have a prime divisor
congruent to three modulo four. The cases one and two are accounted for directly. -/
def H2 : Prop := ∀ n : ℕ, Squarefree n → (∃ p ∈ n.primeFactors, p%4=3) →
  a n = 1 → n ∈ ({3,6,7,11,14,15,23,38,47,71,77,143,191} : Finset ℕ)

theorem odd_list (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : Odd n)
    (hc : a n=1) : n ∈ ({1,3,7,11,15,23,47,71,77,143,191} : Finset ℕ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨v,hv⟩ := hn
    have hn : Odd n := ⟨v,hv⟩
    by_cases hf : Squarefree n
    · by_cases hq : ∃ p ∈ n.primeFactors, p%4=3
      · have hh := h₂ n hf hq hc
        simp only [Finset.mem_insert,Finset.mem_singleton] at hh ⊢
        omega
      have hs : IsSquare n := by
        by_contra h
        have := two_outer_nonsquare hn h (fun p hp h' => False.elim (hq ⟨p,hp,h'⟩))
        omega
      obtain ⟨t,ht⟩ := hs
      have ht1 : IsUnit t := hf t (ht ▸ dvd_refl _)
      simp at ht1
      simp [ht,ht1]
    have hmod : n%4=1 := by
      by_contra h
      have := multiple_three_mod_four (by omega : n%4=3) hf
      omega
    rw [Nat.squarefree_iff_prime_squarefree] at hf
    push Not at hf
    obtain ⟨p,hp,b,he⟩ := hf
    have he' : n=p^2*b := by simpa [pow_two] using he
    have hp1 := hp.one_lt
    have hb : 0 < b := by
      by_contra! h
      have hb0 : b=0 := by omega
      simp [hb0] at he
      omega
    have hpb : Odd p ∧ Odd b := by
      have hn' : Odd ((p*p)*b) := he ▸ hn
      rw [Nat.odd_mul, Nat.odd_mul] at hn'
      exact ⟨hn'.1.1,hn'.2⟩
    have hb4 : b%4=1 := by
      obtain ⟨u,hu⟩ := hpb.1
      have h : n=4*((u*u+u)*b)+b := by rw [he,hu]; ring
      omega
    have hlt : b<n := by
      rw [he']
      nlinarith [Nat.mul_le_mul_right b (show 2 ≤ p^2 by nlinarith)]
    have ha : a b=1 := by
      have := reduce_existence h₁ b hb
      have hh := monotone_square hp.pos b
      rw [← he'] at hh
      omega
    have hlist := ih b hlt hpb.2 ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at hlist
    have hexb : b=1 ∨ b=77 := by omega
    rcases hexb with rfl|rfl
    · have H := square_multiple p hp1
      have hx : n=p^2 := by simpa only [Nat.mul_one] using he'
      rw [hx] at hc
      omega
    · have H := multiple_seventyseven (d:=p) (by obtain ⟨j,hj⟩ := hpb.1; omega)
      rw [← he'] at H
      omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275648.main := by
  intro h₁ h₂ n hn
  refine ⟨reduce_existence h₁ n hn,?_⟩
  intro hc
  by_cases hn' : Even n
  · obtain ⟨k,m,rfl,hm,h8⟩ := normalize_even n hn hn'
    have ⟨v,hv⟩ := hm
    by_cases h2 : m≤2
    · have he : m=2 := by omega
      right
      exact ⟨k,by rw [he,pow_succ,pow_mul]; norm_num⟩
    have hm1 : a m=1 := by
      have := positive_even (by omega : 0 < m) hm
      have H := monotone_square (d:=2^k) (by positivity) m
      rw [← pow_mul,Nat.mul_comm k 2,pow_mul] at H
      norm_num at H
      omega
    have h4 : ¬4 ∣ m := by
      rintro ⟨t,ht⟩
      have htodd : Odd t := by
        apply Nat.not_even_iff_odd.mp
        rintro ⟨j,hj⟩
        exact h8 ⟨j,by omega⟩
      have H := multiple_four_odd htodd (reduce_existence h₁ t (by omega))
      rw [← ht] at H
      omega
    have hf : Squarefree m := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdiv
      rcases hp.eq_two_or_odd with hp2|hpo
      · subst p; exact h4 hdiv
      have H := even_odd_square_multiple (Nat.odd_iff.mpr hpo) hp.one_lt hm h8
        (by simpa [pow_two] using hdiv) k
      omega
    have hq : ∃ q ∈ m.primeFactors, q%4=3 := by
      by_contra h
      have H := squarefree_two_squares (by omega : 2 < m) hf
        (Nat.eq_sq_add_sq_iff.mpr (fun q hq hc => False.elim (h ⟨q,hq,hc⟩)))
      omega
    have hmList := h₂ m hf hq hm1
    simp only [Finset.mem_insert,Finset.mem_singleton] at hmList
    have hm' : m=6 ∨ m=14 ∨ m=38 := by omega
    obtain ⟨h6,h14,h38⟩ := explicit_even_lifts
    left
    rcases hm' with rfl|rfl|rfl
    · have hk : k<1 := by
        by_contra! h
        have H := any_higher (m:=6) (t:=1) h (by simpa using h6)
        omega
      interval_cases k <;> decide
    · have hk : k<1 := by
        by_contra! h
        have H := any_higher (m:=14) (t:=1) h (by simpa using h14)
        omega
      interval_cases k <;> decide
    · have hk : k<3 := by
        by_contra! h
        have H := any_higher (m:=38) (t:=3) h (by simpa using h38)
        omega
      interval_cases k <;> decide
  left
  have he := odd_list h₁ h₂ n (Nat.not_even_iff_odd.mp hn') hc
  simp only [Finset.mem_insert,Finset.mem_singleton] at he ⊢
  tauto
end OMA.R_oeis_a275648_R2

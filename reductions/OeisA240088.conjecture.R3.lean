import FormalConjectures.OEIS.«240088»
import Mathlib

/-!
# Ordinary pentagonal indices for nonsquarefree arguments

We prove unconditionally that every n for which 6n+1 has a nontrivial square
divisor is a triangular number plus a square plus an ordinary pentagonal
number. A quaternion of norm s gives two ways to scale an unrestricted
representation of 4(6m+1) by s². Their first diagonal coefficients have
opposite signs and agree modulo six. Independent choices of the signs of
the remaining coordinates make the pentagonal index nonnegative.

On squarefree arguments the remaining steps are primitive representations
at primes congruent to one modulo six and at products of two primes
congruent to five modulo six (H1), and composition at coprime arguments
already represented (H2).

The three-square theorem follows Ankeny's proof, using the formalization in
proofs/OeisA261876.conjecture_1.R1.H1.lean and the adaptation in PR 103928.
The conversion to a ternary form and the decoding of ordinary pentagonal
indices are adapted from PR 102187.
-/

namespace OMA.R_OeisA240088_conjecture_R3

open MeasureTheory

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
    (hb : (Q : ℤ) * h = b ^ 2 + m) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = m) := by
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

private theorem three_squares_two_mod_four (k : ℕ) (hk : k % 4 = 2) : (∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = k) := by
  obtain ⟨m, s, hsm, hm⟩ := Nat.sq_mul_squarefree k
  have hs : s % 2 = 1 := by
    by_contra hs
    obtain ⟨t, rfl⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
    have : k = 4 * (t ^ 2 * m) := by rw [← hsm]; ring
    omega
  have hs4 : s ^ 2 % 4 = 1 := by
    have h4 : s % 4 = 1 ∨ s % 4 = 3 := by omega
    rcases h4 with h | h <;> simp [Nat.pow_mod, h]
  have hmk : m % 4 = k % 4 := by
    rw [← hsm, Nat.mul_mod, hs4]
    simp
  have hm4 : m % 4 = 2 := hmk.trans hk
  obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m hm4
  obtain ⟨x, y, z, hxyz⟩ := three_squares_core m Q b c (by omega) hQ0 hm hQm hQ hb
  exact ⟨s * x, s * y, s * z, by rw [← hsm, ← hxyz]; ring⟩


private theorem sq_mod_four (x : ℤ) : x ^ 2 % 4 = x % 2 := by
  rw [pow_two, Int.mul_emod x x, ← pow_two]
  have hlo : 0 ≤ x % 4 := by omega
  have hhi : x % 4 < 4 := by omega
  have hr : (x % 4) ^ 2 % 4 = (x % 4) % 2 := by
    generalize x % 4 = r at hlo hhi ⊢
    interval_cases r <;> norm_num
  rw [hr]
  omega

private theorem sq_mod_three (x : ℤ) : x ^ 2 % 3 = if x % 3 = 0 then 0 else 1 := by
  rw [pow_two, Int.mul_emod x x, ← pow_two]
  have hlo : 0 ≤ x % 3 := by omega
  have hhi : x % 3 < 3 := by omega
  generalize x % 3 = r at hlo hhi ⊢
  interval_cases r <;> norm_num

private theorem order_by_parity (n : ℕ) (a b c : ℤ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 12 * (n : ℤ) + 2) :
    ∃ A B C : ℤ, A ^ 2 + B ^ 2 + C ^ 2 = 12 * (n : ℤ) + 2 ∧
      A % 2 = 1 ∧ B % 2 = 1 ∧ C % 2 = 0 := by
  have hmod := congrArg (fun t : ℤ => t % 4) h
  change (a ^ 2 + b ^ 2 + c ^ 2) % 4 = (12 * (n : ℤ) + 2) % 4 at hmod
  rw [Int.add_emod (a ^ 2 + b ^ 2), Int.add_emod (a ^ 2) (b ^ 2),
    sq_mod_four a, sq_mod_four b, sq_mod_four c] at hmod
  by_cases ha : a % 2 = 0
  · exact ⟨b, c, a, by linarith only [h], by omega, by omega, ha⟩
  by_cases hb : b % 2 = 0
  · exact ⟨a, c, b, by linarith only [h], by omega, by omega, hb⟩
  exact ⟨a, b, c, h, by omega, by omega, by omega⟩

private theorem choose_mod_three_signs (n : ℕ) (a b c : ℤ)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 12 * (n : ℤ) + 2)
    (hb : b % 2 = 1) (hc : c % 2 = 0) :
    ∃ B C : ℤ, a ^ 2 + B ^ 2 + C ^ 2 = 12 * (n : ℤ) + 2 ∧
      B % 2 = 1 ∧ C % 2 = 0 ∧ (a - B - C) % 3 = 0 := by
  have hmod := congrArg (fun t : ℤ => t % 3) h
  change (a ^ 2 + b ^ 2 + c ^ 2) % 3 = (12 * (n : ℤ) + 2) % 3 at hmod
  rw [Int.add_emod (a ^ 2 + b ^ 2), Int.add_emod (a ^ 2) (b ^ 2),
    sq_mod_three a, sq_mod_three b, sq_mod_three c] at hmod
  rw [show (12 * (n : ℤ) + 2) % 3 = 2 by omega] at hmod
  have hs : (a - b - c) % 3 = 0 ∨ (a + b - c) % 3 = 0 ∨
      (a - b + c) % 3 = 0 ∨ (a + b + c) % 3 = 0 := by
    rw [Int.sub_emod (a - b) c, Int.sub_emod (a + b) c,
      Int.add_emod (a - b) c, Int.add_emod (a + b) c]
    simp only [Int.sub_emod a b, Int.add_emod a b]
    have hal : 0 ≤ a % 3 := by omega
    have hau : a % 3 < 3 := by omega
    have hbl : 0 ≤ b % 3 := by omega
    have hbu : b % 3 < 3 := by omega
    have hcl : 0 ≤ c % 3 := by omega
    have hcu : c % 3 < 3 := by omega
    generalize a % 3 = ar at hal hau hmod ⊢
    generalize b % 3 = br at hbl hbu hmod ⊢
    generalize c % 3 = cr at hcl hcu hmod ⊢
    interval_cases ar <;> interval_cases br <;> interval_cases cr <;>
      norm_num at hmod <;> norm_num
  rcases hs with hs | hs | hs | hs
  · exact ⟨b, c, h, hb, hc, hs⟩
  · exact ⟨-b, c, by simpa using h, by omega, hc, by omega⟩
  · exact ⟨b, -c, by simpa using h, hb, by omega, by omega⟩
  · exact ⟨-b, -c, by simpa using h, by omega, by omega, by omega⟩

private theorem ternary_from_three_squares (n : ℕ) :
    ∃ u v w : ℤ, u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2 = 24 * (n : ℤ) + 4 ∧ u % 2 = 1 := by
  obtain ⟨a, b, c, h⟩ := three_squares_two_mod_four (12 * n + 2) (by omega)
  have he : (a:ℤ)^2 + (b:ℤ)^2 + (c:ℤ)^2 = 12*(n:ℤ)+2 := by exact_mod_cast h
  obtain ⟨a, b, c, he, ha, hb, hc⟩ := order_by_parity n a b c he
  obtain ⟨b, c, he, hb, hc, hdiv⟩ := choose_mod_three_signs n a b c he hb hc
  let u := a + c
  let v := (a + 2 * b - c) / 3
  let w := (a - b - c) / 6
  have hv : 3 * v = a + 2 * b - c := by dsimp [v]; omega
  have hw : 6 * w = a - b - c := by dsimp [w]; omega
  refine ⟨u, v, w, ?_, by dsimp [u]; omega⟩
  have hid : 3 * ((a + c) ^ 2) + (a + 2 * b - c) ^ 2 + 2 * (a - b - c) ^ 2 =
      6 * (a ^ 2 + b ^ 2 + c ^ 2) := by ring
  rw [← hv, ← hw, he] at hid
  dsimp [u]
  nlinarith only [hid]

private theorem odd_pair (n : ℕ) (u v w : ℤ)
    (he : u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2 = 24 * (n : ℤ) + 4)
    (hu : u % 2 = 1) : v % 2 = 1 := by
  have hmod := congrArg (fun t : ℤ => t % 4) he
  change (u ^ 2 + 3 * v ^ 2 + 24 * w ^ 2) % 4 = (24 * (n : ℤ) + 4) % 4 at hmod
  rw [Int.add_emod (u ^ 2 + 3 * v ^ 2), Int.add_emod (u ^ 2) (3 * v ^ 2),
    Int.mul_emod 3, sq_mod_four u, sq_mod_four v, hu] at hmod
  have hw0 : (24 * w ^ 2) % 4 = 0 := by rw [Int.mul_emod 24]; norm_num
  rw [hw0] at hmod
  omega


private theorem consecutive_even (i : ℕ) : 2 ∣ i * (i + 1) := by
  rcases Nat.even_or_odd i with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact dvd_mul_of_dvd_left ⟨v, by omega⟩ _
  · exact dvd_mul_of_dvd_right ⟨v + 1, by omega⟩ _

private theorem triangle_twice (i : ℕ) :
    (2 : ℤ) * (Nat.triangular i : ℤ) = (i : ℤ) * ((i : ℤ) + 1) := by
  have h := Nat.div_mul_cancel (consecutive_even i)
  unfold Nat.triangular
  exact_mod_cast (mul_comm 2 (i * (i + 1) / 2)).trans h

private theorem pentagon_twice (k : ℕ) :
    (2 : ℤ) * (Nat.polygonalNumber 5 k : ℤ) = (k : ℤ) * (3 * (k : ℤ) - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    have hd : 2 ∣ 3 * (k + 1) * k := by
      have h := dvd_mul_of_dvd_right (consecutive_even k) 3
      simpa only [Nat.mul_assoc, Nat.mul_comm (k + 1) k] using h
    have hh : (2 : ℤ) * ((3 * (k + 1) * k / 2 : ℕ) : ℤ) =
        3 * ((k : ℤ) + 1) * (k : ℤ) := by
      exact_mod_cast (mul_comm 2 (3 * (k + 1) * k / 2)).trans (Nat.div_mul_cancel hd)
    simp only [Nat.polygonalNumber, show 5 - 2 = 3 from rfl,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    nlinarith only [hh]

private theorem le_triangle (i : ℕ) : i ≤ Nat.triangular i := by
  cases i with
  | zero => simp
  | succ i =>
    have ht := triangle_twice (i + 1)
    have hle : ((i + 1 : ℕ) : ℤ) ≤ (Nat.triangular (i + 1) : ℤ) := by
      push_cast at ht ⊢
      nlinarith only [ht, Int.natCast_nonneg i, sq_nonneg (i : ℤ)]
    exact_mod_cast hle

private theorem insert_witness (n : ℕ) (x y z : ℤ)
    (he : x ^ 2 + 3 * y ^ 2 + 24 * z ^ 2 = 24 * (n : ℤ) + 4)
    (hx : x % 6 = 5) (hbound : -1 ≤ x) : 0 < OeisA240088.a n := by
  have hy := odd_pair n x y z he (by omega)
  let i := y.natAbs / 2
  let j := z.natAbs
  let k := ((x + 1) / 6).toNat
  have hyabs : (y.natAbs : ℤ) = |y| := Int.natCast_natAbs y
  have hiy : 2 * (i : ℤ) + 1 = |y| := by
    have hp : |y| % 2 = 1 := by rw [abs_eq_max_neg]; omega
    have hi : (i : ℤ) = (y.natAbs : ℤ) / 2 := by exact_mod_cast rfl
    omega
  have hkx : 6 * (k : ℤ) - 1 = x := by
    dsimp [k]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  rw [← hkx, ← sq_abs y, ← hiy, ← sq_abs z, ← Int.natCast_natAbs z] at he
  change (6 * (k : ℤ) - 1) ^ 2 + 3 * (2 * (i : ℤ) + 1) ^ 2 + 24 * (j : ℤ) ^ 2 =
    24 * (n : ℤ) + 4 at he
  have hsumZ : (Nat.triangular i : ℤ) + (j : ℤ) ^ 2 + (Nat.polygonalNumber 5 k : ℤ) =
      (n : ℤ) := by nlinarith only [he, triangle_twice i, pentagon_twice k]
  have hsum : Nat.triangular i + j ^ 2 + Nat.polygonalNumber 5 k = n := by
    exact_mod_cast hsumZ
  have hi := le_triangle i
  have hj : j ≤ j ^ 2 := Nat.le_self_pow (by norm_num) j
  have hk : k ≤ Nat.polygonalNumber 5 k := by unfold Nat.polygonalNumber; omega
  simp only [OeisA240088.a, Finset.sum_pos_iff, Finset.mem_range]
  refine ⟨i, by omega, j, by omega, k, by omega, ?_⟩
  simp [hsum]

/-- The generalized pentagonal coordinate can be signed to the residue five. -/
theorem signed_representation (n : ℕ) :
    ∃ x y z : ℤ, x^2 + 3*y^2 + 24*z^2 = 24*(n:ℤ)+4 ∧ x%6=5 := by
  obtain ⟨u,y,z,he,hu⟩ := ternary_from_three_squares n
  have h3 : u % 3 ≠ 0 := by
    intro h0
    obtain ⟨k,hk⟩ : (3:ℤ) ∣ u := Int.dvd_of_emod_eq_zero h0
    rw [hk] at he
    have hdiv : (3:ℤ) ∣ 24*(n:ℤ)+4 := ⟨3*k^2+y^2+8*z^2, by linear_combination -he⟩
    omega
  have h2 : u % 6 % 2 = 1 := by simpa using hu
  have h3' : u % 6 % 3 ≠ 0 := by simpa using h3
  have h6 : u % 6 = 1 ∨ u % 6 = 5 := by omega
  rcases (show u%6=5 ∨ (-u)%6=5 by omega) with h | h
  · exact ⟨u,y,z,he,h⟩
  · exact ⟨-u,y,z,by simpa using he,h⟩

/-- An odd number greater than one has a four-square representation with every
individual coordinate strictly smaller in square than the total. -/
theorem four_nontrivial (s : ℕ) (hs : 1 < s) (hodd : s%2=1) :
    ∃ a b c d : ℤ, a^2+b^2+c^2+d^2=(s:ℤ) ∧
      a^2 < s ∧ b^2 < s ∧ c^2 < s ∧ d^2 < s := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hsq : ∃ t : ℕ, t^2=s
    · obtain ⟨t, rfl⟩ := hsq
      have ht : 1 < t := by by_contra! hn; interval_cases t <;> norm_num at hs
      have hlt : t < t^2 := by nlinarith
      have hodd' : t % 2 = 1 := by
        by_contra! hn
        have hz : t%2=0 := by omega
        simp [Nat.pow_mod,hz] at hodd
      obtain ⟨a,b,c,d,hq,ha,hb,hc,hd⟩ := ih t hlt ht hodd'
      have step (a b c d : ℤ) (hn : a ≠ 0) (ha : a^2<t) (he : a^2+b^2+c^2+d^2=t) :
          ∃ A B C D : ℤ, A^2+B^2+C^2+D^2=((t^2:ℕ):ℤ) ∧
            A^2<t^2 ∧ B^2<t^2 ∧ C^2<t^2 ∧ D^2<t^2 := by
        let A := 2*a^2-(t:ℤ)
        have hA : A ≠ 0 := by
          dsimp [A]
          have hh : (t:ℤ)%2=1 := by exact_mod_cast hodd'
          omega
        have ha0 : 0<a^2 := sq_pos_of_ne_zero hn
        have hrest : 0 < (t:ℤ)-a^2 := by omega
        have hAlt : A^2 < (t:ℤ)^2 := by dsimp [A]; nlinarith only [mul_pos ha0 hrest]
        have hid : A^2+(2*a*b)^2+(2*a*c)^2+(2*a*d)^2=(t:ℤ)^2 := by
          dsimp [A]; linear_combination 4*a^2*he
        refine ⟨A, 2*a*b, 2*a*c, 2*a*d, by exact_mod_cast hid, hAlt, ?_, ?_, ?_⟩ <;>
          nlinarith only [hid, sq_pos_of_ne_zero hA, sq_nonneg (2*a*b), sq_nonneg (2*a*c), sq_nonneg (2*a*d)]
      push_cast
      by_cases h1 : a ≠ 0
      · exact_mod_cast step a b c d h1 ha hq
      by_cases h2 : b ≠ 0
      · exact_mod_cast step b a c d h2 hb (by linarith only [hq])
      by_cases h3 : c ≠ 0
      · exact_mod_cast step c a b d h3 hc (by linarith only [hq])
      have h4 : d ≠ 0 := by
        intro hd0
        push Not at h1 h2 h3
        rw [h1,h2,h3,hd0] at hq
        norm_num at hq
        omega
      exact_mod_cast step d a b c h4 hd (by linarith only [hq])
    · obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares s
      have hle (x : ℕ) (hl : x^2 ≤ s) : x^2<s := lt_of_le_of_ne hl (fun ht => hsq ⟨x,ht⟩)
      refine ⟨a,b,c,d,by exact_mod_cast h,?_,?_,?_,?_⟩ <;>
        exact_mod_cast hle _ (by omega)

/-- If a positive sum of three squares is divisible by three, its three
coordinates can all be made nonzero modulo three. -/
theorem repair_three (k : ℕ) (hk : 0 < k) (hk3 : k%3=0)
    (hr : ∃ x y z : ℤ, x^2+y^2+z^2=(k:ℤ)) :
    ∃ x y z : ℤ, x^2+y^2+z^2=(k:ℤ) ∧ x%3≠0 ∧ y%3≠0 ∧ z%3≠0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨x,y,z,hq⟩ := hr
    have sqres (a : ℤ) : a^2 % 3 = if a%3=0 then 0 else 1 := by
      rw [pow_two, Int.mul_emod]
      have hlo : 0 ≤ a%3 := by omega
      have hhi : a%3 < 3 := by omega
      generalize a%3 = r at hlo hhi ⊢
      interval_cases r <;> decide
    have hK : (k:ℤ)%3=0 := by exact_mod_cast hk3
    have H := sqres x
    have J := sqres y
    have L := sqres z
    by_cases Hall : x%3=0 ∧ y%3=0 ∧ z%3=0
    · obtain ⟨hx,hy,hz⟩ := Hall
      let X := x/3
      let Y := y/3
      let Z := z/3
      have he1 : x=3*X := by dsimp [X]; omega
      have he2 : y=3*Y := by dsimp [Y]; omega
      have he3 : z=3*Z := by dsimp [Z]; omega
      let D := X^2+Y^2+Z^2
      have he : (k:ℤ)=9*D := by dsimp [D]; rw [← hq,he1,he2,he3]; ring
      have hD : 0 < D := by omega
      have hDnat : (D.toNat:ℤ)=D := Int.toNat_of_nonneg hD.le
      have hsub : D.toNat < k := by omega
      have hrepr : ∃ a b c : ℤ, a^2+b^2+c^2=D ∧ (a%3≠0 ∨ b%3≠0 ∨ c%3≠0) := by
        by_cases h : D.toNat%3=0
        · obtain ⟨a,b,c,hh,ha,_,_⟩ := ih D.toNat hsub (by omega) h ⟨X,Y,Z,hDnat.symm⟩
          exact ⟨a,b,c,hh.trans hDnat,Or.inl ha⟩
        · refine ⟨X,Y,Z,rfl,?_⟩
          by_contra! hbad
          obtain ⟨hx,hy,hz⟩ := hbad
          have h1 := sqres X
          have h2 := sqres Y
          have h3 := sqres Z
          simp only [hx,hy,hz,if_true] at h1 h2 h3
          dsimp [D] at hDnat
          omega
      obtain ⟨a,b,c,hrep,hunit⟩ := hrepr
      have hor : ∃ A B C : ℤ, A^2+B^2+C^2=D ∧ (A+B+C)%3≠0 := by
        by_cases h : (a+b+c)%3≠0
        · exact ⟨a,b,c,hrep,h⟩
        rcases hunit with h' | h' | h'
        · exact ⟨-a,b,c,by simpa using hrep,by omega⟩
        · exact ⟨a,-b,c,by simpa using hrep,by omega⟩
        · exact ⟨a,b,-c,by simpa using hrep,by omega⟩
      obtain ⟨a,b,c,habc,habc3⟩ := hor
      refine ⟨-a+2*b+2*c,2*a-b+2*c,2*a+2*b-c,?_,by omega,by omega,by omega⟩
      linear_combination 9*habc-he
    · refine ⟨x,y,z,hq,?_,?_,?_⟩ <;>
        split_ifs at H J L <;> omega

theorem square_mod_three (a : ℤ) : a^2 % 3 = if a%3=0 then 0 else 1 := by
  rw [pow_two, Int.mul_emod]
  have hlo : 0 ≤ a%3 := by omega
  have hhi : a%3 < 3 := by omega
  generalize a%3 = r at hlo hhi ⊢
  interval_cases r <;> decide

/-- In the residue class one modulo six, all four square summands can be
chosen positive and prime to three. -/
theorem four_units (s : ℕ) (hs : 1<s) (hmod : s%6=1) :
    ∃ a b c d : ℤ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a%3≠0 ∧ b%3≠0 ∧ c%3≠0 ∧ d%3≠0 ∧
      a^2+b^2+c^2+d^2=(s:ℤ) := by
  obtain ⟨a,b,c,d,hq,ha,hb,hc,hd⟩ := four_nontrivial s hs (by omega)
  have hs3 : (s:ℤ)%3=1 := by omega
  have sqA := square_mod_three a
  have sqB := square_mod_three b
  have sqC := square_mod_three c
  have sqD := square_mod_three d
  have absunit (x : ℤ) (h : x%3≠0) : 0 < |x| ∧ |x|%3≠0 := by
    rw [abs_eq_max_neg]
    constructor <;> omega
  have pack (a b c d : ℤ) (he : a^2+b^2+c^2+d^2=(s:ℤ))
      (A : a%3≠0) (B : b%3≠0) (C : c%3≠0) (D : d%3≠0) :
      ∃ a b c d : ℤ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a%3≠0 ∧ b%3≠0 ∧ c%3≠0 ∧ d%3≠0 ∧
        a^2+b^2+c^2+d^2=(s:ℤ) := by
    exact ⟨|a|,|b|,|c|,|d|,(absunit _ A).1,(absunit _ B).1,(absunit _ C).1,(absunit _ D).1,
      (absunit _ A).2,(absunit _ B).2,(absunit _ C).2,(absunit _ D).2,by simpa using he⟩
  have fix (w x y z : ℤ) (hW : w%3≠0) (hw : w^2<s)
      (hQ : w^2+x^2+y^2+z^2=(s:ℤ)) :
      ∃ a b c d : ℤ, 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ a%3≠0 ∧ b%3≠0 ∧ c%3≠0 ∧ d%3≠0 ∧
        a^2+b^2+c^2+d^2=(s:ℤ) := by
    let k := ((s:ℤ)-w^2).toNat
    have hk : (k:ℤ)=(s:ℤ)-w^2 := Int.toNat_of_nonneg (by omega)
    have hw3 : w^2%3=1 := by simp [square_mod_three,hW]
    obtain ⟨a,b,c,he,A,B,C⟩ := repair_three k (by omega) (by omega) ⟨x,y,z,by omega⟩
    exact pack w a b c (by linarith only [hk,he]) hW A B C
  by_cases A : a%3≠0
  · exact fix a b c d A ha hq
  by_cases B : b%3≠0
  · exact fix b a c d B hb (by linarith only [hq])
  by_cases C : c%3≠0
  · exact fix c a b d C hc (by linarith only [hq])
  have D : d%3≠0 := by
    intro h
    simp_all
    omega
  exact fix d a b c D hd (by linarith only [hq])

/-- Four positive integers prime to three whose squares have odd sum include
two with the same residue modulo six. -/
private theorem repeated_residue (a b c d : ℤ)
    (A : a%3≠0) (B : b%3≠0) (C : c%3≠0) (D : d%3≠0)
    (h : (a^2+b^2+c^2+d^2)%2=1) :
    a%6=b%6 ∨ a%6=c%6 ∨ a%6=d%6 ∨ b%6=c%6 ∨ b%6=d%6 ∨ c%6=d%6 := by
  have check : ∀ a b c d : Fin 6,
      a.val%3≠0 → b.val%3≠0 → c.val%3≠0 → d.val%3≠0 →
      (a.val+b.val+c.val+d.val)%2=1 →
      a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d := by decide
  let f (x : ℤ) : Fin 6 := ⟨(x%6).toNat,by omega⟩
  have hf (x : ℤ) : ((f x).val:ℤ)=x%6 := Int.toNat_of_nonneg (by omega)
  have hs (x : ℤ) : x^2%2=x%2 := by
    rw [pow_two,Int.mul_emod]
    have H : x%2=0 ∨ x%2=1 := by omega
    rcases H with H|H <;> simp [H]
  have big := check (f a) (f b) (f c) (f d)
  have H (x : ℤ) (hx : x%3≠0) : (f x).val%3≠0 := by have := hf x; omega
  have hsum : ((f a).val+(f b).val+(f c).val+(f d).val)%2=1 := by
    have ha:=hf a; have hb:=hf b; have hc:=hf c; have hd:=hf d
    have ea:=hs a; have eb:=hs b; have ec:=hs c; have ed:=hs d
    omega
  specialize big (H _ A) (H _ B) (H _ C) (H _ D) hsum
  have hinj (x y : ℤ) (he : f x=f y) : x%6=y%6 := by rw [← hf x, ← hf y, he]
  rcases big with h|h|h|h|h|h <;> have e := hinj _ _ h <;> tauto
/-- An odd scale congruent to one modulo six has a quaternion of that norm
whose last two coordinates contribute more than half of the norm. -/
theorem dominant_quaternion (s : ℕ) (hs : 1<s) (hmod : s%6=1) :
    ∃ a b c d : ℤ, a^2+2*b^2+3*c^2+6*d^2=(s:ℤ) ∧ a^2+2*b^2<3*c^2+6*d^2 := by
  obtain ⟨A,B,C,D,hA,hB,hC,hD,A3,B3,C3,D3,hq⟩ := four_units s hs hmod
  have build (u a b c : ℤ) (he : u^2+a^2+b^2+c^2=(s:ℤ)) (hu : 0<u)
      (ha : 0<a) (hb : 0<b) (hc : 0<c) (hp : a%6=b%6) (hb3 : b%3≠0)
      (hc3 : c%3≠0) (hu3 : u%3≠0) :
      ∃ a b c d : ℤ, a^2+2*b^2+3*c^2+6*d^2=(s:ℤ) ∧ a^2+2*b^2<3*c^2+6*d^2 := by
    let U := min u c
    let C := max u c
    have HU : 0 ≤ U := le_min hu.le hc.le
    have Huc : U ≤ C := (min_le_left u c).trans (le_max_left u c)
    have hswap : U^2+C^2=u^2+c^2 := by
      rcases le_total u c with h|h <;> simp [U,C,h,add_comm]
    have hCunit : C%3≠0 := by rcases le_total u c with h|h <;> simp_all [C]
    have hsq : U^2 ≤ C^2 := by nlinarith only [sq_nonneg (C-U), mul_nonneg HU (sub_nonneg.mpr Huc)]
    have h3 : ∃ V : ℤ, V^2=C^2 ∧ (a+b+V)%3=0 := by
      by_cases h : (a+b+C)%3=0
      · exact ⟨C,rfl,h⟩
      · refine ⟨-C,by simp,?_⟩
        have hab3 : a%3 = b%3 := by omega
        have bcase : b%3=1 ∨ b%3=2 := by omega
        have ccase : C%3=1 ∨ C%3=2 := by omega
        rcases bcase with e|e <;> rcases ccase with g|g <;> omega
    obtain ⟨V,hVs,hV⟩ := h3
    let v := (a-b)/2
    let w := (a+b+V)/3
    let t := (a+b-2*V)/6
    have hv : 2*v=a-b := by dsimp [v]; omega
    have hw : 3*w=a+b+V := by dsimp [w]; omega
    have ht : 6*t=a+b-2*V := by dsimp [t]; omega
    have ea : a=v+w+t := by omega
    have eb : b= -v+w+t := by omega
    have ec : V=w-2*t := by omega
    have eqn : U^2+2*v^2+3*w^2+6*t^2=(s:ℤ) := by
      have hq' : U^2+a^2+b^2+V^2=(s:ℤ) := by linarith only [he,hswap,hVs]
      rw [ea,eb,ec] at hq'
      linear_combination hq'
    refine ⟨U,v,w,t,eqn,?_⟩
    have hi : 0 < C^2-U^2+2*a*b := by nlinarith only [hsq,mul_pos ha hb]
    have hid : (3*w^2+6*t^2)-(U^2+2*v^2) = C^2-U^2+2*a*b := by
      rw [← hVs,ea,eb,ec]; ring
    linarith only [hi,hid]
  have ho : (A^2+B^2+C^2+D^2)%2=1 := by rw [hq]; omega
  rcases repeated_residue A B C D A3 B3 C3 D3 ho with h|h|h|h|h|h
  · exact build C A B D (by linarith only [hq]) hC hA hB hD h B3 D3 C3
  · exact build B A C D (by linarith only [hq]) hB hA hC hD h C3 D3 B3
  · exact build B A D C (by linarith only [hq]) hB hA hD hC h D3 C3 B3
  · exact build A B C D hq hA hB hC hD h C3 D3 A3
  · exact build A B D C (by linarith only [hq]) hA hB hD hC h D3 C3 A3
  · exact build A C D B (by linarith only [hq]) hA hC hD hB h D3 B3 A3

/-- Quaternion conjugation gives integral similitudes of x²+3y²+24z². -/
theorem quaternion_action (a b c d x y z : ℤ) :
    ((a^2+2*b^2-3*c^2-6*d^2)*x+6*(2*b*d-a*c)*y+24*(b*c+a*d)*z)^2 +
    3*(2*(2*b*d+a*c)*x+(a^2-2*b^2-3*c^2+6*d^2)*y+8*(3*d*c-a*b)*z)^2 +
    24*((b*c-a*d)*x+(3*d*c+a*b)*y+(a^2-2*b^2+3*c^2-6*d^2)*z)^2 =
    (a^2+2*b^2+3*c^2+6*d^2)^2*(x^2+3*y^2+24*z^2) := by ring

/-- Either sign of an unrestricted pentagonal coordinate can be repaired at a
scale that admits a quaternion with negative first diagonal entry. -/
theorem quaternion_scale (n m s : ℕ) (hs : 6*n+1=s^2*(6*m+1))
    (e : ℤ) (he : e^2=1) (he6 : (e*(s:ℤ))%6=1)
    (a b c d : ℤ) (hQ : a^2+2*b^2+3*c^2+6*d^2=(s:ℤ))
    (hA : a^2+2*b^2<3*c^2+6*d^2) : 0 < OeisA240088.a n := by
  obtain ⟨x,y,z,hq,hx⟩ := signed_representation m
  let X := e*x
  have hX : X^2=x^2 := by simp [X,mul_pow,he]
  have hxs : ((s:ℤ)*X)%6=5 := by
    rw [show (s:ℤ)*X=e*(s:ℤ)*x by dsimp [X]; ring,Int.mul_emod,he6,hx]
    decide
  have hscale : 6*(n:ℤ)+1=(s:ℤ)^2*(6*(m:ℤ)+1) := by exact_mod_cast hs
  by_cases h : 0≤X
  · apply insert_witness n ((s:ℤ)*X) ((s:ℤ)*y) ((s:ℤ)*z) _ hxs
    · have hh := mul_nonneg (Nat.cast_nonneg (α:=ℤ) s) h
      omega
    · simp only [mul_pow,hX]
      linear_combination (s:ℤ)^2*hq - 4*hscale
  let A := a^2+2*b^2-3*c^2-6*d^2
  let B := 2*b*d-a*c
  let C := b*c+a*d
  have chooseSign (k v : ℤ) : ∃ V : ℤ, V^2=v^2 ∧ 0≤k*V := by
    by_cases pos : 0≤k*v
    · exact ⟨v,rfl,pos⟩
    · exact ⟨-v,by simp,by rw [mul_neg]; omega⟩
  obtain ⟨Y,hY,hy⟩ := chooseSign B y
  obtain ⟨Z,hZ,hz⟩ := chooseSign C z
  apply insert_witness n (A*X+6*B*Y+24*C*Z)
    (2*(2*b*d+a*c)*X+(a^2-2*b^2-3*c^2+6*d^2)*Y+8*(3*d*c-a*b)*Z)
    ((b*c-a*d)*X+(3*d*c+a*b)*Y+(a^2-2*b^2+3*c^2-6*d^2)*Z)
  · dsimp [A,B,C]
    rw [quaternion_action,hQ,hX,hY,hZ,hq]
    linear_combination -4*hscale
  · have H : A=(s:ℤ)-6*(c^2+2*d^2) := by dsimp [A]; linarith only [hQ]
    have H' : A*X+6*B*Y+24*C*Z=(s:ℤ)*X+6*(B*Y+4*C*Z-(c^2+2*d^2)*X) := by
      rw [H]; ring
    rw [H',Int.add_emod]
    simp [hxs]
  · have ha : A≤0 := by dsimp [A]; linarith only [hA]
    have hh := mul_nonneg_of_nonpos_of_nonpos ha (show X≤0 by omega)
    linarith only [hh,hy,hz]

/-- Every square divisor with root congruent to one modulo six gives
an unconditional ordinary-pentagonal representation. -/
theorem scale_one_mod_six (n m s : ℕ) (hs : 6*n+1=s^2*(6*m+1))
    (hgt : 1<s) (hmod : s%6=1) : 0 < OeisA240088.a n := by
  obtain ⟨a,b,c,d,hn,hd⟩ := dominant_quaternion s hgt hmod
  exact quaternion_scale n m s hs 1 (by decide) (by simp; omega) a b c d hn hd
theorem three_squares_of_squarefree
    (T : ∀ m : ℕ, Squarefree m →
      (m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) → (∃ x y z : ℕ, x^2+y^2+z^2=m)) :
    ∀ k : ℕ, (k % 8 = 1 ∨ k % 8 = 2 ∨ k % 8 = 3 ∨ k % 8 = 5 ∨ k % 8 = 6) → (∃ x y z : ℕ, x^2+y^2+z^2=k) := by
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
    (h8 : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6) : (∃ x y z : ℕ, x^2+y^2+z^2=m) := by
  have hm0 : 0 < m := by omega
  have hcases : m % 4 = 1 ∨ m % 4 = 2 ∨ m % 8 = 3 := by omega
  rcases hcases with h | h | h
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_one m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_two m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb
  · obtain ⟨Q, b, c, hQ0, hQm, hQ, hb⟩ := exists_aux_three m h
    exact three_squares_core m Q b c hm0 hQ0 hm hQm hQ hb


/-- With a small first coordinate, a three-square representation of the
remainder with matching parities can be converted into a dominant quaternion. -/
private theorem dominant_from_three (s u : ℕ) (hs : 2000 < s) (hu : u≤9)
    (hu3 : u%3=0) (h5 : s%6=5) (A B C : ℕ)
    (hq : u^2+A^2+B^2+C^2=s) (hpar : A%2=B%2 ∧ A%2=C%2) :
    ∃ a b c d : ℤ, a^2+2*b^2+3*c^2+6*d^2=(s:ℤ) ∧ a^2+2*b^2<3*c^2+6*d^2 := by
  have hmod (v : ℕ) : v^2%3=if v%3=0 then 0 else 1 := by
    have H : v%3=0 ∨ v%3=1 ∨ v%3=2 := by omega
    rcases H with h|h|h <;> simp [Nat.pow_mod,h]
  have hU : u^2%3=0 := by simp [hmod,hu3]
  have hS : s%3=2 := by omega
  have hm := congrArg (fun n : ℕ => n%3) hq
  have hA := hmod A
  have hB := hmod B
  have hC := hmod C
  have split : (A%3=0 ∧ B%3≠0 ∧ C%3≠0) ∨ (B%3=0 ∧ A%3≠0 ∧ C%3≠0) ∨
      (C%3=0 ∧ A%3≠0 ∧ B%3≠0) := by
    split_ifs at hA hB hC <;> omega
  have build (P B C : ℕ) (hP : P%3=0) (hB : B%3≠0) (hC : C%3≠0)
      (hp : P%2=B%2 ∧ B%2=C%2) (hq : u^2+P^2+B^2+C^2=s) :
      ∃ a b c d : ℤ, a^2+2*b^2+3*c^2+6*d^2=(s:ℤ) ∧ a^2+2*b^2<3*c^2+6*d^2 := by
    let X : ℤ := P
    let Y : ℤ := ((min B C : ℕ) : ℤ)
    let Z : ℤ := ((max B C : ℕ) : ℤ)
    have hYZ : Y≤Z := by dsimp [Y,Z]; exact_mod_cast (min_le_left B C).trans (le_max_left B C)
    have hX : 0≤X := Nat.cast_nonneg _
    have hY : 0<Y := by dsimp [Y]; exact_mod_cast (show 0 < min B C by simp only [lt_min_iff]; omega)
    have hZ : 0<Z := hY.trans_le hYZ
    have hU : (u:ℤ)^2≤81 := by
      have H : (u:ℤ)≤9 := by exact_mod_cast hu
      nlinarith only [mul_nonneg (sub_nonneg.mpr H) (show 0≤9+(u:ℤ) by positivity)]
    have hswap : Y^2+Z^2=(B:ℤ)^2+(C:ℤ)^2 := by
      rcases le_total B C with h|h <;> simp [Y,Z,h,add_comm]
    have norm : (u:ℤ)^2+X^2+Y^2+Z^2=(s:ℤ) := by
      have HH : (u:ℤ)^2+(P:ℤ)^2+(B:ℤ)^2+(C:ℤ)^2=(s:ℤ) := by exact_mod_cast hq
      dsimp [X]
      linarith only [HH,hswap]
    have hdom : (u:ℤ)^2 < Z^2+2*X*Y := by
      by_contra! bad
      have hn := mul_nonneg hX hY.le
      have hZ9 : Z≤9 := by nlinarith only [hU,bad,hn,sq_nonneg (Z-10)]
      have hXY : X≤40 := by
        have H := mul_nonneg hX (show 0≤Y-1 by omega)
        nlinarith only [hU,bad,sq_nonneg Z,H]
      have ub (v c : ℤ) (h : 0≤v) (hc : v≤c) : v^2≤c^2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hc) (show 0≤c+v by omega)]
      have HX := ub X 40 hX hXY
      have HY := ub Y 9 hY.le (hYZ.trans hZ9)
      have HZ := ub Z 9 hZ.le hZ9
      omega
    have px : X%3=0 := by dsimp [X]; omega
    have py : Y%3≠0 := by
      dsimp [Y]
      rcases le_total B C with h|h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]; omega
    have pz : Z%3≠0 := by
      dsimp [Z]
      rcases le_total B C with h|h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega
    have pxy : X%2=Y%2 := by rcases le_total B C with h|h <;> dsimp [X,Y] <;> simp [h] <;> omega
    obtain ⟨V,hV,hV3⟩ : ∃ V : ℤ, V^2=Z^2 ∧ (X+Y+V)%3=0 := by
      by_cases H : (X+Y+Z)%3=0
      · exact ⟨Z,rfl,H⟩
      · refine ⟨-Z,by simp,?_⟩
        have hy : Y%3=1 ∨ Y%3=2 := by omega
        have hz : Z%3=1 ∨ Z%3=2 := by omega
        rcases hy with hy|hy <;> rcases hz with hz|hz <;> omega
    let b := (X-Y)/2
    let c := (X+Y+V)/3
    let d := (X+Y-2*V)/6
    have hb : 2*b=X-Y := by dsimp [b]; omega
    have hc : 3*c=X+Y+V := by dsimp [c]; omega
    have hd : 6*d=X+Y-2*V := by dsimp [d]; omega
    have ex : X=b+c+d := by omega
    have ey : Y= -b+c+d := by omega
    have ev : V=c-2*d := by omega
    have he : (u:ℤ)^2+X^2+Y^2+V^2=(s:ℤ) := by rw [hV]; exact norm
    have he' : (u:ℤ)^2 < V^2+2*X*Y := by rwa [hV]
    rw [ex,ey,ev] at he he'
    exact ⟨u,b,c,d,by linear_combination he,by linarith only [he']⟩
  rcases split with ⟨ha,hb,hc⟩|⟨hb,ha,hc⟩|⟨hc,ha,hb⟩
  · exact build A B C ha hb hc (by omega) hq
  · exact build B A C hb ha hc (by omega) (by omega)
  · exact build C A B hc ha hb (by omega) (by omega)
/-- A multiple of three of size at most nine makes the remaining ternary
problem admissible for the three-square theorem, with common parities. -/
private theorem dominant_five_large (s : ℕ) (hs : 2000<s) (h5 : s%6=5) :
    ∃ a b c d : ℤ, a^2+2*b^2+3*c^2+6*d^2=(s:ℤ) ∧ a^2+2*b^2<3*c^2+6*d^2 := by
  have data : ∃ u v k : ℕ, u≤9 ∧ u%3=0 ∧ s=u^2+v^2*k ∧
      (v=2 ∨ (v=1 ∧ k%8=3)) ∧ (k%8=1 ∨ k%8=2 ∨ k%8=3 ∨ k%8=5 ∨ k%8=6) := by
    by_cases h : s%8=3
    · exact ⟨0,1,s,by decide,by decide,by simp,Or.inr ⟨rfl,h⟩,by omega⟩
    by_cases j : s%8=7
    · refine ⟨6,1,s-36,by decide,by decide,?_,Or.inr ⟨rfl,by omega⟩,by omega⟩
      norm_num; omega
    by_cases g : s%16=9 ∨ s%32=5
    · refine ⟨9,2,(s-81)/4,by decide,by decide,?_,Or.inl rfl,?_⟩ <;> norm_num <;> omega
    · refine ⟨3,2,(s-9)/4,by decide,by decide,?_,Or.inl rfl,?_⟩ <;> norm_num <;> omega
  obtain ⟨u,v,k,hu,hu3,he,hv,h8⟩ := data
  obtain ⟨a,b,c,hq⟩ := three_squares_of_squarefree three_squares_squarefree k h8
  have hnorm : u^2+(v*a)^2+(v*b)^2+(v*c)^2=s := by rw [he,← hq]; ring
  apply dominant_from_three s u hs hu hu3 h5 _ _ _ hnorm
  rcases hv with rfl|⟨rfl,hv⟩
  · omega
  simp only [one_mul]
  have mod4 (x : ℕ) : x^2%4=x%2 := by
    have H : x%4=0 ∨ x%4=1 ∨ x%4=2 ∨ x%4=3 := by omega
    rw [Nat.pow_mod]
    rcases H with h|h|h|h <;> rw [h] <;> norm_num <;> omega
  have ha := mod4 a
  have hb := mod4 b
  have hc := mod4 c
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Explicit witnesses for the bounded initial interval in the scale lemma. -/
private theorem dominant_five_small (s : ℕ) (hs : s≤2000) (h5 : s%6=5) :
    ∃ a b c d : ℤ, a^2+2*b^2+3*c^2+6*d^2=(s:ℤ) ∧ a^2+2*b^2<3*c^2+6*d^2 := by
  let table : Array (ℕ × ℕ × ℕ × ℕ) := #[
    (0,1,1,0),(0,1,1,1),(0,2,1,1),(3,1,2,0),(0,1,3,0),(0,1,3,1),(0,2,3,1),
    (3,1,2,2),(0,1,3,2),(0,1,1,3),(0,2,1,3),(3,2,4,1),(0,1,5,0),(0,1,5,1),
    (0,2,5,1),(3,4,4,1),(0,1,5,2),(0,2,5,2),(0,4,5,1),(3,1,6,0),(0,1,3,4),
    (0,1,5,3),(0,2,5,3),(3,1,6,2),(0,1,7,0),(0,1,7,1),(0,2,7,1),(3,2,0,5),
    (0,1,7,2),(0,1,3,5),(0,2,3,5),(3,4,0,5),(0,5,7,0),(0,1,7,3),(0,2,7,3),
    (3,1,6,4),(0,1,1,6),(0,1,5,5),(0,2,5,5),(3,1,2,6),(0,1,9,0),(0,1,9,1),
    (0,2,9,1),(3,2,8,3),(0,1,9,2),(0,2,9,2),(0,4,9,1),(3,4,8,3),(0,1,5,6),
    (0,1,9,3),(0,2,9,3),(3,1,10,0),(0,5,9,2),(0,1,3,7),(0,2,3,7),(3,1,10,2),
    (0,1,9,4),(0,2,9,4),(0,4,3,7),(3,2,8,5),(0,1,11,0),(0,1,11,1),(0,2,11,1),
    (3,4,8,5),(0,1,11,2),(0,1,9,5),(0,2,9,5),(3,1,10,4),(0,1,3,8),(0,1,11,3),
    (0,2,11,3),(3,7,10,2),(0,5,11,2),(0,1,7,7),(0,2,7,7),(3,2,12,1),(0,1,11,4),
    (0,2,11,4),(0,4,7,7),(3,4,12,1),(0,7,11,2),(0,1,1,9),(0,2,1,9),(3,1,6,8),
    (0,1,13,0),(0,1,13,1),(0,2,13,1),(3,1,10,6),(0,1,13,2),(0,1,9,7),(0,2,9,7),
    (3,2,4,9),(0,5,13,0),(0,1,13,3),(0,2,13,3),(3,4,4,9),(0,1,11,6),(0,2,11,6),
    (0,4,13,3),(3,1,14,0),(0,1,13,4),(0,2,13,4),(0,8,1,9),(3,1,14,2),(0,1,9,8),
    (0,1,7,9),(0,2,7,9),(3,5,14,0),(0,5,13,4),(0,1,13,5),(0,2,13,5),(3,5,14,2),
    (0,1,15,0),(0,1,15,1),(0,2,15,1),(3,1,14,4),(0,1,15,2),(0,2,15,2),(0,4,15,1),
    (3,1,6,10),(0,1,13,6),(0,1,15,3),(0,2,15,3),(3,2,12,7),(0,1,11,8),(0,1,3,11),
    (0,2,3,11),(3,4,12,7),(0,1,15,4),(0,2,15,4),(0,4,3,11),(3,2,16,1),(0,5,11,8),
    (0,1,13,7),(0,2,13,7),(3,1,14,6),(0,5,15,4),(0,1,15,5),(0,2,15,5),(3,2,16,3),
    (0,1,9,10),(0,1,11,9),(0,2,11,9),(3,4,16,3),(0,1,17,0),(0,1,17,1),(0,2,17,1),
    (3,1,2,12),(0,1,17,2),(0,2,17,2),(0,4,17,1),(3,1,10,10),(0,5,17,0),(0,1,17,3),
    (0,2,17,3),(3,2,16,5),(0,1,5,12),(0,2,5,12),(0,4,17,3),(3,4,16,5),(0,1,17,4),
    (0,1,15,7),(0,2,15,7),(3,1,18,0),(0,5,5,12),(0,1,13,9),(0,2,13,9),(3,1,18,2),
    (0,1,7,12),(0,1,17,5),(0,2,17,5),(3,2,0,13),(0,7,5,12),(0,1,3,13),(0,2,3,13),
    (3,4,0,13),(0,1,15,8),(0,2,15,8),(0,4,3,13),(3,1,18,4),(0,1,19,0),(0,1,19,1),
    (0,2,19,1),(3,4,16,7),(0,1,19,2),(0,2,19,2),(0,4,19,1),(3,5,18,4),(0,5,19,0),
    (0,1,19,3),(0,2,19,3),(3,8,0,13),(0,5,19,2),(0,1,17,7),(0,2,17,7),(3,1,10,12),
    (0,1,19,4),(0,2,19,4),(0,4,17,7),(3,1,18,6),(0,1,3,14),(0,2,3,14),(0,8,19,1),
    (3,2,20,1),(0,1,11,12),(0,1,19,5),(0,2,19,5),(3,4,20,1),(0,1,17,8),(0,1,9,13),
    (0,2,9,13),(3,2,20,3),(0,1,15,10),(0,2,15,10),(0,4,9,13),(3,1,6,14),(0,1,19,6),
    (0,2,19,6),(0,14,17,3),(3,11,18,4),(0,1,21,0),(0,1,21,1),(0,2,21,1),(3,5,6,14),
    (0,1,21,2),(0,1,17,9),(0,2,17,9),(3,1,18,8),(0,1,13,12),(0,1,21,3),(0,2,21,3),
    (3,4,20,5),(0,5,21,2),(0,1,15,11),(0,2,15,11),(3,2,4,15),(0,1,21,4),(0,1,5,15),
    (0,2,5,15),(3,4,4,15),(0,7,21,2),(0,4,21,4),(0,4,5,15),(3,1,22,0),(0,1,19,8),
    (0,1,21,5),(0,2,21,5),(3,1,22,2),(0,11,17,8),(0,1,7,15),(0,2,7,15),(3,2,20,7),
    (0,5,19,8),(0,1,13,13),(0,2,13,13),(3,4,20,7),(0,1,21,6),(0,2,21,6),(0,4,13,13),
    (3,1,22,4),(0,1,3,16),(0,1,19,9),(0,2,19,9),(3,1,18,10),(0,1,23,0),(0,1,23,1),
    (0,2,23,1),(3,5,22,4),(0,1,23,2),(0,1,21,7),(0,2,21,7),(3,5,18,10),(0,5,23,0),
    (0,1,23,3),(0,2,23,3),(3,1,6,16),(0,5,23,2),(0,5,21,7),(0,4,23,3),(3,1,22,6),
    (0,1,23,4),(0,1,15,13),(0,2,15,13),(3,2,20,9),(0,1,21,8),(0,1,11,15),(0,2,11,15),
    (3,4,20,9),(0,1,17,12),(0,1,23,5),(0,2,23,5),(3,2,24,1),(0,5,21,8),(0,1,3,17),
    (0,2,3,17),(3,1,14,14),(0,1,9,16),(0,2,9,16),(0,4,3,17),(3,2,24,3),(0,1,23,6),
    (0,1,21,9),(0,2,21,9),(3,4,24,3),(0,5,9,16),(0,4,23,6),(0,4,21,9),(3,1,22,8),
    (0,1,15,14),(0,1,13,15),(0,2,13,15),(3,7,14,14),(0,1,25,0),(0,1,25,1),(0,2,25,1),
    (3,2,24,5),(0,1,25,2),(0,2,25,2),(0,4,25,1),(3,4,24,5),(0,1,21,10),(0,1,25,3),
    (0,2,25,3),(3,2,20,11),(0,1,19,12),(0,2,19,12),(0,4,25,3),(3,1,2,18),(0,1,25,4),
    (0,1,9,17),(0,2,9,17),(3,10,24,3),(0,5,19,12)]
  have checked : ∀ i : Fin 333,
      let (a,b,c,d) := table[i.val]!
      a^2+2*b^2+3*c^2+6*d^2=6*i.val+5 ∧ a^2+2*b^2<3*c^2+6*d^2 := by decide
  let i : Fin 333 := ⟨s/6,by omega⟩
  have hi : 6*i.val+5=s := by dsimp [i]; omega
  obtain ⟨a,b,c,d,H⟩ : ∃ a b c d : ℕ, table[i.val]! = (a,b,c,d) := by
    obtain ⟨a,b,c,d⟩ := table[i.val]!
    exact ⟨a,b,c,d,rfl⟩
  have done := checked i
  rw [H] at done
  change a^2+2*b^2+3*c^2+6*d^2=6*i.val+5 ∧ a^2+2*b^2<3*c^2+6*d^2 at done
  rw [hi] at done
  exact ⟨a,b,c,d,by exact_mod_cast done.1,by exact_mod_cast done.2⟩
/-- Multiplication in the two invertible residue classes modulo six. -/
private theorem unit_residues (a b : ℕ) (h : (a*b)%6=1 ∨ (a*b)%6=5) :
    (a%6=1 ∨ a%6=5) ∧ (b%6=1 ∨ b%6=5) := by
  rw [Nat.mul_mod] at h
  have ha := Nat.mod_lt a (by decide : 0<6)
  have hb := Nat.mod_lt b (by decide : 0<6)
  generalize a%6=x at h ha ⊢
  generalize b%6=y at h hb ⊢
  interval_cases x <;> interval_cases y <;> first | decide | norm_num at h

/-- Every nonsquarefree value of 6n+1 has a representation with a
nonnegative pentagonal index, without a hypothesis on its squarefree part. -/
theorem nonsquarefree_represented (n : ℕ) (h : ¬ Squarefree (6*n+1)) :
    0 < OeisA240088.a n := by
  obtain ⟨r,s,he,hr⟩ := Nat.sq_mul_squarefree (6*n+1)
  have hs : 1<s := by
    by_contra! small
    interval_cases s <;> simp_all
  have hm : (s^2*r)%6=1 := by rw [he]; omega
  have hunit := (unit_residues s (s*r) (Or.inl (by rwa [← mul_assoc,← pow_two]))).1
  have hs2 : s^2%6=1 := by rcases hunit with e|e <;> simp [Nat.pow_mod,e]
  have hr6 : r%6=1 := by rw [Nat.mul_mod,hs2] at hm; simpa using hm
  let m := r/6
  have he' : 6*n+1=s^2*(6*m+1) := by
    have hr' : r=6*m+1 := by dsimp [m]; omega
    calc
      6*n+1=s^2*r := he.symm
      _=s^2*(6*m+1) := by rw [hr']
  rcases hunit with h1|h5
  · exact scale_one_mod_six n m s he' hs h1
  · obtain ⟨a,b,c,d,hn,hd⟩ :
        ∃ a b c d : ℤ, a^2+2*b^2+3*c^2+6*d^2=(s:ℤ) ∧ a^2+2*b^2<3*c^2+6*d^2 := by
      by_cases hle : s≤2000
      · exact dominant_five_small s hle h5
      · exact dominant_five_large s (by omega) h5
    exact quaternion_scale n m s he' (-1) (by decide) (by simp; omega) a b c d hn hd
/-- Represent the squarefree elements congruent to one modulo six that cannot
be factored into two smaller elements of that residue class. -/
def H1 : Prop := ∀ m : ℕ, m%6=1 → Squarefree m →
    (m.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p%6=5 ∧ q%6=5 ∧ m=p*q) →
    ∃ x y z : ℤ, x^2+3*y^2+24*z^2=4*(m:ℤ) ∧ x%6=5 ∧ -1≤x

/-- Compose ordinary-pentagonal representations at coprime squarefree
arguments in the residue class one modulo six. -/
def H2 : Prop := ∀ u v : ℕ, 1<u → 1<v → u%6=1 → v%6=1 →
    Squarefree u → Squarefree v → u.Coprime v →
    (∃ x y z : ℤ, x^2+3*y^2+24*z^2=4*(u:ℤ) ∧ x%6=5 ∧ -1≤x) →
    (∃ x y z : ℤ, x^2+3*y^2+24*z^2=4*(v:ℤ) ∧ x%6=5 ∧ -1≤x) →
    ∃ x y z : ℤ, x^2+3*y^2+24*z^2=4*(u:ℤ)*(v:ℤ) ∧ x%6=5 ∧ -1≤x

section

private theorem squarefree_representation (one : H1) (compose : H2)
    (m : ℕ) (hm6 : m%6=1) (hsq : Squarefree m) :
    ∃ x y z : ℤ, x^2+3*y^2+24*z^2=4*(m:ℤ) ∧ x%6=5 ∧ -1≤x := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m=1
    · subst m
      exact ⟨-1,1,0,by norm_num,by decide,by decide⟩
    by_cases prime : m.Prime
    · exact one m hm6 hsq (Or.inl prime)
    have join (u v : ℕ) (hu : 1<u) (hv : 1<v) (hU : u%6=1) (hV : v%6=1) (hm : m=u*v) :
        ∃ x y z : ℤ, x^2+3*y^2+24*z^2=4*(m:ℤ) ∧ x%6=5 ∧ -1≤x := by
      have sq := Nat.squarefree_mul_iff.mp (hm ▸ hsq)
      have lu : u < m := by
        rw [hm]
        simpa using Nat.mul_lt_mul_of_pos_left hv (by omega : 0<u)
      have lv : v < m := by
        rw [hm]
        simpa using Nat.mul_lt_mul_of_pos_right hu (by omega : 0<v)
      obtain ⟨x,y,z,he,hx,hb⟩ := compose u v hu hv hU hV sq.2.1 sq.2.2 sq.1
        (ih u lu hU sq.2.1) (ih v lv hV sq.2.2)
      exact ⟨x,y,z,by rw [hm]; push_cast; linarith only [he],hx,hb⟩
    obtain ⟨p,hp,t,hpt⟩ := Nat.exists_prime_and_dvd hm
    have ht1 : 1<t := by
      by_contra! H
      interval_cases t <;> simp_all
    have hp2 := hp.two_le
    have hmod : (p*t)%6=1 := by rwa [← hpt]
    obtain ⟨P,T⟩ := unit_residues p t (Or.inl hmod)
    rw [Nat.mul_mod] at hmod
    rcases P with P|P
    · exact join p t hp2 ht1 P (by simpa [P] using hmod) hpt
    have T' : t%6=5 := by rcases T with T|T <;> simp_all
    obtain ⟨q,hq,r,hqr⟩ := Nat.exists_prime_and_dvd (by omega : t≠1)
    have hq2 := hq.two_le
    have hmod' : (q*r)%6=5 := by rwa [← hqr]
    obtain ⟨Q,R⟩ := unit_residues q r (Or.inr hmod')
    rw [Nat.mul_mod] at hmod'
    have hr0 : 0<r := by rcases R with R|R <;> omega
    rcases Q with Q|Q
    · have R' : r%6=5 := by simpa [Q] using hmod'
      exact join q (p*r) hq2 (by nlinarith only [hp2,hr0,Nat.mul_le_mul_left p hr0])
        Q (by rw [Nat.mul_mod,P,R']) (by rw [hpt,hqr]; ring)
    have R' : r%6=1 := by rcases R with R|R <;> simp_all
    by_cases r1 : r=1
    · have e : m=p*q := by simp [hpt,hqr,r1]
      exact one m hm6 hsq (Or.inr ⟨p,q,hp,hq,P,Q,e⟩)
    · exact join (p*q) r (by nlinarith only [hp2,hq2,Nat.mul_le_mul_left p hq2])
        (by omega) (by rw [Nat.mul_mod,P,Q]) R' (by rw [hpt,hqr,mul_assoc])

end

theorem main : H1 → H2 → type_of% @OeisA240088.conjecture := by
  intro one compose n
  by_cases h : Squarefree (6*n+1)
  · obtain ⟨x,y,z,he,hx,hb⟩ := squarefree_representation one compose (6*n+1) (by omega) h
    push_cast at he
    exact insert_witness n x y z (by linarith only [he]) hx hb
  · exact nonsquarefree_represented n h

end OMA.R_OeisA240088_conjecture_R3

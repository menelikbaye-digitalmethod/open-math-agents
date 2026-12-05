import OMAReductions.R_mo_302465_R1
import Mathlib

/-!
# Squarefree residual cases of Sun's four-square conjecture
Integer rotations give w²+32y²+32z² for m²q whenever q ≡ 1 modulo 8
and m is 9, 15, 21 or 35. Thus x=4 settles four infinite progressions
n ≡ 1 modulo 8 with n ≡ 16 modulo m². The same conclusion holds for
every product m = p*q where p is three modulo four and q is any odd
integer greater than one. Removing square factors of n and sums of two squares
leaves the following two primitive input classes. The Legendre portion
reuses the project's verified proof of mo-302465.R1.H1 (PR #67827).
The two separately proposed reductions address the same residual class.
PR #124056 fixes x=4 except for three explicit inputs. Here the remaining
inputs retain every possible x, and the rotation certificates settle
infinite classes directly.
Source: https://mathoverflow.net/questions/302465
Credit: @jh005479-sudo, with the Legendre proof credited in its source below.
-/

-- Port: Legendre three-square theorem from proofs/Erdos1107.erdos_1107.variants.two.R2.H1.lean
-- Step Erdos1107.erdos_1107.variants.two.R2.H1: Legendre's three-square theorem (sufficiency).
-- Reuses the squarefree three-square core (via Dirichlet and Minkowski) from the merged
-- proofs proofs/OeisA241898.conjecture_2.lean and proofs/oeis-a377224.R1.H1.lean, adding the
-- strong-induction 4^a reduction and n = 0 case for all natural numbers not of the form 4^a * (8*b + 7).

open MeasureTheory

namespace OMAmo302465R1H1Legendre



/-- Reduction of the three-square theorem to squarefree numbers. -/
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
    (hb : (Q : ℤ) * h = b ^ 2 + m) : (∃ x y z : ℕ, x^2+y^2+z^2=m) := by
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



/-- Full sufficiency of Legendre's three-square theorem for all `n : ℕ`. -/
theorem legendre_three_squares :
    ∀ n : ℕ, (∀ a b : ℕ, n ≠ 4 ^ a * (8 * b + 7)) → (∃ x y z : ℕ, x^2+y^2+z^2=n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hne
    rcases n.eq_zero_or_pos with rfl | hpos
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : 4 ∣ n
    · obtain ⟨m, rfl⟩ := h4
      have hm_lt : m < 4 * m := by omega
      have hm_ne : ∀ a b : ℕ, m ≠ 4 ^ a * (8 * b + 7) := by
        intro a b hm
        apply hne (a + 1) b
        rw [hm, pow_succ]
        ring
      obtain ⟨x, y, z, hxyz⟩ := ih m hm_lt hm_ne
      exact ⟨2 * x, 2 * y, 2 * z, by linarith [hxyz]⟩
    · have hmod8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 6 := by
        have hnot4 : n % 4 ≠ 0 := fun h0 => h4 (Nat.dvd_of_mod_eq_zero h0)
        have hnot7 : n % 8 ≠ 7 := by
          intro h7
          apply hne 0 (n / 8)
          simp only [pow_zero, one_mul]
          omega
        omega
      exact three_squares_of_squarefree three_squares_squarefree n hmod8

end OMAmo302465R1H1Legendre

namespace OMA.R_mo_302465_R1_H2_R2

def H1 : Prop := ∀ n b : ℕ, n=128*b+113 → Squarefree n →
    (¬ ∃ w x : ℤ, x ≠ 0 ∧ (n:ℤ)=w^2+x^2) →
    (∀ p q : ℕ, p%4=3 → 1<q → q%2=1 → ¬ (p*q)^2 ∣ n-16) →
    ∃ w x y z : ℤ, x ≠ 0 ∧ (n:ℤ)=w^2+x^2*(1+2*y^2+2*z^2)

def H2 : Prop := ∀ n a b : ℕ, 3 ≤ a → n=4^a*(8*b+7)+1 → Squarefree n →
    (¬ ∃ w x : ℤ, x ≠ 0 ∧ (n:ℤ)=w^2+x^2) →
    (∀ p q : ℕ, p%4=3 → 1<q → q%2=1 → ¬ (p*q)^2 ∣ n-16) →
    ∃ w x y z : ℤ, x ≠ 0 ∧ (n:ℤ)=w^2+x^2*(1+2*y^2+2*z^2)

section
private theorem strip_square (k s : Nat) (h : k^2*s % 8 = 1) : s%8=1 := by
  have tab : ∀ i j : Fin 8, (i.val^2*j.val)%8=1 → j.val=1 := by decide
  apply tab ⟨k%8,by omega⟩ ⟨s%8,by omega⟩
  dsimp
  rw [Nat.mul_mod, Nat.pow_mod] at h
  simpa only [Nat.mod_mul_mod] using h

private theorem three_residue (n : ℕ) (rn : n%8=1 ∨ n%8=3) :
    ∃ a b c : ℕ, a^2+b^2+c^2=n := by
  apply OMAmo302465R1H1Legendre.legendre_three_squares
  intro i j h
  cases i with
  | zero => simp at h; omega
  | succ i =>
    have hd : 4 ∣ n := ⟨4^i*(8*j+7),by rw [h,pow_succ]; ring⟩
    omega

private theorem signs {a : ℕ} (odd : a%2=1) : ∃ s : ℤ, (1+4*s)^2=(a:ℤ)^2 := by
  have odd' : (a:ℤ)%2=1 := by exact_mod_cast odd
  by_cases plus : (a:ℤ)%4=1
  · exact ⟨((a:ℤ)-1)/4,by rw [show 1+4*(((a:ℤ)-1)/4)=(a:ℤ) by omega]⟩
  · refine ⟨(-(a:ℤ)-1)/4,?_⟩
    rw [show 1+4*((-(a:ℤ)-1)/4)= -(a:ℤ) by omega]
    ring
private theorem pair {a b : ℤ} (h₁ : (a : ZMod 8)+b=0) (h₂ : (a : ZMod 8)-b=0) :
    a^2+b^2=32*((a+b)/8)^2+32*((a-b)/8)^2 := by
  have p := (ZMod.intCast_zmod_eq_zero_iff_dvd (a+b) 8).mp (by push_cast; exact h₁)
  have q := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) 8).mp (by push_cast; exact h₂)
  have ha : 8*((a+b)/8)=a+b := by omega
  have hb : 8*((a-b)/8)=a-b := by omega
  generalize (a+b)/8=g at *
  generalize (a-b)/8=k at *
  have ae : a=4*g+4*k := by omega
  have be : b=4*g-4*k := by omega
  rw [ae,be]; ring

private theorem mixed_triple (n : ℕ) (hn : n%4=1 ∨ n%4=2) :
    ∃ b c d : ℕ, b%2=1 ∧ d%2=0 ∧ b^2+c^2+d^2=n := by
  have ok : ∀ i j : ℕ, n ≠ 4^i*(8*j+7) := by
    intro i j eq
    cases i with
    | zero => simp at eq; omega
    | succ i =>
      have dv : 4 ∣ n := ⟨4^i*(8*j+7),by rw [eq,pow_succ]; ring⟩
      omega
  obtain ⟨x,y,z,sum⟩ := OMAmo302465R1H1Legendre.legendre_three_squares n ok
  have m (x : ℕ) : x ≡ x%4 [MOD 4] := by simp [Nat.ModEq]
  have eq := (((m x).pow 2).add ((m y).pow 2)).add ((m z).pow 2)
  rw [sum] at eq
  have tab : ∀ a b c : Fin 4, ((a.val^2+b.val^2+c.val^2)%4=1 ∨ (a.val^2+b.val^2+c.val^2)%4=2) →
      (a.val%2=1 ∧ c.val%2=0) ∨ (a.val%2=1 ∧ b.val%2=0) ∨
      (b.val%2=1 ∧ c.val%2=0) ∨ (b.val%2=1 ∧ a.val%2=0) ∨
      (c.val%2=1 ∧ a.val%2=0) ∨ (c.val%2=1 ∧ b.val%2=0) := by decide
  have cases := tab ⟨x%4,by omega⟩ ⟨y%4,by omega⟩ ⟨z%4,by omega⟩
  dsimp at cases
  change n%4= _ at eq
  specialize cases (by rwa [← eq])
  rcases cases with h|h|h|h|h|h
  · exact ⟨x,y,z,by omega,by omega,sum⟩
  · exact ⟨x,z,y,by omega,by omega,by linarith⟩
  · exact ⟨y,x,z,by omega,by omega,by linarith⟩
  · exact ⟨y,z,x,by omega,by omega,by linarith⟩
  · exact ⟨z,y,x,by omega,by omega,by linarith⟩
  · exact ⟨z,x,y,by omega,by omega,by linarith⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem products (p q n : ℕ) (hp : p%4=3) (gt : 1<q) (odd : q%2=1) (hn : n%8=1) :
    ∃ w y z : ℤ, ((p:ℤ)*q)^2*(n:ℤ)=w^2+32*y^2+32*z^2 := by
  let V (R : Type) := R × R × R
  let Q (R : Type) := R × R × R × R

  let len {R : Type} [CommRing R] (v : V R) := v.1^2+v.2.1^2+v.2.2^2
  let mass {R : Type} [CommRing R] (h : Q R) := h.1^2+h.2.1^2+h.2.2.1^2+h.2.2.2^2

  let rotate {R : Type} [CommRing R] (h : Q R) (v : V R) : V R :=
    let (a,b,c,d) := h
    let (x,y,z) := v
    ⟨(a^2+b^2-c^2-d^2)*x + 2*(b*c-a*d)*y + 2*(b*d+a*c)*z,
     2*(b*c+a*d)*x + (a^2-b^2+c^2-d^2)*y + 2*(c*d-a*b)*z,
     2*(b*d-a*c)*x + 2*(c*d+a*b)*y + (a^2-b^2-c^2+d^2)*z⟩


  let move {R : Type} [CommRing R] (k : Fin 4) (h : Q R) (v : V R) : V R :=
    match k with
    | 0 => ⟨mass h*v.1,mass h*v.2.1,mass h*v.2.2⟩
    | 1 => rotate h v
    | 2 => rotate ⟨h.1,h.2.1,h.2.2.1,-h.2.2.2⟩ v
    | 3 => rotate ⟨h.1,h.2.1,-h.2.2.1,h.2.2.2⟩ v

  have size_move (k : Fin 4) (h : Q ℤ) (v : V ℤ) :
      len (move k h v) = mass h ^ 2 * len v := by
    obtain ⟨a,b,c,d⟩ := h
    obtain ⟨x,y,z⟩ := v
    fin_cases k <;> dsimp [len,move,mass,rotate] <;> ring

  let rz (v : V ℤ) : V (ZMod 8) := ⟨v.1,v.2.1,v.2.2⟩
  let qz (v : Q ℤ) : Q (ZMod 8) := ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩

  have cast_move (k : Fin 4) (h : Q ℤ) (v : V ℤ) :
      rz (move k h v) = move k (qz h) (rz v) := by
    obtain ⟨a,b,c,d⟩ := h
    obtain ⟨x,y,z⟩ := v
    fin_cases k <;> simp [rz,qz,move,mass,rotate]

  let core {R : Type} [CommRing R] (j : Bool) : Q R := ⟨if j then 2 else 0,1,1,1⟩
  let liftQ (j : Bool) (s t u : ℤ) : Q ℤ := ⟨if j then 2 else 0,1+4*s,1+4*t,1+4*u⟩

  have residue_move (k : Fin 4) (j : Bool) (s t u : ℤ) (v : V (ZMod 8)) :
      move k (qz (liftQ j s t u)) v = move k (core j) v := by
    obtain ⟨x,y,z⟩ := v
    have eight : (8 : ZMod 8)=0 := by decide
    have sixteen : (16 : ZMod 8)=0 := by decide
    have thirtytwo : (32 : ZMod 8)=0 := by decide
    cases j <;> fin_cases k <;> apply Prod.ext
    all_goals try apply Prod.ext
    all_goals dsimp [qz,move,liftQ,core,rotate,mass]
    all_goals push_cast
    all_goals ring_nf
    all_goals simp only [eight,sixteen,thirtytwo,mul_zero,zero_mul,add_zero,zero_add,sub_zero,zero_sub,neg_zero]
    all_goals ring

  let ready (v : V (ZMod 8)) : Prop :=
    (v.2.1+v.2.2=0 ∧ v.2.1-v.2.2=0) ∨ (v.1+v.2.2=0 ∧ v.1-v.2.2=0) ∨
    (v.1+v.2.1=0 ∧ v.1-v.2.1=0)
  letI (v : V (ZMod 8)) : Decidable (ready v) := by dsimp only [ready]; infer_instance

  have table : ∀ j l : Bool, ∀ x y z : ZMod 8,
      len (x,y,z)=1 → ∃ i k : Fin 4, ready (move k (core l) (move i (core j) (x,y,z))) := by
    decide
  have factor (p : ℕ) (hp : p%4=3) :
      ∃ (j : Bool) (s t u : ℤ), mass (liftQ j s t u) = (p:ℤ) := by
    let j := decide (p%8=7)
    let n := p - (if j then 4 else 0)
    have hn : n%8=3 := by dsimp [n,j]; split <;> simp_all <;> omega
    obtain ⟨a,b,c,e⟩ := three_residue n (Or.inr hn)
    have table : ∀ a b c : Fin 4, (a.val^2+b.val^2+c.val^2)%4=3 →
        a.val%2=1 ∧ b.val%2=1 ∧ c.val%2=1 := by decide
    have rem : (a^2+b^2+c^2)%4=3 := by rw [e]; omega
    have reduce (x : ℕ) : x ≡ x%4 [MOD 4] := by simp [Nat.ModEq]
    have congr := (((reduce a).pow 2).add ((reduce b).pow 2)).add ((reduce c).pow 2)
    have odd := table ⟨a%4,by omega⟩ ⟨b%4,by omega⟩ ⟨c%4,by omega⟩
    dsimp at odd
    have threeOdds := odd (Eq.trans (Eq.symm congr) rem)
    obtain ⟨s,hs⟩ := signs (a:=a) (by omega)
    obtain ⟨t,ht⟩ := signs (a:=b) (by omega)
    obtain ⟨u,hu⟩ := signs (a:=c) (by omega)
    refine ⟨j,s,t,u,?_⟩
    dsimp [mass,liftQ]
    rw [hs,ht,hu]
    have sum : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2=(n:ℤ) := by exact_mod_cast e
    by_cases h : p%8=7
    · have E : j=true := by simp [j,h]
      have P : n+4=p := by dsimp [n]; rw [E]; simp; omega
      have P' : (n:ℤ)+4=p := by exact_mod_cast P
      rw [E]; norm_num; linarith
    · have E : j=false := by simp [j,h]
      have P : n=p := by simp [n,E]
      rw [E]; norm_num; rw [← P]; linarith
  have extract {v : V ℤ} (h : ready (rz v)) :
      ∃ w y z : ℤ, len v = w^2+32*y^2+32*z^2 := by
    obtain ⟨a,b,c⟩ := v
    dsimp [len,rz,ready] at *
    rcases h with h|h|h
    · exact ⟨a,(b+c)/8,(b-c)/8,by linarith [pair h.1 h.2]⟩
    · exact ⟨b,(a+c)/8,(a-c)/8,by linarith [pair h.1 h.2]⟩
    · exact ⟨c,(a+b)/8,(a-b)/8,by linarith [pair h.1 h.2]⟩
  let coreOdd {R : Type} [CommRing R] (j : Bool) : Q R := ⟨1,2,if j then 2 else 0,0⟩
  let liftOdd (j : Bool) (a b c d : ℤ) : Q ℤ :=
    ⟨1+4*a,2+4*b,(if j then 2 else 0)+4*c,4*d⟩
  let alt {R : Type} [CommRing R] (k : Fin 3) (h : Q R) (v : V R) : V R :=
    match k with
    | 0 => move 0 h v
    | 1 => move 1 h v
    | 2 => move 1 ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩ v

  have size_alt (k : Fin 3) (h : Q ℤ) (v : V ℤ) :
      len (alt k h v)= mass h ^ 2*len v := by
    fin_cases k
    · exact size_move 0 h v
    · exact size_move 1 h v
    · let t : Q ℤ := ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩
      calc
        len (move 1 t v) = mass t ^ 2*len v := size_move 1 t v
        _ = mass h ^ 2*len v := by dsimp [t,mass]; ring

  have cast_alt (k : Fin 3) (h : Q ℤ) (v : V ℤ) :
      rz (alt k h v)=alt k (qz h) (rz v) := by
    fin_cases k
    · exact cast_move 0 h v
    · exact cast_move 1 h v
    · exact cast_move 1 ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩ v

  have residue_alt (k : Fin 3) (j : Bool) (a b c d : ℤ) (v : V (ZMod 8)) :
      alt k (qz (liftOdd j a b c d)) v = alt k (coreOdd j) v := by
    obtain ⟨x,y,z⟩ := v
    have eight : (8 : ZMod 8)=0 := by decide
    have sixteen : (16 : ZMod 8)=0 := by decide
    have thirtytwo : (32 : ZMod 8)=0 := by decide
    have twentyfour : (24 : ZMod 8)=0 := by decide
    cases j <;> fin_cases k <;> apply Prod.ext
    all_goals try apply Prod.ext
    all_goals dsimp [alt,qz,move,liftOdd,coreOdd,rotate,mass]
    all_goals push_cast
    all_goals ring_nf
    all_goals simp only [eight,sixteen,twentyfour,thirtytwo,mul_zero,zero_mul,add_zero,zero_add,sub_zero,zero_sub,neg_zero]
    all_goals ring

  have odd_table : ∀ j l : Bool, ∀ x y z : ZMod 8, len (x,y,z)=1 →
      ∃ i : Fin 4, ∃ k : Fin 3, ready (alt k (coreOdd l) (move i (core j) (x,y,z))) := by
    decide
  have odd_factor (q : ℕ) (gt : 1<q) (cls : q%4=1) :
      ∃ (j : Bool) (a b c d : ℤ), mass (liftOdd j a b c d) = (q:ℤ) := by
    have decomp : ∃ (a : ℤ) (r : ℕ), (r%4=1 ∨ r%4=2) ∧
        (q:ℤ)=(1+4*a)^2+4*(r:ℤ) := by
      have cases : q%16=1 ∨ q%16=5 ∨ q%16=9 ∨ q%16=13 := by omega
      rcases cases with h|h|h|h
      · refine ⟨-1,(q-9)/4,Or.inr (by omega),?_⟩; norm_num; omega
      · refine ⟨0,(q-1)/4,Or.inl (by omega),?_⟩; norm_num; omega
      · refine ⟨0,(q-1)/4,Or.inr (by omega),?_⟩; norm_num; omega
      · refine ⟨-1,(q-9)/4,Or.inl (by omega),?_⟩; norm_num; omega
    obtain ⟨a,r,rem,E⟩ := decomp
    obtain ⟨b,c,d,hb,hd,sum⟩ := mixed_triple r rem
    let j := decide (c%2=1)
    refine ⟨j,a,((b:ℤ)-1)/2,(c:ℤ)/2,(d:ℤ)/2,?_⟩
    have B : 2+4*(((b:ℤ)-1)/2)=2*b := by omega
    have D : 4*((d:ℤ)/2)=2*d := by omega
    have C : (if j then 2 else 0)+4*((c:ℤ)/2)=2*c := by dsimp [j]; split <;> simp_all <;> omega
    dsimp only [liftOdd,mass]
    rw [B,C,D]
    have S : (b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2=(r:ℤ) := by exact_mod_cast sum
    linarith [E,S]
  by_cases hq : q%4=3
  ·
    obtain ⟨a,b,c,e⟩ := three_residue n (Or.inl hn)
    let v : V ℤ := ⟨a,b,c⟩
    have norm : len v = (n:ℤ) := by dsimp [len,v]; exact_mod_cast e
    have rem : (n:ZMod 8)=1 := by
      simpa using (ZMod.natCast_eq_natCast_iff' n 1 8).mpr (by simpa using hn)
    have cls : len (rz v)=1 := by
      calc
        len (rz v) = ((len v:ℤ):ZMod 8) := by simp [len,rz]
        _ = 1 := by rw [norm]; simpa using rem
    obtain ⟨j,s,t,u,hm⟩ := factor p hp
    obtain ⟨j',s',t',u',hm'⟩ := factor q hq
    obtain ⟨i,k,h⟩ := table j j' (rz v).1 (rz v).2.1 (rz v).2.2 cls
    let A := liftQ j s t u
    let B := liftQ j' s' t' u'
    let out := move k B (move i A v)
    have ok : ready (rz out) := by
      dsimp only [out]
      rw [cast_move,cast_move,residue_move,residue_move]
      exact h
    obtain ⟨w,y,z,o⟩ := extract ok
    refine ⟨w,y,z,?_⟩
    dsimp only [out] at o
    rw [size_move,size_move,hm,hm',norm] at o
    linarith only [o,show ((p:ℤ)*q)^2*(n:ℤ)=(q:ℤ)^2*((p:ℤ)^2*(n:ℤ)) by ring]

  obtain ⟨a,b,c,e⟩ := three_residue n (Or.inl hn)
  let v : V ℤ := ⟨a,b,c⟩
  have norm : len v = (n:ℤ) := by dsimp [len,v]; exact_mod_cast e
  have rem : (n:ZMod 8)=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff' n 1 8).mpr (by simpa using hn)
  have cls : len (rz v)=1 := by
    calc
      len (rz v) = ((len v:ℤ):ZMod 8) := by simp [len,rz]
      _ = 1 := by rw [norm]; simpa using rem
  obtain ⟨j,s,t,u,hm⟩ := factor p hp
  obtain ⟨l,A,B,C,D,hm'⟩ := odd_factor q gt (by omega)
  obtain ⟨i,k,h⟩ := odd_table j l (rz v).1 (rz v).2.1 (rz v).2.2 cls
  let r := liftQ j s t u
  let r' := liftOdd l A B C D
  let out := alt k r' (move i r v)
  have ok : ready (rz out) := by
    dsimp only [out]; rw [cast_alt,cast_move,residue_alt,residue_move]; exact h
  obtain ⟨w,y,z,o⟩ := extract ok
  refine ⟨w,y,z,?_⟩
  dsimp only [out] at o; rw [size_alt,size_move,hm,hm',norm] at o
  linarith only [o,show ((p:ℤ)*q)^2*(n:ℤ)=(q:ℤ)^2*((p:ℤ)^2*(n:ℤ)) by ring]

/-- An infinite set of progressions yielding x=4 in Sun's conjecture. -/
theorem families (p q n : ℕ) (hp : p%4=3) (gt : 1<q) (odd : q%2=1)
    (size : 16 ≤ n) (cls : n%8=1) (dv : (p*q)^2 ∣ n-16) :
    ∃ w y z : ℤ, (n:ℤ)=w^2+4^2*(1+2*y^2+2*z^2) := by
  obtain ⟨r,hr⟩ := dv
  have eq : n=(p*q)^2*r+16 := by omega
  have mod : (p*q)^2*r%8=1 := by omega
  have tab : ∀ i j : Fin 8, (i.val^2*j.val)%8=1 → j.val=1 := by decide
  have rr : r%8=1 := by
    apply tab ⟨(p*q)%8,by omega⟩ ⟨r%8,by omega⟩
    dsimp
    rw [Nat.mul_mod,Nat.pow_mod] at mod
    simpa only [Nat.mod_mul_mod] using mod
  obtain ⟨w,y,z,o⟩ := products p q r hp gt odd rr
  have E : (n:ℤ)=((p:ℤ)*q)^2*r+16 := by exact_mod_cast eq
  exact ⟨w,y,z,by linarith⟩

/-- The four progressions from the first version are immediate instances. -/
theorem four_progressions (i : Fin 4) {n : Nat} (hn : 16 ≤ n) (cls : n%8=1)
    (dv : ((![9,15,21,35] : Fin 4 → Nat) i)^2 ∣ n-16) :
    ∃ w y z : Int, (n:Int) = w^2 + 4^2*(1+2*y^2+2*z^2) := by
  fin_cases i
  · exact families 3 3 n (by decide) (by decide) (by decide) hn cls dv
  · exact families 3 5 n (by decide) (by decide) (by decide) hn cls dv
  · exact families 3 7 n (by decide) (by decide) (by decide) hn cls dv
  · exact families 7 5 n (by decide) (by decide) (by decide) hn cls dv

private theorem twoSquares {n : Nat} {w x : Int} (nx : x ≠ 0) (h : (n:Int)=w^2+x^2) : (∃ w x y z : Int, x ≠ 0 ∧ (n:Int)=w^2+x^2*(1+2*y^2+2*z^2)) :=
  ⟨w,x,0,0,nx,by simpa using h⟩

private theorem pair_same {a b : Int} (h : a%2=b%2) :
    ∃ y z : Int, 2*y^2+2*z^2=a^2+b^2 := by
  refine ⟨(a+b)/2,(a-b)/2,?_⟩
  have x : 2*((a+b)/2) = a+b := by omega
  have y : 2*((a-b)/2) = a-b := by omega
  generalize (a+b)/2 = u at *
  generalize (a-b)/2 = v at *
  have ae : a = u+v := by omega
  have be : b = u-v := by omega
  rw [ae,be]; ring

private theorem oneSquare {n : Nat} {a b c : Int} (sum : (n:Int)=1+a^2+b^2+c^2) : (∃ w x y z : Int, x ≠ 0 ∧ (n:Int)=w^2+x^2*(1+2*y^2+2*z^2)) := by
  by_cases ab : a%2=b%2
  · obtain ⟨y,z,p⟩ := pair_same ab
    exact ⟨c,1,y,z,by decide,by nlinarith⟩
  by_cases ac : a%2=c%2
  · obtain ⟨y,z,p⟩ := pair_same ac
    exact ⟨b,1,y,z,by decide,by nlinarith⟩
  obtain ⟨y,z,p⟩ := pair_same (show b%2=c%2 by omega)
  exact ⟨a,1,y,z,by decide,by nlinarith⟩

private theorem square_lift {s k : Nat} (positive : 0 < k) (hs : (∃ w x y z : Int, x ≠ 0 ∧ (s:Int)=w^2+x^2*(1+2*y^2+2*z^2))) : (∃ w x y z : Int, x ≠ 0 ∧ ((k^2*s):Int)=w^2+x^2*(1+2*y^2+2*z^2)) := by
  obtain ⟨w,x,y,z,hx,eq⟩ := hs
  refine ⟨(k:Int)*w,(k:Int)*x,y,z,mul_ne_zero (by exact_mod_cast positive.ne') hx,?_⟩
  push_cast; rw [eq]; ring

private theorem hard_size {a b n : Nat} (ha : 2 ≤ a) (h : n = 4^a*(8*b+7)+1) :
    16 ≤ n ∧ n%8 = 1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [Nat.pow_add] at h
  norm_num at h
  have pos : 0 < 4^j := Nat.pow_pos (by decide)
  have size : 0 < 4^j*(8*b+7) := Nat.mul_pos pos (by omega)
  have eq : n=16*(4^j*(8*b+7))+1 := by rw [h]; ring
  omega

/-- Reduction to squarefree inputs in the residual class. Square multiples
of the admissible products in n-16, and sums of two squares, are handled
unconditionally by explicit witnesses. -/
theorem reduce (base :
    ∀ n a b : Nat, 2 ≤ a → n=4^a*(8*b+7)+1 → Squarefree n →
      (¬ ∃ w x : Int, x ≠ 0 ∧ (n:Int)=w^2+x^2) →
      (∀ p q : ℕ, p%4=3 → 1<q → q%2=1 → ¬ (p*q)^2 ∣ n-16) → (∃ w x y z : Int, x ≠ 0 ∧ (n:Int)=w^2+x^2*(1+2*y^2+2*z^2))) : OMA.R_mo_302465_R1.H2 := by
  intro n hard
  obtain ⟨a,b,ha,eq⟩ := hard
  obtain ⟨size,cl⟩ := hard_size ha eq
  obtain ⟨s,k,sp,kp,ks,sf⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < n by omega)
  have sc := strip_square k s (by rwa [ks])
  rw [← ks]
  apply square_lift kp
  by_cases both : ∃ w x : Int, x ≠ 0 ∧ (s:Int)=w^2+x^2
  · obtain ⟨w,x,hx,he⟩ := both; exact twoSquares hx he
  by_cases bad : ∃ u v : Nat, s-1=4^u*(8*v+7)
  · obtain ⟨u,v,e⟩ := bad
    have high : 2 ≤ u := by
      by_contra hu
      have cases : u=0 ∨ u=1 := by omega
      rcases cases with rfl|rfl <;> norm_num at e <;> omega
    have se : s = 4^u*(8*v+7)+1 := by omega
    by_cases pairHit : ∃ p q : ℕ, p%4=3 ∧ 1<q ∧ q%2=1 ∧ (p*q)^2 ∣ s-16
    · obtain ⟨p,q,hp,gt,odd,dvd⟩ := pairHit
      obtain ⟨w,y,z,h⟩ := families p q s hp gt odd (hard_size high se).1 sc dvd
      exact ⟨w,4,y,z,by decide,h⟩
    · exact base s u v high se sf both (fun p q hp gt odd dvd => pairHit ⟨p,q,hp,gt,odd,dvd⟩)
  · obtain ⟨A,B,C,h⟩ := OMAmo302465R1H1Legendre.legendre_three_squares (s-1) (fun u v e => bad ⟨u,v,e⟩)
    have e : s=1+A^2+B^2+C^2 := by omega
    exact oneSquare (by exact_mod_cast e : (s:Int)=1+(A:Int)^2+(B:Int)^2+(C:Int)^2)


end

theorem main : H1 → H2 → OMA.R_mo_302465_R1.H2 := by
  intro small large
  apply reduce
  intro n a b le eq sf noSum missedProducts
  by_cases two : a=2
  · subst a
    exact small n b (by norm_num at eq; omega) sf noSum missedProducts
  · exact large n a b (by omega) eq sf noSum missedProducts

end OMA.R_mo_302465_R1_H2_R2

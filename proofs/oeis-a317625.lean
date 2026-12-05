import OMAStatements.S_oeis_a317625
import Mathlib

/-!
# OEIS A317625: a(n) = sum over k ≤ n of φ(⌊n/k⌋) is asymptotic to n log n / ζ(2)

Proof. Split k into k ≤ n^ε (trivial bound), n^ε < k ≤ √n and k > √n.
For k > √n group the k by m = ⌊n/k⌋; the sum becomes n ∑_{m ≤ √n} φ(m)/m² + O(n) = (c/2) n log n + o(n log n).
For n^ε < k ≤ √n write φ(m)/m = ∑_{d ∣ m} μ(d)/d, cut the divisors at d ≤ n^(1/16) with the divisor bound, and count
d ∣ ⌊n/k⌋ through 1/d − ψ(n/(dk)) + ψ(n/(dk) − 1/d) (ψ the centred sawtooth). On blocks N < k ≤ N + L with L ≍ θN the
sawtooth sums are small: ψ is pinched between difference quotients of the periodic Bernoulli function B₂, whose Fourier
series is truncated, and the exponential sums ∑ e(hT/k) are bounded by van der Corput's k-th derivative test.
The blocks are chained by strong induction.

Reused accepted lefttosolve code (Apache-2.0), unchanged except for being placed in one file:
- van der Corput's k-th derivative test (section `E67H2`, up to `vdc_kth_deriv_abs`):
  proofs/Erdos67.erdos_67.R1.H2.lean by @mattdorman
- the sawtooth envelope by Bernoulli difference quotients and the truncated Fourier series of B₂
  (`Erdos375Envelope`, `Erdos375Fourier`, `Erdos375Bernoulli`): proofs/Erdos375.erdos_375.variants.bounded_gap.lean,
  submitted by @stevenczp (see that file for the authors of the parts it reproduces)
- the divisor bound `DDP_H1.card_divisors_le_rpow`:
  proofs/DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.R1.H1.lean by @carterleffen
-/


-- ===== Common =====
/-! Common definitions for the proof of A317625. -/

namespace A317625

/-- The centred sawtooth `ψ(t) = {t} - 1/2`. -/
noncomputable def psi (t : ℝ) : ℝ := Int.fract t - 1 / 2

/-- `1/ζ(2) = 6/π²`. -/
noncomputable def c : ℝ := 6 / Real.pi ^ 2

lemma c_pos : 0 < c := by unfold c; positivity

lemma abs_psi_le (t : ℝ) : |psi t| ≤ 1 / 2 := by
  unfold psi
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  rw [abs_le]; constructor <;> linarith

end A317625

-- ===== VdC =====
/-! Van der Corput's k-th derivative test. Taken unchanged from the accepted lefttosolve proof
`proofs/Erdos67.erdos_67.R1.H2.lean` (lines 5–1429; credit in NOTICE). -/
namespace E67H2
open Finset (Icc Ico Ioc mem_Icc mem_Ico mem_Ioc mem_range mem_filter sum_le_sum sum_congr sum_nonneg sum_add_distrib sum_sub_distrib sum_const mul_sum sum_mul sum_filter sum_union card_le_card sum_eq_zero sum_comm sum_insert mem_insert mem_union sum_map sum_div prod_congr prod_le_prod disjoint_left sum_le_sum_of_subset_of_nonneg sum_mul_sq_le_sq_mul_sq single_le_sum Icc_eq_empty sum_empty sum_image sum_nbij sum_attach mem_attach card_le_univ mem_univ add_sum_erase ne_of_mem_erase filter_subset sum_eq_single prod_eq_one sum_filter_add_sum_filter_not card_le_one image_subset_iff)

section
open Filter Finset Complex Real MeasureTheory
open scoped BigOperators Topology
noncomputable def eUnit (u : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (u : ℂ))
lemma norm_eUnit (u : ℝ) : ‖eUnit u‖ = 1 := by
  unfold eUnit
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ)).re = 0 := by simp
  rw [hre, Real.exp_zero]
lemma eUnit_add (u v : ℝ) : eUnit (u + v) = eUnit u * eUnit v := by
  unfold eUnit
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma eUnit_sub (u v : ℝ) : eUnit (u - v) = eUnit u * star (eUnit v) := by
  unfold eUnit
  have hstar : star (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))) =
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (v : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal, map_ofNat, mul_comm, mul_left_comm]
  rw [hstar, ← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma eUnit_int_mul (m : ℤ) : eUnit (m : ℝ) = 1 := by
  unfold eUnit
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I m
lemma eUnit_neg (u : ℝ) : eUnit (-u) = star (eUnit u) := by
  have h := eUnit_sub 0 u
  simp only [zero_sub] at h
  have h0 : eUnit 0 = 1 := by unfold eUnit; simp
  rw [h0, one_mul] at h
  exact h
lemma sin_pi_ge_two_mul {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    2 * u ≤ Real.sin (Real.pi * u) := by
  have hpi : 0 ≤ Real.pi * u := by positivity
  have hpi2 : Real.pi * u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hsin := Real.mul_le_sin hpi hpi2
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have heq : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp [hpi_ne]
  linarith
lemma sin_pi_ge_two_min {u θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hu1 : θ ≤ u) (hu2 : u ≤ 1 - θ) :
    2 * θ ≤ Real.sin (Real.pi * u) := by
  by_cases hhalf : u ≤ 1 / 2
  · have h1 : Real.sin (Real.pi * θ) ≤ Real.sin (Real.pi * u) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    exact (sin_pi_ge_two_mul hθ0.le hθ1).trans h1
  · push Not at hhalf
    have h1u : 1 - u ≤ 1 / 2 := by linarith
    have h1u_ge : θ ≤ 1 - u := by linarith
    have hsym : Real.sin (Real.pi * u) = Real.sin (Real.pi * (1 - u)) := by
      have : Real.pi * u = Real.pi - Real.pi * (1 - u) := by ring
      rw [this, Real.sin_pi_sub]
    rw [hsym]
    have h1 : Real.sin (Real.pi * θ) ≤ Real.sin (Real.pi * (1 - u)) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
      · nlinarith [Real.pi_pos]
    exact (sin_pi_ge_two_mul hθ0.le hθ1).trans h1
lemma eUnit_sub_one_ne_zero {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : eUnit u - 1 ≠ 0 := by
  intro h
  have h1 : eUnit u = 1 := sub_eq_zero.mp h
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  unfold eUnit at h1
  rw [hexp, Complex.exp_mul_I] at h1
  have hre : Real.cos (2 * Real.pi * u) = 1 := by
    have h1' : Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * Complex.I) = 1 := by
      simpa [Complex.exp_mul_I] using h1
    have hre1 := congrArg Complex.re h1'
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre1
    exact hre1
  have hsin_half : Real.sin (Real.pi * u) = 0 := by
    have hcos := Real.cos_two_mul (Real.pi * u)
    have h2 : 2 * Real.pi * u = 2 * (Real.pi * u) := by ring
    rw [h2, hcos] at hre
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * u)
    nlinarith
  have hpos : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  linarith
lemma inv_eUnit_sub_one_eq {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (eUnit u - 1)⁻¹ = -(1 / 2 : ℂ) - Complex.I * ((Real.cos (Real.pi * u) / (2 * Real.sin (Real.pi * u)) : ℝ) : ℂ) := by
  have hsin_pos : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  refine inv_eq_of_mul_eq_one_right ?_
  have heu : eUnit u = (Real.cos (2 * Real.pi * u) : ℂ) + (Real.sin (2 * Real.pi * u) : ℂ) * Complex.I := by
    unfold eUnit
    have h : 2 * (Real.pi : ℂ) * Complex.I * (u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_mul_I]
    simp
  rw [heu]
  have h2u : 2 * Real.pi * u = 2 * (Real.pi * u) := by ring
  rw [h2u, Real.cos_two_mul, Real.sin_two_mul]
  set c : ℝ := Real.cos (Real.pi * u)
  set s : ℝ := Real.sin (Real.pi * u)
  have hsq : c ^ 2 + s ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq (Real.pi * u)]
  have hsqC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hsq
  have hsne : (s : ℂ) ≠ 0 := by exact_mod_cast hsin_pos.ne'
  have h1 : (((2 * c ^ 2 - 1 : ℝ) : ℂ) + ((2 * s * c : ℝ) : ℂ) * Complex.I - 1) =
      2 * (s : ℂ) * (-(s : ℂ) + (c : ℂ) * Complex.I) := by
    push_cast; linear_combination 2 * hsqC
  have h2 : (-(1 / 2 : ℂ) - Complex.I * ((c / (2 * s) : ℝ) : ℂ)) =
      (-(s : ℂ) - (c : ℂ) * Complex.I) / (2 * (s : ℂ)) := by
    push_cast; field_simp [hsne]
  have hcancel : 2 * (s : ℂ) * (-(s : ℂ) + (c : ℂ) * Complex.I) *
      ((-(s : ℂ) - (c : ℂ) * Complex.I) / (2 * (s : ℂ))) =
      (-(s : ℂ) + (c : ℂ) * Complex.I) * (-(s : ℂ) - (c : ℂ) * Complex.I) := by
    field_simp [hsne]
  rw [h1, h2, hcancel]
  linear_combination -(c : ℂ) ^ 2 * Complex.I_sq + hsqC
lemma norm_inv_eUnit_sub_one_le {u θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hu1 : θ ≤ u) (hu2 : u ≤ 1 - θ) :
    ‖(eUnit u - 1)⁻¹‖ ≤ 1 / (4 * θ) := by
  have hu0 : 0 < u := lt_of_lt_of_le hθ0 hu1
  have hu1' : u < 1 := lt_of_le_of_lt hu2 (by linarith)
  have hsin_ge : 2 * θ ≤ Real.sin (Real.pi * u) := sin_pi_ge_two_min hθ0 hθ1 hu1 hu2
  have hsin_pos : 0 < Real.sin (Real.pi * u) := lt_of_lt_of_le (by linarith) hsin_ge
  rw [inv_eUnit_sub_one_eq hu0 hu1']
  have hnorm_sq :
      ‖-(1 / 2 : ℂ) - Complex.I * ((Real.cos (Real.pi * u) / (2 * Real.sin (Real.pi * u)) : ℝ) : ℂ)‖ ^ 2 =
      (1 / (2 * Real.sin (Real.pi * u))) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, sub_self, Complex.sub_im, Complex.neg_im,
      Complex.div_ofNat_im, Complex.one_im, Complex.mul_im, one_mul, zero_add]
    have hsq := Real.sin_sq_add_cos_sq (Real.pi * u)
    field_simp [hsin_pos.ne']
    nlinarith [hsq]
  have hnorm :
      ‖-(1 / 2 : ℂ) - Complex.I * ((Real.cos (Real.pi * u) / (2 * Real.sin (Real.pi * u)) : ℝ) : ℂ)‖ =
      1 / (2 * Real.sin (Real.pi * u)) := by
    have hnn1 : 0 ≤ ‖-(1 / 2 : ℂ) - Complex.I * ((Real.cos (Real.pi * u) / (2 * Real.sin (Real.pi * u)) : ℝ) : ℂ)‖ :=
      norm_nonneg _
    have hnn2 : 0 ≤ 1 / (2 * Real.sin (Real.pi * u)) := by positivity
    nlinarith [hnorm_sq]
  rw [hnorm]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)
lemma cot_anti_on_Ioo {u v : ℝ} (hu0 : 0 < u) (huv : u ≤ v) (hv1 : v < 1) :
    Real.cos (Real.pi * v) / Real.sin (Real.pi * v) ≤
      Real.cos (Real.pi * u) / Real.sin (Real.pi * u) := by
  have hsu : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hsv : 0 < Real.sin (Real.pi * v) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [div_le_div_iff₀ hsv hsu]
  have hsub : Real.sin (Real.pi * v - Real.pi * u) =
      Real.sin (Real.pi * v) * Real.cos (Real.pi * u) -
      Real.cos (Real.pi * v) * Real.sin (Real.pi * u) := Real.sin_sub _ _
  have hnn : 0 ≤ Real.sin (Real.pi * v - Real.pi * u) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  linarith
lemma kusmin_landau_seq {N : ℕ} {f : ℕ → ℝ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (hmono : ∀ n, 1 ≤ n → n + 2 ≤ N → f (n + 1) - f n ≤ f (n + 2) - f (n + 1))
    (hbd : ∀ n, 1 ≤ n → n + 1 ≤ N → θ ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - θ) :
    ‖∑ n ∈ Icc 1 N, eUnit (f n)‖ ≤ 2 / θ := by
  by_cases hN : N ≤ 1
  · have hle : ‖∑ n ∈ Icc 1 N, eUnit (f n)‖ ≤ 1 := by
      calc ‖∑ n ∈ Icc 1 N, eUnit (f n)‖
          ≤ ∑ n ∈ Icc 1 N, ‖eUnit (f n)‖ := norm_sum_le _ _
        _ = (Icc 1 N).card := by simp [norm_eUnit]
        _ ≤ 1 := by
            have : (Icc 1 N).card ≤ 1 := by simp; omega
            exact_mod_cast this
    have h2 : (1 : ℝ) ≤ 2 / θ := by
      rw [le_div_iff₀ hθ0]; linarith
    linarith
  push Not at hN
  let u : ℕ → ℝ := fun n => f (n + 1) - f n
  let c : ℕ → ℂ := fun n => (eUnit (u n) - 1)⁻¹
  have hterm : ∀ n ∈ Icc 1 (N - 1),
      eUnit (f n) = c n * (eUnit (f (n + 1)) - eUnit (f n)) := by
    intro n hn
    rw [mem_Icc] at hn
    have hbu := hbd n hn.1 (by omega)
    have hne := eUnit_sub_one_ne_zero (lt_of_lt_of_le hθ0 hbu.1) (lt_of_le_of_lt hbu.2 (by linarith))
    have hdiff : eUnit (f (n + 1)) - eUnit (f n) = eUnit (f n) * (eUnit (u n) - 1) := by
      have hf : f (n + 1) = f n + u n := by dsimp [u]; ring
      rw [hf, eUnit_add]; ring
    rw [hdiff]
    dsimp [c]
    rw [mul_comm (eUnit (u n) - 1)⁻¹, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hsum_split : ∑ n ∈ Icc 1 N, eUnit (f n) =
      (∑ n ∈ Icc 1 (N - 1), eUnit (f n)) + eUnit (f N) := by
    have hN1 : 1 ≤ N := by omega
    have hIcc : Icc 1 N = insert N (Icc 1 (N - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp; omega), add_comm]
  have habel : ∑ n ∈ Icc 1 (N - 1), c n * (eUnit (f (n + 1)) - eUnit (f n)) =
      c (N - 1) * eUnit (f N) - c 1 * eUnit (f 1) +
        ∑ n ∈ Icc 1 (N - 2), (c n - c (n + 1)) * eUnit (f (n + 1)) := by
    have hN2 : 2 ≤ N := hN
    clear hterm hsum_split hmono hbd hN
    induction N, hN2 using Nat.le_induction with
    | base =>
      simp; ring
    | succ m hm ih =>
      have h1 : Icc 1 m = insert m (Icc 1 (m - 1)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have h2 : Icc 1 (m - 1) = insert (m - 1) (Icc 1 (m - 2)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      simp only [Nat.add_sub_cancel]
      rw [h1, sum_insert (by simp; omega), ih]
      have hsub : m + 1 - 2 = m - 1 := by omega
      rw [hsub, h2, sum_insert (by simp; omega)]
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1]
      ring
  have hsum_eq : ∑ n ∈ Icc 1 (N - 1), eUnit (f n) =
      c (N - 1) * eUnit (f N) - c 1 * eUnit (f 1) +
        ∑ n ∈ Icc 1 (N - 2), (c n - c (n + 1)) * eUnit (f (n + 1)) := by
    rw [sum_congr rfl hterm, habel]
  let cotF : ℕ → ℝ := fun n => Real.cos (Real.pi * u n) / (2 * Real.sin (Real.pi * u n))
  have hdiff_norm : ∀ n ∈ Icc 1 (N - 2),
      ‖(c n - c (n + 1)) * eUnit (f (n + 1))‖ = cotF n - cotF (n + 1) := by
    intro n hn
    rw [mem_Icc] at hn
    have h1 := hbd n hn.1 (by omega)
    have h2 := hbd (n + 1) (by omega) (by omega)
    have hm := hmono n hn.1 (by omega)
    have hc1 := inv_eUnit_sub_one_eq (lt_of_lt_of_le hθ0 h1.1) (lt_of_le_of_lt h1.2 (by linarith))
    have hc2 := inv_eUnit_sub_one_eq (lt_of_lt_of_le hθ0 h2.1) (lt_of_le_of_lt h2.2 (by linarith))
    rw [norm_mul, norm_eUnit, mul_one]
    dsimp [c]
    rw [hc1, hc2]
    have hsubc :
        (-(1 / 2 : ℂ) - Complex.I * (cotF n : ℂ)) -
        (-(1 / 2 : ℂ) - Complex.I * (cotF (n + 1) : ℂ)) =
        Complex.I * (((cotF (n + 1) - cotF n : ℝ) : ℂ)) := by
      push_cast; ring
    dsimp [cotF] at hsubc ⊢
    rw [hsubc, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcot : cotF (n + 1) ≤ cotF n := by
      dsimp [cotF]
      have hle := cot_anti_on_Ioo (lt_of_lt_of_le hθ0 h1.1) hm (lt_of_le_of_lt h2.2 (by linarith))
      have he1 : Real.cos (Real.pi * u (n + 1)) / (2 * Real.sin (Real.pi * u (n + 1))) =
          (Real.cos (Real.pi * u (n + 1)) / Real.sin (Real.pi * u (n + 1))) / 2 := by ring
      have he2 : Real.cos (Real.pi * u n) / (2 * Real.sin (Real.pi * u n)) =
          (Real.cos (Real.pi * u n) / Real.sin (Real.pi * u n)) / 2 := by ring
      rw [he1, he2]; linarith
    rw [abs_of_nonpos (by linarith)]
    ring
  have htele : ∑ n ∈ Icc 1 (N - 2), (cotF n - cotF (n + 1)) = cotF 1 - cotF (N - 1) := by
    by_cases hN2 : N = 2
    · subst hN2; simp
    · have hN3 : 3 ≤ N := by omega
      clear hterm hsum_split habel hsum_eq hdiff_norm hmono hbd hN hN2
      induction N, hN3 using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have h1 : Icc 1 (m + 1 - 2) = insert (m - 1) (Icc 1 (m - 2)) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [h1, sum_insert (by simp; omega), ih]
        have hm1 : m - 1 + 1 = m := by omega
        have hm2 : m + 1 - 1 = m := by omega
        rw [hm1, hm2]
        ring
  have hcot_bd : ∀ n, 1 ≤ n → n + 1 ≤ N → |cotF n| ≤ 1 / (4 * θ) := by
    intro n hn1 hn2
    have hbu := hbd n hn1 hn2
    have hsin_ge := sin_pi_ge_two_min hθ0 hθ1 hbu.1 hbu.2
    have hsin_pos : 0 < Real.sin (Real.pi * u n) := lt_of_lt_of_le (by linarith) hsin_ge
    dsimp [cotF]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sin (Real.pi * u n))]
    calc |Real.cos (Real.pi * u n)| / (2 * Real.sin (Real.pi * u n))
        ≤ 1 / (2 * Real.sin (Real.pi * u n)) :=
          div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
      _ ≤ 1 / (4 * θ) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc_bd : ∀ n, 1 ≤ n → n + 1 ≤ N → ‖c n‖ ≤ 1 / (4 * θ) := by
    intro n hn1 hn2
    have hbu := hbd n hn1 hn2
    exact norm_inv_eUnit_sub_one_le hθ0 hθ1 hbu.1 hbu.2
  have htri : ‖∑ n ∈ Icc 1 N, eUnit (f n)‖ ≤
      ‖c (N - 1)‖ + ‖c 1‖ + (cotF 1 - cotF (N - 1)) + 1 := by
    rw [hsum_split, hsum_eq]
    calc ‖c (N - 1) * eUnit (f N) - c 1 * eUnit (f 1) +
            (∑ n ∈ Icc 1 (N - 2), (c n - c (n + 1)) * eUnit (f (n + 1))) + eUnit (f N)‖
        ≤ ‖c (N - 1) * eUnit (f N) - c 1 * eUnit (f 1) +
            ∑ n ∈ Icc 1 (N - 2), (c n - c (n + 1)) * eUnit (f (n + 1))‖ + ‖eUnit (f N)‖ :=
          norm_add_le _ _
      _ ≤ (‖c (N - 1) * eUnit (f N) - c 1 * eUnit (f 1)‖ +
            ‖∑ n ∈ Icc 1 (N - 2), (c n - c (n + 1)) * eUnit (f (n + 1))‖) + 1 := by
          rw [norm_eUnit]; gcongr; exact norm_add_le _ _
      _ ≤ (‖c (N - 1) * eUnit (f N)‖ + ‖c 1 * eUnit (f 1)‖) +
            (∑ n ∈ Icc 1 (N - 2), ‖(c n - c (n + 1)) * eUnit (f (n + 1))‖) + 1 := by
          gcongr
          · exact norm_sub_le _ _
          · exact norm_sum_le _ _
      _ = ‖c (N - 1)‖ + ‖c 1‖ + (cotF 1 - cotF (N - 1)) + 1 := by
          rw [norm_mul, norm_eUnit, mul_one, norm_mul, norm_eUnit, mul_one,
            sum_congr rfl hdiff_norm, htele]
  have h1 := hc_bd (N - 1) (by omega) (by omega)
  have h2 := hc_bd 1 (by omega) (by omega)
  have h3 := abs_le.mp (hcot_bd 1 (by omega) (by omega))
  have h4 := abs_le.mp (hcot_bd (N - 1) (by omega) (by omega))
  have hone : (1 : ℝ) ≤ 1 / (2 * θ) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsum4 : 1 / (4 * θ) + 1 / (4 * θ) + (1 / (4 * θ) + 1 / (4 * θ)) + 1 / (2 * θ) ≤ 2 / θ := by
    have hθne : θ ≠ 0 := hθ0.ne'
    have heq : 1 / (4 * θ) + 1 / (4 * θ) + (1 / (4 * θ) + 1 / (4 * θ)) + 1 / (2 * θ) = 3 / (2 * θ) := by
      field_simp [hθne]; ring
    rw [heq]
    have : 3 / (2 * θ) ≤ 4 / (2 * θ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have heq2 : 4 / (2 * θ) = 2 / θ := by field_simp [hθne]; ring
    linarith
  linarith
lemma iteratedDeriv_two_eq {f : ℝ → ℝ} (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  simp [iteratedDeriv_succ]
lemma contDiffAt_iteratedDeriv {k m : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ ((m + k : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (iteratedDeriv k f) x := by
  induction k generalizing m with
  | zero => simpa using hf
  | succ k ih =>
    have h1 : ContDiffAt ℝ (((m + 1 : ℕ) : WithTop ℕ∞)) (iteratedDeriv k f) x :=
      ih (hf.of_le (by norm_cast; omega))
    have h2 : iteratedDeriv (k + 1) f = deriv (iteratedDeriv k f) := iteratedDeriv_succ
    rw [h2]
    exact h1.derivWithin (by norm_cast)
lemma deriv_strictMono_of_deriv2_pos {f : ℝ → ℝ} {a b lam : ℝ} (hlam : 0 < lam)
    (hf : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 f x)
    (h2 : ∀ x ∈ Set.Icc a b, lam ≤ iteratedDeriv 2 f x) :
    ∀ x y, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      lam * (y - x) ≤ deriv f y - deriv f x := by
  intro x y hx hy hxy
  by_cases heq : x = y
  · subst heq; simp
  have hlt : x < y := lt_of_le_of_ne hxy heq
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  have hdiff_d : ∀ z ∈ Set.Icc a b, DifferentiableAt ℝ (deriv f) z := by
    intro z hz
    have h1 : ContDiffAt ℝ 1 (deriv f) z := (hf z hz).derivWithin (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have hcont1 : ContinuousOn (deriv f) (Set.Icc x y) :=
    fun z hz => (hdiff_d z (hsub hz)).continuousAt.continuousWithinAt
  have hd1 : DifferentiableOn ℝ (deriv f) (Set.Ioo x y) :=
    fun z hz => (hdiff_d z (hsub (Set.Ioo_subset_Icc_self hz))).differentiableWithinAt
  obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope (deriv f) hlt hcont1 hd1
  have hc_mem : c ∈ Set.Icc a b := hsub (Set.Ioo_subset_Icc_self hc)
  have hge := h2 c hc_mem
  rw [iteratedDeriv_two_eq] at hge
  rw [hderiv_c, le_div_iff₀ (sub_pos.mpr hlt)] at hge
  exact hge
lemma deriv_sub_le_of_deriv2_le {f : ℝ → ℝ} {a b U : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 f x)
    (h2 : ∀ x ∈ Set.Icc a b, iteratedDeriv 2 f x ≤ U) :
    ∀ x y, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y →
      deriv f y - deriv f x ≤ U * (y - x) := by
  intro x y hx hy hxy
  by_cases heq : x = y
  · subst heq; simp
  have hlt : x < y := lt_of_le_of_ne hxy heq
  have hsub : Set.Icc x y ⊆ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2
  have hdiff_d : ∀ z ∈ Set.Icc a b, DifferentiableAt ℝ (deriv f) z := by
    intro z hz
    have h1 : ContDiffAt ℝ 1 (deriv f) z := (hf z hz).derivWithin (by norm_num)
    exact h1.differentiableAt (by norm_num)
  have hcont1 : ContinuousOn (deriv f) (Set.Icc x y) :=
    fun z hz => (hdiff_d z (hsub hz)).continuousAt.continuousWithinAt
  have hd1 : DifferentiableOn ℝ (deriv f) (Set.Ioo x y) :=
    fun z hz => (hdiff_d z (hsub (Set.Ioo_subset_Icc_self hz))).differentiableWithinAt
  obtain ⟨c, hc, hderiv_c⟩ := exists_deriv_eq_slope (deriv f) hlt hcont1 hd1
  have hc_mem : c ∈ Set.Icc a b := hsub (Set.Ioo_subset_Icc_self hc)
  have hle := h2 c hc_mem
  rw [iteratedDeriv_two_eq] at hle
  rw [hderiv_c, div_le_iff₀ (sub_pos.mpr hlt)] at hle
  exact hle
lemma vdc_second_deriv {N : ℕ} (hN : 1 ≤ N) {a lam α : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (hα : 1 ≤ α)
    {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Icc a (a + (N : ℝ) + 1), ContDiffAt ℝ 2 f x)
    (h2 : ∀ x ∈ Set.Icc a (a + (N : ℝ) + 1), lam ≤ iteratedDeriv 2 f x ∧ iteratedDeriv 2 f x ≤ α * lam) :
    ‖∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))‖ ≤
      45 * α * ((N : ℝ) * lam ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ))) := by
  let b : ℝ := a + (N : ℝ) + 1
  have hab : a < b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hinc := deriv_strictMono_of_deriv2_pos hlam0 hf (fun x hx => (h2 x hx).1)
  have hlip := deriv_sub_le_of_deriv2_le hf (fun x hx => (h2 x hx).2)
  have hmono_f' : ∀ x y, x ∈ Set.Icc a b → y ∈ Set.Icc a b → x ≤ y → deriv f x ≤ deriv f y := by
    intro x y hx hy hxy
    have := hinc x y hx hy hxy
    have : 0 ≤ lam * (y - x) := mul_nonneg hlam0.le (sub_nonneg.mpr hxy)
    linarith
  have hcont_f : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hdiff_f : DifferentiableOn ℝ f (Set.Ioo a b) :=
    fun x hx => ((hf x (Set.Ioo_subset_Icc_self hx)).differentiableAt (by norm_num)).differentiableWithinAt
  have hmvt_diff : ∀ n : ℕ, 1 ≤ n → n ≤ N →
      deriv f (a + (n : ℝ)) ≤ f (a + (n : ℝ) + 1) - f (a + (n : ℝ)) ∧
      f (a + (n : ℝ) + 1) - f (a + (n : ℝ)) ≤ deriv f (a + (n : ℝ) + 1) := by
    intro n hn1 hn2
    have hx : a + (n : ℝ) ∈ Set.Icc a b :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by dsimp [b]; linarith [show (n : ℝ) ≤ N by exact_mod_cast hn2]⟩
    have hy : a + (n : ℝ) + 1 ∈ Set.Icc a b :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by dsimp [b]; linarith [show (n : ℝ) ≤ N by exact_mod_cast hn2]⟩
    have hlt : a + (n : ℝ) < a + (n : ℝ) + 1 := by linarith
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope f hlt
      (hcont_f.mono (Set.Icc_subset_Icc hx.1 hy.2))
      (hdiff_f.mono (Set.Ioo_subset_Ioo hx.1 hy.2))
    have hc_mem : c ∈ Set.Icc a b := Set.Icc_subset_Icc hx.1 hy.2 (Set.Ioo_subset_Icc_self hc)
    have hslope : (f (a + (n : ℝ) + 1) - f (a + (n : ℝ))) / ((a + (n : ℝ) + 1) - (a + (n : ℝ))) =
        f (a + (n : ℝ) + 1) - f (a + (n : ℝ)) := by ring
    rw [hslope] at hce
    rw [← hce]
    exact ⟨hmono_f' _ _ hx hc_mem hc.1.le, hmono_f' _ _ hc_mem hy hc.2.le⟩
  have hdiff_mono : ∀ n : ℕ, 1 ≤ n → n + 1 ≤ N →
      f (a + (n : ℝ) + 1) - f (a + (n : ℝ)) ≤ f (a + ((n + 1 : ℕ) : ℝ) + 1) - f (a + ((n + 1 : ℕ) : ℝ)) := by
    intro n hn1 hn2
    have h1 := (hmvt_diff n hn1 (by omega)).2
    have h2' := (hmvt_diff (n + 1) (by omega) hn2).1
    have hcast : a + ((n + 1 : ℕ) : ℝ) = a + (n : ℝ) + 1 := by push_cast; ring
    rw [hcast] at h2' ⊢
    linarith
  let θ : ℝ := min (1 / 4) (Real.sqrt lam)
  have hθ0 : 0 < θ := lt_min (by norm_num) (Real.sqrt_pos.mpr hlam0)
  have hθ1 : θ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hθ_le_sqrt : θ ≤ Real.sqrt lam := min_le_right _ _
  have hinv_θ : 1 / θ ≤ 4 + 1 / Real.sqrt lam := by
    dsimp [θ]
    by_cases h : Real.sqrt lam ≤ 1 / 4
    · rw [min_eq_right h]; linarith
    · push Not at h
      rw [min_eq_left h.le]
      have : 0 ≤ 1 / Real.sqrt lam := by positivity
      linarith
  let mmin : ℤ := ⌊deriv f a⌋
  let mmax : ℤ := ⌊deriv f b⌋
  have hmem_m : ∀ n ∈ Icc 1 N, ⌊deriv f (a + (n : ℝ))⌋ ∈ Icc mmin mmax := by
    intro n hn
    rw [mem_Icc] at hn ⊢
    have hx : a + (n : ℝ) ∈ Set.Icc a b :=
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by dsimp [b]; linarith [show (n : ℝ) ≤ N by exact_mod_cast hn.2]⟩
    exact ⟨Int.floor_mono (hmono_f' _ _ ⟨le_rfl, hab.le⟩ hx hx.1),
           Int.floor_mono (hmono_f' _ _ hx ⟨hab.le, le_rfl⟩ hx.2)⟩
  have hpartition : ∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ))) =
      ∑ m ∈ Icc mmin mmax,
        ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ⌊deriv f (a + (n : ℝ))⌋ = m),
          eUnit (f (a + (n : ℝ))) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmem_m]
  have hfiber_bd : ∀ m ∈ Icc mmin mmax,
      ‖∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ⌊deriv f (a + (n : ℝ))⌋ = m),
          eUnit (f (a + (n : ℝ)))‖ ≤ 15 / Real.sqrt lam := by
    intro m _
    let Sm := (Icc 1 N).filter (fun n : ℕ => ⌊deriv f (a + (n : ℝ))⌋ = m)
    let Am := Sm.filter (fun n : ℕ => deriv f (a + (n : ℝ)) < (m : ℝ) + θ)
    let Cm := Sm.filter (fun n : ℕ => (m : ℝ) + θ ≤ deriv f (a + (n : ℝ)) ∧
        (m : ℝ) + 1 - θ < deriv f (a + (n : ℝ) + 1))
    let Bm := Sm.filter (fun n : ℕ => (m : ℝ) + θ ≤ deriv f (a + (n : ℝ)) ∧
        deriv f (a + (n : ℝ) + 1) ≤ (m : ℝ) + 1 - θ)
    have hsplit : ∑ n ∈ Sm, eUnit (f (a + (n : ℝ))) =
        (∑ n ∈ Am, eUnit (f (a + (n : ℝ)))) +
        (∑ n ∈ Bm, eUnit (f (a + (n : ℝ)))) +
        (∑ n ∈ Cm, eUnit (f (a + (n : ℝ)))) := by
      have h1 : Sm = Am ∪ (Bm ∪ Cm) := by
        ext n
        simp only [Am, Bm, Cm, mem_union, mem_filter]
        constructor
        · intro hn
          by_cases hlt : deriv f (a + (n : ℝ)) < (m : ℝ) + θ
          · exact Or.inl ⟨hn, hlt⟩
          · push Not at hlt
            by_cases hle : deriv f (a + (n : ℝ) + 1) ≤ (m : ℝ) + 1 - θ
            · exact Or.inr (Or.inl ⟨hn, hlt, hle⟩)
            · push Not at hle
              exact Or.inr (Or.inr ⟨hn, hlt, hle⟩)
        · rintro (⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
      have hd1 : Disjoint Am (Bm ∪ Cm) := by
        rw [disjoint_left]
        intro n hA hBC
        simp only [Am, Bm, Cm, mem_union, mem_filter] at hA hBC
        rcases hBC with ⟨_, hge, _⟩ | ⟨_, hge, _⟩ <;> linarith
      have hd2 : Disjoint Bm Cm := by
        rw [disjoint_left]
        intro n hB hC
        simp only [Bm, Cm, mem_filter] at hB hC
        linarith
      rw [h1, sum_union hd1, sum_union hd2, add_assoc]
    have hAm_card : (Am.card : ℝ) ≤ θ / lam + 1 := by
      by_cases hne : Am.Nonempty
      · let n1 := Am.min' hne
        let n2 := Am.max' hne
        have hn1 : n1 ∈ Am := Finset.min'_mem Am hne
        have hn2 : n2 ∈ Am := Finset.max'_mem Am hne
        have hn1S : n1 ∈ Sm := (mem_filter.mp hn1).1
        have hn2S : n2 ∈ Sm := (mem_filter.mp hn2).1
        have hn1_le : n1 ≤ n2 := Finset.min'_le Am n2 hn2
        have hn1_Icc : n1 ∈ Icc 1 N := (mem_filter.mp hn1S).1
        have hn2_Icc : n2 ∈ Icc 1 N := (mem_filter.mp hn2S).1
        have hx1 : a + (n1 : ℝ) ∈ Set.Icc a b :=
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) n1], by dsimp [b]; linarith [show (n1 : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hn1_Icc).2]⟩
        have hx2 : a + (n2 : ℝ) ∈ Set.Icc a b :=
          ⟨by linarith [Nat.cast_nonneg (α := ℝ) n2], by dsimp [b]; linarith [show (n2 : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hn2_Icc).2]⟩
        have hgap := hinc _ _ hx1 hx2 (by linarith [show (n1 : ℝ) ≤ n2 by exact_mod_cast hn1_le])
        have hge_m : (m : ℝ) ≤ deriv f (a + (n1 : ℝ)) := by
          have := (mem_filter.mp hn1S).2
          rw [← this]; exact Int.floor_le _
        have hlt_m : deriv f (a + (n2 : ℝ)) < (m : ℝ) + θ := (mem_filter.mp hn2).2
        have hdiff_le : (n2 : ℝ) - (n1 : ℝ) ≤ θ / lam := by
          rw [le_div_iff₀ hlam0]
          have : a + (n2 : ℝ) - (a + (n1 : ℝ)) = (n2 : ℝ) - (n1 : ℝ) := by ring
          rw [this] at hgap
          linarith
        have hsub_Icc : Am ⊆ Icc n1 n2 := fun k hk =>
          mem_Icc.mpr ⟨Finset.min'_le Am k hk, Finset.le_max' Am k hk⟩
        have hcard_le : Am.card ≤ n2 - n1 + 1 := by
          calc Am.card ≤ (Icc n1 n2).card := card_le_card hsub_Icc
            _ = n2 + 1 - n1 := Nat.card_Icc n1 n2
            _ = n2 - n1 + 1 := by omega
        have hcard_R : (Am.card : ℝ) ≤ (n2 : ℝ) - (n1 : ℝ) + 1 := by
          have hcast : ((n2 - n1 + 1 : ℕ) : ℝ) = (n2 : ℝ) - (n1 : ℝ) + 1 := by
            rw [Nat.cast_add, Nat.cast_sub hn1_le, Nat.cast_one]
          exact_mod_cast hcard_le |> fun h => (Nat.cast_le.mpr h).trans_eq hcast
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp; positivity
    have hCm_card : (Cm.card : ℝ) ≤ θ / lam + 2 := by
      by_cases hne : Cm.Nonempty
      · let n1 := Cm.min' hne
        let n2 := Cm.max' hne
        by_cases hle1 : n2 ≤ n1 + 1
        · have hsub_Icc : Cm ⊆ Icc n1 n2 := fun k hk =>
            mem_Icc.mpr ⟨Finset.min'_le Cm k hk, Finset.le_max' Cm k hk⟩
          have hcard_le : Cm.card ≤ 2 := by
            calc Cm.card ≤ (Icc n1 n2).card := card_le_card hsub_Icc
              _ = n2 + 1 - n1 := Nat.card_Icc n1 n2
              _ ≤ 2 := by omega
          have : (Cm.card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
          have : 0 ≤ θ / lam := by positivity
          linarith
        · push Not at hle1
          have hn1 : n1 ∈ Cm := Finset.min'_mem Cm hne
          have hn2 : n2 ∈ Cm := Finset.max'_mem Cm hne
          have hn1S : n1 ∈ Sm := (mem_filter.mp hn1).1
          have hn2S : n2 ∈ Sm := (mem_filter.mp hn2).1
          have hn1_Icc : n1 ∈ Icc 1 N := (mem_filter.mp hn1S).1
          have hn2_Icc : n2 ∈ Icc 1 N := (mem_filter.mp hn2S).1
          have hx1 : a + (n1 : ℝ) + 1 ∈ Set.Icc a b :=
            ⟨by linarith [Nat.cast_nonneg (α := ℝ) n1], by dsimp [b]; linarith [show (n1 : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hn1_Icc).2]⟩
          have hx2 : a + (n2 : ℝ) ∈ Set.Icc a b :=
            ⟨by linarith [Nat.cast_nonneg (α := ℝ) n2], by dsimp [b]; linarith [show (n2 : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hn2_Icc).2]⟩
          have hgap := hinc _ _ hx1 hx2 (by
            have : (n1 : ℝ) + 1 ≤ (n2 : ℝ) := by exact_mod_cast (by omega : n1 + 1 ≤ n2)
            linarith)
          have hgt : (m : ℝ) + 1 - θ < deriv f (a + (n1 : ℝ) + 1) := (mem_filter.mp hn1).2.2
          have hlt : deriv f (a + (n2 : ℝ)) < (m : ℝ) + 1 := by
            have := (mem_filter.mp hn2S).2
            have hfl := Int.lt_floor_add_one (deriv f (a + (n2 : ℝ)))
            rw [this] at hfl
            exact_mod_cast hfl
          have hdiff_le : (n2 : ℝ) - (n1 : ℝ) - 1 ≤ θ / lam := by
            rw [le_div_iff₀ hlam0]
            have : a + (n2 : ℝ) - (a + (n1 : ℝ) + 1) = (n2 : ℝ) - (n1 : ℝ) - 1 := by ring
            rw [this] at hgap
            linarith
          have hsub_Icc : Cm ⊆ Icc n1 n2 := fun k hk =>
            mem_Icc.mpr ⟨Finset.min'_le Cm k hk, Finset.le_max' Cm k hk⟩
          have hcard_le : Cm.card ≤ n2 - n1 + 1 := by
            calc Cm.card ≤ (Icc n1 n2).card := card_le_card hsub_Icc
              _ = n2 + 1 - n1 := Nat.card_Icc n1 n2
              _ = n2 - n1 + 1 := by omega
          have hcard_R : (Cm.card : ℝ) ≤ (n2 : ℝ) - (n1 : ℝ) + 1 := by
            have hcast : ((n2 - n1 + 1 : ℕ) : ℝ) = (n2 : ℝ) - (n1 : ℝ) + 1 := by
              rw [Nat.cast_add, Nat.cast_sub (by omega : n1 ≤ n2), Nat.cast_one]
            exact_mod_cast hcard_le |> fun h => (Nat.cast_le.mpr h).trans_eq hcast
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp; positivity
    have hBm_bd : ‖∑ n ∈ Bm, eUnit (f (a + (n : ℝ)))‖ ≤ 2 / θ := by
      by_cases hne : Bm.Nonempty
      · let n1 := Bm.min' hne
        let n2 := Bm.max' hne
        have hn1 : n1 ∈ Bm := Finset.min'_mem Bm hne
        have hn2 : n2 ∈ Bm := Finset.max'_mem Bm hne
        have hn1_le : n1 ≤ n2 := Finset.min'_le Bm n2 hn2
        have hBm_eq : Bm = Icc n1 n2 := by
          ext k
          constructor
          · intro hk
            exact mem_Icc.mpr ⟨Finset.min'_le Bm k hk, Finset.le_max' Bm k hk⟩
          · intro hk
            rw [mem_Icc] at hk
            have hn1S := (mem_filter.mp hn1).1
            have hn2S := (mem_filter.mp hn2).1
            have hn1_Icc := mem_Icc.mp (mem_filter.mp hn1S).1
            have hn2_Icc := mem_Icc.mp (mem_filter.mp hn2S).1
            have hk_Icc : k ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
            have hx1 : a + (n1 : ℝ) ∈ Set.Icc a b :=
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) n1], by dsimp [b]; linarith [show (n1 : ℝ) ≤ N by exact_mod_cast hn1_Icc.2]⟩
            have hxk : a + (k : ℝ) ∈ Set.Icc a b :=
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by dsimp [b]; linarith [show (k : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hk_Icc).2]⟩
            have hxk1 : a + (k : ℝ) + 1 ∈ Set.Icc a b :=
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) k], by dsimp [b]; linarith [show (k : ℝ) ≤ N by exact_mod_cast (mem_Icc.mp hk_Icc).2]⟩
            have hx2 : a + (n2 : ℝ) + 1 ∈ Set.Icc a b :=
              ⟨by linarith [Nat.cast_nonneg (α := ℝ) n2], by dsimp [b]; linarith [show (n2 : ℝ) ≤ N by exact_mod_cast hn2_Icc.2]⟩
            have hlo : (m : ℝ) + θ ≤ deriv f (a + (k : ℝ)) :=
              (mem_filter.mp hn1).2.1.trans (hmono_f' _ _ hx1 hxk (by linarith [show (n1 : ℝ) ≤ k by exact_mod_cast hk.1]))
            have hhi : deriv f (a + (k : ℝ) + 1) ≤ (m : ℝ) + 1 - θ :=
              (hmono_f' _ _ hxk1 hx2 (by linarith [show (k : ℝ) ≤ n2 by exact_mod_cast hk.2])).trans (mem_filter.mp hn2).2.2
            have hfk_le : deriv f (a + (k : ℝ)) ≤ deriv f (a + (k : ℝ) + 1) :=
              hmono_f' _ _ hxk hxk1 (by linarith)
            have hfl : ⌊deriv f (a + (k : ℝ))⌋ = m := by
              rw [Int.floor_eq_iff]
              exact ⟨by linarith, by linarith⟩
            exact mem_filter.mpr ⟨mem_filter.mpr ⟨hk_Icc, hfl⟩, hlo, hhi⟩
        let M : ℕ := n2 - n1 + 1
        let g : ℕ → ℝ := fun j => f (a + ((n1 + j - 1 : ℕ) : ℝ)) - (m : ℝ) * (j : ℝ)
        have hshift : ‖∑ n ∈ Bm, eUnit (f (a + (n : ℝ)))‖ = ‖∑ j ∈ Icc 1 M, eUnit (g j)‖ := by
          rw [hBm_eq]
          have hbij : ∑ n ∈ Icc n1 n2, eUnit (f (a + (n : ℝ))) =
              ∑ j ∈ Icc 1 M, eUnit (g j) := by
            refine Finset.sum_bij (fun n _ => n - n1 + 1) ?_ ?_ ?_ ?_
            · intro n hn; rw [mem_Icc] at hn ⊢; omega
            · intro a1 ha1 a2 ha2 heq; rw [mem_Icc] at ha1 ha2; omega
            · intro j hj; rw [mem_Icc] at hj
              refine ⟨n1 + j - 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro n hn
              rw [mem_Icc] at hn
              have hidx : n1 + (n - n1) = n := by omega
              dsimp [g]
              rw [hidx, eUnit_sub]
              have hint : eUnit ((m : ℝ) * ((n - n1 + 1 : ℕ) : ℝ)) = 1 := by
                have : (m : ℝ) * ((n - n1 + 1 : ℕ) : ℝ) = ((m * ((n - n1 + 1 : ℕ) : ℤ) : ℤ) : ℝ) := by
                  push_cast; ring
                rw [this]
                exact eUnit_int_mul _
              rw [hint, star_one, mul_one]
          rw [hbij]
        rw [hshift]
        refine kusmin_landau_seq hθ0 hθ1 ?_ ?_
        · intro j hj1 hj2
          have hn_le : n1 + j - 1 + 1 ≤ N := by
            have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn2).1).1).2
            omega
          have hdm := hdiff_mono (n1 + j - 1) (by
            have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hn1).1).1).1
            omega) hn_le
          dsimp [g]
          have hc1 : ((n1 + j : ℕ) : ℝ) = ((n1 + j - 1 : ℕ) : ℝ) + 1 := by
            have : n1 + j = (n1 + j - 1) + 1 := by omega
            rw [this]; push_cast; ring
          have hc2 : ((n1 + (j + 1) : ℕ) : ℝ) = ((n1 + j - 1 + 1 : ℕ) : ℝ) + 1 := by
            have : n1 + (j + 1) = (n1 + j - 1 + 1) + 1 := by omega
            rw [this]; push_cast; ring
          have hc3 : ((n1 + j - 1 + 1 : ℕ) : ℝ) = ((n1 + j : ℕ) : ℝ) := by
            congr 1; omega
          have hsub1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          have hsub2 : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
          rw [hc2, hc3, hsub1, hsub2]
          rw [hc3] at hdm
          have hc1' : a + ((n1 + j : ℕ) : ℝ) = a + ((n1 + j - 1 : ℕ) : ℝ) + 1 := by linarith
          have ha1 : a + (((n1 + j : ℕ) : ℝ) + 1) = a + ((n1 + j : ℕ) : ℝ) + 1 := by ring
          rw [ha1]
          rw [← hc1'] at hdm
          linarith
        · intro j hj1 hj2
          have hk_mem : n1 + j - 1 ∈ Bm := by
            rw [hBm_eq, mem_Icc]; omega
          have hk_Icc := mem_Icc.mp (mem_filter.mp (mem_filter.mp hk_mem).1).1
          have hmvt := hmvt_diff (n1 + j - 1) hk_Icc.1 hk_Icc.2
          have hlo := (mem_filter.mp hk_mem).2.1
          have hhi := (mem_filter.mp hk_mem).2.2
          dsimp [g]
          have hc : ((n1 + j : ℕ) : ℝ) = ((n1 + j - 1 : ℕ) : ℝ) + 1 := by
            have : n1 + j = (n1 + j - 1) + 1 := by omega
            rw [this]; push_cast; ring
          rw [hc]
          have hjc : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          rw [hjc]
          have harg : a + (((n1 + j - 1 : ℕ) : ℝ) + 1) = a + ((n1 + j - 1 : ℕ) : ℝ) + 1 := by ring
          rw [harg]
          constructor <;> linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp; positivity
    have hAm_norm : ‖∑ n ∈ Am, eUnit (f (a + (n : ℝ)))‖ ≤ θ / lam + 1 := by
      calc ‖∑ n ∈ Am, eUnit (f (a + (n : ℝ)))‖
          ≤ ∑ n ∈ Am, ‖eUnit (f (a + (n : ℝ)))‖ := norm_sum_le _ _
        _ = (Am.card : ℝ) := by simp [norm_eUnit]
        _ ≤ θ / lam + 1 := hAm_card
    have hCm_norm : ‖∑ n ∈ Cm, eUnit (f (a + (n : ℝ)))‖ ≤ θ / lam + 2 := by
      calc ‖∑ n ∈ Cm, eUnit (f (a + (n : ℝ)))‖
          ≤ ∑ n ∈ Cm, ‖eUnit (f (a + (n : ℝ)))‖ := norm_sum_le _ _
        _ = (Cm.card : ℝ) := by simp [norm_eUnit]
        _ ≤ θ / lam + 2 := hCm_card
    have hsqrt_le : Real.sqrt lam ≤ 1 := by
      calc Real.sqrt lam ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hlam1
        _ = 1 := Real.sqrt_one
    have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
    have h1_le : (1 : ℝ) ≤ 1 / Real.sqrt lam := by
      rw [le_div_iff₀ hsqrt_pos]; linarith
    have hθ_div : θ / lam ≤ 1 / Real.sqrt lam := by
      calc θ / lam ≤ Real.sqrt lam / lam := div_le_div_of_nonneg_right hθ_le_sqrt hlam0.le
        _ = 1 / Real.sqrt lam := by
            rw [div_eq_div_iff hlam0.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hlam0.le]
    rw [hsplit]
    calc ‖(∑ n ∈ Am, eUnit (f (a + (n : ℝ)))) + (∑ n ∈ Bm, eUnit (f (a + (n : ℝ)))) +
            (∑ n ∈ Cm, eUnit (f (a + (n : ℝ))))‖
        ≤ ‖(∑ n ∈ Am, eUnit (f (a + (n : ℝ)))) + (∑ n ∈ Bm, eUnit (f (a + (n : ℝ))))‖ +
            ‖∑ n ∈ Cm, eUnit (f (a + (n : ℝ)))‖ := norm_add_le _ _
      _ ≤ ‖∑ n ∈ Am, eUnit (f (a + (n : ℝ)))‖ + ‖∑ n ∈ Bm, eUnit (f (a + (n : ℝ)))‖ +
            ‖∑ n ∈ Cm, eUnit (f (a + (n : ℝ)))‖ := by gcongr; exact norm_add_le _ _
      _ ≤ (θ / lam + 1) + (2 / θ) + (θ / lam + 2) := by linarith
      _ ≤ (1 / Real.sqrt lam + 1) + (2 * (4 + 1 / Real.sqrt lam)) + (1 / Real.sqrt lam + 2) := by
          have : 2 / θ = 2 * (1 / θ) := by ring
          linarith
      _ = 4 / Real.sqrt lam + 11 := by ring
      _ ≤ 15 / Real.sqrt lam := by
          have h11 : (11 : ℝ) ≤ 11 / Real.sqrt lam := by
            have := mul_le_mul_of_nonneg_left h1_le (by norm_num : (0 : ℝ) ≤ 11)
            linarith [show 11 * (1 / Real.sqrt lam) = 11 / Real.sqrt lam by ring]
          have hsum15 : 4 / Real.sqrt lam + 11 / Real.sqrt lam = 15 / Real.sqrt lam := by ring
          linarith
  have hm_card : ((Icc mmin mmax).card : ℝ) ≤ α * lam * ((N : ℝ) + 1) + 2 := by
    have hle_m : mmin ≤ mmax := Int.floor_mono (hmono_f' _ _ ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le)
    have hcard_eq : ((Icc mmin mmax).card : ℝ) = (mmax : ℝ) - (mmin : ℝ) + 1 := by
      have h1 : (Icc mmin mmax).card = (mmax + 1 - mmin).toNat := Int.card_Icc mmin mmax
      rw [h1]
      have hnn : 0 ≤ mmax + 1 - mmin := by omega
      have h2 : (((mmax + 1 - mmin).toNat : ℕ) : ℝ) = ((mmax + 1 - mmin : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [h2]; push_cast; ring
    rw [hcard_eq]
    have h1 : (mmax : ℝ) ≤ deriv f b := Int.floor_le _
    have h2' : deriv f a - 1 < (mmin : ℝ) := by linarith [Int.lt_floor_add_one (deriv f a)]
    have h3 : deriv f b - deriv f a ≤ α * lam * (b - a) := hlip a b ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
    have hba : b - a = (N : ℝ) + 1 := by dsimp [b]; ring
    rw [hba] at h3
    linarith
  rw [hpartition]
  have hsqrt_eq : lam ^ (1 / 2 : ℝ) = Real.sqrt lam := (Real.sqrt_eq_rpow lam).symm
  have hsqrt_inv : lam ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt lam := by
    rw [Real.rpow_neg hlam0.le, hsqrt_eq, one_div]
  rw [hsqrt_eq, hsqrt_inv]
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam0
  have hlam_div : lam / Real.sqrt lam = Real.sqrt lam := by
    rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hlam0.le]
  have hsqrt_le : Real.sqrt lam ≤ 1 / Real.sqrt lam := by
    have : Real.sqrt lam ≤ 1 := (Real.sqrt_le_sqrt hlam1).trans_eq Real.sqrt_one
    rw [le_div_iff₀ hsqrt_pos]; nlinarith
  calc ‖∑ m ∈ Icc mmin mmax,
          ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ⌊deriv f (a + (n : ℝ))⌋ = m),
            eUnit (f (a + (n : ℝ)))‖
      ≤ ∑ m ∈ Icc mmin mmax,
          ‖∑ n ∈ (Icc 1 N).filter (fun n : ℕ => ⌊deriv f (a + (n : ℝ))⌋ = m),
            eUnit (f (a + (n : ℝ)))‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Icc mmin mmax, (15 / Real.sqrt lam) := sum_le_sum hfiber_bd
    _ = ((Icc mmin mmax).card : ℝ) * (15 / Real.sqrt lam) := by simp
    _ ≤ (α * lam * ((N : ℝ) + 1) + 2) * (15 / Real.sqrt lam) := by
        exact mul_le_mul_of_nonneg_right hm_card (by positivity)
    _ = 15 * α * (N : ℝ) * (lam / Real.sqrt lam) + 15 * α * (lam / Real.sqrt lam) +
          30 * (1 / Real.sqrt lam) := by ring
    _ = 15 * α * (N : ℝ) * Real.sqrt lam + 15 * α * Real.sqrt lam + 30 * (1 / Real.sqrt lam) := by
        rw [hlam_div]
    _ ≤ 45 * α * ((N : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
        have h1 : 15 * α * Real.sqrt lam ≤ 15 * α * (1 / Real.sqrt lam) := by
          exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        have h2 : 30 * (1 / Real.sqrt lam) ≤ 30 * α * (1 / Real.sqrt lam) := by
          have : (30 : ℝ) ≤ 30 * α := by linarith
          exact mul_le_mul_of_nonneg_right this (by positivity)
        have h3 : 0 ≤ 30 * α * (N : ℝ) * Real.sqrt lam := by positivity
        linarith
lemma weyl_vdc_A {N H : ℕ} (hH1 : 1 ≤ H) (hHN : H ≤ N) {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ ≤ 1) :
    ‖∑ n ∈ Icc 1 N, z n‖ ^ 2 ≤
      2 * (N : ℝ) ^ 2 / (H : ℝ) +
      4 * (N : ℝ) / (H : ℝ) *
        ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖ := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  let Z : ℕ → ℂ := fun n => if 1 ≤ n ∧ n ≤ N then z n else 0
  have hsum_eq : (H : ℂ) * ∑ n ∈ Icc 1 N, z n =
      ∑ m ∈ Icc 1 (N + H), ∑ j ∈ Icc 1 H, Z (m - j) := by
    have hswap : ∑ m ∈ Icc 1 (N + H), ∑ j ∈ Icc 1 H, Z (m - j) =
        ∑ j ∈ Icc 1 H, ∑ m ∈ Icc 1 (N + H), Z (m - j) := sum_comm
    rw [hswap]
    have hinner : ∀ j ∈ Icc 1 H,
        ∑ m ∈ Icc 1 (N + H), Z (m - j) = ∑ n ∈ Icc 1 N, z n := by
      intro j hj
      rw [mem_Icc] at hj
      have hfilter : ∑ m ∈ Icc 1 (N + H), Z (m - j) =
          ∑ m ∈ (Icc 1 (N + H)).filter (fun m => 1 + j ≤ m ∧ m ≤ N + j), z (m - j) := by
        rw [sum_filter]
        refine sum_congr rfl fun m hm => ?_
        rw [mem_Icc] at hm
        dsimp [Z]
        by_cases h : 1 + j ≤ m ∧ m ≤ N + j
        · rw [if_pos ⟨by omega, by omega⟩, if_pos h]
        · rw [if_neg (by omega), if_neg h]
      rw [hfilter]
      refine Finset.sum_bij (fun m _ => m - j) ?_ ?_ ?_ ?_
      · intro m hm; rw [mem_filter] at hm; rw [mem_Icc]; omega
      · intro m1 hm1 m2 hm2 heq; rw [mem_filter] at hm1 hm2; omega
      · intro n hn; rw [mem_Icc] at hn
        exact ⟨n + j, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
      · intro m _; rfl
    rw [sum_congr rfl hinner, sum_const, Nat.card_Icc]
    simp [show H + 1 - 1 = H by omega]
  have hCS : (H : ℝ) ^ 2 * ‖∑ n ∈ Icc 1 N, z n‖ ^ 2 ≤
      ((N + H : ℕ) : ℝ) * ∑ m ∈ Icc 1 (N + H), ‖∑ j ∈ Icc 1 H, Z (m - j)‖ ^ 2 := by
    have h1 : (H : ℝ) * ‖∑ n ∈ Icc 1 N, z n‖ =
        ‖∑ m ∈ Icc 1 (N + H), ∑ j ∈ Icc 1 H, Z (m - j)‖ := by
      rw [← hsum_eq, norm_mul, Complex.norm_natCast]
    have h2 : ‖∑ m ∈ Icc 1 (N + H), ∑ j ∈ Icc 1 H, Z (m - j)‖ ≤
        ∑ m ∈ Icc 1 (N + H), ‖∑ j ∈ Icc 1 H, Z (m - j)‖ := norm_sum_le _ _
    have h3 : (∑ m ∈ Icc 1 (N + H), ‖∑ j ∈ Icc 1 H, Z (m - j)‖) ^ 2 ≤
        ((Icc 1 (N + H)).card : ℝ) *
          ∑ m ∈ Icc 1 (N + H), ‖∑ j ∈ Icc 1 H, Z (m - j)‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have hcard : (Icc 1 (N + H)).card = N + H := by rw [Nat.card_Icc]; omega
    rw [hcard] at h3
    have hsq1 : ((H : ℝ) * ‖∑ n ∈ Icc 1 N, z n‖) ^ 2 ≤
        (∑ m ∈ Icc 1 (N + H), ‖∑ j ∈ Icc 1 H, Z (m - j)‖) ^ 2 := by
      rw [h1]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [hsq1, h3]
  have hexpand : ∑ m ∈ Icc 1 (N + H), ‖∑ j ∈ Icc 1 H, Z (m - j)‖ ^ 2 ≤
      (H : ℝ) * (N : ℝ) +
      2 * (H : ℝ) * ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖ := by
    have hsq_re : ∀ m, (‖∑ j ∈ Icc 1 H, Z (m - j)‖ ^ 2 : ℝ) =
        (∑ j1 ∈ Icc 1 H, ∑ j2 ∈ Icc 1 H, Z (m - j1) * star (Z (m - j2))).re := by
      intro m
      have hC : ((‖∑ j ∈ Icc 1 H, Z (m - j)‖ ^ 2 : ℝ) : ℂ) =
          ∑ j1 ∈ Icc 1 H, ∑ j2 ∈ Icc 1 H, Z (m - j1) * star (Z (m - j2)) := by
        rw [Complex.ofReal_pow, ← Complex.mul_conj', sum_mul]
        have hcon : (starRingEnd ℂ) (∑ j ∈ Icc 1 H, Z (m - j)) =
            ∑ j ∈ Icc 1 H, star (Z (m - j)) := map_sum (starRingEnd ℂ) _ _
        rw [hcon]
        simp_rw [mul_sum]
      rw [← Complex.ofReal_re (‖∑ j ∈ Icc 1 H, Z (m - j)‖ ^ 2), hC]
    have hsum_re : ∑ m ∈ Icc 1 (N + H), ‖∑ j ∈ Icc 1 H, Z (m - j)‖ ^ 2 =
        (∑ j1 ∈ Icc 1 H, ∑ j2 ∈ Icc 1 H,
          ∑ m ∈ Icc 1 (N + H), Z (m - j1) * star (Z (m - j2))).re := by
      simp_rw [hsq_re, ← Complex.re_sum]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun j1 _ => ?_
      rw [sum_comm]
    rw [hsum_re]
    have hpair : ∀ j1 ∈ Icc 1 H, ∀ j2 ∈ Icc 1 H,
        (∑ m ∈ Icc 1 (N + H), Z (m - j1) * star (Z (m - j2))).re ≤
          if j1 = j2 then (N : ℝ)
          else ‖∑ n ∈ Icc 1 (N - (if j1 < j2 then j2 - j1 else j1 - j2)),
                z (n + (if j1 < j2 then j2 - j1 else j1 - j2)) * star (z n)‖ := by
      intro j1 hj1 j2 hj2
      rw [mem_Icc] at hj1 hj2
      split_ifs with heq hlt
      · subst heq
        have h1 : ∀ m ∈ Icc 1 (N + H), (Z (m - j1) * star (Z (m - j1))).re = ‖Z (m - j1)‖ ^ 2 := by
          intro m _
          rw [Complex.star_def, Complex.mul_conj']
          have : (((‖Z (m - j1)‖ : ℂ) ^ 2)).re = ‖Z (m - j1)‖ ^ 2 := by
            rw [← Complex.ofReal_pow, Complex.ofReal_re]
          exact this
        rw [Complex.re_sum, sum_congr rfl h1]
        have hflt : ∑ m ∈ Icc 1 (N + H), ‖Z (m - j1)‖ ^ 2 =
            ∑ m ∈ (Icc 1 (N + H)).filter (fun m => 1 + j1 ≤ m ∧ m ≤ N + j1), ‖z (m - j1)‖ ^ 2 := by
          rw [sum_filter]
          refine sum_congr rfl fun m _ => ?_
          dsimp [Z]
          by_cases h : 1 + j1 ≤ m ∧ m ≤ N + j1
          · rw [if_pos ⟨by omega, by omega⟩, if_pos h]
          · rw [if_neg (by omega), if_neg h]; simp
        rw [hflt]
        calc ∑ m ∈ (Icc 1 (N + H)).filter (fun m => 1 + j1 ≤ m ∧ m ≤ N + j1), ‖z (m - j1)‖ ^ 2
            ≤ ∑ _m ∈ (Icc 1 (N + H)).filter (fun m => 1 + j1 ≤ m ∧ m ≤ N + j1), (1 : ℝ) := by
              refine sum_le_sum fun m _ => ?_
              have := hz (m - j1)
              nlinarith [norm_nonneg (z (m - j1))]
          _ = (((Icc 1 (N + H)).filter (fun m => 1 + j1 ≤ m ∧ m ≤ N + j1)).card : ℝ) := by simp
          _ = (N : ℝ) := by
              have heq_f : (Icc 1 (N + H)).filter (fun m => 1 + j1 ≤ m ∧ m ≤ N + j1) =
                  Icc (1 + j1) (N + j1) := by
                ext m; simp only [mem_filter, mem_Icc]; omega
              rw [heq_f, Nat.card_Icc]; exact_mod_cast (by omega : N + j1 + 1 - (1 + j1) = N)
      ·
        let h := j2 - j1
        have hsum_eq' : ∑ m ∈ Icc 1 (N + H), Z (m - j1) * star (Z (m - j2)) =
            ∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n) := by
          have hflt : ∑ m ∈ Icc 1 (N + H), Z (m - j1) * star (Z (m - j2)) =
              ∑ m ∈ (Icc 1 (N + H)).filter (fun m => 1 + j2 ≤ m ∧ m ≤ N + j1),
                z (m - j1) * star (z (m - j2)) := by
            rw [sum_filter]
            refine sum_congr rfl fun m _ => ?_
            dsimp [Z]
            by_cases hc : 1 + j2 ≤ m ∧ m ≤ N + j1
            · rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, if_pos hc]
            · rw [if_neg hc]
              by_cases h1 : 1 ≤ m - j1 ∧ m - j1 ≤ N
              · have h2 : ¬ (1 ≤ m - j2 ∧ m - j2 ≤ N) := by omega
                rw [if_pos h1, if_neg h2, map_zero, mul_zero]
              · rw [if_neg h1, zero_mul]
          rw [hflt]
          refine Finset.sum_bij (fun m _ => m - j2) ?_ ?_ ?_ ?_
          · intro m hm; rw [mem_filter] at hm; rw [mem_Icc]; omega
          · intro m1 hm1 m2 hm2 heq'; rw [mem_filter] at hm1 hm2; omega
          · intro n hn; rw [mem_Icc] at hn
            exact ⟨n + j2, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
          · intro m hm; rw [mem_filter] at hm
            have : m - j1 = m - j2 + h := by omega
            rw [this]
        rw [hsum_eq']
        exact Complex.re_le_norm _
      ·
        have hgt : j2 < j1 := by omega
        let h := j1 - j2
        have hsum_eq' : ∑ m ∈ Icc 1 (N + H), Z (m - j1) * star (Z (m - j2)) =
            star (∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)) := by
          have hflt : ∑ m ∈ Icc 1 (N + H), Z (m - j1) * star (Z (m - j2)) =
              ∑ m ∈ (Icc 1 (N + H)).filter (fun m => 1 + j1 ≤ m ∧ m ≤ N + j2),
                z (m - j1) * star (z (m - j2)) := by
            rw [sum_filter]
            refine sum_congr rfl fun m _ => ?_
            dsimp [Z]
            by_cases hc : 1 + j1 ≤ m ∧ m ≤ N + j2
            · rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, if_pos hc]
            · rw [if_neg hc]
              by_cases h1 : 1 ≤ m - j1 ∧ m - j1 ≤ N
              · have h2 : ¬ (1 ≤ m - j2 ∧ m - j2 ≤ N) := by omega
                rw [if_pos h1, if_neg h2, map_zero, mul_zero]
              · rw [if_neg h1, zero_mul]
          rw [hflt, Complex.star_def, map_sum (starRingEnd ℂ)]
          refine Finset.sum_bij (fun m _ => m - j1) ?_ ?_ ?_ ?_
          · intro m hm; rw [mem_filter] at hm; rw [mem_Icc]; omega
          · intro m1 hm1 m2 hm2 heq'; rw [mem_filter] at hm1 hm2; omega
          · intro n hn; rw [mem_Icc] at hn
            exact ⟨n + j1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩, by omega⟩
          · intro m hm; rw [mem_filter] at hm
            have : m - j2 = m - j1 + h := by omega
            rw [this, ← Complex.star_def, star_mul, star_star, mul_comm]
        rw [hsum_eq']
        exact (Complex.re_le_norm _).trans_eq (norm_star _)
    rw [Complex.re_sum]
    calc ∑ j1 ∈ Icc 1 H, (∑ j2 ∈ Icc 1 H,
            ∑ m ∈ Icc 1 (N + H), Z (m - j1) * star (Z (m - j2))).re
        = ∑ j1 ∈ Icc 1 H, ∑ j2 ∈ Icc 1 H,
            (∑ m ∈ Icc 1 (N + H), Z (m - j1) * star (Z (m - j2))).re := by
          refine sum_congr rfl fun j1 _ => Complex.re_sum _ _
      _ ≤ ∑ j1 ∈ Icc 1 H, ∑ j2 ∈ Icc 1 H,
            (if j1 = j2 then (N : ℝ)
             else ‖∑ n ∈ Icc 1 (N - (if j1 < j2 then j2 - j1 else j1 - j2)),
                   z (n + (if j1 < j2 then j2 - j1 else j1 - j2)) * star (z n)‖) := by
          refine sum_le_sum fun j1 hj1 => sum_le_sum fun j2 hj2 => hpair j1 hj1 j2 hj2
      _ ≤ (H : ℝ) * (N : ℝ) +
          2 * (H : ℝ) * ∑ h ∈ Icc 1 (H - 1),
            ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖ := by
          let g : ℕ → ℝ := fun h => ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖
          have hnn : ∀ h, 0 ≤ g h := fun _ => norm_nonneg _
          have hsplit_j : ∀ j1 ∈ Icc 1 H,
              ∑ j2 ∈ Icc 1 H,
                (if j1 = j2 then (N : ℝ) else g (if j1 < j2 then j2 - j1 else j1 - j2)) ≤
              (N : ℝ) + 2 * ∑ h ∈ Icc 1 (H - 1), g h := by
            intro j1 hj1
            rw [mem_Icc] at hj1
            have hdecomp : Icc 1 H = insert j1 ((Icc 1 (j1 - 1)) ∪ (Icc (j1 + 1) H)) := by
              ext k; simp only [mem_Icc, mem_insert, mem_union]; omega
            have hnotmem : j1 ∉ Icc 1 (j1 - 1) ∪ Icc (j1 + 1) H := by
              simp only [mem_union, mem_Icc]; omega
            have hdisj : Disjoint (Icc 1 (j1 - 1)) (Icc (j1 + 1) H) := by
              rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
            rw [hdecomp, sum_insert hnotmem, if_pos rfl, sum_union hdisj]
            have hleft : ∑ j2 ∈ Icc 1 (j1 - 1),
                (if j1 = j2 then (N : ℝ) else g (if j1 < j2 then j2 - j1 else j1 - j2)) ≤
                ∑ h ∈ Icc 1 (H - 1), g h := by
              have heqL : ∑ j2 ∈ Icc 1 (j1 - 1),
                  (if j1 = j2 then (N : ℝ) else g (if j1 < j2 then j2 - j1 else j1 - j2)) =
                  ∑ h ∈ Icc 1 (j1 - 1), g h := by
                refine Finset.sum_bij (fun j2 _ => j1 - j2) ?_ ?_ ?_ ?_
                · intro j2 hj2; rw [mem_Icc] at hj2 ⊢; omega
                · intro a1 ha1 a2 ha2 heq'; rw [mem_Icc] at ha1 ha2; omega
                · intro h hh; rw [mem_Icc] at hh
                  exact ⟨j1 - h, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro j2 hj2; rw [mem_Icc] at hj2
                  rw [if_neg (by omega), if_neg (by omega)]
              rw [heqL]
              exact sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega)) (fun _ _ _ => hnn _)
            have hright : ∑ j2 ∈ Icc (j1 + 1) H,
                (if j1 = j2 then (N : ℝ) else g (if j1 < j2 then j2 - j1 else j1 - j2)) ≤
                ∑ h ∈ Icc 1 (H - 1), g h := by
              have heqR : ∑ j2 ∈ Icc (j1 + 1) H,
                  (if j1 = j2 then (N : ℝ) else g (if j1 < j2 then j2 - j1 else j1 - j2)) =
                  ∑ h ∈ Icc 1 (H - j1), g h := by
                refine Finset.sum_bij (fun j2 _ => j2 - j1) ?_ ?_ ?_ ?_
                · intro j2 hj2; rw [mem_Icc] at hj2 ⊢; omega
                · intro a1 ha1 a2 ha2 heq'; rw [mem_Icc] at ha1 ha2; omega
                · intro h hh; rw [mem_Icc] at hh
                  exact ⟨j1 + h, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                · intro j2 hj2; rw [mem_Icc] at hj2
                  rw [if_neg (by omega), if_pos (by omega)]
              rw [heqR]
              exact sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega)) (fun _ _ _ => hnn _)
            linarith
          calc ∑ j1 ∈ Icc 1 H, ∑ j2 ∈ Icc 1 H,
                (if j1 = j2 then (N : ℝ) else g (if j1 < j2 then j2 - j1 else j1 - j2))
              ≤ ∑ _j1 ∈ Icc 1 H, ((N : ℝ) + 2 * ∑ h ∈ Icc 1 (H - 1), g h) :=
                sum_le_sum hsplit_j
            _ = (H : ℝ) * ((N : ℝ) + 2 * ∑ h ∈ Icc 1 (H - 1), g h) := by
                rw [sum_const, Nat.card_Icc, show H + 1 - 1 = H by omega, nsmul_eq_mul]
            _ = (H : ℝ) * (N : ℝ) + 2 * (H : ℝ) * ∑ h ∈ Icc 1 (H - 1), g h := by ring
  have hNH : ((N + H : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have : N + H ≤ 2 * N := by omega
    exact_mod_cast this
  have hcomb : (H : ℝ) ^ 2 * ‖∑ n ∈ Icc 1 N, z n‖ ^ 2 ≤
      2 * (N : ℝ) * ((H : ℝ) * (N : ℝ) +
        2 * (H : ℝ) * ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖) := by
    have hnn_rhs : 0 ≤ (H : ℝ) * (N : ℝ) +
        2 * (H : ℝ) * ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖ := by
      have : 0 ≤ ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖ :=
        sum_nonneg (fun _ _ => norm_nonneg _)
      positivity
    calc (H : ℝ) ^ 2 * ‖∑ n ∈ Icc 1 N, z n‖ ^ 2
        ≤ ((N + H : ℕ) : ℝ) * ∑ m ∈ Icc 1 (N + H), ‖∑ j ∈ Icc 1 H, Z (m - j)‖ ^ 2 := hCS
      _ ≤ ((N + H : ℕ) : ℝ) * ((H : ℝ) * (N : ℝ) +
            2 * (H : ℝ) * ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖) :=
          mul_le_mul_of_nonneg_left hexpand (Nat.cast_nonneg _)
      _ ≤ 2 * (N : ℝ) * ((H : ℝ) * (N : ℝ) +
            2 * (H : ℝ) * ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖) :=
          mul_le_mul_of_nonneg_right hNH hnn_rhs
  have hH2pos : 0 < (H : ℝ) ^ 2 := by positivity
  have hdiv := (le_div_iff₀' hH2pos).mpr hcomb
  have hrhs :
      2 * (N : ℝ) * ((H : ℝ) * (N : ℝ) +
        2 * (H : ℝ) * ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖) /
      (H : ℝ) ^ 2 =
      2 * (N : ℝ) ^ 2 / (H : ℝ) +
      4 * (N : ℝ) / (H : ℝ) *
        ∑ h ∈ Icc 1 (H - 1), ‖∑ n ∈ Icc 1 (N - h), z (n + h) * star (z n)‖ := by
    field_simp [hHpos.ne']
    ring
  linarith
noncomputable def vdcA (k : ℕ) : ℝ := 1 / ((2 : ℝ) ^ k - 2)
noncomputable def vdcC (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ (k - 2)
noncomputable def vdcD (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ (k - 1)
lemma vdcA_pos {k : ℕ} (hk : 2 ≤ k) : 0 < vdcA k := by
  unfold vdcA
  have h2k : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k - 2 := by linarith
  positivity
lemma vdcA_succ {k : ℕ} (hk : 2 ≤ k) :
    vdcA (k + 1) = (1 / 2) * (vdcA k / (vdcA k + 1)) := by
  unfold vdcA
  have h2k : (4 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h1 : (2 : ℝ) ^ k - 2 ≠ 0 := by linarith
  have h2 : (2 : ℝ) ^ (k + 1) - 2 ≠ 0 := by rw [pow_succ]; linarith
  have h3 : (2 : ℝ) ^ k - 1 ≠ 0 := by linarith
  have hsum : (1 : ℝ) / ((2 : ℝ) ^ k - 2) + 1 = ((2 : ℝ) ^ k - 1) / ((2 : ℝ) ^ k - 2) := by
    rw [one_div, eq_div_iff h1, add_mul, inv_mul_cancel₀ h1]; ring
  rw [hsum, div_div_div_cancel_right₀ h1, pow_succ, one_div_mul_one_div]
  congr 1; ring
lemma vdcC_succ {k : ℕ} (hk : 2 ≤ k) : vdcC (k + 1) = vdcC k / 2 := by
  unfold vdcC
  have h : k + 1 - 2 = (k - 2) + 1 := by omega
  rw [h, pow_succ]
  ring
lemma vdcD_succ {k : ℕ} (hk : 2 ≤ k) : vdcD (k + 1) = vdcD k / 2 := by
  unfold vdcD
  have h : k + 1 - 1 = (k - 1) + 1 := by omega
  rw [h, pow_succ]
  ring
lemma vdcC_le_one {k : ℕ} (_hk : 2 ≤ k) : vdcC k ≤ 1 := by
  unfold vdcC
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k - 2) := one_le_pow₀ (by norm_num)
  exact div_le_one_of_le₀ h1 (by positivity)
lemma iteratedDeriv_shift_sub {k : ℕ} {f : ℝ → ℝ} {a b h : ℝ} (hh : 0 < h)
    (hf : ∀ x ∈ Set.Icc a (b + h), ContDiffAt ℝ (k + 1) f x) :
    (∀ x ∈ Set.Icc a b, ContDiffAt ℝ k (fun y => f (y + h) - f y) x) ∧
    ∀ x ∈ Set.Icc a b, ∃ ξ ∈ Set.Ioo x (x + h),
      iteratedDeriv k (fun y => f (y + h) - f y) x = h * iteratedDeriv (k + 1) f ξ := by
  have hcd_add : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ (k + 1) (fun y => f (y + h)) x := by
    intro x hx
    exact (hf (x + h) ⟨by linarith [hx.1], by linarith [hx.2]⟩).comp x
      (contDiffAt_id.add contDiffAt_const)
  have hcd_id : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ (k + 1) f x :=
    fun x hx => hf x ⟨hx.1, by linarith [hx.2]⟩
  refine ⟨fun x hx => ((hcd_add x hx).sub (hcd_id x hx)).of_le (by norm_cast; omega), ?_⟩
  intro x hx
  have hsub : iteratedDeriv k (fun y => f (y + h) - f y) x =
      iteratedDeriv k (fun y => f (y + h)) x - iteratedDeriv k f x := by
    apply iteratedDeriv_sub
    · exact ((hcd_add x hx).of_le (by norm_cast; omega))
    · exact ((hcd_id x hx).of_le (by norm_cast; omega))
  have hcomp : iteratedDeriv k (fun y => f (y + h)) x = iteratedDeriv k f (x + h) :=
    congrFun (iteratedDeriv_comp_add_const k f h) x
  rw [hsub, hcomp]
  have hdiff : ∀ y ∈ Set.Icc x (x + h), DifferentiableAt ℝ (iteratedDeriv k f) y := by
    intro y hy
    have hy' : y ∈ Set.Icc a (b + h) := ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    have hcd1 : ContDiffAt ℝ 1 (iteratedDeriv k f) y :=
      contDiffAt_iteratedDeriv ((hf y hy').of_le (by norm_cast; omega))
    exact hcd1.differentiableAt (by norm_num)
  have hcont : ContinuousOn (iteratedDeriv k f) (Set.Icc x (x + h)) :=
    fun y hy => (hdiff y hy).continuousAt.continuousWithinAt
  have hdiff_oo : DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo x (x + h)) :=
    fun y hy => (hdiff y (Set.Ioo_subset_Icc_self hy)).differentiableWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (iteratedDeriv k f) (by linarith : x < x + h)
    hcont hdiff_oo
  refine ⟨ξ, hξ, ?_⟩
  rw [iteratedDeriv_succ]
  have hsubx : x + h - x = h := by ring
  rw [hsubx, eq_div_iff hh.ne'] at hslope
  linarith
lemma vdc_kth_deriv : ∀ k : ℕ, 2 ≤ k →
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {a lam α : ℝ}, 0 < lam → lam ≤ 1 → 1 ≤ α →
        ∀ {f : ℝ → ℝ}, (∀ x ∈ Set.Icc a (a + (N : ℝ) + 1), ContDiffAt ℝ k f x) →
        (∀ x ∈ Set.Icc a (a + (N : ℝ) + 1),
          lam ≤ iteratedDeriv k f x ∧ iteratedDeriv k f x ≤ α * lam) →
        ‖∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))‖ ≤
          C * α * (N : ℝ) * (lam ^ vdcA k + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨45, by norm_num, ?_⟩
    intro N hN a lam α hlam0 hlam1 hα f hf h2
    have hbd := vdc_second_deriv hN hlam0 hlam1 hα hf h2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hA : vdcA 2 = 1 / 2 := by unfold vdcA; norm_num
    have hC : vdcC 2 = 1 := by unfold vdcC; norm_num
    have hD : vdcD 2 = 1 / 2 := by unfold vdcD; norm_num
    rw [hA, hC, hD, Real.rpow_neg_one]
    have hmul : (N : ℝ) * ((N : ℝ)⁻¹ * lam ^ (-(1 / 2 : ℝ))) = lam ^ (-(1 / 2 : ℝ)) := by
      field_simp [hNpos.ne']
    have hrhs : 45 * α * (N : ℝ) * (lam ^ (1 / 2 : ℝ) + (N : ℝ)⁻¹ * lam ^ (-(1 / 2 : ℝ))) =
        45 * α * ((N : ℝ) * lam ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ))) := by
      calc 45 * α * (N : ℝ) * (lam ^ (1 / 2 : ℝ) + (N : ℝ)⁻¹ * lam ^ (-(1 / 2 : ℝ)))
          = 45 * α * ((N : ℝ) * lam ^ (1 / 2 : ℝ) + (N : ℝ) * ((N : ℝ)⁻¹ * lam ^ (-(1 / 2 : ℝ)))) := by ring
        _ = 45 * α * ((N : ℝ) * lam ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2 : ℝ))) := by rw [hmul]
    linarith
  | succ k hk ih =>
    obtain ⟨Ck, hCk1, hIH⟩ := ih
    refine ⟨Real.sqrt (4 + 4 * Ck) + 2, by linarith [Real.sqrt_nonneg (4 + 4 * Ck)], ?_⟩
    intro N hN a lam α hlam0 hlam1 hα f hf hk1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hAk_pos : 0 < vdcA k := vdcA_pos hk
    let eH : ℝ := vdcA k / (vdcA k + 1)
    have heH_pos : 0 < eH := by positivity
    have heH_lt1 : eH < 1 := by dsimp [eH]; rw [div_lt_one (by linarith)]; linarith
    have h2A : 2 * vdcA (k + 1) = eH := by rw [vdcA_succ hk]; dsimp [eH]; ring
    have hpow_ge1 : 1 ≤ lam ^ (-eH) := by
      rw [Real.rpow_neg hlam0.le, one_le_inv₀ (Real.rpow_pos_of_pos hlam0 _)]
      exact Real.rpow_le_one hlam0.le hlam1 heH_pos.le
    let H0 : ℕ := ⌊lam ^ (-eH)⌋₊
    have hH0_ge1 : 1 ≤ H0 := Nat.le_floor (by simpa using hpow_ge1)
    let H : ℕ := min N H0
    have hH1 : 1 ≤ H := le_min hN hH0_ge1
    have hHN : H ≤ N := min_le_left N H0
    have hH_le_H0 : H ≤ H0 := min_le_right N H0
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
    have hH_le_pow : (H : ℝ) ≤ lam ^ (-eH) :=
      (Nat.cast_le.mpr hH_le_H0).trans (Nat.floor_le (by positivity))
    have hHlam_le1 : (H : ℝ) * lam ≤ 1 := by
      calc (H : ℝ) * lam ≤ lam ^ (-eH) * lam := mul_le_mul_of_nonneg_right hH_le_pow hlam0.le
        _ = lam ^ (-eH) * lam ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = lam ^ (1 - eH) := by rw [← Real.rpow_add hlam0]; congr 1; ring
        _ ≤ 1 := Real.rpow_le_one hlam0.le hlam1 (by linarith)
    have hHlam_ak : ((H : ℝ) * lam) ^ vdcA k ≤ lam ^ eH := by
      have h1 : (H : ℝ) * lam ≤ lam ^ (1 - eH) := by
        calc (H : ℝ) * lam ≤ lam ^ (-eH) * lam ^ (1 : ℝ) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right hH_le_pow hlam0.le
          _ = lam ^ (1 - eH) := by rw [← Real.rpow_add hlam0]; congr 1; ring
      calc ((H : ℝ) * lam) ^ vdcA k ≤ (lam ^ (1 - eH)) ^ vdcA k :=
            Real.rpow_le_rpow (by positivity) h1 hAk_pos.le
        _ = lam ^ ((1 - eH) * vdcA k) := (Real.rpow_mul hlam0.le _ _).symm
        _ = lam ^ eH := by
            congr 1; dsimp [eH]; field_simp [(by linarith : vdcA k + 1 ≠ 0)]; ring
    have hA := weyl_vdc_A hH1 hHN (z := fun n => eUnit (f (a + (n : ℝ))))
      (fun n => (norm_eUnit _).le)
    have hinner : ∀ h ∈ Icc 1 (H - 1),
        ‖∑ n ∈ Icc 1 (N - h),
          eUnit (f (a + ((n + h : ℕ) : ℝ))) * star (eUnit (f (a + (n : ℝ))))‖ ≤
        Ck * α * (N : ℝ) * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
      intro h hh
      rw [mem_Icc] at hh
      have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have hNh1 : 1 ≤ N - h := by omega
      have hNh_pos : (0 : ℝ) < ((N - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - h)
      have hNh_le : ((N - h : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N h
      have hshift_sum :
          ∑ n ∈ Icc 1 (N - h),
            eUnit (f (a + ((n + h : ℕ) : ℝ))) * star (eUnit (f (a + (n : ℝ)))) =
          ∑ n ∈ Icc 1 (N - h),
            eUnit ((fun y => f (y + (h : ℝ)) - f y) (a + (n : ℝ))) := by
        refine sum_congr rfl fun n _ => ?_
        rw [← eUnit_sub]
        congr 1
        push_cast; ring
      rw [hshift_sum]
      have hsub_dom : ∀ x ∈ Set.Icc a (a + ((N - h : ℕ) : ℝ) + 1 + (h : ℝ)), ContDiffAt ℝ (k + 1) f x := by
        intro x hx
        refine hf x ⟨hx.1, ?_⟩
        have hcast : ((N - h : ℕ) : ℝ) + (h : ℝ) = (N : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel (by omega : h ≤ N)
        linarith [hx.2]
      obtain ⟨hg_cd, hg_mvt⟩ := iteratedDeriv_shift_sub hhpos hsub_dom
      have hmu0 : 0 < (h : ℝ) * lam := mul_pos hhpos hlam0
      have hmu1 : (h : ℝ) * lam ≤ 1 := by
        calc (h : ℝ) * lam ≤ (H : ℝ) * lam := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : h ≤ H)) hlam0.le
          _ ≤ 1 := hHlam_le1
      have hg_bd : ∀ x ∈ Set.Icc a (a + ((N - h : ℕ) : ℝ) + 1),
          (h : ℝ) * lam ≤ iteratedDeriv k (fun y => f (y + (h : ℝ)) - f y) x ∧
          iteratedDeriv k (fun y => f (y + (h : ℝ)) - f y) x ≤ α * ((h : ℝ) * lam) := by
        intro x hx
        obtain ⟨ξ, hξ, hξ_eq⟩ := hg_mvt x hx
        have hξ_mem : ξ ∈ Set.Icc a (a + (N : ℝ) + 1) := by
          have hcast : ((N - h : ℕ) : ℝ) + (h : ℝ) = (N : ℝ) := by
            exact_mod_cast Nat.sub_add_cancel (by omega : h ≤ N)
          exact ⟨by linarith [hx.1, hξ.1], by linarith [hx.2, hξ.2]⟩
        have hfk := hk1 ξ hξ_mem
        rw [hξ_eq]
        constructor
        · exact mul_le_mul_of_nonneg_left hfk.1 hhpos.le
        · calc (h : ℝ) * iteratedDeriv (k + 1) f ξ ≤ (h : ℝ) * (α * lam) :=
                mul_le_mul_of_nonneg_left hfk.2 hhpos.le
            _ = α * ((h : ℝ) * lam) := by ring
      have hstep := hIH hNh1 hmu0 hmu1 hα hg_cd hg_bd
      have ht1 : ((N - h : ℕ) : ℝ) * ((h : ℝ) * lam) ^ vdcA k ≤ (N : ℝ) * lam ^ eH := by
        calc ((N - h : ℕ) : ℝ) * ((h : ℝ) * lam) ^ vdcA k
            ≤ (N : ℝ) * ((H : ℝ) * lam) ^ vdcA k := by
              gcongr
              exact_mod_cast (by omega : h ≤ H)
          _ ≤ (N : ℝ) * lam ^ eH := mul_le_mul_of_nonneg_left hHlam_ak hNpos.le
      have ht2 : ((N - h : ℕ) : ℝ) * (((N - h : ℕ) : ℝ) ^ (-vdcC k) * ((h : ℝ) * lam) ^ (-vdcD k)) ≤
          (N : ℝ) * ((N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
        have h1ck : 0 ≤ 1 - vdcC k := by linarith [vdcC_le_one hk]
        have hNpow1 : ((N - h : ℕ) : ℝ) * ((N - h : ℕ) : ℝ) ^ (-vdcC k) =
            ((N - h : ℕ) : ℝ) ^ (1 - vdcC k) := by
          calc ((N - h : ℕ) : ℝ) * ((N - h : ℕ) : ℝ) ^ (-vdcC k)
              = ((N - h : ℕ) : ℝ) ^ (1 : ℝ) * ((N - h : ℕ) : ℝ) ^ (-vdcC k) := by rw [Real.rpow_one]
            _ = ((N - h : ℕ) : ℝ) ^ (1 + -vdcC k) := (Real.rpow_add hNh_pos _ _).symm
            _ = ((N - h : ℕ) : ℝ) ^ (1 - vdcC k) := by rw [sub_eq_add_neg]
        have hNpow2 : (N : ℝ) * (N : ℝ) ^ (-vdcC k) = (N : ℝ) ^ (1 - vdcC k) := by
          calc (N : ℝ) * (N : ℝ) ^ (-vdcC k)
              = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-vdcC k) := by rw [Real.rpow_one]
            _ = (N : ℝ) ^ (1 + -vdcC k) := (Real.rpow_add hNpos _ _).symm
            _ = (N : ℝ) ^ (1 - vdcC k) := by rw [sub_eq_add_neg]
        have hNle : ((N - h : ℕ) : ℝ) ^ (1 - vdcC k) ≤ (N : ℝ) ^ (1 - vdcC k) :=
          Real.rpow_le_rpow hNh_pos.le hNh_le h1ck
        have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh.1
        have hd_pos : 0 < vdcD k := by unfold vdcD; positivity
        have hh_pow : (h : ℝ) ^ (-vdcD k) ≤ 1 := by
          rw [Real.rpow_neg hhpos.le, inv_le_one₀ (Real.rpow_pos_of_pos hhpos _)]
          exact Real.one_le_rpow hh_ge1 hd_pos.le
        have hmul_pow : ((h : ℝ) * lam) ^ (-vdcD k) ≤ lam ^ (-vdcD k) := by
          rw [Real.mul_rpow hhpos.le hlam0.le]
          calc (h : ℝ) ^ (-vdcD k) * lam ^ (-vdcD k) ≤ 1 * lam ^ (-vdcD k) :=
                mul_le_mul_of_nonneg_right hh_pow (Real.rpow_nonneg hlam0.le _)
            _ = lam ^ (-vdcD k) := one_mul _
        calc ((N - h : ℕ) : ℝ) * (((N - h : ℕ) : ℝ) ^ (-vdcC k) * ((h : ℝ) * lam) ^ (-vdcD k))
            = (((N - h : ℕ) : ℝ) * ((N - h : ℕ) : ℝ) ^ (-vdcC k)) * ((h : ℝ) * lam) ^ (-vdcD k) := by ring
          _ = ((N - h : ℕ) : ℝ) ^ (1 - vdcC k) * ((h : ℝ) * lam) ^ (-vdcD k) := by rw [hNpow1]
          _ ≤ (N : ℝ) ^ (1 - vdcC k) * lam ^ (-vdcD k) :=
              mul_le_mul hNle hmul_pow (Real.rpow_nonneg hmu0.le _) (Real.rpow_nonneg hNpos.le _)
          _ = (N : ℝ) * ((N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by rw [← hNpow2]; ring
      calc ‖∑ n ∈ Icc 1 (N - h),
              eUnit ((fun y => f (y + (h : ℝ)) - f y) (a + (n : ℝ)))‖
          ≤ Ck * α * ((N - h : ℕ) : ℝ) *
              (((h : ℝ) * lam) ^ vdcA k + ((N - h : ℕ) : ℝ) ^ (-vdcC k) * ((h : ℝ) * lam) ^ (-vdcD k)) := hstep
        _ = Ck * α * (((N - h : ℕ) : ℝ) * ((h : ℝ) * lam) ^ vdcA k +
              ((N - h : ℕ) : ℝ) * (((N - h : ℕ) : ℝ) ^ (-vdcC k) * ((h : ℝ) * lam) ^ (-vdcD k))) := by ring
        _ ≤ Ck * α * ((N : ℝ) * lam ^ eH + (N : ℝ) * ((N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k))) := by
              exact mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity)
        _ = Ck * α * (N : ℝ) * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by ring
    have hinvH : 1 / (H : ℝ) ≤ 2 * lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k) := by
      dsimp [H]
      by_cases hmin : N ≤ H0
      · rw [min_eq_left hmin]
        have h1 : 1 / (N : ℝ) ≤ (N : ℝ) ^ (-vdcC k) := by
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by linarith [vdcC_le_one hk])
        have hlam_ge1 : 1 ≤ lam ^ (-vdcD k) := by
          rw [Real.rpow_neg hlam0.le, one_le_inv₀ (Real.rpow_pos_of_pos hlam0 _)]
          exact Real.rpow_le_one hlam0.le hlam1 (by unfold vdcD; positivity)
        have h2 : (N : ℝ) ^ (-vdcC k) ≤ (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k) :=
          le_mul_of_one_le_right (Real.rpow_nonneg hNpos.le _) hlam_ge1
        have h3 : 0 ≤ 2 * lam ^ eH := by positivity
        linarith
      · push Not at hmin
        rw [min_eq_right hmin.le]
        have hH0_gt : lam ^ (-eH) < (H0 : ℝ) + 1 := Nat.lt_floor_add_one _
        have hH0_ge : lam ^ (-eH) ≤ 2 * (H0 : ℝ) := by
          have : (1 : ℝ) ≤ (H0 : ℝ) := by exact_mod_cast hH0_ge1
          linarith
        have h1 : 1 / (H0 : ℝ) ≤ 2 * lam ^ eH := by
          have hH0_pos : (0 : ℝ) < (H0 : ℝ) := by exact_mod_cast (by omega : 0 < H0)
          rw [div_le_iff₀ hH0_pos]
          have hmul : lam ^ eH * lam ^ (-eH) = 1 := by
            rw [← Real.rpow_add hlam0, add_neg_cancel, Real.rpow_zero]
          calc (1 : ℝ) = lam ^ eH * lam ^ (-eH) := hmul.symm
            _ ≤ lam ^ eH * (2 * (H0 : ℝ)) := mul_le_mul_of_nonneg_left hH0_ge (Real.rpow_nonneg hlam0.le _)
            _ = 2 * lam ^ eH * (H0 : ℝ) := by ring
        have h2 : 0 ≤ (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k) := by positivity
        linarith
    have hsum_le : ∑ h ∈ Icc 1 (H - 1),
        ‖∑ n ∈ Icc 1 (N - h),
          eUnit (f (a + ((n + h : ℕ) : ℝ))) * star (eUnit (f (a + (n : ℝ))))‖ ≤
        (H : ℝ) * (Ck * α * (N : ℝ) * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k))) := by
      calc ∑ h ∈ Icc 1 (H - 1),
            ‖∑ n ∈ Icc 1 (N - h),
              eUnit (f (a + ((n + h : ℕ) : ℝ))) * star (eUnit (f (a + (n : ℝ))))‖
          ≤ ∑ _h ∈ Icc 1 (H - 1),
              (Ck * α * (N : ℝ) * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k))) :=
            sum_le_sum hinner
        _ = ((Icc 1 (H - 1)).card : ℝ) *
              (Ck * α * (N : ℝ) * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k))) := by simp
        _ ≤ (H : ℝ) * (Ck * α * (N : ℝ) * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k))) := by
            have hcard : ((Icc 1 (H - 1)).card : ℝ) ≤ (H : ℝ) := by
              rw [Nat.card_Icc]; exact_mod_cast (by omega : H - 1 + 1 - 1 ≤ H)
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
    have hsq_bd : ‖∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))‖ ^ 2 ≤
        (4 + 4 * Ck) * α ^ 2 * (N : ℝ) ^ 2 *
          (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
      have hα_le_sq : α ≤ α ^ 2 := by nlinarith
      have h1_le_sq : 1 ≤ α ^ 2 := by nlinarith
      have hterm1 : 2 * (N : ℝ) ^ 2 / (H : ℝ) ≤
          4 * α ^ 2 * (N : ℝ) ^ 2 * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
        have hstep1 : 2 * (N : ℝ) ^ 2 / (H : ℝ) = 2 * (N : ℝ) ^ 2 * (1 / (H : ℝ)) := by ring
        rw [hstep1]
        have hnn : 0 ≤ lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k) := by positivity
        calc 2 * (N : ℝ) ^ 2 * (1 / (H : ℝ))
            ≤ 2 * (N : ℝ) ^ 2 * (2 * lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) :=
              mul_le_mul_of_nonneg_left hinvH (by positivity)
          _ ≤ 4 * (N : ℝ) ^ 2 * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
              have : 0 ≤ (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k) := by positivity
              nlinarith
          _ ≤ 4 * α ^ 2 * (N : ℝ) ^ 2 * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
              have : 0 ≤ (N : ℝ) ^ 2 * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by positivity
              nlinarith
      have hterm2 : 4 * (N : ℝ) / (H : ℝ) *
          ∑ h ∈ Icc 1 (H - 1),
            ‖∑ n ∈ Icc 1 (N - h),
              eUnit (f (a + ((n + h : ℕ) : ℝ))) * star (eUnit (f (a + (n : ℝ))))‖ ≤
          4 * Ck * α ^ 2 * (N : ℝ) ^ 2 * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
        calc 4 * (N : ℝ) / (H : ℝ) *
              ∑ h ∈ Icc 1 (H - 1),
                ‖∑ n ∈ Icc 1 (N - h),
                  eUnit (f (a + ((n + h : ℕ) : ℝ))) * star (eUnit (f (a + (n : ℝ))))‖
            ≤ 4 * (N : ℝ) / (H : ℝ) *
              ((H : ℝ) * (Ck * α * (N : ℝ) * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)))) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ = 4 * Ck * α * (N : ℝ) ^ 2 * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
              field_simp [hHpos.ne']
          _ ≤ 4 * Ck * α ^ 2 * (N : ℝ) ^ 2 * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
              have : 0 ≤ 4 * Ck * (N : ℝ) ^ 2 * (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by positivity
              nlinarith
      linarith
    have hsqrt_le : Real.sqrt (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) ≤
        lam ^ vdcA (k + 1) + (N : ℝ) ^ (-vdcC (k + 1)) * lam ^ (-vdcD (k + 1)) := by
      have ht1 : Real.sqrt (lam ^ eH) = lam ^ vdcA (k + 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hlam0.le, ← h2A]; congr 1; ring
      have ht2 : Real.sqrt ((N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) =
          (N : ℝ) ^ (-vdcC (k + 1)) * lam ^ (-vdcD (k + 1)) := by
        rw [Real.sqrt_mul (Real.rpow_nonneg hNpos.le _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hlam0.le, vdcC_succ hk, vdcD_succ hk]
        congr 1 <;> congr 1 <;> ring
      rw [← ht1, ← ht2]
      have hnn1 : 0 ≤ Real.sqrt (lam ^ eH) := Real.sqrt_nonneg _
      have hnn2 : 0 ≤ Real.sqrt ((N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := Real.sqrt_nonneg _
      rw [Real.sqrt_le_left (by positivity)]
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith
    have hnorm_le : ‖∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))‖ ≤
        Real.sqrt (4 + 4 * Ck) * α * (N : ℝ) *
          (lam ^ vdcA (k + 1) + (N : ℝ) ^ (-vdcC (k + 1)) * lam ^ (-vdcD (k + 1))) := by
      have h1 := Real.sqrt_le_sqrt hsq_bd
      rw [Real.sqrt_sq (norm_nonneg _)] at h1
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith), Real.sqrt_sq hNpos.le] at h1
      calc ‖∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))‖
          ≤ Real.sqrt (4 + 4 * Ck) * α * (N : ℝ) *
              Real.sqrt (lam ^ eH + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := h1
        _ ≤ Real.sqrt (4 + 4 * Ck) * α * (N : ℝ) *
              (lam ^ vdcA (k + 1) + (N : ℝ) ^ (-vdcC (k + 1)) * lam ^ (-vdcD (k + 1))) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    have hnn : 0 ≤ α * (N : ℝ) * (lam ^ vdcA (k + 1) + (N : ℝ) ^ (-vdcC (k + 1)) * lam ^ (-vdcD (k + 1))) := by
      positivity
    nlinarith
lemma vdc_kth_deriv_abs {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {a lam α : ℝ}, 0 < lam → lam ≤ 1 → 1 ≤ α →
        ∀ {f : ℝ → ℝ}, (∀ x ∈ Set.Icc a (a + (N : ℝ) + 1), ContDiffAt ℝ k f x) →
        ((∀ x ∈ Set.Icc a (a + (N : ℝ) + 1), lam ≤ iteratedDeriv k f x ∧ iteratedDeriv k f x ≤ α * lam) ∨
         (∀ x ∈ Set.Icc a (a + (N : ℝ) + 1), lam ≤ -(iteratedDeriv k f x) ∧ -(iteratedDeriv k f x) ≤ α * lam)) →
        ‖∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))‖ ≤
          C * α * (N : ℝ) * (lam ^ vdcA k + (N : ℝ) ^ (-vdcC k) * lam ^ (-vdcD k)) := by
  obtain ⟨C, hC1, hpos⟩ := vdc_kth_deriv k hk
  refine ⟨C, hC1, ?_⟩
  intro N hN a lam α hlam0 hlam1 hα f hf hsign
  rcases hsign with hp | hn
  · exact hpos hN hlam0 hlam1 hα hf hp
  · have hneg_cd : ∀ x ∈ Set.Icc a (a + (N : ℝ) + 1), ContDiffAt ℝ k (fun y => -f y) x :=
      fun x hx => (hf x hx).neg
    have hneg_bd : ∀ x ∈ Set.Icc a (a + (N : ℝ) + 1),
        lam ≤ iteratedDeriv k (fun y => -f y) x ∧ iteratedDeriv k (fun y => -f y) x ≤ α * lam := by
      intro x hx
      have hnd : iteratedDeriv k (fun y => -f y) x = -(iteratedDeriv k f x) := iteratedDeriv_neg k f x
      rw [hnd]
      exact hn x hx
    have hres := hpos hN hlam0 hlam1 hα hneg_cd hneg_bd
    have hstar : ‖∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))‖ =
        ‖∑ n ∈ Icc 1 N, eUnit (-f (a + (n : ℝ)))‖ := by
      have : ∑ n ∈ Icc 1 N, eUnit (-f (a + (n : ℝ))) =
          star (∑ n ∈ Icc 1 N, eUnit (f (a + (n : ℝ)))) := by
        rw [Complex.star_def, map_sum (starRingEnd ℂ)]
        refine sum_congr rfl fun n _ => eUnit_neg _
      rw [this, norm_star]
    rw [hstar]
    exact hres
end
end E67H2

-- ===== Bernoulli =====
/-! The sawtooth sandwich and the truncated Fourier series of the second Bernoulli function.
Taken unchanged from the accepted lefttosolve proof `proofs/Erdos375.erdos_375.variants.bounded_gap.lean`
(lines 233–459; credit in NOTICE). -/
section
/- 用周期二次 Bernoulli 多项式的差分在跳点两侧控制锯齿函数。 -/

namespace Erdos375Envelope

noncomputable def B (x : ℝ) : ℝ := bernoulliFun 2 (Int.fract x)

/-- 差分窗口最多穿过一个整数。跳过整数时，前向斜率降低、后向斜率升高。 -/
theorem sandwich (x d : ℝ) (hd : 0 < d) (hd' : d ≤ 1) :
    (B (x+d) - B x)/(2*d) - d/2 ≤ Int.fract x - 1/2 ∧
    Int.fract x - 1/2 ≤ (B x - B (x-d))/(2*d) + d/2 := by
  let r := Int.fract x
  have hr : 0 ≤ r := Int.fract_nonneg _
  have hr' : r < 1 := Int.fract_lt_one _
  have shift (s : ℝ) : Int.fract (x+s) = Int.fract (r+s) := by
    conv_lhs => rw [← Int.fract_add_floor x]
    rw [add_right_comm, Int.fract_add_intCast]
  have hplus := shift d
  have hminus : Int.fract (x-d) = Int.fract (r-d) := by simpa [sub_eq_add_neg] using shift (-d)
  simp only [B, bernoulliFun_two, hplus, hminus]
  change _ - _ ≤ r - 1/2 ∧ r - 1/2 ≤ _ + _
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    by_cases h : r+d < 1
    · rw [Int.fract_eq_self.mpr ⟨by linarith, h⟩]
      dsimp [r] at *
      nlinarith
    · rw [← Int.fract_sub_one (r+d), Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      dsimp [r] at *
      nlinarith
  · rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    by_cases h : 0 ≤ r-d
    · rw [Int.fract_eq_self.mpr ⟨h, by linarith⟩]
      dsimp [r] at *
      nlinarith
    · rw [← Int.fract_add_one (r-d), (Int.fract_eq_self (a := r-d+1)).mpr ⟨by linarith, by linarith⟩]
      dsimp [r] at *
      nlinarith

end Erdos375Envelope
end

section
/- Erdős 375 的锯齿误差：将逐点三角多项式上界转化为区间和的上界。 -/

open Finset

namespace Erdos375Fourier

/-- 此处锯齿在整数上取 1/2，整数商的端点也包含在内。 -/
theorem centered_quotient (t d : ℕ) :
    ((t / d : ℕ) : ℝ) - (t : ℝ) / d + 1/2 =
      1/2 - Int.fract ((t : ℝ) / d) := by
  rw [Int.fract, Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv]
  rw [Int.cast_natCast]
  ring

/-- 频率从 1 开始编号。上界的常数项和每个非零频率分别求和。 -/
theorem sum_le_of_majorant {ι : Type*} (s : Finset ι) {H : ℕ}
    (v : ι → ℝ) (z : Fin H → ι → ℂ) (c : Fin H → ℂ) (η B : ℝ)
    (hc : ∀ h, ‖c h‖ ≤ 1) (hz : ∀ h, ‖∑ i ∈ s, z h i‖ ≤ B)
    (hv : ∀ i ∈ s, v i ≤ η + ∑ h, (c h * z h i).re) :
    ∑ i ∈ s, v i ≤ s.card * η + H * B := by
  have hfreq (h : Fin H) : ∑ i ∈ s, (c h * z h i).re ≤ B := by
    rw [← Complex.re_sum, ← Finset.mul_sum]
    calc
      _ ≤ ‖c h * ∑ i ∈ s, z h i‖ := Complex.re_le_norm _
      _ = _ := norm_mul _ _
      _ ≤ 1 * ‖∑ i ∈ s, z h i‖ := mul_le_mul_of_nonneg_right (hc h) (norm_nonneg _)
      _ ≤ B := by simpa using hz h
  calc
    _ ≤ ∑ i ∈ s, (η + ∑ h, (c h * z h i).re) := sum_le_sum hv
    _ = s.card * η + ∑ h, ∑ i ∈ s, (c h * z h i).re := by
      rw [sum_add_distrib, sum_comm (s := s) (t := univ)]
      simp
    _ ≤ _ := by
      gcongr
      simpa using (sum_le_sum (fun h (_ : h ∈ (univ : Finset (Fin H))) => hfreq h))

/-- 取截断阶数 N^12。即使舍去傅里叶系数的衰减，仍留有两个幂次余量。 -/
theorem truncation_budget {N K : ℕ} (hN : 2 ≤ N) (hK : K ≤ N^504) :
    (K : ℝ) * (1/(N:ℝ)^12) + (N:ℝ)^12 * (10*(N:ℝ)^484)
      ≤ 1000*(N:ℝ)^498 := by
  have hone : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hpos : (0 : ℝ) < N := by linarith
  have h₁ : (K : ℝ) * (1/(N:ℝ)^12) ≤ (N:ℝ)^492 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    rw [← pow_add]
    exact_mod_cast hK
  have h₂ : (N:ℝ)^12 * (10*(N:ℝ)^484) = 10*(N:ℝ)^496 := by
    rw [mul_left_comm, ← pow_add]
  have h₃ := pow_le_pow_right₀ hone (show 492 ≤ 498 by decide)
  have h₄ := pow_le_pow_right₀ hone (show 496 ≤ 498 by decide)
  linarith [show 0 ≤ (N:ℝ)^498 by positivity]

/-- 原始 H3 的有限样本形式。剩余条件是一个与素数无关的三角多项式逼近。 -/
theorem centered_sum_of_polynomials {ι : Type*} (S : Finset ι) (t : ℕ) (d : ι → ℕ)
    {N : ℕ} (hN : 2 ≤ N) (hS : S.card ≤ N^504)
    (wave : ℕ → ℝ → ℂ)
    (hmoment : ∀ h, 1 ≤ h → h ≤ N^20 →
      ‖∑ i ∈ S, wave h ((t : ℝ) / d i)‖ ≤ 10*(N:ℝ)^484)
    (hpoly : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∃ c : Fin (N^12) → ℂ, (∀ h, ‖c h‖ ≤ 1) ∧ ∀ x : ℝ,
        σ * (1/2 - Int.fract x) ≤ 1/(N:ℝ)^12 +
          ∑ h, (c h * wave (h.val+1) x).re) :
    |∑ i ∈ S, (((t / d i : ℕ) : ℝ) - (t:ℝ) / d i + 1/2)| ≤ 1000*(N:ℝ)^498 := by
  let v := fun i => ((t / d i : ℕ) : ℝ) - (t:ℝ) / d i + 1/2
  have hsign (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : σ * ∑ i ∈ S, v i ≤ 1000*(N:ℝ)^498 := by
    obtain ⟨c, hc, hpoint⟩ := hpoly σ hσ
    have hcut : N^12 ≤ N^20 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [Finset.mul_sum]
    apply le_trans (sum_le_of_majorant S (fun i => σ * v i)
      (fun h i => wave (h.val+1) ((t:ℝ) / d i)) c _ _ hc
      (fun h => hmoment _ (by omega) (le_trans h.isLt hcut)) ?_)
    · simpa using truncation_budget hN hS
    · intro i _
      dsimp only [v]
      rw [centered_quotient]
      simpa only [one_div] using hpoint ((t:ℝ) / d i)
  change |∑ i ∈ S, v i| ≤ _
  exact abs_le.mpr ⟨by linarith [hsign (-1) (Or.inr rfl)], by simpa using hsign 1 (Or.inl rfl)⟩

/-- 对所有样本作同一平移，只会给指数和乘上一个模长为一的复数。 -/
private theorem shifted_cos_le {ι : Type*} (S : Finset ι) (x : ι → ℝ) (s ω : ℝ) :
    |∑ i ∈ S, Real.cos (ω*(x i+s))| ≤
    ‖∑ i ∈ S, Complex.exp ((ω*x i : ℝ) * Complex.I)‖ := by
  simp_rw [← Complex.exp_ofReal_mul_I_re, mul_add, Complex.ofReal_add, add_mul,
    Complex.exp_add]
  rw [← Complex.re_sum, ← Finset.sum_mul]
  simpa only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] using
    Complex.abs_re_le_norm ((∑ i ∈ S, Complex.exp (↑(ω*x i) * Complex.I)) *
      Complex.exp (↑(ω*s) * Complex.I))

/-- 逐项的 1/n² 权重可求和，界与截断的频率个数无关。 -/
theorem shifted_bernoulli_sum {ι : Type*} (S : Finset ι) (x : ι → ℝ) (shift : ℝ)
    (H : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ h : ℕ, 1 ≤ h → h ≤ H →
      ‖∑ i ∈ S, Complex.exp (((2*Real.pi*h*x i : ℝ) : ℂ) * Complex.I)‖ ≤ M)
    (htr : ∀ w : ℝ, |Real.pi^2*(Int.fract w ^ 2 - Int.fract w + 1/6) -
      ∑ n ∈ range (H+1), (1 / (n:ℝ)^2) * Real.cos (2*Real.pi*n*w)| ≤ 1/(H:ℝ)) :
    |∑ i ∈ S, Real.pi^2*(Int.fract (x i+shift)^2 - Int.fract (x i+shift) + 1/6)| ≤
      S.card/(H:ℝ) + 2*M := by
  let b := fun i => Real.pi^2*(Int.fract (x i+shift)^2 - Int.fract (x i+shift) + 1/6)
  let term := fun (n : ℕ) i => 1/(n:ℝ)^2 * Real.cos (2*Real.pi*n*(x i+shift))
  let F := fun i => ∑ n ∈ range (H+1), term n i
  have hE : |∑ i ∈ S, (b i - F i)| ≤ S.card/(H:ℝ) := calc
    _ ≤ ∑ i ∈ S, |b i-F i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, 1/(H:ℝ) := sum_le_sum fun i _ => htr _
    _ = _ := by simp [div_eq_mul_inv]
  have hcoef : (∑ n ∈ range (H+1), 1/(n:ℝ)^2) ≤ 2 := by
    have hs := hasSum_zeta_two.summable.sum_le_tsum (range (H+1))
      (fun (n : ℕ) _ => by positivity)
    rw [hasSum_zeta_two.tsum_eq] at hs
    exact hs.trans (by nlinarith [Real.pi_lt_d2, Real.pi_pos])
  have hfreq (n : ℕ) (hn : n ∈ range (H+1)) : |∑ i ∈ S, term n i| ≤ (1/(n:ℝ)^2) * M := by
    by_cases hn0 : n = 0
    · simp [hn0, term]
    simp only [term, ← mul_sum, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)^2)]
    exact mul_le_mul_of_nonneg_left ((shifted_cos_le S x shift (2*Real.pi*n)).trans
      (hm n (by omega) (by have := mem_range.mp hn; omega))) (by positivity)
  have hF : |∑ i ∈ S, F i| ≤ 2*M := by
    dsimp only [F]
    rw [sum_comm]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum hfreq).trans
      (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hcoef hM))
  change |∑ i ∈ S, b i| ≤ _
  have hsplit : (∑ i ∈ S, b i) = (∑ i ∈ S, (b i - F i)) + ∑ i ∈ S, F i := by
    rw [Finset.sum_sub_distrib, sub_add_cancel]
  rw [hsplit]
  exact (abs_add_le ..).trans (add_le_add hE hF)

end Erdos375Fourier
end

section
open Filter Finset

namespace Erdos375Bernoulli

private theorem series (x : ℝ) :
    HasSum (fun n : ℕ => (1/(n:ℝ)^2) * Real.cos (2*Real.pi*n*x))
      (Real.pi^2 * (Int.fract x ^ 2 - Int.fract x + 1/6)) := by
  have hs := hasSum_one_div_nat_pow_mul_cos (k := 1) (by decide)
    (x := Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hcos (n : ℕ) : Real.cos (2*Real.pi*n*Int.fract x) = Real.cos (2*Real.pi*n*x) := by
    rw [Int.fract]
    convert Real.cos_sub_int_mul_two_pi (2*Real.pi*n*x) ((n:ℤ)*⌊x⌋) using 2 <;> push_cast <;> ring
  simp only [show 2*1 = 2 by decide, hcos] at hs
  convert hs using 1
  change _ = _ * bernoulliFun 2 (Int.fract x)
  rw [bernoulliFun_two]
  norm_num [Nat.factorial] <;> ring_nf <;> simp

/-- 在正整数频率 H 截断二次 Bernoulli 多项式的傅里叶级数。 -/
theorem truncation (x : ℝ) (H : ℕ) (hH : 0 < H) :
    |Real.pi^2*(Int.fract x ^ 2 - Int.fract x + 1/6) -
      ∑ n ∈ range (H+1), (1 / (n:ℝ)^2) * Real.cos (2*Real.pi*n*x)| ≤ 1/(H:ℝ) := by
  let f (n : ℕ) := (1/(n:ℝ)^2) * Real.cos (2*Real.pi*n*x)
  have term (n : ℕ) (hn : H ≤ n) : |f (n+1)| ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
    have hp : (0:ℝ) < n := by exact_mod_cast hH.trans_le hn
    dsimp only [f]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/((n+1:ℕ):ℝ)^2)]
    push_cast
    calc
      _ ≤ (1/((n:ℝ)+1)^2)*1 := by gcongr; exact Real.abs_cos_le_one _
      _ ≤ _ := by
        field_simp
        nlinarith
  have tail : ∀ n ≥ H,
      |(∑ j ∈ range (n+1), f j) - ∑ j ∈ range (H+1), f j| ≤ 1/(H:ℝ) - 1/(n:ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_range_succ]
      calc
        _ = |((∑ j ∈ range (n+1), f j) - ∑ j ∈ range (H+1), f j) + f (n+1)| := by congr 1; ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by push_cast; linarith [term n hn]
  have ht := ((series x).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const
    (∑ j ∈ range (H+1), f j)
  apply le_of_tendsto (continuous_abs.continuousAt.tendsto.comp ht)
  filter_upwards [eventually_ge_atTop H] with n hn
  exact (tail n hn).trans (sub_le_self _ (by positivity))

end Erdos375Bernoulli
end

-- ===== Divisors =====
/-! The divisor bound `d(n) ≤ C n^δ`. Taken unchanged from the accepted lefttosolve proof
`proofs/DirichletDivisorProblem.dirichlet_divisor_problem.R1.H1.R1.H1.lean` (credit: @carterleffen; see NOTICE). -/

namespace DDP_H1
open Complex Real Set Filter Topology MeasureTheory LSeries ArithmeticFunction
open scoped Real ComplexConjugate Interval

/-- Prime-power divisor bound: for every `δ > 0`, `d(n) ≤ C * n ^ δ` for all `n ≥ 1`. -/
lemma card_divisors_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let A : ℝ := 1 + 2 / (δ * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA1 : 1 ≤ A := by
    dsimp only [A]
    have : 0 < 2 / (δ * Real.log 2) := by positivity
    linarith
  let M : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1
  refine ⟨A ^ M, by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcard : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hn0
  have hnprod : (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ (n.factorization p) := by
    have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      (Nat.prod_factorization_pow_eq_self hn0).symm
    conv_lhs => rw [hfac]
    rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
        mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  have hfactor : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ δ) ^ (n.factorization p) ≤
        if p < M then A else 1 := by
    intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    set k := n.factorization p
    split_ifs with hlt
    · have hpow1 : (2 : ℝ) ^ (δ * k) ≤ ((p : ℝ) ^ δ) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
        exact Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
      have hexp : 1 + (k : ℝ) * (δ * Real.log 2) ≤ (2 : ℝ) ^ (δ * k) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := Real.add_one_le_exp (Real.log 2 * (δ * k))
        linarith
      have hden_pos : 0 < ((p : ℝ) ^ δ) ^ k := by positivity
      rw [div_le_iff₀ hden_pos]
      have hlin : ((k + 1 : ℕ) : ℝ) ≤ A * (1 + (k : ℝ) * (δ * Real.log 2)) := by
        push_cast
        dsimp only [A]
        have hmul : (2 / (δ * Real.log 2)) * ((k : ℝ) * (δ * Real.log 2)) = 2 * (k : ℝ) := by
          field_simp [hδ.ne', hlog2.ne']
        have h1 : 0 ≤ 2 / (δ * Real.log 2) := by positivity
        have h2 : 0 ≤ (k : ℝ) * (δ * Real.log 2) := by positivity
        nlinarith
      calc ((k + 1 : ℕ) : ℝ)
          ≤ A * (1 + (k : ℝ) * (δ * Real.log 2)) := hlin
        _ ≤ A * (2 : ℝ) ^ (δ * k) := by gcongr
        _ ≤ A * ((p : ℝ) ^ δ) ^ k := by gcongr
    · push Not at hlt
      have h2le : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
        have hceil : (2 : ℝ) ^ (1 / δ) ≤ (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
        have hMp : (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (show ⌈(2 : ℝ) ^ (1 / δ)⌉₊ ≤ p by omega)
        linarith
      have hbase : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
        have := Real.rpow_le_rpow (by positivity) h2le hδ.le
        rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one] at this
      have hpow : ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
      have hden_pos : 0 < ((p : ℝ) ^ δ) ^ k := by positivity
      rw [div_le_one hden_pos]
      exact hpow.trans (pow_le_pow_left₀ (by norm_num) hbase k)
  have hprod_le :
      (n.divisors.card : ℝ) / (n : ℝ) ^ δ ≤
        ∏ p ∈ n.primeFactors, (if p < M then A else 1) := by
    rw [hcard, hnprod, ← Finset.prod_div_distrib]
    exact Finset.prod_le_prod (fun p _ => by positivity) hfactor
  have hprod_bound : ∏ p ∈ n.primeFactors, (if p < M then A else 1) ≤ A ^ M := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hsub : (n.primeFactors.filter (· < M)) ⊆ Finset.range M := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact hp.2
    have hcard_le : (n.primeFactors.filter (· < M)).card ≤ M := by
      simpa using Finset.card_le_card hsub
    exact pow_le_pow_right₀ hA1 hcard_le
  have hnpos : 0 < (n : ℝ) ^ δ := by positivity
  rw [← div_le_iff₀ hnpos]
  exact hprod_le.trans hprod_bound


end DDP_H1

-- ===== ExpSum =====
/-! # Exponential sums `∑ e(T/n)` over a block `N < n ≤ N + L`

From van der Corput's `k`-th derivative test (`E67H2.vdc_kth_deriv_abs`), applied to `f(u) = T/u`
with the `k` for which `k! T / (3N)^(k+1)` lies in `[N^(-7/4), N^(-1/4)]`. -/

namespace A317625

open Finset

/-- The `k`-th derivative of `u ↦ T/u`. -/
lemma iteratedDeriv_recip (T : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun u : ℝ => T / u) x =
      (-1) ^ k * (k.factorial : ℝ) * T / x ^ (k + 1) := by
  have h : (fun u : ℝ => T / u) = (fun u => T * Inv.inv u) := by
    funext u; rw [div_eq_mul_inv]
  rw [h, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate, iter_deriv_inv]
  have hz : x ^ (-1 - (k : ℤ)) = (x ^ (k + 1))⁻¹ := by
    rw [show (-1 - (k : ℤ)) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [hz]; ring

/-- The derivative test of order `m + 2`, when `(m+2)! T / (3N)^(m+3)` lies in
`[N^(-7/4), N^(-1/4)]`. -/
lemma expsum_fixed (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N L : ℕ) (T θ : ℝ), 1 ≤ N → 0 < θ → θ ≤ 1 → θ * N ≤ L → L ≤ N →
      0 < T →
      (N : ℝ) ^ (-(7 / 4) : ℝ) ≤ ((m + 2).factorial : ℝ) * T / (3 * (N : ℝ)) ^ (m + 3) →
      ((m + 2).factorial : ℝ) * T / (3 * (N : ℝ)) ^ (m + 3) ≤ (N : ℝ) ^ (-(1 / 4) : ℝ) →
      ‖∑ n ∈ Icc 1 L, E67H2.eUnit (T / ((N : ℝ) + n))‖ ≤
        C * 3 ^ (m + 3) * (1 + 1 / θ) * L * (N : ℝ) ^ (-(1 / 2 ^ m / 16) : ℝ) := by
  obtain ⟨C, hC1, hvdc⟩ := E67H2.vdc_kth_deriv_abs (k := m + 2) (by omega)
  refine ⟨C, hC1, ?_⟩
  intro N L T θ hN hθ hθ1 hθL hLN hT hlo hhi
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hLNr : (L : ℝ) ≤ N := by exact_mod_cast hLN
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le (mul_pos hθ hNpos) hθL
  have hL1 : 1 ≤ L := Nat.cast_pos.mp hLpos
  have hlam0 : 0 < ((m + 2).factorial : ℝ) * T / (3 * (N : ℝ)) ^ (m + 3) :=
    div_pos (mul_pos (by positivity) hT) (pow_pos (by linarith) _)
  set lam : ℝ := ((m + 2).factorial : ℝ) * T / (3 * (N : ℝ)) ^ (m + 3) with hlam
  have hlam1 : lam ≤ 1 := hhi.trans (Real.rpow_le_one_of_one_le_of_nonpos hNr (by norm_num))
  have hα : (1 : ℝ) ≤ 3 ^ (m + 3) := one_le_pow₀ (by norm_num)
  have hb : ∀ x ∈ Set.Icc (N : ℝ) ((N : ℝ) + (L : ℝ) + 1),
      lam ≤ ((m + 2).factorial : ℝ) * T / x ^ (m + 3) ∧
      ((m + 2).factorial : ℝ) * T / x ^ (m + 3) ≤ 3 ^ (m + 3) * lam := by
    intro x hx
    have hx1 : (N : ℝ) ≤ x := hx.1
    have hx2 : x ≤ 3 * N := by linarith [hx.2]
    have hxpos : 0 < x := by linarith
    have hnum : 0 ≤ ((m + 2).factorial : ℝ) * T := by positivity
    constructor
    · exact div_le_div_of_nonneg_left hnum (pow_pos hxpos _) (pow_le_pow_left₀ hxpos.le hx2 _)
    · have e : (3 : ℝ) ^ (m + 3) * lam = ((m + 2).factorial : ℝ) * T / (N : ℝ) ^ (m + 3) := by
        rw [hlam, mul_pow]; field_simp
      rw [e]
      exact div_le_div_of_nonneg_left hnum (pow_pos hNpos _) (pow_le_pow_left₀ hNpos.le hx1 _)
  have key : ‖∑ n ∈ Icc 1 L, E67H2.eUnit (T / ((N : ℝ) + n))‖ ≤
      C * 3 ^ (m + 3) * (L : ℝ) * (lam ^ E67H2.vdcA (m + 2) +
        (L : ℝ) ^ (-E67H2.vdcC (m + 2)) * lam ^ (-E67H2.vdcD (m + 2))) := by
    refine hvdc hL1 (a := (N : ℝ)) hlam0 hlam1 hα (f := fun u : ℝ => T / u) ?_ ?_
    · intro x hx
      have hx0 : x ≠ 0 := (by linarith [hx.1] : 0 < x).ne'
      exact contDiffAt_const.div contDiffAt_id hx0
    · rcases neg_one_pow_eq_or ℝ (m + 2) with h | h
      · left; intro x hx
        rw [iteratedDeriv_recip, h, one_mul]; exact hb x hx
      · right; intro x hx
        rw [iteratedDeriv_recip, h]
        have e : -(-1 * ((m + 2).factorial : ℝ) * T / x ^ (m + 2 + 1)) =
            ((m + 2).factorial : ℝ) * T / x ^ (m + 3) := by ring
        rw [e]; exact hb x hx
  have hq0 : (0 : ℝ) < 1 / 2 ^ m := by positivity
  have hq1 : (1 : ℝ) / 2 ^ m ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hc : E67H2.vdcC (m + 2) = 1 / 2 ^ m := by
    unfold E67H2.vdcC; rw [Nat.add_sub_cancel]
  have hD : E67H2.vdcD (m + 2) = 1 / 2 ^ m / 2 := by
    unfold E67H2.vdcD; rw [show m + 2 - 1 = m + 1 by omega, pow_succ]; ring
  have hA : (1 : ℝ) / 2 ^ m / 16 ≤ E67H2.vdcA (m + 2) / 4 := by
    unfold E67H2.vdcA
    have hp : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    rw [pow_add, div_div, div_div]
    apply one_div_le_one_div_of_le
    · nlinarith
    · nlinarith
  have hA0 : 0 ≤ E67H2.vdcA (m + 2) := (E67H2.vdcA_pos (by omega)).le
  rw [hc, hD] at key
  set q : ℝ := 1 / 2 ^ m with hq
  have t1 : lam ^ E67H2.vdcA (m + 2) ≤ (N : ℝ) ^ (-(q / 16)) := by
    calc lam ^ E67H2.vdcA (m + 2) ≤ ((N : ℝ) ^ (-(1 / 4) : ℝ)) ^ E67H2.vdcA (m + 2) :=
          Real.rpow_le_rpow hlam0.le hhi hA0
      _ = (N : ℝ) ^ (-(1 / 4) * E67H2.vdcA (m + 2)) := (Real.rpow_mul hNpos.le _ _).symm
      _ ≤ (N : ℝ) ^ (-(q / 16)) := Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have t2 : (L : ℝ) ^ (-q) ≤ 1 / θ * (N : ℝ) ^ (-q) := by
    calc (L : ℝ) ^ (-q) ≤ (θ * N) ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos (mul_pos hθ hNpos) hθL (by linarith)
      _ = θ ^ (-q) * (N : ℝ) ^ (-q) := Real.mul_rpow hθ.le hNpos.le
      _ ≤ 1 / θ * (N : ℝ) ^ (-q) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNpos.le _)
          rw [one_div, ← Real.rpow_neg_one]
          exact Real.rpow_le_rpow_of_exponent_ge hθ hθ1 (by linarith)
  have t3 : lam ^ (-(q / 2)) ≤ (N : ℝ) ^ ((7 / 4 : ℝ) * (q / 2)) := by
    calc lam ^ (-(q / 2)) ≤ ((N : ℝ) ^ (-(7 / 4) : ℝ)) ^ (-(q / 2)) :=
          Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos _) hlo (by linarith)
      _ = (N : ℝ) ^ ((7 / 4 : ℝ) * (q / 2)) := by
          rw [← Real.rpow_mul hNpos.le]; congr 1; ring
  have hθinv : 0 ≤ 1 / θ := by positivity
  have t4 : (L : ℝ) ^ (-q) * lam ^ (-(q / 2)) ≤ 1 / θ * (N : ℝ) ^ (-(q / 16)) := by
    calc (L : ℝ) ^ (-q) * lam ^ (-(q / 2))
        ≤ (1 / θ * (N : ℝ) ^ (-q)) * (N : ℝ) ^ ((7 / 4 : ℝ) * (q / 2)) :=
          mul_le_mul t2 t3 (Real.rpow_nonneg hlam0.le _)
            (mul_nonneg hθinv (Real.rpow_nonneg hNpos.le _))
      _ = 1 / θ * (N : ℝ) ^ (-q + (7 / 4 : ℝ) * (q / 2)) := by
          rw [mul_assoc, ← Real.rpow_add hNpos]
      _ ≤ 1 / θ * (N : ℝ) ^ (-(q / 16)) := by
          apply mul_le_mul_of_nonneg_left _ hθinv
          exact Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have hC0 : 0 ≤ C := by linarith
  calc ‖∑ n ∈ Icc 1 L, E67H2.eUnit (T / ((N : ℝ) + n))‖
      ≤ C * 3 ^ (m + 3) * (L : ℝ) * (lam ^ E67H2.vdcA (m + 2) +
        (L : ℝ) ^ (-q) * lam ^ (-(q / 2))) := key
    _ ≤ C * 3 ^ (m + 3) * (L : ℝ) * ((N : ℝ) ^ (-(q / 16)) + 1 / θ * (N : ℝ) ^ (-(q / 16))) := by
        apply mul_le_mul_of_nonneg_left (add_le_add t1 t4)
        positivity
    _ = C * 3 ^ (m + 3) * (1 + 1 / θ) * L * (N : ℝ) ^ (-(q / 16)) := by ring

/-- Power saving for `∑_{n=1}^{L} e(T/(N+n))` when `L ≍ N` and `N^(7/4) ≤ T ≤ N^B`. -/
theorem expsum_recip {θ B : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hB : 2 ≤ B) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N L : ℕ, ∀ T : ℝ,
      N0 ≤ N → θ * N ≤ L → L ≤ N →
      (N : ℝ) ^ ((7 : ℝ) / 4) ≤ T → T ≤ (N : ℝ) ^ B →
      ‖∑ n ∈ Icc 1 L, E67H2.eUnit (T / ((N : ℝ) + n))‖ ≤ C * L * (N : ℝ) ^ (-κ) := by
  classical
  choose Cf hCf1 hCf using expsum_fixed
  set Kb : ℕ := ⌈B⌉₊ with hKb
  set Cmax : ℝ := ∑ m ∈ range (Kb + 1), Cf m with hCmax
  have hCf0 : ∀ m, 0 ≤ Cf m := fun m => by linarith [hCf1 m]
  have hCle : ∀ m, m ≤ Kb → Cf m ≤ Cmax := fun m hm =>
    single_le_sum (f := Cf) (fun i _ => hCf0 i) (mem_range.mpr (by omega))
  have hCmaxpos : 0 < Cmax := lt_of_lt_of_le (by linarith [hCf1 0]) (hCle 0 (Nat.zero_le _))
  have hθinv : 0 < 1 + 1 / θ := by positivity
  refine ⟨1 / 2 ^ Kb / 16, by positivity, Cmax * 3 ^ (Kb + 3) * (1 + 1 / θ), by positivity,
    (Kb + 2).factorial + 183, ?_⟩
  intro N L T hN0 hθL hLN hT1 hT2
  have hN183 : (183 : ℝ) ≤ N := by exact_mod_cast (by omega : 183 ≤ N)
  have hNfac : ((Kb + 2).factorial : ℝ) ≤ N := by exact_mod_cast (by omega : (Kb + 2).factorial ≤ N)
  have hNr : (1 : ℝ) ≤ N := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1 : 1 ≤ N := by omega
  have hT : 0 < T := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hT1
  have hquart : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
  -- the top order works
  have hPK : ((Kb + 2).factorial : ℝ) * T / (3 * (N : ℝ)) ^ (Kb + 3) ≤ (N : ℝ) ^ (-(1 / 4) : ℝ) := by
    rw [div_le_iff₀ (pow_pos (by linarith) _)]
    have hTK : T ≤ (N : ℝ) ^ Kb := by
      refine hT2.trans ?_
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hNr (Nat.le_ceil B)
    have h1 : ((Kb + 2).factorial : ℝ) * T ≤ N * (N : ℝ) ^ Kb :=
      mul_le_mul hNfac hTK hT.le hNpos.le
    have h2 : (N : ℝ) ^ (Kb + 3) ≤ (3 * (N : ℝ)) ^ (Kb + 3) :=
      pow_le_pow_left₀ hNpos.le (by linarith) _
    have h4 : (N : ℝ) * (N : ℝ) ^ Kb ≤ (N : ℝ)⁻¹ * (N : ℝ) ^ (Kb + 3) := by
      have e : (N : ℝ)⁻¹ * (N : ℝ) ^ (Kb + 3) = (N : ℝ) * (N : ℝ) ^ Kb * N := by
        rw [pow_add]; field_simp
      rw [e]
      nlinarith [mul_pos hNpos (pow_pos hNpos Kb)]
    calc ((Kb + 2).factorial : ℝ) * T ≤ (N : ℝ)⁻¹ * (N : ℝ) ^ (Kb + 3) := h1.trans h4
      _ ≤ (N : ℝ) ^ (-(1 / 4) : ℝ) * (3 * (N : ℝ)) ^ (Kb + 3) :=
          mul_le_mul hquart h2 (by positivity) (Real.rpow_nonneg hNpos.le _)
  obtain ⟨m0, hm0P, hm0min⟩ : ∃ m : ℕ,
      ((m + 2).factorial : ℝ) * T / (3 * (N : ℝ)) ^ (m + 3) ≤ (N : ℝ) ^ (-(1 / 4) : ℝ) ∧
      ∀ j < m, ¬ (((j + 2).factorial : ℝ) * T / (3 * (N : ℝ)) ^ (j + 3) ≤
        (N : ℝ) ^ (-(1 / 4) : ℝ)) := by
    have hex : ∃ m : ℕ,
        ((m + 2).factorial : ℝ) * T / (3 * (N : ℝ)) ^ (m + 3) ≤ (N : ℝ) ^ (-(1 / 4) : ℝ) :=
      ⟨Kb, hPK⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  have hm0K : m0 ≤ Kb := by
    by_contra hcon
    exact hm0min Kb (by omega) hPK
  have hlo : (N : ℝ) ^ (-(7 / 4) : ℝ) ≤
      ((m0 + 2).factorial : ℝ) * T / (3 * (N : ℝ)) ^ (m0 + 3) := by
    rcases m0 with _ | j
    · rw [le_div_iff₀ (pow_pos (by linarith) _)]
      set s : ℝ := (N : ℝ) ^ ((1 : ℝ) / 2) with hs
      have hs0 : 0 ≤ s := Real.rpow_nonneg hNpos.le _
      have hss : s * s = N := by
        rw [hs, ← Real.rpow_add hNpos]; norm_num
      have hs13 : (27 : ℝ) / 2 ≤ s := by
        by_contra hcon
        rw [not_le] at hcon
        nlinarith
      have e1 : (N : ℝ) ^ (-(7 / 4) : ℝ) * (3 * (N : ℝ)) ^ (0 + 3) =
          27 * (N : ℝ) ^ ((5 : ℝ) / 4) := by
        have e3 : (N : ℝ) ^ (3 : ℕ) = (N : ℝ) ^ ((3 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
        rw [zero_add, mul_pow, e3, mul_left_comm, ← Real.rpow_add hNpos]
        norm_num
      have e2 : (N : ℝ) ^ ((7 : ℝ) / 4) = (N : ℝ) ^ ((5 : ℝ) / 4) * s := by
        rw [hs, ← Real.rpow_add hNpos]; norm_num
      have ha : 0 ≤ (N : ℝ) ^ ((5 : ℝ) / 4) := Real.rpow_nonneg hNpos.le _
      rw [e1]
      have hfac : ((0 + 2).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
      rw [hfac]
      nlinarith [mul_le_mul_of_nonneg_left hs13 ha]
    · have hprev := hm0min j (Nat.lt_succ_self j)
      rw [not_le] at hprev
      have e : ((j + 1 + 2).factorial : ℝ) * T / (3 * (N : ℝ)) ^ (j + 1 + 3) =
          ((j + 2).factorial : ℝ) * T / (3 * (N : ℝ)) ^ (j + 3) * (((j : ℝ) + 3) / (3 * N)) := by
        rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ,
          show j + 1 + 3 = (j + 3) + 1 by ring, pow_succ]
        push_cast
        field_simp
        ring
      rw [e]
      have hinv : (N : ℝ)⁻¹ ≤ ((j : ℝ) + 3) / (3 * N) := by
        rw [inv_eq_one_div, div_le_div_iff₀ hNpos (by linarith)]
        have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith
      have h74 : (N : ℝ) ^ (-(7 / 4) : ℝ) ≤ (N : ℝ) ^ (-(1 / 4) : ℝ) * (N : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hNpos]
        exact Real.rpow_le_rpow_of_exponent_le hNr (by norm_num)
      exact h74.trans (mul_le_mul hprev.le hinv (by positivity) (by positivity))
  have main := hCf m0 N L T θ hN1 hθ hθ1 hθL hLN hT hlo hm0P
  have h3 : (3 : ℝ) ^ (m0 + 3) ≤ 3 ^ (Kb + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hA : Cf m0 * 3 ^ (m0 + 3) ≤ Cmax * 3 ^ (Kb + 3) :=
    mul_le_mul (hCle m0 hm0K) h3 (by positivity) hCmaxpos.le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hBd : Cf m0 * 3 ^ (m0 + 3) * (1 + 1 / θ) * L ≤ Cmax * 3 ^ (Kb + 3) * (1 + 1 / θ) * L :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hθinv.le) hL0
  have hexp : (N : ℝ) ^ (-(1 / 2 ^ m0 / 16) : ℝ) ≤ (N : ℝ) ^ (-(1 / 2 ^ Kb / 16) : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hNr
    have h2 : (2 : ℝ) ^ m0 ≤ 2 ^ Kb := pow_le_pow_right₀ (by norm_num) hm0K
    have h5 : (1 : ℝ) / 2 ^ Kb ≤ 1 / 2 ^ m0 := one_div_le_one_div_of_le (by positivity) h2
    linarith
  refine main.trans (mul_le_mul hBd hexp (Real.rpow_nonneg hNpos.le _) ?_)
  have := mul_nonneg (mul_pos (mul_pos hCmaxpos (pow_pos (by norm_num : (0 : ℝ) < 3) (Kb + 3))) hθinv).le hL0
  exact this

end A317625

-- ===== Sawtooth =====
/-! # Sawtooth sums `∑ ψ(T/n + s)` over a block

The sawtooth is pinched between difference quotients of the periodic second Bernoulli function
(`Erdos375Envelope.sandwich`); that function has a Fourier series with `1/h²` coefficients
(`Erdos375Bernoulli.truncation`, `Erdos375Fourier.shifted_bernoulli_sum`), and its frequencies are
handled by `expsum_recip`. -/

namespace A317625

open Finset

theorem saw_sum {θ B : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hB : 2 ≤ B) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N L : ℕ, ∀ T s : ℝ,
      N0 ≤ N → θ * N ≤ L → L ≤ N →
      (N : ℝ) ^ ((7 : ℝ) / 4) ≤ T → T ≤ (N : ℝ) ^ B →
      |∑ n ∈ Icc 1 L, psi (T / ((N : ℝ) + n) + s)| ≤ C * L * (N : ℝ) ^ (-κ) := by
  obtain ⟨κ0, hκ0, C0, hC0, N0, hexp⟩ := expsum_recip hθ hθ1 (B := B + 1) (by linarith)
  set κ1 : ℝ := min κ0 1 with hκ1
  have hκ1pos : 0 < κ1 := lt_min hκ0 one_pos
  have hκ1le : κ1 ≤ κ0 := min_le_left _ _
  have hκ1one : κ1 ≤ 1 := min_le_right _ _
  refine ⟨κ1 / 4, by positivity, 2 + 2 * C0, by positivity, N0 + 1, ?_⟩
  intro N L T s hN0 hθL hLN hT1 hT2
  have hN0' : N0 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hT : 0 < T := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hT1
  set δ : ℝ := (N : ℝ) ^ (-(κ1 / 4)) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hNpos _
  have hδ1 : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNr (by linarith)
  have hδδ : (N : ℝ) ^ (-(κ1 / 2)) = δ * δ := by
    rw [hδ, ← Real.rpow_add hNpos]; congr 1; ring
  set H : ℕ := ⌈(N : ℝ) ^ (κ1 / 2)⌉₊ with hH
  have hHpos : 0 < H := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hNpos _)
  have hHN : H ≤ N := by
    apply Nat.ceil_le.mpr
    calc (N : ℝ) ^ (κ1 / 2) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
      _ = N := Real.rpow_one _
  have hHinv : 1 / (H : ℝ) ≤ (N : ℝ) ^ (-(κ1 / 2)) := by
    rw [Real.rpow_neg hNpos.le, one_div]
    exact inv_anti₀ (Real.rpow_pos_of_pos hNpos _) (Nat.le_ceil _)
  set M : ℝ := C0 * L * (N : ℝ) ^ (-κ0) with hM
  have hM0 : 0 ≤ M := by positivity
  set t : ℕ → ℝ := fun n => T / ((N : ℝ) + n) with ht
  have hm : ∀ h : ℕ, 1 ≤ h → h ≤ H →
      ‖∑ i ∈ Icc 1 L, Complex.exp (((2 * Real.pi * h * t i : ℝ) : ℂ) * Complex.I)‖ ≤ M := by
    intro h h1 hH'
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast h1
    have hhN : (h : ℝ) ≤ N := by exact_mod_cast hH'.trans hHN
    have hlow : (N : ℝ) ^ ((7 : ℝ) / 4) ≤ h * T := by nlinarith
    have hup : h * T ≤ (N : ℝ) ^ (B + 1) := by
      rw [Real.rpow_add hNpos, Real.rpow_one, mul_comm ((N : ℝ) ^ B)]
      exact mul_le_mul hhN hT2 hT.le hNpos.le
    have hres := hexp N L (h * T) hN0' hθL hLN hlow hup
    have heq : ∑ i ∈ Icc 1 L, Complex.exp (((2 * Real.pi * h * t i : ℝ) : ℂ) * Complex.I) =
        ∑ n ∈ Icc 1 L, E67H2.eUnit (h * T / ((N : ℝ) + n)) := by
      refine sum_congr rfl fun n _ => ?_
      unfold E67H2.eUnit
      simp only [ht]
      congr 1
      push_cast
      ring
    rw [heq]
    exact hres
  set E : ℝ := (1 + 2 * C0) * L * (N : ℝ) ^ (-(κ1 / 2)) with hEdef
  have hE : ∀ s' : ℝ, |∑ n ∈ Icc 1 L, Erdos375Envelope.B (t n + s')| ≤ E := by
    intro s'
    have hsb := Erdos375Fourier.shifted_bernoulli_sum (Icc 1 L) t s' H M hM0 hm
      (fun w => Erdos375Bernoulli.truncation w H hHpos)
    simp only [Nat.card_Icc, Nat.add_sub_cancel] at hsb
    have hBsum : ∑ n ∈ Icc 1 L, Real.pi ^ 2 *
        (Int.fract (t n + s') ^ 2 - Int.fract (t n + s') + 1 / 6) =
        Real.pi ^ 2 * ∑ n ∈ Icc 1 L, Erdos375Envelope.B (t n + s') := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun n _ => ?_
      unfold Erdos375Envelope.B
      rw [bernoulliFun_two]
      ring
    rw [hBsum, abs_mul, abs_of_nonneg (by positivity)] at hsb
    have hpi : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have habs := abs_nonneg (∑ n ∈ Icc 1 L, Erdos375Envelope.B (t n + s'))
    have h1 : |∑ n ∈ Icc 1 L, Erdos375Envelope.B (t n + s')| ≤ (L : ℝ) / H + 2 * M := by
      nlinarith
    have h2 : (L : ℝ) / H ≤ L * (N : ℝ) ^ (-(κ1 / 2)) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hHinv hL0
    have h3 : M ≤ C0 * L * (N : ℝ) ^ (-(κ1 / 2)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNr (by linarith))
        (by positivity)
    have h4 : E = L * (N : ℝ) ^ (-(κ1 / 2)) + 2 * (C0 * L * (N : ℝ) ^ (-(κ1 / 2))) := by
      rw [hEdef]; ring
    linarith
  have hquot : ∀ a b : ℝ, |a| ≤ E → |b| ≤ E → (a - b) / (2 * δ) ≤ (1 + 2 * C0) * L * δ := by
    intro a b ha hb
    rw [div_le_iff₀ (by positivity)]
    have ha' := abs_le.mp ha
    have hb' := abs_le.mp hb
    have h2E : (1 + 2 * C0) * L * δ * (2 * δ) = 2 * E := by rw [hEdef, hδδ]; ring
    linarith
  have hupper : ∑ n ∈ Icc 1 L, psi (t n + s) ≤
      (∑ n ∈ Icc 1 L, Erdos375Envelope.B (t n + s) -
        ∑ n ∈ Icc 1 L, Erdos375Envelope.B (t n + (s - δ))) / (2 * δ) + L * (δ / 2) := by
    have hpt : ∀ n ∈ Icc 1 L, psi (t n + s) ≤
        (Erdos375Envelope.B (t n + s) - Erdos375Envelope.B (t n + (s - δ))) / (2 * δ) + δ / 2 := by
      intro n _
      have h := (Erdos375Envelope.sandwich (t n + s) δ hδ0 hδ1).2
      have e : t n + s - δ = t n + (s - δ) := by ring
      rw [e] at h
      unfold psi
      exact h
    calc ∑ n ∈ Icc 1 L, psi (t n + s) ≤ ∑ n ∈ Icc 1 L,
          ((Erdos375Envelope.B (t n + s) - Erdos375Envelope.B (t n + (s - δ))) / (2 * δ) + δ / 2) :=
          sum_le_sum hpt
      _ = _ := by
          rw [sum_add_distrib, ← sum_div, sum_sub_distrib, sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul]
  have hlower : (∑ n ∈ Icc 1 L, Erdos375Envelope.B (t n + (s + δ)) -
        ∑ n ∈ Icc 1 L, Erdos375Envelope.B (t n + s)) / (2 * δ) - L * (δ / 2) ≤
      ∑ n ∈ Icc 1 L, psi (t n + s) := by
    have hpt : ∀ n ∈ Icc 1 L,
        (Erdos375Envelope.B (t n + (s + δ)) - Erdos375Envelope.B (t n + s)) / (2 * δ) - δ / 2 ≤
        psi (t n + s) := by
      intro n _
      have h := (Erdos375Envelope.sandwich (t n + s) δ hδ0 hδ1).1
      have e : t n + s + δ = t n + (s + δ) := by ring
      rw [e] at h
      unfold psi
      exact h
    calc _ = ∑ n ∈ Icc 1 L,
          ((Erdos375Envelope.B (t n + (s + δ)) - Erdos375Envelope.B (t n + s)) / (2 * δ) - δ / 2) := by
          rw [sum_sub_distrib, ← sum_div, sum_sub_distrib, sum_const, Nat.card_Icc,
            Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hpt
  have hLδ : 0 ≤ (L : ℝ) * δ := mul_nonneg hL0 hδ0.le
  have hC0L : 0 ≤ C0 * ((L : ℝ) * δ) := mul_nonneg hC0.le hLδ
  have hu := hquot _ _ (hE s) (hE (s - δ))
  have hl := hquot _ _ (hE s) (hE (s + δ))
  show |∑ n ∈ Icc 1 L, psi (t n + s)| ≤ (2 + 2 * C0) * L * δ
  rw [abs_le]
  constructor
  · have e : (∑ n ∈ Icc 1 L, Erdos375Envelope.B (t n + (s + δ)) -
        ∑ n ∈ Icc 1 L, Erdos375Envelope.B (t n + s)) / (2 * δ) =
        -((∑ n ∈ Icc 1 L, Erdos375Envelope.B (t n + s) -
        ∑ n ∈ Icc 1 L, Erdos375Envelope.B (t n + (s + δ))) / (2 * δ)) := by ring
    rw [e] at hlower
    nlinarith
  · nlinarith

end A317625

-- ===== Mobius =====
/-! # Möbius facts: `φ(m)/m = ∑_{d∣m} μ(d)/d` and `∑ μ(d)/d² = 6/π²` -/

namespace A317625

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma totient_div_eq_sum {m : ℕ} (hm : 1 ≤ m) :
    (Nat.totient m : ℝ) / m = ∑ d ∈ m.divisors, (μ d : ℝ) / d := by
  have key : ∀ n > 0, ∑ x ∈ n.divisorsAntidiagonal, ((μ x.fst : ℤ) : ℝ) * ((x.snd : ℕ) : ℝ)
      = (Nat.totient n : ℝ) := by
    refine (sum_eq_iff_sum_mul_moebius_eq (R := ℝ) (f := fun i => (Nat.totient i : ℝ))
      (g := fun i => (i : ℝ))).mp ?_
    intro n _
    rw [← Nat.cast_sum, Nat.sum_totient]
  rw [← key m hm, Finset.sum_div,
    Nat.sum_divisorsAntidiagonal (f := fun d e => ((μ d : ℤ) : ℝ) * (e : ℝ) / (m : ℝ))]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨e, rfl⟩ := Nat.dvd_of_mem_divisors hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hm
  have he0 : e ≠ 0 := by rintro rfl; simp at hm
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he0
  rw [Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0)]
  push_cast
  field_simp

lemma hasSum_mu_div_sq : HasSum (fun d : ℕ => (μ d : ℝ) / (d : ℝ) ^ 2) c := by
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have h1 := LSeries_zeta_mul_Lseries_moebius hs
  rw [LSeries_zeta_eq_riemannZeta hs, riemannZeta_two] at h1
  have hsum : HasSum (LSeries.term (fun n => ((μ n : ℤ) : ℂ)) 2)
      (LSeries (fun n => ((μ n : ℤ) : ℂ)) 2) :=
    (LSeriesSummable_moebius_iff.mpr hs).LSeriesHasSum
  have hval : LSeries (fun n => ((μ n : ℤ) : ℂ)) 2 = ((c : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [eq_one_div_of_mul_eq_one_right h1]
    unfold c
    push_cast
    field_simp
  rw [hval] at hsum
  rw [← Complex.hasSum_ofReal]
  convert hsum using 1
  funext d
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [LSeries.term_of_ne_zero hd]
    push_cast
    simp

/-- The partial sums of `∑ μ(d)/d²` are within `1/Y` of `c`. -/
lemma abs_sum_mu_div_sq_sub_c (Y : ℕ) (hY : 1 ≤ Y) :
    |∑ d ∈ Icc 1 Y, (μ d : ℝ) / (d : ℝ) ^ 2 - c| ≤ 1 / Y := by
  set f : ℕ → ℝ := fun d => (μ d : ℝ) / (d : ℝ) ^ 2 with hf
  have hS : ∀ N, ∑ d ∈ range (N + 1), f d = ∑ d ∈ Icc 1 N, f d := by
    intro N
    induction N with
    | zero => simp [hf]
    | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
  have hstep : ∀ N, Y ≤ N →
      |∑ d ∈ Icc 1 N, f d - ∑ d ∈ Icc 1 Y, f d| ≤ 1 / (Y : ℝ) - 1 / (N : ℝ) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hmu : |((μ (n + 1) : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast abs_moebius_le_one (n := n + 1)
      have hterm : |f (n + 1)| ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
        simp only [hf]
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2)]
        have h2 : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ hn0.ne' (by positivity), div_le_div_iff₀ (by positivity)
            (by positivity)]
          nlinarith
        refine le_trans ?_ h2
        gcongr
      rw [Finset.sum_Icc_succ_top (by omega)]
      have := abs_add_le (∑ d ∈ Icc 1 n, f d - ∑ d ∈ Icc 1 Y, f d) (f (n + 1))
      have e : ∑ d ∈ Icc 1 n, f d + f (n + 1) - ∑ d ∈ Icc 1 Y, f d
          = (∑ d ∈ Icc 1 n, f d - ∑ d ∈ Icc 1 Y, f d) + f (n + 1) := by ring
      rw [e]
      linarith
  have hlim : Filter.Tendsto (fun N : ℕ => ∑ d ∈ range (N + 1), f d) Filter.atTop (nhds c) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr hasSum_mu_div_sq.tendsto_sum_nat
  have hlim2 : Filter.Tendsto
      (fun N : ℕ => |∑ d ∈ range (N + 1), f d - ∑ d ∈ Icc 1 Y, f d|) Filter.atTop
      (nhds |c - ∑ d ∈ Icc 1 Y, f d|) := (hlim.sub_const _).abs
  rw [abs_sub_comm]
  refine le_of_tendsto hlim2 ?_
  filter_upwards [Filter.eventually_ge_atTop Y] with N hN
  rw [hS N]
  have h0 : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
  linarith [hstep N hN]

end A317625

-- ===== Count =====
/-! # The average of `φ(m)/m` over `m = ⌊x/n⌋`, `N < n ≤ N + L`

`φ(m)/m = ∑_{d∣m} μ(d)/d`; divisors `d > x^δ` are cut off with the divisor bound, and for
`d ≤ x^δ` the condition `d ∣ ⌊x/n⌋` is written with two sawtooth values (`dvd_indicator`),
whose block sums are small by `saw_sum`. -/

namespace A317625

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma dvd_indicator (x n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (if d ∣ x / n then (1 : ℝ) else 0) =
      1 / d - psi ((x : ℝ) / (d * n)) + psi ((x : ℝ) / (d * n) - 1 / d) := by
  set m := x / n with hm
  set y : ℝ := (x : ℝ) / n with hy
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hfl : ⌊y⌋₊ = m := Nat.floor_div_eq_div x n
  have hmy := (Nat.floor_eq_iff (by positivity : (0 : ℝ) ≤ y)).mp hfl
  have hyd : (x : ℝ) / (d * n) = y / d := by rw [hy, div_div, mul_comm]
  rw [hyd]
  -- the indicator is the difference of the two floors
  have key : (if d ∣ m then (1 : ℝ) else 0) =
      (⌊y / d⌋ : ℝ) - (⌊y / d - 1 / d⌋ : ℝ) := by
    split_ifs with h
    · obtain ⟨q, hq⟩ := h
      have hmq : (m : ℝ) = d * q := by rw [hq]; push_cast; ring
      have h1 : ⌊y / d⌋ = (q : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast
        constructor
        · rw [le_div_iff₀ hd0]; nlinarith
        · rw [div_lt_iff₀ hd0]; nlinarith
      have h2 : ⌊y / d - 1 / d⌋ = (q : ℤ) - 1 := by
        rw [Int.floor_eq_iff]; push_cast
        have he : y / d - 1 / d = (y - 1) / d := by ring
        rw [he]
        constructor
        · rw [le_div_iff₀ hd0]; nlinarith
        · rw [div_lt_iff₀ hd0]; nlinarith
      rw [h1, h2]; push_cast; ring
    · set q := m / d with hqd
      set r := m % d with hrd
      have hdm : d * q + r = m := Nat.div_add_mod m d
      have hr0 : r ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
      have hrd' : r < d := Nat.mod_lt m (by omega)
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr0
      have hrd'' : (r : ℝ) + 1 ≤ d := by exact_mod_cast hrd'
      have hmq : (m : ℝ) = d * q + r := by rw [← hdm]; push_cast; ring
      have h1 : ⌊y / d⌋ = (q : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast
        constructor
        · rw [le_div_iff₀ hd0]; nlinarith
        · rw [div_lt_iff₀ hd0]; nlinarith
      have h2 : ⌊y / d - 1 / d⌋ = (q : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast
        have he : y / d - 1 / d = (y - 1) / d := by ring
        rw [he]
        constructor
        · rw [le_div_iff₀ hd0]; nlinarith
        · rw [div_lt_iff₀ hd0]; nlinarith
      rw [h1, h2]; ring
  rw [key]
  unfold psi
  rw [Int.fract, Int.fract]
  ring

/-- `φ(m)/m` split at the divisor size `Y`. -/
lemma r_split (m Y : ℕ) (hm : 1 ≤ m) :
    (Nat.totient m : ℝ) / m =
      ∑ d ∈ Icc 1 Y, (μ d : ℝ) / d * (if d ∣ m then 1 else 0) +
        ∑ d ∈ m.divisors.filter (fun d => Y < d), (μ d : ℝ) / d := by
  rw [totient_div_eq_sum hm,
    ← Finset.sum_filter_add_sum_filter_not m.divisors (fun d => d ≤ Y)]
  congr 1
  · simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hdm, _⟩, hdY⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdm (by omega), hdY⟩, hdm⟩
    · rintro ⟨⟨_, hdY⟩, hdm⟩
      exact ⟨⟨hdm, by omega⟩, hdY⟩
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp [not_le]

lemma tail_le (m Y : ℕ) :
    |∑ d ∈ m.divisors.filter (fun d => Y < d), (μ d : ℝ) / d| ≤
      (m.divisors.card : ℝ) / ((Y : ℝ) + 1) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hY : (0 : ℝ) < (Y : ℝ) + 1 := by positivity
  calc ∑ d ∈ m.divisors.filter (fun d => Y < d), |(μ d : ℝ) / d|
      ≤ ∑ _d ∈ m.divisors.filter (fun d => Y < d), 1 / ((Y : ℝ) + 1) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hYd : Y < d := (Finset.mem_filter.mp hd).2
        have hd1 : (Y : ℝ) + 1 ≤ d := by exact_mod_cast hYd
        have hdpos : (0 : ℝ) < d := by linarith
        rw [abs_div, abs_of_pos hdpos]
        have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
        calc |(μ d : ℝ)| / d ≤ 1 / d := by gcongr
          _ ≤ 1 / ((Y : ℝ) + 1) := by gcongr
    _ = ((m.divisors.filter (fun d => Y < d)).card : ℝ) / ((Y : ℝ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (m.divisors.card : ℝ) / ((Y : ℝ) + 1) := by
        have : ((m.divisors.filter (fun d => Y < d)).card : ℝ) ≤ (m.divisors.card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
        gcongr

/-- `x^(-a) (1 + log x) → 0`. -/
lemma tendsto_rpow_neg_mul_log {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun x : ℕ => (x : ℝ) ^ (-a) * (1 + Real.log x)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-a)) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop ha
  have h2 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ a) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have h3 : Filter.Tendsto (fun x : ℝ => x ^ (-a) + Real.log x / x ^ a) Filter.atTop
      (nhds 0) := by simpa using h1.add h2
  refine (h3.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with x hx
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx
  simp only [Function.comp]
  rw [Real.rpow_neg hx0.le]
  have : (0 : ℝ) < (x : ℝ) ^ a := by positivity
  field_simp

theorem block_avg {ε θ η : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hη : 0 < η) : ∃ X0 : ℕ, ∀ x N L : ℕ, X0 ≤ x → (x : ℝ) ^ ε ≤ N → θ * N ≤ L → L ≤ N →
      N + L ≤ Nat.sqrt x →
      |∑ n ∈ Icc 1 L, (Nat.totient (x / (N + n)) : ℝ) / ((x / (N + n) : ℕ) : ℝ) - c * L|
        ≤ η * L := by
  classical
  -- parameters
  set B : ℝ := max 2 (1 / ε) with hBdef
  have hB2 : 2 ≤ B := le_max_left _ _
  have hBε : 1 / ε ≤ B := le_max_right _ _
  obtain ⟨κ, hκ, C, hC, N0, hsaw⟩ := saw_sum hθ hθ1 hB2
  obtain ⟨Cd, hCd, hdiv⟩ := DDP_H1.card_divisors_le_rpow (δ := (1 : ℝ) / 32) (by norm_num)
  have hη3 : 0 < η / 3 := by positivity
  -- eventual smallness of the three error terms
  have hE1 : ∀ᶠ x : ℕ in Filter.atTop, Cd * (x : ℝ) ^ (-((1 : ℝ) / 32)) ≤ η / 3 := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp
      tendsto_natCast_atTop_atTop
    have h' := (h.const_mul Cd)
    rw [mul_zero] at h'
    exact (h'.eventually (ge_mem_nhds hη3))
  have hE2 : ∀ᶠ x : ℕ in Filter.atTop,
      2 * C * ((x : ℝ) ^ (-(ε * κ)) * (1 + Real.log x)) ≤ η / 3 := by
    have h := (tendsto_rpow_neg_mul_log (by positivity : 0 < ε * κ)).const_mul (2 * C)
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds hη3)
  have hYtend : Filter.Tendsto (fun x : ℕ => (⌊(x : ℝ) ^ ((1 : ℝ) / 16)⌋₊ : ℝ))
      Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / 16)) Filter.atTop
        Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp h1)
  have hE3 : ∀ᶠ x : ℕ in Filter.atTop,
      (3 / η : ℝ) ≤ (⌊(x : ℝ) ^ ((1 : ℝ) / 16)⌋₊ : ℝ) ∧
        (1 : ℝ) ≤ (⌊(x : ℝ) ^ ((1 : ℝ) / 16)⌋₊ : ℝ) :=
    (hYtend.eventually_ge_atTop _).and (hYtend.eventually_ge_atTop _)
  have hE4 : ∀ᶠ x : ℕ in Filter.atTop, (N0 : ℝ) ≤ (x : ℝ) ^ ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp
    (hE1.and (hE2.and (hE3.and (hE4.and (Filter.eventually_ge_atTop 1)))))
  refine ⟨X0, fun x N L hx hN hL hLN hsq => ?_⟩
  obtain ⟨h1, h2, ⟨h3, hY1⟩, h4, hx1⟩ := hX0 x hx
  set Y := ⌊(x : ℝ) ^ ((1 : ℝ) / 16)⌋₊ with hYdef
  have hx1r : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hx0 : (0 : ℝ) < x := by linarith
  have hxε1 : (1 : ℝ) ≤ (x : ℝ) ^ ε := Real.one_le_rpow hx1r hε.le
  have hN1 : (1 : ℝ) ≤ N := hxε1.trans hN
  have hN0r : (0 : ℝ) < N := by linarith
  have hN0 : N0 ≤ N := by exact_mod_cast h4.trans hN
  have hY1n : 1 ≤ Y := by exact_mod_cast hY1
  have hYx : (Y : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 16) := Nat.floor_le (by positivity)
  have hYlt : (x : ℝ) ^ ((1 : ℝ) / 16) < (Y : ℝ) + 1 := Nat.lt_floor_add_one _
  have hL0 : (0 : ℝ) ≤ L := by positivity
  -- the block lies below √x
  have hsqx : ((N + L : ℕ) : ℝ) ^ 2 ≤ x := by
    have h := Nat.mul_le_mul hsq hsq
    have h' : (N + L) * (N + L) ≤ x := h.trans (Nat.sqrt_le x)
    have : (((N + L) * (N + L) : ℕ) : ℝ) ≤ x := by exact_mod_cast h'
    push_cast at this ⊢; nlinarith
  have hNsq : (N : ℝ) ^ 2 ≤ x := by
    have : (N : ℝ) ≤ ((N + L : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  -- the range of `T = x/d`
  have hT : ∀ d ∈ Icc 1 Y, (N : ℝ) ^ ((7 : ℝ) / 4) ≤ (x : ℝ) / d ∧ (x : ℝ) / d ≤ (N : ℝ) ^ B := by
    intro d hd
    obtain ⟨hd1, hdY⟩ := Finset.mem_Icc.mp hd
    have hd1r : (1 : ℝ) ≤ d := by exact_mod_cast hd1
    have hdpos : (0 : ℝ) < d := by linarith
    have hdY' : (d : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 16) := (by exact_mod_cast hdY : (d : ℝ) ≤ Y).trans hYx
    constructor
    · -- N^(7/4) ≤ x^(7/8) ≤ x^(15/16) ≤ x/d
      have hA : (N : ℝ) ^ ((7 : ℝ) / 4) ≤ (x : ℝ) ^ ((7 : ℝ) / 8) := by
        have : (N : ℝ) ^ ((7 : ℝ) / 4) = ((N : ℝ) ^ 2) ^ ((7 : ℝ) / 8) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        rw [this]; exact Real.rpow_le_rpow (by positivity) hNsq (by norm_num)
      have hB' : (x : ℝ) ^ ((7 : ℝ) / 8) ≤ (x : ℝ) ^ ((15 : ℝ) / 16) :=
        Real.rpow_le_rpow_of_exponent_le hx1r (by norm_num)
      have hC' : (x : ℝ) ^ ((15 : ℝ) / 16) ≤ (x : ℝ) / d := by
        rw [le_div_iff₀ hdpos]
        calc (x : ℝ) ^ ((15 : ℝ) / 16) * d ≤ (x : ℝ) ^ ((15 : ℝ) / 16) *
              (x : ℝ) ^ ((1 : ℝ) / 16) := by gcongr
          _ = x := by rw [← Real.rpow_add hx0]; norm_num
      linarith
    · have hxd : (x : ℝ) / d ≤ x := div_le_self hx0.le hd1r
      have hxN : (x : ℝ) ≤ (N : ℝ) ^ (1 / ε) := by
        have : (x : ℝ) = ((x : ℝ) ^ ε) ^ (1 / ε) := by
          rw [← Real.rpow_mul hx0.le, mul_one_div_cancel hε.ne', Real.rpow_one]
        rw [this]; exact Real.rpow_le_rpow (by positivity) hN (by positivity)
      have hNB : (N : ℝ) ^ (1 / ε) ≤ (N : ℝ) ^ B := Real.rpow_le_rpow_of_exponent_le hN1 hBε
      linarith
  -- every quotient is at least 1
  have hm1 : ∀ n ∈ Icc 1 L, 1 ≤ x / (N + n) := by
    intro n hn
    obtain ⟨hn1, hnL⟩ := Finset.mem_Icc.mp hn
    have hle : N + n ≤ x := by
      have : N + n ≤ Nat.sqrt x := by omega
      exact this.trans (Nat.sqrt_le_self x)
    exact (Nat.one_le_div_iff (by omega)).mpr hle
  -- Step 1: split each `φ(m)/m`
  have hsplit : ∑ n ∈ Icc 1 L, (Nat.totient (x / (N + n)) : ℝ) / ((x / (N + n) : ℕ) : ℝ) =
      ∑ n ∈ Icc 1 L, ∑ d ∈ Icc 1 Y, (μ d : ℝ) / d * (if d ∣ x / (N + n) then 1 else 0) +
        ∑ n ∈ Icc 1 L, ∑ d ∈ (x / (N + n)).divisors.filter (fun d => Y < d), (μ d : ℝ) / d := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n hn => r_split _ Y (hm1 n hn)
  -- Step 2: the large divisors
  have htail : |∑ n ∈ Icc 1 L,
      ∑ d ∈ (x / (N + n)).divisors.filter (fun d => Y < d), (μ d : ℝ) / d| ≤
        L * (Cd * (x : ℝ) ^ (-((1 : ℝ) / 32))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Icc 1 L, |∑ d ∈ (x / (N + n)).divisors.filter (fun d => Y < d), (μ d : ℝ) / d|
        ≤ ∑ _n ∈ Icc 1 L, Cd * (x : ℝ) ^ (-((1 : ℝ) / 32)) := by
          refine Finset.sum_le_sum fun n hn => (tail_le _ Y).trans ?_
          have hm := hm1 n hn
          have hcard := hdiv (x / (N + n)) hm
          have hmx : ((x / (N + n) : ℕ) : ℝ) ≤ x := by exact_mod_cast Nat.div_le_self _ _
          have hpow : ((x / (N + n) : ℕ) : ℝ) ^ ((1 : ℝ) / 32) ≤ (x : ℝ) ^ ((1 : ℝ) / 32) :=
            Real.rpow_le_rpow (by positivity) hmx (by norm_num)
          have hYpos : (0 : ℝ) < (Y : ℝ) + 1 := by positivity
          rw [div_le_iff₀ hYpos]
          calc ((x / (N + n)).divisors.card : ℝ) ≤ Cd * (x : ℝ) ^ ((1 : ℝ) / 32) :=
                hcard.trans (by gcongr)
            _ = Cd * (x : ℝ) ^ (-((1 : ℝ) / 32)) * (x : ℝ) ^ ((1 : ℝ) / 16) := by
                rw [mul_assoc, ← Real.rpow_add hx0]; norm_num
            _ ≤ Cd * (x : ℝ) ^ (-((1 : ℝ) / 32)) * ((Y : ℝ) + 1) := by gcongr
      _ = L * (Cd * (x : ℝ) ^ (-((1 : ℝ) / 32))) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring
  -- Step 3: the counts for small divisors
  set E : ℕ → ℝ := fun d => ∑ n ∈ Icc 1 L,
    (-psi ((x : ℝ) / d / ((N : ℝ) + n) + 0) + psi ((x : ℝ) / d / ((N : ℝ) + n) + -(1 / d)))
    with hEdef
  have hcount : ∀ d ∈ Icc 1 Y, ∑ n ∈ Icc 1 L, (if d ∣ x / (N + n) then (1 : ℝ) else 0) =
      L / d + E d := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [hEdef]
    simp only
    rw [show (L : ℝ) / d = ∑ _n ∈ Icc 1 L, (1 : ℝ) / d by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; push_cast; ring,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ N + n := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [dvd_indicator x (N + n) d hn1 hd1]
    have he : (x : ℝ) / ((d : ℝ) * ((N + n : ℕ) : ℝ)) = (x : ℝ) / d / ((N : ℝ) + n) := by
      push_cast; rw [div_div]
    rw [he, add_zero]
    ring
  have hEbd : ∀ d ∈ Icc 1 Y, |E d| ≤ 2 * (C * L * (N : ℝ) ^ (-κ)) := by
    intro d hd
    obtain ⟨hT1, hT2⟩ := hT d hd
    have ha := hsaw N L ((x : ℝ) / d) 0 hN0 hL hLN hT1 hT2
    have hb := hsaw N L ((x : ℝ) / d) (-(1 / d)) hN0 hL hLN hT1 hT2
    rw [hEdef]
    simp only
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    linarith
  -- Step 4: assemble
  have hmain : ∑ n ∈ Icc 1 L, ∑ d ∈ Icc 1 Y, (μ d : ℝ) / d * (if d ∣ x / (N + n) then 1 else 0) =
      L * ∑ d ∈ Icc 1 Y, (μ d : ℝ) / (d : ℝ) ^ 2 + ∑ d ∈ Icc 1 Y, (μ d : ℝ) / d * E d := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hcount d hd]
    have hd0 : (d : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hd).1; positivity
    field_simp
  have hmu : |L * ∑ d ∈ Icc 1 Y, (μ d : ℝ) / (d : ℝ) ^ 2 - c * L| ≤ L * (1 / Y) := by
    have := abs_sum_mu_div_sq_sub_c Y hY1n
    rw [show L * ∑ d ∈ Icc 1 Y, (μ d : ℝ) / (d : ℝ) ^ 2 - c * L =
      L * (∑ d ∈ Icc 1 Y, (μ d : ℝ) / (d : ℝ) ^ 2 - c) by ring, abs_mul, abs_of_nonneg hL0]
    gcongr
  have hharm : ∑ d ∈ Icc 1 Y, (1 : ℝ) / d ≤ 1 + Real.log x := by
    have h := harmonic_le_one_add_log Y
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    have hlogY : Real.log Y ≤ Real.log x := by
      have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1n
      have : (Y : ℝ) ≤ x := hYx.trans (by
        calc (x : ℝ) ^ ((1 : ℝ) / 16) ≤ (x : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1r (by norm_num)
          _ = x := Real.rpow_one _)
      exact Real.log_le_log hYpos this
    simp only [one_div] at h ⊢
    linarith
  have hNκ : (N : ℝ) ^ (-κ) ≤ (x : ℝ) ^ (-(ε * κ)) := by
    have : (x : ℝ) ^ (-(ε * κ)) = ((x : ℝ) ^ ε) ^ (-κ) := by
      rw [← Real.rpow_mul hx0.le]; ring_nf
    rw [this]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hN (by linarith)
  have hEsum : |∑ d ∈ Icc 1 Y, (μ d : ℝ) / d * E d| ≤
      L * (2 * C * ((x : ℝ) ^ (-(ε * κ)) * (1 + Real.log x))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ d ∈ Icc 1 Y, |(μ d : ℝ) / d * E d|
        ≤ ∑ d ∈ Icc 1 Y, (1 : ℝ) / d * (2 * (C * L * (N : ℝ) ^ (-κ))) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
          have hdpos : (0 : ℝ) < d := by linarith
          rw [abs_mul, abs_div, abs_of_pos hdpos]
          have hmu1 : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
          gcongr
          exact hEbd d hd
      _ = (∑ d ∈ Icc 1 Y, (1 : ℝ) / d) * (2 * (C * L * (N : ℝ) ^ (-κ))) := by
          rw [Finset.sum_mul]
      _ ≤ (1 + Real.log x) * (2 * (C * L * (x : ℝ) ^ (-(ε * κ)))) := by
          have hlog0 : 0 ≤ 1 + Real.log x := by
            have := Real.log_nonneg hx1r; linarith
          have hs0 : 0 ≤ ∑ d ∈ Icc 1 Y, (1 : ℝ) / d := Finset.sum_nonneg fun _ _ => by positivity
          gcongr
      _ = L * (2 * C * ((x : ℝ) ^ (-(ε * κ)) * (1 + Real.log x))) := by ring
  rw [hsplit, hmain]
  have hY3 : (1 : ℝ) / Y ≤ η / 3 := by
    have hYpos : (0 : ℝ) < Y := by exact_mod_cast hY1n
    rw [div_le_iff₀ hYpos]
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ η / 3)
    rw [show η / 3 * (3 / η) = 1 by field_simp] at this
    linarith
  have hfin : |L * ∑ d ∈ Icc 1 Y, (μ d : ℝ) / (d : ℝ) ^ 2 + ∑ d ∈ Icc 1 Y, (μ d : ℝ) / d * E d +
      ∑ n ∈ Icc 1 L, ∑ d ∈ (x / (N + n)).divisors.filter (fun d => Y < d), (μ d : ℝ) / d - c * L|
      ≤ L * (1 / Y) + L * (2 * C * ((x : ℝ) ^ (-(ε * κ)) * (1 + Real.log x))) +
        L * (Cd * (x : ℝ) ^ (-((1 : ℝ) / 32))) := by
    have : L * ∑ d ∈ Icc 1 Y, (μ d : ℝ) / (d : ℝ) ^ 2 + ∑ d ∈ Icc 1 Y, (μ d : ℝ) / d * E d +
        ∑ n ∈ Icc 1 L, ∑ d ∈ (x / (N + n)).divisors.filter (fun d => Y < d), (μ d : ℝ) / d - c * L
        = (L * ∑ d ∈ Icc 1 Y, (μ d : ℝ) / (d : ℝ) ^ 2 - c * L) +
          ∑ d ∈ Icc 1 Y, (μ d : ℝ) / d * E d +
          ∑ n ∈ Icc 1 L, ∑ d ∈ (x / (N + n)).divisors.filter (fun d => Y < d), (μ d : ℝ) / d := by
      ring
    rw [this]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hmu hEsum)) htail)
  refine hfin.trans ?_
  have : L * (1 / Y) + L * (2 * C * ((x : ℝ) ^ (-(ε * κ)) * (1 + Real.log x))) +
      L * (Cd * (x : ℝ) ^ (-((1 : ℝ) / 32))) ≤ L * (η / 3) + L * (η / 3) + L * (η / 3) := by
    gcongr
  linarith

end A317625

-- ===== Middle =====
/-! # The range `x^ε < k ≤ √x`

Blocks `(N, N + L]` with `L ≍ θ N`: on a block `⌊x/n⌋ = (x/N)(1 + O(θ))`, so `block_avg` gives
`∑ φ(⌊x/n⌋) = c ∑ x/n + O((η + θ) ∑ x/n)`; the blocks are chained by strong induction. -/

namespace A317625

open Finset Filter

/-- One block: `∑ φ(⌊x/n⌋)` against `c ∑ x/n`, with relative error `4θ + 2η + 2/N`. -/
lemma block_phi {ε θ η : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hη : 0 < η) : ∃ X0 : ℕ, ∀ x N L : ℕ, X0 ≤ x → (x : ℝ) ^ ε ≤ N → θ / 4 * N ≤ L →
      L ≤ θ * N → N + L ≤ Nat.sqrt x →
      |∑ n ∈ Icc 1 L, ((Nat.totient (x / (N + n)) : ℝ) - c * x / ((N + n : ℕ) : ℝ))| ≤
        (4 * θ + 2 * η + 2 / N) * ∑ n ∈ Icc 1 L, (x : ℝ) / ((N + n : ℕ) : ℝ) := by
  obtain ⟨X0, hX0⟩ := block_avg hε hε' (by positivity : 0 < θ / 4) (by linarith) hη
  refine ⟨max X0 1, fun x N L hx hN hL hLN hsq => ?_⟩
  have hx1 : 1 ≤ x := le_of_max_le_right hx
  have hx1r : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hN1 : (1 : ℝ) ≤ N := (Real.one_le_rpow hx1r hε.le).trans hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hLN' : L ≤ N := by
    have : (L : ℝ) ≤ N := hLN.trans (by nlinarith)
    exact_mod_cast this
  have havg := hX0 x N L (le_of_max_le_left hx) hN hL hLN' hsq
  have hsqx : (N : ℝ) * N ≤ x := by
    have h := Nat.mul_le_mul (show N ≤ Nat.sqrt x by omega) (show N ≤ Nat.sqrt x by omega)
    exact_mod_cast h.trans (Nat.sqrt_le x)
  set A : ℝ := (x : ℝ) / N with hA
  have hAN : (N : ℝ) ≤ A := by rw [hA, le_div_iff₀ hN0]; linarith
  have hA0 : 0 < A := by linarith
  set r : ℕ → ℝ := fun n => (Nat.totient (x / (N + n)) : ℝ) / ((x / (N + n) : ℕ) : ℝ) with hr
  -- termwise facts
  have hterm : ∀ n ∈ Icc 1 L,
      (Nat.totient (x / (N + n)) : ℝ) - c * x / ((N + n : ℕ) : ℝ) =
        ((((x / (N + n) : ℕ) : ℝ) - A) * r n + A * (r n - c) +
          c * (A - (x : ℝ) / ((N + n : ℕ) : ℝ))) ∧
      |(((x / (N + n) : ℕ) : ℝ) - A) * r n| ≤ θ * A + 1 ∧
      |c * (A - (x : ℝ) / ((N + n : ℕ) : ℝ))| ≤ θ * A ∧
      A * (1 - θ) ≤ (x : ℝ) / ((N + n : ℕ) : ℝ) := by
    intro n hn
    obtain ⟨hn1, hnL⟩ := Finset.mem_Icc.mp hn
    have hle : N + n ≤ x := by
      have : N + n ≤ Nat.sqrt x := by omega
      exact this.trans (Nat.sqrt_le_self x)
    have hm1 : 1 ≤ x / (N + n) := (Nat.one_le_div_iff (by omega)).mpr hle
    have hmpos : (0 : ℝ) < ((x / (N + n) : ℕ) : ℝ) := by exact_mod_cast hm1
    have hNn0 : (0 : ℝ) < ((N + n : ℕ) : ℝ) := by positivity
    have hNn1 : (N : ℝ) ≤ ((N + n : ℕ) : ℝ) := by push_cast; linarith [(by positivity : (0:ℝ) ≤ n)]
    have hNn2 : ((N + n : ℕ) : ℝ) ≤ N * (1 + θ) := by
      have : (n : ℝ) ≤ L := by exact_mod_cast hnL
      push_cast; nlinarith
    have hq1 : (x : ℝ) / ((N + n : ℕ) : ℝ) ≤ A := by
      rw [hA]; exact div_le_div_of_nonneg_left (by positivity) hN0 hNn1
    have hq2 : A * (1 - θ) ≤ (x : ℝ) / ((N + n : ℕ) : ℝ) := by
      rw [le_div_iff₀ hNn0, hA]
      calc (x : ℝ) / N * (1 - θ) * ((N + n : ℕ) : ℝ) ≤ (x : ℝ) / N * (1 - θ) * (N * (1 + θ)) := by
            have : (0 : ℝ) ≤ (x : ℝ) / N * (1 - θ) := by
              have : (0 : ℝ) ≤ 1 - θ := by linarith
              positivity
            gcongr
        _ = x * (1 - θ ^ 2) := by field_simp; ring
        _ ≤ x := by nlinarith [sq_nonneg θ]
    have hm_le : ((x / (N + n) : ℕ) : ℝ) ≤ (x : ℝ) / ((N + n : ℕ) : ℝ) := Nat.cast_div_le
    have hm_ge : (x : ℝ) / ((N + n : ℕ) : ℝ) - 1 ≤ ((x / (N + n) : ℕ) : ℝ) := by
      have h := Nat.lt_div_mul_add (a := x) (b := N + n) (by omega)
      have h' : (x : ℝ) < ((x / (N + n) : ℕ) : ℝ) * ((N + n : ℕ) : ℝ) + ((N + n : ℕ) : ℝ) := by
        exact_mod_cast h
      rw [sub_le_iff_le_add, div_le_iff₀ hNn0]; linarith
    have hr0 : 0 ≤ r n := by rw [hr]; positivity
    have hr1 : r n ≤ 1 := by
      rw [hr, div_le_one hmpos]; exact_mod_cast Nat.totient_le _
    have hc0 := c_pos
    have hc1 : c ≤ 1 := by unfold c; rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    refine ⟨?_, ?_, ?_, hq2⟩
    · have hphi : (Nat.totient (x / (N + n)) : ℝ) = ((x / (N + n) : ℕ) : ℝ) * r n := by
        rw [hr]; field_simp
      rw [hphi]
      have : c * x / ((N + n : ℕ) : ℝ) = c * ((x : ℝ) / ((N + n : ℕ) : ℝ)) := by ring
      rw [this]; ring
    · rw [abs_mul, abs_of_nonneg hr0]
      have hab : |((x / (N + n) : ℕ) : ℝ) - A| ≤ θ * A + 1 := by
        rw [abs_le]; constructor <;> nlinarith
      calc |((x / (N + n) : ℕ) : ℝ) - A| * r n ≤ (θ * A + 1) * 1 := by
            gcongr
        _ = θ * A + 1 := by ring
    · rw [abs_mul, abs_of_pos hc0, abs_of_nonneg (by linarith)]
      nlinarith
  -- sums
  set S : ℝ := ∑ n ∈ Icc 1 L, (x : ℝ) / ((N + n : ℕ) : ℝ) with hS
  have hcard : ((Icc 1 L).card : ℝ) = L := by simp
  have hSlow : (L : ℝ) * (A * (1 - θ)) ≤ S := by
    rw [hS, ← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun n hn => (hterm n hn).2.2.2
  have hL0 : (0 : ℝ) ≤ L := by positivity
  have hLA : (L : ℝ) * A ≤ 2 * S := by
    have hLA0 : 0 ≤ (L : ℝ) * A := mul_nonneg hL0 hA0.le
    have : (L : ℝ) * A * (1 / 2) ≤ (L : ℝ) * (A * (1 - θ)) := by nlinarith
    linarith
  have hsum : ∑ n ∈ Icc 1 L, ((Nat.totient (x / (N + n)) : ℝ) - c * x / ((N + n : ℕ) : ℝ)) =
      ∑ n ∈ Icc 1 L, (((x / (N + n) : ℕ) : ℝ) - A) * r n + A * (∑ n ∈ Icc 1 L, r n - c * L) +
        ∑ n ∈ Icc 1 L, c * (A - (x : ℝ) / ((N + n : ℕ) : ℝ)) := by
    rw [Finset.sum_congr rfl fun n hn => (hterm n hn).1, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have : ∑ n ∈ Icc 1 L, (r n - c) = ∑ n ∈ Icc 1 L, r n - c * L := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]; ring
    rw [this]
  have h1 : |∑ n ∈ Icc 1 L, (((x / (N + n) : ℕ) : ℝ) - A) * r n| ≤ L * (θ * A + 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _n ∈ Icc 1 L, (θ * A + 1) := Finset.sum_le_sum fun n hn => (hterm n hn).2.1
      _ = L * (θ * A + 1) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have h2 : |A * (∑ n ∈ Icc 1 L, r n - c * L)| ≤ A * (η * L) := by
    rw [abs_mul, abs_of_pos hA0]; gcongr
  have h3 : |∑ n ∈ Icc 1 L, c * (A - (x : ℝ) / ((N + n : ℕ) : ℝ))| ≤ L * (θ * A) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _n ∈ Icc 1 L, θ * A := Finset.sum_le_sum fun n hn => (hterm n hn).2.2.1
      _ = L * (θ * A) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hsum]
  have htot := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
  refine htot.trans ?_
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun n _ => by positivity
  have hinvA : (L : ℝ) ≤ 2 * S / N := by
    rw [le_div_iff₀ hN0]
    have := mul_le_mul_of_nonneg_left hAN hL0
    linarith
  have key : (L : ℝ) * (θ * A + 1) + A * (η * L) + L * (θ * A) =
      (2 * θ + η) * (L * A) + L := by ring
  rw [key]
  calc (2 * θ + η) * (L * A) + L ≤ (2 * θ + η) * (2 * S) + 2 * S / N := by
        gcongr
    _ = (4 * θ + 2 * η + 2 / N) * S := by ring

set_option maxHeartbeats 1600000 in
theorem middle_range {ε η : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) (hη : 0 < η) :
    ∀ᶠ x : ℕ in atTop,
      |∑ k ∈ Ioc ⌈(x : ℝ) ^ ε⌉₊ (Nat.sqrt x), ((Nat.totient (x / k) : ℝ) - c * x / k)|
        ≤ η * (x * Real.log x) := by
  set θ : ℝ := min (1 / 2) (η / 16) with hθdef
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ2 : θ ≤ 1 / 2 := min_le_left _ _
  have hθη : θ ≤ η / 16 := min_le_right _ _
  obtain ⟨X0, hX0⟩ := block_phi hε hε' hθ0 hθ2 (by positivity : 0 < η / 16)
  have hpow : ∀ᶠ x : ℕ in atTop, max (8 / θ) (16 / η) ≤ (x : ℝ) ^ ε :=
    ((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hlogE : ∀ᶠ x : ℕ in atTop, 2 ≤ Real.log x :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (max X0 1), hpow, hlogE] with x hx hxp hlog
  have hX0x : X0 ≤ x := le_of_max_le_left hx
  have hx1 : 1 ≤ x := le_of_max_le_right hx
  have hx1r : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hx0 : (0 : ℝ) < x := by linarith
  set U := ⌈(x : ℝ) ^ ε⌉₊ with hU
  set V := Nat.sqrt x with hV
  set f : ℕ → ℝ := fun k => (Nat.totient (x / k) : ℝ) - c * x / k with hf
  have hxU : (x : ℝ) ^ ε ≤ U := Nat.le_ceil _
  have h8 : 8 / θ ≤ (U : ℝ) := (le_max_left _ _).trans (hxp.trans hxU)
  have h16 : 16 / η ≤ (x : ℝ) ^ ε := (le_max_right _ _).trans hxp
  have hUpos : (0 : ℝ) < U := lt_of_lt_of_le (by positivity) h8
  have hc0 := c_pos
  have hc1 : c ≤ 1 := by unfold c; rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  -- each term is at most 2x/k
  have hfk : ∀ k, 1 ≤ k → |f k| ≤ 2 * ((x : ℝ) / k) := by
    intro k hk
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hphi : (Nat.totient (x / k) : ℝ) ≤ (x : ℝ) / k :=
      (by exact_mod_cast Nat.totient_le (x / k) : (Nat.totient (x / k) : ℝ) ≤ ((x / k : ℕ) : ℝ)).trans
        Nat.cast_div_le
    have hphi0 : (0 : ℝ) ≤ Nat.totient (x / k) := by positivity
    have hcx : c * x / k ≤ (x : ℝ) / k := by rw [mul_div_assoc]; nlinarith [(by positivity : (0:ℝ) ≤ x / k)]
    have hcx0 : 0 ≤ c * x / k := by positivity
    rw [hf, abs_le]; constructor <;> linarith
  -- reindexing a block
  have hre : ∀ (g : ℕ → ℝ) (N L : ℕ), ∑ k ∈ Ioc N (N + L), g k = ∑ i ∈ Icc 1 L, g (N + i) := by
    intro g N L
    rw [← Finset.Icc_add_one_left_eq_Ioc, ← Finset.map_add_left_Icc, Finset.sum_map]
    rfl
  -- the chained bound
  have claim : ∀ n : ℕ, U ≤ n → n ≤ V →
      |∑ k ∈ Ioc U n, f k| ≤ η / 2 * ∑ k ∈ Ioc U n, (x : ℝ) / k + 2 * θ * x := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro hUn hnV
    set L := ⌊θ * n / 2⌋₊ with hL
    have hnr : (U : ℝ) ≤ n := by exact_mod_cast hUn
    have hn0 : (0 : ℝ) < n := lt_of_lt_of_le hUpos hnr
    have hLle : (L : ℝ) ≤ θ * n / 2 := Nat.floor_le (by positivity)
    have hLge : θ * n / 2 < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    by_cases hbase : n < U + L
    · -- few terms: each at most 2x/U
      have hcnt : ((Ioc U n).card : ℝ) ≤ θ * n / 2 := by
        rw [Nat.card_Ioc]
        have : n - U < L := by omega
        have : ((n - U : ℕ) : ℝ) < L := by exact_mod_cast this
        linarith
      have hn43 : (n : ℝ) ≤ 2 * U := by
        have : (n : ℝ) < U + L := by exact_mod_cast hbase
        nlinarith
      have hS1 : |∑ k ∈ Ioc U n, f k| ≤ ((Ioc U n).card : ℝ) * (2 * ((x : ℝ) / U)) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk1 : U < k := (Finset.mem_Ioc.mp hk).1
        have hkr : (U : ℝ) ≤ k := by exact_mod_cast hk1.le
        refine (hfk k (by omega)).trans ?_
        have : (x : ℝ) / k ≤ (x : ℝ) / U := div_le_div_of_nonneg_left hx0.le hUpos hkr
        linarith
      have hS2 : ((Ioc U n).card : ℝ) * (2 * ((x : ℝ) / U)) ≤ 2 * θ * x := by
        calc ((Ioc U n).card : ℝ) * (2 * ((x : ℝ) / U)) ≤ θ * n / 2 * (2 * ((x : ℝ) / U)) := by
              gcongr
          _ = θ * x * (n / U) := by field_simp
          _ ≤ θ * x * 2 := by
              gcongr
              rw [div_le_iff₀ hUpos]; linarith
          _ = 2 * θ * x := by ring
      have hT0 : 0 ≤ η / 2 * ∑ k ∈ Ioc U n, (x : ℝ) / k :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
      linarith
    · push Not at hbase
      set N := n - L with hN
      have hNn : N + L = n := by omega
      have hUN : U ≤ N := by omega
      have hNlt : N < n := by
        have hL1 : 1 ≤ L := by
          have : (1 : ℝ) ≤ θ * n / 2 := by
            have := mul_le_mul_of_nonneg_left h8 hθ0.le
            rw [show θ * (8 / θ) = 8 by field_simp] at this
            nlinarith
          exact Nat.one_le_iff_ne_zero.mpr (fun h0 => by
            rw [h0] at hLge; push_cast at hLge; linarith)
        omega
      have hNr : (N : ℝ) = n - L := by rw [hN]; push_cast [Nat.sub_le]; rw [Nat.cast_sub (by omega)]
      have ih' := ih N hNlt hUN (by omega)
      -- the block (N, n]
      have hNx : (x : ℝ) ^ ε ≤ N := hxU.trans (by exact_mod_cast hUN)
      have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) hNx
      have hθL : θ / 4 * N ≤ L := by
        have : θ * n / 4 ≥ 1 := by
          have := mul_le_mul_of_nonneg_left h8 hθ0.le
          rw [show θ * (8 / θ) = 8 by field_simp] at this
          nlinarith
        nlinarith
      have hLθ : (L : ℝ) ≤ θ * N := by nlinarith
      have hblock := hX0 x N L hX0x hNx hθL hLθ (by omega)
      have h2N : 2 / (N : ℝ) ≤ η / 8 := by
        rw [div_le_iff₀ hNpos]
        have := mul_le_mul_of_nonneg_left (h16.trans hNx) (by positivity : (0 : ℝ) ≤ η / 8)
        rw [show η / 8 * (16 / η) = 2 by field_simp; norm_num] at this
        linarith
      have hcoef : 4 * θ + 2 * (η / 16) + 2 / N ≤ η / 2 := by linarith
      have hB : |∑ k ∈ Ioc N n, f k| ≤ η / 2 * ∑ k ∈ Ioc N n, (x : ℝ) / k := by
        rw [← hNn, hre f, hre (fun k => (x : ℝ) / k)]
        refine hblock.trans ?_
        have : 0 ≤ ∑ i ∈ Icc 1 L, (x : ℝ) / ((N + i : ℕ) : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        exact mul_le_mul_of_nonneg_right hcoef this
      rw [← Finset.sum_Ioc_consecutive _ hUN hNlt.le, ← Finset.sum_Ioc_consecutive _ hUN hNlt.le]
      have := (abs_add_le _ _).trans (add_le_add ih' hB)
      linarith
  -- conclude
  by_cases hUV : U ≤ V
  · have h := claim V hUV le_rfl
    have hharm : ∑ k ∈ Ioc U V, (x : ℝ) / k ≤ x * (1 + Real.log x) := by
      have hsub : Ioc U V ⊆ Icc 1 V := by
        intro k hk
        have := Finset.mem_Ioc.mp hk
        have hU1 : 1 ≤ U := by exact_mod_cast (show (1:ℝ) ≤ U by
          have : (1 : ℝ) ≤ (x : ℝ) ^ ε := Real.one_le_rpow hx1r hε.le
          linarith)
        exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      calc ∑ k ∈ Ioc U V, (x : ℝ) / k ≤ ∑ k ∈ Icc 1 V, (x : ℝ) / k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = x * ∑ k ∈ Icc 1 V, (1 : ℝ) / k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ ≤ x * (1 + Real.log x) := by
            gcongr
            have hh := harmonic_le_one_add_log V
            rw [harmonic_eq_sum_Icc] at hh
            push_cast at hh
            have hVx : (V : ℝ) ≤ x := by exact_mod_cast Nat.sqrt_le_self x
            have hlV : Real.log V ≤ Real.log x := by
              rcases Nat.eq_zero_or_pos V with h0 | h0
              · rw [h0]; simp; exact Real.log_nonneg hx1r
              · exact Real.log_le_log (by exact_mod_cast h0) hVx
            simp only [one_div] at hh ⊢
            linarith
    have hθx : 2 * θ * x ≤ η / 8 * x := by
      have : 2 * θ ≤ η / 8 := by linarith
      exact mul_le_mul_of_nonneg_right this hx0.le
    have hfin : η / 2 * (x * (1 + Real.log x)) + η / 8 * x ≤ η * (x * Real.log x) := by
      have hxl : η * x * 2 ≤ η * x * Real.log x :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      have : η / 2 * (x * (1 + Real.log x)) + η / 8 * x =
          η * x * (5 / 8) + (η / 2) * (x * Real.log x) := by ring
      rw [this]
      have : η * (x * Real.log x) = η / 2 * (x * Real.log x) + η / 2 * (x * Real.log x) := by ring
      rw [this]
      have : η * x * (5 / 8) ≤ η / 2 * (x * Real.log x) := by
        have : η * x * (5 / 8) ≤ η * x * 1 := by
          have : (0 : ℝ) ≤ η * x := by positivity
          linarith
        linarith
      linarith
    calc |∑ k ∈ Ioc U V, f k| ≤ η / 2 * ∑ k ∈ Ioc U V, (x : ℝ) / k + 2 * θ * x := h
      _ ≤ η / 2 * (x * (1 + Real.log x)) + η / 8 * x := by gcongr
      _ ≤ η * (x * Real.log x) := hfin
  · push Not at hUV
    rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, abs_zero]
    have := Real.log_nonneg hx1r
    positivity

end A317625

-- ===== Small =====
/-! # The range `k ≤ x^ε`: trivial bounds -/

namespace A317625

open Finset Filter

theorem small_range {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x : ℕ in atTop,
    |∑ k ∈ Icc 1 ⌈(x : ℝ) ^ ε⌉₊, ((Nat.totient (x / k) : ℝ) - c * x / k)|
      ≤ 2 * x * (2 + ε * Real.log x) := by
  filter_upwards [eventually_ge_atTop 1] with x hx
  set U := ⌈(x : ℝ) ^ ε⌉₊ with hU
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hterm : ∀ k ∈ Icc 1 U, |(Nat.totient (x / k) : ℝ) - c * x / k| ≤ 2 * x * ((1 : ℝ) / k) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hphi : (Nat.totient (x / k) : ℝ) ≤ (x : ℝ) / k := by
      have h1 : (Nat.totient (x / k) : ℝ) ≤ ((x / k : ℕ) : ℝ) := by
        exact_mod_cast Nat.totient_le (x / k)
      exact h1.trans (Nat.cast_div_le)
    have hphi0 : (0 : ℝ) ≤ Nat.totient (x / k) := by positivity
    have hc0 := c_pos
    have hc1 : c ≤ 1 := by unfold c; rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    have hxk : (0 : ℝ) ≤ (x : ℝ) / k := by positivity
    have hcx : c * x / k ≤ (x : ℝ) / k := by
      rw [mul_div_assoc]; nlinarith
    have hcx0 : 0 ≤ c * x / k := by positivity
    rw [abs_le]
    constructor
    · have : 2 * x * ((1 : ℝ) / k) = 2 * ((x : ℝ) / k) := by ring
      rw [this]; linarith
    · have : 2 * x * ((1 : ℝ) / k) = 2 * ((x : ℝ) / k) := by ring
      rw [this]; linarith
  have hsum : |∑ k ∈ Icc 1 U, ((Nat.totient (x / k) : ℝ) - c * x / k)| ≤
      2 * x * ∑ k ∈ Icc 1 U, (1 : ℝ) / k := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  have hU1 : 1 ≤ U := Nat.one_le_iff_ne_zero.mpr (by
    rw [hU]; exact (Nat.ceil_pos.mpr (by positivity)).ne')
  have hH : ∑ k ∈ Icc 1 U, (1 : ℝ) / k ≤ 1 + Real.log U := by
    have h := harmonic_le_one_add_log U
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa [one_div] using h
  have hUle : (U : ℝ) ≤ 2 * (x : ℝ) ^ ε := by
    have h1 : (U : ℝ) < (x : ℝ) ^ ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (x : ℝ) ^ ε := Real.one_le_rpow hx1 hε.le
    linarith
  have hlogU : Real.log U ≤ 1 + ε * Real.log x := by
    have hUpos : (0 : ℝ) < U := by exact_mod_cast hU1
    calc Real.log U ≤ Real.log (2 * (x : ℝ) ^ ε) := Real.log_le_log hUpos hUle
      _ = Real.log 2 + ε * Real.log x := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hx0]
      _ ≤ 1 + ε * Real.log x := by
          have := Real.log_two_lt_d9; linarith
  calc _ ≤ 2 * x * ∑ k ∈ Icc 1 U, (1 : ℝ) / k := hsum
    _ ≤ 2 * x * (2 + ε * Real.log x) := by
        have : ∑ k ∈ Icc 1 U, (1 : ℝ) / k ≤ 2 + ε * Real.log x := by linarith
        gcongr

end A317625

-- ===== Large =====
/-! # The range `√x < k ≤ x`

Here `m = ⌊x/k⌋ < √x`; grouping by `m`, the sum is `x ∑_{m ≤ √x} φ(m)/(m(m+1)) + O(x)`,
and `∑_{m ≤ M} φ(m)/m² = c log M + o(log M)`. -/

namespace A317625

open Finset Filter

/-- `μ(d)/d²` as a real number. -/
noncomputable def muSq (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2

/-- The real harmonic sum `∑_{e ≤ n} 1/e`. -/
noncomputable def harm (n : ℕ) : ℝ := ∑ e ∈ Ioc 0 n, (1 : ℝ) / e

lemma Icc_one_eq (M : ℕ) : Icc 1 M = Ioc 0 M := by
  ext k
  simp only [mem_Icc, mem_Ioc]
  omega

lemma harm_bounds (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ harm n ∧ harm n ≤ 1 + Real.log n := by
  have e : ((harmonic n : ℚ) : ℝ) = harm n := by
    unfold harm
    rw [harmonic_eq_sum_Icc, Icc_one_eq]
    push_cast
    simp only [one_div]
  have h1 := log_add_one_le_harmonic n
  have h2 := harmonic_le_one_add_log n
  rw [e] at h1 h2
  push_cast at h1
  exact ⟨h1, h2⟩

lemma harm_sub_log (M d : ℕ) (hd : 1 ≤ d) (hdM : d ≤ M) :
    |harm (M / d) - Real.log M| ≤ Real.log d + 1 := by
  obtain ⟨hlo, hhi⟩ := harm_bounds (M / d)
  have hn1 : 1 ≤ M / d := Nat.div_pos hdM hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hnpos : (0 : ℝ) < ((M / d : ℕ) : ℝ) := by exact_mod_cast hn1
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have h1 : Real.log ((M / d : ℕ) : ℝ) ≤ Real.log M :=
    Real.log_le_log hnpos (by exact_mod_cast Nat.div_le_self M d)
  have h2 : Real.log M ≤ Real.log (((M / d : ℕ) : ℝ) + 1) + Real.log d := by
    rw [← Real.log_mul (by positivity) hdpos.ne']
    apply Real.log_le_log hMpos
    have h' : (M : ℝ) < ((M / d : ℕ) : ℝ) * d + d := by
      exact_mod_cast Nat.lt_div_mul_add hd (a := M)
    linarith
  rw [abs_le]
  constructor <;> linarith

lemma log_term_bound (d : ℕ) (hd : 1 ≤ d) :
    (Real.log d + 1) / (d : ℝ) ^ 2 ≤ 3 * (1 / (d : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : Real.log d ≤ (d : ℝ) ^ ((1 : ℝ) / 2) / (1 / 2) :=
    Real.log_le_rpow_div hdpos.le (by norm_num)
  have h2 : 1 ≤ (d : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
  have h3 : (d : ℝ) ^ ((3 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2) = (d : ℝ) ^ 2 := by
    rw [← Real.rpow_add hdpos, ← Real.rpow_two]
    norm_num
  have ha : 0 < (d : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hdpos _
  have hb : 0 < (d : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hdpos _
  rw [← h3, div_le_iff₀ (mul_pos hb ha)]
  have e : 3 * (1 / (d : ℝ) ^ ((3 : ℝ) / 2)) * ((d : ℝ) ^ ((3 : ℝ) / 2) * (d : ℝ) ^ ((1 : ℝ) / 2))
      = 3 * (d : ℝ) ^ ((1 : ℝ) / 2) := by
    field_simp
  rw [e]
  have h1' : (d : ℝ) ^ ((1 : ℝ) / 2) / (1 / 2) = 2 * (d : ℝ) ^ ((1 : ℝ) / 2) := by ring
  linarith

lemma sum_totient_eq (M : ℕ) :
    ∑ m ∈ Icc 1 M, (Nat.totient m : ℝ) / (m : ℝ) ^ 2 =
      ∑ d ∈ Ioc 0 M, muSq d * harm (M / d) := by
  let F : ArithmeticFunction ℝ := ⟨fun d => muSq d, by simp [muSq]⟩
  let G : ArithmeticFunction ℝ := ⟨fun e => 1 / (e : ℝ), by simp⟩
  have hFG : ∀ m, 1 ≤ m → (F * G) m = (Nat.totient m : ℝ) / (m : ℝ) ^ 2 := by
    intro m hm
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d e => F d * G e)]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [show (Nat.totient m : ℝ) / (m : ℝ) ^ 2 = (Nat.totient m : ℝ) / m / m by field_simp,
      totient_div_eq_sum hm, Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨e, rfl⟩ := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := by rintro rfl; simp at hm
    have he0 : e ≠ 0 := by rintro rfl; simp at hm
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd0
    have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he0
    rw [Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0)]
    show (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 * (1 / (e : ℝ)) = _
    push_cast
    field_simp
  rw [Icc_one_eq]
  refine (Finset.sum_congr rfl fun m hm => (hFG m (mem_Ioc.mp hm).1).symm).trans ?_
  exact ArithmeticFunction.sum_Ioc_mul_eq_sum_sum F G M

lemma sum_totient_div_sq_aux : ∃ K : ℝ, ∀ M : ℕ, 1 ≤ M →
    |∑ m ∈ Icc 1 M, (Nat.totient m : ℝ) / (m : ℝ) ^ 2 - c * Real.log M| ≤ K := by
  have hsumm : Summable (fun n : ℕ => 3 * (1 / (n : ℝ) ^ ((3 : ℝ) / 2))) :=
    (Real.summable_one_div_nat_rpow.mpr (by norm_num)).mul_left 3
  refine ⟨∑' n : ℕ, 3 * (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) + 1, fun M hM => ?_⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have e2 : ∑ m ∈ Icc 1 M, (Nat.totient m : ℝ) / (m : ℝ) ^ 2 - c * Real.log M
      = ∑ d ∈ Ioc 0 M, muSq d * (harm (M / d) - Real.log M)
        + Real.log M * (∑ d ∈ Ioc 0 M, muSq d - c) := by
    rw [sum_totient_eq]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  have b1 : |∑ d ∈ Ioc 0 M, muSq d * (harm (M / d) - Real.log M)|
      ≤ ∑' n : ℕ, 3 * (1 / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun d hd => ?_)
      (hsumm.sum_le_tsum (Ioc 0 M) (fun n _ => by positivity))
    obtain ⟨hd1, hdM⟩ := mem_Ioc.mp hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    rw [abs_mul]
    have hmu : |muSq d| ≤ 1 / (d : ℝ) ^ 2 := by
      unfold muSq
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ) ^ 2)]
      gcongr
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hh := harm_sub_log M d hd1 hdM
    have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1)
    calc |muSq d| * |harm (M / d) - Real.log M|
        ≤ 1 / (d : ℝ) ^ 2 * (Real.log d + 1) :=
          mul_le_mul hmu hh (abs_nonneg _) (by positivity)
      _ = (Real.log d + 1) / (d : ℝ) ^ 2 := by ring
      _ ≤ _ := log_term_bound d hd1
  have b2 : |Real.log M * (∑ d ∈ Ioc 0 M, muSq d - c)| ≤ 1 := by
    have hP : |∑ d ∈ Ioc 0 M, muSq d - c| ≤ 1 / M := by
      have := abs_sum_mu_div_sq_sub_c M hM
      rw [Icc_one_eq] at this
      exact this
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hM))]
    calc Real.log M * |∑ d ∈ Ioc 0 M, muSq d - c| ≤ M * (1 / M) :=
          mul_le_mul (Real.log_le_self hMpos.le) hP (abs_nonneg _) hMpos.le
      _ = 1 := by field_simp
  rw [e2]
  exact (abs_add_le _ _).trans (add_le_add b1 b2)

/-- `∑_{m ≤ M} φ(m)/m² ~ c log M`. -/
theorem sum_totient_div_sq (η : ℝ) (hη : 0 < η) : ∀ᶠ M : ℕ in atTop,
    |∑ m ∈ Icc 1 M, (Nat.totient m : ℝ) / (m : ℝ) ^ 2 - c * Real.log M| ≤ η * Real.log M := by
  obtain ⟨K, hK⟩ := sum_totient_div_sq_aux
  have hlog : Tendsto (fun M : ℕ => Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (K / η), eventually_ge_atTop 1] with M hM hM1
  exact (hK M hM1).trans ((div_le_iff₀' hη).mp hM)

lemma nat_div_bounds (x m : ℕ) (hm : 0 < m) :
    ((x / m : ℕ) : ℝ) ≤ (x : ℝ) / m ∧ (x : ℝ) / m < ((x / m : ℕ) : ℝ) + 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : ((x / m : ℕ) : ℝ) * m ≤ x := by exact_mod_cast Nat.div_mul_le_self x m
  have h2 : (x : ℝ) < ((x / m : ℕ) : ℝ) * m + m := by
    exact_mod_cast Nat.lt_div_mul_add hm (a := x)
  constructor
  · rw [le_div_iff₀ hm']
    exact h1
  · rw [div_lt_iff₀ hm']
    linarith

lemma fiber_eq (x V m : ℕ) (hm : 1 ≤ m) (hmM : m + 1 ≤ x / (V + 1)) :
    (Ioc V x).filter (fun k => x / k = m) = Ioc (x / (m + 1)) (x / m) := by
  have hV1 : V + 1 ≤ x / (m + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc (V + 1) * (m + 1) ≤ (V + 1) * (x / (V + 1)) := Nat.mul_le_mul_left _ hmM
      _ ≤ x := Nat.mul_div_le x (V + 1)
  ext k
  simp only [mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨hVk, hkx⟩, hdiv⟩
    have hk : 0 < k := by omega
    have h1 := Nat.div_mul_le_self x k
    have h2 := Nat.lt_div_mul_add hk (a := x)
    rw [hdiv] at h1 h2
    constructor
    · rw [Nat.div_lt_iff_lt_mul (by omega)]
      nlinarith
    · rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
  · rintro ⟨h1, h2⟩
    have h1' := (Nat.div_lt_iff_lt_mul (by omega : 0 < m + 1)).mp h1
    have h2' := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp h2
    refine ⟨⟨by omega, h2.trans (Nat.div_le_self x m)⟩, ?_⟩
    apply Nat.div_eq_of_lt_le
    · nlinarith
    · nlinarith

lemma fiber_card_mul_le (x V m : ℕ) (hm : 1 ≤ m) :
    ((Ioc V x).filter (fun k => x / k = m)).card * m ≤ x := by
  have hsub : (Ioc V x).filter (fun k => x / k = m) ⊆ Ioc 0 (x / m) := by
    intro k hk
    simp only [mem_filter, mem_Ioc] at hk ⊢
    obtain ⟨⟨hVk, hkx⟩, hdiv⟩ := hk
    refine ⟨by omega, ?_⟩
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 := Nat.div_mul_le_self x k
    rw [hdiv] at h1
    nlinarith
  have := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at this
  calc _ ≤ (x / m) * m := Nat.mul_le_mul_right m (by omega)
    _ ≤ x := Nat.div_mul_le_self x m

lemma sum_inv_mul_succ_le (M : ℕ) :
    ∑ m ∈ Icc 1 M, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) ≤ 1 := by
  have key : ∑ m ∈ Icc 1 M, (1 : ℝ) / ((m : ℝ) * ((m : ℝ) + 1)) = 1 - 1 / ((M : ℝ) + 1) := by
    induction M with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      field_simp
      ring
  rw [key]
  have : (0 : ℝ) ≤ 1 / ((M : ℝ) + 1) := by positivity
  linarith

lemma T_bound (x V M : ℕ) (hV1 : x < (V + 1) * (V + 1)) (hV2 : V * V ≤ x)
    (hM : x / (V + 1) = M) :
    |∑ k ∈ Ioc V x, (Nat.totient (x / k) : ℝ)
      - x * ∑ m ∈ Icc 1 M, (Nat.totient m : ℝ) / (m : ℝ) ^ 2| ≤ 3 * x := by
  have hxpos : (0 : ℝ) ≤ x := by positivity
  have hMV : M ≤ V := by
    have : M < V + 1 := by
      rw [← hM, Nat.div_lt_iff_lt_mul (by omega)]
      exact hV1
    omega
  have hMM : M * M ≤ x := (Nat.mul_le_mul hMV hMV).trans hV2
  have hmaps : ∀ k ∈ Ioc V x, x / k ∈ Icc 1 M := by
    intro k hk
    obtain ⟨hVk, hkx⟩ := mem_Ioc.mp hk
    rw [mem_Icc, ← hM]
    exact ⟨Nat.div_pos hkx (by omega), Nat.div_le_div_left (by omega) (by omega)⟩
  have hT : ∑ k ∈ Ioc V x, (Nat.totient (x / k) : ℝ)
      = ∑ m ∈ Icc 1 M, (((Ioc V x).filter (fun k => x / k = m)).card : ℝ)
          * (Nat.totient m : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to' hmaps (fun m => (Nat.totient m : ℝ))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  have hpt : ∀ m ∈ Icc 1 M,
      |(((Ioc V x).filter (fun k => x / k = m)).card : ℝ) * (Nat.totient m : ℝ)
        - x * ((Nat.totient m : ℝ) / (m : ℝ) ^ 2)|
      ≤ (m : ℝ) + x * (1 / ((m : ℝ) * ((m : ℝ) + 1))) + (if m = M then (x : ℝ) else 0) := by
    intro m hm
    obtain ⟨hm1, hmM⟩ := mem_Icc.mp hm
    generalize hN : ((Ioc V x).filter (fun k => x / k = m)).card = N
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hφ0 : (0 : ℝ) ≤ (Nat.totient m : ℝ) := by positivity
    have hφm : (Nat.totient m : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
    have hq : (0 : ℝ) ≤ x * (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by positivity
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    rcases eq_or_lt_of_le hmM with heq | hlt
    · rw [if_pos heq]
      have hA : (N : ℝ) * (Nat.totient m : ℝ) ≤ x := by
        have h0 : N * m ≤ x := hN ▸ fiber_card_mul_le x V m hm1
        have h1 : (N : ℝ) * (m : ℝ) ≤ x := by exact_mod_cast h0
        nlinarith
      have hA0 : (0 : ℝ) ≤ (N : ℝ) * (Nat.totient m : ℝ) := by positivity
      have hB : x * ((Nat.totient m : ℝ) / (m : ℝ) ^ 2) ≤ x := by
        have : (Nat.totient m : ℝ) / (m : ℝ) ^ 2 ≤ 1 := by
          rw [div_le_one (by positivity)]
          have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
          nlinarith
        nlinarith
      have hB0 : (0 : ℝ) ≤ x * ((Nat.totient m : ℝ) / (m : ℝ) ^ 2) := by positivity
      rw [abs_le]
      constructor <;> linarith
    · rw [if_neg hlt.ne, add_zero]
      have hfib : N = x / m - x / (m + 1) := by
        rw [← hN, fiber_eq x V m hm1 (by rw [hM]; omega), Nat.card_Ioc]
      obtain ⟨a1, a2⟩ := nat_div_bounds x m (by omega)
      obtain ⟨b1, b2⟩ := nat_div_bounds x (m + 1) (by omega)
      have hle : x / (m + 1) ≤ x / m := Nat.div_le_div_left (by omega) (by omega)
      have hNr : (N : ℝ) = ((x / m : ℕ) : ℝ) - ((x / (m + 1) : ℕ) : ℝ) := by
        rw [hfib, Nat.cast_sub hle]
      have hc : (((m + 1 : ℕ)) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hc] at b1 b2
      have hid : (x : ℝ) / m - x / ((m : ℝ) + 1) - x / (m : ℝ) ^ 2
          = -(x / ((m : ℝ) ^ 2 * ((m : ℝ) + 1))) := by
        field_simp
        ring
      have hr : (0 : ℝ) ≤ x / ((m : ℝ) ^ 2 * ((m : ℝ) + 1)) := by positivity
      have habs : |(N : ℝ) - x / (m : ℝ) ^ 2| ≤ 1 + x / ((m : ℝ) ^ 2 * ((m : ℝ) + 1)) := by
        rw [abs_le]
        constructor <;> linarith
      have e : (N : ℝ) * (Nat.totient m : ℝ) - x * ((Nat.totient m : ℝ) / (m : ℝ) ^ 2)
          = (Nat.totient m : ℝ) * ((N : ℝ) - x / (m : ℝ) ^ 2) := by ring
      rw [e, abs_mul, abs_of_nonneg hφ0]
      calc (Nat.totient m : ℝ) * |(N : ℝ) - x / (m : ℝ) ^ 2|
          ≤ m * (1 + x / ((m : ℝ) ^ 2 * ((m : ℝ) + 1))) :=
            mul_le_mul hφm habs (abs_nonneg _) hmpos.le
        _ = m + x * (1 / ((m : ℝ) * ((m : ℝ) + 1))) := by field_simp
  have hsumm : ∑ m ∈ Icc 1 M, (m : ℝ) ≤ x := by
    have h1 : ∑ m ∈ Icc 1 M, (m : ℝ) ≤ (Icc 1 M).card • (M : ℝ) :=
      Finset.sum_le_card_nsmul _ _ _ (fun m hm => by exact_mod_cast (mem_Icc.mp hm).2)
    rw [Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel] at h1
    have h2 : (M : ℝ) * (M : ℝ) ≤ x := by exact_mod_cast hMM
    linarith
  have htele := sum_inv_mul_succ_le M
  rw [hT, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ m ∈ Icc 1 M,
        |(((Ioc V x).filter (fun k => x / k = m)).card : ℝ) * (Nat.totient m : ℝ)
          - x * ((Nat.totient m : ℝ) / (m : ℝ) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Icc 1 M, ((m : ℝ) + x * (1 / ((m : ℝ) * ((m : ℝ) + 1)))
          + (if m = M then (x : ℝ) else 0)) := Finset.sum_le_sum hpt
    _ = ∑ m ∈ Icc 1 M, (m : ℝ) + x * ∑ m ∈ Icc 1 M, 1 / ((m : ℝ) * ((m : ℝ) + 1))
          + ∑ m ∈ Icc 1 M, (if m = M then (x : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 3 * x := by
        have h3 : ∑ m ∈ Icc 1 M, (if m = M then (x : ℝ) else 0) ≤ x := by
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact hxpos
        have h4 : x * ∑ m ∈ Icc 1 M, 1 / ((m : ℝ) * ((m : ℝ) + 1)) ≤ x * 1 :=
          mul_le_mul_of_nonneg_left htele hxpos
        linarith

lemma sqrt_div_facts (x V : ℕ) (hV1 : x < (V + 1) * (V + 1)) (hV2 : V * V ≤ x) (hV : 1 ≤ V) :
    x / (V + 1) ≤ V ∧ V ≤ x / (V + 1) + 1 := by
  constructor
  · have : x / (V + 1) < V + 1 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      exact hV1
    omega
  · obtain ⟨W, rfl⟩ : ∃ W, V = W + 1 := ⟨V - 1, by omega⟩
    have : W ≤ x / (W + 1 + 1) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    omega

/-- The large range: `∑_{√x < k ≤ x} φ(⌊x/k⌋) = c x ∑_{√x < k ≤ x} 1/k + o(x log x)`. -/
theorem large_range (η : ℝ) (hη : 0 < η) : ∀ᶠ x : ℕ in atTop,
    |∑ k ∈ Ioc (Nat.sqrt x) x, ((Nat.totient (x / k) : ℝ) - c * x / k)| ≤ η * (x * Real.log x) := by
  obtain ⟨M0, hM0⟩ := eventually_atTop.mp (sum_totient_div_sq η hη)
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (2 * (3 + 2 * c) / η),
    eventually_ge_atTop ((M0 + 3) * (M0 + 3))] with x hxlog hxbig
  have hV3 : M0 + 3 ≤ Nat.sqrt x := Nat.le_sqrt.mpr hxbig
  have hV2 : Nat.sqrt x * Nat.sqrt x ≤ x := Nat.sqrt_le x
  have hV1 : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
  generalize Nat.sqrt x = V at hV3 hV2 hV1 ⊢
  obtain ⟨hMV, hVM⟩ := sqrt_div_facts x V hV1 hV2 (by omega)
  have hT := T_bound x V _ hV1 hV2 rfl
  generalize hM : x / (V + 1) = M at hMV hVM hT
  have hA := hM0 M (by omega)
  have hc := c_pos
  have hVx : V ≤ x := by nlinarith
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hMr : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hVr : (0 : ℝ) < V := by exact_mod_cast (by omega : 0 < V)
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  -- `log M` versus `log x / 2`
  have hL1 : 2 * Real.log M ≤ Real.log x := by
    have h : (M : ℝ) * M ≤ x := by exact_mod_cast (Nat.mul_le_mul hMV hMV).trans hV2
    have h' := Real.log_le_log (by positivity) h
    rw [Real.log_mul hMr.ne' hMr.ne'] at h'
    linarith
  have hL2 : Real.log x ≤ 2 * Real.log M + 2 := by
    have hn : x ≤ (2 * M) * (2 * M) := by
      have h1 : V + 1 ≤ 2 * M := by omega
      exact hV1.le.trans (Nat.mul_le_mul h1 h1)
    have h : (x : ℝ) ≤ (2 * (M : ℝ)) * (2 * (M : ℝ)) := by exact_mod_cast hn
    have h' := Real.log_le_log hx0 h
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hMr.ne'] at h'
    linarith
  -- harmonic sums
  obtain ⟨hx1, hx2⟩ := harm_bounds x
  obtain ⟨hv1, hv2⟩ := harm_bounds V
  have hx1' : Real.log x ≤ harm x :=
    (Real.log_le_log hx0 (by linarith)).trans hx1
  have hv2' : 2 * Real.log V ≤ Real.log x := by
    have h : (V : ℝ) * V ≤ x := by exact_mod_cast hV2
    have h' := Real.log_le_log (by positivity) h
    rw [Real.log_mul hVr.ne' hVr.ne'] at h'
    linarith
  have hv1' : Real.log x ≤ 2 * Real.log ((V : ℝ) + 1) := by
    have h : (x : ℝ) ≤ ((V : ℝ) + 1) * ((V : ℝ) + 1) := by exact_mod_cast hV1.le
    have h' := Real.log_le_log hx0 h
    rw [Real.log_mul (by positivity) (by positivity)] at h'
    linarith
  have hD : ∑ k ∈ Ioc V x, (1 : ℝ) / k = harm x - harm V := by
    unfold harm
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le V) hVx]
    ring
  have hgoal : ∑ k ∈ Ioc V x, ((Nat.totient (x / k) : ℝ) - c * x / k)
      = ∑ k ∈ Ioc V x, (Nat.totient (x / k) : ℝ) - c * x * (harm x - harm V) := by
    rw [Finset.sum_sub_distrib, ← hD, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hgoal]
  obtain ⟨t1, t2⟩ := abs_le.mp hT
  obtain ⟨a1, a2⟩ := abs_le.mp hA
  have hcx : 0 ≤ c * (x : ℝ) := by positivity
  have hLnn : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have p1 := mul_le_mul_of_nonneg_left a2 hx0.le
  have p2 := mul_le_mul_of_nonneg_left a1 hx0.le
  have p3 : (x : ℝ) * (η * Real.log M) ≤ x * (η * (Real.log x / 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hη.le) hx0.le
  have q1 : c * x * Real.log M ≤ c * x * (Real.log x / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hcx
  have q2 : c * x * (Real.log x / 2 - 1) ≤ c * x * Real.log M :=
    mul_le_mul_of_nonneg_left (by linarith) hcx
  have r1 : c * x * (harm x - harm V) ≤ c * x * (Real.log x / 2 + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hcx
  have r2 : c * x * (Real.log x / 2 - 1) ≤ c * x * (harm x - harm V) :=
    mul_le_mul_of_nonneg_left (by linarith) hcx
  have fin : (x : ℝ) * (2 * (3 + 2 * c)) ≤ x * (η * Real.log x) :=
    mul_le_mul_of_nonneg_left ((div_le_iff₀' hη).mp hxlog) hx0.le
  rw [abs_le]
  constructor <;> nlinarith

end A317625

-- ===== Main =====
/-! # A317625: ∑_{k ≤ n} φ(⌊n/k⌋) ~ n log n / ζ(2)

Top-level assembly. The three ranges of `k` are handled by `small_range`, `mid_range` and
`large_range` (see `notes/proof.md`). -/

namespace A317625

open Filter Asymptotics Finset

/-- The sequence, exactly as in the problem statement. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, Nat.totient (n / k)

lemma zeta_two_re : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
  rw [riemannZeta_two]
  norm_cast

/-- The reduction: it suffices that for every `η > 0`, eventually
`|a n - c n log n| ≤ η n log n`. -/
lemma isEquivalent_of_eventually
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
      |(a n : ℝ) - c * n * Real.log n| ≤ η * (n * Real.log n)) :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (n : ℝ) * Real.log n / (riemannZeta 2).re) := by
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hc : 0 < c := by unfold c; positivity
  have hv : ∀ n : ℕ, (n : ℝ) * Real.log n / (riemannZeta 2).re = c * n * Real.log n := by
    intro n; rw [zeta_two_re]; unfold c; field_simp
  simp_rw [hv]
  refine IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [h (ε * c) (by positivity), eventually_ge_atTop 1] with n hn hn1
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hnn : (0 : ℝ) ≤ c * n * Real.log n := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
  calc |(a n : ℝ) - c * n * Real.log n| ≤ ε * c * (n * Real.log n) := hn
    _ = ε * (c * n * Real.log n) := by ring

lemma harmonic_close (n : ℕ) (hn : 1 ≤ n) :
    |∑ k ∈ Icc 1 n, (1 : ℝ) / k - Real.log n| ≤ 1 := by
  have h1 := log_add_one_le_harmonic n
  have h2 := harmonic_le_one_add_log n
  have hs : (∑ k ∈ Icc 1 n, (1 : ℝ) / k) = (harmonic n : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  have hlog : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hn) (by push_cast; linarith)
  rw [hs, abs_le]; constructor <;> linarith

lemma c_le_one : c ≤ 1 := by
  unfold c; rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]

/-- For large `n`, `⌈n^ε⌉ ≤ ⌊√n⌋` when `ε ≤ 1/4`. -/
lemma ceil_rpow_le_sqrt {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∀ᶠ n : ℕ in atTop, ⌈(n : ℝ) ^ ε⌉₊ ≤ Nat.sqrt n := by
  filter_upwards [eventually_ge_atTop 16] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  set t : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht4 : t ^ 4 = n := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have ht2 : 2 ≤ t := by
    by_contra h
    have h := lt_of_not_ge h
    have : t ^ 4 < 2 ^ 4 := pow_lt_pow_left₀ h ht0 (by norm_num)
    have h16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hle : (n : ℝ) ^ ε ≤ t := Real.rpow_le_rpow_of_exponent_le hn1 hε4
  set s := Nat.sqrt n
  have hs : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have hs' : (n : ℝ) < ((s : ℝ) + 1) ^ 2 := by
    have : ((n : ℕ) : ℝ) < (((s + 1) * (s + 1) : ℕ) : ℝ) := by exact_mod_cast hs
    push_cast at this; nlinarith
  have hts : t + 1 < s := by
    by_contra h
    have h := le_of_not_gt h
    have h1 : ((s : ℝ) + 1) ^ 2 ≤ (t + 2) ^ 2 := by
      have : (0 : ℝ) ≤ (s : ℝ) + 1 := by positivity
      nlinarith
    have h2 : (t + 2) ^ 2 ≤ t ^ 4 := by
      have hfac : t ^ 4 - (t + 2) ^ 2 = (t - 2) * ((t + 1) * (t ^ 2 + t + 2)) := by ring
      have : 0 ≤ (t - 2) * ((t + 1) * (t ^ 2 + t + 2)) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    linarith
  have hceil : (⌈(n : ℝ) ^ ε⌉₊ : ℝ) < (n : ℝ) ^ ε + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have : (⌈(n : ℝ) ^ ε⌉₊ : ℝ) < s := by linarith
  exact_mod_cast this.le

/-- The main estimate. -/
theorem main_estimate (η : ℝ) (hη : 0 < η) : ∀ᶠ n : ℕ in atTop,
    |(a n : ℝ) - c * n * Real.log n| ≤ η * (n * Real.log n) := by
  set ε : ℝ := min (1 / 4) (η / 8) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hε8 : ε ≤ η / 8 := min_le_right _ _
  have hlogE : ∀ᶠ n : ℕ in atTop, 20 / η ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [small_range hε, middle_range hε hε4 (by positivity : 0 < η / 4),
    large_range (η / 4) (by positivity), ceil_rpow_le_sqrt hε hε4, hlogE,
    eventually_ge_atTop 1] with n hS hM hL hUV hlog hn1
  set U := ⌈(n : ℝ) ^ ε⌉₊ with hU
  set V := Nat.sqrt n with hV
  have hVn : V ≤ n := Nat.sqrt_le_self n
  set f : ℕ → ℝ := fun k => (Nat.totient (n / k) : ℝ) - c * n / k with hf
  have e1 : Icc 1 n = Ioc 0 n := by simpa using Finset.Icc_add_one_left_eq_Ioc (0 : ℕ) n
  have e2 : Icc 1 U = Ioc 0 U := by simpa using Finset.Icc_add_one_left_eq_Ioc (0 : ℕ) U
  have hsplit : ∑ k ∈ Icc 1 n, f k =
      ∑ k ∈ Icc 1 U, f k + ∑ k ∈ Ioc U V, f k + ∑ k ∈ Ioc V n, f k := by
    rw [e1, e2, Finset.sum_Ioc_consecutive _ (Nat.zero_le U) hUV,
      Finset.sum_Ioc_consecutive _ (Nat.zero_le V) hVn]
  have hD : |∑ k ∈ Icc 1 n, f k| ≤
      2 * n * (2 + ε * Real.log n) + η / 4 * (n * Real.log n) + η / 4 * (n * Real.log n) := by
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hS hM)) hL)
  have ha : (a n : ℝ) = ∑ k ∈ Icc 1 n, (Nat.totient (n / k) : ℝ) := by
    simp [a]
  have hsum : ∑ k ∈ Icc 1 n, f k =
      (a n : ℝ) - c * n * ∑ k ∈ Icc 1 n, (1 : ℝ) / k := by
    rw [ha, hf, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hH := harmonic_close n hn1
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hc0 := c_pos
  have hc1 := c_le_one
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have hdiff : |(a n : ℝ) - c * n * Real.log n| ≤
      |∑ k ∈ Icc 1 n, f k| + c * n * |∑ k ∈ Icc 1 n, (1 : ℝ) / k - Real.log n| := by
    rw [hsum]
    have : (a n : ℝ) - c * n * Real.log n =
        ((a n : ℝ) - c * n * ∑ k ∈ Icc 1 n, (1 : ℝ) / k) +
          c * n * (∑ k ∈ Icc 1 n, (1 : ℝ) / k - Real.log n) := by ring
    rw [this]
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c * n)]
  have hcn : c * n * |∑ k ∈ Icc 1 n, (1 : ℝ) / k - Real.log n| ≤ n := by
    calc c * n * |∑ k ∈ Icc 1 n, (1 : ℝ) / k - Real.log n| ≤ 1 * n * 1 := by
          gcongr
      _ = n := by ring
  have h5 : 5 * (n : ℝ) ≤ η / 4 * (n * Real.log n) := by
    have : 5 ≤ η / 4 * Real.log n := by
      have := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ η / 4)
      rwa [show η / 4 * (20 / η) = 5 by field_simp; norm_num] at this
    nlinarith
  have hε' : 2 * n * (ε * Real.log n) ≤ η / 4 * (n * Real.log n) := by
    have : 2 * ε ≤ η / 4 := by linarith
    have hnl : 0 ≤ (n : ℝ) * Real.log n := by positivity
    nlinarith
  nlinarith

theorem main :
    IsEquivalent atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (n : ℝ) * Real.log n / (riemannZeta 2).re) :=
  isEquivalent_of_eventually main_estimate

end A317625

theorem OMA.solution : type_of% @OMA.S_oeis_a317625.main := by
  exact A317625.main

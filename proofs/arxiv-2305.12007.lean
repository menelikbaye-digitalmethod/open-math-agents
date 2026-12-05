import OMAStatements.S_arxiv_2305_12007
import Mathlib

-- Proposition 6 of arXiv:2305.12007. The phi(d) terms of c_d(r) have modulus 1, so equality in
-- the triangle inequality forces all of them to coincide; comparing zeta^r with (zeta^-1)^r gives
-- d | 2r. Conversely zeta^(kd) = 1 and zeta^((2k-1)d/2) = -1 for every primitive d-th root zeta.

namespace OMA.Proof_arxiv_2305_12007

theorem re_eq_one {z : ℂ} (hn : ‖z‖ = 1) (hr : z.re = 1) : z = 1 := by
  have h2 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn]; norm_num
  have him : z.im = 0 := by nlinarith
  exact Complex.ext hr him

theorem all_eq (s : Finset ℂ) (f : ℂ → ℂ) (h1 : ∀ x ∈ s, ‖f x‖ = 1)
    (hs : ‖∑ x ∈ s, f x‖ = (s.card : ℝ)) (hne : s.Nonempty) :
    ∀ x ∈ s, f x = (∑ y ∈ s, f y) / (s.card : ℂ) := by
  set S := ∑ y ∈ s, f y with hS
  set n : ℝ := (s.card : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast hne.card_pos
  set u : ℂ := S / (n : ℂ) with hu
  have hncast : ((s.card : ℂ)) = (n : ℂ) := by rw [hn]; push_cast; rfl
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_div, hs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnpos, div_self hnpos.ne']
  have hterm : ∀ x ∈ s, ((starRingEnd ℂ) u * f x).re ≤ 1 := by
    intro x hx
    calc ((starRingEnd ℂ) u * f x).re ≤ ‖(starRingEnd ℂ) u * f x‖ := Complex.re_le_norm _
      _ = 1 := by rw [norm_mul, Complex.norm_conj, hun, h1 x hx, one_mul]
  have hsum : ∑ x ∈ s, ((starRingEnd ℂ) u * f x).re = n := by
    rw [← Complex.re_sum, ← Finset.mul_sum, ← hS, hu, map_div₀, Complex.conj_ofReal]
    rw [div_mul_eq_mul_div, Complex.conj_mul', hs, ← Complex.ofReal_pow, ← Complex.ofReal_div,
      Complex.ofReal_re]
    field_simp
  have hall : ∀ x ∈ s, ((starRingEnd ℂ) u * f x).re = 1 := by
    have h := (Finset.sum_eq_sum_iff_of_le hterm).mp (by rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one])
    exact h
  intro x hx
  have h1' : (starRingEnd ℂ) u * f x = 1 :=
    re_eq_one (by rw [norm_mul, Complex.norm_conj, hun, h1 x hx, one_mul]) (hall x hx)
  have huu : u * (starRingEnd ℂ) u = 1 := by
    rw [Complex.mul_conj', hun]; norm_num
  rw [hncast, ← hu]
  calc f x = u * ((starRingEnd ℂ) u * f x) := by rw [← mul_assoc, huu, one_mul]
    _ = u := by rw [h1', mul_one]

theorem main_proof : ∀ d r : ℕ, 0 < d → 0 < r →
    ‖∑ ζ ∈ primitiveRoots d ℂ, ζ ^ r‖ ≤ (d.totient : ℝ) ∧
    (‖∑ ζ ∈ primitiveRoots d ℂ, ζ ^ r‖ = (d.totient : ℝ) ↔
      (∃ k : ℕ, 1 ≤ k ∧ r = k * d) ∨
      (Even d ∧ ∃ k : ℕ, 1 ≤ k ∧ r = (2 * k - 1) * (d / 2))) := by
  intro d r hd hr
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d)) d :=
    Complex.isPrimitiveRoot_exp d hd.ne'
  set ζ0 := Complex.exp (2 * Real.pi * Complex.I / d) with hζ0
  have hmem : ∀ ζ, ζ ∈ primitiveRoots d ℂ ↔ IsPrimitiveRoot ζ d := fun ζ => mem_primitiveRoots hd
  have hcard : (primitiveRoots d ℂ).card = d.totient := Complex.card_primitiveRoots d
  have hunit : ∀ ζ ∈ primitiveRoots d ℂ, ‖ζ ^ r‖ = 1 := by
    intro ζ hζ
    rw [norm_pow, ((hmem ζ).mp hζ).norm'_eq_one hd.ne', one_pow]
  have hbound : ‖∑ ζ ∈ primitiveRoots d ℂ, ζ ^ r‖ ≤ (d.totient : ℝ) := by
    calc ‖∑ ζ ∈ primitiveRoots d ℂ, ζ ^ r‖ ≤ ∑ ζ ∈ primitiveRoots d ℂ, ‖ζ ^ r‖ := norm_sum_le _ _
      _ = ∑ ζ ∈ primitiveRoots d ℂ, (1 : ℝ) := Finset.sum_congr rfl hunit
      _ = d.totient := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
  refine ⟨hbound, ⟨fun heq => ?_, fun h => ?_⟩⟩
  · -- the maximum forces ζ0^r = ζ0⁻¹^r
    have hne : (primitiveRoots d ℂ).Nonempty := ⟨ζ0, (hmem ζ0).mpr hprim⟩
    have hs : ‖∑ ζ ∈ primitiveRoots d ℂ, ζ ^ r‖ = ((primitiveRoots d ℂ).card : ℝ) := by
      rw [heq, hcard]
    have h := all_eq _ (fun ζ => ζ ^ r) hunit hs hne
    have ha := h ζ0 ((hmem ζ0).mpr hprim)
    have hb := h ζ0⁻¹ ((hmem _).mpr hprim.inv)
    have hab : ζ0 ^ r = ζ0⁻¹ ^ r := ha.trans hb.symm
    have h2 : ζ0 ^ (2 * r) = 1 := by
      have hz : ζ0 ≠ 0 := hprim.ne_zero hd.ne'
      rw [inv_pow] at hab
      have : ζ0 ^ r * ζ0 ^ r = 1 := by
        nth_rewrite 2 [hab]; exact mul_inv_cancel₀ (pow_ne_zero _ hz)
      rw [two_mul, pow_add]; exact this
    obtain ⟨j, hj⟩ := (hprim.pow_eq_one_iff_dvd _).mp h2
    rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      refine ⟨k, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0; simp at hk; subst hk; omega
        · exact h0
      · have : 2 * r = 2 * (k * d) := by rw [hj, hk]; ring
        omega
    · right
      have hde : Even d := by
        have : Even (d * j) := ⟨r, by rw [← hj]; ring⟩
        rcases Nat.even_mul.mp this with h | h
        · exact h
        · exact absurd h (Nat.not_even_iff_odd.mpr ⟨k, hk⟩)
      obtain ⟨e, he⟩ := hde
      refine ⟨⟨e, he⟩, k + 1, by omega, ?_⟩
      have hd2 : d / 2 = e := by omega
      rw [hd2]
      have : 2 * r = 2 * ((2 * (k + 1) - 1) * e) := by
        rw [hj, hk, he, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]; ring
      omega
  · rcases h with ⟨k, _, rfl⟩ | ⟨⟨e, he⟩, k, hk, rfl⟩
    · have : ∀ ζ ∈ primitiveRoots d ℂ, ζ ^ (k * d) = 1 := by
        intro ζ hζ
        rw [mul_comm, pow_mul, ((hmem ζ).mp hζ).pow_eq_one, one_pow]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
      simp
    · have hd2 : d / 2 = e := by omega
      rw [hd2]
      have he0 : e ≠ 0 := by omega
      have : ∀ ζ ∈ primitiveRoots d ℂ, ζ ^ ((2 * k - 1) * e) = -1 := by
        intro ζ hζ
        have hp := ((hmem ζ).mp hζ).pow_of_dvd he0 ⟨2, by omega⟩
        rw [show d / e = 2 from Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero he0) (by omega)] at hp
        rw [mul_comm, pow_mul, hp.eq_neg_one_of_two_right]
        exact Odd.neg_one_pow ⟨k - 1, by omega⟩
      rw [Finset.sum_congr rfl this, Finset.sum_const, hcard, nsmul_eq_mul, mul_neg, mul_one,
        norm_neg]
      simp

end OMA.Proof_arxiv_2305_12007

open OMA.Proof_arxiv_2305_12007 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2305_12007.main := main_proof

import OMAReductions.R_oeis_a117547_R1
import Mathlib

/-!
Nagell's equation `2 k^2 + 1 = y^p` with `k` even and `p` an odd prime: only `k = 0`. In `ℤ√-2`, which is a principal
ideal domain, `1 + k √-2` is coprime to its conjugate, so it is a `p`-th power `(a + b √-2)^p`. Then `a ∣ 1`, and with
`c = a b` (which is even) the real part of `(1 + c √-2)^p` is `±1`. Put `p = 2 t + 1` and
`(1 + c √-2)^(2 t) - 1 = 2 c E (c r + i √-2)` with `E ≠ 0` and `r`, `i` odd (a 2-adic induction: odd `t`, then doubling);
the real part gives `r = 2 i`, a contradiction, unless `c = 0`.
-/

namespace OMA.P_a117547_even

abbrev R := ℤ√(-2)

theorem norm' (x : R) : x.norm = x.re ^ 2 + 2 * x.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

theorem norm_pos {x : R} (h : x ≠ 0) : 0 < x.norm := by
  refine lt_of_le_of_ne (Zsqrtd.norm_nonneg (by norm_num) x) fun e => h ?_
  exact (Zsqrtd.norm_eq_zero_iff (by norm_num) x).mp e.symm

theorem dom : IsDomain R := by
  have : NoZeroDivisors R := ⟨by
    intro a b h
    have h' : a.norm * b.norm = 0 := by rw [← Zsqrtd.norm_mul, h]; simp [Zsqrtd.norm_def]
    rcases mul_eq_zero.mp h' with h | h
    · exact Or.inl ((Zsqrtd.norm_eq_zero_iff (by norm_num) a).mp h)
    · exact Or.inr ((Zsqrtd.norm_eq_zero_iff (by norm_num) b).mp h)⟩
  exact NoZeroDivisors.to_isDomain R

theorem round_exists (u N : ℤ) (hN : 0 < N) : ∃ q : ℤ, 4 * (u - N * q) ^ 2 ≤ N ^ 2 := by
  refine ⟨(2 * u + N) / (2 * N), ?_⟩
  have h1 := Int.emod_add_mul_ediv (2 * u + N) (2 * N)
  have h2 := Int.emod_nonneg (2 * u + N) (by omega : 2 * N ≠ 0)
  have h3 := Int.emod_lt_of_pos (2 * u + N) (by omega : 0 < 2 * N)
  set q := (2 * u + N) / (2 * N)
  set s := (2 * u + N) % (2 * N)
  have h4 : 2 * (u - N * q) = s - N := by linarith
  have h5 : 4 * (u - N * q) ^ 2 = (s - N) ^ 2 := by rw [← h4]; ring
  rw [h5]
  nlinarith

theorem div_exists (a b : R) (hb : b ≠ 0) : ∃ q : R, (a - b * q).norm < b.norm := by
  have hN := norm_pos hb
  obtain ⟨q1, h1⟩ := round_exists (a * star b).re b.norm hN
  obtain ⟨q2, h2⟩ := round_exists (a * star b).im b.norm hN
  refine ⟨⟨q1, q2⟩, ?_⟩
  have e : (a - b * ⟨q1, q2⟩) * star b = a * star b - (b.norm : R) * ⟨q1, q2⟩ := by
    rw [Zsqrtd.norm_eq_mul_conj]; ring
  have hs : (star b).norm = b.norm := by simp [norm']
  have h : (a - b * ⟨q1, q2⟩).norm * b.norm =
      ((a * star b).re - b.norm * q1) ^ 2 + 2 * ((a * star b).im - b.norm * q2) ^ 2 := by
    rw [← hs, ← Zsqrtd.norm_mul, hs, e, norm']
    simp
  by_contra hlt
  push Not at hlt
  nlinarith

theorem pid : IsPrincipalIdealRing R := by
  refine ⟨fun I => ?_⟩
  by_cases h0 : ∃ x ∈ I, x ≠ 0
  · have hex : ∃ n : ℕ, ∃ x ∈ I, x ≠ 0 ∧ x.norm.natAbs = n := by
      obtain ⟨x, hx, hx0⟩ := h0
      exact ⟨_, x, hx, hx0, rfl⟩
    classical
    obtain ⟨b, hb, hb0, hbn⟩ := Nat.find_spec hex
    refine ⟨b, le_antisymm (fun a ha => ?_) ?_⟩
    · obtain ⟨q, hq⟩ := div_exists a b hb0
      have hmem : a - b * q ∈ I := I.sub_mem ha (I.mul_mem_right q hb)
      have hz : a - b * q = 0 := by
        by_contra hne
        have hmin := Nat.find_min' hex ⟨_, hmem, hne, rfl⟩
        have := norm_pos hne
        have := norm_pos hb0
        omega
      exact Submodule.mem_span_singleton.mpr ⟨q, by rw [smul_eq_mul, mul_comm]; exact (sub_eq_zero.mp hz).symm⟩
    · exact (Submodule.span_singleton_le_iff_mem b I).mpr hb
  · push Not at h0
    refine ⟨0, le_antisymm (fun a ha => ?_) (by simp)⟩
    rw [h0 a ha]
    exact Submodule.zero_mem _

theorem root {k y : ℤ} {p : ℕ} (hp : p % 2 = 1) (h : y ^ p = 2 * k ^ 2 + 1) :
    ∃ w : R, w ^ p = ⟨1, k⟩ := by
  have := dom
  have := pid
  have hprod : (⟨1, k⟩ : R) * ⟨1, -k⟩ = (y : R) ^ p := by
    rw [← Int.cast_pow, h]
    ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;> ring
  have hcop : IsCoprime (⟨1, k⟩ : R) ⟨1, -k⟩ := by
    refine ⟨⟨1 - k ^ 2, -k⟩, ⟨-k ^ 2, 0⟩, ?_⟩
    ext <;> simp <;> ring
  obtain ⟨d, u, hd⟩ := exists_associated_pow_of_mul_eq_pow' hcop hprod
  have hu : ((u : Rˣ) : R).norm = 1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr u.isUnit
  rw [norm'] at hu
  have him : (u : R).im = 0 := by
    by_contra hne
    have : 0 < (u : R).im ^ 2 := by positivity
    nlinarith [sq_nonneg (u : R).re]
  have hre : (u : R).re = 1 ∨ (u : R).re = -1 := by
    rw [him] at hu
    exact mul_self_eq_one_iff.mp (by linarith)
  have hodd : Odd p := Nat.odd_iff.mpr hp
  rcases hre with hre | hre
  · refine ⟨d, ?_⟩
    rw [← hd, show (u : R) = 1 from Zsqrtd.ext hre him, mul_one]
  · refine ⟨-d, ?_⟩
    rw [hodd.neg_pow, ← hd, show (u : R) = -1 from Zsqrtd.ext (by simpa using hre) (by simpa using him)]
    ring

/-- `a` divides the real part of an odd power of `a + b √-2`. -/
theorem dvd_re (w : R) (t : ℕ) : w.re ∣ ((w ^ 2) ^ t).im := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, Zsqrtd.im_mul]
    refine dvd_add (Dvd.dvd.mul_left ⟨2 * w.im, ?_⟩ _) (Dvd.dvd.mul_right ih _)
    rw [pow_two, Zsqrtd.im_mul]
    ring

theorem base (c : ℤ) (t : ℕ) : ∃ r i : ℤ, ((⟨1, c⟩ : R) ^ 2) ^ t = ⟨1 + 2 * c ^ 2 * r, 2 * c * i⟩ ∧
    r % 2 = t % 2 ∧ i % 2 = t % 2 := by
  induction t with
  | zero => exact ⟨0, 0, by ext <;> simp, by simp, by simp⟩
  | succ t ih =>
    obtain ⟨r, i, h, hr, hi⟩ := ih
    refine ⟨r - 1 - 2 * (c ^ 2 * r) - 4 * i, i + 1 + 2 * (c ^ 2 * r) - 2 * (c ^ 2 * i), ?_, ?_, ?_⟩
    · rw [pow_succ, h]
      ext <;> simp [pow_two] <;> ring
    · push_cast; omega
    · push_cast; omega

theorem lift (c : ℤ) (hc : c % 2 = 0) (e m : ℕ) (hm : m % 2 = 1) : ∃ E r i : ℤ, E ≠ 0 ∧ r % 2 = 1 ∧ i % 2 = 1 ∧
    ((⟨1, c⟩ : R) ^ 2) ^ (2 ^ e * m) = ⟨1 + 2 * c ^ 2 * E * r, 2 * c * E * i⟩ := by
  induction e with
  | zero =>
    obtain ⟨r, i, h, hr, hi⟩ := base c m
    refine ⟨1, r, i, one_ne_zero, by omega, by omega, ?_⟩
    simp [h]
  | succ e ih =>
    obtain ⟨E, r, i, hE, hr, hi, h⟩ := ih
    obtain ⟨f, rfl⟩ : ∃ f, c = 2 * f := ⟨c / 2, by omega⟩
    refine ⟨2 * E, r + 2 * (2 * (E * f ^ 2 * r ^ 2)) - 2 * (E * i ^ 2), i * (1 + 2 * ((2 * f) ^ 2 * E * r)), by omega, by omega, ?_, ?_⟩
    · rw [Int.mul_emod, hi]
      omega
    · rw [show 2 ^ (e + 1) * m = (2 ^ e * m) * 2 by ring, pow_mul, h]
      ext <;> simp [pow_two] <;> ring

theorem final {c k : ℤ} {t : ℕ} (ht : 0 < t) (hk : k % 2 = 0) {s : ℤ} (hs : s = 1 ∨ s = -1)
    (h : (⟨1, c⟩ : R) * ((⟨1, c⟩ : R) ^ 2) ^ t = ⟨s, s * k⟩) : c = 0 := by
  obtain ⟨r0, i0, h0, -, -⟩ := base c t
  have hc : c % 2 = 0 := by
    have hi := congrArg Zsqrtd.im h
    rw [h0] at hi
    simp at hi
    have h1 : c = 2 * (s * (k / 2) - c * i0 - c * (c ^ 2 * r0)) := by
      have : k = 2 * (k / 2) := by omega
      rw [this] at hi
      linarith
    omega
  obtain ⟨e, m, hm, rfl⟩ : ∃ e m : ℕ, m % 2 = 1 ∧ t = 2 ^ e * m := by
    obtain ⟨e, m, hm, ht'⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : t ≠ 0)
    exact ⟨e, m, Nat.odd_iff.mp hm, ht'⟩
  obtain ⟨E, r, i, hE, hr, hi, hw⟩ := lift c hc e m hm
  have hre := congrArg Zsqrtd.re h
  rw [hw] at hre
  simp at hre
  by_contra hc0
  rcases hs with rfl | rfl
  · have h1 : (2 * c ^ 2 * E) * (r - 2 * i) = 0 := by linarith
    have h2 : 2 * c ^ 2 * E ≠ 0 := by positivity
    have := (mul_eq_zero.mp h1).resolve_left h2
    omega
  · obtain ⟨f, rfl⟩ : ∃ f, c = 2 * f := ⟨c / 2, by omega⟩
    have : 2 * (2 * (2 * (f ^ 2 * E * (r - 2 * i)))) = -2 := by linarith
    omega

end OMA.P_a117547_even

open OMA.P_a117547_even in
theorem OMA.solution : OMA.R_oeis_a117547_R1.H1 := by
  intro k y p hp hp2 hk h
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨w, hw⟩ := root (k := k) (y := y) hodd (by exact_mod_cast h)
  obtain ⟨t, rfl⟩ : ∃ t, p = 2 * t + 1 := ⟨p / 2, by omega⟩
  have hsplit : w * (w ^ 2) ^ t = ⟨1, (k : ℤ)⟩ := by rw [← hw, ← pow_mul, pow_succ, mul_comm]
  have ha : w.re ∣ 1 := by
    have hre := congrArg Zsqrtd.re hsplit
    rw [Zsqrtd.re_mul] at hre
    simp only at hre
    rw [← hre]
    exact dvd_add (Dvd.intro _ rfl) (Dvd.dvd.mul_left (dvd_re w t) _)
  have hs : w.re = 1 ∨ w.re = -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one ha)
  have hsq : w.re * w.re = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hfac : w = (w.re : R) * ⟨1, w.re * w.im⟩ := by
    ext
    · simp
    · simp
      rw [← mul_assoc, hsq, one_mul]
  have hc : w.re * w.im = 0 := by
    refine final (t := t) (k := k) (by omega) (by omega) hs ?_
    have hsqR : (w.re : R) * (w.re : R) = 1 := by rw [← Int.cast_mul, hsq]; simp
    have h1 : w ^ 2 = (⟨1, w.re * w.im⟩ : R) ^ 2 := by
      conv_lhs => rw [hfac]
      rw [mul_pow, pow_two (w.re : R), hsqR, one_mul]
    have h2 : (w.re : R) * (w * (w ^ 2) ^ t) = (⟨1, w.re * w.im⟩ : R) * ((⟨1, w.re * w.im⟩ : R) ^ 2) ^ t := by
      rw [h1]
      calc _ = (w.re : R) * (((w.re : R) * ⟨1, w.re * w.im⟩) * ((⟨1, w.re * w.im⟩ : R) ^ 2) ^ t) := by rw [← hfac]
        _ = ((w.re : R) * (w.re : R)) * ((⟨1, w.re * w.im⟩ : R) * ((⟨1, w.re * w.im⟩ : R) ^ 2) ^ t) := by ring
        _ = _ := by rw [hsqR, one_mul]
    rw [← h2, hsplit]
    ext <;> simp
  have him : w.im = 0 := by
    rcases hs with h | h <;> rw [h] at hc <;> omega
  have hw' : w = (w.re : R) := by ext <;> simp [him]
  have e : ((w.re : ℤ) : R) ^ (2 * t + 1) = ⟨1, (k : ℤ)⟩ := by rw [← hw']; exact hw
  rw [← Int.cast_pow] at e
  have e' := congrArg Zsqrtd.im e
  rw [Zsqrtd.im_intCast] at e'
  simp only at e'
  omega

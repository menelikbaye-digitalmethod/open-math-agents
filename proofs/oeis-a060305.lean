import OMAStatements.S_oeis_a060305
import Mathlib

/-!
OEIS A060305, assuming Wall's hypothesis `pisano (p ^ 2) ≠ pisano p` for every prime `p`.

Work in `R = ℤ[φ]` with `φ ^ 2 = 1 + φ` (the quadratic algebra over `ℤ` with coefficients `1, 1`).
There `φ ^ (k + 1) = fib k + fib (k + 1) φ`, so `k > 0` satisfies the defining congruences modulo
`m` exactly when `m ∣ φ ^ k - 1`, and `pisano m` is the least such `k` (or `0` if there is none).
Since `φ` is a unit, these `k` are the positive multiples of the least one.

If `p ^ e ∣ φ ^ k - 1` with `e ≥ 1` then `p ^ (e + 1) ∣ φ ^ (p k) - 1`: write `φ ^ k = 1 + y`
and expand `(1 + y) ^ p = 1 + p y + y ^ 2 (...)`. So the least exponent `d` for `p ^ (e + 1)` is the
one for `p ^ e` times `1` or `p`. If moreover `p ^ (e + 1)` does not divide `φ ^ k - 1` then
`p ^ (e + 2)` does not divide `φ ^ (p k) - 1` when `p` is odd or `e ≥ 2` (third order expansion,
`p ∣ choose p 2`); for `p = 2`, `e = 1` this is checked directly: the least exponent is `3` and
`φ ^ 6 - 1 = 4 + 8 φ`. Wall's hypothesis gives the start (periods modulo `p` exist and the least
one does not work modulo `p ^ 2`), and induction on `e` gives the factor `p` at every step.
-/

namespace OMA.A060305

open OMA.S_oeis_a060305

abbrev R := QuadraticAlgebra ℤ 1 1

def φ : R := ⟨0, 1⟩

lemma phi_pow (k : ℕ) : φ ^ (k + 1) = (⟨(Nat.fib k : ℤ), (Nat.fib (k + 1) : ℤ)⟩ : R) := by
  induction k with
  | zero =>
    rw [zero_add, pow_one]
    simp [φ]
  | succ k ih =>
    have e : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two (n := k)
    rw [pow_succ, ih, e]
    ext
    · simp [φ]
    · simp [φ]

lemma re_natCast_mul (m : ℕ) (z : R) : ((m : R) * z).re = (m : ℤ) * z.re := by simp

lemma im_natCast_mul (m : ℕ) (z : R) : ((m : R) * z).im = (m : ℤ) * z.im := by simp

lemma dvd_iff (m : ℕ) (z : R) : (m : R) ∣ z ↔ (m : ℤ) ∣ z.re ∧ (m : ℤ) ∣ z.im := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨⟨w.re, by simp⟩, ⟨w.im, by simp⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext <;> simp [ha, hb]

lemma per_iff (m k : ℕ) (hk : 0 < k) :
    (Nat.fib k % m = 0 ∧ Nat.fib (k + 1) % m = 1 % m) ↔ (m : R) ∣ φ ^ k - 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  have e : Nat.fib (j + 1 + 1) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two (n := j)
  rw [phi_pow, dvd_iff, e]
  have hre : ((⟨(Nat.fib j : ℤ), (Nat.fib (j + 1) : ℤ)⟩ : R) - 1).re = (Nat.fib j : ℤ) - 1 := by
    simp [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one]
  have him : ((⟨(Nat.fib j : ℤ), (Nat.fib (j + 1) : ℤ)⟩ : R) - 1).im = (Nat.fib (j + 1) : ℤ) := by
    simp [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_one]
  rw [hre, him]
  constructor
  · rintro ⟨h1, h2⟩
    have hA : (m : ℤ) ∣ (Nat.fib (j + 1) : ℤ) := by
      exact_mod_cast Nat.dvd_of_mod_eq_zero h1
    have hB : (m : ℤ) ∣ ((1 : ℕ) : ℤ) - ((Nat.fib j + Nat.fib (j + 1) : ℕ) : ℤ) :=
      (Nat.modEq_iff_dvd (n := m) (a := Nat.fib j + Nat.fib (j + 1)) (b := 1)).1 h2
    refine ⟨?_, hA⟩
    have h5 := (dvd_neg (a := (m : ℤ))).2 (dvd_add hB hA)
    have e2 : -(((1 : ℕ) : ℤ) - ((Nat.fib j + Nat.fib (j + 1) : ℕ) : ℤ) + (Nat.fib (j + 1) : ℤ)) =
        (Nat.fib j : ℤ) - 1 := by
      push_cast
      ring
    rw [e2] at h5
    exact h5
  · rintro ⟨h1, h2⟩
    refine ⟨Nat.mod_eq_zero_of_dvd (by exact_mod_cast h2), ?_⟩
    apply (Nat.modEq_iff_dvd (n := m) (a := Nat.fib j + Nat.fib (j + 1)) (b := 1)).2
    have h5 := (dvd_neg (a := (m : ℤ))).2 (dvd_add h1 h2)
    have e2 : -((Nat.fib j : ℤ) - 1 + (Nat.fib (j + 1) : ℤ)) =
        ((1 : ℕ) : ℤ) - ((Nat.fib j + Nat.fib (j + 1) : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e2] at h5
    exact h5

noncomputable def D (m : ℕ) : ℕ := sInf {k : ℕ | 0 < k ∧ (m : R) ∣ φ ^ k - 1}

lemma pisano_eq (m : ℕ) : pisano m = D m := by
  unfold pisano D
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨hk, (per_iff m k hk).1 h⟩
  · rintro ⟨hk, h⟩
    exact ⟨hk, (per_iff m k hk).2 h⟩

lemma per_mul {c : R} {a : ℕ} (ha : c ∣ φ ^ a - 1) (t : ℕ) : c ∣ φ ^ (a * t) - 1 := by
  have h := sub_dvd_pow_sub_pow (φ ^ a) 1 t
  rw [one_pow, ← pow_mul] at h
  exact dvd_trans ha h

lemma phi_unit : (φ - 1) * φ = 1 := by
  ext <;> simp [φ, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

lemma per_sub {c : R} {a b : ℕ} (ha : c ∣ φ ^ a - 1) (hab : c ∣ φ ^ (a + b) - 1) :
    c ∣ φ ^ b - 1 := by
  have hu : (φ - 1) ^ a * φ ^ a = 1 := by rw [← mul_pow, phi_unit, one_pow]
  have e : φ ^ b - 1 = (φ - 1) ^ a * ((φ ^ (a + b) - 1) - (φ ^ a - 1)) := by
    have e1 : (φ - 1) ^ a * ((φ ^ (a + b) - 1) - (φ ^ a - 1)) =
        ((φ - 1) ^ a * φ ^ a) * (φ ^ b - 1) := by ring
    rw [e1, hu, one_mul]
  rw [e]
  exact Dvd.dvd.mul_left (dvd_sub hab ha) _

lemma dvd_of_per {c : R} {d k : ℕ} (hd0 : 0 < d) (hd : c ∣ φ ^ d - 1)
    (hmin : ∀ j, 0 < j → c ∣ φ ^ j - 1 → d ≤ j) (hk : c ∣ φ ^ k - 1) : d ∣ k := by
  have h1 : c ∣ φ ^ (d * (k / d)) - 1 := per_mul hd _
  have h2 : c ∣ φ ^ (d * (k / d) + k % d) - 1 := by
    rw [Nat.div_add_mod]
    exact hk
  have h3 := per_sub h1 h2
  by_contra hnd
  have hpos : 0 < k % d := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
  have h4 := hmin _ hpos h3
  have h5 := Nat.mod_lt k hd0
  omega

lemma D_spec {m : ℕ} (h : ∃ k, 0 < k ∧ (m : R) ∣ φ ^ k - 1) :
    0 < D m ∧ (m : R) ∣ φ ^ D m - 1 :=
  Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ (m : R) ∣ φ ^ k - 1}) h

lemma D_le {m k : ℕ} (hk : 0 < k) (h : (m : R) ∣ φ ^ k - 1) : D m ≤ k :=
  Nat.sInf_le (s := {k : ℕ | 0 < k ∧ (m : R) ∣ φ ^ k - 1}) ⟨hk, h⟩

lemma D_dvd {m k : ℕ} (hne : ∃ k, 0 < k ∧ (m : R) ∣ φ ^ k - 1) (h : (m : R) ∣ φ ^ k - 1) :
    D m ∣ k :=
  dvd_of_per (D_spec hne).1 (D_spec hne).2 (fun _ hj h' => D_le hj h') h

lemma per_of_dvd {a b k : ℕ} (hab : a ∣ b) (h : (b : R) ∣ φ ^ k - 1) : (a : R) ∣ φ ^ k - 1 :=
  dvd_trans (Nat.cast_dvd_cast hab) h

lemma lift {p e k : ℕ} (he : 1 ≤ e) (h : ((p ^ e : ℕ) : R) ∣ φ ^ k - 1) :
    ((p ^ (e + 1) : ℕ) : R) ∣ φ ^ (p * k) - 1 := by
  obtain ⟨z, hz⟩ := h
  have hφ : φ ^ k = 1 + (p : R) ^ e * z := by
    have h1 : φ ^ k - 1 = (p : R) ^ e * z := by
      rw [hz]
      push_cast
      ring
    linear_combination h1
  obtain ⟨w, hw⟩ := sq_dvd_add_pow_sub_sub ((p : R) ^ e * z) 1 p
  simp only [one_pow, one_mul] at hw
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  refine ⟨z + (p : R) ^ e' * z ^ 2 * w, ?_⟩
  rw [mul_comm p k, pow_mul, hφ]
  push_cast
  linear_combination hw

lemma sum_split3 (f : ℕ → R) (q : ℕ) :
    ∑ m ∈ Finset.range (q + 3 + 1), f m =
      f 0 + f 1 + f 2 + ∑ m ∈ Finset.range (q + 1), f (m + 3) := by
  rw [Finset.sum_range_succ' f (q + 3), Finset.sum_range_succ' (fun m => f (m + 1)) (q + 2),
    Finset.sum_range_succ' (fun m => f (m + 1 + 1)) (q + 1)]
  ring

lemma cube (y : R) (p : ℕ) (hp3 : 3 ≤ p) :
    ∃ V : R, (1 + y) ^ p = 1 + (p : R) * y + ((p.choose 2 : ℕ) : R) * y ^ 2 + y ^ 3 * V := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
  refine ⟨∑ m ∈ Finset.range (q + 1), y ^ m * (((q + 3).choose (m + 3) : ℕ) : R), ?_⟩
  rw [add_comm 1 y, add_pow, sum_split3, Finset.mul_sum]
  have hs : ∑ m ∈ Finset.range (q + 1),
      y ^ (m + 3) * 1 ^ (q + 3 - (m + 3)) * (((q + 3).choose (m + 3) : ℕ) : R) =
      ∑ m ∈ Finset.range (q + 1), y ^ 3 * (y ^ m * (((q + 3).choose (m + 3) : ℕ) : R)) := by
    apply Finset.sum_congr rfl
    intro m _
    rw [one_pow, mul_one]
    ring
  rw [hs]
  simp only [pow_zero, pow_one, one_pow, mul_one, Nat.choose_zero_right,
    Nat.choose_one_right, Nat.cast_one]
  ring

lemma no_lift {p e k : ℕ} (hp : p.Prime) (he : 1 ≤ e) (hcase : p ≠ 2 ∨ 2 ≤ e)
    (h : ((p ^ e : ℕ) : R) ∣ φ ^ k - 1) (hn : ¬ ((p ^ (e + 1) : ℕ) : R) ∣ φ ^ k - 1) :
    ¬ ((p ^ (e + 1 + 1) : ℕ) : R) ∣ φ ^ (p * k) - 1 := by
  obtain ⟨z, hz⟩ := h
  have hzp : ¬ ((p : ℕ) : R) ∣ z := by
    rintro ⟨t, rfl⟩
    apply hn
    refine ⟨t, ?_⟩
    rw [hz]
    push_cast
    ring
  have hφ : φ ^ k = 1 + (p : R) ^ e * z := by
    have h1 : φ ^ k - 1 = (p : R) ^ e * z := by
      rw [hz]
      push_cast
      ring
    linear_combination h1
  have hexp : ∃ T : R, φ ^ (p * k) - 1 = (p : R) ^ (e + 1) * z + (p : R) ^ (e + 2) * T := by
    rcases hcase with hodd | he2
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      obtain ⟨V, hV⟩ := cube ((p : R) ^ e * z) p hp3
      obtain ⟨c2, hc2⟩ := hp.dvd_choose_self (by norm_num : (2 : ℕ) ≠ 0) (by omega : 2 < p)
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      refine ⟨(c2 : R) * (p : R) ^ e' * z ^ 2 + (p : R) ^ (2 * e') * z ^ 3 * V, ?_⟩
      rw [mul_comm p k, pow_mul, hφ, hV, hc2]
      push_cast
      ring
    · obtain ⟨w, hw⟩ := sq_dvd_add_pow_sub_sub ((p : R) ^ e * z) 1 p
      simp only [one_pow, one_mul] at hw
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
      refine ⟨(p : R) ^ e' * z ^ 2 * w, ?_⟩
      rw [mul_comm p k, pow_mul, hφ]
      linear_combination hw
  obtain ⟨T, hT⟩ := hexp
  intro hdiv
  apply hzp
  have h1 : ((p ^ (e + 1 + 1) : ℕ) : R) ∣ (p : R) ^ (e + 1) * z := by
    have h2 : ((p ^ (e + 1 + 1) : ℕ) : R) ∣ (p : R) ^ (e + 2) * T := ⟨T, by push_cast; ring⟩
    have h3 := dvd_sub hdiv h2
    rw [hT] at h3
    have e3 : (p : R) ^ (e + 1) * z + (p : R) ^ (e + 2) * T - (p : R) ^ (e + 2) * T =
        (p : R) ^ (e + 1) * z := by ring
    rw [e3] at h3
    exact h3
  rw [dvd_iff] at h1 ⊢
  have hre : ((p : R) ^ (e + 1) * z).re = ((p ^ (e + 1) : ℕ) : ℤ) * z.re := by
    rw [← Nat.cast_pow]
    exact re_natCast_mul _ z
  have him : ((p : R) ^ (e + 1) * z).im = ((p ^ (e + 1) : ℕ) : ℤ) * z.im := by
    rw [← Nat.cast_pow]
    exact im_natCast_mul _ z
  rw [hre, him] at h1
  have hpe : ((p ^ (e + 1) : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (pow_pos hp.pos (e + 1)).ne'
  have hsplit : ((p ^ (e + 1 + 1) : ℕ) : ℤ) = ((p ^ (e + 1) : ℕ) : ℤ) * (p : ℤ) := by
    push_cast
    ring
  rw [hsplit] at h1
  exact ⟨(mul_dvd_mul_iff_left hpe).1 h1.1, (mul_dvd_mul_iff_left hpe).1 h1.2⟩

lemma two_case (hne : ∃ k, 0 < k ∧ ((2 ^ 1 : ℕ) : R) ∣ φ ^ k - 1) :
    ¬ ((2 ^ (1 + 1 + 1) : ℕ) : R) ∣ φ ^ (2 * D (2 ^ 1)) - 1 := by
  have hd := D_spec hne
  have e3 : φ ^ 3 = (⟨1, 2⟩ : R) := by
    have h := phi_pow 2
    norm_num at h
    exact h
  have e6 : φ ^ 6 = (⟨5, 8⟩ : R) := by
    have h := phi_pow 5
    norm_num at h
    exact h
  have h3 : ((2 ^ 1 : ℕ) : R) ∣ φ ^ 3 - 1 := by
    rw [dvd_iff, e3]
    simp [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.im_one]
  have hD : D (2 ^ 1) = 1 ∨ D (2 ^ 1) = 3 := (Nat.dvd_prime Nat.prime_three).1 (D_dvd hne h3)
  rcases hD with h1 | h1
  · exfalso
    have h4 := hd.2
    rw [h1, pow_one, dvd_iff] at h4
    have h5 := h4.1
    simp [φ, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one] at h5
  · rw [h1]
    intro h
    rw [show 2 * 3 = 6 from rfl, e6, dvd_iff] at h
    have h5 := h.1
    simp [QuadraticAlgebra.re_sub, QuadraticAlgebra.re_one] at h5

lemma main_ind {p : ℕ} (hp : p.Prime) (hW : D (p ^ 2) ≠ D p) (e : ℕ) (he : 1 ≤ e) :
    (∃ k, 0 < k ∧ ((p ^ e : ℕ) : R) ∣ φ ^ k - 1) ∧ D (p ^ e) = D p * p ^ (e - 1) ∧
      ¬ ((p ^ (e + 1) : ℕ) : R) ∣ φ ^ D (p ^ e) - 1 := by
  induction e, he using Nat.le_induction with
  | base =>
    have hne1 : ∃ k, 0 < k ∧ ((p : ℕ) : R) ∣ φ ^ k - 1 := by
      by_contra hemp
      have hS1 : {k : ℕ | 0 < k ∧ ((p : ℕ) : R) ∣ φ ^ k - 1} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2 (fun k hk => hemp ⟨k, hk⟩)
      have hS2 : {k : ℕ | 0 < k ∧ ((p ^ 2 : ℕ) : R) ∣ φ ^ k - 1} = ∅ :=
        Set.eq_empty_iff_forall_notMem.2
          (fun k hk => hemp ⟨k, hk.1, per_of_dvd (dvd_pow_self p two_ne_zero) hk.2⟩)
      apply hW
      unfold D
      rw [hS1, hS2]
    rw [pow_one]
    refine ⟨hne1, by simp, ?_⟩
    intro h
    have hd1 := D_spec hne1
    have h2 : D (p ^ 2) ≤ D p := D_le hd1.1 h
    have hne2 : ∃ k, 0 < k ∧ ((p ^ 2 : ℕ) : R) ∣ φ ^ k - 1 := ⟨D p, hd1.1, h⟩
    have hd2 := D_spec hne2
    have h3 : D p ≤ D (p ^ 2) := D_le hd2.1 (per_of_dvd (dvd_pow_self p two_ne_zero) hd2.2)
    exact hW (le_antisymm h2 h3)
  | succ e he ih =>
    obtain ⟨hne, hDe, hnl⟩ := ih
    have hd := D_spec hne
    have hlift : ((p ^ (e + 1) : ℕ) : R) ∣ φ ^ (p * D (p ^ e)) - 1 := lift he hd.2
    have hne' : ∃ k, 0 < k ∧ ((p ^ (e + 1) : ℕ) : R) ∣ φ ^ k - 1 :=
      ⟨p * D (p ^ e), Nat.mul_pos hp.pos hd.1, hlift⟩
    have hd' := D_spec hne'
    have h1 : D (p ^ e) ∣ D (p ^ (e + 1)) :=
      D_dvd hne (per_of_dvd (pow_dvd_pow p (Nat.le_succ e)) hd'.2)
    have h2 : D (p ^ (e + 1)) ∣ p * D (p ^ e) := D_dvd hne' hlift
    obtain ⟨c, hc⟩ := h1
    have hcp : c ∣ p := by
      rw [hc, mul_comm p] at h2
      exact (Nat.mul_dvd_mul_iff_left hd.1).1 h2
    have hDe' : D (p ^ (e + 1)) = p * D (p ^ e) := by
      rcases (Nat.dvd_prime hp).1 hcp with rfl | rfl
      · exfalso
        rw [mul_one] at hc
        apply hnl
        rw [← hc]
        exact hd'.2
      · rw [hc, mul_comm]
    refine ⟨hne', ?_, ?_⟩
    · rw [hDe', hDe]
      obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    · rw [hDe']
      by_cases hcase : p ≠ 2 ∨ 2 ≤ e
      · exact no_lift hp he hcase hd.2 hnl
      · have hp2 : p = 2 := by
          by_contra h
          exact hcase (Or.inl h)
        have he1 : e = 1 := by
          have h2e : ¬ 2 ≤ e := fun h => hcase (Or.inr h)
          omega
        subst hp2
        subst he1
        exact two_case hne

end OMA.A060305

open OMA.S_oeis_a060305 OMA.A060305 in
theorem OMA.solution : type_of% @OMA.S_oeis_a060305.main := by
  intro hW n k hn hk
  have hp : (prime n).Prime := Nat.prime_nth_prime _
  have hW' : D (prime n ^ 2) ≠ D (prime n) := by
    rw [← pisano_eq, ← pisano_eq]
    exact hW _ hp
  obtain ⟨-, h2, -⟩ := main_ind hp hW' k hk
  show pisano (prime n ^ k) = pisano (prime n) * prime n ^ (k - 1)
  rw [pisano_eq, pisano_eq]
  exact h2

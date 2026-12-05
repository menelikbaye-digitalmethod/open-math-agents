import OMAStatements.S_oeis_a242169

-- Reduction oeis-a242169.R1 of A242169: Least prime divisor of Fr(n) which does not divide any Fr(k) with k < n, or 1 if such a primitive prime divisor of Fr(n) does not
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a242169_R1

open OMA.S_oeis_a242169

/-- Franel's recurrence for the sum of cubes of binomial coefficients.
See OEIS A000172, https://oeis.org/A000172, and the telescoping proof for A207318. -/
def H1 : Prop :=
  ∀ j : ℕ, (j + 2) ^ 2 * franel (j + 2) =
    (7 * j ^ 2 + 21 * j + 16) * franel (j + 1) + 8 * (j + 1) ^ 2 * franel j

/-- A large prime factor exists, with no restriction on where it first occurs. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → ∃ q : ℕ, q.Prime ∧ 2 * n < q ∧ q ∣ franel n

/-- If a large prime factor exists, one such factor avoids the product of
the backward continuants. The scan starts at index n with zero and at index
n - 1 with one. The remaining values use only the recurrence coefficients. -/
def H3 : Prop :=
  ∀ (n : ℕ) (c : ℕ → ℕ), 1 < n →
    c 0 = 0 → c 1 = 1 →
    (∀ d, d + 2 ≤ n → c (d + 2) =
      (7 * (n - (d + 2)) ^ 2 + 21 * (n - (d + 2)) + 16) * c (d + 1) +
        8 * (n - d) ^ 4 * c d) →
    (∃ q : ℕ, q.Prime ∧ 2 * n < q ∧ q ∣ franel n) →
    ∃ p : ℕ, p.Prime ∧ 2 * n < p ∧ p ∣ franel n ∧
      ¬ p ∣ ∏ d ∈ Finset.Ico 2 n, c d

section

private lemma cast_ne_zero {p a : ℕ} (ha : 0 < a) (hap : a < p) :
    (a : ZMod p) ≠ 0 := by
  intro hz
  exact (not_le_of_gt hap) (Nat.le_of_dvd ha ((ZMod.natCast_eq_zero_iff a p).mp hz))

private lemma eight_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) : (8 : ZMod p) ≠ 0 := by
  rw [show (8 : ZMod p) = 2 ^ 3 by ring]
  exact pow_ne_zero _ (cast_ne_zero (a := 2) (by omega) hp2)

private lemma franel_zero : franel 0 = 1 := by norm_num [franel]
private lemma franel_one : franel 1 = 2 := by norm_num [franel, Finset.sum_range_succ]

private lemma recurrence_mod (h : H1) (p j : ℕ) :
    ((j + 2 : ℕ) : ZMod p) ^ 2 * (franel (j + 2) : ZMod p) =
      ((7 * j ^ 2 + 21 * j + 16 : ℕ) : ZMod p) * (franel (j + 1) : ZMod p) +
        8 * ((j + 1 : ℕ) : ZMod p) ^ 2 * (franel j : ZMod p) := by
  have hcast := congrArg (fun x : ℕ => (x : ZMod p)) (h j)
  push_cast at hcast ⊢
  exact hcast

/-- Below a prime greater than two, two adjacent Franel values cannot both vanish. -/
private lemma prev_ne_zero (h : H1) {p j : ℕ} [Fact p.Prime]
    (hp2 : 2 < p) (hj : j + 1 < p) (hs : (franel (j + 1) : ZMod p) = 0) :
    (franel j : ZMod p) ≠ 0 := by
  induction j with
  | zero => simp [franel_zero]
  | succ j ih =>
    intro hz
    have hstep := recurrence_mod h p j
    have hn := cast_ne_zero (p := p) (a := j + 1) (by omega) (by omega)
    have hprod : 8 * ((j + 1 : ℕ) : ZMod p) ^ 2 * (franel j : ZMod p) = 0 := by
      simpa [Nat.succ_eq_add_one, add_assoc, hs, hz] using hstep.symm
    have hjz := (mul_eq_zero.mp hprod).resolve_left
      (mul_ne_zero (eight_ne_zero hp2) (pow_ne_zero _ hn))
    exact ih (by omega) hz hjz

/-- For large prime factors of the endpoint, the backward continuants
detect exactly the zero terms in the interval. -/
private lemma continuant_dvd_iff (h : H1) {n p : ℕ} (hp : p.Prime)
    (hn : 1 < n) (hpbig : 2 * n < p) (hpn : p ∣ franel n) (c : ℕ → ℕ)
    (c0 : c 0 = 0) (c1 : c 1 = 1)
    (cs : ∀ d, d + 2 ≤ n → c (d + 2) =
      (7 * (n - (d + 2)) ^ 2 + 21 * (n - (d + 2)) + 16) * c (d + 1) +
        8 * (n - d) ^ 4 * c d)
    (r : ℕ) (hr : r ≤ n) : p ∣ c r ↔ p ∣ franel (n - r) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let scale : ℕ → ZMod p :=
    Nat.rec 1 fun d s => (-8) * ((n - d : ℕ) : ZMod p) ^ 2 * s
  have scale_succ (d : ℕ) :
      scale (d + 1) = (-8) * ((n - d : ℕ) : ZMod p) ^ 2 * scale d := rfl
  have scale_ne_zero (d : ℕ) (hd : d ≤ n) : scale d ≠ 0 := by
    induction d with
    | zero => exact one_ne_zero
    | succ d ih =>
      rw [scale_succ]
      exact mul_ne_zero
        (mul_ne_zero (neg_ne_zero.mpr (eight_ne_zero (by omega)))
          (pow_ne_zero _ (cast_ne_zero (by omega) (by omega))))
        (ih (by omega))
  have hz : (franel n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpn
  have hprev : (franel (n - 1) : ZMod p) ≠ 0 :=
    prev_ne_zero h (by omega) (by omega) (by simpa [show n - 1 + 1 = n by omega] using hz)
  let base := scale 1 * (franel (n - 1) : ZMod p)
  have formula (d : ℕ) (hd : d ≤ n) :
      (c d : ZMod p) * base = scale d * (franel (n - d) : ZMod p) := by
    induction d using Nat.twoStepInduction with
    | zero => simp [c0, hz]
    | one => simp [c1, base]
    | more d ih ih1 =>
      let j := n - (d + 2)
      have hj1 : n - (d + 1) = j + 1 := by dsimp [j]; omega
      have hj2 : n - d = j + 2 := by dsimp [j]; omega
      have h0 := ih (by omega)
      have h1 := ih1 (by omega)
      rw [hj2] at h0
      rw [hj1] at h1
      have hscale1 := scale_succ d
      rw [hj2] at hscale1
      have hscale2 := scale_succ (d + 1)
      rw [hj1] at hscale2
      change (c (d + 2) : ZMod p) * base =
        scale (d + 2) * (franel j : ZMod p)
      rw [cs d hd, show n - (d + 2) = j from rfl, hj2, hscale2]
      have hrec := recurrence_mod h p j
      push_cast at hscale1 hrec ⊢
      rw [hscale1] at h1 ⊢
      linear_combination
        (7 * (j : ZMod p) ^ 2 + 21 * j + 16) * h1 +
        (8 * ((j : ZMod p) + 2) ^ 4) * h0 +
        (8 * ((j : ZMod p) + 2) ^ 2 * scale d) * hrec
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  have hformula := formula r hr
  have hb : base ≠ 0 := mul_ne_zero (scale_ne_zero 1 (by omega)) hprev
  constructor
  · intro hc
    rw [hc, zero_mul] at hformula
    exact (mul_eq_zero.mp hformula.symm).resolve_left (scale_ne_zero r hr)
  · intro hf
    rw [hf, mul_zero] at hformula
    exact (mul_eq_zero.mp hformula).resolve_right hb

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a242169.main := by
  intro hrec hlarge havoid n hn
  by_cases h1 : n = 1
  · subst n
    refine ⟨2, Nat.prime_two, by simp [franel_one], ?_⟩
    intro k hk
    have : k = 0 := by omega
    simp [this, franel_zero]
  have hn' : 1 < n := by omega
  let scan : ℕ → ℕ × ℕ :=
    Nat.rec (0, 1) fun d s =>
      (s.2, (7 * (n - (d + 2)) ^ 2 + 21 * (n - (d + 2)) + 16) * s.2 +
        8 * (n - d) ^ 4 * s.1)
  let c (d : ℕ) : ℕ := (scan d).1
  have c0 : c 0 = 0 := rfl
  have c1 : c 1 = 1 := rfl
  have cs (d : ℕ) (_ : d + 2 ≤ n) : c (d + 2) =
      (7 * (n - (d + 2)) ^ 2 + 21 * (n - (d + 2)) + 16) * c (d + 1) +
        8 * (n - d) ^ 4 * c d := rfl
  obtain ⟨p, hp, hpbig, hpdiv, hkeep⟩ := havoid n c hn' c0 c1 cs (hlarge n hn')
  refine ⟨p, hp, hpdiv, ?_⟩
  intro k hk hkd
  by_cases hzero : k = 0
  · exact hp.not_dvd_one (by simpa only [hzero, franel_zero] using hkd)
  have hcd : p ∣ c (n - k) := (continuant_dvd_iff hrec hp hn' hpbig hpdiv
    c c0 c1 cs (n - k) (by omega)).mpr (by simpa [show n - (n - k) = k by omega] using hkd)
  by_cases hadj : n - k = 1
  · exact hp.not_dvd_one (by simpa only [hadj, c1] using hcd)
  · have hmem : n - k ∈ Finset.Ico 2 n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact hkeep (hcd.trans (Finset.dvd_prod_of_mem c hmem))

end OMA.R_oeis_a242169_R1

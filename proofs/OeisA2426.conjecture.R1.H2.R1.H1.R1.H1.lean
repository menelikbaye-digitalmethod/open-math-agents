import OMAReductions.R_OeisA2426_conjecture_R1_H2_R1_H1_R1
import Mathlib

-- Step OeisA2426.conjecture.R1.H2.R1.H1.R1.H1: Pan–Sun supercongruence at prime powers
-- `a (p ^ (s + 1)) ≡ a (p ^ s) [MOD p ^ (2 * s + 2)]` for all primes `p ≥ 5` and `s ≥ 0`.

/-!
Elementary proof of the Pan–Sun prime-power supercongruence:
1. Over the Eisenstein integers `ℤ[ω]` (`ω² + ω + 1 = 0`), we factor
   `1 + X + X² = (X - ω)(X - ω²)` and extract the `X^n`-coefficient to get
     `a n = (-1)^n * ω^n * ∑_{k=0}^n C(n, k)² * ω^k`.
2. Since `p ≥ 5` is prime, `p` is odd and `3 ∤ p`, so `ω^p ∈ {ω, ω²} = {ω, conj ω}`.
   Applying Eisenstein conjugation when `p ≡ 2 (mod 3)`, in both residue classes we obtain
     `a (p^s) = (-1)^(p^(s+1)) * ω^(p^(s+1)) * ∑_{j=0}^{p^s} C(p^s, j)² * ω^(p*j)`.
3. For `p ∤ k`, `p^(s+1) ∣ C(p^(s+1), k)`, so `p^(2s+2) ∣ C(p^(s+1), k)²`.
4. For `0 ≤ j ≤ p^s`, we prove `C(p^(s+1), p*j) ≡ C(p^s, j) [MOD p^(2s+2)]` by working in
   `ZMod (p^(2s+2))` (where `(p^(s+1))² = 0`) and pairing `t` with `p*j - t` in the harmonic
   sum over `{1 ≤ t < p*j | p ∤ t}`, using `j * C(p^s, j) = p^s * C(p^s - 1, j - 1)`.
-/

namespace OeisA2426Supercongruence

open OeisA2426 Polynomial Finset

/-- The ring of Eisenstein integers `ℤ[ω]` with `ω² + ω + 1 = 0`, represented as pairs `(re, im)`
for `re + im * ω`. -/
private structure Eis where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace Eis

private lemma ext {x y : Eis} (hre : x.re = y.re) (him : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

private instance : Zero Eis := ⟨⟨0, 0⟩⟩
private instance : One Eis := ⟨⟨1, 0⟩⟩
private instance : Add Eis := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
private instance : Neg Eis := ⟨fun x => ⟨-x.re, -x.im⟩⟩
private instance : Sub Eis := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
private instance : Mul Eis :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re - x.im * y.im⟩⟩

@[simp] private lemma zero_re : (0 : Eis).re = 0 := rfl
@[simp] private lemma zero_im : (0 : Eis).im = 0 := rfl
@[simp] private lemma one_re : (1 : Eis).re = 1 := rfl
@[simp] private lemma one_im : (1 : Eis).im = 0 := rfl
@[simp] private lemma add_re (x y : Eis) : (x + y).re = x.re + y.re := rfl
@[simp] private lemma add_im (x y : Eis) : (x + y).im = x.im + y.im := rfl
@[simp] private lemma neg_re (x : Eis) : (-x).re = -x.re := rfl
@[simp] private lemma neg_im (x : Eis) : (-x).im = -x.im := rfl
@[simp] private lemma sub_re (x y : Eis) : (x - y).re = x.re - y.re := rfl
@[simp] private lemma sub_im (x y : Eis) : (x - y).im = x.im - y.im := rfl
@[simp] private lemma mul_re (x y : Eis) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] private lemma mul_im (x y : Eis) :
    (x * y).im = x.re * y.im + x.im * y.re - x.im * y.im := rfl

private instance : CommRing Eis where
  add_assoc a b c := by apply Eis.ext <;> simp <;> ring
  zero_add a := by apply Eis.ext <;> simp
  add_zero a := by apply Eis.ext <;> simp
  add_comm a b := by apply Eis.ext <;> simp <;> ring
  neg_add_cancel a := by apply Eis.ext <;> simp
  sub_eq_add_neg a b := by apply Eis.ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by apply Eis.ext <;> simp <;> ring
  one_mul a := by apply Eis.ext <;> simp
  mul_one a := by apply Eis.ext <;> simp
  left_distrib a b c := by apply Eis.ext <;> simp <;> ring
  right_distrib a b c := by apply Eis.ext <;> simp <;> ring
  zero_mul a := by apply Eis.ext <;> simp
  mul_zero a := by apply Eis.ext <;> simp
  mul_comm a b := by apply Eis.ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Canonical embedding `ℤ →+* Eis`. -/
private def ofInt : ℤ →+* Eis where
  toFun z := ⟨z, 0⟩
  map_one' := rfl
  map_mul' a b := by apply Eis.ext <;> simp
  map_zero' := rfl
  map_add' a b := by apply Eis.ext <;> simp

@[simp] private lemma ofInt_re (z : ℤ) : (ofInt z).re = z := rfl
@[simp] private lemma ofInt_im (z : ℤ) : (ofInt z).im = 0 := rfl

private lemma ofInt_natCast (n : ℕ) : ofInt (n : ℤ) = (n : Eis) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

/-- Primitive cube root of unity `ω = ⟨0, 1⟩`. -/
private def ω : Eis := ⟨0, 1⟩

private lemma ω_sq_add_ω_add_one : ω ^ 2 + ω + 1 = 0 := by
  apply Eis.ext <;> decide

private lemma ω_cube : ω ^ 3 = 1 := by
  apply Eis.ext <;> decide

private lemma ω_add_ω_sq : ω + ω ^ 2 = -1 := by
  apply Eis.ext <;> decide

/-- Eisenstein conjugation `a + b ω ↦ a + b ω² = (a - b) - b ω`. -/
private def conj : Eis →+* Eis where
  toFun x := ⟨x.re - x.im, -x.im⟩
  map_one' := by apply Eis.ext <;> simp
  map_mul' a b := by apply Eis.ext <;> simp <;> ring
  map_zero' := by apply Eis.ext <;> simp
  map_add' a b := by apply Eis.ext <;> simp <;> ring

private lemma conj_ofInt (z : ℤ) : conj (ofInt z) = ofInt z := by
  apply Eis.ext <;> simp [conj]

private lemma conj_ω : conj ω = ω ^ 2 := by
  apply Eis.ext <;> decide

private lemma dvd_int_of_ofInt_dvd {m z : ℤ} (h : ofInt m ∣ ofInt z) : m ∣ z := by
  obtain ⟨q, hq⟩ := h
  have h' : z = m * q.re - 0 * q.im := congrArg Eis.re hq
  exact ⟨q.re, by rw [h']; ring⟩

private lemma ω_pow_of_mod_three_eq_one {p : ℕ} (h : p % 3 = 1) : ω ^ p = ω := by
  have hp : p = 3 * (p / 3) + 1 := by omega
  rw [hp, pow_add, pow_mul, ω_cube, one_pow, one_mul, pow_one]

private lemma ω_pow_of_mod_three_eq_two {p : ℕ} (h : p % 3 = 2) : ω ^ p = conj ω := by
  have hp : p = 3 * (p / 3) + 2 := by omega
  rw [hp, pow_add, pow_mul, ω_cube, one_pow, one_mul, conj_ω]

end Eis

private lemma poly_factor :
    (1 + X + X ^ 2 : Eis[X]) = (X - C Eis.ω) * (X - C (Eis.ω ^ 2)) := by
  calc
    (1 + X + X ^ 2 : Eis[X])
        = X ^ 2 - C (-1 : Eis) * X + C (1 : Eis) := by
          simp only [map_neg, map_one]; ring
    _ = X ^ 2 - C (Eis.ω + Eis.ω ^ 2) * X + C (Eis.ω * Eis.ω ^ 2) := by
          rw [Eis.ω_add_ω_sq, show Eis.ω * Eis.ω ^ 2 = Eis.ω ^ 3 by ring, Eis.ω_cube]
    _ = (X - C Eis.ω) * (X - C (Eis.ω ^ 2)) := by
          simp only [map_add, map_mul]; ring

private lemma coeff_X_sub_C_pow (c : Eis) (n k : ℕ) (hk : k ≤ n) :
    ((X - C c : Eis[X]) ^ n).coeff k = (n.choose k : Eis) * (-c) ^ (n - k) := by
  rw [sub_eq_add_neg, add_pow, finsetSum_coeff]
  have hterm : ∀ m ∈ range (n + 1),
      (X ^ m * (-C c) ^ (n - m) * (n.choose m : Eis[X])).coeff k =
      if m = k then (n.choose k : Eis) * (-c) ^ (n - k) else 0 := by
    intro m _
    rw [show -C c = C (-c) by simp, ← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul,
      mul_comm (X ^ m), coeff_C_mul_X_pow]
    by_cases hmk : m = k
    · subst hmk; simp [mul_comm]
    · simp [hmk, Ne.symm hmk]
  rw [sum_congr rfl hterm, sum_ite_eq' (range (n + 1)) k, if_pos (mem_range.mpr (by omega))]

/-- Eisenstein binomial-square representation of the central trinomial coefficient `a n`. -/
private lemma ofInt_a_eq (n : ℕ) :
    Eis.ofInt (a n : ℤ) =
      (-1 : Eis) ^ n * Eis.ω ^ n * ∑ k ∈ range (n + 1), (n.choose k : Eis) ^ 2 * Eis.ω ^ k := by
  have hcen := OMA.R_OeisA2426_conjecture_R1_H2_R1_H1_R1.central n
  have hmap : ((1 + X + X ^ 2 : ℤ[X]) ^ n).map Eis.ofInt = (1 + X + X ^ 2 : Eis[X]) ^ n := by
    simp [Polynomial.map_pow, Polynomial.map_add]
  have ha : Eis.ofInt (a n : ℤ) = ((1 + X + X ^ 2 : Eis[X]) ^ n).coeff n := by
    rw [← hcen, ← coeff_map, hmap]
  rw [ha, poly_factor, mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [coeff_X_sub_C_pow Eis.ω n k hkn,
    coeff_X_sub_C_pow (Eis.ω ^ 2) n (n - k) (Nat.sub_le n k),
    Nat.choose_symm hkn, Nat.sub_sub_self hkn]
  have hpow1 : (-Eis.ω) ^ (n - k) = (-1 : Eis) ^ (n - k) * Eis.ω ^ (n - k) := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hpow2 : (-(Eis.ω ^ 2)) ^ k = (-1 : Eis) ^ k * Eis.ω ^ (2 * k) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
  rw [hpow1, hpow2]
  have h1 : (-1 : Eis) ^ (n - k) * (-1 : Eis) ^ k = (-1 : Eis) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  have h2 : Eis.ω ^ (n - k) * Eis.ω ^ (2 * k) = Eis.ω ^ n * Eis.ω ^ k := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  calc
    (n.choose k : Eis) * ((-1 : Eis) ^ (n - k) * Eis.ω ^ (n - k)) *
        ((n.choose k : Eis) * ((-1 : Eis) ^ k * Eis.ω ^ (2 * k)))
        = (n.choose k : Eis) ^ 2 * ((-1 : Eis) ^ (n - k) * (-1 : Eis) ^ k) *
          (Eis.ω ^ (n - k) * Eis.ω ^ (2 * k)) := by ring
    _ = (n.choose k : Eis) ^ 2 * (-1 : Eis) ^ n * (Eis.ω ^ n * Eis.ω ^ k) := by rw [h1, h2]
    _ = (-1 : Eis) ^ n * Eis.ω ^ n * ((n.choose k : Eis) ^ 2 * Eis.ω ^ k) := by ring

/-- For primes `p ≥ 5`, `a (p^s)` has the same `ω^p`-twisted representation whether
`p ≡ 1` or `p ≡ 2 (mod 3)`. -/
private lemma ofInt_a_pow_twisted (p s : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    Eis.ofInt (a (p ^ s) : ℤ) =
      (-1 : Eis) ^ (p ^ (s + 1)) * Eis.ω ^ (p ^ (s + 1)) *
        ∑ j ∈ range (p ^ s + 1), ((p ^ s).choose j : Eis) ^ 2 * Eis.ω ^ (p * j) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hsign : (-1 : Eis) ^ (p ^ (s + 1)) = (-1 : Eis) ^ (p ^ s) := by
    rw [(hodd.pow).neg_one_pow, (hodd.pow).neg_one_pow]
  have hnd3 : ¬ 3 ∣ p := fun h => (hp.eq_one_or_self_of_dvd 3 h).elim (by omega) (by omega)
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hωpow : Eis.ω ^ (p ^ (s + 1)) = (Eis.ω ^ p) ^ (p ^ s) := by
    rw [pow_succ', pow_mul]
  rcases hmod with h1 | h2
  · have hωp : Eis.ω ^ p = Eis.ω := Eis.ω_pow_of_mod_three_eq_one h1
    rw [ofInt_a_eq, hsign, hωpow, hωp]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [pow_mul, hωp]
  · have hωp : Eis.ω ^ p = Eis.conj Eis.ω := Eis.ω_pow_of_mod_three_eq_two h2
    have hconj := congrArg Eis.conj (ofInt_a_eq (p ^ s))
    rw [Eis.conj_ofInt] at hconj
    rw [hconj, hsign, hωpow, hωp]
    simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [pow_mul, hωp]

/-- First-order expansion of `∏ (f t - M)` when `M * M = 0`. -/
private lemma prod_sub_of_sq_eq_zero {R : Type*} [CommRing R] {α : Type*} [DecidableEq α]
    (T : Finset α) (f : α → R) (M : R) (hM : M * M = 0) :
    ∏ t ∈ T, (f t - M) = (∏ t ∈ T, f t) - M * ∑ t ∈ T, ∏ u ∈ T.erase t, f u := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, ih, prod_insert ha, sum_insert ha, erase_insert ha]
    have hsum : ∑ x ∈ s, ∏ u ∈ (insert a s).erase x, f u =
        f a * ∑ x ∈ s, ∏ u ∈ s.erase x, f u := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      have hax : a ≠ x := fun h => ha (h ▸ hx)
      rw [erase_insert_of_ne hax, prod_insert (fun h => ha (mem_of_mem_erase h))]
    rw [hsum]
    set P := ∏ t ∈ s, f t
    set Q := ∑ t ∈ s, ∏ u ∈ s.erase t, f u
    calc
      (f a - M) * (P - M * Q)
          = f a * P - M * (P + f a * Q) + (M * M) * Q := by ring
      _ = f a * P - M * (P + f a * Q) := by rw [hM]; ring

/-- Exact `ℕ` identity relating `C(p*n, p*j)` and `C(n, j)` via non-multiples of `p`. -/
private lemma choose_mul_prod_not_dvd (p n j : ℕ) (hp : 0 < p) (hj : j ≤ n) :
    (p * n).choose (p * j) * ∏ t ∈ (Ico 1 (p * j)).filter (fun t => ¬ p ∣ t), t =
      n.choose j * ∏ t ∈ (Ico 1 (p * j)).filter (fun t => ¬ p ∣ t), (p * n - t) := by
  set S := (Ico 1 (p * j)).filter (fun t => ¬ p ∣ t) with hS
  -- 1. Split `(p * n).descFactorial (p * j) = ∏ u ∈ range (p * j), (p * n - u)` by `p ∣ u`.
  have hdesc_eq : (p * n).descFactorial (p * j) = ∏ u ∈ range (p * j), (p * n - u) :=
    Nat.descFactorial_eq_prod_range (p * n) (p * j)
  have hdesc_n : n.descFactorial j = ∏ r ∈ range j, (n - r) :=
    Nat.descFactorial_eq_prod_range n j
  have hdesc_split :
      (p * n).descFactorial (p * j) = p ^ j * n.descFactorial j * ∏ t ∈ S, (p * n - t) := by
    rw [hdesc_eq, ← prod_filter_mul_prod_filter_not (range (p * j)) (fun u => p ∣ u)]
    have hdiv : ∏ u ∈ (range (p * j)).filter (fun u => p ∣ u), (p * n - u) =
        p ^ j * n.descFactorial j := by
      rw [hdesc_n, show p ^ j = ∏ _r ∈ range j, p by simp, ← prod_mul_distrib]
      refine prod_bij (fun u _ => u / p) ?_ ?_ ?_ ?_
      · intro u hu
        rw [mem_filter, mem_range] at hu
        rw [mem_range]
        exact Nat.div_lt_of_lt_mul hu.1
      · intro u₁ hu₁ u₂ hu₂ h
        rw [mem_filter] at hu₁ hu₂
        have e1 := Nat.mul_div_cancel' hu₁.2
        have e2 := Nat.mul_div_cancel' hu₂.2
        have h' : u₁ / p = u₂ / p := h
        rw [← e1, ← e2, h']
      · intro r hr
        rw [mem_range] at hr
        refine ⟨p * r, ?_, Nat.mul_div_cancel_left r hp⟩
        rw [mem_filter, mem_range]
        exact ⟨Nat.mul_lt_mul_of_pos_left hr hp, dvd_mul_right p r⟩
      · intro u hu
        rw [mem_filter] at hu
        obtain ⟨r, rfl⟩ := hu.2
        rw [Nat.mul_div_cancel_left r hp, Nat.mul_sub]
    have hndiv : (range (p * j)).filter (fun u => ¬ p ∣ u) = S := by
      ext u
      simp only [hS, mem_filter, mem_range, mem_Ico]
      constructor
      · rintro ⟨hu, hnd⟩
        refine ⟨⟨?_, hu⟩, hnd⟩
        by_contra h0
        have hu0 : u = 0 := by omega
        exact hnd (hu0 ▸ dvd_zero p)
      · rintro ⟨⟨_, hu⟩, hnd⟩
        exact ⟨hu, hnd⟩
    rw [hdiv, hndiv]
  -- 2. Split `(p * j)! = ∏ u ∈ Icc 1 (p * j), u` by `p ∣ u`.
  have hfac_split : (p * j).factorial = p ^ j * j.factorial * ∏ t ∈ S, t := by
    have hIcc : ∀ m : ℕ, Icc 1 m = Ico 1 (m + 1) := by
      intro m; ext x; simp only [mem_Icc, mem_Ico]; omega
    have hfac_pj : (p * j).factorial = ∏ u ∈ Icc 1 (p * j), u := by
      rw [hIcc, Finset.prod_Ico_id_eq_factorial]
    have hfac_j : j.factorial = ∏ r ∈ Icc 1 j, r := by
      rw [hIcc, Finset.prod_Ico_id_eq_factorial]
    rw [hfac_pj, ← prod_filter_mul_prod_filter_not (Icc 1 (p * j)) (fun u => p ∣ u)]
    have hdiv : ∏ u ∈ (Icc 1 (p * j)).filter (fun u => p ∣ u), u = p ^ j * j.factorial := by
      rw [hfac_j, show p ^ j = ∏ _r ∈ Icc 1 j, p by simp, ← prod_mul_distrib]
      refine prod_bij (fun u _ => u / p) ?_ ?_ ?_ ?_
      · intro u hu
        rw [mem_filter, mem_Icc] at hu
        rw [mem_Icc]
        obtain ⟨r, rfl⟩ := hu.2
        rw [Nat.mul_div_cancel_left r hp]
        constructor
        · by_contra h0
          have hr : r = 0 := by omega
          simp [hr] at hu
        · exact Nat.le_of_mul_le_mul_left hu.1.2 hp
      · intro u₁ hu₁ u₂ hu₂ h
        rw [mem_filter] at hu₁ hu₂
        have e1 := Nat.mul_div_cancel' hu₁.2
        have e2 := Nat.mul_div_cancel' hu₂.2
        have h' : u₁ / p = u₂ / p := h
        rw [← e1, ← e2, h']
      · intro r hr
        rw [mem_Icc] at hr
        refine ⟨p * r, ?_, Nat.mul_div_cancel_left r hp⟩
        rw [mem_filter, mem_Icc]
        exact ⟨⟨by nlinarith, Nat.mul_le_mul_left p hr.2⟩, dvd_mul_right p r⟩
      · intro u hu
        rw [mem_filter] at hu
        exact (Nat.mul_div_cancel' hu.2).symm
    have hndiv : (Icc 1 (p * j)).filter (fun u => ¬ p ∣ u) = S := by
      ext u
      simp only [hS, mem_filter, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨⟨h1, h2⟩, hnd⟩
        refine ⟨⟨h1, ?_⟩, hnd⟩
        by_contra hge
        have : u = p * j := by omega
        exact hnd (this ▸ dvd_mul_right p j)
      · rintro ⟨⟨h1, h2⟩, hnd⟩
        exact ⟨⟨h1, Nat.le_of_lt h2⟩, hnd⟩
    rw [hdiv, hndiv]
  -- 3. Combine with `k! * N.choose k = N.descFactorial k` and cancel `p^j * j!`.
  have h1 : (p * j).factorial * (p * n).choose (p * j) = (p * n).descFactorial (p * j) :=
    (Nat.descFactorial_eq_factorial_mul_choose (p * n) (p * j)).symm
  have h2 : j.factorial * n.choose j = n.descFactorial j :=
    (Nat.descFactorial_eq_factorial_mul_choose n j).symm
  rw [hfac_split, hdesc_split, ← h2] at h1
  have hpos : 0 < p ^ j * j.factorial := Nat.mul_pos (pow_pos hp j) (Nat.factorial_pos j)
  have h3 : (p ^ j * j.factorial) * ((p * n).choose (p * j) * ∏ t ∈ S, t) =
      (p ^ j * j.factorial) * (n.choose j * ∏ t ∈ S, (p * n - t)) := by
    calc
      (p ^ j * j.factorial) * ((p * n).choose (p * j) * ∏ t ∈ S, t)
          = (p ^ j * j.factorial * ∏ t ∈ S, t) * (p * n).choose (p * j) := by ring
      _ = p ^ j * (j.factorial * n.choose j) * ∏ t ∈ S, (p * n - t) := h1
      _ = (p ^ j * j.factorial) * (n.choose j * ∏ t ∈ S, (p * n - t)) := by ring
  exact Nat.mul_left_cancel hpos h3

/-- Cardinality of `{1 ≤ t < p*j | p ∤ t}` is `j * (p - 1)`, hence even for odd `p`. -/
private lemma even_card_not_dvd (p j : ℕ) (hp : Odd p) :
    Even ((Ico 1 (p * j)).filter (fun t => ¬ p ∣ t)).card := by
  have hp_pos : 0 < p := by obtain ⟨k, rfl⟩ := hp; omega
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have htotal : (Ico 1 (p * j)).card = p * j - 1 := by simp
  have hpart := Finset.card_filter_add_card_filter_not (s := Ico 1 (p * j)) (fun t => p ∣ t)
  have hmult : ((Ico 1 (p * j)).filter (fun t => p ∣ t)).card = j - 1 := by
    have heq : (Ico 1 (p * j)).filter (fun t => p ∣ t) = (Ico 1 j).image (fun r => p * r) := by
      ext u
      simp only [mem_filter, mem_Ico, mem_image]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨r, rfl⟩⟩
        refine ⟨r, ⟨?_, ?_⟩, rfl⟩
        · by_contra h0
          have hr : r = 0 := by omega
          simp [hr] at h1
        · exact Nat.lt_of_mul_lt_mul_left h2
      · rintro ⟨r, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨by nlinarith, Nat.mul_lt_mul_of_pos_left h2 hp_pos⟩, dvd_mul_right p r⟩
    rw [heq, card_image_of_injective _ (mul_right_injective₀ (by omega : p ≠ 0))]
    simp
  have hcard : ((Ico 1 (p * j)).filter (fun t => ¬ p ∣ t)).card = j * (p - 1) := by
    have hge : 1 ≤ p * j := by nlinarith
    have h1 : j - 1 + ((Ico 1 (p * j)).filter (fun t => ¬ p ∣ t)).card = p * j - 1 := by
      simpa [hmult, htotal] using hpart
    zify [hge, hj, hp_pos] at h1 ⊢
    linarith
  rw [hcard]
  obtain ⟨k, rfl⟩ := hp
  exact ⟨j * k, by rw [Nat.add_sub_cancel]; ring⟩

/-- Key binomial supercongruence: for odd prime `p`, `C(p^(s+1), p*j) ≡ C(p^s, j) [MOD p^(2s+2)]`. -/
private lemma choose_super (p s j : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hj : j ≤ p ^ s) :
    (p ^ (s + 1)).choose (p * j) ≡ (p ^ s).choose j [MOD p ^ (2 * s + 2)] := by
  by_cases hj0 : j = 0
  · subst hj0; simp [Nat.ModEq]
  by_cases hjn : j = p ^ s
  · subst hjn; rw [← pow_succ']; simp [Nat.ModEq]
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
  have hjlt : j < p ^ s := Nat.lt_of_le_of_ne hj hjn
  set n := p ^ s with hn
  set M := p * n with hM_def
  set m := p ^ (2 * s + 2) with hm_def
  have hM_eq : M = p ^ (s + 1) := by rw [hM_def, hn, pow_succ']
  have hM_sq : M * M = m := by
    rw [hM_eq, hm_def, ← pow_add]
    congr 1; omega
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  set S := (Ico 1 (p * j)).filter (fun t => ¬ p ∣ t) with hS
  -- Work in `ZMod m`.
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [← hM_eq]
  have hid := congrArg (Nat.cast (R := ZMod m)) (choose_mul_prod_not_dvd p n j hp.pos hj)
  push_cast at hid
  -- Rewrite `∏ t ∈ S, ((M - t : ℕ) : ZMod m)` as `∏ t ∈ S, ((t : ZMod m) - (M : ZMod m))`.
  have hprod_neg :
      ∏ t ∈ S, ((M - t : ℕ) : ZMod m) = ∏ t ∈ S, ((t : ZMod m) - (M : ZMod m)) := by
    have hstep : ∀ t ∈ S, ((M - t : ℕ) : ZMod m) = (-1 : ZMod m) * ((t : ZMod m) - (M : ZMod m)) := by
      intro t ht
      rw [hS, mem_filter, mem_Ico] at ht
      have htle : t ≤ M := by
        calc t ≤ p * j := Nat.le_of_lt ht.1.2
          _ ≤ p * n := Nat.mul_le_mul_left p hj
      rw [Nat.cast_sub htle]
      ring
    rw [prod_congr rfl hstep, prod_mul_distrib, prod_const,
      (even_card_not_dvd p j hodd).neg_one_pow, one_mul]
  rw [hprod_neg] at hid
  have hM0 : (M : ZMod m) * (M : ZMod m) = 0 := by
    rw [← Nat.cast_mul, hM_sq, ZMod.natCast_self]
  rw [prod_sub_of_sq_eq_zero S (fun t => (t : ZMod m)) (M : ZMod m) hM0] at hid
  -- Units and inverses in `ZMod m` for elements of `S`.
  have hunit_of_ndvd : ∀ t : ℕ, ¬ p ∣ t → IsUnit (t : ZMod m) := by
    intro t hnd
    have hcop : Nat.Coprime t m := by
      rw [hm_def]
      exact ((hp.coprime_iff_not_dvd.mpr hnd).symm).pow_right _
    exact (ZMod.isUnit_iff_coprime t m).mpr hcop
  have hunit_S : ∀ t ∈ S, IsUnit (t : ZMod m) := fun t ht =>
    hunit_of_ndvd t (mem_filter.mp ht).2
  set D : ZMod m := ∏ t ∈ S, (t : ZMod m) with hD_def
  have hD_unit : IsUnit D := by
    have hcop : Nat.Coprime (∏ t ∈ S, t) m := Nat.Coprime.prod_left (fun t ht => by
      rw [hm_def]
      exact ((hp.coprime_iff_not_dvd.mpr (mem_filter.mp ht).2).symm).pow_right _)
    have hu := (ZMod.isUnit_iff_coprime _ m).mpr hcop
    rw [hD_def]
    push_cast at hu
    exact hu
  let inv : ℕ → ZMod m := fun t => (t : ZMod m)⁻¹
  have hmul_inv : ∀ t ∈ S, (t : ZMod m) * inv t = 1 := by
    intro t ht
    exact ZMod.mul_inv_of_unit _ (hunit_S t ht)
  have herase : ∀ t ∈ S, ∏ u ∈ S.erase t, (u : ZMod m) = D * inv t := by
    intro t ht
    have hmul : (t : ZMod m) * ∏ u ∈ S.erase t, (u : ZMod m) = D :=
      Finset.mul_prod_erase S (fun u => (u : ZMod m)) ht
    calc
      ∏ u ∈ S.erase t, (u : ZMod m)
          = 1 * ∏ u ∈ S.erase t, (u : ZMod m) := (one_mul _).symm
      _ = (inv t * (t : ZMod m)) * ∏ u ∈ S.erase t, (u : ZMod m) := by
          rw [mul_comm (inv t), hmul_inv t ht]
      _ = inv t * ((t : ZMod m) * ∏ u ∈ S.erase t, (u : ZMod m)) := by ring
      _ = D * inv t := by rw [hmul, mul_comm]
  have hsum_erase :
      ∑ t ∈ S, ∏ u ∈ S.erase t, (u : ZMod m) = D * ∑ t ∈ S, inv t := by
    rw [mul_sum]
    exact sum_congr rfl herase
  rw [hsum_erase] at hid
  -- Cancel unit `D`.
  have hcancel :
      (M.choose (p * j) : ZMod m) =
        (n.choose j : ZMod m) - (n.choose j : ZMod m) * (M : ZMod m) * ∑ t ∈ S, inv t := by
    apply hD_unit.mul_left_cancel
    calc
      D * (M.choose (p * j) : ZMod m)
          = (M.choose (p * j) : ZMod m) * D := mul_comm _ _
      _ = (n.choose j : ZMod m) * (D - (M : ZMod m) * (D * ∑ t ∈ S, inv t)) := hid
      _ = D * ((n.choose j : ZMod m) -
            (n.choose j : ZMod m) * (M : ZMod m) * ∑ t ∈ S, inv t) := by ring
  -- Pair `t` with `p * j - t` on `S`.
  have hmem_pair : ∀ t ∈ S, p * j - t ∈ S := by
    intro t ht
    rw [hS, mem_filter, mem_Ico] at ht ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro hdvd
    have : p ∣ t := by
      have hsub := Nat.dvd_sub (dvd_mul_right p j) hdvd
      rwa [Nat.sub_sub_self (Nat.le_of_lt ht.1.2)] at hsub
    exact ht.2 this
  have hsum_sym : ∑ t ∈ S, inv (p * j - t) = ∑ t ∈ S, inv t := by
    refine Finset.sum_bij (fun t _ => p * j - t) hmem_pair ?_ ?_ ?_
    · intro a ha b hb hab
      rw [hS, mem_filter, mem_Ico] at ha hb
      omega
    · intro b hb
      refine ⟨p * j - b, hmem_pair b hb, ?_⟩
      rw [hS, mem_filter, mem_Ico] at hb
      omega
    · intro _ _; rfl
  have htwo_sum :
      (2 : ZMod m) * ∑ t ∈ S, inv t =
        (p * j : ZMod m) * ∑ t ∈ S, inv t * inv (p * j - t) := by
    calc
      (2 : ZMod m) * ∑ t ∈ S, inv t
          = (∑ t ∈ S, inv t) + (∑ t ∈ S, inv (p * j - t)) := by rw [two_mul, hsum_sym]
      _ = ∑ t ∈ S, (inv t + inv (p * j - t)) := (sum_add_distrib).symm
      _ = ∑ t ∈ S, (p * j : ZMod m) * (inv t * inv (p * j - t)) := by
          apply sum_congr rfl
          intro t ht
          have ht' := hmem_pair t ht
          have htle : t ≤ p * j := Nat.le_of_lt (mem_Ico.mp (mem_filter.mp ht).1).2
          have hu1 := hunit_S t ht
          have hu2 := hunit_S (p * j - t) ht'
          apply (hu1.mul hu2).mul_left_cancel
          have h1 := hmul_inv t ht
          have h2 := hmul_inv (p * j - t) ht'
          calc
            ((t : ZMod m) * ((p * j - t : ℕ) : ZMod m)) * (inv t + inv (p * j - t))
                = ((t : ZMod m) * inv t) * ((p * j - t : ℕ) : ZMod m) +
                  (((p * j - t : ℕ) : ZMod m) * inv (p * j - t)) * (t : ZMod m) := by ring
            _ = ((p * j - t : ℕ) : ZMod m) + (t : ZMod m) := by rw [h1, h2]; ring
            _ = (((p * j - t + t : ℕ) : ZMod m)) := by push_cast; rfl
            _ = ((p * j : ℕ) : ZMod m) := by rw [Nat.sub_add_cancel htle]
            _ = (p * j : ZMod m) := by push_cast; rfl
            _ = (p * j : ZMod m) * (((t : ZMod m) * inv t) *
                  (((p * j - t : ℕ) : ZMod m) * inv (p * j - t))) := by rw [h1, h2]; ring
            _ = ((t : ZMod m) * ((p * j - t : ℕ) : ZMod m)) *
                  ((p * j : ZMod m) * (inv t * inv (p * j - t))) := by ring
      _ = (p * j : ZMod m) * ∑ t ∈ S, inv t * inv (p * j - t) := (mul_sum ..).symm
  -- Use `j * C(n, j) = n * C(n - 1, j - 1)` to show `2 * (LHS - RHS) = 0`.
  have hchoose_j : n.choose j * j = n * (n - 1).choose (j - 1) := by
    have hn1 : 1 ≤ n := by omega
    have h := Nat.add_one_mul_choose_eq (n - 1) (j - 1)
    rw [Nat.sub_add_cancel hn1, Nat.sub_add_cancel hj1] at h
    linarith
  have hzero_coeff :
      (n.choose j : ZMod m) * (M : ZMod m) * (p * j : ZMod m) = 0 := by
    have hnat : n.choose j * M * (p * j) = (n - 1).choose (j - 1) * m := by
      calc
        n.choose j * M * (p * j)
            = (n.choose j * j) * (M * p) := by ring
        _ = (n * (n - 1).choose (j - 1)) * (M * p) := by rw [hchoose_j]
        _ = (n - 1).choose (j - 1) * ((p * n) * M) := by ring
        _ = (n - 1).choose (j - 1) * (M * M) := by rw [← hM_def]
        _ = (n - 1).choose (j - 1) * m := by rw [hM_sq]
    have hcast : ((n.choose j * M * (p * j) : ℕ) : ZMod m) = 0 := by
      rw [hnat, Nat.cast_mul, ZMod.natCast_self, mul_zero]
    simpa [Nat.cast_mul] using hcast
  have htwo_eq : (2 : ZMod m) * (M.choose (p * j) : ZMod m) = (2 : ZMod m) * (n.choose j : ZMod m) := by
    calc
      (2 : ZMod m) * (M.choose (p * j) : ZMod m)
          = (2 : ZMod m) * (n.choose j : ZMod m) -
            (n.choose j : ZMod m) * (M : ZMod m) * ((2 : ZMod m) * ∑ t ∈ S, inv t) := by
              rw [hcancel]; ring
      _ = (2 : ZMod m) * (n.choose j : ZMod m) -
            ((n.choose j : ZMod m) * (M : ZMod m) * (p * j : ZMod m)) *
              ∑ t ∈ S, inv t * inv (p * j - t) := by
              rw [htwo_sum]; ring
      _ = (2 : ZMod m) * (n.choose j : ZMod m) := by rw [hzero_coeff]; ring
  have h2unit : IsUnit (2 : ZMod m) := hunit_of_ndvd 2 (by
    intro hdvd
    have := Nat.le_of_dvd (by decide) hdvd
    omega)
  exact h2unit.mul_left_cancel htwo_eq

/-- For `p ∤ k`, `p^(s+1) ∣ C(p^(s+1), k)`. -/
private lemma pow_dvd_choose_of_not_dvd (p s k : ℕ) (hp : p.Prime) (hk : k ≤ p ^ (s + 1))
    (hnd : ¬ p ∣ k) : p ^ (s + 1) ∣ (p ^ (s + 1)).choose k := by
  have hk0 : 1 ≤ k := by
    by_contra h0
    have : k = 0 := by omega
    exact hnd (this ▸ dvd_zero p)
  have hps : 1 ≤ p ^ (s + 1) := Nat.one_le_pow _ _ hp.pos
  have hmul : p ^ (s + 1) ∣ (p ^ (s + 1)).choose k * k := by
    have h := Nat.add_one_mul_choose_eq (p ^ (s + 1) - 1) (k - 1)
    rw [Nat.sub_add_cancel hps, Nat.sub_add_cancel hk0] at h
    exact ⟨(p ^ (s + 1) - 1).choose (k - 1), by linarith⟩
  have hcop : Nat.Coprime (p ^ (s + 1)) k :=
    (hp.coprime_iff_not_dvd.mpr hnd).pow_left _
  exact hcop.dvd_of_dvd_mul_right hmul

theorem main_proof : OMA.R_OeisA2426_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro p s hp h5
  set m := p ^ (2 * s + 2) with hm_def
  -- Show `m ∣ (a (p^(s+1)) : ℤ) - (a (p^s) : ℤ)` via `Eis.ofInt`.
  have hdvd_eis :
      Eis.ofInt (m : ℤ) ∣ Eis.ofInt (a (p ^ (s + 1)) : ℤ) - Eis.ofInt (a (p ^ s) : ℤ) := by
    rw [ofInt_a_eq (p ^ (s + 1)), ofInt_a_pow_twisted p s hp h5, ← mul_sub]
    apply dvd_mul_of_dvd_right
    -- Split the sum over `range (p^(s+1) + 1)` by `p ∣ k`.
    rw [← sum_filter_add_sum_filter_not (range (p ^ (s + 1) + 1)) (fun k => p ∣ k)]
    have hdiv_sum :
        ∑ k ∈ (range (p ^ (s + 1) + 1)).filter (fun k => p ∣ k),
            ((p ^ (s + 1)).choose k : Eis) ^ 2 * Eis.ω ^ k =
          ∑ j ∈ range (p ^ s + 1),
            ((p ^ (s + 1)).choose (p * j) : Eis) ^ 2 * Eis.ω ^ (p * j) := by
      refine sum_bij (fun k _ => k / p) ?_ ?_ ?_ ?_
      · intro k hk
        rw [mem_filter, mem_range] at hk
        rw [mem_range]
        obtain ⟨j, rfl⟩ := hk.2
        rw [Nat.mul_div_cancel_left j hp.pos]
        have hle : p * j ≤ p * p ^ s := by rw [← pow_succ']; omega
        have := Nat.le_of_mul_le_mul_left hle hp.pos
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        rw [mem_filter] at hk₁ hk₂
        have e1 := Nat.mul_div_cancel' hk₁.2
        have e2 := Nat.mul_div_cancel' hk₂.2
        have h' : k₁ / p = k₂ / p := h
        rw [← e1, ← e2, h']
      · intro j hj
        rw [mem_range] at hj
        refine ⟨p * j, ?_, Nat.mul_div_cancel_left j hp.pos⟩
        rw [mem_filter, mem_range]
        have hle : p * j ≤ p ^ (s + 1) := by
          rw [pow_succ']
          exact Nat.mul_le_mul_left p (by omega)
        exact ⟨by omega, dvd_mul_right p j⟩
      · intro k hk
        rw [mem_filter] at hk
        have hk' : p * (k / p) = k := Nat.mul_div_cancel' hk.2
        rw [hk']
    rw [hdiv_sum, add_sub_right_comm, ← sum_sub_distrib]
    apply dvd_add
    · -- `p ∣ k` terms: `C(p^(s+1), p*j)² - C(p^s, j)²` is divisible by `m`.
      apply Finset.dvd_sum
      intro j hj
      rw [← sub_mul]
      apply dvd_mul_of_dvd_left
      have hjle : j ≤ p ^ s := Nat.le_of_lt_succ (mem_range.mp hj)
      have hcong := choose_super p s j hp h5 hjle
      have hdvd_int : (m : ℤ) ∣ (((p ^ (s + 1)).choose (p * j) : ℤ) - ((p ^ s).choose j : ℤ)) :=
        Nat.modEq_iff_dvd.mp hcong.symm
      obtain ⟨q, hq⟩ := hdvd_int
      have hdiff : ((p ^ (s + 1)).choose (p * j) : Eis) - ((p ^ s).choose j : Eis) =
          Eis.ofInt (m : ℤ) * Eis.ofInt q := by
        rw [← map_mul, ← hq, map_sub, Eis.ofInt_natCast, Eis.ofInt_natCast]
      refine ⟨Eis.ofInt q * (((p ^ (s + 1)).choose (p * j) : Eis) + ((p ^ s).choose j : Eis)), ?_⟩
      calc
        ((p ^ (s + 1)).choose (p * j) : Eis) ^ 2 - ((p ^ s).choose j : Eis) ^ 2
            = (((p ^ (s + 1)).choose (p * j) : Eis) - ((p ^ s).choose j : Eis)) *
              (((p ^ (s + 1)).choose (p * j) : Eis) + ((p ^ s).choose j : Eis)) := by ring
        _ = (Eis.ofInt (m : ℤ) * Eis.ofInt q) *
              (((p ^ (s + 1)).choose (p * j) : Eis) + ((p ^ s).choose j : Eis)) := by rw [hdiff]
        _ = Eis.ofInt (m : ℤ) *
              (Eis.ofInt q * (((p ^ (s + 1)).choose (p * j) : Eis) + ((p ^ s).choose j : Eis))) := by
              ring
    · -- `p ∤ k` terms: `p^(s+1) ∣ C(p^(s+1), k)`, so `m = (p^(s+1))² ∣ C(p^(s+1), k)²`.
      apply Finset.dvd_sum
      intro k hk
      rw [mem_filter, mem_range] at hk
      apply dvd_mul_of_dvd_left
      have h1 := pow_dvd_choose_of_not_dvd p s k hp (by omega) hk.2
      obtain ⟨q, hq⟩ := h1
      have hm_eq : m = p ^ (s + 1) * p ^ (s + 1) := by
        rw [hm_def, ← pow_add]; congr 1; omega
      refine ⟨(q : Eis) ^ 2, ?_⟩
      rw [Eis.ofInt_natCast, hq, hm_eq]
      push_cast
      ring
  rw [← map_sub] at hdvd_eis
  have hdvd_z : (m : ℤ) ∣ (a (p ^ (s + 1)) : ℤ) - (a (p ^ s) : ℤ) :=
    Eis.dvd_int_of_ofInt_dvd hdvd_eis
  exact (Nat.modEq_iff_dvd.mpr hdvd_z).symm

end OeisA2426Supercongruence

theorem OMA.solution : OMA.R_OeisA2426_conjecture_R1_H2_R1_H1_R1.H1 :=
  OeisA2426Supercongruence.main_proof

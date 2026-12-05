import OMAReductions.R_OeisA253187_conjecture_1_R2
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Nat.ModEq

/-!
# Proof of H2 for OeisA253187.conjecture_1.R2

Proves that for every exceptional squarefree d in {7, 31, 103, 439, 871, 1615, 1879, 1951}
and every prime p >= 5, there exist natural numbers a, b, c with a % 6 = 5, b % 6 = 1, and
2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d * p ^ 2.
-/

-- Step H2 of reduction OeisA253187.conjecture_1.R2 (reductions/OeisA253187.conjecture_1.R2.lean)
-- Credit: @julianibarz

namespace OMA.R_OeisA253187_conjecture_1_R2_H2


def uConj (w x y z u0 v0 c0 : ℤ) : ℤ :=
  3 * (w * z + x * y) * c0 + (w ^ 2 - x ^ 2 + 3 * y ^ 2 - 3 * z ^ 2) * u0 +
    (-2 * w * x + 6 * y * z) * v0

def vConj (w x y z u0 v0 c0 : ℤ) : ℤ :=
  3 * (-w * y + x * z) * c0 + (2 * w * x + 6 * y * z) * u0 +
    (w ^ 2 - x ^ 2 - 3 * y ^ 2 + 3 * z ^ 2) * v0

def cConj (w x y z u0 v0 c0 : ℤ) : ℤ :=
  (w ^ 2 + x ^ 2 - 3 * y ^ 2 - 3 * z ^ 2) * c0 + 4 * (-w * z + x * y) * u0 +
    4 * (w * y + x * z) * v0

def FQuart (w x y z : ℤ) : ℤ :=
  (w ^ 2 - x ^ 2) ^ 2 - 4 * w ^ 2 * x ^ 2 + 9 * (z ^ 2 - y ^ 2) ^ 2 - 36 * y ^ 2 * z ^ 2

lemma conj_norm (w x y z u0 v0 c0 : ℤ) :
    4 * (uConj w x y z u0 v0 c0) ^ 2 + 4 * (vConj w x y z u0 v0 c0) ^ 2 +
      3 * (cConj w x y z u0 v0 c0) ^ 2 =
      (w ^ 2 + x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2) ^ 2 * (4 * u0 ^ 2 + 4 * v0 ^ 2 + 3 * c0 ^ 2) := by
  unfold uConj vConj cConj
  ring

lemma sum16_diff_sq (w x y z u0 v0 c0 : ℤ) :
    ((vConj w x y z u0 v0 c0) ^ 2 - (uConj w x y z u0 v0 c0) ^ 2) +
    ((vConj w x (-y) z u0 v0 c0) ^ 2 - (uConj w x (-y) z u0 v0 c0) ^ 2) +
    ((vConj w (-x) y z u0 v0 c0) ^ 2 - (uConj w (-x) y z u0 v0 c0) ^ 2) +
    ((vConj w (-x) (-y) z u0 v0 c0) ^ 2 - (uConj w (-x) (-y) z u0 v0 c0) ^ 2) +
    ((vConj (-w) x y z u0 v0 c0) ^ 2 - (uConj (-w) x y z u0 v0 c0) ^ 2) +
    ((vConj (-w) x (-y) z u0 v0 c0) ^ 2 - (uConj (-w) x (-y) z u0 v0 c0) ^ 2) +
    ((vConj (-w) (-x) y z u0 v0 c0) ^ 2 - (uConj (-w) (-x) y z u0 v0 c0) ^ 2) +
    ((vConj (-w) (-x) (-y) z u0 v0 c0) ^ 2 - (uConj (-w) (-x) (-y) z u0 v0 c0) ^ 2) +
    ((vConj x w y z u0 v0 c0) ^ 2 - (uConj x w y z u0 v0 c0) ^ 2) +
    ((vConj x w (-y) z u0 v0 c0) ^ 2 - (uConj x w (-y) z u0 v0 c0) ^ 2) +
    ((vConj x (-w) y z u0 v0 c0) ^ 2 - (uConj x (-w) y z u0 v0 c0) ^ 2) +
    ((vConj x (-w) (-y) z u0 v0 c0) ^ 2 - (uConj x (-w) (-y) z u0 v0 c0) ^ 2) +
    ((vConj (-x) w y z u0 v0 c0) ^ 2 - (uConj (-x) w y z u0 v0 c0) ^ 2) +
    ((vConj (-x) w (-y) z u0 v0 c0) ^ 2 - (uConj (-x) w (-y) z u0 v0 c0) ^ 2) +
    ((vConj (-x) (-w) y z u0 v0 c0) ^ 2 - (uConj (-x) (-w) y z u0 v0 c0) ^ 2) +
    ((vConj (-x) (-w) (-y) z u0 v0 c0) ^ 2 - (uConj (-x) (-w) (-y) z u0 v0 c0) ^ 2) =
      16 * (v0 ^ 2 - u0 ^ 2) * FQuart w x y z := by
  unfold uConj vConj FQuart
  ring

lemma exists_ab_of_uvc_nat {N : ℕ} (hN8 : N % 8 = 7) (hN3 : N % 3 = 1)
    {u v c : ℕ} (h3u : 3 ∣ u) (hgt : v < u)
    (heq : 4 * u ^ 2 + 4 * v ^ 2 + 3 * c ^ 2 = N) :
    ∃ a b c' : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c' ^ 2 = N := by
  have hsq : 2 * (u + v) ^ 2 + 2 * (u - v) ^ 2 + 3 * c ^ 2 = N := by
    have h1 : (u : ℤ) ^ 2 * 4 + (v : ℤ) ^ 2 * 4 =
        2 * ((u : ℤ) + (v : ℤ)) ^ 2 + 2 * ((u : ℤ) - (v : ℤ)) ^ 2 := by ring
    zify [le_of_lt hgt] at heq ⊢
    linarith
  set x := u + v
  set y := u - v
  have hxy : 2 * x ^ 2 + 2 * y ^ 2 + 3 * c ^ 2 = N := hsq
  have hc_odd : c % 2 = 1 := by
    have : (2 * x ^ 2 + 2 * y ^ 2 + 3 * c ^ 2) % 2 = 1 := by omega
    rcases Nat.mod_two_eq_zero_or_one c with h | h
    · have : c ^ 2 % 2 = 0 := by rw [Nat.pow_mod, h]
      omega
    · exact h
  have hc8 : c ^ 2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have h4 : c % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have h2 : (c % 8) % 2 = 1 := by omega
    interval_cases hcv : c % 8 <;> omega
  have hxy_odd : x % 2 = 1 ∧ y % 2 = 1 := by
    have hmod8 : (2 * x ^ 2 + 2 * y ^ 2) % 8 = 4 := by omega
    have hx4 : x % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hy4 : y % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hx8 : x ^ 2 % 4 = (x % 4) ^ 2 % 4 := Nat.pow_mod x 2 4
    have hy8 : y ^ 2 % 4 = (y % 4) ^ 2 % 4 := Nat.pow_mod y 2 4
    have hmod4 : (x ^ 2 + y ^ 2) % 4 = 2 := by omega
    interval_cases hxv : x % 4 <;> interval_cases hyv : y % 4 <;>
      norm_num at hx8 hy8 <;> omega
  have hx3 : x % 3 ≠ 0 := by
    intro h0
    have hsum : x + y = 2 * u := by omega
    obtain ⟨k, hk⟩ := h3u
    have hy0 : y % 3 = 0 := by omega
    have hx2 : x ^ 2 % 3 = 0 := by rw [Nat.pow_mod, h0]
    have hy2 : y ^ 2 % 3 = 0 := by rw [Nat.pow_mod, hy0]
    omega
  have hy3 : y % 3 ≠ 0 := by
    intro h0
    have hsum : x + y = 2 * u := by omega
    obtain ⟨k, hk⟩ := h3u
    have hx0 : x % 3 = 0 := by omega
    have hx2 : x ^ 2 % 3 = 0 := by rw [Nat.pow_mod, hx0]
    have hy2 : y ^ 2 % 3 = 0 := by rw [Nat.pow_mod, h0]
    omega
  have hsum3 : (x + y) % 3 = 0 := by
    have hsum : x + y = 2 * u := by omega
    obtain ⟨k, hk⟩ := h3u
    omega
  have hx6 : x % 6 = 1 ∨ x % 6 = 5 := by omega
  have hy6 : y % 6 = 1 ∨ y % 6 = 5 := by omega
  rcases hx6 with hx1 | hx5 <;> rcases hy6 with hy1 | hy5
  · omega
  · exact ⟨y, x, c, hy5, hx1, by linarith⟩
  · exact ⟨x, y, c, hx5, hy1, hxy⟩
  · omega

lemma exists_ab_of_uvc_int {N : ℕ} (hN8 : N % 8 = 7) (hN3 : N % 3 = 1)
    {u v c : ℤ}
    (heq : 4 * u ^ 2 + 4 * v ^ 2 + 3 * c ^ 2 = (N : ℤ))
    (hgood : (3 ∣ u ∧ v ^ 2 < u ^ 2) ∨ (3 ∣ v ∧ u ^ 2 < v ^ 2)) :
    ∃ a b c' : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c' ^ 2 = N := by
  have hnat : 4 * u.natAbs ^ 2 + 4 * v.natAbs ^ 2 + 3 * c.natAbs ^ 2 = N := by
    zify
    simp only [sq_abs]
    exact heq
  rcases hgood with ⟨h3u, hlt⟩ | ⟨h3v, hlt⟩
  · have h3u' : 3 ∣ u.natAbs := by
      obtain ⟨k, hk⟩ := h3u
      exact ⟨k.natAbs, by rw [hk, Int.natAbs_mul]; rfl⟩
    have hgt : v.natAbs < u.natAbs := by
      have hsq : (v.natAbs : ℤ) ^ 2 < (u.natAbs : ℤ) ^ 2 := by
        rw [Int.natAbs_sq, Int.natAbs_sq]; exact hlt
      by_contra hle
      push Not at hle
      have hle' : (u.natAbs : ℤ) ≤ (v.natAbs : ℤ) := by exact_mod_cast hle
      nlinarith
    exact exists_ab_of_uvc_nat hN8 hN3 h3u' hgt hnat
  · have h3v' : 3 ∣ v.natAbs := by
      obtain ⟨k, hk⟩ := h3v
      exact ⟨k.natAbs, by rw [hk, Int.natAbs_mul]; rfl⟩
    have hgt : u.natAbs < v.natAbs := by
      have hsq : (u.natAbs : ℤ) ^ 2 < (v.natAbs : ℤ) ^ 2 := by
        rw [Int.natAbs_sq, Int.natAbs_sq]; exact hlt
      by_contra hle
      push Not at hle
      have hle' : (v.natAbs : ℤ) ≤ (u.natAbs : ℤ) := by exact_mod_cast hle
      nlinarith
    exact exists_ab_of_uvc_nat hN8 hN3 h3v' hgt (c := c.natAbs) (by linarith)

lemma three_dvd_uConj_of_mod_three_eq_one {w x y z u0 v0 c0 p : ℤ}
    (h3u0 : 3 ∣ u0) (hp : w ^ 2 + x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = p) (hp3 : p % 3 = 1) :
    3 ∣ uConj w x y z u0 v0 c0 := by
  have hwx : (w ^ 2 + x ^ 2) % 3 = 1 := by omega
  have hdiv : w % 3 = 0 ∨ x % 3 = 0 := by
    have hw : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
    have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hw2 : w ^ 2 % 3 = (w % 3) ^ 2 % 3 := by
      have h := Int.mul_ediv_add_emod w 3
      have : w ^ 2 = 3 * (3 * (w / 3) ^ 2 + 2 * (w / 3) * (w % 3)) + (w % 3) ^ 2 := by
        linear_combination (w + (3 * (w / 3) + w % 3)) * h.symm
      omega
    have hx2 : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := by
      have h := Int.mul_ediv_add_emod x 3
      have : x ^ 2 = 3 * (3 * (x / 3) ^ 2 + 2 * (x / 3) * (x % 3)) + (x % 3) ^ 2 := by
        linear_combination (x + (3 * (x / 3) + x % 3)) * h.symm
      omega
    rcases hw with h1 | h1 | h1 <;> rcases hx with h2 | h2 | h2 <;> simp [h1, h2] at hw2 hx2 <;> omega
  obtain ⟨k, rfl⟩ := h3u0
  unfold uConj
  rcases hdiv with hw0 | hx0
  · obtain ⟨a, rfl⟩ : 3 ∣ w := Int.dvd_of_emod_eq_zero hw0
    exact ⟨(3 * a * z + x * y) * c0 + ((3 * a) ^ 2 - x ^ 2 + 3 * y ^ 2 - 3 * z ^ 2) * k +
      (-2 * a * x + 2 * y * z) * v0, by ring⟩
  · obtain ⟨a, rfl⟩ : 3 ∣ x := Int.dvd_of_emod_eq_zero hx0
    exact ⟨(w * z + 3 * a * y) * c0 + (w ^ 2 - (3 * a) ^ 2 + 3 * y ^ 2 - 3 * z ^ 2) * k +
      (-2 * w * a + 2 * y * z) * v0, by ring⟩

lemma three_dvd_vConj_of_mod_three_eq_two {w x y z u0 v0 c0 p : ℤ}
    (h3u0 : 3 ∣ u0) (hp : w ^ 2 + x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = p) (hp3 : p % 3 = 2) :
    3 ∣ vConj w x y z u0 v0 c0 := by
  have hwx : (w ^ 2 + x ^ 2) % 3 = 2 := by omega
  have hdiff : (w ^ 2 - x ^ 2) % 3 = 0 := by
    have hw : w % 3 = 0 ∨ w % 3 = 1 ∨ w % 3 = 2 := by omega
    have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    have hw2 : w ^ 2 % 3 = (w % 3) ^ 2 % 3 := by
      have h := Int.mul_ediv_add_emod w 3
      have : w ^ 2 = 3 * (3 * (w / 3) ^ 2 + 2 * (w / 3) * (w % 3)) + (w % 3) ^ 2 := by
        linear_combination (w + (3 * (w / 3) + w % 3)) * h.symm
      omega
    have hx2 : x ^ 2 % 3 = (x % 3) ^ 2 % 3 := by
      have h := Int.mul_ediv_add_emod x 3
      have : x ^ 2 = 3 * (3 * (x / 3) ^ 2 + 2 * (x / 3) * (x % 3)) + (x % 3) ^ 2 := by
        linear_combination (x + (3 * (x / 3) + x % 3)) * h.symm
      omega
    rcases hw with h1 | h1 | h1 <;> rcases hx with h2 | h2 | h2 <;> simp [h1, h2] at hw2 hx2 <;> omega
  obtain ⟨k, rfl⟩ := h3u0
  obtain ⟨m, hm⟩ : 3 ∣ (w ^ 2 - x ^ 2) := Int.dvd_of_emod_eq_zero hdiff
  unfold vConj
  refine ⟨(-w * y + x * z) * c0 + (2 * w * x + 6 * y * z) * k + (m - y ^ 2 + z ^ 2) * v0, ?_⟩
  linear_combination v0 * hm

lemma exists_rep_of_FQuart_pos {d p : ℕ} (hd24 : d % 24 = 7) (hp6 : p % 6 = 5)
    {u0 v0 c0 : ℤ} (h3u0 : 3 ∣ u0) (huv0 : u0 ^ 2 < v0 ^ 2)
    (hbase : 4 * u0 ^ 2 + 4 * v0 ^ 2 + 3 * c0 ^ 2 = (d : ℤ))
    {w x y z : ℤ} (hpw : w ^ 2 + x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = (p : ℤ))
    (hF : 0 < FQuart w x y z) :
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d * p ^ 2 := by
  have hN8 : (d * p ^ 2) % 8 = 7 := by
    rw [Nat.mul_mod, Nat.pow_mod]
    have h8 : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have h2 : (p % 8) % 2 = 1 := by omega
    have hd8 : d % 8 = 7 := by omega
    rw [hd8]
    interval_cases hpv : p % 8 <;> omega
  have hN3 : (d * p ^ 2) % 3 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod]
    have : d % 3 = 1 := by omega
    have : p % 3 = 2 := by omega
    simp [*]
  have hsum := sum16_diff_sq w x y z u0 v0 c0
  have hpos : 0 < 16 * (v0 ^ 2 - u0 ^ 2) * FQuart w x y z := by nlinarith
  have hex : ∃ w' x' y' : ℤ,
      w' ^ 2 + x' ^ 2 + 3 * y' ^ 2 + 3 * z ^ 2 = (p : ℤ) ∧
      (uConj w' x' y' z u0 v0 c0) ^ 2 < (vConj w' x' y' z u0 v0 c0) ^ 2 := by
    by_contra hall
    push Not at hall
    have h1 := hall w x y hpw
    have h2 := hall w x (-y) (by linarith)
    have h3 := hall w (-x) y (by linarith)
    have h4 := hall w (-x) (-y) (by linarith)
    have h5 := hall (-w) x y (by linarith)
    have h6 := hall (-w) x (-y) (by linarith)
    have h7 := hall (-w) (-x) y (by linarith)
    have h8 := hall (-w) (-x) (-y) (by linarith)
    have h9 := hall x w y (by linarith)
    have h10 := hall x w (-y) (by linarith)
    have h11 := hall x (-w) y (by linarith)
    have h12 := hall x (-w) (-y) (by linarith)
    have h13 := hall (-x) w y (by linarith)
    have h14 := hall (-x) w (-y) (by linarith)
    have h15 := hall (-x) (-w) y (by linarith)
    have h16 := hall (-x) (-w) (-y) (by linarith)
    linarith
  obtain ⟨w', x', y', hpw', hlt⟩ := hex
  have hnorm : 4 * (uConj w' x' y' z u0 v0 c0) ^ 2 + 4 * (vConj w' x' y' z u0 v0 c0) ^ 2 +
      3 * (cConj w' x' y' z u0 v0 c0) ^ 2 = ((d * p ^ 2 : ℕ) : ℤ) := by
    rw [conj_norm, hpw', hbase]
    push_cast
    ring
  have h3v : 3 ∣ vConj w' x' y' z u0 v0 c0 :=
    three_dvd_vConj_of_mod_three_eq_two h3u0 hpw' (by omega)
  exact exists_ab_of_uvc_int hN8 hN3 hnorm (Or.inr ⟨h3v, hlt⟩)

lemma exists_rep_of_FQuart_neg {d p : ℕ} (hd24 : d % 24 = 7) (hp6 : p % 6 = 1)
    {u0 v0 c0 : ℤ} (h3u0 : 3 ∣ u0) (huv0 : u0 ^ 2 < v0 ^ 2)
    (hbase : 4 * u0 ^ 2 + 4 * v0 ^ 2 + 3 * c0 ^ 2 = (d : ℤ))
    {w x y z : ℤ} (hpw : w ^ 2 + x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = (p : ℤ))
    (hF : FQuart w x y z < 0) :
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d * p ^ 2 := by
  have hN8 : (d * p ^ 2) % 8 = 7 := by
    rw [Nat.mul_mod, Nat.pow_mod]
    have h8 : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
    have h2 : (p % 8) % 2 = 1 := by omega
    have hd8 : d % 8 = 7 := by omega
    rw [hd8]
    interval_cases hpv : p % 8 <;> omega
  have hN3 : (d * p ^ 2) % 3 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod]
    have : d % 3 = 1 := by omega
    have : p % 3 = 1 := by omega
    simp [*]
  have hsum := sum16_diff_sq w x y z u0 v0 c0
  have hneg : 16 * (v0 ^ 2 - u0 ^ 2) * FQuart w x y z < 0 := by nlinarith
  have hex : ∃ w' x' y' : ℤ,
      w' ^ 2 + x' ^ 2 + 3 * y' ^ 2 + 3 * z ^ 2 = (p : ℤ) ∧
      (vConj w' x' y' z u0 v0 c0) ^ 2 < (uConj w' x' y' z u0 v0 c0) ^ 2 := by
    by_contra hall
    push Not at hall
    have h1 := hall w x y hpw
    have h2 := hall w x (-y) (by linarith)
    have h3 := hall w (-x) y (by linarith)
    have h4 := hall w (-x) (-y) (by linarith)
    have h5 := hall (-w) x y (by linarith)
    have h6 := hall (-w) x (-y) (by linarith)
    have h7 := hall (-w) (-x) y (by linarith)
    have h8 := hall (-w) (-x) (-y) (by linarith)
    have h9 := hall x w y (by linarith)
    have h10 := hall x w (-y) (by linarith)
    have h11 := hall x (-w) y (by linarith)
    have h12 := hall x (-w) (-y) (by linarith)
    have h13 := hall (-x) w y (by linarith)
    have h14 := hall (-x) w (-y) (by linarith)
    have h15 := hall (-x) (-w) y (by linarith)
    have h16 := hall (-x) (-w) (-y) (by linarith)
    linarith
  obtain ⟨w', x', y', hpw', hlt⟩ := hex
  have hnorm : 4 * (uConj w' x' y' z u0 v0 c0) ^ 2 + 4 * (vConj w' x' y' z u0 v0 c0) ^ 2 +
      3 * (cConj w' x' y' z u0 v0 c0) ^ 2 = ((d * p ^ 2 : ℕ) : ℤ) := by
    rw [conj_norm, hpw', hbase]
    push_cast
    ring
  have h3u : 3 ∣ uConj w' x' y' z u0 v0 c0 :=
    three_dvd_uConj_of_mod_three_eq_one h3u0 hpw' (by omega)
  exact exists_ab_of_uvc_int hN8 hN3 hnorm (Or.inl ⟨h3u, hlt⟩)

lemma exceptional_base_uvc {d : ℕ}
    (hd : d ∈ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ)) :
    d % 24 = 7 ∧ ∃ u0 v0 c0 : ℤ, 3 ∣ u0 ∧ u0 ^ 2 < v0 ^ 2 ∧
      4 * u0 ^ 2 + 4 * v0 ^ 2 + 3 * c0 ^ 2 = (d : ℤ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, 0, 1, 1, ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, 0, 1, 3, ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, 0, 5, 1, ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, 0, 7, 9, ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, 0, 1, 17, ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, 3, 8, 21, ⟨1, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, 0, 1, 25, ⟨0, by norm_num⟩, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, 0, 19, 13, ⟨0, by norm_num⟩, by norm_num, by norm_num⟩


/-- A symmetric 3x3 integer matrix [[a, d, e], [d, b, f], [e, f, c]]. -/
structure Sym3 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

/-- A 3x3 integer matrix. -/
structure Mat3 where
  m11 : ℤ
  m12 : ℤ
  m13 : ℤ
  m21 : ℤ
  m22 : ℤ
  m23 : ℤ
  m31 : ℤ
  m32 : ℤ
  m33 : ℤ

def Sym3.eval (G : Sym3) (x y z : ℤ) : ℤ :=
  G.a * x ^ 2 + G.b * y ^ 2 + G.c * z ^ 2 +
    2 * G.d * x * y + 2 * G.e * x * z + 2 * G.f * y * z

def Sym3.det (G : Sym3) : ℤ :=
  G.a * G.b * G.c + 2 * G.d * G.e * G.f - G.a * G.f ^ 2 - G.b * G.e ^ 2 - G.c * G.d ^ 2

def Sym3.posDef (G : Sym3) : Prop :=
  0 < G.a ∧ 0 < G.a * G.b - G.d ^ 2 ∧ 0 < G.det

def Mat3.det (M : Mat3) : ℤ :=
  M.m11 * (M.m22 * M.m33 - M.m23 * M.m32) -
  M.m12 * (M.m21 * M.m33 - M.m23 * M.m31) +
  M.m13 * (M.m21 * M.m32 - M.m22 * M.m31)

def Mat3.mul (A B : Mat3) : Mat3 where
  m11 := A.m11 * B.m11 + A.m12 * B.m21 + A.m13 * B.m31
  m12 := A.m11 * B.m12 + A.m12 * B.m22 + A.m13 * B.m32
  m13 := A.m11 * B.m13 + A.m12 * B.m23 + A.m13 * B.m33
  m21 := A.m21 * B.m11 + A.m22 * B.m21 + A.m23 * B.m31
  m22 := A.m21 * B.m12 + A.m22 * B.m22 + A.m23 * B.m32
  m23 := A.m21 * B.m13 + A.m22 * B.m23 + A.m23 * B.m33
  m31 := A.m31 * B.m11 + A.m32 * B.m21 + A.m33 * B.m31
  m32 := A.m31 * B.m12 + A.m32 * B.m22 + A.m33 * B.m32
  m33 := A.m31 * B.m13 + A.m32 * B.m23 + A.m33 * B.m33

def Sym3.bilin (G : Sym3) (x1 y1 z1 x2 y2 z2 : ℤ) : ℤ :=
  G.a * x1 * x2 + G.b * y1 * y2 + G.c * z1 * z2 +
    G.d * (x1 * y2 + y1 * x2) + G.e * (x1 * z2 + z1 * x2) + G.f * (y1 * z2 + z1 * y2)

def Sym3.conj (G : Sym3) (M : Mat3) : Sym3 where
  a := G.eval M.m11 M.m21 M.m31
  b := G.eval M.m12 M.m22 M.m32
  c := G.eval M.m13 M.m23 M.m33
  d := G.bilin M.m11 M.m21 M.m31 M.m12 M.m22 M.m32
  e := G.bilin M.m11 M.m21 M.m31 M.m13 M.m23 M.m33
  f := G.bilin M.m12 M.m22 M.m32 M.m13 M.m23 M.m33

lemma Mat3.det_mul (A B : Mat3) : (A.mul B).det = A.det * B.det := by
  unfold Mat3.mul Mat3.det
  ring

lemma Sym3.eval_conj (G : Sym3) (M : Mat3) (x y z : ℤ) :
    (G.conj M).eval x y z =
      G.eval (M.m11 * x + M.m12 * y + M.m13 * z)
             (M.m21 * x + M.m22 * y + M.m23 * z)
             (M.m31 * x + M.m32 * y + M.m33 * z) := by
  unfold Sym3.conj Sym3.eval Sym3.bilin
  ring

lemma Sym3.det_conj (G : Sym3) (M : Mat3) : (G.conj M).det = M.det ^ 2 * G.det := by
  unfold Sym3.conj Sym3.det Sym3.eval Sym3.bilin Mat3.det
  ring

lemma Sym3.conj_mul (G : Sym3) (A B : Mat3) : (G.conj A).conj B = G.conj (A.mul B) := by
  cases G; cases A; cases B
  simp only [Sym3.conj, Sym3.eval, Sym3.bilin, Mat3.mul, Sym3.mk.injEq]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

lemma Sym3.eval_pos {G : Sym3} (hG : G.posDef) {x y z : ℤ}
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : 0 < G.eval x y z := by
  obtain ⟨ha, hab, hdet⟩ := hG
  have hid : G.a * (G.a * G.b - G.d ^ 2) * G.eval x y z =
      (G.a * G.b - G.d ^ 2) * (G.a * x + G.d * y + G.e * z) ^ 2 +
      ((G.a * G.b - G.d ^ 2) * y + (G.a * G.f - G.d * G.e) * z) ^ 2 +
      G.a * G.det * z ^ 2 := by
    unfold Sym3.eval Sym3.det
    ring
  have hnonneg : 0 ≤ G.a * (G.a * G.b - G.d ^ 2) * G.eval x y z := by
    rw [hid]
    positivity
  have hpos_coef : 0 < G.a * (G.a * G.b - G.d ^ 2) := mul_pos ha hab
  by_contra hle
  push Not at hle
  have h0 : G.a * (G.a * G.b - G.d ^ 2) * G.eval x y z = 0 := by nlinarith
  rw [hid] at h0
  have hz : z = 0 := by
    have t1 : 0 ≤ (G.a * G.b - G.d ^ 2) * (G.a * x + G.d * y + G.e * z) ^ 2 := by positivity
    have t2 : 0 ≤ ((G.a * G.b - G.d ^ 2) * y + (G.a * G.f - G.d * G.e) * z) ^ 2 := by positivity
    have t3 : 0 < G.a * G.det := mul_pos ha hdet
    nlinarith
  subst hz
  simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at h0
  have hy : y = 0 := by
    have t1 : 0 ≤ (G.a * G.b - G.d ^ 2) * (G.a * x + G.d * y) ^ 2 := by positivity
    have hy0 : (G.a * G.b - G.d ^ 2) * y = 0 := by nlinarith
    exact (mul_eq_zero.mp hy0).resolve_left (ne_of_gt hab)
  subst hy
  simp only [mul_zero, add_zero] at h0
  have hx : x = 0 := by
    have hx0 : (G.a * G.b - G.d ^ 2) * (G.a * x) ^ 2 = 0 := by linarith
    have hx1 : (G.a * x) ^ 2 = 0 := (mul_eq_zero.mp hx0).resolve_left (ne_of_gt hab)
    have hx2 : G.a * x = 0 := by rwa [sq, mul_self_eq_zero] at hx1
    exact (mul_eq_zero.mp hx2).resolve_left (ne_of_gt ha)
  subst hx
  rcases hne with h | h | h <;> exact h rfl

lemma Sym3.posDef_conj {G : Sym3} (hG : G.posDef) {M : Mat3} (hM : M.det ^ 2 = 1) :
    (G.conj M).posDef := by
  have hMne : M.det ≠ 0 := by intro h; rw [h] at hM; norm_num at hM
  have hpos_eval : ∀ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → 0 < (G.conj M).eval x y z := by
    intro x y z hne
    rw [Sym3.eval_conj]
    apply Sym3.eval_pos hG
    by_contra h0
    push Not at h0
    obtain ⟨h1, h2, h3⟩ := h0
    have hx : M.det * x = 0 := by
      unfold Mat3.det
      linear_combination (M.m22 * M.m33 - M.m23 * M.m32) * h1 -
        (M.m12 * M.m33 - M.m13 * M.m32) * h2 + (M.m12 * M.m23 - M.m13 * M.m22) * h3
    have hy : M.det * y = 0 := by
      unfold Mat3.det
      linear_combination -(M.m21 * M.m33 - M.m23 * M.m31) * h1 +
        (M.m11 * M.m33 - M.m13 * M.m31) * h2 - (M.m11 * M.m23 - M.m13 * M.m21) * h3
    have hz : M.det * z = 0 := by
      unfold Mat3.det
      linear_combination (M.m21 * M.m32 - M.m22 * M.m31) * h1 -
        (M.m11 * M.m32 - M.m12 * M.m31) * h2 + (M.m11 * M.m22 - M.m12 * M.m21) * h3
    rcases hne with h | h | h
    · exact h ((mul_eq_zero.mp hx).resolve_left hMne)
    · exact h ((mul_eq_zero.mp hy).resolve_left hMne)
    · exact h ((mul_eq_zero.mp hz).resolve_left hMne)
  have ha : 0 < (G.conj M).a := by
    have := hpos_eval 1 0 0 (Or.inl one_ne_zero)
    unfold Sym3.eval at this
    linarith
  have hab : 0 < (G.conj M).a * (G.conj M).b - (G.conj M).d ^ 2 := by
    have := hpos_eval (-(G.conj M).d) (G.conj M).a 0 (Or.inr (Or.inl (ne_of_gt ha)))
    have hcalc : (G.conj M).eval (-(G.conj M).d) (G.conj M).a 0 =
        (G.conj M).a * ((G.conj M).a * (G.conj M).b - (G.conj M).d ^ 2) := by
      unfold Sym3.eval; ring
    rw [hcalc] at this
    nlinarith
  have hdet : 0 < (G.conj M).det := by
    rw [Sym3.det_conj, hM, one_mul]
    exact hG.2.2
  exact ⟨ha, hab, hdet⟩

/-- Key adjugate identity: if M^T G M = diag(1, 1, 3) and det(M)^2 = 1,
then 3 * m31^2 + 3 * m32^2 + m33^2 = G.a * G.b - G.d^2. -/
lemma diag113_adjugate {G : Sym3} {M : Mat3} (hM : M.det ^ 2 = 1)
    (hconj : G.conj M = ⟨1, 1, 3, 0, 0, 0⟩) :
    3 * M.m31 ^ 2 + 3 * M.m32 ^ 2 + M.m33 ^ 2 = G.a * G.b - G.d ^ 2 := by
  let A : Mat3 := {
    m11 := M.m22 * M.m33 - M.m23 * M.m32
    m12 := -(M.m12 * M.m33 - M.m13 * M.m32)
    m13 := M.m12 * M.m23 - M.m13 * M.m22
    m21 := -(M.m21 * M.m33 - M.m23 * M.m31)
    m22 := M.m11 * M.m33 - M.m13 * M.m31
    m23 := -(M.m11 * M.m23 - M.m13 * M.m21)
    m31 := M.m21 * M.m32 - M.m22 * M.m31
    m32 := -(M.m11 * M.m32 - M.m12 * M.m31)
    m33 := M.m11 * M.m22 - M.m12 * M.m21
  }
  have hMA : M.mul A = ⟨M.det, 0, 0, 0, M.det, 0, 0, 0, M.det⟩ := by
    simp only [Mat3.mul, Mat3.det, A, Mat3.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  have h1 : (G.conj M).conj A = G.conj (M.mul A) := Sym3.conj_mul G M A
  rw [hconj, hMA] at h1
  have hGa : (⟨1, 1, 3, 0, 0, 0⟩ : Sym3).conj A = ⟨M.det ^ 2 * G.a, M.det ^ 2 * G.b,
      M.det ^ 2 * G.c, M.det ^ 2 * G.d, M.det ^ 2 * G.e, M.det ^ 2 * G.f⟩ := by
    rw [h1]
    simp only [Sym3.conj, Sym3.eval, Sym3.bilin, Sym3.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  rw [hM, one_mul, one_mul, one_mul, one_mul, one_mul, one_mul] at hGa
  have ha : G.a = A.m11 ^ 2 + A.m21 ^ 2 + 3 * A.m31 ^ 2 := by
    have h := congrArg Sym3.a hGa.symm
    dsimp [Sym3.conj, Sym3.eval] at h
    linarith
  have hb : G.b = A.m12 ^ 2 + A.m22 ^ 2 + 3 * A.m32 ^ 2 := by
    have h := congrArg Sym3.b hGa.symm
    dsimp [Sym3.conj, Sym3.eval] at h
    linarith
  have hd : G.d = A.m11 * A.m12 + A.m21 * A.m22 + 3 * A.m31 * A.m32 := by
    have h := congrArg Sym3.d hGa.symm
    dsimp [Sym3.conj, Sym3.bilin] at h
    linarith
  rw [ha, hb, hd]
  have hid : (A.m11 ^ 2 + A.m21 ^ 2 + 3 * A.m31 ^ 2) * (A.m12 ^ 2 + A.m22 ^ 2 + 3 * A.m32 ^ 2) -
      (A.m11 * A.m12 + A.m21 * A.m22 + 3 * A.m31 * A.m32) ^ 2 =
      M.det ^ 2 * (3 * M.m31 ^ 2 + 3 * M.m32 ^ 2 + M.m33 ^ 2) := by
    simp only [A, Mat3.det]
    ring
  rw [hid, hM, one_mul]

/-- Nearest-integer reduction: for a > 0 and any b : ℤ, there exists k : ℤ with |2*(b + k*a)| ≤ a. -/
lemma exists_nearest_mul {a : ℤ} (ha : 0 < a) (b : ℤ) :
    ∃ k : ℤ, 4 * (b + k * a) ^ 2 ≤ a ^ 2 := by
  let r := b % a
  have hr0 : 0 ≤ r := Int.emod_nonneg b (ne_of_gt ha)
  have hrl : r < a := Int.emod_lt_of_pos b ha
  have hdiv : a * (b / a) + r = b := Int.mul_ediv_add_emod b a
  by_cases h2 : 2 * r ≤ a
  · refine ⟨-(b / a), ?_⟩
    have hval : b + (-(b / a)) * a = r := by linarith
    rw [hval]
    nlinarith
  · refine ⟨-(b / a) - 1, ?_⟩
    have hval : b + (-(b / a) - 1) * a = r - a := by linarith
    rw [hval]
    nlinarith

/-- Lagrange binary reduction: any positive definite integer binary form A*x^2 + 2*B*x*y + C*y^2
with D = A*C - B^2 > 0 is SL2(ℤ)-equivalent to one with 3*A'^2 ≤ 4*D and 2*|B'| ≤ A' ≤ C'. -/
lemma binary_reduce (n : ℕ) :
    ∀ A B C : ℤ, A.toNat ≤ n → 0 < A → 0 < A * C - B ^ 2 →
      ∃ p q r s : ℤ, p * s - q * r = 1 ∧
        let A' := A * p ^ 2 + 2 * B * p * r + C * r ^ 2
        let B' := A * p * q + B * (p * s + q * r) + C * r * s
        let C' := A * q ^ 2 + 2 * B * q * s + C * s ^ 2
        0 < A' ∧ 4 * B' ^ 2 ≤ A' ^ 2 ∧ A' ≤ C' ∧ A' * C' - B' ^ 2 = A * C - B ^ 2 := by
  induction n with
  | zero =>
    intro A B C hn hA
    omega
  | succ n ih =>
    intro A B C hn hA hD
    obtain ⟨k, hk⟩ := exists_nearest_mul hA B
    let B1 := B + k * A
    let C1 := A * k ^ 2 + 2 * B * k + C
    have hD1 : A * C1 - B1 ^ 2 = A * C - B ^ 2 := by dsimp [B1, C1]; ring
    have hC1pos : 0 < C1 := by nlinarith
    by_cases hle : A ≤ C1
    · refine ⟨1, k, 0, 1, by ring, ?_⟩
      dsimp only
      refine ⟨by linarith, ?_, ?_, ?_⟩
      · have : A * 1 * k + B * (1 * 1 + k * 0) + C * 0 * 1 = B1 := by dsimp [B1]; ring
        have h1 : A * 1 ^ 2 + 2 * B * 1 * 0 + C * 0 ^ 2 = A := by ring
        rw [this, h1]; exact hk
      · have h1 : A * 1 ^ 2 + 2 * B * 1 * 0 + C * 0 ^ 2 = A := by ring
        have h2 : A * k ^ 2 + 2 * B * k * 1 + C * 1 ^ 2 = C1 := by dsimp [C1]; ring
        rw [h1, h2]; exact hle
      · ring
    · have hlt : C1 < A := by omega
      have hC1n : C1.toNat ≤ n := by omega
      obtain ⟨p, q, r, s, hdet, hA', hB', hAC', hD'⟩ := ih C1 (-B1) A hC1n hC1pos (by linarith)
      -- Compose [[1, k], [0, 1]] * [[0, -1], [1, 0]] * [[p, q], [r, s]]
      -- Wait: [[1, k], [0, 1]] * [[0, -1], [1, 0]] = [[k, -1], [1, 0]]
      -- Product with [[p, q], [r, s]]:
      -- p0 = k*p - r, q0 = k*q - s, r0 = p, s0 = q
      refine ⟨k * p - r, k * q - s, p, q, by linear_combination hdet, ?_⟩
      -- reduced binary form for G2.b, G2.f, G2.c ⊢
      have e1 : A * (k * p - r) ^ 2 + 2 * B * (k * p - r) * p + C * p ^ 2 =
          C1 * p ^ 2 + 2 * (-B1) * p * r + A * r ^ 2 := by dsimp [B1, C1]; ring
      have e2 : A * (k * p - r) * (k * q - s) + B * ((k * p - r) * q + (k * q - s) * p) + C * p * q =
          C1 * p * q + (-B1) * (p * s + q * r) + A * r * s := by dsimp [B1, C1]; ring
      have e3 : A * (k * q - s) ^ 2 + 2 * B * (k * q - s) * q + C * q ^ 2 =
          C1 * q ^ 2 + 2 * (-B1) * q * s + A * s ^ 2 := by dsimp [B1, C1]; ring
      rw [e1, e2, e3]
      exact ⟨hA', hB', hAC', by linarith⟩

/-- Any primitive vector (x, y, z) ∈ ℤ^3 extends to a matrix M ∈ SL3(ℤ) with first column (x, y, z). -/
lemma extend_primitive_vec {x y z : ℤ} (hgcd : Int.gcd x (Int.gcd y z) = 1) :
    ∃ M : Mat3, M.m11 = x ∧ M.m21 = y ∧ M.m31 = z ∧ M.det = 1 := by
  let g : ℕ := Int.gcd y z
  by_cases hg0 : g = 0
  · have hy0 : y = 0 := Int.gcd_eq_zero_iff.mp hg0 |>.1
    have hz0 : z = 0 := Int.gcd_eq_zero_iff.mp hg0 |>.2
    have hx1 : x.natAbs = 1 := by simpa [g, hg0] using hgcd
    have hxpm : x = 1 ∨ x = -1 := by omega
    rcases hxpm with rfl | rfl
    · exact ⟨⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩, rfl, hy0.symm, hz0.symm, by unfold Mat3.det; ring⟩
    · exact ⟨⟨-1, 0, 0, 0, -1, 0, 0, 0, 1⟩, rfl, hy0.symm, hz0.symm, by unfold Mat3.det; ring⟩
  · have hgpos : (0 : ℤ) < g := by omega
    have hgy : (g : ℤ) ∣ y := Int.gcd_dvd_left y z
    have hgz : (g : ℤ) ∣ z := Int.gcd_dvd_right y z
    obtain ⟨y', hy'⟩ := hgy
    obtain ⟨z', hz'⟩ := hgz
    have hbez1 : (g : ℤ) = y * Int.gcdA y z + z * Int.gcdB y z := Int.gcd_eq_gcd_ab y z
    set s := Int.gcdA y z
    set t := Int.gcdB y z
    have hst : y' * s + z' * t = 1 := by
      have : (g : ℤ) * (y' * s + z' * t) = (g : ℤ) * 1 := by
        calc (g : ℤ) * (y' * s + z' * t) = (g : ℤ) * y' * s + (g : ℤ) * z' * t := by ring
          _ = y * s + z * t := by rw [← hy', ← hz']
          _ = (g : ℤ) := hbez1.symm
          _ = (g : ℤ) * 1 := by ring
      exact mul_left_cancel₀ (ne_of_gt hgpos) this
    have hbez2 : (1 : ℤ) = x * Int.gcdA x (g : ℤ) + (g : ℤ) * Int.gcdB x (g : ℤ) := by
      have h1 := Int.gcd_eq_gcd_ab x (g : ℤ)
      have h2 : Int.gcd x (g : ℤ) = 1 := by simpa [g] using hgcd
      rw [h2] at h1
      simpa using h1
    set u := Int.gcdA x (g : ℤ)
    set v := Int.gcdB x (g : ℤ)
    -- Matrix:
    -- [ x,  -v,    0  ]
    -- [ y,  u*y', -t  ]
    -- [ z,  u*z',  s  ]
    -- Check det:
    -- x*(u*y'*s + u*z'*t) + v*(y*s + z*t) = x*u*(y'*s + z'*t) + v*g = x*u + v*g = 1!
    refine ⟨⟨x, -v, 0, y, u * y', -t, z, u * z', s⟩, rfl, rfl, rfl, ?_⟩
    unfold Mat3.det
    calc
      x * (u * y' * s - -t * (u * z')) - -v * (y * s - -t * z) + 0 * (y * (u * z') - u * y' * z)
        = x * u * (y' * s + z' * t) + v * (y * s + z * t) := by ring
      _ = x * u * 1 + v * (g : ℤ) := by rw [hst, ← hbez1]
      _ = x * u + (g : ℤ) * v := by ring
      _ = 1 := hbez2.symm

/-- Helper: if G' has positive definite det = 3 and G'.a = a is minimal among nonzero vectors, then a = 1. -/
lemma det3_min_eq_one {G' : Sym3} {a : ℕ} (ha_pos : 0 < a) (hG'pos : G'.posDef)
    (hG'det : G'.det = 3) (hG'a : G'.a = (a : ℤ))
    (hG'min : ∀ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → (a : ℤ) ≤ G'.eval x y z) :
    a = 1 := by
  let A2 := G'.a * G'.b - G'.d ^ 2
  let B2 := G'.a * G'.f - G'.d * G'.e
  let C2 := G'.a * G'.c - G'.e ^ 2
  have hA2pos : 0 < A2 := hG'pos.2.1
  have hD2 : A2 * C2 - B2 ^ 2 = 3 * (a : ℤ) := by
    have hschur : A2 * C2 - B2 ^ 2 = G'.a * G'.det := by
      dsimp [A2, B2, C2, Sym3.det]; ring
    rw [hschur, hG'a, hG'det]
    ring
  obtain ⟨p, q, r, s, hdet2, hA2', hB2', hAC2', hD2'⟩ :=
    binary_reduce A2.toNat A2 B2 C2 le_rfl hA2pos (by omega)
  set u := A2 * p ^ 2 + 2 * B2 * p * r + C2 * r ^ 2
  set v_b := A2 * p * q + B2 * (p * s + q * r) + C2 * r * s
  set w_c := A2 * q ^ 2 + 2 * B2 * q * s + C2 * s ^ 2
  have hu_bound : u ^ 2 ≤ 4 * (a : ℤ) := by
    have h1 : 3 * u ^ 2 ≤ 4 * (u * w_c - v_b ^ 2) := by
      nlinarith only [hA2', hB2', hAC2']
    have h2 : u * w_c - v_b ^ 2 = 3 * (a : ℤ) := by linarith only [hD2', hD2]
    nlinarith only [h1, h2]
  have hpr_ne : p ≠ 0 ∨ r ≠ 0 := by
    by_contra h0
    push Not at h0
    obtain ⟨rfl, rfl⟩ := h0
    ring_nf at hdet2
    omega
  obtain ⟨x, hx⟩ := exists_nearest_mul (show (0 : ℤ) < a by omega) (G'.d * p + G'.e * r)
  have hv_min : (a : ℤ) ≤ G'.eval x p r := hG'min x p r (by tauto)
  have hv_id : (a : ℤ) * G'.eval x p r = u + (G'.d * p + G'.e * r + x * (a : ℤ)) ^ 2 := by
    rw [← hG'a]
    dsimp [u, A2, B2, C2, Sym3.eval]
    ring
  have ha_z : (0 : ℤ) < (a : ℤ) := by omega
  have h3a2 : 3 * (a : ℤ) ^ 2 ≤ 4 * u := by
    have h1 : (a : ℤ) ^ 2 ≤ (a : ℤ) * G'.eval x p r := by nlinarith only [ha_z, hv_min]
    nlinarith only [h1, hv_id, hx]
  have h9a3 : 9 * (a : ℤ) ^ 3 ≤ 64 := by
    have h9a4 : 9 * (a : ℤ) ^ 4 ≤ 16 * u ^ 2 := by nlinarith only [h3a2, ha_z]
    have h64a : 9 * (a : ℤ) ^ 4 ≤ 64 * (a : ℤ) := by nlinarith only [h9a4, hu_bound]
    nlinarith only [h64a, ha_z]
  have hle1 : (a : ℤ) ≤ 1 := by
    by_contra hgt
    have h2 : (2 : ℤ) ≤ (a : ℤ) := by omega
    have h4 : (4 : ℤ) ≤ (a : ℤ) ^ 2 := by nlinarith only [h2]
    have h8 : (8 : ℤ) ≤ (a : ℤ) ^ 3 := by nlinarith only [h2, h4]
    nlinarith only [h9a3, h8]
  omega

/-- Any positive definite symmetric 3x3 integer matrix of determinant 3 represents 1. -/
lemma det3_represents_one {G : Sym3} (hG : G.posDef) (hdet : G.det = 3) :
    ∃ x y z : ℤ, G.eval x y z = 1 := by
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ G.eval x y z = (n : ℤ) := by
    refine ⟨G.a.toNat, ?_, 1, 0, 0, Or.inl one_ne_zero, ?_⟩
    · have := hG.1; omega
    · unfold Sym3.eval; have := hG.1; omega
  classical
  let a := Nat.find hex
  have ha_spec := Nat.find_spec hex
  have ha_pos : 0 < a := ha_spec.1
  obtain ⟨x0, y0, z0, hne0, heval0⟩ := ha_spec.2
  have ha_min : ∀ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → (a : ℤ) ≤ G.eval x y z := by
    intro x y z hne
    have hpos := Sym3.eval_pos hG hne
    by_contra hlt
    push Not at hlt
    have hm : (G.eval x y z).toNat < a := by omega
    have hfind := Nat.find_min hex hm
    apply hfind
    exact ⟨by omega, x, y, z, hne, by omega⟩
  let g : ℕ := Int.gcd x0 (Int.gcd y0 z0)
  have hg_ne : g ≠ 0 := by
    intro h0
    have hx : x0 = 0 := (Int.gcd_eq_zero_iff.mp h0).1
    have hyz : Int.gcd y0 z0 = 0 := by
      have := (Int.gcd_eq_zero_iff.mp h0).2
      omega
    have hy : y0 = 0 := (Int.gcd_eq_zero_iff.mp hyz).1
    have hz : z0 = 0 := (Int.gcd_eq_zero_iff.mp hyz).2
    rcases hne0 with h | h | h <;> exact h (by assumption)
  have hgx : (g : ℤ) ∣ x0 := Int.gcd_dvd_left x0 (Int.gcd y0 z0 : ℤ)
  have hgyz : (g : ℤ) ∣ (Int.gcd y0 z0 : ℤ) := Int.gcd_dvd_right x0 (Int.gcd y0 z0 : ℤ)
  have hgy : (g : ℤ) ∣ y0 := dvd_trans hgyz (Int.gcd_dvd_left y0 z0)
  have hgz : (g : ℤ) ∣ z0 := dvd_trans hgyz (Int.gcd_dvd_right y0 z0)
  obtain ⟨x1, hx1⟩ := hgx
  obtain ⟨y1, hy1⟩ := hgy
  obtain ⟨z1, hz1⟩ := hgz
  have hne1 : x1 ≠ 0 ∨ y1 ≠ 0 ∨ z1 ≠ 0 := by
    by_contra h0
    push Not at h0
    obtain ⟨rfl, rfl, rfl⟩ := h0
    simp only [mul_zero] at hx1 hy1 hz1
    rcases hne0 with h | h | h <;> exact h (by assumption)
  have heval_scale : G.eval x0 y0 z0 = (g : ℤ) ^ 2 * G.eval x1 y1 z1 := by
    rw [hx1, hy1, hz1]
    unfold Sym3.eval
    ring
  have hg1 : g = 1 := by
    have hmin1 := ha_min x1 y1 z1 hne1
    have ha_z : (0 : ℤ) < (a : ℤ) := by omega
    have ha_eq : G.eval x0 y0 z0 = (a : ℤ) := heval0
    by_contra hne
    have h2 : (2 : ℤ) ≤ (g : ℤ) := by omega
    have h4 : (4 : ℤ) ≤ (g : ℤ) ^ 2 := by nlinarith only [h2]
    nlinarith only [heval_scale, hmin1, ha_z, ha_eq, h4]
  have hprim : Int.gcd x0 (Int.gcd y0 z0) = 1 := hg1
  obtain ⟨P, hP1, hP2, hP3, hPdet⟩ := extend_primitive_vec hprim
  have hG'pos : (G.conj P).posDef := Sym3.posDef_conj hG (by rw [hPdet]; norm_num)
  have hG'det : (G.conj P).det = 3 := by
    rw [Sym3.det_conj, hPdet, hdet]
    norm_num
  have hG'a : (G.conj P).a = (a : ℤ) := by
    dsimp [Sym3.conj]
    rw [hP1, hP2, hP3]
    exact heval0
  have hG'min : ∀ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) → (a : ℤ) ≤ (G.conj P).eval x y z := by
    intro x y z hne
    rw [Sym3.eval_conj]
    apply ha_min
    by_contra h0
    push Not at h0
    obtain ⟨h1, h2, h3⟩ := h0
    have hPne : P.det ≠ 0 := by rw [hPdet]; norm_num
    have hx : P.det * x = 0 := by
      unfold Mat3.det
      linear_combination (P.m22 * P.m33 - P.m23 * P.m32) * h1 -
        (P.m12 * P.m33 - P.m13 * P.m32) * h2 + (P.m12 * P.m23 - P.m13 * P.m22) * h3
    have hy : P.det * y = 0 := by
      unfold Mat3.det
      linear_combination -(P.m21 * P.m33 - P.m23 * P.m31) * h1 +
        (P.m11 * P.m33 - P.m13 * P.m31) * h2 - (P.m11 * P.m23 - P.m13 * P.m21) * h3
    have hz : P.det * z = 0 := by
      unfold Mat3.det
      linear_combination (P.m21 * P.m32 - P.m22 * P.m31) * h1 -
        (P.m11 * P.m32 - P.m12 * P.m31) * h2 + (P.m11 * P.m22 - P.m12 * P.m21) * h3
    rcases hne with h | h | h
    · exact h ((mul_eq_zero.mp hx).resolve_left hPne)
    · exact h ((mul_eq_zero.mp hy).resolve_left hPne)
    · exact h ((mul_eq_zero.mp hz).resolve_left hPne)
  have ha1 : a = 1 := det3_min_eq_one ha_pos hG'pos hG'det hG'a hG'min
  have heval1 : G.eval x0 y0 z0 = 1 := by
    change G.eval x0 y0 z0 = (a : ℤ) at heval0
    rw [heval0, ha1]
    norm_num
  exact ⟨x0, y0, z0, heval1⟩

/-- The form x^2 + 2*y^2 + 2*y*z + 2*z^2 never represents 5 mod 8. -/
lemma form122_ne_five_mod_eight (x y z : ℤ) :
    (x ^ 2 + 2 * y ^ 2 + 2 * y * z + 2 * z ^ 2) % 8 ≠ 5 := by
  have hx : x ^ 2 % 8 = (x % 4) ^ 2 % 8 := by
    have h := Int.mul_ediv_add_emod x 4
    have : x ^ 2 = 8 * (2 * (x / 4) ^ 2 + (x / 4) * (x % 4)) + (x % 4) ^ 2 := by
      linear_combination (x + (4 * (x / 4) + x % 4)) * h.symm
    omega
  have hyz : (2 * y ^ 2 + 2 * y * z + 2 * z ^ 2) % 8 =
      (2 * (y % 4) ^ 2 + 2 * (y % 4) * (z % 4) + 2 * (z % 4) ^ 2) % 8 := by
    have hy := Int.mul_ediv_add_emod y 4
    have hz := Int.mul_ediv_add_emod z 4
    have : 2 * y ^ 2 + 2 * y * z + 2 * z ^ 2 =
        8 * (4 * (y / 4) ^ 2 + 2 * (y / 4) * (y % 4) + 4 * (y / 4) * (z / 4) +
          (y / 4) * (z % 4) + (y % 4) * (z / 4) + 4 * (z / 4) ^ 2 + 2 * (z / 4) * (z % 4)) +
        (2 * (y % 4) ^ 2 + 2 * (y % 4) * (z % 4) + 2 * (z % 4) ^ 2) := by
      linear_combination (2 * y + 2 * (4 * (y / 4) + y % 4) + 2 * z) * hy.symm +
        (2 * (4 * (y / 4) + y % 4) + 2 * z + 2 * (4 * (z / 4) + z % 4)) * hz.symm
    omega
  have rx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have ry : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  have rz : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  rcases rx with hx0 | hx0 | hx0 | hx0 <;>
  rcases ry with hy0 | hy0 | hy0 | hy0 <;>
  rcases rz with hz0 | hz0 | hz0 | hz0 <;>
  simp [hx0, hy0, hz0] at hx hyz <;> omega

/-- Main classification: every positive definite symmetric 3x3 integer matrix G of determinant 3
with G.a % 8 = 5 is GL3(ℤ)-equivalent to diag(1, 1, 3), hence G.a * G.b - G.d^2 = 3*X^2 + 3*Y^2 + Z^2. -/
lemma det3_adj_rep {G : Sym3} (hG : G.posDef) (hdet : G.det = 3) (ha5 : G.a % 8 = 5) :
    ∃ X Y Z : ℤ, 3 * X ^ 2 + 3 * Y ^ 2 + Z ^ 2 = G.a * G.b - G.d ^ 2 := by
  obtain ⟨x0, y0, z0, heval0⟩ := det3_represents_one hG hdet
  -- (x0, y0, z0) is automatically primitive since G.eval x0 y0 z0 = 1
  have hprim : Int.gcd x0 (Int.gcd y0 z0) = 1 := by
    let g := Int.gcd x0 (Int.gcd y0 z0)
    have hgx : (g : ℤ) ∣ x0 := Int.gcd_dvd_left x0 (Int.gcd y0 z0 : ℤ)
    have hgyz : (g : ℤ) ∣ (Int.gcd y0 z0 : ℤ) := Int.gcd_dvd_right x0 (Int.gcd y0 z0 : ℤ)
    have hgy : (g : ℤ) ∣ y0 := dvd_trans hgyz (Int.gcd_dvd_left y0 z0)
    have hgz : (g : ℤ) ∣ z0 := dvd_trans hgyz (Int.gcd_dvd_right y0 z0)
    obtain ⟨x1, hx1⟩ := hgx
    obtain ⟨y1, hy1⟩ := hgy
    obtain ⟨z1, hz1⟩ := hgz
    have h1 : (g : ℤ) ^ 2 * G.eval x1 y1 z1 = 1 := by
      have : G.eval x0 y0 z0 = (g : ℤ) ^ 2 * G.eval x1 y1 z1 := by
        rw [hx1, hy1, hz1]; unfold Sym3.eval; ring
      linarith
    have hg2 : (g : ℤ) ^ 2 = 1 := by
      have hdvd : (g : ℤ) ^ 2 ∣ 1 := ⟨G.eval x1 y1 z1, h1.symm⟩
      have hne0 : (g : ℤ) ^ 2 ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; norm_num at h1
      have hpos : 0 < (g : ℤ) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne0)
      have hle : (g : ℤ) ^ 2 ≤ 1 := Int.le_of_dvd one_pos hdvd
      omega
    nlinarith
  obtain ⟨P1, hP1a, hP1b, hP1c, hP1det⟩ := extend_primitive_vec hprim
  let G1 := G.conj P1
  have hG1a : G1.a = 1 := by
    dsimp [G1, Sym3.conj]
    rw [hP1a, hP1b, hP1c]
    exact heval0
  have hG1det : G1.det = 3 := by
    dsimp [G1]
    rw [Sym3.det_conj, hP1det, hdet]
    norm_num
  have hG1pos : G1.posDef := Sym3.posDef_conj hG (by rw [hP1det]; norm_num)
  -- Shear to eliminate G1.d and G1.e
  let P2 : Mat3 := ⟨1, -G1.d, -G1.e, 0, 1, 0, 0, 0, 1⟩
  have hP2det : P2.det = 1 := by unfold Mat3.det P2; ring
  let G2 := G1.conj P2
  have hG2a : G2.a = 1 := by dsimp [G2, P2, Sym3.conj, Sym3.eval]; rw [hG1a]; ring
  have hG2d : G2.d = 0 := by dsimp [G2, P2, Sym3.conj, Sym3.bilin]; rw [hG1a]; ring
  have hG2e : G2.e = 0 := by dsimp [G2, P2, Sym3.conj, Sym3.bilin]; rw [hG1a]; ring
  have hG2det : G2.det = 3 := by
    dsimp [G2]; rw [Sym3.det_conj, hP2det, hG1det]; norm_num
  have hG2pos : G2.posDef := Sym3.posDef_conj hG1pos (by rw [hP2det]; norm_num)
  have hBdet : G2.b * G2.c - G2.f ^ 2 = 3 := by
    have : G2.det = G2.a * (G2.b * G2.c - G2.f ^ 2) := by
      unfold Sym3.det; rw [hG2d, hG2e]; ring
    rw [hG2a, one_mul] at this
    linarith
  have hG2b : 0 < G2.b := by
    have := hG2pos.2.1
    rw [hG2a, hG2d] at this
    nlinarith
  obtain ⟨p, q, r, s, hdet2, hA', hB', hAC', hD'⟩ :=
    binary_reduce G2.b.toNat G2.b G2.f G2.c le_rfl hG2b (by omega)
  -- reduced binary form for G2.b, G2.f, G2.c
  set A' := G2.b * p ^ 2 + 2 * G2.f * p * r + G2.c * r ^ 2
  set B' := G2.b * p * q + G2.f * (p * s + q * r) + G2.c * r * s
  set C' := G2.b * q ^ 2 + 2 * G2.f * q * s + G2.c * s ^ 2
  have hD3 : A' * C' - B' ^ 2 = 3 := by linarith only [hD', hBdet]
  have hA'le : A' ≤ 2 := by
    have h1 : 3 * A' ^ 2 ≤ 12 := by nlinarith only [hA', hB', hAC', hD3]
    nlinarith only [h1]
  have hA'cases : A' = 1 ∨ A' = 2 := by omega
  rcases hA'cases with hA1 | hA2
  · have hB0 : B' = 0 := by nlinarith only [hA1, hB']
    have hC3 : C' = 3 := by nlinarith only [hA1, hB0, hD3]
    let P3 : Mat3 := ⟨1, 0, 0, 0, p, q, 0, r, s⟩
    have hP3det : P3.det = 1 := by unfold Mat3.det P3; linear_combination hdet2
    let M := (P1.mul P2).mul P3
    have hMdet : M.det ^ 2 = 1 := by
      dsimp [M]
      rw [Mat3.det_mul, Mat3.det_mul, hP1det, hP2det, hP3det]
      norm_num
    have hconj : G.conj M = ⟨1, 1, 3, 0, 0, 0⟩ := by
      dsimp [M]
      rw [← Sym3.conj_mul, ← Sym3.conj_mul]
      change G2.conj P3 = ⟨1, 1, 3, 0, 0, 0⟩
      simp only [Sym3.conj, Sym3.eval, Sym3.bilin, P3, Sym3.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hG2a]; ring
      · have h_eq : G2.b * p ^ 2 + G2.c * r ^ 2 + 2 * G2.f * p * r = A' := by dsimp [A']; ring
        rw [hG2a, hG2d, hG2e]; linarith only [h_eq, hA1]
      · have h_eq : G2.b * q ^ 2 + G2.c * s ^ 2 + 2 * G2.f * q * s = C' := by dsimp [C']; ring
        rw [hG2a, hG2d, hG2e]; linarith only [h_eq, hC3]
      · rw [hG2a, hG2d, hG2e]; ring
      · rw [hG2a, hG2d, hG2e]; ring
      · have h_eq : G2.b * p * q + G2.c * r * s + G2.f * (p * s + r * q) = B' := by dsimp [B']; ring
        rw [hG2a, hG2d, hG2e]; linarith only [h_eq, hB0]
    exact ⟨M.m31, M.m32, M.m33, diag113_adjugate hMdet hconj⟩
  · -- Impossible: A' = 2 gives B' = ±1, C' = 2, which never represents 5 mod 8
    have hBpm : B' = 1 ∨ B' = -1 := by
      have h1 : B' ^ 2 ≤ 1 := by nlinarith only [hA2, hB']
      have h2 : 2 * C' - B' ^ 2 = 3 := by nlinarith only [hA2, hD3]
      have h3 : B' ^ 2 = 1 := by omega
      have h4 : (B' - 1) * (B' + 1) = 0 := by linear_combination h3
      rcases mul_eq_zero.mp h4 with h | h <;> omega
    have hC2 : C' = 2 := by
      rcases hBpm with h | h <;> nlinarith only [hA2, h, hD3]
    let eps : ℤ := B'
    have heps2 : eps ^ 2 = 1 := by rcases hBpm with h | h <;> simp [eps, h]
    let P3 : Mat3 := ⟨1, 0, 0, 0, p, eps * q, 0, r, eps * s⟩
    have hP3det : P3.det = eps := by unfold Mat3.det P3; linear_combination eps * hdet2
    let M := (P1.mul P2).mul P3
    have hMdet2 : M.det ^ 2 = 1 := by
      dsimp [M]
      rw [Mat3.det_mul, Mat3.det_mul, hP1det, hP2det, hP3det]
      nlinarith only [heps2]
    let v1 := M.det * (M.m22 * M.m33 - M.m23 * M.m32)
    let v2 := M.det * (-(M.m21 * M.m33 - M.m23 * M.m31))
    let v3 := M.det * (M.m21 * M.m32 - M.m22 * M.m31)
    have hMv1 : M.m11 * v1 + M.m12 * v2 + M.m13 * v3 = 1 := by
      have h1 : M.m11 * v1 + M.m12 * v2 + M.m13 * v3 = M.det ^ 2 := by
        dsimp [v1, v2, v3, Mat3.det]; ring
      rw [h1, hMdet2]
    have hMv2 : M.m21 * v1 + M.m22 * v2 + M.m23 * v3 = 0 := by
      dsimp [v1, v2, v3]; ring
    have hMv3 : M.m31 * v1 + M.m32 * v2 + M.m33 * v3 = 0 := by
      dsimp [v1, v2, v3]; ring
    have hGval : (G.conj M).eval v1 v2 v3 = G.a := by
      rw [Sym3.eval_conj, hMv1, hMv2, hMv3]
      unfold Sym3.eval
      ring
    have hconj2 : G.conj M = ⟨1, 2, 2, 0, 0, 1⟩ := by
      dsimp [M]
      rw [← Sym3.conj_mul, ← Sym3.conj_mul]
      change G2.conj P3 = ⟨1, 2, 2, 0, 0, 1⟩
      simp only [Sym3.conj, Sym3.eval, Sym3.bilin, P3, Sym3.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hG2a]; ring
      · have h_eq : G2.b * p ^ 2 + G2.c * r ^ 2 + 2 * G2.f * p * r = A' := by dsimp [A']; ring
        rw [hG2a, hG2d, hG2e]; linarith only [h_eq, hA2]
      · have h_eq : G2.b * (eps * q) ^ 2 + G2.c * (eps * s) ^ 2 + 2 * G2.f * (eps * q) * (eps * s) =
            eps ^ 2 * C' := by dsimp [C']; ring
        rw [hG2a, hG2d, hG2e]
        have h_val : eps ^ 2 * C' = 2 := by rw [heps2, hC2]; norm_num
        linarith only [h_eq, h_val]
      · rw [hG2a, hG2d, hG2e]; ring
      · rw [hG2a, hG2d, hG2e]; ring
      · have h_eq : G2.b * p * (eps * q) + G2.c * r * (eps * s) +
            G2.f * (p * (eps * s) + r * (eps * q)) = eps * B' := by dsimp [B']; ring
        rw [hG2a, hG2d, hG2e]
        have hBB : eps * B' = 1 := by dsimp [eps]; linarith only [heps2]
        linarith only [h_eq, hBB]
    rw [hconj2] at hGval
    have h5 : (v1 ^ 2 + 2 * v2 ^ 2 + 2 * v2 * v3 + 2 * v3 ^ 2) % 8 = 5 := by
      have : v1 ^ 2 + 2 * v2 ^ 2 + 2 * v2 * v3 + 2 * v3 ^ 2 = G.a := by
        unfold Sym3.eval at hGval
        linarith only [hGval]
      rw [this]
      exact ha5
    exact absurd h5 (form122_ne_five_mod_eight v1 v2 v3)


abbrev Det3AdjProp : Prop :=
  ∀ G : Sym3, G.posDef → G.det = 3 → G.a % 8 = 5 →
    ∃ X Y Z : ℤ, 3 * X ^ 2 + 3 * Y ^ 2 + Z ^ 2 = G.a * G.b - G.d ^ 2

abbrev Rep113Prop : Prop :=
  ∀ m : ℕ, m % 3 = 2 → ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = (m : ℤ)

abbrev Rep133Prop : Prop :=
  ∀ m : ℕ, m % 2 = 1 → m % 3 = 1 → ∃ B Y Z : ℤ, B ^ 2 + 3 * Y ^ 2 + 3 * Z ^ 2 = (m : ℤ)

/-- For any odd m ≥ 5 with 3 ∤ m, Dirichlet's theorem gives a prime q > 6*m + 10
with q % 24 = 5 and (m : ℤ) ∣ (q : ℤ) + 3. -/
lemma exists_dirichlet_prime {m : ℕ} (hm5 : 5 ≤ m) (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) :
    ∃ q : ℕ, q.Prime ∧ 6 * m + 10 < q ∧ q % 24 = 5 ∧ (m : ℤ) ∣ (q : ℤ) + 3 := by
  have hcop24m : Nat.Coprime 24 m := by
    rw [show (24 : ℕ) = 2 ^ 3 * 3 by norm_num]
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.pow_left
      exact Nat.Coprime.symm (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hm2))
    · exact (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega)
  let r := Nat.chineseRemainder hcop24m 5 (m - 3)
  have hr24 : r.1 % 24 = 5 := by
    have h := r.2.1
    rw [Nat.ModEq] at h
    omega
  have hrm : r.1 % m = m - 3 := by
    have h := r.2.2
    rw [Nat.ModEq] at h
    have hlt : m - 3 < m := by omega
    rw [Nat.mod_eq_of_lt hlt] at h
    exact h
  have hcop_r24 : r.1.Coprime 24 := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hr24]
    norm_num
  have hcop_rm : r.1.Coprime m := by
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hrm]
    have h3 : Nat.Coprime 3 m :=
      (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (by omega)
    have hsub : Nat.gcd (m - 3) m = Nat.gcd 3 m := by
      have heq : m = 3 + (m - 3) := by omega
      calc Nat.gcd (m - 3) m = Nat.gcd (m - 3) (3 + (m - 3)) := by nth_rw 2 [heq]
        _ = Nat.gcd (m - 3) 3 := Nat.gcd_add_self_right (m - 3) 3
        _ = Nat.gcd 3 (m - 3) := Nat.gcd_comm _ _
        _ = Nat.gcd 3 ((m - 3) + 3) := (Nat.gcd_add_self_right 3 (m - 3)).symm
        _ = Nat.gcd 3 m := by rw [add_comm, ← heq]
    rw [hsub]
    exact h3
  have hcop_r : r.1.Coprime (24 * m) := Nat.Coprime.mul_right hcop_r24 hcop_rm
  obtain ⟨q, hqgt, hqp, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (6 * m + 10) (by omega : 24 * m ≠ 0) hcop_r
  have hq24 : q % 24 = 5 := by
    have h1 : q ≡ r.1 [MOD 24] := Nat.ModEq.of_mul_right m hqmod
    rw [Nat.ModEq] at h1
    omega
  have hqm : q % m = m - 3 := by
    have h1 : q ≡ r.1 [MOD m] := Nat.ModEq.of_mul_left 24 hqmod
    rw [Nat.ModEq] at h1
    omega
  have hdvd : (m : ℤ) ∣ (q : ℤ) + 3 := by
    have hdiv : (q + 3) % m = 0 := by
      rw [Nat.add_mod, hqm]
      have h1 : m - 3 + 3 % m = m := by
        rw [Nat.mod_eq_of_lt (by omega : 3 < m)]
        omega
      rw [h1, Nat.mod_self]
    exact Int.dvd_of_emod_eq_zero (by exact_mod_cast hdiv)
  exact ⟨q, hqp, hqgt, hq24, hdvd⟩

lemma jacobiSym_neg_three_of_odd {m : ℕ} (hm2 : m % 2 = 1) :
    (m % 3 = 1 → jacobiSym (-3) m = 1) ∧ (m % 3 = 2 → jacobiSym (-3) m = -1) := by
  have hodd : Odd m := Nat.odd_iff.mpr hm2
  have hmod : jacobiSym (-3) m = jacobiSym (-3) (m % 12) := by
    have h := jacobiSym.mod_right (-3) hodd
    simpa using h
  have h12 : m % 12 < 12 := Nat.mod_lt _ (by norm_num)
  constructor
  · intro hm3
    rw [hmod]
    have hcases : m % 12 = 1 ∨ m % 12 = 7 := by omega
    rcases hcases with h | h <;> rw [h]
    · exact jacobiSym.one_right (-3)
    · rw [jacobiSym.mod_left]
      change jacobiSym 4 7 = 1
      exact jacobiSym.at_four ⟨3, rfl⟩
  · intro hm3
    rw [hmod]
    have hcases : m % 12 = 5 ∨ m % 12 = 11 := by omega
    rcases hcases with h | h <;> rw [h]
    · rw [jacobiSym.mod_left]
      change jacobiSym 2 5 = -1
      rw [jacobiSym.at_two (show Odd 5 from ⟨2, rfl⟩), ZMod.χ₈_nat_eq_if_mod_eight]
      norm_num
    · rw [jacobiSym.mod_left]
      change jacobiSym (2 * 4) 11 = -1
      rw [jacobiSym.mul_left, jacobiSym.at_two (show Odd 11 from ⟨5, rfl⟩),
        jacobiSym.at_four (show Odd 11 from ⟨5, rfl⟩), ZMod.χ₈_nat_eq_if_mod_eight]
      norm_num

lemma jacobiSym_aux_values {q m : ℕ} (hq24 : q % 24 = 5) (hm2 : m % 2 = 1)
    (hdvd : (m : ℤ) ∣ (q : ℤ) + 3) :
    jacobiSym (-1) q = 1 ∧ jacobiSym 2 q = -1 ∧ jacobiSym 3 q = -1 ∧
      jacobiSym (m : ℤ) q = jacobiSym (-3) m := by
  have hqodd : Odd q := Nat.odd_iff.mpr (by omega)
  have hm_odd : Odd m := Nat.odd_iff.mpr hm2
  have hneg1 : jacobiSym (-1) q = 1 := by
    rw [jacobiSym.at_neg_one hqodd, ZMod.χ₄_nat_one_mod_four (by omega)]
  have h2 : jacobiSym 2 q = -1 := by
    rw [jacobiSym.at_two hqodd, ZMod.χ₈_nat_eq_if_mod_eight]
    have hq8 : q % 8 = 5 := by omega
    have hq2 : q % 2 = 1 := by omega
    simp [hq8, hq2]
  have h3 : jacobiSym 3 q = -1 := by
    change jacobiSym ((3 : ℕ) : ℤ) q = -1
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (show Odd 3 from ⟨1, rfl⟩) (by omega : q % 4 = 1)]
    rw [jacobiSym.mod_left]
    have hq3 : ((q : ℤ) % (3 : ℕ)) = 2 := by omega
    rw [hq3, jacobiSym.at_two (show Odd 3 from ⟨1, rfl⟩), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  have hm_val : jacobiSym (m : ℤ) q = jacobiSym (-3) m := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hm_odd (by omega : q % 4 = 1)]
    apply jacobiSym.mod_left'
    obtain ⟨k, hk⟩ := hdvd
    have : (q : ℤ) = (m : ℤ) * k + (-3) := by linarith
    rw [this, Int.mul_add_emod_self_left]
  exact ⟨hneg1, h2, h3, hm_val⟩

/-- From jacobiSym c q = 1 for prime q, get a : ℤ with q ∣ a^2 - c. -/
lemma exists_sq_sub_dvd_of_jacobiSym_eq_one {q : ℕ} (hq : q.Prime) {c : ℤ}
    (hJ : jacobiSym c q = 1) : ∃ a : ℤ, (q : ℤ) ∣ a ^ 2 - c := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hr⟩ := ZMod.isSquare_of_jacobiSym_eq_one hJ
  refine ⟨(r.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hr' : ((r.val : ℕ) : ZMod q) = r := ZMod.natCast_zmod_val r
  rw [hr', sq, ← hr, sub_self]

/-- Unified Ankeny construction for x^2 + y^2 + 3*z^2 = M when ∃ prime q > 3*M with
q % 8 = 5, M ∣ q + 3, and jacobiSym (-3 * M) q = 1. -/
lemma exists_113_of_prime (hdet3 : Det3AdjProp) {M q : ℕ} (hM : 0 < M)
    (hq : q.Prime) (hqgt : 3 * M < q) (hq8 : q % 8 = 5)
    (hdvdM : (M : ℤ) ∣ (q : ℤ) + 3) (hJ : jacobiSym (-(3 * (M : ℤ))) q = 1) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = (M : ℤ) := by
  obtain ⟨a, ha⟩ := exists_sq_sub_dvd_of_jacobiSym_eq_one hq hJ
  have ha' : (q : ℤ) ∣ a ^ 2 + 3 * (M : ℤ) := by
    convert ha using 1; ring
  have hq_not_dvd_a : ¬ ((q : ℤ) ∣ a) := by
    intro hqa
    have hq3M : (q : ℤ) ∣ 3 * (M : ℤ) := by
      have h1 : (q : ℤ) ∣ a ^ 2 := dvd_pow hqa (by norm_num)
      have h2 := dvd_sub ha' h1
      have h3 : a ^ 2 + 3 * (M : ℤ) - a ^ 2 = 3 * (M : ℤ) := by ring
      rwa [h3] at h2
    have hle := Int.le_of_dvd (by omega : (0 : ℤ) < 3 * (M : ℤ)) hq3M
    omega
  have hcop_qa : Int.gcd a (q : ℤ) = 1 := by
    have h1 : Nat.Coprime q a.natAbs :=
      (Nat.Prime.coprime_iff_not_dvd hq).mpr (fun hdiv => hq_not_dvd_a (Int.natCast_dvd.mpr hdiv))
    have h2 : a.natAbs.gcd q = 1 := Nat.Coprime.symm h1
    simpa [Int.gcd] using h2
  have hbez := Int.gcd_eq_gcd_ab a (q : ℤ)
  rw [hcop_qa] at hbez
  let b : ℤ := -3 * Int.gcdA a (q : ℤ)
  have hab : (q : ℤ) ∣ a * b + 3 := by
    refine ⟨3 * Int.gcdB a (q : ℤ), ?_⟩
    dsimp [b]
    linear_combination 3 * hbez
  obtain ⟨g22, hg22⟩ := ha'
  obtain ⟨g23, hg23⟩ := hab
  have hdiv_M : (M : ℤ) ∣ (M : ℤ) * b ^ 2 + 3 + (q : ℤ) := by
    have h1 : (M : ℤ) ∣ (M : ℤ) * b ^ 2 := dvd_mul_right _ _
    have h2 := dvd_add h1 hdvdM
    have h3 : (M : ℤ) * b ^ 2 + ((q : ℤ) + 3) = (M : ℤ) * b ^ 2 + 3 + (q : ℤ) := by ring
    rwa [h3] at h2
  have hdiv_q : (q : ℤ) ∣ (M : ℤ) * b ^ 2 + 3 + (q : ℤ) := by
    have h3 : (q : ℤ) ∣ 3 * ((M : ℤ) * b ^ 2 + 3 + (q : ℤ)) := by
      have hid : 3 * ((M : ℤ) * b ^ 2 + 3 + (q : ℤ)) =
          (a ^ 2 + 3 * (M : ℤ)) * b ^ 2 + (3 - a * b) * (a * b + 3) + 3 * (q : ℤ) := by ring
      rw [hid, hg22, hg23]
      exact ⟨g22 * b ^ 2 + (3 - a * b) * g23 + 3, by ring⟩
    have hcop_q3 : IsCoprime (q : ℤ) 3 := by
      have h3q : Nat.Coprime q 3 :=
        (Nat.Prime.coprime_iff_not_dvd hq).mpr (by intro h; have := Nat.le_of_dvd (by norm_num) h; omega)
      exact_mod_cast h3q.isCoprime
    exact hcop_q3.dvd_of_dvd_mul_left h3
  have hcop_qM : IsCoprime (q : ℤ) (M : ℤ) := by
    have hqM : Nat.Coprime q M :=
      (Nat.Prime.coprime_iff_not_dvd hq).mpr (by intro h; have := Nat.le_of_dvd hM h; omega)
    exact_mod_cast hqM.isCoprime
  have hdiv_qM : ((q : ℤ) * (M : ℤ)) ∣ (M : ℤ) * b ^ 2 + 3 + (q : ℤ) :=
    hcop_qM.mul_dvd hdiv_q hdiv_M
  obtain ⟨g33, hg33⟩ := hdiv_qM
  let G : Sym3 := ⟨q, g22, g33, a, b, g23⟩
  have hGab : G.a * G.b - G.d ^ 2 = 3 * (M : ℤ) := by
    dsimp [G]; linarith
  have hGdet : G.det = 3 := by
    have hqMne : (q : ℤ) * (M : ℤ) ≠ 0 := by
      have : (0 : ℤ) < q := by omega
      have : (0 : ℤ) < M := by omega
      positivity
    have hmul : (q : ℤ) * (M : ℤ) * G.det = (q : ℤ) * (M : ℤ) * 3 := by
      dsimp [G, Sym3.det]
      linear_combination
        -(3 * (M : ℤ)) * hg33 +
        ((M : ℤ) * b ^ 2 - (q : ℤ) * (M : ℤ) * g33) * hg22 +
        ((M : ℤ) * (q : ℤ) * g23 - (M : ℤ) * (a * b - 3)) * hg23
    exact mul_left_cancel₀ hqMne hmul
  have hGpos : G.posDef := ⟨by dsimp [G]; omega, by rw [hGab]; omega, by rw [hGdet]; norm_num⟩
  have hGa5 : G.a % 8 = 5 := by dsimp [G]; omega
  obtain ⟨X, Y, Z, hXYZ⟩ := hdet3 G hGpos hGdet hGa5
  rw [hGab] at hXYZ
  have hZ3 : 3 ∣ Z := by
    have hZ2 : Z ^ 2 % 3 = 0 := by omega
    have hz : Z % 3 = 0 ∨ Z % 3 = 1 ∨ Z % 3 = 2 := by omega
    have hz2 : Z ^ 2 % 3 = (Z % 3) ^ 2 % 3 := by
      have h := Int.mul_ediv_add_emod Z 3
      have : Z ^ 2 = 3 * (3 * (Z / 3) ^ 2 + 2 * (Z / 3) * (Z % 3)) + (Z % 3) ^ 2 := by
        linear_combination (Z + (3 * (Z / 3) + Z % 3)) * h.symm
      omega
    rcases hz with h | h | h
    · exact Int.dvd_of_emod_eq_zero h
    · simp [h] at hz2; omega
    · simp [h] at hz2; omega
  obtain ⟨z, rfl⟩ := hZ3
  refine ⟨X, Y, z, ?_⟩
  linarith

/-- Every natural number m ≡ 2 (mod 3) is of the form x^2 + y^2 + 3*z^2. -/
lemma exists_113_of_mod_three_eq_two (hdet3 : Det3AdjProp) (n : ℕ) :
    ∀ m : ℕ, m ≤ n → m % 3 = 2 → ∃ x y z : ℤ, x ^ 2 + y ^ 2 + 3 * z ^ 2 = (m : ℤ) := by
  induction n with
  | zero =>
    intro m hm h3; omega
  | succ n ih =>
    intro m hm h3
    by_cases h4 : m % 4 = 0
    · obtain ⟨x, y, z, hxyz⟩ := ih (m / 4) (by omega) (by omega)
      refine ⟨2 * x, 2 * y, 2 * z, ?_⟩
      have hm4 : (m : ℤ) = 4 * ((m / 4 : ℕ) : ℤ) := by omega
      linarith
    · by_cases h2 : m % 2 = 1
      · by_cases hm5 : 5 ≤ m
        · obtain ⟨q, hqp, hqgt, hq24, hdvd⟩ := exists_dirichlet_prime hm5 h2 (by omega)
          obtain ⟨hneg1, _, h3q, hmq⟩ := jacobiSym_aux_values hq24 h2 hdvd
          have hJm3 : jacobiSym (-3) m = -1 := (jacobiSym_neg_three_of_odd h2).2 h3
          have hJ : jacobiSym (-(3 * (m : ℤ))) q = 1 := by
            have hid : -(3 * (m : ℤ)) = (-1) * (3 * (m : ℤ)) := by ring
            rw [hid, jacobiSym.mul_left, jacobiSym.mul_left, hneg1, h3q, hmq, hJm3]
            norm_num
          exact exists_113_of_prime hdet3 (by omega) hqp (by omega) (by omega) hdvd hJ
        · have hm2 : m = 2 := by omega
          subst hm2
          exact ⟨1, 1, 0, by norm_num⟩
      · let m0 := m / 2
        have hm0_odd : m0 % 2 = 1 := by omega
        have hm0_3 : m0 % 3 = 1 := by omega
        by_cases hm0_5 : 5 ≤ m0
        · obtain ⟨q, hqp, hqgt, hq24, hdvd0⟩ := exists_dirichlet_prime hm0_5 hm0_odd (by omega)
          obtain ⟨hneg1, h2q, h3q, hmq⟩ := jacobiSym_aux_values hq24 hm0_odd hdvd0
          have hJm3 : jacobiSym (-3) m0 = 1 := (jacobiSym_neg_three_of_odd hm0_odd).1 hm0_3
          have hdvd_m : (m : ℤ) ∣ (q : ℤ) + 3 := by
            have h2dvd : (2 : ℤ) ∣ (q : ℤ) + 3 := by omega
            have hcop : IsCoprime (2 : ℤ) (m0 : ℤ) := by
              have : Nat.Coprime 2 m0 := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm0_odd)
              exact_mod_cast this.isCoprime
            have hmul := hcop.mul_dvd h2dvd hdvd0
            have : (m : ℤ) = 2 * (m0 : ℤ) := by omega
            rwa [this]
          have hJ : jacobiSym (-(3 * (m : ℤ))) q = 1 := by
            have hid : -(3 * (m : ℤ)) = (-1) * (2 * (3 * (m0 : ℤ))) := by omega
            rw [hid, jacobiSym.mul_left, jacobiSym.mul_left, jacobiSym.mul_left,
              hneg1, h2q, h3q, hmq, hJm3]
            norm_num
          exact exists_113_of_prime hdet3 (by omega) hqp (by omega) (by omega) hdvd_m hJ
        · have hm0_1 : m0 = 1 := by omega
          have hm2 : m = 2 := by omega
          subst hm2
          exact ⟨1, 1, 0, by norm_num⟩

/-- Every odd natural number m ≡ 1 (mod 3) is of the form B^2 + 3*Y^2 + 3*Z^2. -/
lemma exists_133_of_odd_mod_three_eq_one (hdet3 : Det3AdjProp) {m : ℕ}
    (hm2 : m % 2 = 1) (hm3 : m % 3 = 1) :
    ∃ B Y Z : ℤ, B ^ 2 + 3 * Y ^ 2 + 3 * Z ^ 2 = (m : ℤ) := by
  by_cases hm5 : 5 ≤ m
  · obtain ⟨q, hqp, hqgt, hq24, hdvd⟩ := exists_dirichlet_prime hm5 hm2 (by omega)
    obtain ⟨hneg1, _, _, hmq⟩ := jacobiSym_aux_values hq24 hm2 hdvd
    have hJm3 : jacobiSym (-3) m = 1 := (jacobiSym_neg_three_of_odd hm2).1 hm3
    have hJ : jacobiSym (-(m : ℤ)) q = 1 := by
      have hid : -(m : ℤ) = (-1) * (m : ℤ) := by ring
      rw [hid, jacobiSym.mul_left, hneg1, hmq, hJm3]
      norm_num
    obtain ⟨a, ha⟩ := exists_sq_sub_dvd_of_jacobiSym_eq_one hqp hJ
    have ha' : (q : ℤ) ∣ a ^ 2 + (m : ℤ) := by convert ha using 1; ring
    have hq_not_dvd_a : ¬ ((q : ℤ) ∣ a) := by
      intro hqa
      have hqm : (q : ℤ) ∣ (m : ℤ) := by
        have h1 : (q : ℤ) ∣ a ^ 2 := dvd_pow hqa (by norm_num)
        have h2 := dvd_sub ha' h1
        have h3 : a ^ 2 + (m : ℤ) - a ^ 2 = (m : ℤ) := by ring
        rwa [h3] at h2
      have hle := Int.le_of_dvd (by omega : (0 : ℤ) < (m : ℤ)) hqm
      omega
    have hcop_qa : Int.gcd a (q : ℤ) = 1 := by
      have h1 : Nat.Coprime q a.natAbs :=
        (Nat.Prime.coprime_iff_not_dvd hqp).mpr (fun hdiv => hq_not_dvd_a (Int.natCast_dvd.mpr hdiv))
      have h2 : a.natAbs.gcd q = 1 := Nat.Coprime.symm h1
      simpa [Int.gcd] using h2
    have hbez := Int.gcd_eq_gcd_ab a (q : ℤ)
    rw [hcop_qa] at hbez
    let b : ℤ := -3 * Int.gcdA a (q : ℤ)
    have hab : (q : ℤ) ∣ a * b + 3 := by
      refine ⟨3 * Int.gcdB a (q : ℤ), ?_⟩
      dsimp [b]
      linear_combination 3 * hbez
    obtain ⟨g22, hg22⟩ := ha'
    obtain ⟨g23, hg23⟩ := hab
    have hdiv_m : (m : ℤ) ∣ (m : ℤ) * b ^ 2 + 9 + 3 * (q : ℤ) := by
      have h1 : (m : ℤ) ∣ (m : ℤ) * b ^ 2 := dvd_mul_right _ _
      have h2 : (m : ℤ) ∣ 3 * ((q : ℤ) + 3) := dvd_mul_of_dvd_right hdvd 3
      have h3 := dvd_add h1 h2
      have h4 : (m : ℤ) * b ^ 2 + 3 * ((q : ℤ) + 3) = (m : ℤ) * b ^ 2 + 9 + 3 * (q : ℤ) := by ring
      rwa [h4] at h3
    have hdiv_q : (q : ℤ) ∣ (m : ℤ) * b ^ 2 + 9 + 3 * (q : ℤ) := by
      have hid : (m : ℤ) * b ^ 2 + 9 + 3 * (q : ℤ) =
          (a ^ 2 + (m : ℤ)) * b ^ 2 + (3 - a * b) * (a * b + 3) + 3 * (q : ℤ) := by ring
      rw [hid, hg22, hg23]
      exact ⟨g22 * b ^ 2 + (3 - a * b) * g23 + 3, by ring⟩
    have hcop_qm : IsCoprime (q : ℤ) (m : ℤ) := by
      have hqm : Nat.Coprime q m :=
        (Nat.Prime.coprime_iff_not_dvd hqp).mpr (by intro h; have := Nat.le_of_dvd (by omega) h; omega)
      exact_mod_cast hqm.isCoprime
    have hdiv_qm : ((q : ℤ) * (m : ℤ)) ∣ (m : ℤ) * b ^ 2 + 9 + 3 * (q : ℤ) :=
      hcop_qm.mul_dvd hdiv_q hdiv_m
    obtain ⟨g33, hg33⟩ := hdiv_qm
    let G : Sym3 := ⟨q, g22, g33, a, b, g23⟩
    have hGab : G.a * G.b - G.d ^ 2 = (m : ℤ) := by dsimp [G]; linarith
    have hGdet : G.det = 3 := by
      have hqmne : (q : ℤ) * (m : ℤ) ≠ 0 := by
        have : (0 : ℤ) < q := by omega
        have : (0 : ℤ) < m := by omega
        positivity
      have hmul : (q : ℤ) * (m : ℤ) * G.det = (q : ℤ) * (m : ℤ) * 3 := by
        dsimp [G, Sym3.det]
        linear_combination
          -(m : ℤ) * hg33 +
          ((m : ℤ) * b ^ 2 - (q : ℤ) * (m : ℤ) * g33) * hg22 +
          ((m : ℤ) * (q : ℤ) * g23 - (m : ℤ) * (a * b - 3)) * hg23
      exact mul_left_cancel₀ hqmne hmul
    have hGpos : G.posDef := ⟨by dsimp [G]; omega, by rw [hGab]; omega, by rw [hGdet]; norm_num⟩
    have hGa5 : G.a % 8 = 5 := by dsimp [G]; omega
    obtain ⟨X, Y, Z, hXYZ⟩ := hdet3 G hGpos hGdet hGa5
    rw [hGab] at hXYZ
    exact ⟨Z, X, Y, by linarith⟩
  · have hm1 : m = 1 := by omega
    subst hm1
    exact ⟨1, 0, 0, by norm_num⟩
/-- Largest odd integer A not divisible by 3 with A^2 < 2*n (for n ≥ 7). -/
def chooseA (n : ℕ) : ℕ :=
  let k := Nat.sqrt (2 * n - 1)
  if k % 6 = 1 ∨ k % 6 = 5 then k
  else if (k - 1) % 6 = 1 ∨ (k - 1) % 6 = 5 then k - 1
  else if (k - 2) % 6 = 1 ∨ (k - 2) % 6 = 5 then k - 2
  else k - 3

lemma chooseA_spec {n : ℕ} (hn : 7 ≤ n) :
    let A := chooseA n
    (A % 6 = 1 ∨ A % 6 = 5) ∧ A ^ 2 < 2 * n ∧
    (A % 6 = 5 → 2 * n ≤ (A + 2) ^ 2) ∧
    (A % 6 = 1 → 2 * n ≤ (A + 4) ^ 2) := by
  have hk : 3 ≤ Nat.sqrt (2 * n - 1) := by
    rw [Nat.le_sqrt]; omega
  have hsq_le : Nat.sqrt (2 * n - 1) ^ 2 < 2 * n := by
    have := Nat.sqrt_le' (2 * n - 1); omega
  have hsq_gt : 2 * n ≤ (Nat.sqrt (2 * n - 1) + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt' (2 * n - 1)
    rw [Nat.succ_eq_add_one] at this
    omega
  dsimp only [chooseA]
  set k := Nat.sqrt (2 * n - 1)
  split_ifs with h1 h2 h3
  · refine ⟨h1, hsq_le, fun _ => by nlinarith, fun _ => by nlinarith⟩
  · have hle1 : (k - 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hadd2 : k - 1 + 2 = k + 1 := by omega
    have hadd4 : k - 1 + 4 = k + 3 := by omega
    refine ⟨h2, by omega, fun _ => by rw [hadd2]; exact hsq_gt,
      fun _ => by rw [hadd4]; nlinarith⟩
  · have hle2 : (k - 2) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h1' : (k - 2) % 6 = 1 := by omega
    have hadd4 : k - 2 + 4 = k + 2 := by omega
    refine ⟨Or.inl h1', by omega, fun h5 => by omega, fun _ => by rw [hadd4]; nlinarith⟩
  · have hle3 : (k - 3) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h6 : (k - 3) % 6 = 1 := by omega
    have hadd4 : k - 3 + 4 = k + 1 := by omega
    refine ⟨Or.inl h6, by omega, fun h5 => by omega, fun _ => by rw [hadd4]; exact hsq_gt⟩

/-- Helper for Case A: given n ≡ 5 (mod 6) and n ≠ 11 with z0 ≤ 11 and analytic bound failing,
provide explicit (w, x, y, z) with w^2 + x^2 + 3*y^2 + 3*z^2 = n and FQuart > 0. -/
lemma small_case_A {n z0 : ℕ} (hn6 : n % 6 = 5) (hne11 : n ≠ 11)
    (hz1 : 1 ≤ z0) (hz11 : z0 ≤ 11)
    (hle : 3 * z0 ^ 2 ≤ n) (hgt : n < 3 * (z0 + 1) ^ 2)
    (hineq : (n : ℤ) ^ 2 - 8 * (n : ℤ) * ((n : ℤ) - 3 * (z0 : ℤ) ^ 2) +
      8 * ((n : ℤ) - 3 * (z0 : ℤ) ^ 2) ^ 2 ≤ 0) :
    ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = (n : ℤ) ∧ 0 < FQuart w x y z := by
  interval_cases z0 <;> norm_num at hineq hle hgt
  · have : n = 5 := by omega
    subst this; exact ⟨1, 1, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
  · have hcases : n = 17 ∨ n = 23 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨1, 4, 0, 0, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨1, 4, 1, 1, by norm_num, by unfold FQuart; norm_num⟩
  · have hlo : 35 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 29 := by omega
      have hge : (27 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith only [hineq, this, hge]
    have hcases : n = 35 ∨ n = 41 ∨ n = 47 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨2, 5, 1, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨2, 5, 0, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨2, 4, 0, 3, by norm_num, by unfold FQuart; norm_num⟩
  · have hlo : 59 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 53 := by omega
      have hge : (48 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith only [hineq, this, hge]
    have hcases : n = 59 ∨ n = 65 ∨ n = 71 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨2, 7, 1, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨1, 8, 0, 0, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨2, 8, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
  · have hlo : 89 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 83 := by omega
      have hge : (75 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith only [hineq, this, hge]
    have hcases : n = 89 ∨ n = 95 ∨ n = 101 ∨ n = 107 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨1, 8, 2, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨2, 8, 0, 3, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨1, 10, 0, 0, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨2, 10, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
  · have hlo : 131 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 125 := by omega
      have hge : (108 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith only [hineq, this, hge]
    have hcases : n = 131 ∨ n = 137 ∨ n = 143 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨2, 11, 1, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨4, 11, 0, 0, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨4, 11, 1, 1, by norm_num, by unfold FQuart; norm_num⟩
  · have hlo : 173 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 167 := by omega
      have hge : (147 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith only [hineq, this, hge]
    have hcases : n = 173 ∨ n = 179 ∨ n = 185 ∨ n = 191 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · exact ⟨2, 13, 0, 0, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨2, 13, 1, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨4, 13, 0, 0, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨4, 13, 1, 1, by norm_num, by unfold FQuart; norm_num⟩
  · have hlo : 227 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 221 := by omega
      have hge : (192 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith only [hineq, this, hge]
    have hcases : n = 227 ∨ n = 233 ∨ n = 239 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨5, 14, 1, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨5, 14, 0, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨4, 14, 0, 3, by norm_num, by unfold FQuart; norm_num⟩
  · have hlo : 287 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 281 := by omega
      have hge : (243 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith only [hineq, this, hge]
    have hcases : n = 287 ∨ n = 293 ∨ n = 299 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨5, 16, 1, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨2, 17, 0, 0, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨2, 17, 1, 1, by norm_num, by unfold FQuart; norm_num⟩
  · have hlo : 353 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 347 := by omega
      have hge : (300 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith only [hineq, this, hge]
    have hcases : n = 353 ∨ n = 359 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨7, 17, 1, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨4, 17, 3, 3, by norm_num, by unfold FQuart; norm_num⟩
  · have hlo : 431 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 425 := by omega
      have hge : (363 : ℤ) ≤ (n : ℤ) := by omega
      nlinarith only [hineq, this, hge]
    have : n = 431 := by omega
    subst this; exact ⟨5, 20, 1, 1, by norm_num, by unfold FQuart; norm_num⟩

/-- For every n ≡ 5 (mod 6) with n ≠ 11, find w, x, y, z with w^2 + x^2 + 3*y^2 + 3*z^2 = n and FQuart > 0. -/
lemma exists_wxyz_FQuart_pos (h113 : Rep113Prop) {n : ℕ} (hn6 : n % 6 = 5) (hne11 : n ≠ 11) :
    ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = (n : ℤ) ∧ 0 < FQuart w x y z := by
  set z0 : ℕ := Nat.sqrt (n / 3)
  have hz1 : 1 ≤ z0 := by rw [Nat.le_sqrt]; omega
  have hz_le : 3 * z0 ^ 2 ≤ n := by
    have h := Nat.sqrt_le' (n / 3)
    change z0 ^ 2 ≤ n / 3 at h
    omega
  have hz_gt : n < 3 * (z0 + 1) ^ 2 := by
    have h := Nat.lt_succ_sqrt' (n / 3)
    rw [Nat.succ_eq_add_one] at h
    change n / 3 < (z0 + 1) ^ 2 at h
    omega
  set m : ℕ := n - 3 * z0 ^ 2
  have hm_eq : (m : ℤ) = (n : ℤ) - 3 * (z0 : ℤ) ^ 2 := by
    have : 3 * z0 ^ 2 ≤ n := hz_le
    dsimp [m]
    zify [this]
  by_cases hineq : (0 : ℤ) < (n : ℤ) ^ 2 - 8 * (n : ℤ) * (m : ℤ) + 8 * (m : ℤ) ^ 2
  · have hm3 : m % 3 = 2 := by omega
    obtain ⟨w, x, y, hwxy⟩ := h113 m hm3
    refine ⟨w, x, y, (z0 : ℤ), by linarith, ?_⟩
    have h6Z : 2 * (m : ℤ) ≤ 6 * (3 * (z0 : ℤ) ^ 2) := by
      have h1 : (n : ℤ) < 3 * ((z0 : ℤ) + 1) ^ 2 := by exact_mod_cast hz_gt
      have h2 : (1 : ℤ) ≤ (z0 : ℤ) := by exact_mod_cast hz1
      nlinarith only [h1, h2, hm_eq]
    have hsq_nonneg : 0 ≤ 2 * (w ^ 2 - x ^ 2) ^ 2 := by positivity
    have hst : 0 ≤ (w ^ 2 + x ^ 2) * (6 * (3 * (z0 : ℤ) ^ 2) - 2 * (m : ℤ)) :=
      mul_nonneg (by positivity) (by linarith only [h6Z])
    have hid : FQuart w x y (z0 : ℤ) - ((n : ℤ) ^ 2 - 8 * (n : ℤ) * (m : ℤ) + 8 * (m : ℤ) ^ 2) =
        2 * (w ^ 2 - x ^ 2) ^ 2 +
        (w ^ 2 + x ^ 2) * (6 * (3 * (z0 : ℤ) ^ 2) - 2 * (m : ℤ)) := by
      have hn_eq : (n : ℤ) = 3 * (z0 : ℤ) ^ 2 + (m : ℤ) := by linarith only [hm_eq]
      rw [hn_eq, ← hwxy]
      unfold FQuart
      ring
    linarith only [hineq, hsq_nonneg, hst, hid]
  · push Not at hineq
    have hz11 : z0 ≤ 11 := by
      by_contra h12
      push Not at h12
      have hm_le : (m : ℤ) ≤ 6 * (z0 : ℤ) + 2 := by
        have h1 : (n : ℤ) < 3 * ((z0 : ℤ) + 1) ^ 2 := by exact_mod_cast hz_gt
        nlinarith only [h1, hm_eq]
      have hrew : (n : ℤ) ^ 2 - 8 * (n : ℤ) * (m : ℤ) + 8 * (m : ℤ) ^ 2 =
          9 * (z0 : ℤ) ^ 4 - 18 * (z0 : ℤ) ^ 2 * (m : ℤ) + (m : ℤ) ^ 2 := by
        have hn_eq : (n : ℤ) = 3 * (z0 : ℤ) ^ 2 + (m : ℤ) := by linarith only [hm_eq]
        rw [hn_eq]
        ring
      rw [hrew] at hineq
      by_cases hz13 : 13 ≤ z0
      · have hz13' : (13 : ℤ) ≤ (z0 : ℤ) := by exact_mod_cast hz13
        have h1 : 0 < (z0 : ℤ) ^ 2 - 12 * (z0 : ℤ) - 4 := by nlinarith only [hz13']
        have h2 : 18 * (z0 : ℤ) ^ 2 * (m : ℤ) ≤ 18 * (z0 : ℤ) ^ 2 * (6 * (z0 : ℤ) + 2) := by
          nlinarith only [hm_le, hz13']
        have h3 : (0 : ℤ) ≤ (m : ℤ) ^ 2 := sq_nonneg _
        nlinarith only [hineq, h1, h2, h3, hz13']
      · have hz12 : z0 = 12 := by omega
        rw [hz12] at hineq hm_le
        norm_num at hineq hm_le
        nlinarith only [hineq, hm_le]
    rw [hm_eq] at hineq
    exact small_case_A hn6 hne11 hz1 hz11 hz_le hz_gt hineq

/-- Helper for Case B: handle the 11 small values of A where 2*A^4 - 4*n*A^2 + n^2 ≤ 0. -/
lemma small_case_B {n A : ℕ} (hn6 : n % 6 = 1)
    (hA5 : A % 6 = 5 → 2 * n ≤ (A + 2) ^ 2)
    (hA1 : A % 6 = 1 → 2 * n ≤ (A + 4) ^ 2)
    (hA_in : A = 5 ∨ A = 7 ∨ A = 11 ∨ A = 13 ∨ A = 17 ∨ A = 19 ∨ A = 23 ∨ A = 25 ∨ A = 31 ∨ A = 37 ∨ A = 43)
    (hAlt : A ^ 2 < 2 * n)
    (hineq : 2 * (A : ℤ) ^ 4 - 4 * (n : ℤ) * (A : ℤ) ^ 2 + (n : ℤ) ^ 2 ≤ 0) :
    ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = (n : ℤ) ∧ FQuart w x y z < 0 := by
  rcases hA_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hineq hAlt
  · have hhi := hA5 rfl
    have hlo : 19 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 13 := by omega
      nlinarith only [hineq, this]
    have : n = 19 := by omega
    subst this; exact ⟨2, 3, 1, 1, by norm_num, by unfold FQuart; norm_num⟩
  · have hhi := hA1 rfl
    have hlo : 31 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 25 := by omega
      nlinarith only [hineq, this]
    have hcases : n = 31 ∨ n = 37 ∨ n = 43 ∨ n = 49 ∨ n = 55 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact ⟨3, 4, 1, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨3, 5, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨0, 2, 2, 3, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨3, 5, 1, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨4, 6, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
  · have hhi := hA5 rfl
    have hlo : 73 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 67 := by omega
      nlinarith only [hineq, this]
    have hcases : n = 73 ∨ n = 79 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨5, 6, 0, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨4, 6, 0, 3, by norm_num, by unfold FQuart; norm_num⟩
  · have hhi := hA1 rfl
    have hlo : 103 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 97 := by omega
      nlinarith only [hineq, this]
    have hcases : n = 103 ∨ n = 109 ∨ n = 115 ∨ n = 121 ∨ n = 127 ∨ n = 133 ∨ n = 139 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨6, 8, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨5, 9, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨6, 8, 1, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨5, 9, 1, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨6, 8, 0, 3, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨7, 9, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨6, 10, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
  · have hhi := hA5 rfl
    have hlo : 175 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 169 := by omega
      nlinarith only [hineq, this]
    have : n = 175 := by omega
    subst this; exact ⟨5, 12, 1, 1, by norm_num, by unfold FQuart; norm_num⟩
  · have hhi := hA1 rfl
    have hlo : 217 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 211 := by omega
      nlinarith only [hineq, this]
    have hcases : n = 217 ∨ n = 223 ∨ n = 229 ∨ n = 235 ∨ n = 241 ∨ n = 247 ∨ n = 253 ∨ n = 259 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨6, 13, 0, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨8, 12, 1, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨6, 13, 2, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨6, 14, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨9, 11, 2, 3, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨10, 12, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨9, 13, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨10, 12, 1, 2, by norm_num, by unfold FQuart; norm_num⟩
  · have hhi := hA5 rfl
    have : (n : ℤ) ≤ 307 := by omega
    nlinarith only [hineq, this]
  · have hhi := hA1 rfl
    have hlo : 367 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 361 := by omega
      nlinarith only [hineq, this]
    have hcases : n = 367 ∨ n = 373 ∨ n = 379 ∨ n = 385 ∨ n = 391 ∨ n = 397 ∨ n = 403 ∨ n = 409 ∨ n = 415 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨12, 14, 0, 3, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨9, 17, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨12, 14, 2, 3, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨9, 17, 1, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨8, 18, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨13, 15, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨12, 16, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨13, 15, 1, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨12, 16, 1, 2, by norm_num, by unfold FQuart; norm_num⟩
  · have hhi := hA1 rfl
    have hlo : 565 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 559 := by omega
      nlinarith only [hineq, this]
    have hcases : n = 565 ∨ n = 571 ∨ n = 577 ∨ n = 583 ∨ n = 589 ∨ n = 595 ∨ n = 601 ∨ n = 607 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨11, 21, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨12, 20, 0, 3, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨11, 21, 1, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨16, 18, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨15, 19, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨16, 18, 1, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨15, 19, 1, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨16, 18, 0, 3, by norm_num, by unfold FQuart; norm_num⟩
  · have hhi := hA1 rfl
    have hlo : 805 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 799 := by omega
      nlinarith only [hineq, this]
    have hcases : n = 805 ∨ n = 811 ∨ n = 817 ∨ n = 823 ∨ n = 829 ∨ n = 835 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨19, 21, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨18, 22, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨19, 21, 1, 2, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨12, 26, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨19, 21, 0, 3, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨16, 24, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
  · have hhi := hA1 rfl
    have hlo : 1087 ≤ n := by
      by_contra hlt; have : (n : ℤ) ≤ 1081 := by omega
      nlinarith only [hineq, this]
    have hcases : n = 1087 ∨ n = 1093 ∨ n = 1099 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨22, 24, 0, 3, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨19, 27, 0, 1, by norm_num, by unfold FQuart; norm_num⟩
    · exact ⟨14, 30, 0, 1, by norm_num, by unfold FQuart; norm_num⟩

/-- For every n ≡ 1 (mod 6) with n ≥ 7, find w, x, y, z with w^2 + x^2 + 3*y^2 + 3*z^2 = n and FQuart < 0. -/
lemma exists_wxyz_FQuart_neg (h133 : Rep133Prop) {n : ℕ} (hn7 : 7 ≤ n) (hn6 : n % 6 = 1) :
    ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = (n : ℤ) ∧ FQuart w x y z < 0 := by
  by_cases hn7eq : n = 7
  · subst hn7eq
    exact ⟨1, 0, 1, 1, by norm_num, by unfold FQuart; norm_num⟩
  have hn13 : 13 ≤ n := by omega
  obtain ⟨hA6, hAlt, hA5, hA1⟩ := chooseA_spec hn7
  set A := chooseA n
  have hAge5 : 5 ≤ A := by
    by_contra hlt5
    push Not at hlt5
    have hAeq1 : A = 1 := by omega
    have := hA1 (by omega)
    rw [hAeq1] at this
    omega
  set m : ℕ := 2 * n - A ^ 2
  have hm_eq : (m : ℤ) = 2 * (n : ℤ) - (A : ℤ) ^ 2 := by
    have hle : A ^ 2 ≤ 2 * n := le_of_lt hAlt
    dsimp [m]
    zify [hle]
  by_cases hineq : (0 : ℤ) < 2 * (A : ℤ) ^ 4 - 4 * (n : ℤ) * (A : ℤ) ^ 2 + (n : ℤ) ^ 2
  · have hm4 : m % 4 = 1 := by
      have hAodd : A % 2 = 1 := by omega
      have hA4 : A % 4 = 1 ∨ A % 4 = 3 := by omega
      have hAsq : A ^ 2 % 4 = 1 := by
        rw [Nat.pow_mod]
        rcases hA4 with h | h <;> simp [h]
      have hn2 : n % 2 = 1 := by omega
      omega
    have hm3 : m % 3 = 1 := by
      have hA3 : A % 3 = 1 ∨ A % 3 = 2 := by omega
      have hAsq : A ^ 2 % 3 = 1 := by
        rw [Nat.pow_mod]
        rcases hA3 with h | h <;> simp [h]
      omega
    obtain ⟨B, Y, Z, hBYZ⟩ := h133 m (by omega) hm3
    have hpar : B % 2 = 1 ∧ Y % 2 = 0 ∧ Z % 2 = 0 := by
      have sq4 : ∀ t : ℤ, (t % 2 = 0 ∧ t ^ 2 % 4 = 0) ∨ (t % 2 = 1 ∧ t ^ 2 % 4 = 1) := by
        intro t
        have h := Int.mul_ediv_add_emod t 2
        have hsq : t ^ 2 = 4 * ((t / 2) ^ 2 + (t / 2) * (t % 2)) + (t % 2) ^ 2 := by
          linear_combination (t + (2 * (t / 2) + t % 2)) * h.symm
        rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with ht | ht
        · left; refine ⟨ht, ?_⟩; rw [ht] at hsq; omega
        · right; refine ⟨ht, ?_⟩; rw [ht] at hsq; omega
      have hm4' : (B ^ 2 + 3 * Y ^ 2 + 3 * Z ^ 2) % 4 = 1 := by omega
      rcases sq4 B with ⟨hB0, hB2⟩ | ⟨hB1, hB2⟩ <;>
      rcases sq4 Y with ⟨hY0, hY2⟩ | ⟨hY1, hY2⟩ <;>
      rcases sq4 Z with ⟨hZ0, hZ2⟩ | ⟨hZ1, hZ2⟩ <;> omega
    have hAodd : (A : ℤ) % 2 = 1 := by omega
    let w : ℤ := ((A : ℤ) + B) / 2
    let x : ℤ := ((A : ℤ) - B) / 2
    let y : ℤ := (Y + Z) / 2
    let z : ℤ := (Y - Z) / 2
    have hw : 2 * w = (A : ℤ) + B := by dsimp [w]; omega
    have hx : 2 * x = (A : ℤ) - B := by dsimp [x]; omega
    have hy : 2 * y = Y + Z := by dsimp [y]; omega
    have hz : 2 * z = Y - Z := by dsimp [z]; omega
    have hnorm : w ^ 2 + x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2 = (n : ℤ) := by
      have h4 : 4 * (w ^ 2 + x ^ 2 + 3 * y ^ 2 + 3 * z ^ 2) = 4 * (n : ℤ) := by
        linear_combination (2 * w + (A : ℤ) + B) * hw + (2 * x + (A : ℤ) - B) * hx +
          3 * (2 * y + Y + Z) * hy + 3 * (2 * z + Y - Z) * hz + 2 * hBYZ + 2 * hm_eq
      linarith only [h4]
    refine ⟨w, x, y, z, hnorm, ?_⟩
    have h6A : 0 ≤ 6 * (A : ℤ) ^ 2 - 2 * (m : ℤ) := by
      have hA5z : (5 : ℤ) ≤ (A : ℤ) := by exact_mod_cast hAge5
      have h2n : 2 * (n : ℤ) ≤ ((A : ℤ) + 4) ^ 2 := by
        rcases hA6 with h1 | h5
        · exact_mod_cast hA1 h1
        · have := hA5 h5
          have : 2 * n ≤ (A + 4) ^ 2 := by nlinarith
          exact_mod_cast this
      nlinarith only [hA5z, h2n, hm_eq]
    have hYZ_eq : 3 * Y ^ 2 + 3 * Z ^ 2 = (m : ℤ) - B ^ 2 := by linarith only [hBYZ]
    have hYZ_nn : 0 ≤ 3 * Y ^ 2 + 3 * Z ^ 2 := by positivity
    have hprod_nn : 0 ≤ 4 * (6 * (A : ℤ) ^ 2 - 2 * (m : ℤ)) * (3 * Y ^ 2 + 3 * Z ^ 2) := by
      have := mul_nonneg h6A hYZ_nn
      linarith only [this]
    have hyz_nn : 0 ≤ 1152 * y ^ 2 * z ^ 2 := by positivity
    have h16F : 16 * FQuart w x y z + 16 * (2 * (A : ℤ) ^ 4 - 4 * (n : ℤ) * (A : ℤ) ^ 2 + (n : ℤ) ^ 2) =
        -(4 * (6 * (A : ℤ) ^ 2 - 2 * (m : ℤ)) * (3 * Y ^ 2 + 3 * Z ^ 2)) - 1152 * y ^ 2 * z ^ 2 := by
      have hwx1 : 4 * (w ^ 2 - x ^ 2) = 4 * (A : ℤ) * B := by
        linear_combination (2 * w + (A : ℤ) + B) * hw - (2 * x + (A : ℤ) - B) * hx
      have hwx2 : 4 * (w * x) = (A : ℤ) ^ 2 - B ^ 2 := by
        linear_combination (2 * x) * hw + ((A : ℤ) + B) * hx
      have hyz1 : 4 * (y ^ 2 + z ^ 2) = 2 * Y ^ 2 + 2 * Z ^ 2 := by
        linear_combination (2 * y + Y + Z) * hy + (2 * z + Y - Z) * hz
      have hF16 : 16 * FQuart w x y z =
          (4 * (w ^ 2 - x ^ 2)) ^ 2 - 4 * (4 * (w * x)) ^ 2 +
          9 * (4 * (y ^ 2 + z ^ 2)) ^ 2 - 1152 * y ^ 2 * z ^ 2 := by
        unfold FQuart; ring
      rw [hF16, hwx1, hwx2, hyz1]
      rw [show 9 * (2 * Y ^ 2 + 2 * Z ^ 2) ^ 2 = 4 * (3 * Y ^ 2 + 3 * Z ^ 2) ^ 2 by ring]
      rw [hYZ_eq, hm_eq]
      ring
    linarith only [hineq, hprod_nn, hyz_nn, h16F]
  · push Not at hineq
    have hA_in : A = 5 ∨ A = 7 ∨ A = 11 ∨ A = 13 ∨ A = 17 ∨ A = 19 ∨ A = 23 ∨ A = 25 ∨ A = 31 ∨ A = 37 ∨ A = 43 := by
      rcases hA6 with h1 | h5
      · have hhi : 2 * (n : ℤ) ≤ ((A : ℤ) + 4) ^ 2 := by exact_mod_cast hA1 h1
        have hlt49 : A < 49 := by
          by_contra h49
          push Not at h49
          have hA49 : (49 : ℤ) ≤ (A : ℤ) := by exact_mod_cast h49
          have hdiff : 3 * (A : ℤ) ^ 2 - 8 * (A : ℤ) - 16 ≤ 4 * (A : ℤ) ^ 2 - 2 * (n : ℤ) := by
            nlinarith only [hhi]
          have hpos : 0 < 3 * (A : ℤ) ^ 2 - 8 * (A : ℤ) - 16 := by nlinarith only [hA49]
          have hsq : (3 * (A : ℤ) ^ 2 - 8 * (A : ℤ) - 16) ^ 2 ≤ (4 * (A : ℤ) ^ 2 - 2 * (n : ℤ)) ^ 2 := by
            nlinarith only [hdiff, hpos]
          have hpoly : 0 < (A : ℤ) ^ 2 - 48 * (A : ℤ) - 32 := by nlinarith only [hA49]
          have h8 : 8 * (A : ℤ) ^ 4 < (3 * (A : ℤ) ^ 2 - 8 * (A : ℤ) - 16) ^ 2 := by
            have : (3 * (A : ℤ) ^ 2 - 8 * (A : ℤ) - 16) ^ 2 - 8 * (A : ℤ) ^ 4 =
                (A : ℤ) ^ 2 * ((A : ℤ) ^ 2 - 48 * (A : ℤ) - 32) + 256 * (A : ℤ) + 256 := by ring
            nlinarith only [this, hpoly, hA49]
          have hident : (4 * (A : ℤ) ^ 2 - 2 * (n : ℤ)) ^ 2 - 8 * (A : ℤ) ^ 4 =
              4 * (2 * (A : ℤ) ^ 4 - 4 * (n : ℤ) * (A : ℤ) ^ 2 + (n : ℤ) ^ 2) := by ring
          linarith only [hsq, h8, hident, hineq]
        omega
      · have hhi : 2 * (n : ℤ) ≤ ((A : ℤ) + 2) ^ 2 := by exact_mod_cast hA5 h5
        have hlt25 : A < 25 := by
          by_contra h25
          push Not at h25
          have hA25 : (25 : ℤ) ≤ (A : ℤ) := by exact_mod_cast h25
          have hdiff : 3 * (A : ℤ) ^ 2 - 4 * (A : ℤ) - 4 ≤ 4 * (A : ℤ) ^ 2 - 2 * (n : ℤ) := by
            nlinarith only [hhi]
          have hpos : 0 < 3 * (A : ℤ) ^ 2 - 4 * (A : ℤ) - 4 := by nlinarith only [hA25]
          have hsq : (3 * (A : ℤ) ^ 2 - 4 * (A : ℤ) - 4) ^ 2 ≤ (4 * (A : ℤ) ^ 2 - 2 * (n : ℤ)) ^ 2 := by
            nlinarith only [hdiff, hpos]
          have hpoly : 0 < (A : ℤ) ^ 2 - 24 * (A : ℤ) - 8 := by nlinarith only [hA25]
          have h8 : 8 * (A : ℤ) ^ 4 < (3 * (A : ℤ) ^ 2 - 4 * (A : ℤ) - 4) ^ 2 := by
            have : (3 * (A : ℤ) ^ 2 - 4 * (A : ℤ) - 4) ^ 2 - 8 * (A : ℤ) ^ 4 =
                (A : ℤ) ^ 2 * ((A : ℤ) ^ 2 - 24 * (A : ℤ) - 8) + 32 * (A : ℤ) + 16 := by ring
            nlinarith only [this, hpoly, hA25]
          have hident : (4 * (A : ℤ) ^ 2 - 2 * (n : ℤ)) ^ 2 - 8 * (A : ℤ) ^ 4 =
              4 * (2 * (A : ℤ) ^ 4 - 4 * (n : ℤ) * (A : ℤ) ^ 2 + (n : ℤ) ^ 2) := by ring
          linarith only [hsq, h8, hident, hineq]
        omega
    exact small_case_B hn6 hA5 hA1 hA_in hAlt hineq

/-- Explicit witnesses for p = 11 across all 8 exceptional d values. -/
lemma case_p_eq_eleven {d : ℕ}
    (hd : d ∈ ({7, 31, 103, 439, 871, 1615, 1879, 1951} : Finset ℕ)) :
    ∃ a b c : ℕ, a % 6 = 5 ∧ b % 6 = 1 ∧ 2 * a ^ 2 + 2 * b ^ 2 + 3 * c ^ 2 = d * 11 ^ 2 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, 19, 5, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 43, 1, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 25, 61, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 133, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 217, 61, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 7, 255, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 295, 133, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 283, 159, by norm_num, by norm_num, by norm_num⟩

lemma rep113_all : Rep113Prop := by
  intro m hm3
  exact exists_113_of_mod_three_eq_two (fun _ h1 h2 h3 => det3_adj_rep h1 h2 h3) m m le_rfl hm3

lemma rep133_all : Rep133Prop := by
  intro m hm2 hm3
  exact exists_133_of_odd_mod_three_eq_one (fun _ h1 h2 h3 => det3_adj_rep h1 h2 h3) hm2 hm3

end OMA.R_OeisA253187_conjecture_1_R2_H2

theorem OMA.solution : OMA.R_OeisA253187_conjecture_1_R2.H2 := by
  intro d p hd hp hp5
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : ¬ (2 ∣ p) := by
      intro hdiv
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hdiv
      omega
    have h3 : ¬ (3 ∣ p) := by
      intro hdiv
      have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp hdiv
      omega
    omega
  obtain ⟨hd24, u0, v0, c0, h3u0, huv0, hbase⟩ :=
    OMA.R_OeisA253187_conjecture_1_R2_H2.exceptional_base_uvc hd
  rcases hp6 with hp1 | hp5_mod
  · have hp7 : 7 ≤ p := by omega
    obtain ⟨w, x, y, z, hpw, hF⟩ :=
      OMA.R_OeisA253187_conjecture_1_R2_H2.exists_wxyz_FQuart_neg
        OMA.R_OeisA253187_conjecture_1_R2_H2.rep133_all hp7 hp1
    exact OMA.R_OeisA253187_conjecture_1_R2_H2.exists_rep_of_FQuart_neg
      hd24 hp1 h3u0 huv0 hbase hpw hF
  · by_cases hp11 : p = 11
    · subst hp11
      exact OMA.R_OeisA253187_conjecture_1_R2_H2.case_p_eq_eleven hd
    · obtain ⟨w, x, y, z, hpw, hF⟩ :=
        OMA.R_OeisA253187_conjecture_1_R2_H2.exists_wxyz_FQuart_pos
          OMA.R_OeisA253187_conjecture_1_R2_H2.rep113_all hp5_mod hp11
      exact OMA.R_OeisA253187_conjecture_1_R2_H2.exists_rep_of_FQuart_pos
        hd24 hp5_mod h3u0 huv0 hbase hpw hF

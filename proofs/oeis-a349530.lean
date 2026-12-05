import OMAStatements.S_oeis_a349530
import Mathlib

/-!
Disproof of the third conjecture: at `n = 5^9 + 1`, `e = 9`, the modulus `11 * 5^8 < 3 * 5^9`
already separates the values `k (k^4 + 1)`, `1 <= k <= n`, so `D n < 3 * 5^9`.
The map is injective modulo every power of `5` (it is `2k` modulo `5` and its
difference quotient is `1` modulo `5`), and modulo `11` the remaining differences
`t * 5^8`, `|t| <= 5`, only collide at the endpoints, which are checked directly.

Credit: @jsnider3
-/
namespace OMAa349530

open OMA.S_oeis_a349530

/-- The map `k ↦ k (k^4 + 1)` is injective modulo `5`. -/
lemma g_inj5 : ∀ X Y : ZMod 5, X * (X ^ 4 + 1) - Y * (Y ^ 4 + 1) = 0 → X = Y := by
  decide

/-- The cofactor `S` is `1` modulo `5` on the diagonal. -/
lemma cof_ne5 : ∀ Y : ZMod 5,
    Y ^ 4 + Y ^ 3 * Y + Y ^ 2 * Y ^ 2 + Y * Y ^ 3 + Y ^ 4 + 1 ≠ 0 := by
  decide

/-- Collisions modulo `11` along steps of `4 T` only happen for `T ∈ {0, 5, 6}`. -/
lemma g_col11 : ∀ Y T : ZMod 11,
    (Y + 4 * T) * ((Y + 4 * T) ^ 4 + 1) - Y * (Y ^ 4 + 1) = 0 → T = 0 ∨ T = 5 ∨ T = 6 := by
  decide

lemma factor (x y : ℤ) :
    x * (x ^ 4 + 1) - y * (y ^ 4 + 1) =
      (x - y) * (x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4 + 1) := by
  ring

/-- `k ↦ k (k^4 + 1)` is injective modulo `11 * 5^8` on `[1, 5^9 + 1]`. -/
lemma inj :
    Set.InjOn (fun k => 1 * k * (k ^ 4 + 1) % (11 * 5 ^ 8) ^ 1)
      (Finset.Icc 1 (5 ^ 9 + 1) : Set ℕ) := by
  intro k1 hk1 k2 hk2 heq
  simp only [Finset.coe_Icc, Set.mem_Icc] at hk1 hk2
  simp only [one_mul, pow_one] at heq
  have hmod : (k1 * (k1 ^ 4 + 1)) ≡ (k2 * (k2 ^ 4 + 1)) [MOD 11 * 5 ^ 8] := heq
  have hdvd := (Nat.modEq_iff_dvd.mp hmod)
  push_cast at hdvd
  set x : ℤ := (k2 : ℤ) with hx
  set y : ℤ := (k1 : ℤ) with hy
  set S : ℤ := x ^ 4 + x ^ 3 * y + x ^ 2 * y ^ 2 + x * y ^ 3 + y ^ 4 + 1 with hS
  have hfac : (11 * 5 ^ 8 : ℤ) ∣ (x - y) * S := by rw [← factor]; exact hdvd
  -- the `5`-part
  have h5 : (5 : ℤ) ^ 8 ∣ (x - y) * S := dvd_trans ⟨11, by ring⟩ hfac
  have hxy5 : ((x : ZMod 5)) = (y : ZMod 5) := by
    apply g_inj5
    have h1 : (5 : ℤ) ∣ x * (x ^ 4 + 1) - y * (y ^ 4 + 1) := by
      rw [factor]; exact dvd_trans (dvd_pow_self 5 (by norm_num)) h5
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h1
    push_cast at this
    exact this
  have hS5 : ¬ (5 : ℤ) ∣ S := by
    intro h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h
    rw [hS] at this
    push_cast at this
    rw [hxy5] at this
    exact cof_ne5 _ this
  have hcop : IsCoprime ((5 : ℤ) ^ 8) S := by
    apply IsCoprime.pow_left
    exact (Irreducible.coprime_iff_not_dvd
      (Int.prime_iff_natAbs_prime.mpr (by norm_num)).irreducible).mpr hS5
  obtain ⟨t, ht⟩ := hcop.dvd_of_dvd_mul_right h5
  -- bounds on `t`
  have hk1' : (1 : ℤ) ≤ y ∧ y ≤ 5 ^ 9 + 1 := by
    show (1 : ℤ) ≤ (k1 : ℤ) ∧ (k1 : ℤ) ≤ 5 ^ 9 + 1
    constructor <;> norm_cast <;> omega
  have hk2' : (1 : ℤ) ≤ x ∧ x ≤ 5 ^ 9 + 1 := by
    show (1 : ℤ) ≤ (k2 : ℤ) ∧ (k2 : ℤ) ≤ 5 ^ 9 + 1
    constructor <;> norm_cast <;> omega
  have htb : -5 ≤ t ∧ t ≤ 5 := by
    constructor <;> nlinarith
  -- the `11`-part
  have h11 : (11 : ℤ) ∣ x * (x ^ 4 + 1) - y * (y ^ 4 + 1) := by
    rw [factor]; exact dvd_trans ⟨5 ^ 8, by ring⟩ hfac
  have hX : x = y + 5 ^ 8 * t := by linarith
  have hT := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr h11
  rw [hX] at hT
  push_cast at hT
  have h58 : ((390625 : ZMod 11)) = 4 := by decide
  rw [h58] at hT
  rcases g_col11 _ _ hT with h | h | h
  · have : (11 : ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp h
    have ht0 : t = 0 := by omega
    subst ht0
    have : x = y := by linarith
    rw [hx, hy] at this
    exact_mod_cast this.symm
  · have : (11 : ℤ) ∣ t - 5 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
      push_cast; rw [h]; decide
    have ht5 : t = 5 := by omega
    subst ht5
    have hy1 : y = 1 := by nlinarith
    rw [hy] at hy1
    have hx1 : x = 5 ^ 9 + 1 := by nlinarith
    rw [hx] at hx1
    have e1 : k1 = 1 := by exact_mod_cast hy1
    have e2 : k2 = 5 ^ 9 + 1 := by exact_mod_cast hx1
    subst e1 e2
    norm_num at heq
  · have : (11 : ℤ) ∣ t + 5 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp
      push_cast; rw [h]; decide
    have ht5 : t = -5 := by omega
    subst ht5
    have hy1 : y = 5 ^ 9 + 1 := by nlinarith
    rw [hy] at hy1
    have hx1 : x = 1 := by nlinarith
    rw [hx] at hx1
    have e1 : k1 = 5 ^ 9 + 1 := by exact_mod_cast hy1
    have e2 : k2 = 1 := by exact_mod_cast hx1
    subst e1 e2
    norm_num at heq

lemma D_le : D (5 ^ 9 + 1) ≤ 11 * 5 ^ 8 :=
  Nat.sInf_le ⟨by norm_num, inj⟩

end OMAa349530

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a349530.main) := by
  intro h
  have h1 := ((h.2.2 (5 ^ 9 + 1) 9 (by norm_num) (by decide)).1 (by norm_num) (by norm_num))
  have h2 := OMAa349530.D_le
  rw [h1] at h2
  norm_num at h2

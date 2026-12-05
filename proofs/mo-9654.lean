import OMAStatements.S_mo_9654
import Mathlib

/-!
# Every large `z` works

Given `z ≥ 3125`, let `x = n + 1` be the least number with `z + 52 ≤ x^x`, so `n ≥ 5` and
`W = n^n < z + 52`. We use `q` terms `n^n`, `a` terms `2^2`, `b` terms `3^3` and ones:
the equation `x^x = q W + 4 a + 27 b + (z - q - a - b)` reads `x^x - z = q (W - 1) + 3 a + 26 b`.

* Put `q = (x^x - z - 52) / (W - 1)`; the rest `R = x^x - z - q (W - 1)` satisfies
  `52 ≤ R < W + 51`.
* Every `R ≥ 52` is `3 a + 26 b` with `b ≤ 2`.
* The number of terms different from one is at most `z`: `2 q ≤ W` because
  `2 (n+1)^(n+1) ≤ (n^n - 1) n^n` (`key_ineq`), `3 a ≤ W + 50`, `b ≤ 2`, and `z ≥ W - 51` with
  `W ≥ 3125`.
-/

namespace OMA.B9654

theorem pow_lb : ∀ n : ℕ, 4 ≤ n → 3 * (n + 1) * 2 ^ n ≤ n ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : n ^ n ≤ (n + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ n) n
    have h0 : 2 * (n + 2) ≤ (n + 1) * (n + 1) := by nlinarith
    calc 3 * (n + 1 + 1) * 2 ^ (n + 1) = 2 * (n + 2) * (3 * 2 ^ n) := by ring
      _ ≤ (n + 1) * (n + 1) * (3 * 2 ^ n) := Nat.mul_le_mul_right _ h0
      _ = (n + 1) * (3 * (n + 1) * 2 ^ n) := by ring
      _ ≤ (n + 1) * n ^ n := Nat.mul_le_mul_left _ ih
      _ ≤ (n + 1) * (n + 1) ^ n := Nat.mul_le_mul_left _ h1
      _ = (n + 1) ^ (n + 1) := by ring

theorem key_ineq (n : ℕ) (hn : 4 ≤ n) : 2 * (n + 1) ^ (n + 1) ≤ (n ^ n - 1) * n ^ n := by
  have h1 := pow_lb n hn
  have h2 : (n + 1) ^ n ≤ 2 ^ n * n ^ n := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) n
  have hW : 3 ≤ n ^ n := by
    have h4 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    calc 3 ≤ 3 * (n + 1) * 2 ^ n := by nlinarith
      _ ≤ n ^ n := h1
  have h3 : 3 * (n + 1) ^ (n + 1) ≤ n ^ n * n ^ n := by
    calc 3 * (n + 1) ^ (n + 1) = 3 * (n + 1) * (n + 1) ^ n := by ring
      _ ≤ 3 * (n + 1) * (2 ^ n * n ^ n) := Nat.mul_le_mul_left _ h2
      _ = (3 * (n + 1) * 2 ^ n) * n ^ n := by ring
      _ ≤ n ^ n * n ^ n := Nat.mul_le_mul_right _ h1
  obtain ⟨V, hV⟩ : ∃ V, n ^ n = V + 1 := ⟨n ^ n - 1, by omega⟩
  rw [hV] at h3 hW ⊢
  rw [Nat.add_sub_cancel]
  have hV2 : 2 ≤ V := by omega
  have h5 : 2 * ((V + 1) * (V + 1)) ≤ 3 * (V * (V + 1)) := by nlinarith
  nlinarith

theorem rep (z : ℕ) (hz : 3125 ≤ z) : ∃ n q a b o : ℕ, 1 ≤ n ∧ z = q + a + b + o ∧
    (n + 1) ^ (n + 1) = q * n ^ n + a * 4 + b * 27 + o := by
  have hex : ∃ x, z + 52 ≤ x ^ x := ⟨z + 52, Nat.le_self_pow (by omega) _⟩
  have hx := Nat.find_spec hex
  have hmin : ∀ m, m < Nat.find hex → ¬ (z + 52 ≤ m ^ m) := fun m hm => Nat.find_min hex hm
  generalize Nat.find hex = x at hx hmin
  have hx6 : 6 ≤ x := by
    by_contra hlt
    have h5 : x ≤ 5 := by omega
    have h55 : x ^ x ≤ 5 ^ 5 :=
      le_trans (Nat.pow_le_pow_left h5 x) (Nat.pow_le_pow_right (by norm_num) h5)
    norm_num at h55
    omega
  obtain ⟨n, rfl⟩ : ∃ n, x = n + 1 := ⟨x - 1, by omega⟩
  have hw := hmin n (Nat.lt_succ_self n)
  have hn5 : 5 ≤ n := by omega
  have hkey := key_ineq n (by omega)
  have hW5 : 5 ^ 5 ≤ n ^ n :=
    le_trans (Nat.pow_le_pow_right (by norm_num) hn5) (Nat.pow_le_pow_left hn5 n)
  norm_num at hW5
  obtain ⟨W, hWdef⟩ : ∃ W, W = n ^ n := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X, X = (n + 1) ^ (n + 1) := ⟨_, rfl⟩
  rw [← hWdef] at hw hkey hW5
  rw [← hXdef] at hx hkey
  obtain ⟨c, hc⟩ : ∃ c, c = W - 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (X - z - 52) / c := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (X - z - 52) % c := ⟨_, rfl⟩
  have hcpos : 0 < c := by omega
  have hdm : c * q + r = X - z - 52 := by
    rw [hq, hr]
    exact Nat.div_add_mod _ _
  have hrlt : r < c := by
    rw [hr]
    exact Nat.mod_lt _ hcpos
  obtain ⟨b, hb⟩ : ∃ b, b = (2 * (52 + r)) % 3 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (52 + r - 26 * b) / 3 := ⟨_, rfl⟩
  have hR : 52 + r = 3 * a + 26 * b := by omega
  have hb2 : b ≤ 2 := by omega
  have hq2 : 2 * q ≤ W := by
    have h1 : c * q ≤ X := by omega
    have h2 : c * (2 * q) ≤ c * W := by
      calc c * (2 * q) = 2 * (c * q) := by ring
        _ ≤ 2 * X := by omega
        _ ≤ (W - 1) * W := hkey
        _ = c * W := by rw [hc]
    exact Nat.le_of_mul_le_mul_left h2 hcpos
  have hcount : q + a + b ≤ z := by omega
  have h3 : q * W = c * q + q := by
    obtain ⟨V, rfl⟩ : ∃ V, W = V + 1 := ⟨W - 1, by omega⟩
    rw [hc, Nat.add_sub_cancel]
    ring
  refine ⟨n, q, a, b, z - (q + a + b), by omega, by omega, ?_⟩
  rw [← hWdef, ← hXdef]
  omega

end OMA.B9654

open OMA.B9654 in
theorem OMA.solution : type_of% @OMA.S_mo_9654.main := by
  refine ⟨3125, ?_⟩
  intro z hz
  obtain ⟨n, q, a, b, o, hn, hzeq, hval⟩ := rep z (by omega)
  subst hzeq
  refine ⟨n + 1, Nat.succ_pos n,
    Fin.append (Fin.append (Fin.append (fun _ : Fin q => n) (fun _ : Fin a => 2))
      (fun _ : Fin b => 3)) (fun _ : Fin o => 1), ?_, ?_⟩
  · intro i
    repeat' (induction i using Fin.addCases <;> rename_i i <;> simp only [Fin.append_left, Fin.append_right])
    all_goals first | exact hn | norm_num
  · rw [hval, Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    norm_num

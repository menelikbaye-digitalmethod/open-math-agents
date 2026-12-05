import OMAStatements.S_oeis_a182209
import Mathlib

/-!
Proof of the case k = 3 of Shevelev's conjecture (A209554), as claimed in A182209:
an odd n > 3 has property S_3 iff n = 32t + 1.

Split numbers into their top part and their last five bits: `D (32p+r) (32q+s) = D p q + D r s`
for `r, s < 32`.
* If n = 32t + c with c odd, c ≠ 1, a finite check gives c' < c with D c' c in {2, 3} and
  no e in (c', c) with D c' e = D c' c. Take m = 32t + c'; every h strictly between m and n is
  32t + e with such an e.
* If n = 32t + 1 and m = 32p + r < n has D m n = d in {2, 3}, then p < t (p = t forces r = 0
  and D = 1), so D p t ≥ 1 and D r 1 ≤ d - 1. A finite check gives r' in (r, 32) with
  D r r' = d; then h = 32p + r' lies in (m, n).
-/

namespace OMA.A182209Proof

open OMA.S_oeis_a182209

/-- Number of one bits, as in the definition of `D`. -/
def pc (x : ℕ) : ℕ := (Nat.digits 2 x).sum

theorem D_eq (m n : ℕ) : D m n = pc (m ^^^ n) := rfl

theorem pc_step (n : ℕ) : pc n = n % 2 + pc (n / 2) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [pc]
  · unfold pc
    rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

theorem pc32 (x y : ℕ) (hy : y < 32) : pc (32 * x + y) = pc x + pc y := by
  have h1 := pc_step (32 * x + y)
  have h2 := pc_step ((32 * x + y) / 2)
  have h3 := pc_step ((32 * x + y) / 2 / 2)
  have h4 := pc_step ((32 * x + y) / 2 / 2 / 2)
  have h5 := pc_step ((32 * x + y) / 2 / 2 / 2 / 2)
  rw [show (32 * x + y) / 2 / 2 / 2 / 2 / 2 = x by omega] at h5
  have g1 := pc_step y
  have g2 := pc_step (y / 2)
  have g3 := pc_step (y / 2 / 2)
  have g4 := pc_step (y / 2 / 2 / 2)
  have g5 := pc_step (y / 2 / 2 / 2 / 2)
  rw [show y / 2 / 2 / 2 / 2 / 2 = 0 by omega] at g5
  have h0 : pc 0 = 0 := by simp [pc]
  omega

theorem xor32 (p q r s : ℕ) (hr : r < 32) (hs : s < 32) :
    (32 * p + r) ^^^ (32 * q + s) = 32 * (p ^^^ q) + (r ^^^ s) := by
  have hd := Nat.div_add_mod ((32 * p + r) ^^^ (32 * q + s)) (2 ^ 5)
  rw [Nat.xor_div_two_pow, Nat.xor_mod_two_pow] at hd
  rw [show (32 * p + r) / 2 ^ 5 = p by omega, show (32 * q + s) / 2 ^ 5 = q by omega,
    show (32 * p + r) % 2 ^ 5 = r by omega, show (32 * q + s) % 2 ^ 5 = s by omega] at hd
  rw [← hd]
  norm_num

theorem xor_lt32 (r s : ℕ) (hr : r < 32) (hs : s < 32) : r ^^^ s < 32 := by
  have h : r ^^^ s < 2 ^ 5 := Nat.xor_lt_two_pow (by norm_num; omega) (by norm_num; omega)
  norm_num at h
  exact h

theorem D32 (p q r s : ℕ) (hr : r < 32) (hs : s < 32) :
    D (32 * p + r) (32 * q + s) = D p q + D r s := by
  rw [D_eq, D_eq, D_eq, xor32 p q r s hr hs, pc32 _ _ (xor_lt32 r s hr hs)]

theorem D_self (p : ℕ) : D p p = 0 := by
  rw [D_eq, Nat.xor_self]; simp [pc]

theorem pc_eq_zero : ∀ x : ℕ, pc x = 0 → x = 0 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rw [pc_step] at hx
    rcases Nat.eq_zero_or_pos x with h | h
    · exact h
    · have := ih (x / 2) (by omega) (by omega)
      omega

theorem D_pos (p q : ℕ) (h : p ≠ q) : 1 ≤ D p q := by
  by_contra hc
  have h0 : pc (p ^^^ q) = 0 := by rw [← D_eq]; omega
  have hx := pc_eq_zero _ h0
  apply h
  calc p = p ^^^ 0 := (Nat.xor_zero p).symm
    _ = p ^^^ (p ^^^ q) := by rw [hx]
    _ = q := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

theorem t1 : ∀ c < 32, c % 2 = 1 → c ≠ 1 → ∃ c' < c, (D c' c = 2 ∨ D c' c = 3) ∧
    ∀ e < c, c' < e → D c' e ≠ D c' c := by
  intro c hc; interval_cases c <;> decide +kernel

theorem t2 : ∀ r < 32, D r 1 ≤ 1 → ∃ r' < 32, r < r' ∧ D r r' = 2 := by decide +kernel

theorem t3 : ∀ r < 32, D r 1 ≤ 2 → ∃ r' < 32, r < r' ∧ D r r' = 3 := by decide +kernel

end OMA.A182209Proof

open OMA.S_oeis_a182209 OMA.A182209Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a182209.main := by
  intro n hodd h3
  constructor
  · intro hS
    by_contra hne
    obtain ⟨k, hk⟩ := hodd
    have hc1 : n % 32 ≠ 1 := by
      intro h
      exact hne ⟨n / 32, by norm_num; omega⟩
    set t := n / 32
    have hn : n = 32 * t + n % 32 := by omega
    obtain ⟨c', hc'c, hD, hnone⟩ := t1 (n % 32) (Nat.mod_lt _ (by norm_num)) (by omega) hc1
    have hDmn : D (32 * t + c') n = D c' (n % 32) := by
      conv_lhs => rw [hn]
      rw [D32 _ _ _ _ (by omega) (Nat.mod_lt _ (by norm_num)), D_self, zero_add]
    obtain ⟨h, hmh, hhn, hDh⟩ := hS (32 * t + c') (by omega) (by omega) (by omega)
    rw [hDmn] at hDh
    have he : h = 32 * t + h % 32 := by omega
    rw [he, D32 _ _ _ _ (by omega) (Nat.mod_lt _ (by norm_num)), D_self, zero_add] at hDh
    exact hnone (h % 32) (by omega) (by omega) hDh
  · rintro ⟨t, rfl⟩ m hm h2 h2'
    have hm32 : m = 32 * (m / 32) + m % 32 := by omega
    have hr : m % 32 < 32 := Nat.mod_lt _ (by norm_num)
    have hDm : D m (2 ^ (2 * 3 - 1) * t + 1) = D (m / 32) t + D (m % 32) 1 := by
      rw [show 2 ^ (2 * 3 - 1) * t + 1 = 32 * t + 1 by norm_num, hm32,
        D32 _ _ _ _ hr (by norm_num)]
      congr 2 <;> omega
    have hpt : m / 32 < t := by
      rcases (show m / 32 < t ∨ m / 32 = t by omega) with h | h
      · exact h
      · exfalso
        have hr0 : m % 32 = 0 := by omega
        rw [hDm, h, hr0, D_self] at h2
        revert h2; decide
    have hpos := D_pos (m / 32) t (by omega)
    obtain ⟨r', hr'32, hrr, hD⟩ : ∃ r' < 32, m % 32 < r' ∧
        D (m % 32) r' = D m (2 ^ (2 * 3 - 1) * t + 1) := by
      rcases (show D m (2 ^ (2 * 3 - 1) * t + 1) = 2 ∨ D m (2 ^ (2 * 3 - 1) * t + 1) = 3 by
        omega) with hd | hd
      · rw [hd]; exact t2 _ hr (by omega)
      · rw [hd]; exact t3 _ hr (by omega)
    refine ⟨32 * (m / 32) + r', by omega, by norm_num; omega, ?_⟩
    have hx : D (32 * (m / 32) + m % 32) (32 * (m / 32) + r') = D (m % 32) r' := by
      rw [D32 _ _ _ _ hr hr'32, D_self, zero_add]
    rw [← hm32] at hx
    rw [hx, hD]

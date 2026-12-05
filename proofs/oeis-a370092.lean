import OMAStatements.S_oeis_a370092
import Mathlib

/-
Ported from: Mohamed Vadel Hadweni and Ahmedou Yahye Gleiguem Kheyri, bala-supercongruences,
https://github.com/Ahmedouyahya/bala-supercongruences, commit 697a8545e225bea2d2717a7774c0c6007babc817,
files lean/BalaProofs/A370092Defs.lean, A370092Formula.lean, A370092Odd.lean, A370092Two.lean and
A370092Main.lean. The authors' Lean code is licensed under the Apache License, Version 2.0, and is
used here under that licence. The definitions in A370092Defs.lean are taken from the Formal
Conjectures file FormalConjectures/OEIS/Auto/370092_862cfcda.lean, Copyright 2026 The Formal
Conjectures Authors, Apache License, Version 2.0.
Changes: the five modules are concatenated in import order, each in its own section; import lines
removed; the bridge lemma and OMA.solution at the end are new.
-/

section
/-
Parts of this file are taken from the benchmark file statements/lean-targets/370092_862cfcda.lean:
Copyright 2026 The Formal Conjectures Authors, licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Changed by the authors of this repository: the definitions are copied verbatim from that file; the import lines differ.
-/

open Finset Nat

/--
A370092: $a(0) = 1$,
$$a(n) = (-1)^n + \frac{1}{2} \sum_{j=1}^n (1-(-1)^j-(-2)^j) \binom{n}{j} a(n-j) \quad \text{for } n > 0$$
The sequence is defined in $\mathbb{Q}$ to directly translate the recurrence relation.
The terms are conjectured to be integers.
-/
noncomputable def a (n : ℕ) : ℚ :=
  match n with
  | 0 => 1
  | m_plus_one@(m + 1) =>
    -- The sum is over j from 1 to m_plus_one. k runs from 0 to m.
    let sum_val : ℚ := Finset.sum (Finset.range m_plus_one) (fun k =>
      let j : ℕ := k + 1 -- j is the index for the sum

      let a_term : ℚ := a (m_plus_one - j)
      let coeff_factor : ℚ := 1 - (-1 : ℚ)^j - (-2 : ℚ)^j

      (m_plus_one.choose j : ℚ) * coeff_factor * a_term
    )
    (-1 : ℚ)^m_plus_one + (1 / 2) * sum_val

/-- A sequence `f` is eventually periodic with period `P` if after some index `N`, `f(n + P) = f(n)`. -/
def eventually_periodic {α : Type*} (f : ℕ → α) (P : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f (n + P) = f n

/--
The reduction of `a n` modulo `k`. Since all terms of `a n` are integers, we take the
numerator of the rational number representation, which is the integer value, and reduce it modulo `k`.
This requires `k > 0`, which is guaranteed by `2 < k`.
-/
noncomputable def a_mod_k (k : ℕ) (n : ℕ) : ZMod k :=
  Int.cast (a n).num

end

section

/-!
# A370092, Part 1: closed formula and integrality

`a n = Σ_{k ≤ n} g_k D(0,k,n)` where `D(c,k,n) = Σ_{j ≤ k} (-1)^(j+k) C(k,j) (j+c)^n` and
`G(u) = (1+u)/(1 - u² - u³/2) = Σ g_k u^k`; the integer form is `A n = Σ_k h_k · D(0,k,n)/2^⌊k/3⌋`.
-/

open Finset

namespace A370092

/- ### The target recurrence -/

theorem a_zero' : a 0 = 1 := by
  rw [a]

theorem a_succ (n : ℕ) : a (n + 1) = (-1 : ℚ) ^ (n + 1) + 1 / 2 * ∑ i ∈ range (n + 1),
    ((n + 1).choose (i + 1) : ℚ) * (1 - (-1 : ℚ) ^ (i + 1) - (-2 : ℚ) ^ (i + 1)) * a (n - i) := by
  rw [a]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_add_right]

/- ### Finite differences -/

/-- `fdiff k f = Σ_{j ≤ k} (-1)^(j+k) C(k,j) f(j)`, the `k`-th forward difference of `f` at `0`. -/
def fdiff (k : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ j ∈ range (k + 1), (-1 : ℤ) ^ (j + k) * (k.choose j : ℤ) * f j

/-- `D c k n = Σ_{j ≤ k} (-1)^(j+k) C(k,j) (j+c)^n`. -/
def D (c : ℤ) (k n : ℕ) : ℤ := fdiff k (fun j => ((j : ℤ) + c) ^ n)

theorem D_zero_right (c : ℤ) (k : ℕ) : D c k 0 = if k = 0 then 1 else 0 := by
  unfold D fdiff
  simp only [pow_zero, mul_one]
  have : ∑ j ∈ range (k + 1), (-1 : ℤ) ^ (j + k) * (k.choose j : ℤ) =
      (-1) ^ k * ∑ j ∈ range (k + 1), (-1) ^ j * (k.choose j : ℤ) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [this, Int.alternating_sum_range_choose]
  split_ifs with hk <;> simp [hk]

theorem D_zero_left (c : ℤ) (n : ℕ) : D c 0 n = c ^ n := by
  simp [D, fdiff]

theorem D_succ (c : ℤ) (k n : ℕ) :
    D c (k + 1) (n + 1) = c * D c (k + 1) n + (k + 1) * D (c + 1) k n := by
  unfold D fdiff
  have h1 : ∀ j ∈ range (k + 1 + 1), (-1 : ℤ) ^ (j + (k + 1)) * ((k + 1).choose j : ℤ) *
      ((j : ℤ) + c) ^ (n + 1) = c * ((-1 : ℤ) ^ (j + (k + 1)) * ((k + 1).choose j : ℤ) *
      ((j : ℤ) + c) ^ n) + (-1 : ℤ) ^ (j + (k + 1)) * ((k + 1).choose j : ℤ) * (j : ℤ) *
      ((j : ℤ) + c) ^ n := by
    intro j _; ring
  rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum]
  congr 1
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  refine sum_congr rfl fun i _ => ?_
  have hc : ((k + 1).choose (i + 1) : ℤ) * ((i : ℤ) + 1) = ((k : ℤ) + 1) * (k.choose i : ℤ) := by
    have := Nat.add_one_mul_choose_eq k i
    exact_mod_cast this.symm
  have hs : (-1 : ℤ) ^ (i + 1 + (k + 1)) = (-1) ^ (i + k) := by
    rw [show i + 1 + (k + 1) = i + k + 2 by ring, pow_add]; norm_num
  rw [hs]
  push_cast
  linear_combination ((-1 : ℤ) ^ (i + k) * ((i : ℤ) + (c + 1)) ^ n) * hc

theorem D_eq_zero (n : ℕ) : ∀ (c : ℤ) (k : ℕ), n < k → D c k n = 0 := by
  induction n with
  | zero => intro c k hk; rw [D_zero_right, if_neg (by omega)]
  | succ n ih =>
    intro c k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [D_succ, ih c (k + 1) (by omega), ih (c + 1) k (by omega)]; ring

theorem factorial_dvd_D (n : ℕ) : ∀ (c : ℤ) (k : ℕ), (k.factorial : ℤ) ∣ D c k n := by
  induction n with
  | zero =>
    intro c k; rw [D_zero_right]
    split_ifs with hk
    · subst hk; simp
    · simp
  | succ n ih =>
    intro c k
    cases k with
    | zero => simp
    | succ k =>
      rw [D_succ]
      apply dvd_add (dvd_mul_of_dvd_right (ih c (k + 1)) _)
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast
      exact mul_dvd_mul_left _ (ih (c + 1) k)

theorem D_pascal (c : ℤ) (k n : ℕ) : D (c + 1) k n = D c k n + D c (k + 1) n := by
  unfold D fdiff
  rw [sum_range_succ' _ (k + 1)]
  have hsplit : ∀ i ∈ range (k + 1), (-1 : ℤ) ^ (i + 1 + (k + 1)) * ((k + 1).choose (i + 1) : ℤ) *
      (((i + 1 : ℕ) : ℤ) + c) ^ n = (-1 : ℤ) ^ (i + k) * (k.choose i : ℤ) * ((i : ℤ) + (c + 1)) ^ n
        + (-1 : ℤ) ^ (i + k) * (k.choose (i + 1) : ℤ) * (((i + 1 : ℕ) : ℤ) + c) ^ n := by
    intro i _
    rw [Nat.choose_succ_succ', Nat.cast_add, show i + 1 + (k + 1) = i + k + 2 by ring, pow_add]
    push_cast; ring
  rw [sum_congr rfl hsplit, sum_add_distrib, sum_range_succ (fun i => (-1 : ℤ) ^ (i + k) *
    (k.choose (i + 1) : ℤ) * (((i + 1 : ℕ) : ℤ) + c) ^ n) k, Nat.choose_succ_self,
    sum_range_succ' (fun j => (-1 : ℤ) ^ (j + k) * (k.choose j : ℤ) * ((j : ℤ) + c) ^ n) k]
  have hneg : ∀ i ∈ range k, (-1 : ℤ) ^ (i + k) * (k.choose (i + 1) : ℤ) *
      (((i + 1 : ℕ) : ℤ) + c) ^ n = -((-1 : ℤ) ^ (i + 1 + k) * (k.choose (i + 1) : ℤ) *
      (((i + 1 : ℕ) : ℤ) + c) ^ n) := by
    intro i _; rw [pow_add, pow_add, pow_add]; ring
  rw [sum_congr rfl hneg, sum_neg_distrib]
  simp only [Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one, zero_add, pow_succ]
  ring

theorem D_conv (c : ℤ) (k n : ℕ) :
    ∑ j ∈ range (n + 1), (n.choose j : ℤ) * c ^ j * D 0 k (n - j) = D c k n := by
  unfold D fdiff
  simp only [add_zero]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm (i : ℤ) c, add_pow, mul_sum]
  exact sum_congr rfl fun j _ => by ring

/- ### The coefficients `g_k` and `h_k = 2^⌊k/3⌋ g_k` -/

/-- Coefficients of `G(u) = (1+u)/(1 - u² - u³/2)`. -/
noncomputable def g : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | (k + 3) => g (k + 1) + g k / 2

/-- `h k = 2^⌊k/3⌋ g k`, integral. -/
def h : ℕ → ℤ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | (k + 3) => (if k % 3 = 2 then 1 else 2) * h (k + 1) + h k

theorem g_rec (k : ℕ) : g (k + 3) = g (k + 1) + g k / 2 := by
  rw [g]

theorem h_eq (k : ℕ) : (h k : ℚ) = 2 ^ (k / 3) * g k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [h, g]
    | 1, _ => simp [h, g]
    | 2, _ => simp [h, g]
    | (k + 3), ih =>
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      rw [h, g_rec, show (k + 3) / 3 = k / 3 + 1 by omega]
      push_cast
      split_ifs with hk
      · rw [show (k + 1) / 3 = k / 3 + 1 by omega] at ih1
        rw [ih1, ih0]; ring
      · rw [show (k + 1) / 3 = k / 3 by omega] at ih1
        rw [ih1, ih0]; ring

/- ### The closed formula -/

/-- Rational closed form `Σ_{k ≤ n} g_k D(0,k,n)`. -/
noncomputable def Aq (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), g k * D 0 k n

theorem sum_range_extend {M : Type*} [AddCommMonoid M] (f : ℕ → M) {n N : ℕ} (hnN : n ≤ N)
    (hf : ∀ k, n < k → f k = 0) : ∑ k ∈ range (n + 1), f k = ∑ k ∈ range (N + 1), f k := by
  rw [← sum_range_add_sum_Ico f (show n + 1 ≤ N + 1 by omega)]
  rw [sum_eq_zero (s := Ico (n + 1) (N + 1)) (fun k hk => hf k (by rw [mem_Ico] at hk; omega)),
    add_zero]

theorem Aq_conv (c : ℤ) (n : ℕ) :
    ∑ j ∈ range (n + 1), (n.choose j : ℚ) * (c : ℚ) ^ j * Aq (n - j) =
      ∑ k ∈ range (n + 1), g k * (D c k n : ℚ) := by
  have hext : ∀ j ∈ range (n + 1), Aq (n - j) = ∑ k ∈ range (n + 1), g k * (D 0 k (n - j) : ℚ) := by
    intro j hj
    unfold Aq
    exact sum_range_extend _ (by omega) (fun k hk => by rw [D_eq_zero _ _ _ hk]; simp)
  rw [sum_congr rfl (fun j hj => by rw [hext j hj])]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [← D_conv c k n]
  push_cast
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem four_term (k n : ℕ) : D 0 k n - D 1 k n + D (-1) k n + D (-2) k n =
    2 * D (-2) k n - 2 * D (-2) (k + 2) n - D (-2) (k + 3) n := by
  have h1 := D_pascal 0 k n
  have h2 := D_pascal (-1) k n
  have h3 := D_pascal (-1) (k + 1) n
  have h4 := D_pascal (-2) k n
  have h5 := D_pascal (-2) (k + 1) n
  have h6 := D_pascal (-2) (k + 2) n
  norm_num at h1 h2 h3 h4 h5 h6
  linarith

theorem tele (E : ℕ → ℚ) (N : ℕ) :
    ∑ k ∈ range (N + 3), g k * (2 * E k - 2 * E (k + 2) - E (k + 3)) =
      2 * E 0 + 2 * E 1 - 2 * g (N + 3) * E (N + 3) - (2 * g (N + 2) + g (N + 1)) * E (N + 4)
        - g (N + 2) * E (N + 5) := by
  induction N with
  | zero =>
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rw [g_rec 0]
    simp only [g]
    ring
  | succ N ih =>
    rw [show N + 1 + 3 = (N + 3) + 1 by ring, sum_range_succ, ih]
    have hg := g_rec (N + 1)
    rw [show N + 1 + 3 = N + 4 by ring] at hg
    rw [show N + 3 + 1 = N + 4 by ring, show N + 1 + 2 = N + 3 by ring,
      show N + 1 + 1 = N + 2 by ring, show N + 1 + 4 = N + 5 by ring,
      show N + 1 + 5 = N + 6 by ring, show N + 3 + 2 = N + 5 by ring,
      show N + 3 + 3 = N + 6 by ring, hg]
    ring

theorem Aq_identity (n : ℕ) :
    Aq n - ∑ j ∈ range (n + 1), (n.choose j : ℚ) * (1 - (-1 : ℚ) ^ j - (-2 : ℚ) ^ j) * Aq (n - j) =
      2 * (-1 : ℚ) ^ n := by
  have hsplit : ∑ j ∈ range (n + 1), (n.choose j : ℚ) * (1 - (-1 : ℚ) ^ j - (-2 : ℚ) ^ j) *
      Aq (n - j) = ∑ j ∈ range (n + 1), (n.choose j : ℚ) * ((1 : ℤ) : ℚ) ^ j * Aq (n - j)
        - ∑ j ∈ range (n + 1), (n.choose j : ℚ) * ((-1 : ℤ) : ℚ) ^ j * Aq (n - j)
        - ∑ j ∈ range (n + 1), (n.choose j : ℚ) * ((-2 : ℤ) : ℚ) ^ j * Aq (n - j) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by push_cast; ring
  rw [hsplit, Aq_conv, Aq_conv, Aq_conv]
  have key : Aq n - (∑ k ∈ range (n + 1), g k * (D 1 k n : ℚ) -
      ∑ k ∈ range (n + 1), g k * (D (-1) k n : ℚ) - ∑ k ∈ range (n + 1), g k * (D (-2) k n : ℚ))
      = ∑ k ∈ range (n + 1), g k * (2 * (D (-2) k n : ℚ) - 2 * D (-2) (k + 2) n
          - D (-2) (k + 3) n) := by
    unfold Aq
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have hq : ((D 0 k n - D 1 k n + D (-1) k n + D (-2) k n : ℤ) : ℚ) =
        ((2 * D (-2) k n - 2 * D (-2) (k + 2) n - D (-2) (k + 3) n : ℤ) : ℚ) := by
      rw [four_term]
    push_cast at hq
    linear_combination g k * hq
  rw [key, sum_range_extend (fun k => g k * (2 * (D (-2) k n : ℚ) - 2 * D (-2) (k + 2) n
      - D (-2) (k + 3) n)) (show n ≤ n + 2 by omega) (fun k hk => by
        simp [D_eq_zero n _ k hk, D_eq_zero n _ (k + 2) (by omega),
          D_eq_zero n _ (k + 3) (by omega)])]
  rw [show n + 2 + 1 = n + 3 by ring, tele (fun s => (D (-2) s n : ℚ)) n]
  simp only [D_eq_zero n _ (n + 3) (by omega), D_eq_zero n _ (n + 4) (by omega),
    D_eq_zero n _ (n + 5) (by omega)]
  simp [D, fdiff, sum_range_succ]
  ring

theorem Aq_succ (n : ℕ) : Aq (n + 1) = (-1 : ℚ) ^ (n + 1) + 1 / 2 * ∑ i ∈ range (n + 1),
    ((n + 1).choose (i + 1) : ℚ) * (1 - (-1 : ℚ) ^ (i + 1) - (-2 : ℚ) ^ (i + 1)) * Aq (n - i) := by
  have := Aq_identity (n + 1)
  rw [sum_range_succ'] at this
  simp only [Nat.add_sub_add_right, Nat.choose_zero_right, pow_zero, Nat.sub_zero,
    Nat.cast_one] at this
  linear_combination this / 2

theorem a_eq_Aq (n : ℕ) : a n = Aq n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [a_zero']; simp [Aq, D, fdiff, g]
    | succ n =>
      rw [a_succ, Aq_succ]
      congr 2
      refine sum_congr rfl fun i hi => ?_
      rw [ih (n - i) (by omega)]

/- ### Integrality -/

theorem two_pow_half_dvd_factorial (k : ℕ) : 2 ^ (k / 2) ∣ k.factorial := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp
    | 1, _ => simp
    | (k + 2), ih =>
      have ih0 := ih k (by omega)
      rw [show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ, Nat.factorial_succ, Nat.factorial_succ,
        ← mul_assoc, mul_comm (2 ^ (k / 2)) 2]
      refine mul_dvd_mul ?_ ih0
      have := (Nat.even_mul_succ_self (k + 1)).two_dvd
      rwa [mul_comm] at this

theorem two_pow_dvd_D (k n : ℕ) : (2 : ℤ) ^ (k / 3) ∣ D 0 k n := by
  have h1 : (2 : ℤ) ^ (k / 3) ∣ (2 : ℤ) ^ (k / 2) := pow_dvd_pow 2 (by omega)
  have h2 : (2 : ℤ) ^ (k / 2) ∣ (k.factorial : ℤ) := by exact_mod_cast two_pow_half_dvd_factorial k
  exact h1.trans (h2.trans (factorial_dvd_D n 0 k))

/-- `E k n = D(0,k,n) / 2^⌊k/3⌋` (exact). -/
def E (k n : ℕ) : ℤ := D 0 k n / 2 ^ (k / 3)

theorem E_spec (k n : ℕ) : 2 ^ (k / 3) * E k n = D 0 k n := by
  exact Int.mul_ediv_cancel' (two_pow_dvd_D k n)

/-- Integer closed form. -/
def A (n : ℕ) : ℤ := ∑ k ∈ range (n + 1), h k * E k n

theorem A_cast (n : ℕ) : (A n : ℚ) = Aq n := by
  unfold A Aq
  push_cast
  refine sum_congr rfl fun k _ => ?_
  rw [h_eq, ← E_spec k n]
  push_cast; ring

theorem a_eq_A (n : ℕ) : a n = A n := by
  rw [a_eq_Aq, A_cast]

theorem a_num (n : ℕ) : (a n).num = A n := by
  rw [a_eq_A]; exact Rat.num_intCast _

/- ### Shared lemmas for Parts 2 and 3 -/

theorem fdiff_add (k : ℕ) (f f' : ℕ → ℤ) :
    fdiff k (fun j => f j + f' j) = fdiff k f + fdiff k f' := by
  unfold fdiff; rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring

theorem fdiff_sub (k : ℕ) (f f' : ℕ → ℤ) :
    fdiff k (fun j => f j - f' j) = fdiff k f - fdiff k f' := by
  unfold fdiff; rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring

theorem fdiff_const_mul (k : ℕ) (c : ℤ) (f : ℕ → ℤ) :
    fdiff k (fun j => c * f j) = c * fdiff k f := by
  unfold fdiff; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring

theorem fdiff_dvd (k : ℕ) (f : ℕ → ℤ) (q : ℤ) (hf : ∀ j, q ∣ f j) : q ∣ fdiff k f :=
  dvd_sum fun j _ => dvd_mul_of_dvd_right (hf j) _

/-- `b_k = D(0,k,n+P) - D(0,k,n) = fdiff k (j ↦ j^n (j^P - 1))`. -/
theorem D_sub_eq (k n P : ℕ) :
    D 0 k (n + P) - D 0 k n = fdiff k (fun j => (j : ℤ) ^ n * ((j : ℤ) ^ P - 1)) := by
  unfold D fdiff
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [add_zero]; ring

theorem A_sub_eq (n P : ℕ) :
    A (n + P) - A n = ∑ k ∈ range (n + P + 1), h k * (E k (n + P) - E k n) := by
  unfold A
  rw [sum_range_extend (fun k => h k * E k n) (show n ≤ n + P by omega)
    (fun k hk => by simp [E, D_eq_zero n 0 k hk])]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

end A370092

end

section

/-!
# A370092, Part 2: odd prime powers

For `q = p^α` (`p` an odd prime) and `n ≥ α`: `q ∣ A (n + φ q) - A n`.
-/

open Finset

namespace A370092

theorem prime_pow_dvd_term (p α n j : ℕ) (hp : p.Prime) (hn : α ≤ n) :
    ((p ^ α : ℕ) : ℤ) ∣ (j : ℤ) ^ n * ((j : ℤ) ^ Nat.totient (p ^ α) - 1) := by
  by_cases hpj : p ∣ j
  · apply dvd_mul_of_dvd_left
    have : p ^ α ∣ j ^ n := (pow_dvd_pow_of_dvd hpj α).trans (pow_dvd_pow j hn)
    exact_mod_cast this
  · apply dvd_mul_of_dvd_right
    have hcop : Nat.Coprime j (p ^ α) :=
      Nat.Coprime.pow_right _ (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpj))
    have hmod := Nat.ModEq.pow_totient hcop
    have := Nat.modEq_iff_dvd.mp hmod.symm
    push_cast at this
    exact this

theorem odd_E_diff (p α n k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hn : α ≤ n) :
    ((p ^ α : ℕ) : ℤ) ∣ E k (n + Nat.totient (p ^ α)) - E k n := by
  have hb : ((p ^ α : ℕ) : ℤ) ∣ (E k (n + Nat.totient (p ^ α)) - E k n) * 2 ^ (k / 3) := by
    rw [mul_comm, mul_sub, E_spec, E_spec, D_sub_eq]
    exact fdiff_dvd _ _ _ (fun j => prime_pow_dvd_term p α n j hp hn)
  have hcop : Nat.Coprime (p ^ α) (2 ^ (k / 3)) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)
  have hcop' : IsCoprime ((p ^ α : ℕ) : ℤ) (2 ^ (k / 3)) := by
    have := Nat.isCoprime_iff_coprime.mpr hcop
    push_cast at this ⊢
    exact this
  exact hcop'.dvd_of_dvd_mul_right hb

/-- Part 2: odd prime powers. -/
theorem A_odd (p α n : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hn : α ≤ n) :
    ((p ^ α : ℕ) : ℤ) ∣ A (n + Nat.totient (p ^ α)) - A n := by
  rw [A_sub_eq]
  exact dvd_sum fun k _ => dvd_mul_of_dvd_right (odd_E_diff p α n k hp hp2 hn) _

end A370092

end

section

/-!
# A370092, Part 3: powers of two (elementary replacement of Amice's theorem)

With `P = 2^(m+1)`, `n ≥ m + 3` and `F j = j^n (j^P - 1)`:
Lemma B: `2^(m + 2 + ⌊k/3⌋) ∣ fdiff k F`; hence `2^(m+2) ∣ A (n + 2^(m+1)) - A n`.
(PLAN.md's `m` is `m + 1` here.)
-/

open Finset Polynomial

namespace A370092

/-- `F n P j = j^n (j^P - 1)`. -/
def F (n P : ℕ) (j : ℕ) : ℤ := (j : ℤ) ^ n * ((j : ℤ) ^ P - 1)

/- ### (i) The operator identity via `ℤ[X]` -/

/-- The linear functional `X^s ↦ f s`. -/
noncomputable def L (f : ℕ → ℤ) : ℤ[X] →ₗ[ℤ] ℤ :=
  Polynomial.lsum (fun s => LinearMap.smulRight LinearMap.id (f s))

theorem L_monomial (f : ℕ → ℤ) (s : ℕ) (c : ℤ) : L f (monomial s c) = c * f s := by
  simp [L, Polynomial.lsum_apply, sum_monomial_index]

theorem L_C_mul (f : ℕ → ℤ) (c : ℤ) (p : ℤ[X]) : L f (C c * p) = c * L f p := by
  rw [C_mul', map_smul, smul_eq_mul]

theorem X_sub_one_pow_eq (k : ℕ) : (X - 1 : ℤ[X]) ^ k =
    ∑ m ∈ range (k + 1), C ((-1 : ℤ) ^ (m + k) * (k.choose m : ℤ)) * X ^ m := by
  rw [sub_pow]
  refine sum_congr rfl fun m _ => ?_
  simp only [one_pow, mul_one, map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

theorem L_X_sub_one_pow (f : ℕ → ℤ) (k : ℕ) : L f ((X - 1) ^ k) = fdiff k f := by
  rw [X_sub_one_pow_eq, map_sum]
  unfold fdiff
  refine sum_congr rfl fun m _ => ?_
  rw [C_mul_X_pow_eq_monomial, L_monomial]

theorem L_X_pow_mul_expand (f : ℕ → ℤ) (l : ℕ) (p : ℤ[X]) :
    L f (X ^ l * expand ℤ 2 p) = L (fun t => f (l + 2 * t)) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, map_add, map_add, hp, hq]
  | monomial t c =>
    rw [expand_monomial, X_pow_mul_monomial, L_monomial, L_monomial,
      show t * 2 + l = l + 2 * t by ring]

theorem L_X_sub_one_pow_mul_expand (f : ℕ → ℤ) (r : ℕ) (p : ℤ[X]) :
    L f ((X - 1) ^ r * expand ℤ 2 p) = ∑ l ∈ range (r + 1),
      (-1 : ℤ) ^ (l + r) * (r.choose l : ℤ) * L (fun t => f (l + 2 * t)) p := by
  rw [X_sub_one_pow_eq, sum_mul, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_assoc, L_C_mul, L_X_pow_mul_expand]

theorem poly_identity (r e : ℕ) : ((X - 1 : ℤ[X]) ^ (2 * r + e)) = ∑ i ∈ range (r + 1),
    ((r.choose i : ℤ) * (-2) ^ i) • ((X - 1) ^ (i + e) * expand ℤ 2 ((X - 1) ^ (r - i))) := by
  have hsq : (X - 1 : ℤ[X]) ^ 2 = (-2 : ℤ[X]) * (X - 1) + expand ℤ 2 (X - 1) := by
    simp only [map_sub, expand_X, map_one]; ring
  rw [show 2 * r + e = e + 2 * r by ring, pow_add, pow_mul, hsq, add_pow, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [zsmul_eq_mul, map_pow, mul_pow]
  push_cast
  ring

theorem op_identity (f : ℕ → ℤ) (r e : ℕ) :
    fdiff (2 * r + e) f = ∑ i ∈ range (r + 1), ((r.choose i : ℤ) * (-2) ^ i) *
      ∑ l ∈ range (i + e + 1), (-1 : ℤ) ^ (l + (i + e)) * ((i + e).choose l : ℤ) *
        fdiff (r - i) (fun t => f (l + 2 * t)) := by
  rw [← L_X_sub_one_pow, poly_identity, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, L_X_sub_one_pow_mul_expand]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  rw [L_X_sub_one_pow]

/- ### (ii) Differences of polynomial functions -/

theorem factorial_dvd_fdiff_eval (b : ℕ) (Q : ℤ[X]) :
    (b.factorial : ℤ) ∣ fdiff b (fun t => Q.eval (t : ℤ)) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    rw [fdiff_add]; exact dvd_add hp hq
  | monomial s c =>
    simp only [eval_monomial]
    rw [fdiff_const_mul]
    apply dvd_mul_of_dvd_right
    have := factorial_dvd_D s 0 b
    unfold D at this; simpa using this

theorem fdiff_dvd_of_poly (b s : ℕ) (φ : ℕ → ℤ) (Q : ℤ[X])
    (hQ : ∀ t : ℕ, φ t = 2 ^ s * Q.eval (t : ℤ)) : (2 ^ s * b.factorial : ℤ) ∣ fdiff b φ := by
  have : φ = fun t : ℕ => 2 ^ s * Q.eval (t : ℤ) := funext hQ
  rw [this, fdiff_const_mul]
  exact mul_dvd_mul_left _ (factorial_dvd_fdiff_eval b Q)

/- ### (iii) `(1+2y)^(2^(m+1)) = 1 + 2^(m+2) y(y+1) + 2^(m+3) R(y)` -/

theorem one_add_two_pow (m : ℕ) : ∃ R : ℤ[X], ∀ y : ℤ,
    (1 + 2 * y) ^ (2 ^ (m + 1)) = 1 + 2 ^ (m + 2) * (y * (y + 1)) + 2 ^ (m + 3) * R.eval y := by
  induction m with
  | zero => exact ⟨0, fun y => by simp only [eval_zero, mul_zero, add_zero]; ring⟩
  | succ m ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨R + C (2 ^ m) * (X * (X + 1) + 2 * R) ^ 2, fun y => ?_⟩
    rw [pow_succ 2 (m + 1), pow_mul, hR y]
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one, eval_ofNat]
    ring

/- ### (iv) The two residue classes -/

theorem F_even (n P l : ℕ) :
    ∃ Q : ℤ[X], ∀ t : ℕ, F n P (2 * l + 2 * t) = 2 ^ n * Q.eval (t : ℤ) := by
  refine ⟨(X + C (l : ℤ)) ^ n * ((C 2 * (X + C (l : ℤ))) ^ P - 1), fun t => ?_⟩
  simp only [F, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_sub, eval_one]
  push_cast
  rw [show (2 * (l : ℤ) + 2 * t) = 2 * ((t : ℤ) + l) by ring, mul_pow]
  ring

theorem F_odd (n m l : ℕ) :
    ∃ Q : ℤ[X], ∀ t : ℕ, F n (2 ^ (m + 1)) (2 * l + 1 + 2 * t) = 2 ^ (m + 2) * Q.eval (t : ℤ) := by
  obtain ⟨R, hR⟩ := one_add_two_pow m
  refine ⟨(1 + 2 * (X + C (l : ℤ))) ^ n * ((X + C (l : ℤ)) * (X + C (l : ℤ) + 1) +
    2 * R.comp (X + C (l : ℤ))), fun t => ?_⟩
  simp only [F]
  push_cast
  rw [show (2 * (l : ℤ) + 1 + 2 * t) = 1 + 2 * ((t : ℤ) + l) by ring, hR]
  simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one, eval_comp, eval_ofNat]
  ring

theorem F_one (n m : ℕ) : ∃ Q : ℤ[X], ∀ t : ℕ, F n (2 ^ (m + 1)) (1 + 2 * t) =
    2 ^ (m + 2) * ((t : ℤ) * (t + 1)) + 2 ^ (m + 3) * Q.eval (t : ℤ) := by
  obtain ⟨R, hR⟩ := one_add_two_pow m
  obtain ⟨W, hW⟩ := sub_dvd_pow_sub_pow (1 + 2 * X : ℤ[X]) 1 n
  have hW' : ∀ y : ℤ, (1 + 2 * y) ^ n = 1 + 2 * y * W.eval y := by
    intro y
    have := congrArg (eval y) hW
    simp only [eval_sub, eval_pow, eval_add, eval_mul, eval_X, eval_one, one_pow,
      eval_ofNat] at this
    linear_combination this
  refine ⟨R + X * W * (X * (X + 1)) + 2 * X * W * R, fun t => ?_⟩
  simp only [F]
  push_cast
  rw [hR, hW']
  simp only [eval_mul, eval_add, eval_X, eval_one, eval_ofNat]
  ring

theorem class_bound_even (n P l b : ℕ) :
    (2 ^ n * b.factorial : ℤ) ∣ fdiff b (fun t => F n P (2 * l + 2 * t)) := by
  obtain ⟨Q, hQ⟩ := F_even n P l
  exact fdiff_dvd_of_poly b n _ Q hQ

theorem class_bound (n m l b : ℕ) (hn : m + 3 ≤ n) :
    (2 ^ (m + 2) * b.factorial : ℤ) ∣ fdiff b (fun t => F n (2 ^ (m + 1)) (l + 2 * t)) := by
  rcases Nat.even_or_odd' l with ⟨l', rfl | rfl⟩
  · exact (mul_dvd_mul_right (pow_dvd_pow 2 (by omega)) _).trans (class_bound_even n _ l' b)
  · obtain ⟨Q, hQ⟩ := F_odd n m l'
    exact fdiff_dvd_of_poly b (m + 2) _ Q hQ

theorem fdiff_tt1 (r : ℕ) (hr : r ≠ 2) :
    (2 * r.factorial : ℤ) ∣ fdiff r (fun t => (t : ℤ) * (t + 1)) := by
  match r, hr with
  | 0, _ => simp [fdiff]
  | 1, _ => norm_num [fdiff, sum_range_succ]
  | 2, h => exact absurd rfl h
  | (r + 3), _ =>
    have : fdiff (r + 3) (fun t => (t : ℤ) * (t + 1)) = D 0 (r + 3) 2 + D 0 (r + 3) 1 := by
      unfold D; rw [← fdiff_add]; congr 1; funext t; ring
    rw [this, D_eq_zero 2 0 (r + 3) (by omega), D_eq_zero 1 0 (r + 3) (by omega)]; simp

theorem class_bound_one (n m r : ℕ) (hr : r ≠ 2) :
    (2 ^ (m + 3) * r.factorial : ℤ) ∣ fdiff r (fun t => F n (2 ^ (m + 1)) (1 + 2 * t)) := by
  obtain ⟨Q, hQ⟩ := F_one n m
  have : (fun t => F n (2 ^ (m + 1)) (1 + 2 * t)) =
      fun t : ℕ => 2 ^ (m + 2) * ((t : ℤ) * (t + 1)) + 2 ^ (m + 3) * Q.eval (t : ℤ) := funext hQ
  rw [this, fdiff_add, fdiff_const_mul, fdiff_const_mul]
  apply dvd_add
  · obtain ⟨c, hc⟩ := fdiff_tt1 r hr
    rw [hc]; exact ⟨c, by ring⟩
  · exact mul_dvd_mul_left _ (factorial_dvd_fdiff_eval r Q)

/- ### (v)–(vii) 2-adic bookkeeping and Lemma B -/

theorem not_two_pow_dvd_factorial (i : ℕ) (hi : 1 ≤ i) : ¬ 2 ^ i ∣ i.factorial := by
  intro h
  have h1 := Nat.emultiplicity_two_factorial_lt (show i ≠ 0 by omega)
  have h2 := (pow_dvd_iff_le_emultiplicity).mp h
  exact absurd h2 (not_le.mpr h1)

theorem two_pow_aux (Y i s : ℕ) (hi : 1 ≤ i) (hY : Y ≠ 0) (h : 2 ^ s ∣ Y * i.factorial) :
    2 ^ (s + 1) ∣ Y * 2 ^ i := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf : i.factorial ≠ 0 := Nat.factorial_ne_zero i
  have hv : padicValNat 2 i.factorial < i := by
    by_contra hc; push_neg at hc
    exact not_two_pow_dvd_factorial i hi ((padicValNat_dvd_iff_le hf).mpr hc)
  have h1 := (padicValNat_dvd_iff_le (mul_ne_zero hY hf)).mp h
  rw [padicValNat.mul hY hf] at h1
  rw [padicValNat_dvd_iff_le (mul_ne_zero hY (by positivity)), padicValNat.mul hY (by positivity),
    padicValNat.prime_pow]
  omega

theorem two_pow_fact4 (r : ℕ) : 2 ^ (r / 2 + r / 4) ∣ r.factorial := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    match r, ih with
    | 0, _ => decide
    | 1, _ => decide
    | 2, _ => decide
    | 3, _ => decide
    | (r + 4), ih =>
      have ih0 := ih r (by omega)
      rw [show (r + 4) / 2 + (r + 4) / 4 = (r / 2 + r / 4) + 3 by omega, pow_add]
      have h24 : r.factorial * (4).factorial ∣ (r + 4).factorial :=
        Nat.factorial_mul_factorial_dvd_factorial_add r 4
      have h8 : 2 ^ 3 ∣ (4).factorial := by decide
      exact (mul_dvd_mul ih0 h8).trans h24

/-- The `i`-th term of the operator identity for `F`. -/
def T (n m r e i : ℕ) : ℤ := ((r.choose i : ℤ) * (-2) ^ i) *
  ∑ l ∈ range (i + e + 1), (-1 : ℤ) ^ (l + (i + e)) * ((i + e).choose l : ℤ) *
    fdiff (r - i) (fun t => F n (2 ^ (m + 1)) (l + 2 * t))

theorem T_bound (n m r e i s : ℕ) (hn : m + 3 ≤ n) (hi : 1 ≤ i) (hir : i ≤ r)
    (hs : 2 ^ s ∣ r.factorial) : (2 : ℤ) ^ (m + 3 + s) ∣ T n m r e i := by
  unfold T
  have hS : (2 ^ (m + 2) * (r - i).factorial : ℤ) ∣ ∑ l ∈ range (i + e + 1),
      (-1 : ℤ) ^ (l + (i + e)) * ((i + e).choose l : ℤ) *
        fdiff (r - i) (fun t => F n (2 ^ (m + 1)) (l + 2 * t)) :=
    dvd_sum fun l _ => dvd_mul_of_dvd_right (class_bound n m l (r - i) hn) _
  have h2i : (2 : ℤ) ^ i ∣ (-2) ^ i := pow_dvd_pow_of_dvd (by norm_num) i
  have hY : 2 ^ (s + 1) ∣ (r.choose i * (r - i).factorial) * 2 ^ i := by
    apply two_pow_aux _ i s hi (mul_ne_zero (Nat.choose_pos hir).ne' (Nat.factorial_ne_zero _))
    rw [mul_right_comm, Nat.choose_mul_factorial_mul_factorial hir]
    exact hs
  have hY' : (2 : ℤ) ^ (s + 1) ∣ (r.choose i : ℤ) * ((r - i).factorial : ℤ) * 2 ^ i := by
    exact_mod_cast hY
  refine dvd_trans ?_ (mul_dvd_mul (mul_dvd_mul_left _ h2i) hS)
  have : (2 : ℤ) ^ (m + 3 + s) = 2 ^ (m + 2) * 2 ^ (s + 1) := by rw [← pow_add]; ring_nf
  rw [this]
  obtain ⟨c, hc⟩ := hY'
  exact ⟨c, by linear_combination (2 : ℤ) ^ (m + 2) * hc⟩

theorem T_zero_bound (n m r e : ℕ) (hn : m + 3 ≤ n) :
    (2 ^ (m + 2) * r.factorial : ℤ) ∣ T n m r e 0 := by
  unfold T
  simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, Nat.sub_zero, zero_add]
  exact dvd_sum fun l _ => dvd_mul_of_dvd_right (class_bound n m l r hn) _

theorem T_zero_bound' (n m r e : ℕ) (hn : m + 3 ≤ n) (he : e < 2) (hr : r ≠ 2) :
    (2 ^ (m + 3) * r.factorial : ℤ) ∣ T n m r e 0 := by
  have heven : (2 ^ (m + 3) * r.factorial : ℤ) ∣ fdiff r (fun t => F n (2 ^ (m + 1)) (0 + 2 * t)) := by
    have := class_bound_even n (2 ^ (m + 1)) 0 r
    simp only [mul_zero, zero_add] at this ⊢
    exact (mul_dvd_mul_right (pow_dvd_pow 2 hn) _).trans this
  unfold T
  simp only [Nat.choose_zero_right, pow_zero, Nat.cast_one, one_mul, Nat.sub_zero, zero_add]
  interval_cases e
  · rw [sum_range_one]
    exact dvd_mul_of_dvd_right (by simpa using heven) _
  · rw [sum_range_succ, sum_range_one]
    apply dvd_add
    · exact dvd_mul_of_dvd_right (by simpa using heven) _
    · exact dvd_mul_of_dvd_right (class_bound_one n m r hr) _

theorem lemmaB (n m k : ℕ) (hn : m + 3 ≤ n) :
    (2 : ℤ) ^ (m + 2 + k / 3) ∣ fdiff k (F n (2 ^ (m + 1))) := by
  obtain ⟨r, e, he2, rfl⟩ : ∃ r e, e < 2 ∧ k = 2 * r + e :=
    ⟨k / 2, k % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 2).symm⟩
  rw [op_identity]
  change (2 : ℤ) ^ (m + 2 + (2 * r + e) / 3) ∣ ∑ i ∈ range (r + 1), T n m r e i
  rw [sum_range_succ']
  by_cases hr2 : r = 2
  · subst hr2
    have hk3 : (2 * 2 + e) / 3 = 1 := by omega
    rw [hk3]
    apply dvd_add
    · apply dvd_sum; intro i hi
      rw [mem_range] at hi
      exact (pow_dvd_pow 2 (by omega)).trans
        (T_bound n m 2 e (i + 1) 1 hn (by omega) (by omega) (by decide))
    · have := T_zero_bound n m 2 e hn
      have h2 : ((2 : ℤ) ^ (m + 2) * ((2 : ℕ).factorial : ℤ)) = 2 ^ (m + 2 + 1) := by
        norm_num [Nat.factorial]; ring
      rwa [h2] at this
  · have hineq : (2 * r + e) / 3 ≤ r / 2 + r / 4 + 1 := by omega
    have hs : 2 ^ ((2 * r + e) / 3 - 1) ∣ r.factorial :=
      (pow_dvd_pow 2 (Nat.sub_le_iff_le_add.mpr hineq)).trans (two_pow_fact4 r)
    apply dvd_add
    · apply dvd_sum; intro i hi
      rw [mem_range] at hi
      exact (pow_dvd_pow 2 (by omega)).trans
        (T_bound n m r e (i + 1) _ hn (by omega) (by omega) hs)
    · have h0 := T_zero_bound' n m r e hn he2 hr2
      have hs' : (2 : ℤ) ^ ((2 * r + e) / 3 - 1) ∣ (r.factorial : ℤ) := by exact_mod_cast hs
      refine dvd_trans ?_ h0
      refine dvd_trans (pow_dvd_pow 2 (show m + 2 + (2 * r + e) / 3 ≤
        (m + 3) + ((2 * r + e) / 3 - 1) by omega)) ?_
      rw [pow_add]
      exact mul_dvd_mul_left _ hs'

theorem two_E_diff (n m k : ℕ) (hn : m + 3 ≤ n) :
    (2 : ℤ) ^ (m + 2) ∣ E k (n + 2 ^ (m + 1)) - E k n := by
  have h1 : (2 : ℤ) ^ (k / 3) * 2 ^ (m + 2) ∣ 2 ^ (k / 3) * (E k (n + 2 ^ (m + 1)) - E k n) := by
    rw [mul_sub, E_spec, E_spec, D_sub_eq, ← pow_add, add_comm (k / 3)]
    exact lemmaB n m k hn
  exact (mul_dvd_mul_iff_left (by positivity)).mp h1

/-- Part 3: powers of two. -/
theorem A_two (n m : ℕ) (hn : m + 3 ≤ n) : (2 : ℤ) ^ (m + 2) ∣ A (n + 2 ^ (m + 1)) - A n := by
  rw [A_sub_eq]
  exact dvd_sum fun k _ => dvd_mul_of_dvd_right (two_E_diff n m k hn) _

end A370092

end

section

/-!
# A370092, Part 4: assembly

The statement is taken from the Formal Conjectures file
`FormalConjectures/OEIS/Auto/370092_862cfcda.lean` (commit 67338a1), imported unchanged: the final
theorem is stated as `type_of% @oeis_370092_conjecture_0`. Period `P := φ(k)`, start `N := k + 2`.
-/

open Finset

namespace A370092

theorem A_periodic_mul (q : ℤ) (T N : ℕ) (hT : ∀ n, N ≤ n → q ∣ A (n + T) - A n) :
    ∀ c n, N ≤ n → q ∣ A (n + c * T) - A n := by
  intro c
  induction c with
  | zero => intro n _; simp
  | succ c ih =>
    intro n hn
    have h1 := hT (n + c * T) (by omega)
    have h2 := ih n hn
    rw [show n + (c + 1) * T = n + c * T + T by ring]
    have := dvd_add h1 h2
    rwa [sub_add_sub_cancel] at this

theorem A_periodic_dvd (q : ℤ) (T N M : ℕ) (hT : ∀ n, N ≤ n → q ∣ A (n + T) - A n)
    (hTM : T ∣ M) : ∀ n, N ≤ n → q ∣ A (n + M) - A n := by
  obtain ⟨c, rfl⟩ := hTM
  intro n hn
  rw [mul_comm]
  exact A_periodic_mul q T N hT c n hn

theorem prime_pow_dvd_A (k p j : ℕ) (hk : 2 < k) (hp : p.Prime) (hpk : p ^ j ∣ k) (n : ℕ)
    (hn : k + 2 ≤ n) : ((p ^ j : ℕ) : ℤ) ∣ A (n + Nat.totient k) - A n := by
  have hjk : j < k := by
    have h1 : p ^ j ≤ k := Nat.le_of_dvd (by omega) hpk
    have h2 : j < p ^ j := Nat.lt_pow_self hp.one_lt
    omega
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  by_cases hp2 : p = 2
  · subst hp2
    rcases Nat.lt_or_ge j 2 with hj1 | hj2
    · have hj1' : j = 1 := by omega
      subst hj1'
      have h4 : ∀ n, 3 ≤ n → ((2 ^ 1 : ℕ) : ℤ) ∣ A (n + 2) - A n := by
        intro n hn
        have := A_two n 0 (by omega)
        exact (show ((2 ^ 1 : ℕ) : ℤ) ∣ 2 ^ (0 + 2) by norm_num).trans this
      exact A_periodic_dvd _ 2 3 _ h4 (Nat.totient_even hk).two_dvd n (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
      have h4 : ∀ n, m + 3 ≤ n → ((2 ^ (m + 2) : ℕ) : ℤ) ∣ A (n + 2 ^ (m + 1)) - A n := by
        intro n hn; push_cast; exact A_two n m hn
      have hT : 2 ^ (m + 1) ∣ Nat.totient k := by
        have := Nat.totient_dvd_of_dvd hpk
        rw [show m + 2 = (m + 1) + 1 from rfl, Nat.totient_prime_pow_succ Nat.prime_two] at this
        simpa using this
      exact A_periodic_dvd _ _ (m + 3) _ h4 hT n (by omega)
  · have h4 : ∀ n, j ≤ n → ((p ^ j : ℕ) : ℤ) ∣ A (n + Nat.totient (p ^ j)) - A n :=
      fun n hn => A_odd p j n hp hp2 hn
    exact A_periodic_dvd _ _ j _ h4 (Nat.totient_dvd_of_dvd hpk) n (by omega)

theorem k_dvd (k : ℕ) (hk : 2 < k) (n : ℕ) (hn : k + 2 ≤ n) :
    (k : ℤ) ∣ A (n + Nat.totient k) - A n := by
  rw [Int.natCast_dvd]
  refine (Nat.dvd_iff_prime_pow_dvd_dvd _ k).mpr fun p j hp hpk => ?_
  exact Int.natCast_dvd.mp (prime_pow_dvd_A k p j hk hp hpk n hn)

end A370092

end

theorem OMA.a370092_bridge (n : ℕ) : OMA.S_oeis_a370092.a n = a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [OMA.S_oeis_a370092.a, a]
    | succ m =>
      rw [OMA.S_oeis_a370092.a, a]
      congr 2
      refine Finset.sum_congr rfl (fun k hk => ?_)
      rw [ih _ (by have := Finset.mem_range.mp hk; omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a370092.main := by
  intro k hk
  refine ⟨Nat.totient k, dvd_refl _, k + 2, fun n hn => ?_⟩
  unfold OMA.S_oeis_a370092.aModK
  rw [OMA.a370092_bridge, OMA.a370092_bridge, A370092.a_num, A370092.a_num]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (dvd_sub_comm.mp (A370092.k_dvd k hk n hn))

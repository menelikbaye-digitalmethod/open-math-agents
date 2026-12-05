import OMAStatements.S_oeis_a289329
import Mathlib

/-!
Proof of the conjecture of OEIS A289329: the Nim counting polynomials p_n(x) have positive
integer coefficients.

Write n = m + 1 (the case n = 0 is p_0 = 1). Let `G m i` be the coefficient of t^i in
(t+1)^2 (t+3)^m, and `V i x` the coefficient of X^x in 1/(1-X)^i (so `V 0 x = [x = 0]` and
`V (i+1) x = C(x+i, i)`). With `K m x = Σ_i G m i * V i x` we show
`2^x * K m x = 2^(m+2) * nim x (m+1)` for all x, by induction from the linear recurrence
`nim (x+1) (n+1) + 3 nim x n = 2 nim x (n+1) + 2 nim (x+1) n + [x = n = 0]`, which `K` also
satisfies because multiplying by (t+3) matches it and `V` obeys Pascal's rule.
For x ≥ 1 the term `V 0 x` vanishes, so `(m+1)! * K m x` is the value at x of
`Σ_{i ≤ m+1} G m (i+1) * ((m+1)!/i!) * (x+1)(x+2)...(x+i)`, a polynomial with nonnegative
coefficients whose top term `(x+1)...(x+m+1)` has all coefficients positive.
-/

namespace OMA.A289329Proof

open OMA.S_oeis_a289329 Polynomial

/-! ## The Nim count -/

theorem nim_eq (x n : ℕ) :
    nim x n = (if x = 0 ∧ n = 0 then 1 else 0) + (∑ i : Fin x, nim i n) + ∑ j : Fin n, nim x j := by
  rw [nim]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp

theorem sumx (x n : ℕ) : (∑ i : Fin (x + 1), nim i n) = (∑ i : Fin x, nim i n) + nim x n := by
  rw [Fin.sum_univ_castSucc]
  simp

theorem sumn (x n : ℕ) : (∑ j : Fin (n + 1), nim x j) = (∑ j : Fin n, nim x j) + nim x n := by
  rw [Fin.sum_univ_castSucc]
  simp

theorem nim_rec (x n : ℕ) :
    nim (x + 1) (n + 1) + 3 * nim x n
      = 2 * nim x (n + 1) + 2 * nim (x + 1) n + (if x = 0 ∧ n = 0 then 1 else 0) := by
  have e1 := nim_eq (x + 1) (n + 1)
  have e2 := nim_eq x (n + 1)
  have e3 := nim_eq (x + 1) n
  have e4 := nim_eq x n
  rw [sumx, sumn] at e1
  rw [sumn] at e2
  rw [sumx] at e3
  simp only [Nat.add_one_ne_zero, false_and, and_false, if_false] at e1 e2 e3
  omega

theorem nim_zero_zero : nim 0 0 = 1 := by
  rw [nim_eq]; simp

theorem nim_succ_zero (x : ℕ) : nim (x + 1) 0 = 2 ^ x := by
  induction x with
  | zero =>
    rw [nim_eq, sumx, nim_zero_zero]; simp
  | succ x ih =>
    have e2 : nim (x + 1) 0 = ∑ i : Fin (x + 1), nim i 0 := by rw [nim_eq]; simp
    have e1 : nim (x + 1 + 1) 0 = (∑ i : Fin (x + 1), nim i 0) + nim (x + 1) 0 := by
      rw [nim_eq, sumx]; simp
    rw [pow_succ]
    omega

theorem nim_zero_succ_succ (n : ℕ) : nim 0 (n + 2) = 2 * nim 0 (n + 1) := by
  have e1 := nim_eq 0 (n + 2)
  have e2 := nim_eq 0 (n + 1)
  rw [sumn] at e1
  simp only [Nat.add_one_ne_zero, and_false, if_false, Finset.univ_eq_empty,
    Finset.sum_empty] at e1 e2
  omega

theorem nim_zero_one : nim 0 1 = 1 := by
  rw [nim_eq, sumn, nim_zero_zero]; simp

/-! ## The closed form -/

/-- Coefficient of t^i in (t+1)^2 (t+3)^m. -/
def G : ℕ → ℕ → ℕ
  | 0, i => if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 1 else 0
  | m + 1, 0 => 3 * G m 0
  | m + 1, i + 1 => 3 * G m (i + 1) + G m i

/-- Coefficient of X^x in 1/(1-X)^i. -/
def V : ℕ → ℕ → ℕ
  | 0, x => if x = 0 then 1 else 0
  | i + 1, x => (x + i).choose i

def K (m x : ℕ) : ℕ := ∑ i ∈ Finset.range (m + 3), G m i * V i x

theorem G_vanish : ∀ m i, m + 3 ≤ i → G m i = 0 := by
  intro m
  induction m with
  | zero =>
    intro i hi
    simp only [G]
    split_ifs <;> omega
  | succ m ih =>
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [G]
    rw [ih (j + 1) (by omega), ih j (by omega)]

theorem G_top : ∀ m, G m (m + 2) = 1 := by
  intro m
  induction m with
  | zero => simp [G]
  | succ m ih =>
    show 3 * G m (m + 3) + G m (m + 2) = 1
    rw [G_vanish m (m + 3) le_rfl, ih]

theorem V_pascal (i x : ℕ) : V (i + 1) (x + 1) = V (i + 1) x + V i (x + 1) := by
  cases i with
  | zero => simp [V]
  | succ j =>
    simp only [V]
    rw [show x + 1 + (j + 1) = (x + j + 1) + 1 by omega, Nat.choose_succ_succ,
      show x + (j + 1) = x + j + 1 by omega, show x + 1 + j = x + j + 1 by omega]
    ring

theorem V_zero (i : ℕ) : V i 0 = 1 := by
  cases i with
  | zero => simp [V]
  | succ j => simp [V]

/-- Auxiliary sum: the part of `K (m+1)` coming from the factor t. -/
def S (m y : ℕ) : ℕ := ∑ j ∈ Finset.range (m + 3), G m j * V (j + 1) y

theorem K_succ (m y : ℕ) : K (m + 1) y = 3 * K m y + S m y := by
  unfold K S
  have hL : ∑ i ∈ Finset.range (m + 1 + 3), G (m + 1) i * V i y
      = ∑ j ∈ Finset.range (m + 3), G (m + 1) (j + 1) * V (j + 1) y + G (m + 1) 0 * V 0 y :=
    Finset.sum_range_succ' _ _
  have hR : ∑ i ∈ Finset.range (m + 3), G m i * V i y
      = ∑ j ∈ Finset.range (m + 2), G m (j + 1) * V (j + 1) y + G m 0 * V 0 y :=
    Finset.sum_range_succ' _ _
  have hR2 : ∑ j ∈ Finset.range (m + 3), G m (j + 1) * V (j + 1) y
      = ∑ j ∈ Finset.range (m + 2), G m (j + 1) * V (j + 1) y + G m (m + 2 + 1) * V (m + 2 + 1) y :=
    Finset.sum_range_succ _ _
  have hz : G m (m + 2 + 1) = 0 := G_vanish m _ (by omega)
  have hG : ∀ j ∈ Finset.range (m + 3), G (m + 1) (j + 1) * V (j + 1) y
      = 3 * (G m (j + 1) * V (j + 1) y) + G m j * V (j + 1) y := by
    intro j _; simp only [G]; ring
  have hG0 : G (m + 1) 0 = 3 * G m 0 := rfl
  rw [hL, hR, Finset.sum_congr rfl hG, Finset.sum_add_distrib, ← Finset.mul_sum, hR2, hz, hG0]
  ring

theorem S_zero (m : ℕ) : S m 0 = K m 0 := by
  unfold S K
  simp [V_zero]

theorem S_succ (m x : ℕ) : S m (x + 1) = S m x + K m (x + 1) := by
  unfold S K
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [V_pascal]; ring

theorem K_zero_base (x : ℕ) : 4 * nim x 1 = 2 ^ x * K 0 x := by
  induction x with
  | zero => simp [K, G, V, Finset.sum_range_succ, nim_zero_one]
  | succ x ih =>
    have hr := nim_rec x 0
    have hK : ∀ y, K 0 y = V 0 y + 2 + (y + 1) := by
      intro y; simp [K, G, V, Finset.sum_range_succ]; try ring
    rw [hK] at ih ⊢
    rw [nim_succ_zero] at hr
    cases x with
    | zero =>
      simp [V, nim_zero_zero] at hr ih ⊢
      omega
    | succ y =>
      rw [nim_succ_zero] at hr
      simp only [V, Nat.add_one_ne_zero, if_false, and_false, false_and] at hr ih ⊢
      have h2 : (2 : ℕ) ^ (y + 2) = 2 * 2 ^ (y + 1) := by ring
      have h3 : (2 : ℕ) ^ (y + 1) = 2 * 2 ^ y := by ring
      rw [h2]
      rw [h3] at hr ih ⊢
      nlinarith

theorem K_main : ∀ m x, 2 ^ x * K m x = 2 ^ (m + 2) * nim x (m + 1) := by
  intro m
  induction m with
  | zero =>
    intro x
    rw [← K_zero_base]; ring
  | succ m ih =>
    intro x
    induction x with
    | zero =>
      have h0 : K (m + 1) 0 = 4 * K m 0 := by rw [K_succ, S_zero]; ring
      have := ih 0
      rw [nim_zero_succ_succ]
      simp only [pow_zero, one_mul] at this ⊢
      rw [h0, this]
      ring
    | succ x ihx =>
      have hr := nim_rec x (m + 1)
      simp only [Nat.add_one_ne_zero, and_false, if_false, add_zero] at hr
      have k1 := K_succ m (x + 1)
      have k0 := K_succ m x
      have s1 := S_succ m x
      have i1 := ih (x + 1)
      have i0 := ih x
      have hrz : ((nim (x + 1) (m + 2) : ℕ) : ℤ) + 3 * nim x (m + 1)
          = 2 * nim x (m + 2) + 2 * nim (x + 1) (m + 1) := by exact_mod_cast hr
      have k1z : ((K (m + 1) (x + 1) : ℕ) : ℤ) = 3 * K m (x + 1) + S m (x + 1) := by exact_mod_cast k1
      have k0z : ((K (m + 1) x : ℕ) : ℤ) = 3 * K m x + S m x := by exact_mod_cast k0
      have s1z : ((S m (x + 1) : ℕ) : ℤ) = S m x + K m (x + 1) := by exact_mod_cast s1
      have i1z : (2 : ℤ) ^ (x + 1) * K m (x + 1) = 2 ^ (m + 2) * nim (x + 1) (m + 1) := by
        exact_mod_cast i1
      have i0z : (2 : ℤ) ^ x * K m x = 2 ^ (m + 2) * nim x (m + 1) := by exact_mod_cast i0
      have ihz : (2 : ℤ) ^ x * K (m + 1) x = 2 ^ (m + 1 + 2) * nim x (m + 1 + 1) := by
        exact_mod_cast ihx
      have goal : (2 : ℤ) ^ (x + 1) * K (m + 1) (x + 1) = 2 ^ (m + 1 + 2) * nim (x + 1) (m + 1 + 1) := by
        rw [k1z, s1z]
        have k0' : (S m x : ℤ) = K (m + 1) x - 3 * K m x := by linarith
        rw [k0']
        have e : (2 : ℤ) ^ (x + 1) * (3 * K m (x + 1) + (K (m + 1) x - 3 * K m x + K m (x + 1)))
            = 2 * (2 ^ x * K (m + 1) x) + 4 * (2 ^ (x + 1) * K m (x + 1)) - 6 * (2 ^ x * K m x) := by
          ring
        rw [e, ihz, i1z, i0z]
        have : (nim (x + 1) (m + 1 + 1) : ℤ)
            = 2 * nim x (m + 2) + 2 * nim (x + 1) (m + 1) - 3 * nim x (m + 1) := by
          linarith
        rw [this]
        ring
      exact_mod_cast goal

/-! ## The polynomial -/

/-- (X+1)(X+2)...(X+i). -/
noncomputable def rising : ℕ → Polynomial ℤ
  | 0 => 1
  | i + 1 => rising i * (X + C ((i : ℤ) + 1))

theorem rising_coeff : ∀ i k, (i < k → (rising i).coeff k = 0) ∧ (k ≤ i → 0 < (rising i).coeff k) := by
  intro i
  induction i with
  | zero =>
    intro k
    constructor
    · intro hk; simp [rising, coeff_one]; omega
    · intro hk; have : k = 0 := by omega
      subst this; simp [rising]
  | succ i ih =>
    intro k
    have hc : ∀ k, (rising (i + 1)).coeff k
        = (rising i * X).coeff k + (rising i).coeff k * ((i : ℤ) + 1) := by
      intro k
      simp only [rising, mul_add, coeff_add, coeff_mul_C]
    cases k with
    | zero =>
      rw [hc, coeff_mul_X_zero]
      constructor
      · intro hk; omega
      · intro _
        have := (ih 0).2 (by omega)
        simp only [zero_add]
        positivity
    | succ k =>
      rw [hc, coeff_mul_X]
      constructor
      · intro hk
        rw [(ih k).1 (by omega), (ih (k + 1)).1 (by omega)]
        ring
      · intro hk
        have h1 := (ih k).2 (by omega)
        rcases Nat.lt_or_ge i (k + 1) with h | h
        · rw [(ih (k + 1)).1 h]; simpa using h1
        · have h2 := (ih (k + 1)).2 h
          positivity

theorem rising_eval : ∀ (i x : ℕ), (rising i).eval (x : ℤ) = ((i.factorial * (x + i).choose i : ℕ) : ℤ) := by
  intro i x
  induction i with
  | zero => simp [rising]
  | succ i ih =>
    simp only [rising, eval_mul, eval_add, eval_X, eval_C, ih]
    have key : (x + i + 1) * (x + i).choose i = (x + i + 1).choose (i + 1) * (i + 1) :=
      Nat.add_one_mul_choose_eq (x + i) i
    rw [show x + (i + 1) = x + i + 1 by omega, Nat.factorial_succ]
    have : ((i.factorial * (x + i).choose i : ℕ) : ℤ) * ((x : ℤ) + ((i : ℤ) + 1))
        = (((i.factorial) * ((x + i + 1) * (x + i).choose i) : ℕ) : ℤ) := by
      push_cast; ring
    rw [this, key]
    push_cast; ring

/-- Coefficient of the i-th rising product in p_{m+1}. -/
def cf (m i : ℕ) : ℤ := ((G m (i + 1) * ((m + 1).factorial / i.factorial) : ℕ) : ℤ)

/-- p_{m+1} as a combination of rising products. -/
noncomputable def P (m : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (m + 2), C (cf m i) * rising i

theorem P_coeff (m k : ℕ) : (P m).coeff k
    = ∑ i ∈ Finset.range (m + 2), cf m i * (rising i).coeff k := by
  simp only [P, finsetSum_coeff, coeff_C_mul]

theorem P_coeff_pos (m k : ℕ) (hk : k ≤ m + 1) : 0 < (P m).coeff k := by
  rw [P_coeff]
  have hmem : m + 1 ∈ Finset.range (m + 2) := by simp
  have hnn : ∀ i ∈ Finset.range (m + 2),
      0 ≤ cf m i * (rising i).coeff k := by
    intro i _
    apply mul_nonneg (by unfold cf; positivity)
    rcases Nat.lt_or_ge i k with h | h
    · rw [(rising_coeff i k).1 h]
    · exact le_of_lt ((rising_coeff i k).2 h)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn hmem)
  rw [cf, G_top, Nat.div_self (Nat.factorial_pos _)]
  simpa using (rising_coeff (m + 1) k).2 hk

theorem P_coeff_zero (m k : ℕ) (hk : m + 1 < k) : (P m).coeff k = 0 := by
  rw [P_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [(rising_coeff i k).1 (by omega), mul_zero]

theorem P_natDegree (m : ℕ) : (P m).natDegree = m + 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    exact P_coeff_zero m k (by exact_mod_cast hk)
  · exact ne_of_gt (P_coeff_pos m (m + 1) le_rfl)

theorem P_eval (m x : ℕ) (hx : 0 < x) :
    (P m).eval (x : ℤ) = (((m + 1).factorial * K m x : ℕ) : ℤ) := by
  have hK : K m x = ∑ i ∈ Finset.range (m + 2), G m (i + 1) * V (i + 1) x := by
    unfold K
    rw [Finset.sum_range_succ' _ (m + 2)]
    simp [V, Nat.pos_iff_ne_zero.mp hx]
  rw [hK, P, eval_finsetSum, Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [eval_mul, eval_C, rising_eval, cf]
  have hd : i.factorial ∣ (m + 1).factorial := Nat.factorial_dvd_factorial (by omega)
  have : ((m + 1).factorial / i.factorial) * i.factorial = (m + 1).factorial := Nat.div_mul_cancel hd
  simp only [V]
  generalize (m + 1).factorial / i.factorial = d at this ⊢
  rw [← this]
  push_cast
  ring

end OMA.A289329Proof

open OMA.S_oeis_a289329 OMA.A289329Proof Polynomial in
theorem OMA.solution : type_of% @OMA.S_oeis_a289329.main := by
  intro n
  cases n with
  | zero =>
    refine ⟨1, by simp, ?_, ?_⟩
    · intro k hk
      have : k = 0 := by omega
      subst this; simp
    · intro x hx
      obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
      rw [nim_succ_zero]
      simp
      ring
  | succ m =>
    refine ⟨P m, P_natDegree m, fun k hk => P_coeff_pos m k hk, ?_⟩
    intro x hx
    rw [P_eval m x hx]
    have h := K_main m x
    have hz : (2 : ℚ) ^ x * (K m x : ℚ) = 2 ^ (m + 2) * (nim x (m + 1) : ℚ) := by exact_mod_cast h
    push_cast
    linear_combination ((m + 1).factorial : ℚ) * hz

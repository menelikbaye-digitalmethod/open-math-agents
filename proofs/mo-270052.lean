import OMAStatements.S_mo_270052
import Mathlib

namespace OMA.P_mo_270052

open Finset

def G (q y : ℕ) : ℕ := ∑ z ∈ range y, z / q

lemma G_zero (q : ℕ) : G q 0 = 0 := by simp [G]

lemma G_shift (q x a : ℕ) : G q x + ∑ j ∈ range a, (x + j) / q = G q (x + a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ, ← add_assoc, ih, G, G, ← Nat.add_assoc x a 1, sum_range_succ]

lemma hermite (q y : ℕ) (hq : 0 < q) : ∑ k ∈ range q, (y + k) / q = y := by
  induction y with
  | zero =>
    rw [Finset.sum_eq_zero]
    intro k hk
    rw [mem_range] at hk
    simp [Nat.div_eq_of_lt hk]
  | succ y ih =>
    have h1 : ∑ k ∈ range q, (y + 1 + k) / q = ∑ k ∈ range q, (y + (k + 1)) / q := by
      apply sum_congr rfl
      intro k _
      ring_nf
    have h2 := sum_range_succ (fun k => (y + k) / q) q
    have h3 := sum_range_succ' (fun k => (y + k) / q) q
    have h4 : (y + q) / q = y / q + 1 := Nat.add_div_right _ hq
    simp only [add_zero] at h2 h3
    omega

lemma G_add_q (q y : ℕ) (hq : 0 < q) : G q (y + q) = G q y + y := by
  rw [← G_shift q y q, hermite q y hq]

lemma G_small (q y : ℕ) (hy : y ≤ q) : G q y = 0 := by
  apply Finset.sum_eq_zero
  intro z hz
  rw [mem_range] at hz
  exact Nat.div_eq_of_lt (by omega)

lemma G3 (q y : ℕ) (hq : 0 < q) (hy : y ≤ 3 * q) : G q y = (y - q) + (y - 2 * q) := by
  by_cases h1 : y ≤ q
  · rw [G_small q y h1]; omega
  by_cases h2 : y ≤ 2 * q
  · have e : y = (y - q) + q := by omega
    rw [e, G_add_q q _ hq, G_small q _ (by omega)]
    omega
  · have e : y = (y - 2 * q) + q + q := by omega
    rw [e, G_add_q q _ hq, G_add_q q _ hq, G_small q _ (by omega)]
    omega

def E (q a b c : ℕ) : ℤ :=
  (G q (a + b + c) : ℤ) + G q a + G q b + G q c - G q (a + b) - G q (a + c) - G q (b + c)

lemma E_a (q a b c : ℕ) (hq : 0 < q) : E q (a + q) b c = E q a b c := by
  unfold E
  have e1 : a + q + b + c = (a + b + c) + q := by ring
  have e2 : a + q + b = (a + b) + q := by ring
  have e3 : a + q + c = (a + c) + q := by ring
  rw [e1, e2, e3, G_add_q q _ hq, G_add_q q _ hq, G_add_q q _ hq, G_add_q q _ hq]
  push_cast; ring

lemma E_b (q a b c : ℕ) (hq : 0 < q) : E q a (b + q) c = E q a b c := by
  unfold E
  have e1 : a + (b + q) + c = (a + b + c) + q := by ring
  have e2 : a + (b + q) = (a + b) + q := by ring
  have e3 : b + q + c = (b + c) + q := by ring
  rw [e1, e2, e3, G_add_q q _ hq, G_add_q q _ hq, G_add_q q _ hq, G_add_q q _ hq]
  push_cast; ring

lemma E_c (q a b c : ℕ) (hq : 0 < q) : E q a b (c + q) = E q a b c := by
  unfold E
  have e1 : a + b + (c + q) = (a + b + c) + q := by ring
  have e2 : a + (c + q) = (a + c) + q := by ring
  have e3 : b + (c + q) = (b + c) + q := by ring
  rw [e1, e2, e3, G_add_q q _ hq, G_add_q q _ hq, G_add_q q _ hq, G_add_q q _ hq]
  push_cast; ring

lemma E_mod (q a b c : ℕ) (hq : 0 < q) : E q a b c = E q (a % q) (b % q) (c % q) := by
  have ha : ∀ t x y z, E q (x + q * t) y z = E q x y z := by
    intro t; induction t with
    | zero => intro x y z; simp
    | succ t ih => intro x y z; rw [mul_add, mul_one, ← add_assoc, E_a q _ _ _ hq, ih]
  have hb : ∀ t x y z, E q y (x + q * t) z = E q y x z := by
    intro t; induction t with
    | zero => intro x y z; simp
    | succ t ih => intro x y z; rw [mul_add, mul_one, ← add_assoc, E_b q _ _ _ hq, ih]
  have hc : ∀ t x y z, E q y z (x + q * t) = E q y z x := by
    intro t; induction t with
    | zero => intro x y z; simp
    | succ t ih => intro x y z; rw [mul_add, mul_one, ← add_assoc, E_c q _ _ _ hq, ih]
  conv_lhs => rw [← Nat.mod_add_div a q, ← Nat.mod_add_div b q, ← Nat.mod_add_div c q]
  rw [ha, hb, hc]

lemma E_res_nonneg (q a b c : ℕ) (hq : 0 < q) (ha : a < q) (hb : b < q) (hc : c < q) :
    0 ≤ E q a b c := by
  unfold E
  rw [G3 q (a + b + c) hq (by omega), G3 q a hq (by omega), G3 q b hq (by omega),
    G3 q c hq (by omega), G3 q (a + b) hq (by omega), G3 q (a + c) hq (by omega),
    G3 q (b + c) hq (by omega)]
  omega

lemma E_nonneg (q a b c : ℕ) (hq : 0 < q) : 0 ≤ E q a b c := by
  rw [E_mod q a b c hq]
  exact E_res_nonneg q _ _ _ hq (Nat.mod_lt _ hq) (Nat.mod_lt _ hq) (Nat.mod_lt _ hq)

lemma E_zero_A (t L a b c : ℕ) (hm : b + c ≤ 2 ^ L) (hd : 2 ^ L ∣ a) :
    E (2 ^ t) a b c = 0 := by
  have hq : 0 < 2 ^ t := by positivity
  rw [E_mod _ a b c hq]
  by_cases htL : t ≤ L
  · have hqa : 2 ^ t ∣ a := (Nat.pow_dvd_pow 2 htL).trans hd
    rw [Nat.mod_eq_zero_of_dvd hqa]
    unfold E
    simp only [zero_add, G_zero]
    push_cast; ring
  · have hPq : 2 ^ L ∣ 2 ^ t := Nat.pow_dvd_pow 2 (by omega)
    have hlt : 2 ^ L < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hb : b % 2 ^ t = b := Nat.mod_eq_of_lt (by omega)
    have hc : c % 2 ^ t = c := Nat.mod_eq_of_lt (by omega)
    rw [hb, hc]
    have hal : a % 2 ^ t < 2 ^ t := Nat.mod_lt _ hq
    have hPa : 2 ^ L ∣ a % 2 ^ t := (Nat.dvd_mod_iff hPq).mpr hd
    obtain ⟨u, hu⟩ := hPa
    obtain ⟨w, hw⟩ := hPq
    have hP : 0 < 2 ^ L := by positivity
    have huw : u < w := by
      rw [hu] at hal; rw [hw] at hal
      exact Nat.lt_of_mul_lt_mul_left hal
    have key : a % 2 ^ t + 2 ^ L ≤ 2 ^ t := by
      rw [hu, hw]
      have := Nat.mul_le_mul_left (2 ^ L) (show u + 1 ≤ w by omega)
      linarith
    set α := a % 2 ^ t
    set q := 2 ^ t
    set P := 2 ^ L
    unfold E
    rw [G3 q (α + b + c) hq (by omega), G3 q α hq (by omega), G3 q b hq (by omega),
      G3 q c hq (by omega), G3 q (α + b) hq (by omega), G3 q (α + c) hq (by omega),
      G3 q (b + c) hq (by omega)]
    omega

lemma E_zero_B (t L a b c : ℕ) (hm : b + c ≤ 2 ^ L) (hd : 2 ^ L ∣ a + b + c) :
    E (2 ^ t) a b c = 0 := by
  have hq : 0 < 2 ^ t := by positivity
  by_cases htL : t ≤ L
  · have hqa : 2 ^ t ∣ a + b + c := (Nat.pow_dvd_pow 2 htL).trans hd
    have hs : 2 ^ t ∣ a % 2 ^ t + b % 2 ^ t + c % 2 ^ t := by
      rw [Nat.dvd_iff_mod_eq_zero] at hqa ⊢
      rw [Nat.add_mod, Nat.add_mod a b] at hqa
      rw [Nat.add_mod (a % 2 ^ t + b % 2 ^ t), Nat.mod_mod]
      exact hqa
    rw [E_mod _ a b c hq]
    have h1 := Nat.mod_lt a hq
    have h2 := Nat.mod_lt b hq
    have h3 := Nat.mod_lt c hq
    obtain ⟨u, hu⟩ := hs
    set α := a % 2 ^ t
    set β := b % 2 ^ t
    set γ := c % 2 ^ t
    set q := 2 ^ t
    have hu3 : u < 3 := by
      have : q * u < q * 3 := by rw [← hu]; omega
      exact Nat.lt_of_mul_lt_mul_left this
    unfold E
    rw [G3 q (α + β + γ) hq (by omega), G3 q α hq (by omega), G3 q β hq (by omega),
      G3 q γ hq (by omega), G3 q (α + β) hq (by omega), G3 q (α + γ) hq (by omega),
      G3 q (β + γ) hq (by omega)]
    interval_cases u <;> omega
  · have hPq : 2 ^ L ∣ 2 ^ t := Nat.pow_dvd_pow 2 (by omega)
    have hlt : 2 ^ L < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) (by omega)
    rw [E_mod _ a b c hq]
    have hb : b % 2 ^ t = b := Nat.mod_eq_of_lt (by omega)
    have hc : c % 2 ^ t = c := Nat.mod_eq_of_lt (by omega)
    rw [hb, hc]
    have hal : a % 2 ^ t < 2 ^ t := Nat.mod_lt _ hq
    have hPa : 2 ^ L ∣ a % 2 ^ t + b + c := by
      have e : a + b + c = (a % 2 ^ t + b + c) + 2 ^ t * (a / 2 ^ t) := by
        have := Nat.mod_add_div a (2 ^ t); omega
      rw [e] at hd
      exact (Nat.dvd_add_left (hPq.mul_right _)).mp hd
    obtain ⟨u, hu⟩ := hPa
    obtain ⟨w, hw⟩ := hPq
    have hP : 0 < 2 ^ L := by positivity
    have key : a % 2 ^ t + b + c ≤ 2 ^ t ∨ 2 ^ t + 2 ^ L ≤ a % 2 ^ t + b + c := by
      rcases Nat.lt_or_ge w u with h | h
      · right
        rw [hu, hw]
        have := Nat.mul_le_mul_left (2 ^ L) (show w + 1 ≤ u by omega)
        linarith
      · left
        rw [hu, hw]
        exact Nat.mul_le_mul_left _ h
    set α := a % 2 ^ t
    set q := 2 ^ t
    set P := 2 ^ L
    unfold E
    rw [G3 q (α + b + c) hq (by omega), G3 q α hq (by omega), G3 q b hq (by omega),
      G3 q c hq (by omega), G3 q (α + b) hq (by omega), G3 q (α + c) hq (by omega),
      G3 q (b + c) hq (by omega)]
    omega

def P0 (a b c : ℕ) : ℕ := ∏ j ∈ range a, ((b + c + j).factorial * j.factorial)

def Q0 (a b c : ℕ) : ℕ := ∏ j ∈ range a, ((c + j).factorial * (b + j).factorial)

lemma num_den (q a b c : ℕ) :
    ((∑ j ∈ range a, ((b + c + j) / q + j / q) : ℕ) : ℤ)
      - ((∑ j ∈ range a, ((c + j) / q + (b + j) / q) : ℕ) : ℤ) = E q a b c := by
  have h1 := G_shift q (b + c) a
  have h2 := G_shift q 0 a
  have h3 := G_shift q c a
  have h4 := G_shift q b a
  simp only [zero_add, G_zero] at h2
  rw [show b + c + a = a + b + c by ring] at h1
  rw [show c + a = a + c by ring] at h3
  rw [show b + a = a + b by ring] at h4
  rw [sum_add_distrib, sum_add_distrib]
  unfold E
  omega

lemma log_bound (p n B : ℕ) (h : n < B) : Nat.log p n < B :=
  lt_of_le_of_lt (Nat.log_le_self p n) h

lemma fact_P (p : ℕ) (hp : p.Prime) (a b c : ℕ) :
    (P0 a b c).factorization p
      = ∑ i ∈ Ico 1 (a + b + c + 1), ∑ j ∈ range a, ((b + c + j) / p ^ i + j / p ^ i) := by
  unfold P0
  rw [Nat.factorization_prod (fun j _ => by positivity)]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply, Nat.factorization_factorial hp (log_bound p _ (a + b + c + 1) (by omega)),
    Nat.factorization_factorial hp (log_bound p _ (a + b + c + 1) (by omega)), sum_add_distrib]

lemma fact_Q (p : ℕ) (hp : p.Prime) (a b c : ℕ) :
    (Q0 a b c).factorization p
      = ∑ i ∈ Ico 1 (a + b + c + 1), ∑ j ∈ range a, ((c + j) / p ^ i + (b + j) / p ^ i) := by
  unfold Q0
  rw [Nat.factorization_prod (fun j _ => by positivity)]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Finsupp.add_apply, Nat.factorization_factorial hp (log_bound p _ (a + b + c + 1) (by omega)),
    Nat.factorization_factorial hp (log_bound p _ (a + b + c + 1) (by omega)), sum_add_distrib]

lemma P0_ne (a b c : ℕ) : P0 a b c ≠ 0 := by
  unfold P0
  rw [prod_ne_zero_iff]
  intro j _
  positivity

lemma Q0_ne (a b c : ℕ) : Q0 a b c ≠ 0 := by
  unfold Q0
  rw [prod_ne_zero_iff]
  intro j _
  positivity

theorem core (a b c L : ℕ) (hm : b + c ≤ 2 ^ L) (h : 2 ^ L ∣ a ∨ 2 ^ L ∣ a + b + c) :
    ∃ R : ℕ, (P0 a b c : ℚ) / (Q0 a b c : ℚ) = (R : ℚ) ∧ Odd R := by
  have hdiv : Q0 a b c ∣ P0 a b c := by
    refine (Nat.factorization_prime_le_iff_dvd (Q0_ne a b c) (P0_ne a b c)).mp ?_
    intro p hp
    rw [fact_P p hp, fact_Q p hp]
    apply sum_le_sum
    intro i hi
    rw [mem_Ico] at hi
    have e1 := num_den (p ^ i) a b c
    have e2 := E_nonneg (p ^ i) a b c (pow_pos hp.pos i)
    omega
  obtain ⟨R, hR⟩ := hdiv
  have hR0 : R ≠ 0 := by
    rintro rfl
    exact P0_ne a b c (by rw [hR, mul_zero])
  refine ⟨R, ?_, ?_⟩
  · rw [hR]
    have hQ : ((Q0 a b c : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Q0_ne a b c)
    push_cast
    field_simp
  · have h2 : (P0 a b c).factorization 2 = (Q0 a b c).factorization 2 := by
      rw [fact_P 2 Nat.prime_two, fact_Q 2 Nat.prime_two]
      apply sum_congr rfl
      intro i _
      have e1 := num_den (2 ^ i) a b c
      have e2 : E (2 ^ i) a b c = 0 :=
        h.elim (E_zero_A i L a b c hm) (E_zero_B i L a b c hm)
      omega
    rw [hR, Nat.factorization_mul (Q0_ne a b c) hR0, Finsupp.add_apply] at h2
    have h3 : R.factorization 2 = 0 := by omega
    rw [Nat.factorization_eq_zero_iff] at h3
    rcases h3 with h3 | h3 | h3
    · exact absurd Nat.prime_two h3
    · exact Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h3)
    · exact absurd h3 hR0

end OMA.P_mo_270052

namespace OMA.P_mo_270052

open Finset

lemma gamma_eq (k a b : ℕ) :
    OMA.S_mo_270052.gamma k (k + b) (k + a) = (P0 a b k : ℚ) / (Q0 a b k : ℚ) := by
  unfold OMA.S_mo_270052.gamma P0 Q0
  rw [show k + a - k = a by omega, show k + b - k = b by omega]
  push_cast
  rw [← prod_div_distrib]
  apply prod_congr rfl
  intro j _
  rw [Nat.cast_choose ℚ (show b ≤ k + b + j by omega),
    Nat.cast_choose ℚ (show b ≤ b + j by omega),
    show k + b + j - b = k + j by omega, Nat.add_sub_cancel_left,
    show b + k + j = k + b + j by omega]
  field_simp <;> ring

theorem solve : ∀ k m n : ℕ, 1 ≤ m → 1 ≤ n → k ≤ min m n →
      (n ≡ k [MOD 2 ^ Nat.clog 2 m] ∨ n + m ≡ k [MOD 2 ^ Nat.clog 2 m]) →
        ∃ z : ℤ, OMA.S_mo_270052.gamma k m n = (z : ℚ) ∧ Odd z := by
  intro k m n _ _ hk hmod
  obtain ⟨a, rfl⟩ : ∃ a, n = k + a := ⟨n - k, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, m = k + b := ⟨m - k, by omega⟩
  have hm : b + k ≤ 2 ^ Nat.clog 2 (k + b) := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (k + b); omega
  have h : 2 ^ Nat.clog 2 (k + b) ∣ a ∨ 2 ^ Nat.clog 2 (k + b) ∣ a + b + k := by
    rcases hmod with h | h
    · left
      have := (Nat.modEq_iff_dvd' (by omega)).mp h.symm
      rwa [show k + a - k = a by omega] at this
    · right
      have := (Nat.modEq_iff_dvd' (by omega)).mp h.symm
      rwa [show k + a + (k + b) - k = a + b + k by omega] at this
  obtain ⟨R, hR, hodd⟩ := core a b k _ hm h
  exact ⟨R, by rw [gamma_eq, hR]; rfl, by exact_mod_cast hodd⟩

end OMA.P_mo_270052

theorem OMA.solution : type_of% @OMA.S_mo_270052.main := OMA.P_mo_270052.solve

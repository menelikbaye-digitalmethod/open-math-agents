import OMAStatements.S_oeis_a361430
import Mathlib

/-!
Proof of the A361430 statement: A298825 is rewritten as a divisor sum of one-period sums U(a,b),
which is multiplicative by the Chinese remainder theorem; at a prime power p^e it equals
p^e * (-1)^p * (e - 1).
-/

namespace OMA.P361430

open Finset OMA.S_oeis_a361430

/-- sum over the divisors of a product of coprime numbers -/
lemma sum_div_mul {m n : ℕ} (hmn : m.Coprime n) (F : ℕ → ℤ) :
    ∑ d ∈ (m * n).divisors, F d = ∑ d1 ∈ m.divisors, ∑ d2 ∈ n.divisors, F (d1 * d2) := by
  rw [hmn.divisors_mul, sum_map, ← sum_product']
  exact sum_attach (m.divisors ×ˢ n.divisors) (fun p => F (p.1 * p.2))

lemma T_eq (n k : ℕ) : T n k =
    ∑ j ∈ n.divisors, if j ∣ k then ArithmeticFunction.moebius j * (j : ℤ) else 0 := by
  have h : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by ext x; simp
  unfold T A B
  rw [Nat.divisors, sum_filter, h]
  apply sum_congr rfl
  intro j _
  split_ifs <;> simp

lemma T_per (a k c : ℕ) (h : a ∣ c) : T a (k + c) = T a k := by
  unfold T A B
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∣ a
  · have : j ∣ k + c ↔ j ∣ k := Nat.dvd_add_left (hj.trans h)
    simp [this]
  · simp [hj]

lemma T_mul {a b : ℕ} (hab : a.Coprime b) (k : ℕ) : T (a * b) k = T a k * T b k := by
  rw [T_eq, T_eq, T_eq, sum_div_mul hab, sum_mul_sum]
  apply sum_congr rfl
  intro d1 h1
  apply sum_congr rfl
  intro d2 h2
  have hc : d1.Coprime d2 :=
    Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors h1)
      (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors h2) hab)
  have hd : d1 * d2 ∣ k ↔ d1 ∣ k ∧ d2 ∣ k :=
    ⟨fun h => ⟨(Dvd.intro _ rfl).trans h, (Dvd.intro_left _ rfl).trans h⟩,
      fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  have hm := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc
  by_cases c1 : d1 ∣ k <;> by_cases c2 : d2 ∣ k <;> simp [hd, c1, c2, hm] <;> ring

lemma T_one (k : ℕ) : T 1 k = 1 := by
  rw [T_eq]; simp

lemma T_pp {p : ℕ} (hp : p.Prime) (a k : ℕ) :
    T (p ^ a) k = if a = 0 then 1 else 1 - (if p ∣ k then (p : ℤ) else 0) := by
  rcases a with _ | c
  · simp [T_one]
  · rw [T_eq, Nat.sum_divisors_prime_pow hp, sum_range_succ', sum_range_succ']
    have h0 : ∑ i ∈ range c, (if p ^ (i + 1 + 1) ∣ k then
        ArithmeticFunction.moebius (p ^ (i + 1 + 1)) * ((p ^ (i + 1 + 1) : ℕ) : ℤ) else 0) = 0 := by
      apply sum_eq_zero
      intro i _
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
      simp
    rw [h0]
    have h1 : ArithmeticFunction.moebius p = -1 := ArithmeticFunction.moebius_apply_prime hp
    by_cases hk : p ∣ k <;> simp [hk, h1] <;> ring

/-- product lemma for coprime periods -/
lemma sum_prod_per {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n) (f g : ℕ → ℤ)
    (hf : ∀ k, f (k + m) = f k) (hg : ∀ k, g (k + n) = g k) :
    ∑ k ∈ range (m * n), f k * g k = (∑ k ∈ range m, f k) * (∑ k ∈ range n, g k) := by
  have fm : ∀ k, f (k % m) = f k := fun k => Function.Periodic.map_mod_nat hf k
  have gm : ∀ k, g (k % n) = g k := fun k => Function.Periodic.map_mod_nat hg k
  have hinj : Set.InjOn (fun k : ℕ => (k % m, k % n)) (range (m * n) : Finset ℕ) := by
    intro x hx y hy hxy
    simp only [coe_range, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    exact Nat.ModEq.eq_of_lt_of_lt ((Nat.modEq_and_modEq_iff_modEq_mul hmn).1 ⟨hxy.1, hxy.2⟩) hx hy
  have himg : (range (m * n)).image (fun k => (k % m, k % n)) = range m ×ˢ range n := by
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_image, mem_range] at hx
      obtain ⟨k, _, rfl⟩ := hx
      simp [Nat.mod_lt _ hm, Nat.mod_lt _ hn]
    · rw [card_image_of_injOn hinj, card_product]; simp
  rw [sum_mul_sum, ← sum_product', ← himg, sum_image hinj]
  apply sum_congr rfl
  intro k _
  simp only [fm, gm]

lemma sum_block (p m : ℕ) (f : ℕ → ℤ) (hf : ∀ k, f (k + p) = f k) :
    ∑ k ∈ range (p * m), f k = (m : ℤ) * ∑ k ∈ range p, f k := by
  have aux : ∀ m x, f (p * m + x) = f x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih => intro x; rw [Nat.mul_succ, show p * m + p + x = p * m + x + p by ring, hf, ih]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp only [aux]
    push_cast; ring

lemma sum_shift (p : ℕ) (f : ℕ → ℤ) (hf : ∀ k, f (k + p) = f k) :
    ∑ k ∈ range p, f (k + 1) = ∑ k ∈ range p, f k := by
  have h1 := sum_range_succ f p
  have h2 := sum_range_succ' f p
  have h3 : f p = f 0 := by simpa using hf 0
  linarith

lemma sum_Icc_per (n : ℕ) (f : ℕ → ℤ) (hf : ∀ k, f (k + n) = f k) :
    ∑ k ∈ Icc 1 n, f k = ∑ k ∈ range n, f k := by
  rw [← sum_shift n f hf, range_eq_Ico, sum_Ico_add' f 0 n 1]
  apply sum_congr _ (fun _ _ => rfl)
  ext x; simp

/-- the sum over one period of the product of column a at k and column b at k+2 -/
def U (a b : ℕ) : ℤ := ∑ k ∈ range (a * b), T a k * T b (k + 2)

def S' (n : ℕ) : ℤ := ∑ d ∈ n.divisors, U (n / d) d

lemma A298825_eq (n : ℕ) : A298825 n = S' n := by
  unfold A298825 A298674 S' U
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  have hdn : n / d * d = n := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  rw [hdn]
  apply sum_Icc_per n (fun k => T (n / d) k * T d (k + 2))
  intro k
  have e1 : T (n / d) (k + n) = T (n / d) k := T_per _ _ _ (Dvd.intro _ hdn)
  have e2 : T d (k + n + 2) = T d (k + 2) := by
    rw [show k + n + 2 = k + 2 + n by ring]
    exact T_per _ _ _ (Nat.dvd_of_mem_divisors hd)
  simp only [e1, e2]

lemma U_mul {a1 b1 a2 b2 : ℕ} (h1 : 0 < a1 * b1) (h2 : 0 < a2 * b2)
    (h : (a1 * b1).Coprime (a2 * b2)) : U (a1 * a2) (b1 * b2) = U a1 b1 * U a2 b2 := by
  have ca : a1.Coprime a2 :=
    Nat.Coprime.coprime_dvd_left (Dvd.intro _ rfl) (Nat.Coprime.coprime_dvd_right (Dvd.intro _ rfl) h)
  have cb : b1.Coprime b2 :=
    Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl)
      (Nat.Coprime.coprime_dvd_right (Dvd.intro_left _ rfl) h)
  unfold U
  rw [show a1 * a2 * (b1 * b2) = (a1 * b1) * (a2 * b2) by ring]
  rw [← sum_prod_per h1 h2 h (fun k => T a1 k * T b1 (k + 2)) (fun k => T a2 k * T b2 (k + 2))]
  · apply sum_congr rfl
    intro k _
    rw [T_mul ca, T_mul cb]; ring
  · intro k
    have e1 : T a1 (k + a1 * b1) = T a1 k := T_per _ _ _ (Dvd.intro _ rfl)
    have e2 : T b1 (k + a1 * b1 + 2) = T b1 (k + 2) := by
      rw [show k + a1 * b1 + 2 = k + 2 + a1 * b1 by ring]
      exact T_per _ _ _ (Dvd.intro_left _ rfl)
    simp only [e1, e2]
  · intro k
    have e1 : T a2 (k + a2 * b2) = T a2 k := T_per _ _ _ (Dvd.intro _ rfl)
    have e2 : T b2 (k + a2 * b2 + 2) = T b2 (k + 2) := by
      rw [show k + a2 * b2 + 2 = k + 2 + a2 * b2 by ring]
      exact T_per _ _ _ (Dvd.intro_left _ rfl)
    simp only [e1, e2]

lemma S'_mul (x y : ℕ) (h : x.Coprime y) : S' (x * y) = S' x * S' y := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [S']
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [S']
  unfold S'
  rw [sum_div_mul h, sum_mul_sum]
  apply sum_congr rfl
  intro d1 hd1
  apply sum_congr rfl
  intro d2 hd2
  have k1 := Nat.dvd_of_mem_divisors hd1
  have k2 := Nat.dvd_of_mem_divisors hd2
  rw [Nat.mul_div_mul_comm k1 k2]
  apply U_mul
  · rw [Nat.div_mul_cancel k1]; exact hx
  · rw [Nat.div_mul_cancel k2]; exact hy
  · rw [Nat.div_mul_cancel k1, Nat.div_mul_cancel k2]; exact h

lemma S'_one : S' 1 = 1 := by
  simp [S', U, T_one]

/-- w k = p if p divides k, else 0 -/
lemma w_sums {p : ℕ} (hp : 0 < p) :
    (∑ k ∈ range p, (if p ∣ k then (p : ℤ) else 0) = p) ∧
    (∑ k ∈ range p, (if p ∣ k + 2 then (p : ℤ) else 0) = p) ∧
    (∑ k ∈ range p, (if p ∣ k then (p : ℤ) else 0) * (if p ∣ k + 2 then (p : ℤ) else 0)
      = if p ∣ 2 then (p : ℤ) ^ 2 else 0) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have nd : ∀ k ∈ range q, ¬ (q + 1 ∣ k + 1) := by
    intro k hk
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by simpa using hk)
  have s1 : ∑ k ∈ range (q + 1), (if q + 1 ∣ k then ((q + 1 : ℕ) : ℤ) else 0) = (q + 1 : ℕ) := by
    rw [sum_range_succ', sum_eq_zero]
    · simp
    · intro k hk; simp [nd k hk]
  refine ⟨s1, ?_, ?_⟩
  · have a1 := sum_shift (q + 1) (fun k => if q + 1 ∣ k + 1 then ((q + 1 : ℕ) : ℤ) else 0)
      (by intro k; rw [show k + (q + 1) + 1 = k + 1 + (q + 1) by ring]; simp)
    have a0 := sum_shift (q + 1) (fun k => if q + 1 ∣ k then ((q + 1 : ℕ) : ℤ) else 0)
      (by intro k; simp)
    simp only [add_assoc] at a1
    rw [show (1 + 1 : ℕ) = 2 from rfl] at a1
    rw [a1, a0, s1]
  · rw [sum_range_succ', sum_eq_zero]
    · by_cases h2 : q + 1 ∣ 2 <;> simp [h2] <;> ring
    · intro k hk; simp [nd k hk]

lemma U_pp {p : ℕ} (hp : p.Prime) (a b : ℕ) (hab : 0 < a + b) :
    U (p ^ a) (p ^ b) = if a = 0 ∨ b = 0 then 0 else (p : ℤ) ^ (a + b) * (-1) ^ p := by
  obtain ⟨c, hc⟩ : ∃ c, a + b = c + 1 := ⟨a + b - 1, by omega⟩
  obtain ⟨s1, s2, s3⟩ := w_sums hp.pos
  unfold U
  rw [← pow_add, hc, pow_succ, mul_comm, sum_block p (p ^ c)]
  · simp only [T_pp hp]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by omega
      simp [ha, hb, s2]
    by_cases hb : b = 0
    · simp [ha, hb, s1]
    simp only [ha, hb, if_false, or_self]
    have ex : ∀ k : ℕ, (1 - (if p ∣ k then (p : ℤ) else 0)) * (1 - (if p ∣ k + 2 then (p : ℤ) else 0))
        = 1 - (if p ∣ k then (p : ℤ) else 0) - (if p ∣ k + 2 then (p : ℤ) else 0)
          + (if p ∣ k then (p : ℤ) else 0) * (if p ∣ k + 2 then (p : ℤ) else 0) := by
      intro k; ring
    simp only [ex]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, s1, s2, s3, sum_const, card_range]
    push_cast
    rcases hp.eq_two_or_odd' with rfl | hodd
    · norm_num; ring
    · have h2 : ¬ p ∣ 2 := by
        intro h
        have := Nat.le_of_dvd (by norm_num) h
        have := hp.two_le
        have : p = 2 := by omega
        subst this
        exact absurd hodd (by decide)
      rw [if_neg h2, hodd.neg_one_pow]; simp; ring
  · intro k
    have e1 : T (p ^ a) (k + p) = T (p ^ a) k := by
      simp only [T_pp hp]; simp
    have e2 : T (p ^ b) (k + p + 2) = T (p ^ b) (k + 2) := by
      simp only [T_pp hp]
      rw [show k + p + 2 = k + 2 + p by ring]; simp
    simp only [e1, e2]

lemma S'_pp {p : ℕ} (hp : p.Prime) (e : ℕ) (he : 0 < e) :
    S' (p ^ e) = (p : ℤ) ^ e * (-1) ^ p * ((e : ℤ) - 1) := by
  unfold S'
  rw [Nat.sum_divisors_prime_pow hp]
  have step : ∀ i ∈ range (e + 1), U (p ^ e / p ^ i) (p ^ i)
      = if (e - i = 0 ∨ i = 0) then 0 else (p : ℤ) ^ e * (-1) ^ p := by
    intro i hi
    have hie : i ≤ e := by simpa [Nat.lt_succ_iff] using hi
    rw [Nat.pow_div hie hp.pos, U_pp hp (e - i) i (by omega), Nat.sub_add_cancel hie]
  rw [sum_congr rfl step, sum_ite, sum_const_zero, zero_add, sum_const]
  have hcard : (filter (fun i => ¬ (e - i = 0 ∨ i = 0)) (range (e + 1))) = Ioo 0 e := by
    ext x; simp; omega
  rw [hcard, Nat.card_Ioo]
  have : ((e - 0 - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := by
    rw [Nat.sub_zero, Nat.cast_sub he]; simp
  rw [nsmul_eq_mul, this]; ring

lemma abs_S' (n : ℕ) (hn : n ≠ 0) : |S' n| = (n : ℤ) * (a n : ℤ) := by
  rw [Nat.multiplicative_factorization S' S'_mul S'_one hn,
    Nat.prod_factorization_eq_prod_primeFactors, abs_prod]
  have step : ∀ p ∈ n.primeFactors, |S' (p ^ n.factorization p)|
      = ((p ^ n.factorization p : ℕ) : ℤ) * ((n.factorization p - 1 : ℕ) : ℤ) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hk : 0 < n.factorization p := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
    rw [S'_pp hpp _ hk, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      Nat.cast_sub hk]
    have : (0 : ℤ) ≤ (n.factorization p : ℤ) - 1 := by
      have : (1 : ℤ) ≤ (n.factorization p : ℤ) := by exact_mod_cast hk
      linarith
    rw [abs_of_nonneg this]
    simp
  rw [prod_congr rfl step, prod_mul_distrib]
  have e1 : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℤ) = (n : ℤ) := by
    rw [← Nat.cast_prod, ← Nat.prod_factorization_eq_prod_primeFactors (fun p k => p ^ k),
      Nat.prod_factorization_pow_eq_self hn]
  rw [e1]
  unfold OMA.S_oeis_a361430.a
  push_cast
  rfl

end OMA.P361430

theorem OMA.solution : type_of% @OMA.S_oeis_a361430.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have h := OMA.P361430.abs_S' n hn0
  have hq : |((OMA.P361430.S' n : ℤ) : ℚ)| = (n : ℚ) * (OMA.S_oeis_a361430.a n : ℚ) := by
    rw [← Int.cast_abs, h]; push_cast; ring
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  unfold OMA.S_oeis_a361430.A298826
  rw [OMA.P361430.A298825_eq, abs_div, hq, abs_of_pos hnq]
  field_simp

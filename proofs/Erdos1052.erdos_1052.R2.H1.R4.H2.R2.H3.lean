import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2
import Mathlib

open Polynomial Finset

namespace OMA.Smooth

lemma fact_dvd (a k : ℕ) : k.factorial ∣ 3 ^ k * ∏ i ∈ range k, (a + 3 * i) := by
  obtain ⟨s, m, hm, hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero k) 3 (by norm_num)
  have hs : s ≤ k := by
    have h1 := sub_one_mul_padicValNat_factorial (p := 3) k
    have h2 : padicValNat 3 k.factorial = s := by
      rw [hk, padicValNat.mul (by positivity) (by rintro rfl; simp at hm),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hm, add_zero]
    omega
  have hcop : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).2 hm
  rw [hk]
  apply mul_dvd_mul (pow_dvd_pow 3 hs)
  -- choose b with 3 b ≡ a mod m
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm; simp at hm
    · exact h
  obtain ⟨c, hc⟩ : ∃ c : ℕ, 3 * c ≡ 1 [MOD m] := by
    rcases Nat.lt_or_ge 1 m with h1 | h1
    · obtain ⟨c, -, hc⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop h1
      exact ⟨c, by rw [Nat.ModEq, hc, Nat.mod_eq_of_lt h1]⟩
    · have : m = 1 := by omega
      exact ⟨0, by rw [this]; exact Nat.modEq_one⟩
  have hmod : (∏ i ∈ range k, (a + 3 * i)) ≡ ∏ i ∈ range k, (3 * (c * a + i)) [MOD m] := by
    apply Nat.ModEq.prod
    intro i _
    have : 3 * (c * a + i) = (3 * c) * a + 3 * i := by ring
    rw [this]
    have := (hc.mul_right a).add_right (3 * i)
    simpa using this.symm
  have hd : m ∣ ∏ i ∈ range k, (3 * (c * a + i)) := by
    rw [prod_mul_distrib, ← Nat.ascFactorial_eq_prod_range]
    apply Dvd.dvd.mul_left
    exact (Dvd.intro_left _ hk.symm).trans (Nat.factorial_dvd_ascFactorial _ _)
  exact (hmod.dvd_iff dvd_rfl).2 hd

def f (a k : ℕ) : ℕ := (3 ^ k * ∏ i ∈ range k, (a + 3 * i)) / k.factorial

lemma f_mul (a k : ℕ) : f a k * k.factorial = 3 ^ k * ∏ i ∈ range k, (a + 3 * i) :=
  Nat.div_mul_cancel (fact_dvd a k)

lemma f_pos (a k : ℕ) (ha : 0 < a) : 0 < f a k := by
  have h := f_mul a k
  have : 0 < 3 ^ k * ∏ i ∈ range k, (a + 3 * i) :=
    Nat.mul_pos (by positivity) (prod_pos fun i _ => by omega)
  rw [← h] at this
  exact Nat.pos_of_mul_pos_right this

lemma f_le (a b k : ℕ) (h : a ≤ 3 * (b + 1)) : f a k ≤ 9 ^ k * 2 ^ (b + k) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.factorial_pos k)
  rw [f_mul]
  calc 3 ^ k * ∏ i ∈ range k, (a + 3 * i) ≤ 3 ^ k * ∏ i ∈ range k, (3 * ((b + 1) + i)) := by
        apply Nat.mul_le_mul_left
        apply prod_le_prod' 
        intro i _
        omega
    _ = 9 ^ k * ((b + k).choose k * k.factorial) := by
        rw [prod_mul_distrib, ← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose]
        simp only [prod_const, card_range]
        rw [show (9:ℕ) = 3 * 3 by norm_num, mul_pow]
        ring
    _ ≤ 9 ^ k * (2 ^ (b + k) * k.factorial) := by
        gcongr
        exact Nat.choose_le_two_pow _ _
    _ = _ := by ring

def W (j m : ℕ) : ℕ := f (3 * j + 2) m * f (3 * m + 4) j

lemma W_le (j m : ℕ) : W j m ≤ 8 * 36 ^ (j + m) := by
  have h1 := f_le (3 * j + 2) j m (by omega)
  have h2 := f_le (3 * m + 4) (m + 1) j (by omega)
  calc W j m ≤ (9 ^ m * 2 ^ (j + m)) * (9 ^ j * 2 ^ (m + 1 + j)) := Nat.mul_le_mul h1 h2
    _ = 2 * 36 ^ (j + m) := by
      rw [show (36:ℕ) = 9 * (2 * 2) by norm_num, mul_pow, mul_pow]
      ring
    _ ≤ _ := by gcongr; norm_num

def p (n : ℕ) : ℚ := ∏ i ∈ range n, (3 * (i : ℚ) + 2)
def q (n : ℕ) : ℚ := ∏ i ∈ range n, (3 * (i : ℚ) + 4)

lemma p_pos (n : ℕ) : 0 < p n := prod_pos fun i _ => by positivity
lemma q_pos (n : ℕ) : 0 < q n := prod_pos fun i _ => by positivity

lemma f_mulq (a k : ℕ) : (f a k : ℚ) * k.factorial = 3 ^ k * ∏ i ∈ range k, ((a : ℚ) + 3 * i) := by
  have := f_mul a k
  exact_mod_cast this

lemma W_eq (j m : ℕ) : (W j m : ℚ) * (j.factorial * m.factorial * p j * q m)
    = 3 ^ (j + m) * (p (j + m) * q (j + m)) := by
  have hp : p (j + m) = p j * ∏ i ∈ range m, (((3 * j + 2 : ℕ) : ℚ) + 3 * i) := by
    unfold p
    rw [prod_range_add]
    congr 1
    apply prod_congr rfl
    intro i _
    push_cast; ring
  have hq : q (j + m) = q m * ∏ i ∈ range j, (((3 * m + 4 : ℕ) : ℚ) + 3 * i) := by
    unfold q
    rw [add_comm j m, prod_range_add]
    congr 1
    apply prod_congr rfl
    intro i _
    push_cast; ring
  have h1 := f_mulq (3 * j + 2) m
  have h2 := f_mulq (3 * m + 4) j
  rw [hp, hq]
  unfold W
  rw [Nat.cast_mul]
  calc _ = ((f (3 * j + 2) m : ℚ) * m.factorial) * ((f (3 * m + 4) j : ℚ) * j.factorial) * (p j * q m) := by ring
    _ = _ := by rw [h1, h2, pow_add]; ring

lemma split (h : ℚ → ℚ) (j m : ℕ) : ∏ k ∈ range (j + m + 1), h ((j : ℚ) - k)
    = h 0 * (∏ i ∈ range j, h ((i : ℚ) + 1)) * ∏ i ∈ range m, h (-((i : ℚ) + 1)) := by
  induction m with
  | zero =>
    simp only [add_zero, range_zero, prod_empty, mul_one]
    induction j with
    | zero => simp
    | succ j ih =>
      rw [prod_range_succ', prod_range_succ (fun i : ℕ => h ((i : ℚ) + 1)), ← mul_assoc, ← ih]
      congr 1
      · apply prod_congr rfl
        intro i _
        congr 1; push_cast; ring
      · congr 1; push_cast; ring
  | succ m ih =>
    rw [← add_assoc, prod_range_succ, ih, prod_range_succ (fun i : ℕ => h (-((i : ℚ) + 1))), ← mul_assoc]
    congr 2
    push_cast; ring

lemma prod_shift (n : ℕ) : (∏ i ∈ range n, (3 * ((i : ℚ) + 1))) = 3 ^ n * n.factorial := by
  rw [prod_mul_distrib]
  simp only [prod_const, card_range]
  congr 1
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

lemma prod_erase0 (j m : ℕ) : ∏ k ∈ (range (j + m + 1)).erase j, (3 * ((j : ℚ) - k))
    = (-1) ^ m * 3 ^ (j + m) * (j.factorial * m.factorial) := by
  have hh := split (fun x => if x = 0 then 1 else 3 * x) j m
  have e1 : ∏ k ∈ (range (j + m + 1)).erase j, (3 * ((j : ℚ) - k))
      = ∏ k ∈ range (j + m + 1), (fun x : ℚ => if x = 0 then 1 else 3 * x) ((j : ℚ) - k) := by
    rw [← prod_erase (s := range (j + m + 1)) (a := j)]
    · apply prod_congr rfl
      intro k hk
      have hne : k ≠ j := (mem_erase.1 hk).1
      have : (j : ℚ) - k ≠ 0 := by
        rw [sub_ne_zero]; exact_mod_cast hne.symm
      simp [this]
    · simp
  rw [e1, hh]
  have a1 : ∏ i ∈ range j, (fun x : ℚ => if x = 0 then 1 else 3 * x) ((i : ℚ) + 1) = 3 ^ j * j.factorial := by
    rw [← prod_shift]
    apply prod_congr rfl
    intro i _
    have : (i : ℚ) + 1 ≠ 0 := by positivity
    simp [this]
  have a2 : ∏ i ∈ range m, (fun x : ℚ => if x = 0 then 1 else 3 * x) (-((i : ℚ) + 1)) = (-1) ^ m * (3 ^ m * m.factorial) := by
    rw [← prod_shift]
    have : ((-1 : ℚ)) ^ m = ∏ i ∈ range m, (-1 : ℚ) := by simp
    rw [this, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    have : -((i : ℚ) + 1) ≠ 0 := by
      have : (i : ℚ) + 1 ≠ 0 := by positivity
      exact neg_ne_zero.2 this
    simp only [this, if_false]; ring
  rw [a1, a2]
  simp only [if_true]
  rw [pow_add]; ring

lemma prod_A (j m : ℕ) : ∏ k ∈ range (j + m + 1), (3 * ((j : ℚ) - k) - 1)
    = - ((-1) ^ m * (p j * q m)) := by
  have hh := split (fun x => 3 * x - 1) j m
  rw [hh]
  have a1 : ∏ i ∈ range j, (3 * ((i : ℚ) + 1) - 1) = p j := by
    apply prod_congr rfl; intro i _; ring
  have a2 : ∏ i ∈ range m, (3 * (-((i : ℚ) + 1)) - 1) = (-1) ^ m * q m := by
    have : ((-1 : ℚ)) ^ m = ∏ i ∈ range m, (-1 : ℚ) := by simp
    rw [this, q, ← prod_mul_distrib]
    apply prod_congr rfl; intro i _; ring
  rw [a1, a2]; ring

lemma prod_B (j m : ℕ) : ∏ k ∈ range (j + m + 1), (3 * ((j : ℚ) - k) + 1)
    = (-1) ^ m * (q j * p m) := by
  have hh := split (fun x => 3 * x + 1) j m
  rw [hh]
  have a1 : ∏ i ∈ range j, (3 * ((i : ℚ) + 1) + 1) = q j := by
    apply prod_congr rfl; intro i _; ring
  have a2 : ∏ i ∈ range m, (3 * (-((i : ℚ) + 1)) + 1) = (-1) ^ m * p m := by
    have : ((-1 : ℚ)) ^ m = ∏ i ∈ range m, (-1 : ℚ) := by simp
    rw [this, p, ← prod_mul_distrib]
    apply prod_congr rfl; intro i _; ring
  rw [a1, a2]; ring

def v : ℕ ⊕ ℕ → ℚ := Sum.elim (fun j => 3 * (j : ℚ)) (fun j => 3 * (j : ℚ) + 1)

lemma v_inj : Function.Injective v := by
  have key : ∀ a b : ℕ, (3 * (a : ℚ)) ≠ 3 * (b : ℚ) + 1 := by
    intro a b h
    have : 3 * a = 3 * b + 1 := by exact_mod_cast h
    omega
  rintro (a | a) (b | b) h
  · simp [v] at h; simp [h]
  · exact absurd h (key a b)
  · exact absurd h.symm (key b a)
  · simp [v] at h; simp [h]

lemma neg_one_sq_pow (m : ℕ) : ((-1 : ℚ)) ^ m * (-1) ^ m = 1 := by
  rw [← mul_pow]; norm_num

lemma moment (r : ℕ) (P : ℚ[X]) (hP : P.natDegree ≤ 2 * r) :
    ∑ j ∈ range (r + 1), (W j (r - j) : ℚ) * P.eval (3 * (j : ℚ))
      = ∑ j ∈ range (r + 1), (W (r - j) j : ℚ) * P.eval (3 * (j : ℚ) + 1) := by
  set s : Finset (ℕ ⊕ ℕ) := (range (r + 1)).disjSum (range (r + 1)) with hs
  have hcard : #s = 2 * r + 2 := by rw [hs, card_disjSum, card_range]; ring
  have hdeg : P.degree < #s := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [hcard]
    exact_mod_cast (by omega : P.natDegree < 2 * r + 2)
  have hL := Lagrange.coeff_eq_sum (s := s) (v := v) (v_inj.injOn) hdeg
  rw [coeff_eq_zero_of_natDegree_lt (by rw [hcard]; omega), hs, sum_disjSum] at hL
  set c : ℚ := 1 / (9 ^ r * (p r * q r)) with hc
  have hcne : c ≠ 0 := by
    have := p_pos r
    have := q_pos r
    rw [hc]; positivity
  have e1 : ∀ j ∈ range (r + 1), P.eval (v (Sum.inl j)) /
      ∏ i ∈ ((range (r + 1)).disjSum (range (r + 1))).erase (Sum.inl j), (v (Sum.inl j) - v i)
      = -c * ((W j (r - j) : ℚ) * P.eval (3 * (j : ℚ))) := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, r = j + m := ⟨r - j, by have := mem_range.1 hj; omega⟩
    have he : ((range (j + m + 1)).disjSum (range (j + m + 1))).erase (Sum.inl j)
        = ((range (j + m + 1)).erase j).disjSum (range (j + m + 1)) := by
      ext (x | x) <;> simp
    rw [he, prod_disjSum]
    have h1 : ∏ k ∈ (range (j + m + 1)).erase j, (v (Sum.inl j) - v (Sum.inl k))
        = (-1) ^ m * 3 ^ (j + m) * (j.factorial * m.factorial) := by
      rw [← prod_erase0]; apply prod_congr rfl; intro k _; simp only [v, Sum.elim_inl]; ring
    have h2 : ∏ k ∈ range (j + m + 1), (v (Sum.inl j) - v (Sum.inr k))
        = - ((-1) ^ m * (p j * q m)) := by
      rw [← prod_A]; apply prod_congr rfl; intro k _; simp only [v, Sum.elim_inl, Sum.elim_inr]; ring
    rw [h1, h2, show j + m - j = m by omega]
    have hW := W_eq j m
    have hpj := (p_pos j).ne'
    have hqm := (q_pos m).ne'
    have hpr := (p_pos (j+m)).ne'
    have hqr := (q_pos (j+m)).ne'
    have hj0 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have hm0 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have h1m : ((-1 : ℚ)) ^ m ≠ 0 := by positivity
    have hden : (-1 : ℚ) ^ m * 3 ^ (j + m) * (j.factorial * m.factorial) * -((-1) ^ m * (p j * q m))
        = -(3 ^ (j + m) * (j.factorial * m.factorial * p j * q m)) := by
      linear_combination (-(3 ^ (j + m) * (j.factorial * m.factorial * p j * q m))) * neg_one_sq_pow m
    rw [hden, hc, show (9 : ℚ) ^ (j+m) = 3 ^ (j+m) * 3 ^ (j+m) by rw [← mul_pow]; norm_num]
    have hD : (j.factorial * m.factorial * p j * q m : ℚ) ≠ 0 := by positivity
    simp only [v, Sum.elim_inl]
    rw [div_eq_iff (by simp [hD, hpj, hqm, hj0, hm0])]
    field_simp
    linear_combination (-(P.eval (3 * (j:ℚ)))) * hW
  have e2 : ∀ j ∈ range (r + 1), P.eval (v (Sum.inr j)) /
      ∏ i ∈ ((range (r + 1)).disjSum (range (r + 1))).erase (Sum.inr j), (v (Sum.inr j) - v i)
      = c * ((W (r - j) j : ℚ) * P.eval (3 * (j : ℚ) + 1)) := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, r = j + m := ⟨r - j, by have := mem_range.1 hj; omega⟩
    have he : ((range (j + m + 1)).disjSum (range (j + m + 1))).erase (Sum.inr j)
        = (range (j + m + 1)).disjSum ((range (j + m + 1)).erase j) := by
      ext (x | x) <;> simp
    rw [he, prod_disjSum]
    have h1 : ∏ k ∈ (range (j + m + 1)).erase j, (v (Sum.inr j) - v (Sum.inr k))
        = (-1) ^ m * 3 ^ (j + m) * (j.factorial * m.factorial) := by
      rw [← prod_erase0]; apply prod_congr rfl; intro k _; simp only [v, Sum.elim_inr]; ring
    have h2 : ∏ k ∈ range (j + m + 1), (v (Sum.inr j) - v (Sum.inl k))
        = (-1) ^ m * (q j * p m) := by
      rw [← prod_B]; apply prod_congr rfl; intro k _; simp only [v, Sum.elim_inl, Sum.elim_inr]; ring
    rw [h1, h2, show j + m - j = m by omega]
    have hW := W_eq m j
    rw [add_comm m j] at hW
    have hpj := (q_pos j).ne'
    have hqm := (p_pos m).ne'
    have hpr := (p_pos (j+m)).ne'
    have hqr := (q_pos (j+m)).ne'
    have hj0 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have hm0 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hden : (-1 : ℚ) ^ m * (q j * p m) * ((-1) ^ m * 3 ^ (j + m) * (j.factorial * m.factorial))
        = (3 ^ (j + m) * (m.factorial * j.factorial * p m * q j)) := by
      linear_combination ((3 ^ (j + m) * (m.factorial * j.factorial * p m * q j))) * neg_one_sq_pow m
    rw [hden, hc, show (9 : ℚ) ^ (j+m) = 3 ^ (j+m) * 3 ^ (j+m) by rw [← mul_pow]; norm_num]
    simp only [v, Sum.elim_inr]
    rw [div_eq_iff (by simp [hpj, hqm, hj0, hm0])]
    field_simp
    linear_combination (-(P.eval (3 * (j:ℚ) + 1))) * hW
  rw [sum_congr rfl e1, sum_congr rfl e2, ← mul_sum, ← mul_sum] at hL
  have : c * (∑ j ∈ range (r + 1), (W (r - j) j : ℚ) * P.eval (3 * (j : ℚ) + 1)
     - ∑ j ∈ range (r + 1), (W j (r - j) : ℚ) * P.eval (3 * (j : ℚ))) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hcne
  · linarith

def cc (r k : ℕ) : ℤ := ∑ j ∈ range (r + 1), (W j (r - j) : ℤ) * ((3 * j).choose k : ℤ)
      - ∑ j ∈ range (r + 1), (W (r - j) j : ℤ) * ((3 * j + 1).choose k : ℤ)

lemma choose_poly (k : ℕ) : ∃ P : ℚ[X], P.natDegree ≤ k ∧ ∀ n : ℕ, P.eval (n : ℚ) = (n.choose k : ℚ) := by
  refine ⟨C ((k.factorial : ℚ)⁻¹) * descPochhammer ℚ k, ?_, ?_⟩
  · refine (natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
  · intro n
    rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    have : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    field_simp

lemma cc_zero (r k : ℕ) (hk : k ≤ 2 * r) : cc r k = 0 := by
  obtain ⟨P, hP, hPe⟩ := choose_poly k
  have := moment r P (hP.trans hk)
  have h1 : ((cc r k : ℤ) : ℚ) = 0 := by
    unfold cc
    push_cast
    rw [sub_eq_zero]
    convert this using 2 with j _ j _
    · rw [← hPe]; push_cast; rfl
    · rw [← hPe]; push_cast; rfl
  exact_mod_cast h1

lemma two_bound (r : ℕ) : r + 1 ≤ 2 ^ r := Nat.lt_two_pow_self

lemma cc_bound (r k : ℕ) : |cc r k| ≤ 32 * 576 ^ r := by
  have b1 : ∀ j ∈ range (r + 1), (W j (r - j) : ℤ) * ((3 * j).choose k : ℤ) ≤ 8 * 36 ^ r * 2 ^ (3 * r + 1) := by
    intro j hj
    have hj' := mem_range.1 hj
    have h1 := W_le j (r - j)
    rw [show j + (r - j) = r by omega] at h1
    have h2 : (3 * j).choose k ≤ 2 ^ (3 * r + 1) :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast Nat.mul_le_mul h1 h2
  have b2 : ∀ j ∈ range (r + 1), (W (r - j) j : ℤ) * ((3 * j + 1).choose k : ℤ) ≤ 8 * 36 ^ r * 2 ^ (3 * r + 1) := by
    intro j hj
    have hj' := mem_range.1 hj
    have h1 := W_le (r - j) j
    rw [show (r - j) + j = r by omega] at h1
    have h2 : (3 * j + 1).choose k ≤ 2 ^ (3 * r + 1) :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact_mod_cast Nat.mul_le_mul h1 h2
  have s1 := sum_le_card_nsmul _ _ _ b1
  have s2 := sum_le_card_nsmul _ _ _ b2
  have p1 : 0 ≤ ∑ j ∈ range (r + 1), (W j (r - j) : ℤ) * ((3 * j).choose k : ℤ) := sum_nonneg fun _ _ => by positivity
  have p2 : 0 ≤ ∑ j ∈ range (r + 1), (W (r - j) j : ℤ) * ((3 * j + 1).choose k : ℤ) := sum_nonneg fun _ _ => by positivity
  simp only [card_range, nsmul_eq_mul] at s1 s2
  have t : ((r + 1 : ℕ) : ℤ) * (8 * 36 ^ r * 2 ^ (3 * r + 1)) ≤ 32 * 576 ^ r := by
    have h := two_bound r
    have h' : ((r + 1 : ℕ) : ℤ) ≤ 2 ^ r := by exact_mod_cast h
    calc ((r + 1 : ℕ) : ℤ) * (8 * 36 ^ r * 2 ^ (3 * r + 1)) ≤ 2 ^ r * (8 * 36 ^ r * 2 ^ (3 * r + 1)) := by gcongr
      _ = 16 * 576 ^ r := by
        rw [show (576 : ℤ) = 2 * 36 * 2 ^ 3 by norm_num, mul_pow, mul_pow, ← pow_mul, pow_succ]; ring
      _ ≤ _ := by gcongr; norm_num
  unfold cc
  rw [abs_le]
  constructor <;> linarith

noncomputable def A (r : ℕ) : ℂ[X] := ∑ j ∈ range (r + 1), C (W j (r - j) : ℂ) * X ^ j
noncomputable def B (r : ℕ) : ℂ[X] := ∑ j ∈ range (r + 1), C (W (r - j) j : ℂ) * X ^ j
noncomputable def F (r : ℕ) : ℂ[X] := (A r).comp (X ^ 3) - X * (B r).comp (X ^ 3)

lemma X_expand (n N : ℕ) (h : n < N) : (X ^ n : ℂ[X]) = ∑ k ∈ range N, C ((n.choose k : ℕ) : ℂ) * (X - 1) ^ k := by
  have h1 : (X ^ n : ℂ[X]) = ((X - 1) + 1) ^ n := by rw [sub_add_cancel]
  rw [h1, add_pow]
  have : range (n + 1) ⊆ range N := range_subset_range.2 h
  rw [← sum_subset this]
  · apply sum_congr rfl
    intro k _
    simp only [one_pow, mul_one, map_natCast]
    ring
  · intro k _ hk
    have : n < k := by simpa using hk
    simp [Nat.choose_eq_zero_of_lt this]

lemma F_eq (r : ℕ) : F r = ∑ k ∈ range (3 * r + 2), C ((cc r k : ℤ) : ℂ) * (X - 1) ^ k := by
  have e1 : (A r).comp (X ^ 3) = ∑ j ∈ range (r + 1), C (W j (r - j) : ℂ) *
      ∑ k ∈ range (3 * r + 2), C (((3 * j).choose k : ℕ) : ℂ) * (X - 1) ^ k := by
    unfold A
    rw [Polynomial.sum_comp]
    apply sum_congr rfl
    intro j hj
    have := mem_range.1 hj
    rw [← X_expand (3 * j) (3 * r + 2) (by omega)]
    simp [pow_mul]
  have e2 : X * (B r).comp (X ^ 3) = ∑ j ∈ range (r + 1), C (W (r - j) j : ℂ) *
      ∑ k ∈ range (3 * r + 2), C (((3 * j + 1).choose k : ℕ) : ℂ) * (X - 1) ^ k := by
    unfold B
    rw [Polynomial.sum_comp, mul_sum]
    apply sum_congr rfl
    intro j hj
    have := mem_range.1 hj
    rw [← X_expand (3 * j + 1) (3 * r + 2) (by omega)]
    simp [pow_mul, pow_succ]
    ring
  unfold F
  rw [e1, e2]
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := range (r + 1)) (t := range (3 * r + 2)), ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  unfold cc
  push_cast
  simp only [map_sub, map_sum, map_mul, sub_mul, sum_mul, mul_assoc]

lemma F_dvd (r : ℕ) : (X - 1 : ℂ[X]) ^ (2 * r + 1) ∣ F r := by
  rw [F_eq]
  apply dvd_sum
  intro k _
  by_cases hk : k ≤ 2 * r
  · simp [cc_zero r k hk]
  · exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _

noncomputable def Dt (r : ℕ) : ℂ[X] := A r * B (r + 1) - A (r + 1) * B r

lemma A_deg (r : ℕ) : (A r).natDegree ≤ r := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have := mem_range.1 hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma B_deg (r : ℕ) : (B r).natDegree ≤ r := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have := mem_range.1 hj
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma Dt_deg (r : ℕ) : (Dt r).natDegree ≤ 2 * r + 1 := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans (by have := A_deg r; have := B_deg (r+1); omega)
  · exact natDegree_mul_le.trans (by have := A_deg (r+1); have := B_deg r; omega)

lemma Dt_dvd_comp (r : ℕ) : (X - 1 : ℂ[X]) ^ (2 * r + 1) ∣ (Dt r).comp (X ^ 3) := by
  have : (Dt r).comp (X ^ 3) = (B (r + 1)).comp (X ^ 3) * F r - (B r).comp (X ^ 3) * F (r + 1) := by
    unfold Dt F
    simp only [sub_comp, mul_comp]
    ring
  rw [this]
  apply dvd_sub
  · exact (F_dvd r).mul_left _
  · exact ((pow_dvd_pow _ (by omega)).trans (F_dvd (r + 1))).mul_left _

lemma f_zero (a : ℕ) : f a 0 = 1 := by simp [f]

lemma f_succ (a r : ℕ) : f a (r + 1) * (r + 1) = 3 * (a + 3 * r) * f a r := by
  have h1 := f_mul a (r + 1)
  have h2 := f_mul a r
  rw [prod_range_succ, Nat.factorial_succ, pow_succ] at h1
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos r)
  calc f a (r + 1) * (r + 1) * r.factorial = f a (r + 1) * ((r + 1) * r.factorial) := by ring
    _ = 3 * (a + 3 * r) * (f a r * r.factorial) := by rw [h1, h2]; ring
    _ = _ := by ring

lemma Dt_zero (r : ℕ) : (Dt r).eval 0 ≠ 0 := by
  have hA : ∀ r, (A r).eval 0 = (f 2 r : ℂ) := by
    intro r
    unfold A
    rw [eval_finsetSum, sum_eq_single 0]
    · simp [W, f_zero]
    · intro j _ hj; simp [hj]
    · simp
  have hB : ∀ r, (B r).eval 0 = (f 4 r : ℂ) := by
    intro r
    unfold B
    rw [eval_finsetSum, sum_eq_single 0]
    · simp [W, f_zero]
    · intro j _ hj; simp [hj]
    · simp
  unfold Dt
  rw [eval_sub, eval_mul, eval_mul, hA, hB, hA, hB, sub_ne_zero]
  intro h
  have h' : f 2 r * f 4 (r + 1) = f 2 (r + 1) * f 4 r := by exact_mod_cast h
  have h2 := f_succ 2 r
  have h4 := f_succ 4 r
  have p2 := f_pos 2 r (by norm_num)
  have p4 := f_pos 4 r (by norm_num)
  have hpp : 0 < f 2 r * f 4 r := Nat.mul_pos p2 p4
  have : f 2 r * (f 4 (r + 1) * (r + 1)) = (f 2 (r + 1) * (r + 1)) * f 4 r := by
    calc _ = f 2 r * f 4 (r + 1) * (r + 1) := by ring
      _ = _ := by rw [h']; ring
  rw [h2, h4] at this
  nlinarith

lemma Dt_dvd (r : ℕ) : (X - 1 : ℂ[X]) ^ (2 * r + 1) ∣ Dt r := by
  have hne : Dt r ≠ 0 := by
    intro h; apply Dt_zero r; rw [h]; simp
  obtain ⟨E, hE, hEd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (Dt r) hne 1
  set m := rootMultiplicity 1 (Dt r)
  by_cases hm : 2 * r + 1 ≤ m
  · rw [hE]
    simp only [map_one]
    exact (pow_dvd_pow _ hm).mul_right _
  · exfalso
    have hd := Dt_dvd_comp r
    rw [hE] at hd
    have e : (((X : ℂ[X]) - C 1) ^ m * E).comp (X ^ 3) = (X - 1) ^ m * ((X ^ 2 + X + 1) ^ m * E.comp (X ^ 3)) := by
      rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, ← mul_assoc, ← mul_pow]
      congr 2
      simp only [map_one]; ring
    rw [e] at hd
    have hd2 : (X - 1 : ℂ[X]) ^ m * (X - 1) ∣ (X - 1) ^ m * ((X ^ 2 + X + 1) ^ m * E.comp (X ^ 3)) := by
      rw [← pow_succ]
      exact (pow_dvd_pow _ (by omega)).trans hd
    have hX : (X - 1 : ℂ[X]) ≠ 0 := by
      have := X_sub_C_ne_zero (1 : ℂ)
      simpa using this
    have hd3 := (mul_dvd_mul_iff_left (pow_ne_zero m hX)).1 hd2
    have hr : IsRoot ((X ^ 2 + X + 1) ^ m * E.comp (X ^ 3)) (1 : ℂ) := by
      rw [← dvd_iff_isRoot]; simpa using hd3
    rw [IsRoot, eval_mul, eval_comp] at hr
    simp only [eval_pow, eval_add, eval_X, eval_one, one_pow] at hr
    have h3 : ((1 : ℂ) + 1 + 1) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have : eval 1 E = 0 := by simpa [h3] using hr
    exact hEd (dvd_iff_isRoot.2 this)

lemma Dt_ne (r : ℕ) (w : ℂ) (hw : w ≠ 1) : (Dt r).eval w ≠ 0 := by
  obtain ⟨E, hE⟩ := Dt_dvd r
  have hne : Dt r ≠ 0 := by
    intro h; apply Dt_zero r; rw [h]; simp
  have hEne : E ≠ 0 := by rintro rfl; simp at hE; exact hne hE
  have hX : (X - 1 : ℂ[X]).natDegree = 1 := by
    have := natDegree_X_sub_C (1 : ℂ); simpa using this
  have hX0 : (X - 1 : ℂ[X]) ≠ 0 := by
    have := X_sub_C_ne_zero (1 : ℂ)
    simpa using this
  have hd := Dt_deg r
  rw [hE, natDegree_mul (pow_ne_zero _ hX0) hEne, natDegree_pow, hX] at hd
  have h0 : E.natDegree = 0 := by omega
  rw [eq_C_of_natDegree_eq_zero h0] at hE
  have hz := Dt_zero r
  rw [hE] at hz ⊢
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_one, eval_C] at hz ⊢
  exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hw)) (right_ne_zero_of_mul hz)

end OMA.Smooth

namespace OMA.Smooth

lemma three_bound (r : ℕ) : 3 * r + 2 ≤ 2 * 4 ^ r := by
  induction r with
  | zero => norm_num
  | succ n ih =>
    have := Nat.one_le_pow n 4 (by norm_num)
    rw [pow_succ]; omega

lemma F_norm (r : ℕ) (t : ℂ) (e : ℝ) (he : ‖t - 1‖ ≤ e) (he1 : e ≤ 1) :
    ‖(F r).eval t‖ ≤ 64 * 2304 ^ r * e ^ (2 * r + 1) := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  rw [F_eq, eval_finsetSum]
  have hb : ∀ k ∈ range (3 * r + 2), ‖eval t (C ((cc r k : ℤ) : ℂ) * (X - 1) ^ k)‖ ≤ 32 * 576 ^ r * e ^ (2 * r + 1) := by
    intro k _
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
    by_cases hk : k ≤ 2 * r
    · rw [cc_zero r k hk]; simp; positivity
    · rw [norm_mul, norm_pow, Complex.norm_intCast]
      have h1 : |((cc r k : ℤ) : ℝ)| ≤ 32 * 576 ^ r := by exact_mod_cast cc_bound r k
      have h2 : ‖t - 1‖ ^ k ≤ e ^ (2 * r + 1) :=
        (pow_le_pow_left₀ (norm_nonneg _) he k).trans (pow_le_pow_of_le_one he0 he1 (by omega))
      gcongr
  refine (norm_sum_le_of_le _ hb).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have h : ((3 * r + 2 : ℕ) : ℝ) ≤ 2 * 4 ^ r := by
    have : 3 * r + 2 ≤ 2 * 4 ^ r := by
      exact three_bound r
    exact_mod_cast this
  calc ((3 * r + 2 : ℕ) : ℝ) * (32 * 576 ^ r * e ^ (2 * r + 1)) ≤ (2 * 4 ^ r) * (32 * 576 ^ r * e ^ (2 * r + 1)) := by gcongr
    _ = _ := by rw [show (2304 : ℝ) = 4 * 576 by norm_num, mul_pow]; ring


end OMA.Smooth

namespace OMA.Smooth

open NumberField UniqueFactorizationMonoid

lemma inf_fiber {α : Type*} {C : Type*} (Q : Set α) (hQ : Q.Infinite) (g : α → C) (h : (g '' Q).Finite) :
    ∃ Q' ⊆ Q, Q'.Infinite ∧ ∀ x ∈ Q', ∀ y ∈ Q', g x = g y := by
  by_contra hcon
  apply hQ
  apply Set.Finite.of_finite_fibers g h
  intro c _
  by_contra hinf
  apply hcon
  refine ⟨Q ∩ g ⁻¹' {c}, Set.inter_subset_left, hinf, ?_⟩
  rintro x ⟨_, hx⟩ y ⟨_, hy⟩
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hx hy
  rw [hx, hy]

lemma units_cubes {K : Type*} [Field K] [NumberField K] :
    Finite ((𝓞 K)ˣ ⧸ (powMonoidHom 3 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) := by
  haveI : Group.FG (𝓞 K)ˣ := Group.fg_iff_monoid_fg.2 inferInstance
  haveI : Group.FG ((𝓞 K)ˣ ⧸ (powMonoidHom 3 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range) := QuotientGroup.fg _
  apply CommGroup.finite_of_fg_torsion
  intro x
  induction x using QuotientGroup.induction_on with
  | H z =>
    rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨3, by norm_num, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨z, rfl⟩

lemma ideal_prod {K : Type*} [Field K] [NumberField K] (T : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (hI : I ≠ 0)
    (hT : ∀ p ∈ normalizedFactors I, p ∈ T) :
    I = ∏ p ∈ T, p ^ (normalizedFactors I).count p := by
  classical
  conv_lhs => rw [← prod_normalizedFactors_eq_self hI]
  rw [Finset.prod_multiset_count]
  apply Finset.prod_subset
  · intro p hp
    exact hT p (Multiset.mem_toFinset.1 hp)
  · intro p _ hp
    rw [Multiset.mem_toFinset] at hp
    rw [Multiset.count_eq_zero_of_notMem hp, pow_zero]

lemma cube_class {K : Type*} [Field K] [NumberField K] (Q : Set ℕ) (hQ : Q.Infinite) (u : ℕ → 𝓞 K)
    (hu : ∀ q ∈ Q, u q ≠ 0) (N : 𝓞 K) (hN : N ≠ 0)
    (hp : ∀ q ∈ Q, ∀ p : Ideal (𝓞 K), p.IsPrime → u q ∈ p → N ∈ p) :
    ∃ Q' ⊆ Q, Q'.Infinite ∧ ∀ q1 ∈ Q', ∀ q2 ∈ Q', ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧ u q1 * x ^ 3 = u q2 * y ^ 3 := by
  classical
  set T : Finset (Ideal (𝓞 K)) := (normalizedFactors (Ideal.span {N})).toFinset with hT
  have hNs : Ideal.span {N} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hN
  have hTne : ∀ p ∈ T, p ≠ 0 := by
    intro p hpT
    exact (prime_of_normalized_factor p (Multiset.mem_toFinset.1 hpT)).ne_zero
  let I : ℕ → Ideal (𝓞 K) := fun q => Ideal.span {u q}
  have hI : ∀ q ∈ Q, I q ≠ 0 := by
    intro q hq
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hu q hq
  have hIT : ∀ q ∈ Q, ∀ p ∈ normalizedFactors (I q), p ∈ T := by
    intro q hq p hpm
    have hpr := prime_of_normalized_factor p hpm
    have hdv := dvd_of_mem_normalizedFactors hpm
    have hmem : u q ∈ p := Ideal.dvd_span_singleton.1 hdv
    have hNm := hp q hq p (Ideal.isPrime_of_prime hpr) hmem
    rw [hT, Multiset.mem_toFinset, mem_normalizedFactors_iff hNs]
    exact ⟨hpr, Ideal.dvd_span_singleton.2 hNm⟩
  let J : ℕ → Ideal (𝓞 K) := fun q => ∏ p ∈ T, p ^ ((normalizedFactors (I q)).count p / 3)
  have hJ : ∀ q, J q ≠ 0 := by
    intro q
    exact Finset.prod_ne_zero_iff.2 fun p hpT => pow_ne_zero _ (hTne p hpT)
  let A : (T → Fin 3) → Ideal (𝓞 K) := fun c => ∏ p : T, (p : Ideal (𝓞 K)) ^ (c p : ℕ)
  let col : ℕ → (T → Fin 3) := fun q p => ⟨(normalizedFactors (I q)).count (p : Ideal (𝓞 K)) % 3, Nat.mod_lt _ (by norm_num)⟩
  have hdec : ∀ q ∈ Q, I q = A (col q) * J q ^ 3 := by
    intro q hq
    conv_lhs => rw [ideal_prod T (I q) (hI q hq) (hIT q hq)]
    have : A (col q) = ∏ p ∈ T, p ^ ((normalizedFactors (I q)).count p % 3) := by
      rw [← Finset.prod_coe_sort]
    rw [this, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  let cl : ℕ → ClassGroup (𝓞 K) := fun q => ClassGroup.mk0 ⟨J q, mem_nonZeroDivisors_iff_ne_zero.2 (hJ q)⟩
  obtain ⟨Q1, hQ1, hQ1i, hQ1c⟩ := inf_fiber Q hQ (fun q => (col q, cl q)) (Set.toFinite _)
  have hunit : ∀ q1 ∈ Q1, ∀ q2 ∈ Q1, ∃ (ε : (𝓞 K)ˣ) (x y : 𝓞 K), x ≠ 0 ∧ y ≠ 0 ∧ u q1 * x ^ 3 = ε * (u q2 * y ^ 3) := by
    intro q1 h1 q2 h2
    have hc := hQ1c q1 h1 q2 h2
    simp only [Prod.mk.injEq] at hc
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨x, y, hx, hy, hxy⟩ := ClassGroup.mk0_eq_mk0_iff.1 hc2
    simp only at hxy
    refine ?_
    have e : Ideal.span {u q1 * x ^ 3} = Ideal.span {u q2 * y ^ 3} := by
      rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
        ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
      have d1 := hdec q1 (hQ1 h1)
      have d2 := hdec q2 (hQ1 h2)
      change I q1 * _ = I q2 * _
      rw [d1, d2, hc1]
      calc A (col q2) * J q1 ^ 3 * Ideal.span {x} ^ 3 = A (col q2) * (Ideal.span {x} * J q1) ^ 3 := by ring
        _ = A (col q2) * (Ideal.span {y} * J q2) ^ 3 := by rw [hxy]
        _ = _ := by ring
    rw [Ideal.span_singleton_eq_span_singleton] at e
    obtain ⟨ε, hε⟩ := e.symm
    exact ⟨ε, x, y, hx, hy, by rw [← hε]; ring⟩
  obtain ⟨q0, hq0⟩ := hQ1i.nonempty
  have hunit0 : ∀ q : ℕ, ∃ ε : (𝓞 K)ˣ, q ∈ Q1 → ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧ u q * x ^ 3 = ε * (u q0 * y ^ 3) := by
    intro q
    by_cases hq : q ∈ Q1
    · obtain ⟨ε, h⟩ := hunit q hq q0 hq0
      exact ⟨ε, fun _ => h⟩
    · exact ⟨1, fun h => absurd h hq⟩
  choose ε hε using hunit0
  haveI := units_cubes (K := K)
  obtain ⟨Q2, hQ2, hQ2i, hQ2c⟩ := inf_fiber Q1 hQ1i
    (fun q => (QuotientGroup.mk (ε q) : (𝓞 K)ˣ ⧸ (powMonoidHom 3 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range)) (Set.toFinite _)
  refine ⟨Q2, hQ2.trans hQ1, hQ2i, fun q1 h1 q2 h2 => ?_⟩
  have hc := hQ2c q1 h1 q2 h2
  rw [QuotientGroup.eq] at hc
  obtain ⟨η, hη⟩ := hc
  have hη' : ε q2 = ε q1 * η ^ 3 := by
    have : η ^ 3 = (ε q1)⁻¹ * ε q2 := hη
    rw [this]; group
  obtain ⟨x1, y1, hx1, hy1, e1⟩ := hε q1 (hQ2 h1)
  obtain ⟨x2, y2, hx2, hy2, e2⟩ := hε q2 (hQ2 h2)
  refine ⟨x1 * (η : 𝓞 K) * y2, x2 * y1, mul_ne_zero (mul_ne_zero hx1 η.ne_zero) hy2, mul_ne_zero hx2 hy1, ?_⟩
  rw [hη'] at e2
  push_cast at e2
  linear_combination ((η : 𝓞 K) * y2) ^ 3 * e1 - y1 ^ 3 * e2

lemma exists_big {K : Type*} [Field K] [NumberField K] (x : K) (hx : IsIntegral ℤ x) (h0 : x ≠ 0) :
    ∃ σ : K →+* ℂ, 1 ≤ ‖σ x‖ := by
  by_contra! hcon
  let xx : 𝓞 K := ⟨x, hx⟩
  have hxx : xx ≠ 0 := by
    intro h; apply h0
    have h' : ((xx : 𝓞 K) : K) = 0 := by rw [h]; simp
    exact h'
  have hn : Algebra.norm ℤ xx ≠ 0 := Algebra.norm_ne_zero_iff.2 hxx
  have h1 := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  have h2 := Algebra.coe_norm_int xx
  have h3 : ((Algebra.norm ℤ xx : ℤ) : ℂ) = ∏ σ : K →ₐ[ℚ] ℂ, σ x := by
    rw [← h1]
    have : (Algebra.norm ℚ x) = ((Algebra.norm ℤ xx : ℤ) : ℚ) := by rw [h2]; rfl
    rw [this]; simp
  have h4 : ‖((Algebra.norm ℤ xx : ℤ) : ℂ)‖ < 1 := by
    rw [h3, norm_prod]
    obtain ⟨τ⟩ : Nonempty (K →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift⟩
    calc ∏ σ : K →ₐ[ℚ] ℂ, ‖σ x‖ < ∏ σ : K →ₐ[ℚ] ℂ, (1 : ℝ) := by
          apply Finset.prod_lt_prod_of_nonempty
          · intro σ _
            exact norm_pos_iff.2 ((map_ne_zero σ).2 h0)
          · intro σ _; exact hcon σ.toRingHom
          · exact ⟨τ, Finset.mem_univ _⟩
      _ = 1 := by simp
  rw [Complex.norm_intCast] at h4
  have h5 : |Algebra.norm ℤ xx| < 1 := by exact_mod_cast h4
  exact hn (Int.abs_lt_one_iff.1 h5)

end OMA.Smooth

namespace OMA.Smooth

/-- homogenised forms -/
noncomputable def Ah {R : Type*} [CommRing R] (r : ℕ) (a c : R) : R :=
  ∑ j ∈ range (r + 1), (W j (r - j) : R) * (a ^ j * c ^ (r - j))
noncomputable def Bh {R : Type*} [CommRing R] (r : ℕ) (a c : R) : R :=
  ∑ j ∈ range (r + 1), (W (r - j) j : R) * (a ^ j * c ^ (r - j))

lemma map_Ah {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ) (a c : R) :
    f (Ah r a c) = Ah r (f a) (f c) := by
  unfold Ah; simp
lemma map_Bh {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (r : ℕ) (a c : R) :
    f (Bh r a c) = Bh r (f a) (f c) := by
  unfold Bh; simp

lemma hom_aux (a c : ℂ) (hc : c ≠ 0) (j r : ℕ) (hj : j ≤ r) : a ^ j * c ^ (r - j) = c ^ r * (a / c) ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j + m - j = m by omega, div_pow, pow_add]
  field_simp

lemma Ah_eq (r : ℕ) (a c : ℂ) (h : c ≠ 0) : Ah r a c = c ^ r * (A r).eval (a / c) := by
  unfold Ah A
  rw [eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [hom_aux _ _ h j r (by have := mem_range.1 hj; omega)]
  simp only [eval_mul, eval_C, eval_pow, eval_X]; ring

lemma Bh_eq (r : ℕ) (a c : ℂ) (h : c ≠ 0) : Bh r a c = c ^ r * (B r).eval (a / c) := by
  unfold Bh B
  rw [eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [hom_aux _ _ h j r (by have := mem_range.1 hj; omega)]
  simp only [eval_mul, eval_C, eval_pow, eval_X]; ring

lemma det_ne (r : ℕ) (a c : ℂ) (h0 : c ≠ 0) (h : a ≠ c) :
    Ah r a c * Bh (r + 1) a c - Ah (r + 1) a c * Bh r a c ≠ 0 := by
  rw [Ah_eq r a c h0, Ah_eq (r+1) a c h0, Bh_eq r a c h0, Bh_eq (r+1) a c h0]
  have hw : a / c ≠ 1 := by
    intro h1; exact h ((div_eq_one_iff_eq h0).1 h1)
  have hD := Dt_ne r _ hw
  unfold Dt at hD
  rw [eval_sub, eval_mul, eval_mul] at hD
  have e : c ^ r * eval (a / c) (A r) * (c ^ (r + 1) * eval (a / c) (B (r + 1))) -
      c ^ (r + 1) * eval (a / c) (A (r + 1)) * (c ^ r * eval (a / c) (B r)) =
      (c ^ r * c ^ (r + 1)) * (eval (a / c) (A r) * eval (a / c) (B (r + 1)) -
        eval (a / c) (A (r + 1)) * eval (a / c) (B r)) := by ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0)) hD

lemma Bh_norm (r : ℕ) (a c : ℂ) (m : ℝ) (ha : ‖a‖ ≤ m) (hc : ‖c‖ ≤ m) : ‖Bh r a c‖ ≤ 8 * 72 ^ r * m ^ r := by
  have hm : 0 ≤ m := (norm_nonneg a).trans ha
  unfold Bh
  have hb : ∀ j ∈ range (r + 1), ‖(W (r - j) j : ℂ) * (a ^ j * c ^ (r - j))‖ ≤ 8 * 36 ^ r * m ^ r := by
    intro j hj
    have hj' := mem_range.1 hj
    have h1 := W_le (r - j) j
    rw [show (r - j) + j = r by omega] at h1
    have h2 : (W (r - j) j : ℝ) ≤ 8 * 36 ^ r := by exact_mod_cast h1
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    have e : m ^ r = m ^ j * m ^ (r - j) := by rw [← pow_add]; congr 1; omega
    rw [e]
    gcongr
  refine (norm_sum_le_of_le _ hb).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have h : ((r + 1 : ℕ) : ℝ) ≤ 2 ^ r := by exact_mod_cast two_bound r
  calc ((r + 1 : ℕ) : ℝ) * (8 * 36 ^ r * m ^ r) ≤ 2 ^ r * (8 * 36 ^ r * m ^ r) := by gcongr
    _ = _ := by rw [show (72 : ℝ) = 2 * 36 by norm_num, mul_pow]; ring

lemma lin_eq (r : ℕ) (a c t : ℂ) (hc : c ≠ 0) (ht : t ^ 3 = a / c) :
    Ah r a c - t * Bh r a c = c ^ r * (F r).eval t := by
  rw [Ah_eq r a c hc, Bh_eq r a c hc]
  unfold F
  simp only [eval_sub, eval_mul, eval_comp, eval_pow, eval_X, ht]
  ring

/-- a cube root close to one -/
lemma cube_root_near (w : ℂ) : ∃ t : ℂ, t ^ 3 = w ∧ ‖t - 1‖ ≤ 2 * ‖w - 1‖ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 3) (by norm_num)
  -- a primitive cube root of unity
  set o : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩ with ho
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have ho2 : o ^ 2 + o + 1 = 0 := by
    apply Complex.ext
    · simp only [ho, pow_two, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re]
      nlinarith
    · simp only [ho, pow_two, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im]
      ring
  have ho3 : o ^ 3 = 1 := by linear_combination (o - 1) * ho2
  have hon : ‖o‖ = 1 := by
    have : ‖o‖ ^ 3 = 1 := by rw [← norm_pow, ho3, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 this
  have key : ∀ t : ℂ, t ^ 3 = w → ‖t - 1‖ ≤ ‖o * t - 1‖ → ‖t - 1‖ ≤ ‖o ^ 2 * t - 1‖ → ‖t - 1‖ ≤ 2 * ‖w - 1‖ := by
    intro t ht h1 h2
    have hfac : w - 1 = (t - 1) * ((o * t - 1) * (o ^ 2 * t - 1)) := by
      rw [← ht]; linear_combination (t ^ 3 * (-1) - t + t ^ 2 * 1 + 0) * 0 - (t - 1) * (t ^ 2 * (o - 1) - t) * ho2
    have hd : ∀ z z' : ℂ, ‖z - z'‖ ^ 2 = 3 → ‖z‖ ≤ ‖z'‖ → 3 / 4 ≤ ‖z'‖ ^ 2 := by
      intro z z' hz hle
      have := norm_sub_le z z'
      nlinarith [norm_nonneg z, norm_nonneg z', norm_nonneg (z - z')]
    -- t - 1 and o^2 (o t - 1) = t - o^2
    have hn1 : ‖o ^ 2 * (o * t - 1)‖ = ‖o * t - 1‖ := by rw [norm_mul, norm_pow, hon]; ring
    have hn2 : ‖o * (o ^ 2 * t - 1)‖ = ‖o ^ 2 * t - 1‖ := by rw [norm_mul, hon]; ring
    have hdist : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      intro z; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have d1 : ‖(t - 1) - o ^ 2 * (o * t - 1)‖ ^ 2 = 3 := by
      have : (t - 1) - o ^ 2 * (o * t - 1) = -o - 2 := by linear_combination (-t) * ho3 + ho2
      rw [this, hdist]
      simp only [ho, Complex.sub_re, Complex.neg_re, Complex.sub_im, Complex.neg_im, Complex.re_ofNat, Complex.im_ofNat]
      nlinarith
    have d2 : ‖(t - 1) - o * (o ^ 2 * t - 1)‖ ^ 2 = 3 := by
      have : (t - 1) - o * (o ^ 2 * t - 1) = o - 1 := by linear_combination (-t) * ho3
      rw [this, hdist]
      simp only [ho, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
      nlinarith
    have e1 := hd _ _ d1 (by rw [hn1]; exact h1)
    have e2 := hd _ _ d2 (by rw [hn2]; exact h2)
    rw [hn1] at e1
    rw [hn2] at e2
    rw [hfac, norm_mul, norm_mul]
    have f1 : 3 / 4 ≤ ‖o * t - 1‖ * ‖o ^ 2 * t - 1‖ := by
      have p := mul_le_mul e1 e2 (by norm_num) (by positivity)
      have : (3 / 4 : ℝ) ^ 2 ≤ (‖o * t - 1‖ * ‖o ^ 2 * t - 1‖) ^ 2 := by rw [mul_pow]; linarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
    nlinarith [norm_nonneg (t - 1)]
  have hos : (o * s) ^ 3 = w := by rw [mul_pow, ho3, hs, one_mul]
  have hos2 : (o ^ 2 * s) ^ 3 = w := by rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, ho3, hs]; ring
  have a1 : o ^ 2 * (o * s) = s := by linear_combination s * ho3
  have a2 : o * (o ^ 2 * s) = s := by linear_combination s * ho3
  have a3 : o ^ 2 * (o ^ 2 * s) = o * s := by linear_combination (o * s) * ho3
  have a4 : o * (o * s) = o ^ 2 * s := by ring
  rcases le_total ‖s - 1‖ ‖o * s - 1‖ with h12 | h12
  · rcases le_total ‖s - 1‖ ‖o ^ 2 * s - 1‖ with h13 | h13
    · exact ⟨s, hs, key s hs h12 h13⟩
    · refine ⟨o ^ 2 * s, hos2, key _ hos2 ?_ ?_⟩
      · rw [a2]; exact h13
      · rw [a3]; exact h13.trans h12
  · rcases le_total ‖o * s - 1‖ ‖o ^ 2 * s - 1‖ with h23 | h23
    · refine ⟨o * s, hos, key _ hos ?_ ?_⟩
      · rw [a4]; exact h23
      · rw [a1]; exact h12
    · refine ⟨o ^ 2 * s, hos2, key _ hos2 ?_ ?_⟩
      · rw [a2]; exact h23.trans h12
      · rw [a3]; exact h23

lemma root_size (q : ℝ) (hq : 2 ≤ q) (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    (q + b ≠ 0) ∧ ‖(q : ℂ) + a‖ ≤ 2 * q ∧ q / 2 ≤ ‖(q : ℂ) + a‖ ∧ ‖((q : ℂ) + a) / (q + b) - 1‖ ≤ 4 / q := by
  have hqn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have up : ∀ c : ℂ, ‖c‖ = 1 → ‖(q : ℂ) + c‖ ≤ 2 * q := by
    intro c hc
    have := norm_add_le (q : ℂ) c
    rw [hqn, hc] at this; linarith
  have lo : ∀ c : ℂ, ‖c‖ = 1 → q / 2 ≤ ‖(q : ℂ) + c‖ := by
    intro c hc
    have := norm_sub_le_norm_add (q : ℂ) c
    rw [hqn, hc] at this; linarith
  have hne : (q : ℂ) + b ≠ 0 := by
    apply norm_pos_iff.1
    have := lo b hb
    linarith
  refine ⟨hne, up a ha, lo a ha, ?_⟩
  have e : ((q : ℂ) + a) / (q + b) - 1 = (a - b) / (q + b) := by
    field_simp; ring
  rw [e, norm_div]
  have h1 : ‖a - b‖ ≤ 2 := by
    have := norm_sub_le a b; rw [ha, hb] at this; linarith
  have h2 := lo b hb
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [norm_nonneg (a - b)]

lemma half_bound (g K X Y : ℝ) (r : ℕ) (hg : 0 ≤ g) (hK : 2 ^ 19 ≤ K) (hX : 0 < X) (hY : 0 < Y) (q1 : ℝ) (hq1 : 0 < q1)
    (hg3 : g ^ 3 ≤ 4 * q1) (h : K ^ (3 * r + 6) * q1 * X ^ 3 ≤ Y ^ 3) :
    g * (2 ^ 13 * K ^ r * (X / Y)) < 1 / 2 := by
  have hK0 : 0 < K := by linarith [show (0:ℝ) < 2 ^ 19 by norm_num]
  apply lt_of_pow_lt_pow_left₀ 3 (by norm_num)
  have e : (g * (2 ^ 13 * K ^ r * (X / Y))) ^ 3 = g ^ 3 * (2 ^ 39 * K ^ (3 * r) * (X ^ 3 / Y ^ 3)) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    rw [show 3 * r = r * 3 by ring, pow_mul K r 3]
    ring
  rw [e]
  have hk6 : (2 : ℝ) ^ 45 ≤ K ^ 6 := by
    calc (2 : ℝ) ^ 45 ≤ (2 ^ 19) ^ 6 := by norm_num
      _ ≤ K ^ 6 := by gcongr
  have hP : 0 < K ^ (3 * r) * q1 * X ^ 3 := by positivity
  calc g ^ 3 * (2 ^ 39 * K ^ (3 * r) * (X ^ 3 / Y ^ 3)) ≤ (4 * q1) * (2 ^ 39 * K ^ (3 * r) * (X ^ 3 / Y ^ 3)) := by gcongr
    _ = (2 ^ 41 * (K ^ (3 * r) * q1 * X ^ 3)) / Y ^ 3 := by ring
    _ < (1 / 2) ^ 3 := by
      rw [div_lt_iff₀ (by positivity)]
      rw [pow_add] at h
      have : K ^ 6 * (K ^ (3 * r) * q1 * X ^ 3) ≤ Y ^ 3 := by linarith
      have : 2 ^ 45 * (K ^ (3 * r) * q1 * X ^ 3) ≤ K ^ 6 * (K ^ (3 * r) * q1 * X ^ 3) := by gcongr
      nlinarith

lemma delta_small (q0 q1 K : ℝ) (hq0 : 8 ≤ q0) (hq1 : 8 ≤ q1) (hK : 2 ^ 19 ≤ K) (a b g g' t0 t1 : ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ht0 : t0 ^ 3 = ((q0 : ℂ) + a) / (q0 + b)) (ht0' : ‖t0 - 1‖ ≤ 2 * ‖((q0 : ℂ) + a) / (q0 + b) - 1‖)
    (ht1 : ‖t1 - 1‖ ≤ 2 * ‖((q1 : ℂ) + a) / (q1 + b) - 1‖)
    (hgg : g * t0 = g' * t1) (hg3 : g' ^ 3 * ((q0 : ℂ) + b) = (q1 : ℂ) + b) (r : ℕ)
    (hr1 : K ^ (3 * r + 6) * q1 * (q0 ^ 2) ^ 3 ≤ (q0 ^ (r + 1)) ^ 3)
    (hr2 : K ^ (3 * r + 6) * q1 * (q0 ^ (r + 2)) ^ 3 ≤ q1 ^ 3) :
    ‖((q0 : ℂ) + a) * (q0 + b) * (g * Ah r ((q0 : ℂ) + a) (q0 + b) - g' * Bh r ((q0 : ℂ) + a) (q0 + b))‖ < 1 := by
  obtain ⟨hne, u0, l0, w0⟩ := root_size q0 (by linarith) a b ha hb
  obtain ⟨-, u0', l0', -⟩ := root_size q0 (by linarith) b a hb ha
  obtain ⟨hne1, -, -, w1⟩ := root_size q1 (by linarith) a b ha hb
  obtain ⟨-, u1', -, -⟩ := root_size q1 (by linarith) b a hb ha
  have q0p : 0 < q0 := by linarith
  have q1p : 0 < q1 := by linarith
  set x : ℂ := (q0 : ℂ) + a with hx
  set y : ℂ := (q0 : ℂ) + b with hy
  have T0 : ‖t0 - 1‖ ≤ 8 / q0 := by
    have : 8 / q0 = 2 * (4 / q0) := by ring
    rw [this]; linarith
  have T1 : ‖t1 - 1‖ ≤ 8 / q1 := by
    have : 8 / q1 = 2 * (4 / q1) := by ring
    rw [this]; linarith
  have T0' : ‖t0‖ ≤ 2 := by
    have h1 : 8 / q0 ≤ 1 := by rw [div_le_one q0p]; exact hq0
    have : ‖t0‖ ≤ ‖t0 - 1‖ + ‖(1:ℂ)‖ := by simpa using norm_add_le (t0 - 1) 1
    rw [norm_one] at this; linarith
  have T1' : ‖t1‖ ≤ 2 := by
    have h1 : 8 / q1 ≤ 1 := by rw [div_le_one q1p]; exact hq1
    have : ‖t1‖ ≤ ‖t1 - 1‖ + ‖(1:ℂ)‖ := by simpa using norm_add_le (t1 - 1) 1
    rw [norm_one] at this; linarith
  have t0ne : t0 ≠ 0 := by
    rintro rfl
    rw [eq_comm, div_eq_iff hne] at ht0
    simp at ht0
    rw [ht0, norm_zero] at l0
    linarith
  have T0low : 1 / 2 ≤ ‖t0‖ := by
    by_contra! hlt
    have c : ‖t0‖ ^ 3 < (1 / 2) ^ 3 := pow_lt_pow_left₀ hlt (norm_nonneg _) (by norm_num)
    rw [← norm_pow, ht0, norm_div, div_lt_iff₀ (by linarith)] at c
    linarith
  have hgn : ‖g'‖ ^ 3 ≤ 4 * q1 := by
    have : ‖g'‖ ^ 3 * ‖y‖ ≤ 2 * q1 := by rw [← norm_pow, ← norm_mul, hg3]; exact u1'
    have h2 : ‖g'‖ ^ 3 * (q0 / 2) ≤ ‖g'‖ ^ 3 * ‖y‖ := by gcongr
    nlinarith [pow_nonneg (norm_nonneg g') 3]
  -- main identity
  have id : t0 * (g * Ah r x y - g' * Bh r x y) = g' * (t1 * (Ah r x y - t0 * Bh r x y) + t0 * (t1 - 1) * Bh r x y) := by
    linear_combination (Ah r x y) * hgg
  have hF := F_norm r t0 (8 / q0) T0 (by rw [div_le_one q0p]; exact hq0)
  have L1 : ‖Ah r x y - t0 * Bh r x y‖ ≤ 512 * K ^ r / q0 ^ (r + 1) := by
    rw [lin_eq r x y t0 hne ht0, norm_mul, norm_pow]
    calc ‖y‖ ^ r * ‖eval t0 (F r)‖ ≤ (2 * q0) ^ r * (64 * 2304 ^ r * (8 / q0) ^ (2 * r + 1)) := by gcongr
      _ = 512 * 294912 ^ r / q0 ^ (r + 1) := by
        rw [div_pow, mul_pow, pow_succ (8:ℝ) (2 * r), pow_mul, show (294912 : ℝ) = 2 * 2304 * 8 ^ 2 by norm_num, mul_pow, mul_pow]
        rw [show 2 * r + 1 = r + (r + 1) by ring, pow_add q0 r (r+1)]
        field_simp
        ring
      _ ≤ 512 * K ^ r / q0 ^ (r + 1) := by
        gcongr
        linarith [show (294912 : ℝ) ≤ 2 ^ 19 by norm_num]
  have L2 : ‖Bh r x y‖ ≤ 8 * K ^ r * q0 ^ r := by
    calc ‖Bh r x y‖ ≤ 8 * 72 ^ r * (2 * q0) ^ r := Bh_norm r x y _ u0 u0'
      _ = 8 * 144 ^ r * q0 ^ r := by rw [mul_pow, show (144:ℝ) = 72 * 2 by norm_num, mul_pow]; ring
      _ ≤ _ := by
        gcongr
        linarith [show (144 : ℝ) ≤ 2 ^ 19 by norm_num]
  have hKr : 0 < K ^ r := pow_pos (by linarith [show (0:ℝ) < 2 ^ 19 by norm_num]) _
  have L3 : ‖g * Ah r x y - g' * Bh r x y‖ ≤ 2 * (‖g'‖ * (2 * (512 * K ^ r / q0 ^ (r + 1)) + 2 * (8 / q1) * (8 * K ^ r * q0 ^ r))) := by
    have e1 : ‖t0‖ * ‖g * Ah r x y - g' * Bh r x y‖ ≤ ‖g'‖ * (2 * (512 * K ^ r / q0 ^ (r + 1)) + 2 * (8 / q1) * (8 * K ^ r * q0 ^ r)) := by
      rw [← norm_mul, id, norm_mul]
      gcongr
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul]
      gcongr
    nlinarith [norm_nonneg (g * Ah r x y - g' * Bh r x y)]
  rw [norm_mul, norm_mul]
  have S1 := half_bound ‖g'‖ K (q0 ^ 2) (q0 ^ (r + 1)) r (norm_nonneg _) hK (by positivity) (by positivity) q1 q1p hgn hr1
  have S2 := half_bound ‖g'‖ K (q0 ^ (r + 2)) q1 r (norm_nonneg _) hK (by positivity) q1p q1 q1p hgn hr2
  calc ‖x‖ * ‖y‖ * ‖g * Ah r x y - g' * Bh r x y‖
      ≤ (2 * q0) * (2 * q0) * (2 * (‖g'‖ * (2 * (512 * K ^ r / q0 ^ (r + 1)) + 2 * (8 / q1) * (8 * K ^ r * q0 ^ r)))) := by gcongr
    _ = ‖g'‖ * (2 ^ 13 * K ^ r * (q0 ^ 2 / q0 ^ (r + 1))) + (‖g'‖ * (2 ^ 10 * K ^ r * (q0 ^ (r + 2) / q1))) := by
        rw [pow_add q0 r 2]; ring
    _ ≤ ‖g'‖ * (2 ^ 13 * K ^ r * (q0 ^ 2 / q0 ^ (r + 1))) + (‖g'‖ * (2 ^ 13 * K ^ r * (q0 ^ (r + 2) / q1))) := by
        gcongr <;> norm_num
    _ < 1 := by linarith

end OMA.Smooth

namespace OMA.Smooth

open NumberField

lemma prime_in_ideal {R : Type*} [CommRing R] (p : Ideal R) (hp : p.IsPrime) :
    ∀ M : ℕ, M ≠ 0 → (M : R) ∈ p → ∃ r : ℕ, r.Prime ∧ r ∣ M ∧ (r : R) ∈ p := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro h0 hM
    by_cases h1 : M = 1
    · exfalso
      rw [h1, Nat.cast_one] at hM
      exact hp.ne_top ((Ideal.eq_top_iff_one p).2 hM)
    · have hpr := Nat.minFac_prime h1
      obtain ⟨k, hk⟩ := Nat.minFac_dvd M
      have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact h0 hk
      have hlt : k < M := by
        have := hpr.two_le
        have hkpos := Nat.pos_of_ne_zero hk0
        calc k < 2 * k := by omega
          _ ≤ M.minFac * k := Nat.mul_le_mul_right k this
          _ = M := hk.symm
      rw [hk, Nat.cast_mul] at hM
      rcases hp.mem_or_mem hM with h | h
      · exact ⟨_, hpr, Nat.minFac_dvd M, h⟩
      · obtain ⟨r, a, b, c⟩ := ih k hlt hk0 h
        exact ⟨r, a, b.trans ⟨M.minFac, by rw [mul_comm]; exact hk⟩, c⟩

lemma factor_dvd {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (e : ℕ) (he : Odd e) (z : R) (hz : z ^ e = 1) (hz1 : z ≠ 1) (q : ℕ) :
    (q : R) + z ∣ (((q ^ e + 1) / (q + 1) : ℕ) : R) := by
  have hd : q + 1 ∣ q ^ e + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow q 1 he
    simpa using this
  have hM : ((q ^ e + 1) / (q + 1)) * (q + 1) = q ^ e + 1 := Nat.div_mul_cancel hd
  set M := (q ^ e + 1) / (q + 1)
  have hM' : (M : R) * ((q : R) + 1) = (q : R) ^ e + 1 := by exact_mod_cast hM
  have hs : (M : R) = ∑ i ∈ range e, (-(q : R)) ^ i := by
    have g := geom_sum_mul (-(q : R)) e
    rw [he.neg_pow] at g
    have hq : (q : R) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
    apply mul_right_cancel₀ hq
    linear_combination hM' + g
  have hz0 : ∑ i ∈ range e, z ^ i = 0 := by
    have g := geom_sum_mul z e
    rw [hz, sub_self] at g
    exact (mul_eq_zero.1 g).resolve_right (sub_ne_zero.2 hz1)
  have : -(q : R) - z ∣ (M : R) := by
    rw [hs, ← sub_zero (∑ i ∈ range e, (-(q : R)) ^ i), ← hz0, ← sum_sub_distrib]
    exact dvd_sum fun i _ => sub_dvd_pow_sub_pow _ _ i
  have e2 : (q : R) + z = -(-(q : R) - z) := by ring
  rw [e2, neg_dvd]
  exact this

lemma u_ne {R : Type*} [CommRing R] [CharZero R] (e : ℕ) (he : Odd e) (z : R) (hz : z ^ e = 1) (q : ℕ) :
    (q : R) + z ≠ 0 := by
  intro h
  have : z = -(q : R) := by linear_combination h
  rw [this, he.neg_pow] at hz
  have h2 : ((q ^ e + 1 : ℕ) : R) = 0 := by push_cast; linear_combination -hz
  exact Nat.succ_ne_zero _ (Nat.cast_eq_zero.1 h2)

lemma smooth_classes {K : Type*} [Field K] [NumberField K] (P e : ℕ) (he : Odd e) (z : 𝓞 K) (hz : z ^ e = 1) (hz1 : z ≠ 1)
    (Q : Set ℕ) (hQ : Q.Infinite) (hQs : ∀ q ∈ Q, ∀ r : ℕ, r.Prime → r ∣ (q ^ e + 1) / (q + 1) → r ≤ P) :
    ∃ Q' ⊆ Q, Q'.Infinite ∧ ∀ q1 ∈ Q', ∀ q2 ∈ Q', ∃ x y : 𝓞 K, x ≠ 0 ∧ y ≠ 0 ∧ ((q1 : 𝓞 K) + z) * x ^ 3 = ((q2 : 𝓞 K) + z) * y ^ 3 := by
  apply cube_class Q hQ (fun q => (q : 𝓞 K) + z) (fun q _ => u_ne e he z hz q) ((P.factorial : ℕ) : 𝓞 K)
  · exact_mod_cast P.factorial_ne_zero
  · intro q hq p hp hmem
    have hM : (((q ^ e + 1) / (q + 1) : ℕ) : 𝓞 K) ∈ p := p.mem_of_dvd (factor_dvd e he z hz hz1 q) hmem
    have h0 : (q ^ e + 1) / (q + 1) ≠ 0 := by
      have hd : q + 1 ∣ q ^ e + 1 := by
        have := Odd.nat_add_dvd_pow_add_pow q 1 he
        simpa using this
      have := Nat.div_mul_cancel hd
      intro h
      rw [h, zero_mul] at this
      omega
    obtain ⟨r, hr, hrd, hrp⟩ := prime_in_ideal p hp _ h0 hM
    have hle := hQs q hq r hr hrd
    have hdf : r ∣ P.factorial := Nat.dvd_factorial hr.pos hle
    exact p.mem_of_dvd (Nat.cast_dvd_cast hdf) hrp

lemma natInt {K : Type*} [Field K] (n : ℕ) : IsIntegral ℤ (n : K) := by
  have := isIntegral_algebraMap (R := ℤ) (A := K) (x := (n : ℤ))
  simpa using this

lemma cubes_finite (c : ℂ) : {s : ℂ | s ^ 3 = c}.Finite := by
  apply (nthRoots 3 c).toFinset.finite_toSet.subset
  intro s hs
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (mem_nthRoots (by norm_num)).2 hs

lemma contra {K : Type*} [Field K] [NumberField K] (P e : ℕ) (he : Odd e) (z z' : 𝓞 K) (hz : z ^ e = 1) (hz1 : z ≠ 1)
    (hz' : z' ^ e = 1) (hz1' : z' ≠ 1) (hzz : z ≠ z')
    (Q : Set ℕ) (hQ : Q.Infinite) (hQs : ∀ q ∈ Q, ∀ r : ℕ, r.Prime → r ∣ (q ^ e + 1) / (q + 1) → r ≤ P) : False := by
  classical
  obtain ⟨Q1, hQ1, hQ1i, hQ1c⟩ := smooth_classes P e he z hz hz1 Q hQ hQs
  obtain ⟨Q2, hQ2, hQ2i, hQ2c⟩ := smooth_classes P e he z' hz' hz1' Q1 hQ1i (fun q hq => hQs q (hQ1 hq))
  obtain ⟨qs, hqs⟩ := hQ2i.nonempty
  let u : ℕ → K := fun q => (q : K) + (z : K)
  let u' : ℕ → K := fun q => (q : K) + (z' : K)
  have hzK : (z : K) ^ e = 1 := by
    have := congrArg (algebraMap (𝓞 K) K) hz
    simpa using this
  have hzK' : (z' : K) ^ e = 1 := by
    have := congrArg (algebraMap (𝓞 K) K) hz'
    simpa using this
  have hzzK : (z : K) ≠ (z' : K) := fun h => hzz (RingOfIntegers.ext h)
  have une : ∀ q, u q ≠ 0 := fun q => u_ne e he _ hzK q
  have une' : ∀ q, u' q ≠ 0 := fun q => u_ne e he _ hzK' q
  have hγ : ∀ q, ∃ γ : K, q ∈ Q2 → γ ≠ 0 ∧ u q = u qs * γ ^ 3 := by
    intro q
    by_cases hq : q ∈ Q2
    · obtain ⟨x, y, hx, hy, h⟩ := hQ1c q (hQ2 hq) qs (hQ2 hqs)
      have hx' : (x : K) ≠ 0 := by simpa using hx
      have hy' : (y : K) ≠ 0 := by simpa using hy
      refine ⟨(y : K) / x, fun _ => ⟨div_ne_zero hy' hx', ?_⟩⟩
      have h2 : u q * (x : K) ^ 3 = u qs * (y : K) ^ 3 := by
        have := congrArg (algebraMap (𝓞 K) K) h
        simpa [u] using this
      rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 3 hx')]
      exact h2
    · exact ⟨1, fun h => absurd h hq⟩
  have hγ' : ∀ q, ∃ γ : K, q ∈ Q2 → γ ≠ 0 ∧ u' q = u' qs * γ ^ 3 := by
    intro q
    by_cases hq : q ∈ Q2
    · obtain ⟨x, y, hx, hy, h⟩ := hQ2c q hq qs hqs
      have hx' : (x : K) ≠ 0 := by simpa using hx
      have hy' : (y : K) ≠ 0 := by simpa using hy
      refine ⟨(y : K) / x, fun _ => ⟨div_ne_zero hy' hx', ?_⟩⟩
      have h2 : u' q * (x : K) ^ 3 = u' qs * (y : K) ^ 3 := by
        have := congrArg (algebraMap (𝓞 K) K) h
        simpa [u'] using this
      rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 3 hx')]
      exact h2
    · exact ⟨1, fun h => absurd h hq⟩
  choose γ hγ using hγ
  choose γ' hγ' using hγ'
  choose t ht ht' using fun (q : ℕ) (σ : K →+* ℂ) => cube_root_near (((q : ℂ) + σ z) / ((q : ℂ) + σ z'))
  have su : ∀ q (σ : K →+* ℂ), σ (u q) = (q : ℂ) + σ z := fun q σ => by simp [u]
  have su' : ∀ q (σ : K →+* ℂ), σ (u' q) = (q : ℂ) + σ z' := fun q σ => by simp [u']
  have tne : ∀ q σ, t q σ ≠ 0 := by
    intro q σ h
    have h1 := ht q σ
    rw [h, ← su, ← su'] at h1
    have := div_ne_zero ((map_ne_zero σ).2 (une q)) ((map_ne_zero σ).2 (une' q))
    apply this
    rw [← h1]; norm_num
  let w : ℕ → (K →+* ℂ) → ℂ := fun q σ => σ (γ q) / (σ (γ' q) * t q σ)
  have hwfin : (w '' Q2).Finite := by
    apply (Set.Finite.pi' (fun σ : K →+* ℂ => cubes_finite (σ (u' qs) / σ (u qs)))).subset
    rintro _ ⟨q, hq, rfl⟩ σ
    obtain ⟨g0, g1⟩ := hγ q hq
    obtain ⟨g0', g1'⟩ := hγ' q hq
    have e1 := congrArg σ g1
    have e2 := congrArg σ g1'
    rw [map_mul, map_pow] at e1 e2
    have n1 := (map_ne_zero σ).2 g0
    have n2 := (map_ne_zero σ).2 g0'
    have n3 := (map_ne_zero σ).2 (une qs)
    have n4 := (map_ne_zero σ).2 (une' qs)
    simp only [Set.mem_setOf_eq, w]
    rw [div_pow, mul_pow, ht, ← su, ← su', e1, e2]
    field_simp
  obtain ⟨Q3, hQ3, hQ3i, hQ3c⟩ := inf_fiber Q2 hQ2i w hwfin
  -- choose the two points
  set KK : ℝ := 2 ^ 19 with hKK
  obtain ⟨q0, hq0, hq0b⟩ := hQ3i.exists_gt (2 ^ 228)
  obtain ⟨q1, hq1, hq1b⟩ := hQ3i.exists_gt (q0 ^ 30)
  have Q0 : KK ^ 12 ≤ (q0 : ℝ) := by
    have h1 : ((2 ^ 228 : ℕ) : ℝ) ≤ q0 := Nat.cast_le.2 hq0b.le
    have h2 : KK ^ 12 = ((2 ^ 228 : ℕ) : ℝ) := by rw [hKK]; norm_num
    rw [h2]; exact h1
  have hKK1 : 1 ≤ KK := by rw [hKK]; norm_num
  have Q0' : (8 : ℝ) ≤ q0 := by
    have : (8 : ℝ) ≤ KK ^ 12 := by rw [hKK]; norm_num
    linarith
  have Q0pos : (1 : ℝ) < q0 := by linarith
  have Q1 : (q0 : ℝ) ^ 30 ≤ q1 := by exact_mod_cast hq1b.le
  have Q1' : (8 : ℝ) ≤ q1 := by
    have : (q0 : ℝ) ≤ (q0 : ℝ) ^ 30 := le_self_pow₀ Q0pos.le (by norm_num)
    linarith
  obtain ⟨m, hm1, hm2⟩ := exists_nat_pow_near (show (1:ℝ) ≤ q1 by linarith) Q0pos
  have hm : 30 ≤ m := by
    by_contra! hlt
    have : (q0 : ℝ) ^ (m + 1) ≤ (q0 : ℝ) ^ 30 := pow_le_pow_right₀ Q0pos.le (by omega)
    linarith
  obtain ⟨g0ne, g0e⟩ := hγ q0 (hQ3 hq0)
  obtain ⟨g0ne', g0e'⟩ := hγ' q0 (hQ3 hq0)
  obtain ⟨g1ne, g1e⟩ := hγ q1 (hQ3 hq1)
  obtain ⟨g1ne', g1e'⟩ := hγ' q1 (hQ3 hq1)
  set G : K := γ q1 / γ q0 with hG
  set G' : K := γ' q1 / γ' q0 with hG'
  have GE : G ^ 3 * u q0 = u q1 := by
    rw [hG, g0e, g1e, div_pow]; field_simp
  have GE' : G' ^ 3 * u' q0 = u' q1 := by
    rw [hG', g0e', g1e', div_pow]; field_simp
  have hGne : G ≠ 0 := div_ne_zero g1ne g0ne
  have iu : ∀ q, IsIntegral ℤ (u q) := fun q => (natInt q).add (RingOfIntegers.isIntegral_coe z)
  have iu' : ∀ q, IsIntegral ℤ (u' q) := fun q => (natInt q).add (RingOfIntegers.isIntegral_coe z')
  have iG : IsIntegral ℤ (u q0 * G) := by
    apply IsIntegral.of_pow (n := 3) (by norm_num)
    have : (u q0 * G) ^ 3 = u q0 ^ 2 * u q1 := by rw [← GE]; ring
    rw [this]; exact ((iu q0).pow 2).mul (iu q1)
  have iG' : IsIntegral ℤ (u' q0 * G') := by
    apply IsIntegral.of_pow (n := 3) (by norm_num)
    have : (u' q0 * G') ^ 3 = u' q0 ^ 2 * u' q1 := by rw [← GE']; ring
    rw [this]; exact ((iu' q0).pow 2).mul (iu' q1)
  have iA : ∀ r, IsIntegral ℤ (Ah r (u q0) (u' q0)) := fun r =>
    IsIntegral.sum _ fun j _ => (natInt _).mul (((iu q0).pow _).mul ((iu' q0).pow _))
  have iB : ∀ r, IsIntegral ℤ (Bh r (u q0) (u' q0)) := fun r =>
    IsIntegral.sum _ fun j _ => (natInt _).mul (((iu q0).pow _).mul ((iu' q0).pow _))
  have main : ∀ r : ℕ, 4 * m + 18 ≤ 11 * r → 13 * r + 26 ≤ 8 * m →
      G * Ah r (u q0) (u' q0) - G' * Bh r (u q0) (u' q0) = 0 := by
    intro r hra hrb
    by_contra hΔ
    have hi : IsIntegral ℤ (u q0 * u' q0 * (G * Ah r (u q0) (u' q0) - G' * Bh r (u q0) (u' q0))) := by
      have : u q0 * u' q0 * (G * Ah r (u q0) (u' q0) - G' * Bh r (u q0) (u' q0))
          = u' q0 * (u q0 * G) * Ah r (u q0) (u' q0) - u q0 * (u' q0 * G') * Bh r (u q0) (u' q0) := by ring
      rw [this]
      exact (((iu' q0).mul iG).mul (iA r)).sub (((iu q0).mul iG').mul (iB r))
    obtain ⟨σ, hσ⟩ := exists_big _ hi (mul_ne_zero (mul_ne_zero (une q0) (une' q0)) hΔ)
    rw [map_mul, map_mul, map_sub, map_mul, map_mul, map_Ah, map_Bh, su, su'] at hσ
    have hna : ‖σ z‖ = 1 := by
      have : ‖σ z‖ ^ e = 1 := by rw [← norm_pow, ← map_pow, hzK, map_one, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) he.pos.ne').1 this
    have hnb : ‖σ z'‖ = 1 := by
      have : ‖σ z'‖ ^ e = 1 := by rw [← norm_pow, ← map_pow, hzK', map_one, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) he.pos.ne').1 this
    have hw := congrFun (hQ3c q0 hq0 q1 hq1) σ
    simp only [w] at hw
    have a1 := (map_ne_zero σ).2 g0ne
    have a2 := (map_ne_zero σ).2 g0ne'
    have a3 := (map_ne_zero σ).2 g1ne
    have a4 := (map_ne_zero σ).2 g1ne'
    have a5 := tne q0 σ
    have a6 := tne q1 σ
    rw [div_eq_div_iff (mul_ne_zero a2 a5) (mul_ne_zero a4 a6)] at hw
    have hgg : σ G * t q0 σ = σ G' * t q1 σ := by
      rw [hG, hG', map_div₀, map_div₀]
      field_simp
      linear_combination -hw
    have hg3 : (σ G') ^ 3 * ((q0 : ℂ) + σ z') = (q1 : ℂ) + σ z' := by
      rw [← su', ← su', ← map_pow, ← map_mul, GE']
    have hKM : (KK ^ (3 * r + 6)) ^ 4 ≤ (q0 : ℝ) ^ (r + 2) := by
      have : (KK ^ (3 * r + 6)) ^ 4 = (KK ^ 12) ^ (r + 2) := by
        rw [← pow_mul KK (3 * r + 6) 4, ← pow_mul KK 12 (r + 2)]; congr 1; ring
      rw [this]; gcongr
    have hfin := delta_small q0 q1 KK Q0' Q1' le_rfl (σ z) (σ z') (σ G) (σ G') (t q0 σ) (t q1 σ) hna hnb
      (by simpa using ht q0 σ) (by simpa using ht' q0 σ) (by simpa using ht' q1 σ) hgg (by simpa using hg3) r (by
        apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
        calc (KK ^ (3 * r + 6) * (q1 : ℝ) * ((q0 : ℝ) ^ 2) ^ 3) ^ 4
            = (KK ^ (3 * r + 6)) ^ 4 * (q1 : ℝ) ^ 4 * (q0 : ℝ) ^ 24 := by ring
          _ ≤ (q0 : ℝ) ^ (r + 2) * ((q0 : ℝ) ^ (m + 1)) ^ 4 * (q0 : ℝ) ^ 24 := by gcongr
          _ = (q0 : ℝ) ^ (r + 2 + (m + 1) * 4 + 24) := by rw [← pow_mul, ← pow_add, ← pow_add]
          _ ≤ (q0 : ℝ) ^ ((r + 1) * 3 * 4) := pow_le_pow_right₀ Q0pos.le (by omega)
          _ = _ := by rw [pow_mul, pow_mul]) (by
        have key : KK ^ (3 * r + 6) * ((q0 : ℝ) ^ (r + 2)) ^ 3 ≤ (q1 : ℝ) ^ 2 := by
          apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
          calc (KK ^ (3 * r + 6) * ((q0 : ℝ) ^ (r + 2)) ^ 3) ^ 4
              = (KK ^ (3 * r + 6)) ^ 4 * ((q0 : ℝ) ^ (r + 2)) ^ 12 := by ring
            _ ≤ (q0 : ℝ) ^ (r + 2) * ((q0 : ℝ) ^ (r + 2)) ^ 12 := by gcongr
            _ = (q0 : ℝ) ^ (r + 2 + (r + 2) * 12) := by rw [← pow_mul, ← pow_add]
            _ ≤ (q0 : ℝ) ^ (m * 8) := pow_le_pow_right₀ Q0pos.le (by omega)
            _ = ((q0 : ℝ) ^ m) ^ 8 := by rw [pow_mul]
            _ ≤ (q1 : ℝ) ^ 8 := by gcongr
            _ = _ := by rw [← pow_mul]
        calc KK ^ (3 * r + 6) * (q1 : ℝ) * ((q0 : ℝ) ^ (r + 2)) ^ 3
            = (KK ^ (3 * r + 6) * ((q0 : ℝ) ^ (r + 2)) ^ 3) * q1 := by ring
          _ ≤ (q1 : ℝ) ^ 2 * q1 := by gcongr
          _ = _ := by ring)
    simp only [Complex.ofReal_natCast] at hfin
    linarith
  have e1 := main (m / 2) (by omega) (by omega)
  have e2 := main (m / 2 + 1) (by omega) (by omega)
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have hcne : u q0 ≠ u' q0 := by
    intro h; apply hzzK; exact add_left_cancel h
  apply det_ne (m / 2) (σ (u q0)) (σ (u' q0)) ((map_ne_zero σ).2 (une' q0)) (fun h => hcne (σ.injective h))
  rw [← map_Ah, ← map_Bh, ← map_Ah, ← map_Bh, ← map_mul, ← map_mul, ← map_sub, map_eq_zero]
  have : G * (Ah (m / 2) (u q0) (u' q0) * Bh (m / 2 + 1) (u q0) (u' q0) - Ah (m / 2 + 1) (u q0) (u' q0) * Bh (m / 2) (u q0) (u' q0)) = 0 := by
    linear_combination Bh (m / 2 + 1) (u q0) (u' q0) * e1 - Bh (m / 2) (u q0) (u' q0) * e2
  exact (mul_eq_zero.1 this).resolve_left hGne

lemma final_aux {K : Type*} [Field K] [NumberField K] (ζ : K) (P e : ℕ) (he3 : 3 ≤ e) (he : Odd e) (hζ : IsPrimitiveRoot ζ e) :
    ¬ {q : ℕ | ∀ r : ℕ, r.Prime → r ∣ (q ^ e + 1) / (q + 1) → r ≤ P}.Infinite := by
  intro hinf
  have hint : IsIntegral ℤ ζ := hζ.isIntegral (by omega)
  obtain ⟨z, hcoe⟩ : ∃ z : 𝓞 K, algebraMap (𝓞 K) K z = ζ := ⟨⟨ζ, hint⟩, rfl⟩
  have hz : z ^ e = 1 := RingOfIntegers.ext (by
    have : algebraMap (𝓞 K) K (z ^ e) = algebraMap (𝓞 K) K 1 := by rw [map_pow, hcoe, hζ.pow_eq_one, map_one]
    exact this)
  have hzz : z * z ^ (e - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel (by omega), hz]
  have hz1 : z ≠ 1 := by
    intro h
    have : ζ = 1 := by
      have := congrArg (algebraMap (𝓞 K) K) h
      rwa [hcoe, map_one] at this
    exact hζ.ne_one (by omega) this
  have hz2 : z ^ 2 ≠ 1 := by
    intro h
    have : ζ ^ 2 = 1 := by
      have := congrArg (algebraMap (𝓞 K) K) h
      rwa [map_pow, hcoe, map_one] at this
    exact hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by omega) this
  refine contra P e he z (z ^ (e - 1)) hz hz1 ?_ ?_ ?_ _ hinf (fun q hq => hq)
  · rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]
  · intro h
    rw [h, mul_one] at hzz
    exact hz1 hzz
  · intro h
    rw [← h] at hzz
    exact hz2 (by rw [pow_two]; exact hzz)

lemma final (P e : ℕ) (he3 : 3 ≤ e) (he : Odd e) :
    ¬ {q : ℕ | ∀ r : ℕ, r.Prime → r ∣ (q ^ e + 1) / (q + 1) → r ≤ P}.Infinite := by
  haveI : NeZero e := ⟨by omega⟩
  haveI : NeZero ((e : ℕ) : ℚ) := ⟨by exact_mod_cast (by omega : e ≠ 0)⟩
  haveI : IsCyclotomicExtension {e} ℚ (CyclotomicField e ℚ) := CyclotomicField.isCyclotomicExtension e ℚ
  haveI : NumberField (CyclotomicField e ℚ) := IsCyclotomicExtension.numberField {e} ℚ _
  exact final_aux _ P e he3 he (IsCyclotomicExtension.zeta_spec e ℚ (CyclotomicField e ℚ))

end OMA.Smooth

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2.H3
  intro P e
  by_cases h : 3 ≤ e ∧ Odd e
  · have hfin := Set.not_infinite.1 (OMA.Smooth.final P e h.1 h.2)
    obtain ⟨Q, hQ⟩ := hfin.bddAbove
    exact ⟨Q, fun q _ _ _ hq => hQ hq⟩
  · exact ⟨0, fun q h3 ho => absurd ⟨h3, ho⟩ h⟩

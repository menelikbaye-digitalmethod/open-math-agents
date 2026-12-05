import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2
import Mathlib

open Polynomial Finset

namespace OMA.Mord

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

end OMA.Mord

namespace OMA.Mord

noncomputable def S : Subring ℂ := GaussianInt.toComplex.range

lemma S_conj {x : ℂ} (hx : x ∈ S) : (starRingEnd ℂ) x ∈ S := by
  obtain ⟨g, rfl⟩ := hx
  exact ⟨star g, by rw [GaussianInt.toComplex_star]⟩

lemma S_norm {x : ℂ} (hx : x ∈ S) (h0 : x ≠ 0) : 1 ≤ ‖x‖ := by
  obtain ⟨g, rfl⟩ := hx
  have hg : g ≠ 0 := by rintro rfl; simp at h0
  have h1 : 0 < Zsqrtd.norm g := GaussianInt.norm_pos.2 hg
  have h2 : (1 : ℝ) ≤ Complex.normSq (GaussianInt.toComplex g) := by
    rw [← GaussianInt.intCast_real_norm]
    exact_mod_cast h1
  rw [Complex.normSq_eq_norm_sq] at h2
  nlinarith [norm_nonneg (GaussianInt.toComplex g)]

noncomputable def At (r : ℕ) (a : ℂ) : ℂ :=
  ∑ j ∈ range (r + 1), (W j (r - j) : ℂ) * (a ^ j * (starRingEnd ℂ) a ^ (r - j))
noncomputable def Bt (r : ℕ) (a : ℂ) : ℂ :=
  ∑ j ∈ range (r + 1), (W (r - j) j : ℂ) * (a ^ j * (starRingEnd ℂ) a ^ (r - j))

lemma At_mem (r : ℕ) {a : ℂ} (h : a ∈ S) : At r a ∈ S :=
  sum_mem fun _ _ => mul_mem (natCast_mem S _) (mul_mem (pow_mem h _) (pow_mem (S_conj h) _))
lemma Bt_mem (r : ℕ) {a : ℂ} (h : a ∈ S) : Bt r a ∈ S :=
  sum_mem fun _ _ => mul_mem (natCast_mem S _) (mul_mem (pow_mem h _) (pow_mem (S_conj h) _))

lemma hom_aux (a c : ℂ) (hc : c ≠ 0) (j r : ℕ) (hj : j ≤ r) : a ^ j * c ^ (r - j) = c ^ r * (a / c) ^ j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j + m - j = m by omega, div_pow, pow_add]
  field_simp

lemma At_eq (r : ℕ) (a : ℂ) (h : (starRingEnd ℂ) a ≠ 0) :
    At r a = (starRingEnd ℂ) a ^ r * (A r).eval (a / (starRingEnd ℂ) a) := by
  unfold At A
  rw [eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [hom_aux _ _ h j r (by have := mem_range.1 hj; omega)]
  simp only [eval_mul, eval_C, eval_pow, eval_X]; ring

lemma Bt_eq (r : ℕ) (a : ℂ) (h : (starRingEnd ℂ) a ≠ 0) :
    Bt r a = (starRingEnd ℂ) a ^ r * (B r).eval (a / (starRingEnd ℂ) a) := by
  unfold Bt B
  rw [eval_finsetSum, mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [hom_aux _ _ h j r (by have := mem_range.1 hj; omega)]
  simp only [eval_mul, eval_C, eval_pow, eval_X]; ring

lemma det_ne (r : ℕ) (a : ℂ) (h : a ≠ (starRingEnd ℂ) a) :
    At r a * Bt (r + 1) a - At (r + 1) a * Bt r a ≠ 0 := by
  have h0 : (starRingEnd ℂ) a ≠ 0 := by
    intro h1
    have : a = 0 := by simpa using h1
    apply h; rw [this]; simp
  rw [At_eq r a h0, At_eq (r+1) a h0, Bt_eq r a h0, Bt_eq (r+1) a h0]
  have hw : a / (starRingEnd ℂ) a ≠ 1 := by
    intro h1; exact h ((div_eq_one_iff_eq h0).1 h1)
  have hD := Dt_ne r _ hw
  unfold Dt at hD
  rw [eval_sub, eval_mul, eval_mul] at hD
  have e : (starRingEnd ℂ) a ^ r * eval (a / (starRingEnd ℂ) a) (A r) *
      ((starRingEnd ℂ) a ^ (r + 1) * eval (a / (starRingEnd ℂ) a) (B (r + 1))) -
      (starRingEnd ℂ) a ^ (r + 1) * eval (a / (starRingEnd ℂ) a) (A (r + 1)) *
      ((starRingEnd ℂ) a ^ r * eval (a / (starRingEnd ℂ) a) (B r)) =
      ((starRingEnd ℂ) a ^ r * (starRingEnd ℂ) a ^ (r + 1)) * (eval (a / (starRingEnd ℂ) a) (A r) * eval (a / (starRingEnd ℂ) a) (B (r + 1)) -
        eval (a / (starRingEnd ℂ) a) (A (r + 1)) * eval (a / (starRingEnd ℂ) a) (B r)) := by ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0)) hD

lemma Bt_norm (r : ℕ) (a : ℂ) : ‖Bt r a‖ ≤ 8 * 72 ^ r * ‖a‖ ^ r := by
  unfold Bt
  have hb : ∀ j ∈ range (r + 1), ‖(W (r - j) j : ℂ) * (a ^ j * (starRingEnd ℂ) a ^ (r - j))‖ ≤ 8 * 36 ^ r * ‖a‖ ^ r := by
    intro j hj
    have hj' := mem_range.1 hj
    have h1 := W_le (r - j) j
    rw [show (r - j) + j = r by omega] at h1
    have h2 : (W (r - j) j : ℝ) ≤ 8 * 36 ^ r := by exact_mod_cast h1
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add, show j + (r - j) = r by omega,
      Complex.norm_natCast]
    gcongr
  refine (norm_sum_le_of_le _ hb).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  have h : ((r + 1 : ℕ) : ℝ) ≤ 2 ^ r := by exact_mod_cast two_bound r
  calc ((r + 1 : ℕ) : ℝ) * (8 * 36 ^ r * ‖a‖ ^ r) ≤ 2 ^ r * (8 * 36 ^ r * ‖a‖ ^ r) := by gcongr
    _ = _ := by rw [show (72 : ℝ) = 2 * 36 by norm_num, mul_pow]; ring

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

lemma lin_eq (r : ℕ) (z : ℂ) (hz : z ≠ 0) :
    (starRingEnd ℂ) z * At r (z ^ 3) - z * Bt r (z ^ 3)
      = (starRingEnd ℂ) z ^ (3 * r + 1) * (F r).eval (z / (starRingEnd ℂ) z) := by
  have hc : (starRingEnd ℂ) z ≠ 0 := by simpa using hz
  have hc3 : (starRingEnd ℂ) (z ^ 3) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hc
  rw [At_eq r _ hc3, Bt_eq r _ hc3]
  unfold F
  simp only [eval_sub, eval_mul, eval_comp, eval_pow, eval_X, map_pow, div_pow]
  rw [pow_succ ((starRingEnd ℂ) z) (3 * r), pow_mul ((starRingEnd ℂ) z) 3 r]
  generalize eval (z ^ 3 / (starRingEnd ℂ) z ^ 3) (A r) = u
  generalize eval (z ^ 3 / (starRingEnd ℂ) z ^ 3) (B r) = w
  field_simp

lemma delta_small (κ : ℝ) (hκ : 1 ≤ κ) (ρ z0 z1 : ℂ) (hρ : 1 ≤ ‖ρ‖)
    (hz0 : ρ * z0 ≠ 0) (hz1 : ρ * z1 ≠ 0)
    (h0 : ‖ρ * z0‖ ^ 2 * ‖ρ * z0 - (starRingEnd ℂ) (ρ * z0)‖ ≤ κ)
    (h1 : ‖ρ * z1‖ ^ 2 * ‖ρ * z1 - (starRingEnd ℂ) (ρ * z1)‖ ≤ κ)
    (hM : κ ≤ ‖ρ * z0‖ ^ 3) (r : ℕ)
    (hr1 : (2304 * κ ^ 2) ^ (r + 1) * ‖ρ * z1‖ ≤ ‖ρ * z0‖ ^ (3 * r + 2))
    (hr2 : (2304 * κ ^ 2) ^ (r + 1) * ‖ρ * z0‖ ^ (3 * r + 1) ≤ ‖ρ * z1‖ ^ 2) :
    ‖z1 * (starRingEnd ℂ) z0 * At r ((ρ * z0) ^ 3) - (starRingEnd ℂ) z1 * z0 * Bt r ((ρ * z0) ^ 3)‖ < 1 := by
  set a := (ρ * z0) ^ 3 with ha
  set Δ := z1 * (starRingEnd ℂ) z0 * At r a - (starRingEnd ℂ) z1 * z0 * Bt r a with hΔ
  set x := ρ * z0 with hx
  set y := ρ * z1 with hy
  set M := ‖x‖ with hMd
  set N := ‖y‖ with hNd
  have M0 : 0 < M := norm_pos_iff.2 hz0
  have N0 : 0 < N := norm_pos_iff.2 hz1
  have id : ρ * (starRingEnd ℂ) ρ * Δ = y * ((starRingEnd ℂ) x * At r a - x * Bt r a)
      + (y - (starRingEnd ℂ) y) * (x * Bt r a) := by
    rw [hΔ, hx, hy, map_mul, map_mul]; ring
  have hcx : (starRingEnd ℂ) x ≠ 0 := by simpa using hz0
  -- first term
  have hF := F_norm r (x / (starRingEnd ℂ) x) (κ / M ^ 3) (by
    have : x / (starRingEnd ℂ) x - 1 = (x - (starRingEnd ℂ) x) / (starRingEnd ℂ) x := by
      rw [sub_div, div_self hcx]
    rw [this, norm_div, Complex.norm_conj, div_le_div_iff₀ M0 (by positivity)]
    calc _ = M * (M ^ 2 * ‖x - (starRingEnd ℂ) x‖) := by ring
      _ ≤ M * κ := by gcongr
      _ = _ := by ring) (by rw [div_le_one (by positivity)]; exact hM)
  have T1 : ‖y * ((starRingEnd ℂ) x * At r a - x * Bt r a)‖ < 1 / 2 := by
    rw [ha, lin_eq r x hz0, norm_mul y, norm_mul ((starRingEnd ℂ) x ^ (3 * r + 1)), norm_pow, Complex.norm_conj]
    have k1 : N * (M ^ (3 * r + 1) * (64 * 2304 ^ r * (κ / M ^ 3) ^ (2 * r + 1)))
        = (64 * κ * (2304 * κ ^ 2) ^ r * N) / M ^ (3 * r + 2) := by
      rw [div_pow, ← pow_mul, mul_pow, ← pow_mul]
      have : M ^ (3 * (2 * r + 1)) = M ^ (3 * r + 1) * M ^ (3 * r + 2) := by
        rw [← pow_add]; congr 1; ring
      rw [this, pow_succ κ (2 * r)]
      field_simp
    calc N * (M ^ (3 * r + 1) * ‖(F r).eval (x / (starRingEnd ℂ) x)‖)
        ≤ N * (M ^ (3 * r + 1) * (64 * 2304 ^ r * (κ / M ^ 3) ^ (2 * r + 1))) := by gcongr
      _ = (64 * κ * (2304 * κ ^ 2) ^ r * N) / M ^ (3 * r + 2) := k1
      _ < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have hP : 0 < (2304 * κ ^ 2) ^ r * N := by positivity
        have : (2304 * κ ^ 2) ^ (r + 1) * N = 2304 * κ ^ 2 * ((2304 * κ ^ 2) ^ r * N) := by rw [pow_succ]; ring
        rw [this] at hr1
        have k2 : 128 * κ * ((2304 * κ ^ 2) ^ r * N) < 2304 * κ ^ 2 * ((2304 * κ ^ 2) ^ r * N) := by
          apply mul_lt_mul_of_pos_right _ hP
          nlinarith
        linarith
  have T2 : ‖(y - (starRingEnd ℂ) y) * (x * Bt r a)‖ < 1 / 2 := by
    rw [norm_mul, norm_mul]
    have hB := Bt_norm r a
    have haM : ‖a‖ ^ r = M ^ (3 * r) := by rw [ha, norm_pow, ← pow_mul]
    rw [haM] at hB
    have hyb : ‖y - (starRingEnd ℂ) y‖ ≤ κ / N ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc ‖y - (starRingEnd ℂ) y‖ * (M * ‖Bt r a‖) ≤ κ / N ^ 2 * (M * (8 * 72 ^ r * M ^ (3 * r))) := by gcongr
      _ = (8 * κ * 72 ^ r * M ^ (3 * r + 1)) / N ^ 2 := by rw [pow_succ]; ring
      _ < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]
        have h72 : (72 : ℝ) ^ r ≤ (2304 * κ ^ 2) ^ r := by
          apply pow_le_pow_left₀ (by norm_num); nlinarith
        have hP : 0 < (2304 * κ ^ 2) ^ r * M ^ (3 * r + 1) := by positivity
        have e2 : (2304 * κ ^ 2) ^ (r + 1) * M ^ (3 * r + 1) = 2304 * κ ^ 2 * ((2304 * κ ^ 2) ^ r * M ^ (3 * r + 1)) := by rw [pow_succ]; ring
        rw [e2] at hr2
        have k2 : 16 * κ * ((2304 * κ ^ 2) ^ r * M ^ (3 * r + 1)) < 2304 * κ ^ 2 * ((2304 * κ ^ 2) ^ r * M ^ (3 * r + 1)) := by
          apply mul_lt_mul_of_pos_right _ hP
          nlinarith
        have k3 : 16 * κ * (72 ^ r * M ^ (3 * r + 1)) ≤ 16 * κ * ((2304 * κ ^ 2) ^ r * M ^ (3 * r + 1)) := by gcongr
        linarith
  have hlt : ‖ρ * (starRingEnd ℂ) ρ * Δ‖ < 1 := by
    rw [id]
    exact (norm_add_le _ _).trans_lt (by linarith)
  rw [norm_mul, norm_mul, Complex.norm_conj] at hlt
  have : 1 ≤ ‖ρ‖ * ‖ρ‖ := by nlinarith
  nlinarith [norm_nonneg Δ]

lemma gap (κ : ℝ) (hκ : 1 ≤ κ) (ρ z0 z1 : ℂ) (hρ : 1 ≤ ‖ρ‖) (hρS : ρ ^ 3 ∈ S)
    (hS0 : z0 ∈ S) (hS1 : z1 ∈ S)
    (h0 : ‖ρ * z0‖ ^ 2 * ‖ρ * z0 - (starRingEnd ℂ) (ρ * z0)‖ ≤ κ)
    (h1 : ‖ρ * z1‖ ^ 2 * ‖ρ * z1 - (starRingEnd ℂ) (ρ * z1)‖ ≤ κ)
    (hne : (ρ * z0) ^ 3 ≠ (starRingEnd ℂ) ((ρ * z0) ^ 3))
    (hM : (2304 * κ ^ 2) ^ 4 ≤ ‖ρ * z0‖) : ‖ρ * z1‖ < ‖ρ * z0‖ ^ 16 := by
  by_contra! hN
  set M := ‖ρ * z0‖ with hMd
  set N := ‖ρ * z1‖ with hNd
  set K := 2304 * κ ^ 2 with hK
  have hK1 : 2304 ≤ K := by rw [hK]; nlinarith
  have hKκ : κ ≤ K := by rw [hK]; nlinarith
  have hM1 : 1 < M := by
    have : (1 : ℝ) < K ^ 4 := one_lt_pow₀ (by linarith) (by norm_num)
    linarith
  have hN1 : 1 ≤ N := (one_le_pow₀ hM1.le).trans hN
  have hz0 : ρ * z0 ≠ 0 := norm_pos_iff.1 (by linarith)
  have hz1 : ρ * z1 ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨e, he1, he2⟩ := exists_nat_pow_near hN1 hM1
  have he : 16 ≤ e := by
    by_contra! hlt
    have : M ^ (e + 1) ≤ M ^ 16 := pow_le_pow_right₀ hM1.le (by omega)
    linarith
  have hMκ : κ ≤ M ^ 3 := by
    have a1 : K ≤ K ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    have a2 : M ≤ M ^ 3 := le_self_pow₀ hM1.le (by norm_num)
    linarith
  have main : ∀ r : ℕ, 4 * e ≤ 11 * r + 3 → 13 * r + 5 ≤ 8 * e →
      z1 * (starRingEnd ℂ) z0 * At r ((ρ * z0) ^ 3) - (starRingEnd ℂ) z1 * z0 * Bt r ((ρ * z0) ^ 3) = 0 := by
    intro r hra hrb
    by_contra hΔ
    have hKM : (K ^ (r + 1)) ^ 4 ≤ M ^ (r + 1) := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hM _
    have hsm := delta_small κ hκ ρ z0 z1 hρ hz0 hz1 h0 h1 hMκ r (by
      apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
      calc (K ^ (r + 1) * N) ^ 4 = (K ^ (r + 1)) ^ 4 * N ^ 4 := by ring
        _ ≤ M ^ (r + 1) * (M ^ (e + 1)) ^ 4 := by gcongr
        _ = M ^ (r + 1 + (e + 1) * 4) := by rw [← pow_mul, ← pow_add]
        _ ≤ M ^ ((3 * r + 2) * 4) := pow_le_pow_right₀ hM1.le (by omega)
        _ = _ := by rw [pow_mul]) (by
      apply le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
      calc (K ^ (r + 1) * M ^ (3 * r + 1)) ^ 4 = (K ^ (r + 1)) ^ 4 * (M ^ (3 * r + 1)) ^ 4 := by ring
        _ ≤ M ^ (r + 1) * (M ^ (3 * r + 1)) ^ 4 := by gcongr
        _ = M ^ (r + 1 + (3 * r + 1) * 4) := by rw [← pow_mul, ← pow_add]
        _ ≤ M ^ (e * 8) := pow_le_pow_right₀ hM1.le (by omega)
        _ = (M ^ e) ^ 8 := by rw [pow_mul]
        _ ≤ N ^ 8 := by gcongr
        _ = _ := by rw [← pow_mul])
    have hmem : z1 * (starRingEnd ℂ) z0 * At r ((ρ * z0) ^ 3) - (starRingEnd ℂ) z1 * z0 * Bt r ((ρ * z0) ^ 3) ∈ S := by
      have haS : (ρ * z0) ^ 3 ∈ S := by rw [mul_pow]; exact mul_mem hρS (pow_mem hS0 3)
      exact sub_mem (mul_mem (mul_mem hS1 (S_conj hS0)) (At_mem r haS))
        (mul_mem (mul_mem (S_conj hS1) hS0) (Bt_mem r haS))
    linarith [S_norm hmem hΔ]
  have e1 := main (e / 2) (by omega) (by omega)
  have e2 := main (e / 2 + 1) (by omega) (by omega)
  have hd := det_ne (e / 2) _ hne
  have hzz : z1 * (starRingEnd ℂ) z0 ≠ 0 := by
    apply mul_ne_zero (right_ne_zero_of_mul hz1)
    simpa using right_ne_zero_of_mul hz0
  apply hd
  have : z1 * (starRingEnd ℂ) z0 * (At (e/2) ((ρ * z0) ^ 3) * Bt (e/2 + 1) ((ρ * z0) ^ 3) - At (e/2 + 1) ((ρ * z0) ^ 3) * Bt (e/2) ((ρ * z0) ^ 3)) = 0 := by
    linear_combination Bt (e/2 + 1) ((ρ * z0) ^ 3) * e1 - Bt (e/2) ((ρ * z0) ^ 3) * e2
  exact (mul_eq_zero.1 this).resolve_left hzz

lemma bounded_dir (κ : ℝ) (hκ : 1 ≤ κ) (ρ : ℂ) (hρ : 1 ≤ ‖ρ‖) (hρS : ρ ^ 3 ∈ S) :
    ∃ R : ℝ, ∀ z ∈ S, ‖ρ * z‖ ^ 2 * ‖ρ * z - (starRingEnd ℂ) (ρ * z)‖ ≤ κ →
      (ρ * z) ^ 3 ≠ (starRingEnd ℂ) ((ρ * z) ^ 3) → ‖z‖ ≤ R := by
  have hzρ : ∀ z : ℂ, ‖z‖ ≤ ‖ρ * z‖ := by
    intro z; rw [norm_mul]; nlinarith [norm_nonneg z]
  by_cases hex : ∃ z0 ∈ S, ‖ρ * z0‖ ^ 2 * ‖ρ * z0 - (starRingEnd ℂ) (ρ * z0)‖ ≤ κ ∧
      (ρ * z0) ^ 3 ≠ (starRingEnd ℂ) ((ρ * z0) ^ 3) ∧ (2304 * κ ^ 2) ^ 4 ≤ ‖ρ * z0‖
  · obtain ⟨z0, hS0, h0, hne, hM⟩ := hex
    refine ⟨‖ρ * z0‖ ^ 16, fun z hz hzk _ => ?_⟩
    exact (hzρ z).trans (gap κ hκ ρ z0 z hρ hρS hS0 hz h0 hzk hne hM).le
  · refine ⟨(2304 * κ ^ 2) ^ 4, fun z hz hzk hne => ?_⟩
    by_contra! hlt
    exact hex ⟨z, hz, hzk, hne, hlt.le.trans (hzρ z)⟩

end OMA.Mord

namespace OMA.Mord

lemma im3 (x : ℂ) : (x ^ 3).im = x.im * (3 * x.re ^ 2 - x.im ^ 2) := by
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_im, Complex.mul_re]; ring

lemma nsq (x : ℂ) : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma conj_diff (x : ℂ) : ‖x - (starRingEnd ℂ) x‖ = 2 * |x.im| := by
  rw [Complex.sub_conj]
  simp

/-- the other two linear forms, as explicit real numbers -/
lemma small_dir (x : ℂ) (s : ℝ) (hs : s ^ 2 = 3)
    (h1 : |x.im| ≤ |(x.im + s * x.re) / 2|) (h2 : |x.im| ≤ |(s * x.re - x.im) / 2|) :
    ‖x‖ ^ 2 * ‖x - (starRingEnd ℂ) x‖ ≤ 2 * |(x ^ 3).im| := by
  rw [conj_diff, nsq, im3, abs_mul]
  set a := x.re
  set b := x.im
  have h1' := sq_le_sq.2 h1
  have h2' := sq_le_sq.2 h2
  -- key: a^2 + b^2 ≤ |3 a^2 - b^2|
  have key : a ^ 2 + b ^ 2 ≤ |3 * a ^ 2 - b ^ 2| := by
    have e : 3 * a ^ 2 = (s * a) ^ 2 := by rw [mul_pow, hs]
    have hab : b ^ 2 ≤ a ^ 2 := by
      -- |b| ≤ (s|a| - |b|)/2 so 3|b| ≤ s|a|
      rcases le_total 0 (s * a * b) with h | h
      · nlinarith [sq_nonneg (s * a - 3 * b), sq_nonneg (s * a + b), sq_nonneg (s * a - b)]
      · nlinarith [sq_nonneg (s * a + 3 * b), sq_nonneg (s * a - b), sq_nonneg (s * a + b)]
    rw [abs_of_nonneg (by nlinarith [sq_nonneg a])]
    linarith
  nlinarith [abs_nonneg b]

noncomputable def om : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

lemma om_norm : ‖om‖ = 1 := by
  have h : ‖om‖ ^ 2 = 1 := by
    rw [nsq]; simp only [om]
    have := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    nlinarith
  nlinarith [norm_nonneg om]

lemma om_cube : om ^ 3 = -1 := by
  have := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  apply Complex.ext
  · simp only [om, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.one_re]
    nlinarith
  · simp only [om, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.neg_im, Complex.one_im]
    linear_combination (-(Real.sqrt 3) / 8) * this

lemma om_im (x : ℂ) : (om * x).im = (x.im + Real.sqrt 3 * x.re) / 2 := by
  simp only [om, Complex.mul_im]; ring
lemma om_re (x : ℂ) : (om * x).re = (x.re - Real.sqrt 3 * x.im) / 2 := by
  simp only [om, Complex.mul_re]; ring

lemma three_dir (x : ℂ) : ∃ i : Fin 3, ‖om ^ (i : ℕ) * x‖ ^ 2 * ‖om ^ (i : ℕ) * x - (starRingEnd ℂ) (om ^ (i : ℕ) * x)‖
    ≤ 2 * |(x ^ 3).im| := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  set s := Real.sqrt 3 with hsd
  set l1 := x.im with hl1
  set l2 := (x.im + s * x.re) / 2 with hl2
  set l3 := (s * x.re - x.im) / 2 with hl3
  have c1 : |(x ^ 3).im| = |((om * x) ^ 3).im| := by rw [mul_pow, om_cube]; simp
  have c2 : |(x ^ 3).im| = |((om ^ 2 * x) ^ 3).im| := by
    rw [mul_pow, ← pow_mul, mul_comm 2 3, pow_mul, om_cube]; simp
  have i2 : (om * x).im = l2 := om_im x
  have j2 : (om * x).re = (x.re - s * x.im) / 2 := om_re x
  have e3 : om ^ 2 * x = om * (om * x) := by ring
  have i3 : (om ^ 2 * x).im = l3 := by
    rw [e3, om_im, i2, j2, hl3, hl2]
    linear_combination (-(x.im) / 4) * hs
  have j3 : (om ^ 2 * x).re = (-(x.re) - s * x.im) / 2 := by
    rw [e3, om_re, i2, j2, hl2]
    linear_combination (-(x.re) / 4) * hs
  have a2 : ((om * x).im + s * (om * x).re) / 2 = l3 := by
    rw [i2, j2, hl3, hl2]; linear_combination (-(x.im) / 4) * hs
  have b2 : (s * (om * x).re - (om * x).im) / 2 = -l1 := by
    rw [i2, j2, hl1, hl2]; linear_combination (-(x.im) / 4) * hs
  have a3 : ((om ^ 2 * x).im + s * (om ^ 2 * x).re) / 2 = -l1 := by
    rw [i3, j3, hl3, hl1]; linear_combination (-(x.im) / 4) * hs
  have b3 : (s * (om ^ 2 * x).re - (om ^ 2 * x).im) / 2 = -l2 := by
    rw [i3, j3, hl3, hl2]; linear_combination (-(x.im) / 4) * hs
  rcases le_total |l1| |l2| with h12 | h12
  · rcases le_total |l1| |l3| with h13 | h13
    · refine ⟨0, ?_⟩
      simpa using small_dir x s hs h12 h13
    · refine ⟨2, ?_⟩
      rw [c2, show ((2 : Fin 3) : ℕ) = 2 from rfl]
      apply small_dir _ s hs
      · rw [a3, i3, abs_neg]; exact h13
      · rw [b3, i3, abs_neg]; exact h13.trans h12
  · rcases le_total |l2| |l3| with h23 | h23
    · refine ⟨1, ?_⟩
      rw [c1]
      simp only [Fin.val_one, pow_one]
      apply small_dir _ s hs
      · rw [a2, i2]; exact h23
      · rw [b2, i2, abs_neg]; exact h12
    · refine ⟨2, ?_⟩
      rw [c2, show ((2 : Fin 3) : ℕ) = 2 from rfl]
      apply small_dir _ s hs
      · rw [a3, i3, abs_neg]; exact h23.trans h12
      · rw [b3, i3, abs_neg]; exact h23

lemma thue (δ : GaussianInt) (d : ℕ) (hd : 0 < d) :
    ∃ R : ℝ, ∀ z : GaussianInt, (((δ * z ^ 3 : GaussianInt) : ℂ)).im = d → ‖(z : ℂ)‖ ≤ R := by
  by_cases hδ : δ = 0
  · refine ⟨0, fun z hz => ?_⟩
    rw [hδ, zero_mul] at hz
    have h0 : (d : ℝ) = 0 := by rw [← hz]; simp
    have h1 : d = 0 := by exact_mod_cast h0
    omega
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (δ : ℂ) (n := 3) (by norm_num)
  have hδ0 : (δ : ℂ) ≠ 0 := by simpa using hδ
  have hδS : (δ : ℂ) ∈ S := ⟨δ, rfl⟩
  have hρ1 : 1 ≤ ‖ρ‖ := by
    have : 1 ≤ ‖ρ‖ ^ 3 := by rw [← norm_pow, hρ]; exact S_norm hδS hδ0
    by_contra! h
    have := pow_lt_one₀ (norm_nonneg ρ) h (n := 3) (by norm_num)
    linarith
  have hκ : (1 : ℝ) ≤ 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hdir : ∀ i : Fin 3, ∃ R : ℝ, ∀ z ∈ S, ‖om ^ (i : ℕ) * ρ * z‖ ^ 2 * ‖om ^ (i : ℕ) * ρ * z - (starRingEnd ℂ) (om ^ (i : ℕ) * ρ * z)‖ ≤ 2 * d →
      (om ^ (i : ℕ) * ρ * z) ^ 3 ≠ (starRingEnd ℂ) ((om ^ (i : ℕ) * ρ * z) ^ 3) → ‖z‖ ≤ R := by
    intro i
    apply bounded_dir (2 * d) hκ
    · rw [norm_mul, norm_pow, om_norm, one_pow, one_mul]; exact hρ1
    · rw [mul_pow, ← pow_mul, mul_comm (i : ℕ) 3, pow_mul, om_cube, hρ]
      exact mul_mem (pow_mem (neg_mem (one_mem S)) _) hδS
  choose R hR using hdir
  refine ⟨|R 0| + |R 1| + |R 2|, fun z hz => ?_⟩
  have hx3 : (ρ * (z : ℂ)) ^ 3 = ((δ * z ^ 3 : GaussianInt) : ℂ) := by
    rw [mul_pow, hρ]; simp
  obtain ⟨i, hi⟩ := three_dir (ρ * (z : ℂ))
  rw [hx3, hz, abs_of_nonneg (Nat.cast_nonneg d), ← mul_assoc] at hi
  have hne : (om ^ (i : ℕ) * ρ * (z : ℂ)) ^ 3 ≠ (starRingEnd ℂ) ((om ^ (i : ℕ) * ρ * (z : ℂ)) ^ 3) := by
    intro h
    have h2 := (Complex.conj_eq_iff_im.1 h.symm)
    rw [mul_assoc, mul_pow, hx3, ← pow_mul, mul_comm (i : ℕ) 3, pow_mul, om_cube] at h2
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    rcases neg_one_pow_eq_or ℂ (i : ℕ) with h3 | h3
    · rw [h3, one_mul, hz] at h2; exact hd0 h2
    · rw [h3, neg_one_mul, Complex.neg_im, hz] at h2; exact hd0 (by linarith)
  have hb := hR i z ⟨z, rfl⟩ hi hne
  have a0 := abs_nonneg (R 0)
  have a1 := abs_nonneg (R 1)
  have a2 := abs_nonneg (R 2)
  have b := le_abs_self (R i)
  have : |R i| ≤ |R 0| + |R 1| + |R 2| := by
    fin_cases i <;> simp <;> linarith
  linarith

/-! Gaussian integer arithmetic -/

lemma cube_split : ∀ n : ℕ, ∀ α : GaussianInt, α ≠ 0 → (Zsqrtd.norm α).natAbs ≤ n →
    ∃ δ z : GaussianInt, α = δ * z ^ 3 ∧ ∀ π : GaussianInt, Prime π → ¬ π ^ 3 ∣ δ := by
  intro n
  induction n with
  | zero =>
    intro α h0 hn
    exfalso
    have := GaussianInt.norm_pos.2 h0
    omega
  | succ n ih =>
    intro α h0 hn
    by_cases h : ∃ π : GaussianInt, Prime π ∧ π ^ 3 ∣ α
    · obtain ⟨π, hπ, β, hβ⟩ := h
      have hβ0 : β ≠ 0 := by rintro rfl; simp at hβ; exact h0 hβ
      have hnorm : Zsqrtd.norm α = Zsqrtd.norm π ^ 3 * Zsqrtd.norm β := by
        rw [hβ, Zsqrtd.norm_mul]
        simp [pow_succ, Zsqrtd.norm_mul]
      have p1 : 0 < Zsqrtd.norm π := GaussianInt.norm_pos.2 hπ.ne_zero
      have p2 : 0 < Zsqrtd.norm β := GaussianInt.norm_pos.2 hβ0
      have p3 : Zsqrtd.norm π ≠ 1 := by
        intro h1
        apply hπ.not_unit
        rw [← Zsqrtd.norm_eq_one_iff]
        omega
      have p4 : 2 ≤ Zsqrtd.norm π := by omega
      have p5 : Zsqrtd.norm β < Zsqrtd.norm α := by
        rw [hnorm]
        have : 2 ^ 3 ≤ Zsqrtd.norm π ^ 3 := pow_le_pow_left₀ (by norm_num) p4 3
        nlinarith
      obtain ⟨δ, z, hz, hc⟩ := ih β hβ0 (by omega)
      exact ⟨δ, π * z, by rw [hβ, hz]; ring, hc⟩
    · exact ⟨α, 1, by simp, fun π hπ hd => h ⟨π, hπ, hd⟩⟩

lemma dvd_sq_of (δ β : GaussianInt) (hβ : β ≠ 0) (hδ : δ ≠ 0)
    (h1 : ∀ π : GaussianInt, Prime π → ¬ π ^ 3 ∣ δ) (h2 : ∀ π : GaussianInt, Prime π → π ∣ δ → π ∣ β) :
    δ ∣ β ^ 2 := by
  classical
  letI : StrongNormalizationMonoid GaussianInt := UniqueFactorizationMonoid.strongNormalizationMonoid
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hδ (pow_ne_zero 2 hβ)]
  rw [Multiset.le_iff_count]
  intro π
  by_cases hm : π ∈ UniqueFactorizationMonoid.normalizedFactors δ
  · have hp := UniqueFactorizationMonoid.prime_of_normalized_factor π hm
    have hd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hm
    have hnorm := UniqueFactorizationMonoid.normalize_normalized_factor π hm
    have hb : π ∈ UniqueFactorizationMonoid.normalizedFactors β := by
      obtain ⟨q, hq, ha⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hβ hp.irreducible (h2 π hp hd)
      have : π = q := by
        rw [← hnorm, ← UniqueFactorizationMonoid.normalize_normalized_factor q hq]
        exact normalize_eq_normalize ha.dvd ha.symm.dvd
      rw [this]; exact hq
    have hb1 : 1 ≤ Multiset.count π (UniqueFactorizationMonoid.normalizedFactors β) := Multiset.one_le_count_iff_mem.2 hb
    rw [UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul]
    have hc : Multiset.count π (UniqueFactorizationMonoid.normalizedFactors δ) < 3 := by
      by_contra! hge
      apply h1 π hp
      have hrep := Multiset.le_count_iff_replicate_le.1 hge
      rw [← Multiset.prod_replicate]
      exact (Multiset.prod_dvd_prod_of_le hrep).trans (UniqueFactorizationMonoid.prod_normalizedFactors hδ).dvd
    omega
  · rw [Multiset.count_eq_zero_of_notMem hm]; exact Nat.zero_le _

lemma descent (d X Y : ℕ) (hd : 0 < d) (h : Y ^ 2 + d ^ 2 = X ^ 3) :
    ∃ δ z : GaussianInt, (⟨(Y : ℤ), (d : ℤ)⟩ : GaussianInt) = δ * z ^ 3 ∧ δ ∣ ((2 * d : ℤ) : GaussianInt) ^ 2 := by
  set α : GaussianInt := ⟨(Y : ℤ), (d : ℤ)⟩ with hα
  have hα0 : α ≠ 0 := by
    intro h0
    have : α.im = 0 := by rw [h0]; rfl
    simp [hα] at this
    omega
  obtain ⟨δ, z, hz, hc⟩ := cube_split _ α hα0 le_rfl
  refine ⟨δ, z, hz, ?_⟩
  have hδ0 : δ ≠ 0 := by rintro rfl; simp at hz; exact hα0 hz
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz; exact hα0 hz
  have hβ : ((2 * d : ℤ) : GaussianInt) ≠ 0 := by
    have : (2 * d : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  apply dvd_sq_of δ _ hβ hδ0 hc
  intro π hπ hπδ
  -- norm δ is a cube
  have hnα : Zsqrtd.norm α = (X : ℤ) ^ 3 := by
    rw [Zsqrtd.norm_def, hα]
    have : (Y : ℤ) ^ 2 + (d : ℤ) ^ 2 = (X : ℤ) ^ 3 := by exact_mod_cast h
    simp only
    linear_combination this
  have hn2 : Zsqrtd.norm α = Zsqrtd.norm δ * Zsqrtd.norm z ^ 3 := by
    rw [hz, Zsqrtd.norm_mul]
    simp [pow_succ, Zsqrtd.norm_mul]
  have hzn : 0 < Zsqrtd.norm z := GaussianInt.norm_pos.2 hz0
  have hdvd : Zsqrtd.norm z ∣ (X : ℤ) := by
    rw [← Int.pow_dvd_pow_iff (n := 3) (by norm_num), ← hnα, hn2]
    exact dvd_mul_left _ _
  obtain ⟨x, hx⟩ := hdvd
  have hδx : Zsqrtd.norm δ = x ^ 3 := by
    have : Zsqrtd.norm δ * Zsqrtd.norm z ^ 3 = x ^ 3 * Zsqrtd.norm z ^ 3 := by
      rw [← hn2, hnα, hx]; ring
    exact mul_right_cancel₀ (pow_ne_zero 3 hzn.ne') this
  have hmul : δ * star δ = ((x : ℤ) : GaussianInt) ^ 3 := by
    rw [← Zsqrtd.norm_eq_mul_conj, hδx]; push_cast; rfl
  have hπx : π ∣ ((x : ℤ) : GaussianInt) := by
    apply hπ.dvd_of_dvd_pow (n := 3)
    rw [← hmul]; exact hπδ.mul_right _
  have hstar : π ∣ star δ := by
    by_contra hns
    apply hc π hπ
    apply hπ.pow_dvd_of_dvd_mul_right 3 hns
    rw [hmul]; exact pow_dvd_pow_of_dvd hπx 3
  have d1 : π ∣ α := by rw [hz]; exact hπδ.mul_right _
  have d2 : π ∣ star α := by rw [hz, star_mul]; exact hstar.mul_left _
  have d3 : π ∣ (α - star α) * ⟨0, -1⟩ := (dvd_sub d1 d2).mul_right _
  have e : (α - star α) * ⟨0, -1⟩ = ((2 * d : ℤ) : GaussianInt) := by
    rw [hα]
    apply Zsqrtd.ext
    · simp; ring
    · simp
  rwa [e] at d3

lemma coord_bound (δ β : GaussianInt) (hβ : β ≠ 0) (h : δ ∣ β) :
    δ.re ∈ Finset.Icc (-(Zsqrtd.norm β)) (Zsqrtd.norm β) ∧ δ.im ∈ Finset.Icc (-(Zsqrtd.norm β)) (Zsqrtd.norm β) := by
  obtain ⟨γ, rfl⟩ := h
  have hγ : γ ≠ 0 := right_ne_zero_of_mul hβ
  have p1 : 0 < Zsqrtd.norm γ := GaussianInt.norm_pos.2 hγ
  have p2 : 0 ≤ Zsqrtd.norm δ := GaussianInt.norm_nonneg δ
  have hle : Zsqrtd.norm δ ≤ Zsqrtd.norm (δ * γ) := by
    rw [Zsqrtd.norm_mul]; nlinarith
  have hd : Zsqrtd.norm δ = δ.re * δ.re + δ.im * δ.im := by rw [Zsqrtd.norm_def]; ring
  simp only [Finset.mem_Icc]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg δ.re, sq_nonneg δ.im, sq_nonneg (δ.re - 1), sq_nonneg (δ.im - 1), sq_nonneg (δ.re + 1), sq_nonneg (δ.im + 1), mul_self_nonneg δ.re, mul_self_nonneg δ.im, Int.le_self_sq δ.re, Int.le_self_sq δ.im, Int.le_self_sq (-δ.re), Int.le_self_sq (-δ.im)]

lemma exists_height (d : ℕ) (hd : 0 < d) : ∃ H : ℕ, ∀ X Y : ℕ, Y ^ 2 + d ^ 2 = X ^ 3 → Y ≤ H := by
  choose R hR using fun δ : GaussianInt => thue δ d hd
  set β : GaussianInt := ((2 * d : ℤ) : GaussianInt) ^ 2 with hβd
  have hβ : β ≠ 0 := by
    have : (2 * d : ℤ) ≠ 0 := by omega
    apply pow_ne_zero
    exact_mod_cast this
  set I := Finset.Icc (-(Zsqrtd.norm β)) (Zsqrtd.norm β) with hI
  let g : ℤ × ℤ → ℝ := fun c => ‖((⟨c.1, c.2⟩ : GaussianInt) : ℂ)‖ * |R ⟨c.1, c.2⟩| ^ 3
  have hg : ∀ c, 0 ≤ g c := fun c => by positivity
  obtain ⟨H, hH⟩ := exists_nat_ge (∑ c ∈ I ×ˢ I, g c)
  refine ⟨H, fun X Y hXY => ?_⟩
  obtain ⟨δ, z, hα, hδ⟩ := descent d X Y hd hXY
  have hc := coord_bound δ β hβ hδ
  have hz := hR δ z (by rw [← hα]; simp)
  have hmem : (δ.re, δ.im) ∈ I ×ˢ I := Finset.mem_product.2 hc
  have h1 : g (δ.re, δ.im) ≤ ∑ c ∈ I ×ˢ I, g c := Finset.single_le_sum (fun c _ => hg c) hmem
  have h2 : (Y : ℝ) ≤ ‖(δ : ℂ)‖ * ‖(z : ℂ)‖ ^ 3 := by
    have e : ((δ * z ^ 3 : GaussianInt) : ℂ).re = Y := by rw [← hα]; simp
    rw [← e, ← norm_pow, ← norm_mul]
    have e2 : (δ : ℂ) * (z : ℂ) ^ 3 = ((δ * z ^ 3 : GaussianInt) : ℂ) := by simp
    rw [e2]
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have h3 : ‖(δ : ℂ)‖ * ‖(z : ℂ)‖ ^ 3 ≤ g (δ.re, δ.im) := by
    have : ‖(z : ℂ)‖ ≤ |R δ| := hz.trans (le_abs_self _)
    show _ ≤ ‖(δ : ℂ)‖ * |R δ| ^ 3
    gcongr
  have : (Y : ℝ) ≤ H := by linarith
  exact_mod_cast this

end OMA.Mord

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H1_R2.H2
  have h : ∀ d : ℕ, ∃ H : ℕ, d = 0 ∨ ∀ X Y : ℕ, Y ^ 2 + d ^ 2 = X ^ 3 → Y ≤ H := by
    intro d
    by_cases hd : 0 < d
    · obtain ⟨H, hH⟩ := OMA.Mord.exists_height d hd
      exact ⟨H, Or.inr hH⟩
    · exact ⟨0, Or.inl (by omega)⟩
  choose height hheight using h
  exact ⟨height, fun d hd => (hheight d).resolve_left hd.ne'⟩

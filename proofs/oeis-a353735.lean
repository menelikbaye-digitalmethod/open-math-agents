import OMAStatements.S_oeis_a353735
import Mathlib

/-!
Proof of both ratio limits of A353735 (Schott, Conjectures 1 and 2).
Intermediate lemma `closed`: 1024*a(n+1) = Sum_i cN(i)*(i-10)^(n+1) - Sum_i cM(i)*(i-10)^n,
obtained by writing the indicator of the digit condition as a product over the ten digits of
sums of multiplicative weights (parity characters), summing over the n-digit numbers digit by
digit, and collecting the result in a polynomial product. Then a(2k+2)/81^k -> 1440/1024 and
a(2k+1)/100^k -> 18/1024, which give the ratio limits.
-/

namespace OMA.P353735
open Finset Polynomial

lemma sum_step (F : List ℕ → ℤ) (n : ℕ) :
    ∑ m ∈ Ico (10 ^ (n + 1)) (10 ^ (n + 2)), F (Nat.digits 10 m) =
      ∑ q ∈ Ico (10 ^ n) (10 ^ (n + 1)), ∑ r ∈ range 10, F (r :: Nat.digits 10 q) := by
  rw [← Finset.sum_product']
  have h1 : 10 ^ (n + 1) = 10 * 10 ^ n := by ring
  have h2 : 10 ^ (n + 2) = 100 * 10 ^ n := by ring
  have h3 : 0 < 10 ^ n := by positivity
  apply Finset.sum_nbij' (fun m => (m / 10, m % 10)) (fun p => 10 * p.1 + p.2)
  · intro m hm
    simp only [mem_Ico, mem_product, mem_range] at hm ⊢
    omega
  · intro p hp
    simp only [mem_Ico, mem_product, mem_range] at hp ⊢
    omega
  · intro m hm
    simp only
    omega
  · intro p hp
    simp only [mem_Ico, mem_product, mem_range] at hp
    ext <;> simp only <;> omega
  · intro m hm
    simp only [mem_Ico] at hm
    rw [Nat.digits_def' (by norm_num) (by omega)]

lemma S_mult (G : List ℕ → ℤ) (g : ℕ → ℤ) (hG : ∀ x l, G (x :: l) = g x * G l) (n : ℕ) :
    ∑ m ∈ Ico (10 ^ n) (10 ^ (n + 1)), G (Nat.digits 10 m) =
      (∑ x ∈ range 10, g x - g 0) * G [] * (∑ x ∈ range 10, g x) ^ n := by
  induction n with
  | zero =>
    have : ∀ m ∈ Ico (10 ^ 0) (10 ^ (0 + 1)), G (Nat.digits 10 m) = g m * G [] := by
      intro m hm
      simp only [mem_Ico] at hm
      rw [Nat.digits_def' (by norm_num) (by omega), hG]
      have : m / 10 = 0 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
      simp
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 0 < 10)]
    simp
  | succ n ih =>
    rw [sum_step]
    simp only [hG]
    simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum, ih]
    ring


def G (β : Fin 10 → ℤ) (l : List ℕ) : ℤ := ∏ d : Fin 10, β d ^ l.count (d : ℕ)
def g (β : Fin 10 → ℤ) (x : ℕ) : ℤ := ∏ d : Fin 10, if x = (d : ℕ) then β d else 1

lemma G_cons (β : Fin 10 → ℤ) (x : ℕ) (l : List ℕ) : G β (x :: l) = g β x * G β l := by
  unfold G g
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro d _
  rw [List.count_cons]
  by_cases h : x = (d : ℕ)
  · simp [h, pow_succ, mul_comm]
  · simp [h]

lemma g_val (β : Fin 10 → ℤ) (i : Fin 10) : g β (i : ℕ) = β i := by
  unfold g
  simp [Fin.val_inj]

lemma g_sum (β : Fin 10 → ℤ) : ∑ x ∈ range 10, g β x = ∑ d, β d := by
  rw [← Fin.sum_univ_eq_sum_range (fun x => g β x) 10]
  simp_rw [g_val]

lemma S_G (β : Fin 10 → ℤ) (n : ℕ) :
    ∑ m ∈ Ico (10 ^ n) (10 ^ (n + 1)), G β (Nat.digits 10 m) =
      (∑ d, β d - β 0) * (∑ d, β d) ^ n := by
  rw [S_mult (G β) (g β) (G_cons β), g_sum]
  have h0 : g β 0 = β 0 := g_val β 0
  have h1 : G β [] = 1 := by simp [G]
  rw [h0, h1, mul_one]

def bet : Fin 3 → ℤ := ![1, -1, 0]
def e (d : ℕ) : Fin 3 → ℤ := ![1, if d % 2 = 0 then 1 else -1, if d % 2 = 0 then 0 else 2]

lemma J_val (d c : ℕ) : ∑ j : Fin 3, e d j * bet j ^ c =
    if ((d % 2 = 0 → c % 2 = 0) ∧ (d % 2 = 1 → c = 0 ∨ c % 2 = 1)) then 2 else 0 := by
  simp only [Fin.sum_univ_three, e, bet, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_pow, mul_one]
  rcases Nat.even_or_odd c with hc | hc
  · have hc2 : c % 2 = 0 := Nat.even_iff.mp hc
    rw [hc.neg_one_pow]
    by_cases hd : d % 2 = 0
    · simp [hd, hc2]
    · have hd1 : d % 2 = 1 := by omega
      by_cases h0 : c = 0
      · simp [hd1, h0]
      · simp [hd1, h0, hc2]
  · have hc2 : c % 2 = 1 := Nat.odd_iff.mp hc
    have h0 : c ≠ 0 := by omega
    rw [hc.neg_one_pow]
    by_cases hd : d % 2 = 0
    · simp [hd, hc2]
    · have hd1 : d % 2 = 1 := by omega
      simp [hd1, h0, hc2]

lemma ind (l : List ℕ) (hl : ∀ x ∈ l, x < 10) :
    ∏ d : Fin 10, ∑ j : Fin 3, e d j * bet j ^ l.count (d : ℕ) =
      if (∀ d ∈ l, l.count d % 2 = d % 2) then 1024 else 0 := by
  simp_rw [J_val]
  rw [Finset.prod_ite_zero]
  have key : (∀ d ∈ (Finset.univ : Finset (Fin 10)),
      (((d : ℕ) % 2 = 0 → l.count (d : ℕ) % 2 = 0) ∧
        ((d : ℕ) % 2 = 1 → l.count (d : ℕ) = 0 ∨ l.count (d : ℕ) % 2 = 1))) ↔
      (∀ d ∈ l, l.count d % 2 = d % 2) := by
    constructor
    · intro h d hd
      have h1 := h ⟨d, hl d hd⟩ (Finset.mem_univ _)
      have h2 : 0 < l.count d := List.count_pos_iff.mpr hd
      simp only at h1
      omega
    · intro h d _
      by_cases hd : (d : ℕ) ∈ l
      · have := h _ hd
        omega
      · have := List.count_eq_zero_of_not_mem hd
        omega
  by_cases hP : ∀ d ∈ l, l.count d % 2 = d % 2
  · rw [if_pos hP, if_pos (key.mpr hP)]
    simp
  · rw [if_neg hP, if_neg (fun h => hP (key.mp h))]

lemma len_iff (m n : ℕ) : (Nat.digits 10 m).length = n + 1 ↔ 10 ^ n ≤ m ∧ m < 10 ^ (n + 1) := by
  by_cases hm : m = 0
  · subst hm
    have : 0 < 10 ^ n := by positivity
    simp
  · rw [Nat.length_digits 10 m (by norm_num) hm, Nat.add_right_cancel_iff,
      Nat.log_eq_iff (Or.inr ⟨by norm_num, hm⟩)]

open OMA.S_oeis_a353735 in
lemma a_succ (n : ℕ) : (a (n + 1) : ℤ) * 1024 =
    ∑ m ∈ Ico (10 ^ n) (10 ^ (n + 1)),
      ∏ d : Fin 10, ∑ j : Fin 3, e d j * bet j ^ (Nat.digits 10 m).count (d : ℕ) := by
  classical
  have hset : {m : ℕ | (Nat.digits 10 m).length = n + 1 ∧ IsSimber m} =
      ↑((Ico (10 ^ n) (10 ^ (n + 1))).filter
        (fun m => ∀ d ∈ Nat.digits 10 m, (Nat.digits 10 m).count d % 2 = d % 2)) := by
    ext m
    simp only [Set.mem_ofPred_eq, IsSimber, coe_filter, mem_Ico, len_iff]
    have : 0 < 10 ^ n := by positivity
    constructor
    · rintro ⟨h1, _, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, by omega, h3⟩
  unfold a
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [ind _ (fun x hx => Nat.digits_lt_base (by norm_num) hx)]
  split_ifs <;> simp

lemma expand (l : List ℕ) :
    ∏ d : Fin 10, ∑ j : Fin 3, e d j * bet j ^ l.count (d : ℕ) =
      ∑ c : Fin 10 → Fin 3, (∏ d : Fin 10, e d (c d)) * G (fun d => bet (c d)) l := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.prod_mul_distrib]
  rfl

open OMA.S_oeis_a353735 in
lemma a_exp (n : ℕ) : (a (n + 1) : ℤ) * 1024 =
    ∑ c : Fin 10 → Fin 3, (∏ d : Fin 10, e d (c d)) *
      ((∑ d, bet (c d) - bet (c 0)) * (∑ d, bet (c d)) ^ n) := by
  rw [a_succ]
  simp_rw [expand]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [← Finset.mul_sum, S_G]


def cN : ℕ → ℤ
  | 0 => -1
  | 1 => 10
  | 2 => -40
  | 3 => 90
  | 4 => -155
  | 5 => 232
  | 6 => -240
  | 7 => 200
  | 8 => -170
  | 9 => -20
  | 10 => 0
  | 11 => -20
  | 12 => 170
  | 13 => 200
  | 14 => 240
  | 15 => 232
  | 16 => 155
  | 17 => 90
  | 18 => 40
  | 19 => 10
  | 20 => 1
  | _ => 0

def cM : ℕ → ℤ
  | 0 => 1
  | 1 => -10
  | 2 => 38
  | 3 => -70
  | 4 => 77
  | 5 => -72
  | 6 => 8
  | 7 => 104
  | 8 => -78
  | 9 => 116
  | 10 => -92
  | 11 => -116
  | 12 => -78
  | 13 => -104
  | 14 => 8
  | 15 => 72
  | 16 => 77
  | 17 => 70
  | 18 => 38
  | 19 => 10
  | 20 => 1
  | _ => 0

noncomputable def L (n : ℕ) : ℤ[X] →ₗ[ℤ] ℤ :=
  Polynomial.lsum (fun i : ℕ => LinearMap.mulLeft ℤ (((i : ℤ) - 10) ^ n))

lemma L_mon (n i : ℕ) (c : ℤ) : L n (C c * X ^ i) = c * ((i : ℤ) - 10) ^ n := by
  rw [C_mul_X_pow_eq_monomial]
  unfold L
  rw [Polynomial.lsum_apply, Polynomial.sum_monomial_index] <;> simp [mul_comm]

def kk : Fin 3 → ℕ := ![2, 0, 1]

lemma bet_kk (j : Fin 3) : bet j = (kk j : ℤ) - 1 := by
  fin_cases j <;> simp [bet, kk]

lemma key (n : ℕ) (ee : Fin 10 → Fin 3 → ℤ) :
    ∑ c : Fin 10 → Fin 3, (∏ d, ee d (c d)) * (∑ d, bet (c d)) ^ n =
      L n (∏ d : Fin 10, ∑ j : Fin 3, C (ee d j) * X ^ kk j) := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, map_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, L_mon]
  congr 2
  simp_rw [bet_kk]
  simp

def e' (d : ℕ) (j : Fin 3) : ℤ := e d j * (if d = 0 then bet j else 1)

lemma PN : ∏ d : Fin 10, ∑ j : Fin 3, C (e (d : ℕ) j) * X ^ kk j =
    ∑ i ∈ range 21, C (cN i) * X ^ i := by
  rw [Fin.prod_univ_eq_prod_range (fun d => ∑ j : Fin 3, C (e d j) * X ^ kk j) 10]
  simp [Finset.prod_range_succ, Finset.sum_range_succ, Fin.sum_univ_three, e, kk, cN]
  ring

lemma PM : ∏ d : Fin 10, ∑ j : Fin 3, C (e' (d : ℕ) j) * X ^ kk j =
    ∑ i ∈ range 21, C (cM i) * X ^ i := by
  rw [Fin.prod_univ_eq_prod_range (fun d => ∑ j : Fin 3, C (e' d j) * X ^ kk j) 10]
  simp [Finset.prod_range_succ, Finset.sum_range_succ, Fin.sum_univ_three, e', e, kk, cM, bet]
  ring

lemma L_sum (n : ℕ) (c : ℕ → ℤ) : L n (∑ i ∈ range 21, C (c i) * X ^ i) =
    ∑ i ∈ range 21, c i * ((i : ℤ) - 10) ^ n := by
  rw [map_sum]
  simp_rw [L_mon]

open OMA.S_oeis_a353735 in
lemma closed (n : ℕ) : (a (n + 1) : ℤ) * 1024 =
    ∑ i ∈ range 21, cN i * ((i : ℤ) - 10) ^ (n + 1) - ∑ i ∈ range 21, cM i * ((i : ℤ) - 10) ^ n := by
  rw [a_exp, ← L_sum, ← L_sum, ← PN, ← PM, ← key, ← key, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  have h : ∏ d : Fin 10, e' (d : ℕ) (c d) = (∏ d : Fin 10, e (d : ℕ) (c d)) * bet (c 0) := by
    simp [e', Fin.prod_univ_succ, Fin.succ_ne_zero]
    ring
  rw [h]
  ring


def αe : ℕ → ℤ
  | 0 => 0
  | 1 => 192
  | 2 => 0
  | 3 => 4224
  | 4 => 0
  | 5 => 10880
  | 6 => 0
  | 7 => 7840
  | 8 => 0
  | 9 => 1440
  | _ => 0

def αo : ℕ → ℤ
  | 0 => 92
  | 1 => 0
  | 2 => 836
  | 3 => 0
  | 4 => 1904
  | 5 => 0
  | 6 => 1706
  | 7 => 0
  | 8 => 564
  | 9 => 0
  | 10 => 18
  | _ => 0

open Filter Topology

lemma lim_sum (s : Finset ℕ) (α : ℕ → ℤ) (q : ℕ → ℕ) (ρ : ℕ) (hρ : 0 < ρ)
    (h : ∀ j ∈ s, q j ≤ ρ) :
    Tendsto (fun k : ℕ => (∑ j ∈ s, (α j : ℝ) * (q j : ℝ) ^ k) / (ρ : ℝ) ^ k) atTop
      (𝓝 (∑ j ∈ s, if q j = ρ then (α j : ℝ) else 0)) := by
  have hρ' : (0 : ℝ) < ρ := by exact_mod_cast hρ
  have heq : (fun k : ℕ => (∑ j ∈ s, (α j : ℝ) * (q j : ℝ) ^ k) / (ρ : ℝ) ^ k) =
      fun k : ℕ => ∑ j ∈ s, (α j : ℝ) * ((q j : ℝ) / ρ) ^ k := by
    funext k
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [div_pow, mul_div_assoc]
  rw [heq]
  apply tendsto_finsetSum
  intro j hj
  by_cases hq : q j = ρ
  · rw [if_pos hq, hq, div_self hρ'.ne']
    simp
  · rw [if_neg hq]
    have hlt : q j < ρ := lt_of_le_of_ne (h j hj) hq
    have h1 : ((q j : ℝ) / ρ) < 1 := by
      rw [div_lt_one hρ']
      exact_mod_cast hlt
    have h0 : (0 : ℝ) ≤ (q j : ℝ) / ρ := by positivity
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul (α j : ℝ)
    simpa using this

lemma ratio (b : ℕ → ℝ) (ρ A : ℝ) (hρ : 0 < ρ) (hA : A ≠ 0)
    (h : Tendsto (fun k => b k / ρ ^ k) atTop (𝓝 A)) :
    Tendsto (fun k => b (k + 1) / b k) atTop (𝓝 ρ) := by
  have h1 : Tendsto (fun k => b (k + 1) / ρ ^ (k + 1)) atTop (𝓝 A) :=
    (tendsto_add_atTop_iff_nat (f := fun k => b k / ρ ^ k) 1).mpr h
  have h2 := (h1.div h hA).const_mul ρ
  rw [div_self hA, mul_one] at h2
  have heq : (fun k => b (k + 1) / b k) =
      fun k => ρ * ((b (k + 1) / ρ ^ (k + 1)) / (b k / ρ ^ k)) := by
    funext k
    by_cases hb : b k = 0
    · simp [hb]
    · have : ρ ^ k ≠ 0 := by positivity
      field_simp
      ring
  rw [heq]
  exact h2

lemma pw_even (x : ℤ) (k : ℕ) : x ^ (2 * k + 1 + 1) = x ^ 2 * (x ^ 2) ^ k := by
  rw [← pow_mul]; ring

lemma pw_odd (x : ℤ) (k : ℕ) : x ^ (2 * k + 1) = x * (x ^ 2) ^ k := by
  rw [← pow_mul]; ring

open OMA.S_oeis_a353735 in
lemma even_form (k : ℕ) : (a (2 * k + 2) : ℤ) * 1024 =
    ∑ j ∈ range 10, αe j * ((j ^ 2 : ℕ) : ℤ) ^ k := by
  rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, closed]
  simp only [pw_even, pw_odd, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [cN, cM, αe]
  ring

open OMA.S_oeis_a353735 in
lemma odd_form (k : ℕ) : (a (2 * k + 1) : ℤ) * 1024 =
    ∑ j ∈ range 11, αo j * ((j ^ 2 : ℕ) : ℤ) ^ k := by
  rw [closed]
  simp only [pw_odd, pow_mul, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [cN, cM, αo, pow_mul]
  ring

open OMA.S_oeis_a353735 in
lemma even_lim : Tendsto (fun k : ℕ => (a (2 * k + 2) : ℝ) / (81 : ℝ) ^ k) atTop (𝓝 (1440 / 1024)) := by
  have h := lim_sum (range 10) αe (fun j => j ^ 2) 81 (by norm_num) (by
    intro j hj
    simp only [mem_range] at hj
    show j ^ 2 ≤ 81
    nlinarith)
  have hv : (∑ j ∈ range 10, if j ^ 2 = 81 then (αe j : ℝ) else 0) = 1440 := by
    simp [Finset.sum_range_succ, αe]
  rw [hv] at h
  have h2 := h.div_const 1024
  refine h2.congr (fun k => ?_)
  have := congrArg (Int.cast : ℤ → ℝ) (even_form k)
  push_cast at this ⊢
  rw [← this]
  have : (81 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

open OMA.S_oeis_a353735 in
lemma odd_lim : Tendsto (fun k : ℕ => (a (2 * k + 1) : ℝ) / (100 : ℝ) ^ k) atTop (𝓝 (18 / 1024)) := by
  have h := lim_sum (range 11) αo (fun j => j ^ 2) 100 (by norm_num) (by
    intro j hj
    simp only [mem_range] at hj
    show j ^ 2 ≤ 100
    nlinarith)
  have hv : (∑ j ∈ range 11, if j ^ 2 = 100 then (αo j : ℝ) else 0) = 18 := by
    simp [Finset.sum_range_succ, αo]
  rw [hv] at h
  have h2 := h.div_const 1024
  refine h2.congr (fun k => ?_)
  have := congrArg (Int.cast : ℤ → ℝ) (odd_form k)
  push_cast at this ⊢
  rw [← this]
  have : (100 : ℝ) ^ k ≠ 0 := by positivity
  field_simp

end OMA.P353735

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a353735.main := by
  constructor
  · rw [← tendsto_add_atTop_iff_nat 1]
    have h := OMA.P353735.ratio (fun k => (OMA.S_oeis_a353735.a (2 * k + 1) : ℝ)) 100 (18 / 1024)
      (by norm_num) (by norm_num) OMA.P353735.odd_lim
    refine h.congr (fun n => ?_)
    have e1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [e1]
  · rw [← tendsto_add_atTop_iff_nat 1]
    have h := OMA.P353735.ratio (fun k => (OMA.S_oeis_a353735.a (2 * k + 2) : ℝ)) 81 (1440 / 1024)
      (by norm_num) (by norm_num) OMA.P353735.even_lim
    refine h.congr (fun n => ?_)
    have e1 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [e1]

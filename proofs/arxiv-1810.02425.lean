import OMAStatements.S_arxiv_1810_02425
import Mathlib
namespace LL
open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

def e (S : Finset V) (a : V) : ℝ := if a ∈ S then 1 else -1
def fl (a : V) (S : Finset V) : Finset V := symmDiff S {a}

lemma e_sq (S : Finset V) (a : V) : e S a * e S a = 1 := by unfold e; split_ifs <;> norm_num
lemma e_abs (S : Finset V) (a : V) : |e S a| = 1 := by unfold e; split_ifs <;> norm_num
lemma fl_fl (a : V) (S : Finset V) : fl a (fl a S) = S := by
  unfold fl; rw [symmDiff_assoc, symmDiff_self]; simp
lemma e_fl (a x : V) (S : Finset V) : e (fl a S) x = e S x - 2 * e S a * (if x = a then 1 else 0) := by
  unfold e fl
  by_cases h : x = a
  · subst h; simp only [mem_symmDiff, mem_singleton]; by_cases hx : x ∈ S <;> simp [hx] <;> norm_num
  · simp only [mem_symmDiff, mem_singleton, h]; simp
lemma e_fl_self (a : V) (S : Finset V) : e (fl a S) a = - e S a := by rw [e_fl]; simp; ring
lemma e_fl_ne (a x : V) (S : Finset V) (h : x ≠ a) : e (fl a S) x = e S x := by rw [e_fl]; simp [h]

noncomputable def Er (g : Finset V → ℝ) : ℝ := (∑ S, g S) / 2 ^ Fintype.card V
noncomputable def Ec (g : Finset V → ℂ) : ℂ := (∑ S, g S) / 2 ^ Fintype.card V

def flE (a : V) : Finset V ≃ Finset V := ⟨fl a, fl a, fl_fl a, fl_fl a⟩

lemma Er_fl (a : V) (g : Finset V → ℝ) : Er (fun S => g (fl a S)) = Er g := by
  unfold Er; congr 1; exact Equiv.sum_comp (flE a) g
lemma Ec_fl (a : V) (g : Finset V → ℂ) : Ec (fun S => g (fl a S)) = Ec g := by
  unfold Ec; congr 1; exact Equiv.sum_comp (flE a) g
lemma Er_add (f g : Finset V → ℝ) : Er (fun S => f S + g S) = Er f + Er g := by
  unfold Er; rw [sum_add_distrib, add_div]
lemma Ec_add (f g : Finset V → ℂ) : Ec (fun S => f S + g S) = Ec f + Ec g := by
  unfold Ec; rw [sum_add_distrib, add_div]
lemma Er_sub (f g : Finset V → ℝ) : Er (fun S => f S - g S) = Er f - Er g := by
  unfold Er; rw [sum_sub_distrib, sub_div]
lemma Ec_sub (f g : Finset V → ℂ) : Ec (fun S => f S - g S) = Ec f - Ec g := by
  unfold Ec; rw [sum_sub_distrib, sub_div]
lemma Er_mul (k : ℝ) (g : Finset V → ℝ) : Er (fun S => k * g S) = k * Er g := by
  unfold Er; rw [← mul_sum, mul_div_assoc]
lemma Ec_mul (k : ℂ) (g : Finset V → ℂ) : Ec (fun S => k * g S) = k * Ec g := by
  unfold Ec; rw [← mul_sum, mul_div_assoc]
lemma Er_const (k : ℝ) : Er (fun _ : Finset V => k) = k := by
  unfold Er
  rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul]
  push_cast; field_simp
lemma Er_mono (f g : Finset V → ℝ) (h : ∀ S, f S ≤ g S) : Er f ≤ Er g := by
  unfold Er; gcongr; exact h _
lemma Er_sum {ι : Type} (s : Finset ι) (f : ι → Finset V → ℝ) : Er (fun S => ∑ i ∈ s, f i S) = ∑ i ∈ s, Er (f i) := by
  unfold Er; rw [sum_comm, sum_div]
lemma Ec_sum {ι : Type} (s : Finset ι) (f : ι → Finset V → ℂ) : Ec (fun S => ∑ i ∈ s, f i S) = ∑ i ∈ s, Ec (f i) := by
  unfold Ec; rw [sum_comm, sum_div]
lemma Ec_norm (g : Finset V → ℂ) : ‖Ec g‖ ≤ Er (fun S => ‖g S‖) := by
  unfold Ec Er
  rw [norm_div]
  have : ‖(2:ℂ) ^ Fintype.card V‖ = 2 ^ Fintype.card V := by simp
  rw [this]; gcongr; exact norm_sum_le _ _
lemma Er_nonneg (g : Finset V → ℝ) (h : ∀ S, 0 ≤ g S) : 0 ≤ Er g := by
  have := Er_mono (fun _ => 0) g h
  rwa [Er_const] at this

lemma Er_e (a : V) (h : Finset V → ℝ) : Er (fun S => e S a * h S) = Er (fun S => e S a * (h S - h (fl a S)) / 2) := by
  have h1 := Er_fl a (fun S => e S a * h S)
  simp only [e_fl_self] at h1
  have h2 : Er (fun S => e S a * (h S - h (fl a S)) / 2) = (1/2) * (Er (fun S => e S a * h S) + Er (fun S => - e S a * h (fl a S))) := by
    rw [← Er_add, ← Er_mul]; congr 1; funext S; ring
  rw [h2, h1]; ring
lemma Ec_e (a : V) (h : Finset V → ℂ) : Ec (fun S => (e S a : ℂ) * h S) = Ec (fun S => (e S a : ℂ) * (h S - h (fl a S)) / 2) := by
  have h1 := Ec_fl a (fun S => (e S a : ℂ) * h S)
  simp only [e_fl_self] at h1
  have h2 : Ec (fun S => (e S a : ℂ) * (h S - h (fl a S)) / 2) = (1/2) * (Ec (fun S => (e S a : ℂ) * h S) + Ec (fun S => ((- e S a : ℝ) : ℂ) * h (fl a S))) := by
    rw [← Ec_add, ← Ec_mul]; congr 1; funext S; push_cast; ring
  rw [h2, h1]; ring

structure Ten (V : Type) [Fintype V] [DecidableEq V] where
  c : V → V → V → ℝ
  s1 : ∀ a b d, c a b d = c b a d
  s2 : ∀ a b d, c a b d = c a d b
  d1 : ∀ a d, c a a d = 0
  nn : ∀ a b d, 0 ≤ c a b d
  row : ∀ a b, a ≠ b → ∑ d, c a b d = 3

variable (t : Ten V)

lemma Ten.d2 (a b : V) : t.c a b b = 0 := by rw [t.s1, t.s2]; exact t.d1 b a
lemma Ten.d3 (a b : V) : t.c a b a = 0 := by rw [t.s2]; exact t.d1 a b
lemma Ten.rowle (a b : V) : ∑ d, t.c a b d ≤ 3 := by
  by_cases h : a = b
  · subst h; simp [t.d1]
  · exact (t.row a b h).le
lemma Ten.le3 (a b d : V) : t.c a b d ≤ 3 :=
  (single_le_sum (f := fun d => t.c a b d) (fun x _ => t.nn a b x) (mem_univ d)).trans (t.rowle a b)

noncomputable def Y (S : Finset V) : ℝ := ∑ a, e S a
noncomputable def R (a b : V) (S : Finset V) : ℝ := ∑ d, t.c a b d * e S d
noncomputable def Q (a : V) (S : Finset V) : ℝ := ∑ b, e S b * R t a b S
noncomputable def G (S : Finset V) : ℝ := ∑ a, e S a * Q t a S

lemma R_symm (a b : V) (S : Finset V) : R t a b S = R t b a S := by
  unfold R; exact sum_congr rfl fun d _ => by rw [t.s1]
lemma R_self (a : V) (S : Finset V) : R t a a S = 0 := by
  unfold R; simp [t.d1]
lemma R_abs (a b : V) (S : Finset V) : |R t a b S| ≤ 3 := by
  unfold R
  refine (abs_sum_le_sum_abs _ _).trans ((sum_congr rfl fun d _ => ?_).trans_le (t.rowle a b))
  rw [abs_mul, e_abs, mul_one, abs_of_nonneg (t.nn _ _ _)]

lemma Y_fl (a : V) (S : Finset V) : Y (fl a S) = Y S - 2 * e S a := by
  unfold Y; simp only [e_fl, sum_sub_distrib, ← mul_sum]; simp
lemma R_fl (a b d : V) (S : Finset V) : R t a b (fl d S) = R t a b S - 2 * e S d * t.c a b d := by
  unfold R
  have : ∀ x, t.c a b x * e (fl d S) x = t.c a b x * e S x - 2 * e S d * (if x = d then t.c a b x else 0) := fun x => by
    rw [e_fl]; split_ifs <;> ring
  simp only [this, sum_sub_distrib, ← mul_sum]; simp
lemma Q_fl (a b : V) (S : Finset V) : Q t a (fl b S) = Q t a S - 4 * e S b * R t a b S := by
  unfold Q
  have : ∀ x, e (fl b S) x * R t a x (fl b S) = e S x * R t a x S - 2 * e S b * (t.c a b x * e S x) - 2 * e S b * (if x = b then R t a x S else 0) := fun x => by
    rw [R_fl, e_fl]
    split_ifs with h
    · subst h; rw [t.d2]; ring
    · rw [t.s2 a x b]; ring
  simp only [this, sum_sub_distrib, ← mul_sum]
  simp only [sum_ite_eq', mem_univ, if_true]
  have : ∑ x, t.c a b x * e S x = R t a b S := rfl
  rw [this]; ring
lemma G_fl (a : V) (S : Finset V) : G t (fl a S) = G t S - 6 * e S a * Q t a S := by
  unfold G
  have : ∀ x, e (fl a S) x * Q t x (fl a S) = e S x * Q t x S - 4 * e S a * (e S x * R t a x S) - 2 * e S a * (if x = a then Q t x S else 0) := fun x => by
    rw [Q_fl, e_fl]
    split_ifs with h
    · subst h; rw [R_self]; ring
    · rw [R_symm t x a]; ring
  simp only [this, sum_sub_distrib, ← mul_sum]
  simp only [sum_ite_eq', mem_univ, if_true]
  have : ∑ x, e S x * R t a x S = Q t a S := rfl
  rw [this]; ring

lemma sumQ (S : Finset V) : ∑ a, Q t a S = 3 * (Y S ^ 2 - Fintype.card V) := by
  unfold Q R
  have h1 : ∑ a, ∑ b, e S b * ∑ d, t.c a b d * e S d = ∑ b, ∑ d, e S b * e S d * ∑ a, t.c b d a := by
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => sum_congr rfl fun a _ => ?_
    rw [t.s1 a b d, t.s2 b a d]; ring
  rw [h1]
  have h2 : ∀ b d, e S b * e S d * ∑ a, t.c b d a = 3 * (e S b * e S d) - (if d = b then 3 else 0) := fun b d => by
    split_ifs with h
    · subst h; simp only [t.d1, sum_const_zero]; rw [e_sq]; ring
    · rw [t.row b d (Ne.symm h)]; ring
  simp only [h2, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  simp only [← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have : ∑ i, e S i * ∑ i, e S i = Y S ^ 2 := by rw [← sum_mul, sq]; rfl
  rw [this]; ring

/-! ### moments -/

lemma EY1 : Er (fun S : Finset V => Y S) = 0 := by
  unfold Y
  rw [Er_sum]
  refine sum_eq_zero fun a _ => ?_
  have := Er_e a (fun _ : Finset V => (1:ℝ))
  simp only [mul_one, sub_self, mul_zero, zero_div] at this
  rw [this, Er_const]
lemma EY2 : Er (fun S : Finset V => Y S ^ 2) = (Fintype.card V : ℝ) := by
  have h : (fun S : Finset V => Y S ^ 2) = fun S => ∑ a, e S a * Y S := by
    funext S; rw [← sum_mul, sq]; rfl
  rw [h, Er_sum]
  have : ∀ a : V, Er (fun S => e S a * Y S) = 1 := fun a => by
    rw [Er_e]
    have : (fun S : Finset V => e S a * (Y S - Y (fl a S)) / 2) = fun _ => 1 := by
      funext S; rw [Y_fl]; have := e_sq S a; nlinarith
    rw [this, Er_const]
  simp [this]
lemma EY4 : Er (fun S : Finset V => Y S ^ 4) ≤ 3 * (Fintype.card V : ℝ) ^ 2 := by
  have h : (fun S : Finset V => Y S ^ 4) = fun S => ∑ a, e S a * Y S ^ 3 := by
    funext S; rw [← sum_mul, show Y S ^ 4 = Y S * Y S ^ 3 by ring]; rfl
  rw [h, Er_sum]
  have : ∀ a : V, Er (fun S => e S a * Y S ^ 3) ≤ 3 * (Fintype.card V : ℝ) := fun a => by
    rw [Er_e]
    have h2 : Er (fun S : Finset V => e S a * (Y S ^ 3 - Y (fl a S) ^ 3) / 2) ≤ Er (fun S => (3/2) * Y S ^ 2 + (3/2) * Y (fl a S) ^ 2) := by
      refine Er_mono _ _ fun S => ?_
      rw [Y_fl]
      have he := e_sq S a
      have : e S a * (Y S ^ 3 - (Y S - 2 * e S a) ^ 3) / 2 = (e S a * e S a) * (Y S ^ 2 + Y S * (Y S - 2 * e S a) + (Y S - 2 * e S a) ^ 2) := by ring
      rw [this, he]
      nlinarith [sq_nonneg (Y S - (Y S - 2 * e S a))]
    refine h2.trans (le_of_eq ?_)
    rw [Er_add, Er_mul, Er_mul, Er_fl a (fun S => Y S ^ 2), EY2]; ring
  calc _ ≤ ∑ a : V, 3 * (Fintype.card V : ℝ) := sum_le_sum fun a _ => this a
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

lemma Qsum (a : V) (S : Finset V) (j : ℝ) : Q t a S * j = ∑ b, e S b * (R t a b S * j) := by
  unfold Q; rw [sum_mul]; exact sum_congr rfl fun b _ => by ring
lemma R_fl_self (a b : V) (S : Finset V) : R t a b (fl b S) = R t a b S := by
  rw [R_fl, t.d2]; ring
lemma EQ2 (a : V) : Er (fun S : Finset V => Q t a S ^ 2) ≤ 18 * (Fintype.card V : ℝ) := by
  have h : (fun S : Finset V => Q t a S ^ 2) = fun S => ∑ b, e S b * (R t a b S * Q t a S) := by
    funext S; rw [sq, Qsum]
  rw [h, Er_sum]
  have : ∀ b : V, Er (fun S => e S b * (R t a b S * Q t a S)) ≤ 18 := fun b => by
    rw [Er_e]
    refine (Er_mono _ (fun _ => 18) fun S => ?_).trans (Er_const _).le
    rw [R_fl_self, Q_fl]
    have he := e_sq S b
    have hr := sq_le_sq' (abs_le.1 (R_abs t a b S)).1 (abs_le.1 (R_abs t a b S)).2
    have : e S b * (R t a b S * Q t a S - R t a b S * (Q t a S - 4 * e S b * R t a b S)) / 2 = (e S b * e S b) * (2 * R t a b S ^ 2) := by ring
    rw [this, he]; linarith
  calc _ ≤ ∑ a : V, (18:ℝ) := sum_le_sum fun a _ => this a
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
lemma EQ4 (a : V) : Er (fun S : Finset V => Q t a S ^ 4) ≤ 972 * (Fintype.card V : ℝ) ^ 2 := by
  have h : (fun S : Finset V => Q t a S ^ 4) = fun S => ∑ b, e S b * (R t a b S * Q t a S ^ 3) := by
    funext S; rw [show Q t a S ^ 4 = Q t a S * Q t a S ^ 3 by ring, Qsum]
  rw [h, Er_sum]
  have : ∀ b : V, Er (fun S => e S b * (R t a b S * Q t a S ^ 3)) ≤ 972 * (Fintype.card V : ℝ) := fun b => by
    rw [Er_e]
    have h2 : Er (fun S : Finset V => e S b * (R t a b S * Q t a S ^ 3 - R t a b (fl b S) * Q t a (fl b S) ^ 3) / 2) ≤ Er (fun S => 27 * Q t a S ^ 2 + 27 * Q t a (fl b S) ^ 2) := by
      refine Er_mono _ _ fun S => ?_
      rw [R_fl_self, Q_fl]
      have he := e_sq S b
      have hr := sq_le_sq' (abs_le.1 (R_abs t a b S)).1 (abs_le.1 (R_abs t a b S)).2
      set q := Q t a S
      set q' := q - 4 * e S b * R t a b S with hq'
      have : e S b * (R t a b S * q ^ 3 - R t a b S * q' ^ 3) / 2 = (e S b * e S b) * (2 * R t a b S ^ 2) * (q ^ 2 + q * q' + q' ^ 2) := by rw [hq']; ring
      rw [this, he, one_mul]
      have h3 : q ^ 2 + q * q' + q' ^ 2 ≤ 3/2 * (q ^ 2 + q' ^ 2) := by nlinarith [sq_nonneg (q - q')]
      have h4 : 0 ≤ q ^ 2 + q * q' + q' ^ 2 := by nlinarith [sq_nonneg (q + q'), sq_nonneg q, sq_nonneg q']
      nlinarith
    refine h2.trans ?_
    rw [Er_add, Er_mul, Er_mul, Er_fl b (fun S => Q t a S ^ 2)]
    have := EQ2 t a; linarith
  calc _ ≤ ∑ a : V, 972 * (Fintype.card V : ℝ) := sum_le_sum fun a _ => this a
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-! ### the phase -/
noncomputable def U (k : ℝ) (S : Finset V) : ℝ := (Real.pi * Y S ^ 2 + Real.pi / 9 * G t S) * k
noncomputable def M (k : ℝ) (a : V) (S : Finset V) : ℝ := (2 * Real.pi * (Y S - e S a) + Real.pi / 3 * Q t a S) * k
noncomputable def N (k : ℝ) (a b : V) (S : Finset V) : ℝ := (2 * Real.pi + 2 * Real.pi / 3 * R t a b S) * k
noncomputable def K (k : ℝ) (a b d : V) : ℝ := 2 * Real.pi / 3 * t.c a b d * k

lemma U_fl (k : ℝ) (a : V) (S : Finset V) : U t k (fl a S) = U t k S - 2 * e S a * M t k a S := by
  unfold U M; rw [Y_fl, G_fl]
  have := e_sq S a
  linear_combination (4 * Real.pi * k - 4 * Real.pi * k + 0) * this
lemma M_fl (k : ℝ) (a b : V) (hab : a ≠ b) (S : Finset V) : M t k a (fl b S) = M t k a S - 2 * e S b * N t k a b S := by
  unfold M N; rw [Y_fl, Q_fl, e_fl_ne _ _ _ hab]; ring
lemma N_fl (k : ℝ) (a b d : V) (S : Finset V) : N t k a b (fl d S) = N t k a b S - 2 * e S d * K t k a b d := by
  unfold N K; rw [R_fl]; ring

/-! ### Taylor -/
lemma taylor2 (x : ℝ) : ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x‖ ≤ 3 * x ^ 2 := by
  rcases le_total |x| 1 with h | h
  · have h1 : ‖Complex.I * (x:ℂ)‖ ≤ 1 := by simpa using h
    have := Complex.norm_exp_sub_one_sub_id_le h1
    have e1 : ‖Complex.I * (x:ℂ)‖ ^ 2 = x ^ 2 := by simp
    rw [e1] at this
    nlinarith [sq_nonneg x]
  · have e1 : ‖Complex.exp (Complex.I * x)‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
    have e2 : ‖Complex.I * (x:ℂ)‖ = |x| := by simp
    have : ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x‖ ≤ 1 + 1 + |x| := by
      refine (norm_sub_le _ _).trans ?_
      rw [e2]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [e1]; simp
    have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    rw [h2]; nlinarith

lemma taylor3 (x : ℝ) : ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x + (x:ℂ) ^ 2 / 2‖ ≤ 4 * |x| ^ 3 := by
  have e2 : ‖Complex.I * (x:ℂ)‖ = |x| := by simp
  rcases le_total |x| 1 with h | h
  · have := Complex.norm_exp_sub_sum_le_norm_mul_exp (Complex.I * x) 3
    rw [e2] at this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at this
    have e3 : Complex.exp (Complex.I * x) - 1 - Complex.I * x + (x:ℂ) ^ 2 / 2 = Complex.exp (Complex.I * x) - (0 + (Complex.I * x) ^ 0 / (Nat.factorial 0 : ℂ) + (Complex.I * x) ^ 1 / (Nat.factorial 1 : ℂ) + (Complex.I * x) ^ 2 / (Nat.factorial 2 : ℂ)) := by
      simp only [Nat.factorial]
      push_cast
      linear_combination ((x:ℂ) ^ 2 / 2) * Complex.I_sq
    rw [e3]
    refine this.trans ?_
    have h4 : Real.exp |x| ≤ 4 := (Real.exp_le_exp.2 h).trans (by have := Real.exp_one_lt_d9; linarith)
    have h5 : 0 ≤ |x| ^ 3 := by positivity
    nlinarith
  · have e1 : ‖Complex.exp (Complex.I * x)‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
    have e4 : ‖(x:ℂ) ^ 2 / 2‖ = |x| ^ 2 / 2 := by simp
    have : ‖Complex.exp (Complex.I * x) - 1 - Complex.I * x + (x:ℂ) ^ 2 / 2‖ ≤ 1 + 1 + |x| + |x| ^ 2 / 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [e4]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [e2]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [e1]; simp
    have h6 : |x| ^ 2 ≤ |x| ^ 3 := pow_le_pow_right₀ h (by norm_num)
    have h7 : |x| ≤ |x| ^ 3 := by nlinarith
    have h8 : 1 ≤ |x| ^ 3 := h.trans h7
    linarith

noncomputable def ex (x : ℝ) : ℂ := Complex.exp (Complex.I * x)
lemma ex_norm (x : ℝ) : ‖ex x‖ = 1 := by unfold ex; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
lemma ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex; rw [← Complex.exp_add]; push_cast; ring_nf
lemma ex_zero : ex 0 = 1 := by simp [ex]

lemma quad (da db dd q1 q2 q3 tau s P B : ℝ) (hs : |s| ≤ 1) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (ha : -P ≤ da ∧ da ≤ P) (hb : -P ≤ db ∧ db ≤ P) (hd : -P ≤ dd ∧ dd ≤ P) (h1 : -B ≤ q1 ∧ q1 ≤ B) (h2 : -B ≤ q2 ∧ q2 ≤ B) (h3 : -B ≤ q3 ∧ q3 ≤ B) (ht : -B ≤ tau ∧ tau ≤ B) :
    |s ^ 2 * (da ^ 2 + db ^ 2 + dd ^ 2 - (da + db + q1) ^ 2 - (da + dd + q2) ^ 2 - (db + dd + q3) ^ 2 + (da + db + dd + q1 + q2 + q3 + tau) ^ 2) / 2| ≤ 48 * P * B + 20 * B ^ 2 := by
  have hs2 : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  have e1 : da ^ 2 + db ^ 2 + dd ^ 2 - (da + db + q1) ^ 2 - (da + dd + q2) ^ 2 - (db + dd + q3) ^ 2 + (da + db + dd + q1 + q2 + q3 + tau) ^ 2 =
      2 * (da * (q3 + tau) + db * (q2 + tau) + dd * (q1 + tau)) + ((q1 + q2 + q3 + tau) ^ 2 - q1 ^ 2 - q2 ^ 2 - q3 ^ 2) := by ring
  have b1 : ∀ u v : ℝ, |u| ≤ P → |v| ≤ 2 * B → |u * v| ≤ 2 * (P * B) := fun u v hu hv => by
    rw [abs_mul]
    have := mul_le_mul hu hv (abs_nonneg v) hP
    linarith
  have c1 := abs_le.1 (b1 da (q3 + tau) (abs_le.2 ha) (abs_le.2 ⟨by linarith, by linarith⟩))
  have c2 := abs_le.1 (b1 db (q2 + tau) (abs_le.2 hb) (abs_le.2 ⟨by linarith, by linarith⟩))
  have c3 := abs_le.1 (b1 dd (q1 + tau) (abs_le.2 hd) (abs_le.2 ⟨by linarith, by linarith⟩))
  have c5 : ∀ q C : ℝ, -C ≤ q ∧ q ≤ C → q ^ 2 ≤ C ^ 2 := fun q C hq => sq_le_sq' hq.1 hq.2
  have c4 := c5 (q1 + q2 + q3 + tau) (4 * B) ⟨by linarith, by linarith⟩
  have c6 := c5 q1 B h1
  have c7 := c5 q2 B h2
  have c8 := c5 q3 B h3
  have d1 := sq_nonneg (q1 + q2 + q3 + tau)
  have d2 := sq_nonneg q1
  have d3 := sq_nonneg q2
  have d4 := sq_nonneg q3
  rw [e1]
  set X := 2 * (da * (q3 + tau) + db * (q2 + tau) + dd * (q1 + tau)) + ((q1 + q2 + q3 + tau) ^ 2 - q1 ^ 2 - q2 ^ 2 - q3 ^ 2) with hX
  have hXb : |X| ≤ 12 * (P * B) + 16 * B ^ 2 := abs_le.2 ⟨by linarith [c1.1, c2.1, c3.1], by linarith [c1.2, c2.2, c3.2]⟩
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg s), abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hPB : 0 ≤ P * B := mul_nonneg hP hB
  have h9 : s ^ 2 * |X| ≤ 1 * |X| := mul_le_mul_of_nonneg_right hs2 (abs_nonneg X)
  have := sq_nonneg B
  linarith

/-- alternating sum over the eight corners -/
lemma corner (da db dd q1 q2 q3 tau s P B : ℝ) (hs : |s| ≤ 1) (hB : 0 ≤ B)
    (ha : |da| ≤ P) (hb : |db| ≤ P) (hd : |dd| ≤ P) (h1 : |q1| ≤ B) (h2 : |q2| ≤ B) (h3 : |q3| ≤ B) (ht : |tau| ≤ B) :
    ‖(1 - ex (s * da) - ex (s * db) - ex (s * dd) + ex (s * (da + db + q1)) + ex (s * (da + dd + q2)) + ex (s * (db + dd + q3))
      - ex (s * (da + db + dd + q1 + q2 + q3 + tau))) - (Complex.I * (s * (-tau) : ℝ))‖ ≤ 28 * (3 * P + 4 * B) ^ 3 + (48 * P * B + 20 * B ^ 2) := by
  have hP : 0 ≤ P := (abs_nonneg _).trans ha
  have hr : ∀ x : ℝ, |x| ≤ 3 * P + 4 * B → ‖ex (s * x) - (1 + Complex.I * (s * x : ℝ) - ((s * x : ℝ) : ℂ) ^ 2 / 2)‖ ≤ 4 * (3 * P + 4 * B) ^ 3 := by
    intro x hx
    have := taylor3 (s * x)
    have e1 : ex (s * x) - (1 + Complex.I * (s * x : ℝ) - ((s * x : ℝ) : ℂ) ^ 2 / 2) = Complex.exp (Complex.I * (s * x : ℝ)) - 1 - Complex.I * (s * x : ℝ) + ((s * x : ℝ) : ℂ) ^ 2 / 2 := by unfold ex; ring
    rw [e1]
    refine this.trans ?_
    have : |s * x| ≤ 3 * P + 4 * B := by
      rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg s]
    gcongr
  rw [abs_le] at ha hb hd h1 h2 h3 ht
  set x1 := da
  set x2 := db
  set x3 := dd
  set y1 := da + db + q1
  set y2 := da + dd + q2
  set y3 := db + dd + q3
  set w := da + db + dd + q1 + q2 + q3 + tau
  have r1 := hr x1 (abs_le.2 ⟨by linarith, by linarith⟩)
  have r2 := hr x2 (abs_le.2 ⟨by linarith, by linarith⟩)
  have r3 := hr x3 (abs_le.2 ⟨by linarith, by linarith⟩)
  have r4 := hr y1 (abs_le.2 ⟨by linarith, by linarith⟩)
  have r5 := hr y2 (abs_le.2 ⟨by linarith, by linarith⟩)
  have r6 := hr y3 (abs_le.2 ⟨by linarith, by linarith⟩)
  have r7 := hr w (abs_le.2 ⟨by linarith, by linarith⟩)
  set f : ℝ → ℂ := fun x => ex (s * x) - (1 + Complex.I * (s * x : ℝ) - ((s * x : ℝ) : ℂ) ^ 2 / 2) with hf
  have key : (1 - ex (s * x1) - ex (s * x2) - ex (s * x3) + ex (s * y1) + ex (s * y2) + ex (s * y3) - ex (s * w)) - (Complex.I * (s * (-tau) : ℝ))
      = (-f x1 - f x2 - f x3 + f y1 + f y2 + f y3 - f w) + ((s ^ 2 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 - y1 ^ 2 - y2 ^ 2 - y3 ^ 2 + w ^ 2) / 2 : ℝ) : ℂ) := by
    simp only [hf]
    simp only [x1, x2, x3, y1, y2, y3, w]
    push_cast; ring
  rw [key]
  have hq : |s ^ 2 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 - y1 ^ 2 - y2 ^ 2 - y3 ^ 2 + w ^ 2) / 2| ≤ 48 * P * B + 20 * B ^ 2 :=
    quad da db dd q1 q2 q3 tau s P B hs hB hP ha hb hd h1 h2 h3 ht
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine add_le_add ?_ hq
  have t1 : ‖-f x1 - f x2 - f x3 + f y1 + f y2 + f y3 - f w‖ ≤ ‖f x1‖ + ‖f x2‖ + ‖f x3‖ + ‖f y1‖ + ‖f y2‖ + ‖f y3‖ + ‖f w‖ := by
    refine (norm_sub_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    gcongr
    refine (norm_add_le _ _).trans ?_
    gcongr
    refine (norm_sub_le _ _).trans ?_
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
  linarith

/-! ### the expectation bound for triples -/
noncomputable def F (k s : ℝ) (S : Finset V) : ℂ := ex (s * U t k S)

lemma F_norm (k s : ℝ) (S : Finset V) : ‖F t k s S‖ = 1 := ex_norm _

/-- average of the three sign-flips -/
lemma triple_avg (k s : ℝ) (a b d : V) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    Ec (fun S => ((e S a * e S b * e S d : ℝ) : ℂ) * F t k s S) =
    Ec (fun S => ((e S a * e S b * e S d / 8 : ℝ) : ℂ) * (F t k s S - F t k s (fl a S) - F t k s (fl b S) - F t k s (fl d S)
      + F t k s (fl a (fl b S)) + F t k s (fl a (fl d S)) + F t k s (fl b (fl d S)) - F t k s (fl a (fl b (fl d S))))) := by
  set g : Finset V → ℂ := fun S => ((e S a * e S b * e S d : ℝ) : ℂ) * F t k s S with hg
  have key : (fun S => ((e S a * e S b * e S d / 8 : ℝ) : ℂ) * (F t k s S - F t k s (fl a S) - F t k s (fl b S) - F t k s (fl d S)
      + F t k s (fl a (fl b S)) + F t k s (fl a (fl d S)) + F t k s (fl b (fl d S)) - F t k s (fl a (fl b (fl d S)))))
      = fun S => (1/8 : ℂ) * (g S + (g (fl a S) + (g (fl b S) + (g (fl d S) + (g (fl a (fl b S)) + (g (fl a (fl d S)) + (g (fl b (fl d S)) + g (fl a (fl b (fl d S)))))))))) := by
    funext S
    simp only [hg, e_fl_self, e_fl_ne _ _ _ hab, e_fl_ne _ _ _ had, e_fl_ne _ _ _ hbd, e_fl_ne _ _ _ hab.symm, e_fl_ne _ _ _ had.symm, e_fl_ne _ _ _ hbd.symm]
    push_cast; ring
  rw [key, Ec_mul]
  simp only [Ec_add]
  have fa : ∀ h : Finset V → ℂ, Ec (fun S => h (fl a S)) = Ec h := Ec_fl a
  have fb : ∀ h : Finset V → ℂ, Ec (fun S => h (fl b S)) = Ec h := Ec_fl b
  have fd : ∀ h : Finset V → ℂ, Ec (fun S => h (fl d S)) = Ec h := Ec_fl d
  rw [fa g, fb g, fd g, fb (fun S => g (fl a S)), fd (fun S => g (fl a S)), fd (fun S => g (fl b S)), fd (fun S => g (fl a (fl b S))), fb (fun S => g (fl a S)), fa g, fb g]
  ring

lemma triple_pt (k s : ℝ) (hs : |s| ≤ 1) (hk : 0 ≤ k) (a b d : V) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (S : Finset V) :
    ‖((e S a * e S b * e S d / 8 : ℝ) : ℂ) * (F t k s S - F t k s (fl a S) - F t k s (fl b S) - F t k s (fl d S)
      + F t k s (fl a (fl b S)) + F t k s (fl a (fl d S)) + F t k s (fl b (fl d S)) - F t k s (fl a (fl b (fl d S))))
      - Complex.I * (s * K t k a b d : ℝ) * F t k s S‖ ≤
      (28 * (6 * (|M t k a S| + |M t k b S| + |M t k d S|) + 240 * k) ^ 3 + (5760 * (|M t k a S| + |M t k b S| + |M t k d S|) * k + 72000 * k ^ 2)) / 8 := by
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  set ea := e S a with hea
  set eb := e S b with heb
  set ed := e S d with hed
  have qa : ea * ea = 1 := e_sq S a
  have qb : eb * eb = 1 := e_sq S b
  have qd : ed * ed = 1 := e_sq S d
  have aa : |ea| = 1 := e_abs S a
  have ab : |eb| = 1 := e_abs S b
  have ad : |ed| = 1 := e_abs S d
  set u := U t k S with hu
  set da := -2 * ea * M t k a S with hda
  set db := -2 * eb * M t k b S with hdb
  set dd := -2 * ed * M t k d S with hdd
  set q1 := 4 * ea * eb * N t k a b S with hq1
  set q2 := 4 * ea * ed * N t k a d S with hq2
  set q3 := 4 * eb * ed * N t k b d S with hq3
  set tau := -8 * ea * eb * ed * K t k a b d with htau
  have ua : U t k (fl a S) = u + da := by rw [U_fl]; ring
  have ub : U t k (fl b S) = u + db := by rw [U_fl]; ring
  have ud : U t k (fl d S) = u + dd := by rw [U_fl]; ring
  have uab : U t k (fl a (fl b S)) = u + (da + db + q1) := by
    rw [U_fl, M_fl t k a b hab, e_fl_ne _ _ _ hab, ub]; ring
  have uad : U t k (fl a (fl d S)) = u + (da + dd + q2) := by
    rw [U_fl, M_fl t k a d had, e_fl_ne _ _ _ had, ud]; ring
  have ubd : U t k (fl b (fl d S)) = u + (db + dd + q3) := by
    rw [U_fl, M_fl t k b d hbd, e_fl_ne _ _ _ hbd, ud]; ring
  have uabd : U t k (fl a (fl b (fl d S))) = u + (da + db + dd + q1 + q2 + q3 + tau) := by
    rw [U_fl, M_fl t k a b hab, e_fl_ne _ _ _ hab, e_fl_ne _ _ _ had, ubd, M_fl t k a d had, N_fl, e_fl_ne _ _ _ hbd]; ring
  have hF : ∀ x : ℝ, ex (s * (u + x)) = ex (s * u) * ex (s * x) := fun x => by rw [← ex_add]; ring_nf
  have hmain : F t k s S - F t k s (fl a S) - F t k s (fl b S) - F t k s (fl d S)
      + F t k s (fl a (fl b S)) + F t k s (fl a (fl d S)) + F t k s (fl b (fl d S)) - F t k s (fl a (fl b (fl d S))) =
      ex (s * u) * (1 - ex (s * da) - ex (s * db) - ex (s * dd) + ex (s * (da + db + q1)) + ex (s * (da + dd + q2)) + ex (s * (db + dd + q3))
      - ex (s * (da + db + dd + q1 + q2 + q3 + tau))) := by
    unfold F
    rw [ua, ub, ud, uab, uad, ubd, uabd, hF, hF, hF, hF, hF, hF, hF]; ring
  have hN : ∀ x y, |N t k x y S| ≤ 13 * k := fun x y => by
    unfold N
    have := abs_le.1 (R_abs t x y S)
    rw [abs_mul, abs_of_nonneg hk]
    gcongr
    have p1 := mul_le_mul_of_nonneg_left this.1 hpi0.le
    have p2 := mul_le_mul_of_nonneg_left this.2 hpi0.le
    rw [abs_le]; constructor <;> linarith
  have hK : |K t k a b d| ≤ 7 * k := by
    unfold K
    have h0 := t.nn a b d
    have h3 := t.le3 a b d
    rw [abs_mul, abs_of_nonneg hk]
    gcongr
    have := mul_le_mul_of_nonneg_left h3 hpi0.le
    rw [abs_of_nonneg (by positivity)]; linarith
  set P := 2 * (|M t k a S| + |M t k b S| + |M t k d S|) with hP
  have m1 := abs_nonneg (M t k a S)
  have m2 := abs_nonneg (M t k b S)
  have m3 := abs_nonneg (M t k d S)
  have hB : 0 ≤ 60 * k := by positivity
  have hc := corner da db dd q1 q2 q3 tau s P (60 * k) hs hB
    (by rw [hda, abs_mul, abs_mul, aa]; norm_num; linarith) (by rw [hdb, abs_mul, abs_mul, ab]; norm_num; linarith) (by rw [hdd, abs_mul, abs_mul, ad]; norm_num; linarith)
    (by rw [hq1, abs_mul, abs_mul, abs_mul, aa, ab]; norm_num; linarith [hN a b]) (by rw [hq2, abs_mul, abs_mul, abs_mul, aa, ad]; norm_num; linarith [hN a d]) (by rw [hq3, abs_mul, abs_mul, abs_mul, ab, ad]; norm_num; linarith [hN b d])
    (by rw [htau, abs_mul, abs_mul, abs_mul, abs_mul, aa, ab, ad]; norm_num; linarith)
  rw [hmain]
  set Z := (1 - ex (s * da) - ex (s * db) - ex (s * dd) + ex (s * (da + db + q1)) + ex (s * (da + dd + q2)) + ex (s * (db + dd + q3))
      - ex (s * (da + db + dd + q1 + q2 + q3 + tau))) with hZ
  have hid : ((ea * eb * ed / 8 : ℝ) : ℂ) * (ex (s * u) * Z) - Complex.I * (s * K t k a b d : ℝ) * F t k s S
      = ((ea * eb * ed / 8 : ℝ) : ℂ) * ex (s * u) * (Z - Complex.I * (s * (-tau) : ℝ)) := by
    have hF0 : F t k s S = ex (s * u) := rfl
    have h1 : s * K t k a b d = (ea * eb * ed / 8) * (s * (-tau)) := by
      have : (ea * eb * ed / 8) * (s * (-tau)) = (ea * ea) * (eb * eb) * (ed * ed) * (s * K t k a b d) := by rw [htau]; ring
      rw [this, qa, qb, qd]; ring
    rw [hF0, h1]; push_cast; ring
  rw [hid, norm_mul, norm_mul, ex_norm, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, aa, ab, ad]
  have e8 : |(8:ℝ)| = 8 := by norm_num
  rw [e8]
  have : 28 * (3 * P + 4 * (60 * k)) ^ 3 + (48 * P * (60 * k) + 20 * (60 * k) ^ 2) = 28 * (6 * (|M t k a S| + |M t k b S| + |M t k d S|) + 240 * k) ^ 3 + (5760 * (|M t k a S| + |M t k b S| + |M t k d S|) * k + 72000 * k ^ 2) := by
    rw [hP]; ring
  rw [this] at hc
  linarith

/-! ### moments of M -/
lemma EM4 (η r : ℝ) (h0 : 0 < η) (hr : r * η = 1) (hn : (Fintype.card V : ℝ) ≤ 2 * r ^ 2) (hn1 : 1 ≤ (Fintype.card V : ℝ)) (a : V) :
    Er (fun S => M t (η ^ 2) a S ^ 4) ≤ 1000000 * η ^ 4 := by
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hpt : ∀ S : Finset V, M t (η ^ 2) a S ^ 4 ≤ (η ^ 8 * 27 * 1600) * Y S ^ 4 + ((η ^ 8 * 27 * 2) * Q t a S ^ 4 + η ^ 8 * 27 * 1600) := by
    intro S
    have h3 : ∀ x y z : ℝ, (x + y + z) ^ 4 ≤ 27 * (x ^ 4 + y ^ 4 + z ^ 4) := fun x y z => by
      have e1 : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
      have e2 : (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 ≤ 3 * (x ^ 4 + y ^ 4 + z ^ 4) := by nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y ^ 2 - z ^ 2), sq_nonneg (x ^ 2 - z ^ 2)]
      have e3 : ((x + y + z) ^ 2) ^ 2 ≤ (3 * (x ^ 2 + y ^ 2 + z ^ 2)) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) e1 2
      nlinarith
    have h4 := h3 (2 * Real.pi * Y S) (-(2 * Real.pi * e S a)) (Real.pi / 3 * Q t a S)
    have he : e S a ^ 4 = 1 := by have := e_sq S a; calc e S a ^ 4 = (e S a * e S a) ^ 2 := by ring
      _ = 1 := by rw [this]; norm_num
    have p4 : Real.pi ^ 4 ≤ 100 := by
      calc Real.pi ^ 4 ≤ 3.15 ^ 4 := pow_le_pow_left₀ hpi0.le hpi.le 4
        _ ≤ 100 := by norm_num
    have h5 : M t (η ^ 2) a S ^ 4 = η ^ 8 * (2 * Real.pi * Y S + -(2 * Real.pi * e S a) + Real.pi / 3 * Q t a S) ^ 4 := by unfold M; ring
    rw [h5]
    have h6 : (2 * Real.pi * Y S) ^ 4 + (-(2 * Real.pi * e S a)) ^ 4 + (Real.pi / 3 * Q t a S) ^ 4 ≤ 1600 * Y S ^ 4 + 1600 + 2 * Q t a S ^ 4 := by
      have e1 : (2 * Real.pi * Y S) ^ 4 = 16 * Real.pi ^ 4 * Y S ^ 4 := by ring
      have e2 : (-(2 * Real.pi * e S a)) ^ 4 = 16 * Real.pi ^ 4 * e S a ^ 4 := by ring
      have e3 : (Real.pi / 3 * Q t a S) ^ 4 = Real.pi ^ 4 / 81 * Q t a S ^ 4 := by ring
      rw [e1, e2, e3, he]
      have y4 : 0 ≤ Y S ^ 4 := by positivity
      have q4 : 0 ≤ Q t a S ^ 4 := by positivity
      have := mul_le_mul_of_nonneg_right p4 y4
      have := mul_le_mul_of_nonneg_right p4 q4
      linarith
    have h8 : 0 ≤ η ^ 8 := by positivity
    calc η ^ 8 * (2 * Real.pi * Y S + -(2 * Real.pi * e S a) + Real.pi / 3 * Q t a S) ^ 4
        ≤ η ^ 8 * (27 * (1600 * Y S ^ 4 + 1600 + 2 * Q t a S ^ 4)) := mul_le_mul_of_nonneg_left (by linarith) h8
      _ = _ := by ring
  refine (Er_mono _ _ hpt).trans ?_
  rw [Er_add, Er_add, Er_mul, Er_mul, Er_const]
  have h1 := EY4 (V := V)
  have h2 := EQ4 t a
  have h8 : 0 ≤ η ^ 8 := by positivity
  set m := (Fintype.card V : ℝ)
  have hm2 : m ^ 2 ≤ (2 * r ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hn 2
  have hre : η ^ 8 * (2 * r ^ 2) ^ 2 = 4 * η ^ 4 := by
    have : η ^ 8 * (2 * r ^ 2) ^ 2 = 4 * η ^ 4 * (r * η) ^ 4 := by ring
    rw [this, hr]; ring
  have h3 : η ^ 8 * m ^ 2 ≤ 4 * η ^ 4 := hre ▸ mul_le_mul_of_nonneg_left hm2 h8
  have h4 : η ^ 8 * 1 ≤ η ^ 8 * m ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) h8
  have h5 := mul_le_mul_of_nonneg_left h1 h8
  have h6 := mul_le_mul_of_nonneg_left h2 h8
  nlinarith

lemma EM2 (η r : ℝ) (h0 : 0 < η) (hr : r * η = 1) (hn : (Fintype.card V : ℝ) ≤ 2 * r ^ 2) (hn1 : 1 ≤ (Fintype.card V : ℝ)) (a : V) :
    Er (fun S => M t (η ^ 2) a S ^ 2) ≤ 1000000 * η ^ 2 := by
  have h := EM4 t η r h0 hr hn hn1 a
  have hpt : ∀ S : Finset V, M t (η ^ 2) a S ^ 2 ≤ (r ^ 2 / 2) * M t (η ^ 2) a S ^ 4 + η ^ 2 / 2 := fun S => by
    set m := M t (η ^ 2) a S
    have : (r * m ^ 2 - η) ^ 2 = r ^ 2 * m ^ 4 - 2 * (r * η) * m ^ 2 + η ^ 2 := by ring
    rw [hr] at this
    nlinarith [sq_nonneg (r * m ^ 2 - η)]
  refine (Er_mono _ _ hpt).trans ?_
  rw [Er_add, Er_mul, Er_const]
  have h1 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ r ^ 2 / 2)
  have e1 : r ^ 2 / 2 * (1000000 * η ^ 4) = 500000 * η ^ 2 := by
    have : r ^ 2 / 2 * (1000000 * η ^ 4) = 500000 * η ^ 2 * (r * η) ^ 2 := by ring
    rw [this, hr]; ring
  nlinarith [sq_nonneg η]

lemma EM3 (η r : ℝ) (h0 : 0 < η) (hr : r * η = 1) (hn : (Fintype.card V : ℝ) ≤ 2 * r ^ 2) (hn1 : 1 ≤ (Fintype.card V : ℝ)) (a : V) :
    Er (fun S => |M t (η ^ 2) a S| ^ 3) ≤ 1000000 * η ^ 3 := by
  have h := EM4 t η r h0 hr hn hn1 a
  have h2 := EM2 t η r h0 hr hn hn1 a
  have hr0 : 0 < r := by by_contra hh; nlinarith
  have hpt : ∀ S : Finset V, |M t (η ^ 2) a S| ^ 3 ≤ (r / 2) * M t (η ^ 2) a S ^ 4 + (η / 2) * M t (η ^ 2) a S ^ 2 := fun S => by
    set m := M t (η ^ 2) a S
    have e4 : m ^ 4 = |m| ^ 4 := by rw [show m ^ 4 = (m ^ 2) ^ 2 by ring, ← sq_abs m]; ring
    have e2 : m ^ 2 = |m| ^ 2 := (sq_abs m).symm
    rw [e4, e2]
    set x := |m|
    have : r * x ^ 4 - 2 * x ^ 3 + η * x ^ 2 = r * x ^ 2 * (x - η) ^ 2 + (r * η - 1) * (2 * x ^ 3 - η * x ^ 2) := by ring
    rw [hr] at this
    have h5 : 0 ≤ r * x ^ 2 * (x - η) ^ 2 := by positivity
    linarith
  refine (Er_mono _ _ hpt).trans ?_
  rw [Er_add, Er_mul, Er_mul]
  have h1 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ r / 2)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ η / 2)
  have e1 : r / 2 * (1000000 * η ^ 4) = 500000 * η ^ 3 := by
    have : r / 2 * (1000000 * η ^ 4) = 500000 * η ^ 3 * (r * η) := by ring
    rw [this, hr]; ring
  nlinarith

lemma EM1 (η r : ℝ) (h0 : 0 < η) (hr : r * η = 1) (hn : (Fintype.card V : ℝ) ≤ 2 * r ^ 2) (hn1 : 1 ≤ (Fintype.card V : ℝ)) (a : V) :
    Er (fun S => |M t (η ^ 2) a S|) ≤ 1000000 * η := by
  have h2 := EM2 t η r h0 hr hn hn1 a
  have hr0 : 0 < r := by by_contra hh; nlinarith
  have hpt : ∀ S : Finset V, |M t (η ^ 2) a S| ≤ (r / 2) * M t (η ^ 2) a S ^ 2 + η / 2 := fun S => by
    set m := M t (η ^ 2) a S
    rw [← sq_abs m]
    set x := |m|
    have : r * x ^ 2 - 2 * x + η = r * (x - η) ^ 2 + (r * η - 1) * (2 * x - η) := by ring
    rw [hr] at this
    have h5 : 0 ≤ r * (x - η) ^ 2 := by positivity
    linarith
  refine (Er_mono _ _ hpt).trans ?_
  rw [Er_add, Er_mul, Er_const]
  have h1 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ r / 2)
  have e1 : r / 2 * (1000000 * η ^ 2) = 500000 * η := by
    have : r / 2 * (1000000 * η ^ 2) = 500000 * η * (r * η) := by ring
    rw [this, hr]; ring
  nlinarith

noncomputable def phi (k s : ℝ) : ℂ := Ec (F t k s)

lemma triple (η r s : ℝ) (hs : |s| ≤ 1) (h0 : 0 < η) (h1 : η ≤ 1) (hr : r * η = 1) (hn : (Fintype.card V : ℝ) ≤ 2 * r ^ 2) (hn1 : 1 ≤ (Fintype.card V : ℝ))
    (a b d : V) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ‖Ec (fun S => ((e S a * e S b * e S d : ℝ) : ℂ) * F t (η ^ 2) s S)‖ ≤ 7 * η ^ 2 * ‖phi t (η ^ 2) s‖ + 200000000000 * η ^ 3 := by
  have hk : 0 ≤ η ^ 2 := sq_nonneg η
  rw [triple_avg t _ _ a b d hab had hbd]
  set A : Finset V → ℂ := fun S => ((e S a * e S b * e S d / 8 : ℝ) : ℂ) * (F t (η ^ 2) s S - F t (η ^ 2) s (fl a S) - F t (η ^ 2) s (fl b S) - F t (η ^ 2) s (fl d S)
      + F t (η ^ 2) s (fl a (fl b S)) + F t (η ^ 2) s (fl a (fl d S)) + F t (η ^ 2) s (fl b (fl d S)) - F t (η ^ 2) s (fl a (fl b (fl d S)))) with hA
  set c : ℂ := Complex.I * (s * K t (η ^ 2) a b d : ℝ) with hc
  have e1 : Ec A = Ec (fun S => A S - c * F t (η ^ 2) s S) + c * phi t (η ^ 2) s := by
    rw [Ec_sub, Ec_mul]; unfold phi; ring
  rw [e1]
  have hcn : ‖c‖ ≤ 7 * η ^ 2 := by
    rw [hc, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hK : |K t (η ^ 2) a b d| ≤ 7 * η ^ 2 := by
      unfold K
      have hpi := Real.pi_lt_d2
      have hpi0 := Real.pi_pos
      have h0 := t.nn a b d
      have h3 := t.le3 a b d
      rw [abs_mul, abs_of_nonneg hk]
      gcongr
      have := mul_le_mul_of_nonneg_left h3 hpi0.le
      rw [abs_of_nonneg (by positivity)]; linarith
    calc |s| * |K t (η ^ 2) a b d| ≤ 1 * (7 * η ^ 2) := mul_le_mul hs hK (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hE : ‖Ec (fun S => A S - c * F t (η ^ 2) s S)‖ ≤ 200000000000 * η ^ 3 := by
    refine (Ec_norm _).trans ?_
    have hpt : ∀ S : Finset V, ‖A S - c * F t (η ^ 2) s S‖ ≤
        50000 * (|M t (η ^ 2) a S| ^ 3 + (|M t (η ^ 2) b S| ^ 3 + |M t (η ^ 2) d S| ^ 3)) + (720 * η ^ 2 * (|M t (η ^ 2) a S| + (|M t (η ^ 2) b S| + |M t (η ^ 2) d S|)) + 200000000 * η ^ 3) := by
      intro S
      refine (triple_pt t (η ^ 2) s hs hk a b d hab had hbd S).trans ?_
      set x := |M t (η ^ 2) a S|
      set y := |M t (η ^ 2) b S|
      set z := |M t (η ^ 2) d S|
      have hx : 0 ≤ x := abs_nonneg _
      have hy : 0 ≤ y := abs_nonneg _
      have hz : 0 ≤ z := abs_nonneg _
      have c2 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → (u + v) ^ 3 ≤ 4 * (u ^ 3 + v ^ 3) := fun u v hu hv => by
        nlinarith [mul_nonneg (add_nonneg hu hv) (sq_nonneg (u - v))]
      have c3 : (x + y + z) ^ 3 ≤ 16 * (x ^ 3 + y ^ 3 + z ^ 3) := by
        have := c2 (x + y) z (by positivity) hz
        have := c2 x y hx hy
        have : 0 ≤ z ^ 3 := by positivity
        linarith
      have c4 := c2 (6 * (x + y + z)) (240 * η ^ 2) (by positivity) (by positivity)
      have p3 : 0 < η ^ 3 := by positivity
      have p6 : η ^ 6 ≤ η ^ 3 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
      have p4 : η ^ 4 ≤ η ^ 3 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
      have e6 : (240 * η ^ 2) ^ 3 = 13824000 * η ^ 6 := by ring
      have e7 : (6 * (x + y + z)) ^ 3 = 216 * (x + y + z) ^ 3 := by ring
      have e8 : (η ^ 2) ^ 2 = η ^ 4 := by ring
      rw [e6, e7] at c4
      rw [e8]
      have x3 : 0 ≤ x ^ 3 := by positivity
      have y3 : 0 ≤ y ^ 3 := by positivity
      have z3 : 0 ≤ z ^ 3 := by positivity
      have e9 : 5760 * (x + y + z) * η ^ 2 / 8 = 720 * η ^ 2 * (x + (y + z)) := by ring
      have c5 : 28 * (6 * (x + y + z) + 240 * η ^ 2) ^ 3 / 8 ≤ 50000 * (x ^ 3 + (y ^ 3 + z ^ 3)) + 193536000 * η ^ 6 := by
        generalize (6 * (x + y + z) + 240 * η ^ 2) ^ 3 = A1 at c4 ⊢
        generalize (x + y + z) ^ 3 = A2 at c3 c4
        linarith
      rw [add_div, add_div, e9]
      linarith
    refine (Er_mono _ _ hpt).trans ?_
    rw [Er_add, Er_mul, Er_add, Er_add, Er_add, Er_mul, Er_add, Er_add, Er_const]
    have a1 := EM3 t η r h0 hr hn hn1 a
    have a2 := EM3 t η r h0 hr hn hn1 b
    have a3 := EM3 t η r h0 hr hn hn1 d
    have b1 := mul_le_mul_of_nonneg_left (EM1 t η r h0 hr hn hn1 a) hk
    have b2 := mul_le_mul_of_nonneg_left (EM1 t η r h0 hr hn hn1 b) hk
    have b3 := mul_le_mul_of_nonneg_left (EM1 t η r h0 hr hn hn1 d) hk
    have p3 : 0 < η ^ 3 := by positivity
    have e9 : η ^ 2 * (1000000 * η) = 1000000 * η ^ 3 := by ring
    rw [e9] at b1 b2 b3
    linarith
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have := mul_le_mul_of_nonneg_right hcn (norm_nonneg (phi t (η ^ 2) s))
  linarith

lemma EGF (η r s : ℝ) (hs : |s| ≤ 1) (h0 : 0 < η) (h1 : η ≤ 1) (hr : r * η = 1) (hn : (Fintype.card V : ℝ) ≤ 2 * r ^ 2) (hn1 : 1 ≤ (Fintype.card V : ℝ)) :
    η ^ 2 * ‖Ec (fun S => (G t S : ℂ) * F t (η ^ 2) s S)‖ ≤ 84 * ‖phi t (η ^ 2) s‖ + 2400000000000 * η := by
  have e1 : (fun S => (G t S : ℂ) * F t (η ^ 2) s S) = fun S => ∑ a, ∑ b, ∑ d, (t.c a b d : ℂ) * (((e S a * e S b * e S d : ℝ) : ℂ) * F t (η ^ 2) s S) := by
    funext S
    unfold G Q R
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun d _ => ?_
    ring
  have e2 : Ec (fun S => (G t S : ℂ) * F t (η ^ 2) s S) = ∑ a, ∑ b, ∑ d, (t.c a b d : ℂ) * Ec (fun S => ((e S a * e S b * e S d : ℝ) : ℂ) * F t (η ^ 2) s S) := by
    rw [e1]
    simp only [Ec_sum, Ec_mul]
  set B := 7 * η ^ 2 * ‖phi t (η ^ 2) s‖ + 200000000000 * η ^ 3 with hB
  have hB0 : 0 ≤ B := by positivity
  have e3 : ‖Ec (fun S => (G t S : ℂ) * F t (η ^ 2) s S)‖ ≤ ∑ a : V, ∑ b : V, ∑ d : V, t.c a b d * B := by
    rw [e2]
    refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => (norm_sum_le _ _).trans (sum_le_sum fun b _ => (norm_sum_le _ _).trans (sum_le_sum fun d _ => ?_)))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (t.nn a b d)]
    by_cases hab : a = b
    · subst hab; rw [t.d1]; simp
    by_cases had : a = d
    · subst had; rw [t.d3]; simp
    by_cases hbd : b = d
    · subst hbd; rw [t.d2]; simp
    exact mul_le_mul_of_nonneg_left (triple t η r s hs h0 h1 hr hn hn1 a b d hab had hbd) (t.nn a b d)
  have e4 : ∑ a : V, ∑ b : V, ∑ d : V, t.c a b d * B ≤ (Fintype.card V : ℝ) ^ 2 * (3 * B) := by
    calc ∑ a : V, ∑ b : V, ∑ d : V, t.c a b d * B ≤ ∑ a : V, ∑ b : V, 3 * B := by
          refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
          rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (t.rowle a b) hB0
      _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul]; ring
  set m := (Fintype.card V : ℝ)
  have hm2 : m ^ 2 ≤ (2 * r ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hn 2
  have hk : 0 ≤ η ^ 2 := sq_nonneg η
  have e5 : ‖Ec (fun S => (G t S : ℂ) * F t (η ^ 2) s S)‖ ≤ (2 * r ^ 2) ^ 2 * (3 * B) :=
    (e3.trans e4).trans (mul_le_mul_of_nonneg_right hm2 (by positivity))
  have e6 := mul_le_mul_of_nonneg_left e5 hk
  refine e6.trans (le_of_eq ?_)
  rw [hB]
  have : η ^ 2 * ((2 * r ^ 2) ^ 2 * (3 * (7 * η ^ 2 * ‖phi t (η ^ 2) s‖ + 200000000000 * η ^ 3))) = (r * η) ^ 4 * (84 * ‖phi t (η ^ 2) s‖ + 2400000000000 * η) := by ring
  rw [this, hr]; ring

lemma EYF (η r s : ℝ) (hs : |s| ≤ 1) (h0 : 0 < η) (hr : r * η = 1) (hk1 : η ^ 2 * ((Fintype.card V : ℝ) - 1) = 1) (hn : (Fintype.card V : ℝ) ≤ 2 * r ^ 2) (hn1 : 1 ≤ (Fintype.card V : ℝ)) :
    η ^ 2 * ‖Ec (fun S => ((Y S ^ 2 : ℝ) : ℂ) * F t (η ^ 2) s S)‖ ≤ 2 * ‖phi t (η ^ 2) s‖ + 20000000 * η := by
  have hr0 : 0 < r := by by_contra hh; nlinarith
  have hk : 0 ≤ η ^ 2 := sq_nonneg η
  set k := η ^ 2 with hkd
  set A := Ec (fun S => ((Y S ^ 2 : ℝ) : ℂ) * F t k s S) with hA
  set m := (Fintype.card V : ℝ) with hm
  have e1 : A = ∑ a : V, Ec (fun S => (e S a : ℂ) * ((Y S : ℂ) * F t k s S)) := by
    rw [hA, ← Ec_sum]
    congr 1; funext S
    rw [← sum_mul, sq]
    have : ((Y S * Y S : ℝ) : ℂ) = (∑ i, (e S i : ℂ)) * (Y S : ℂ) := by
      push_cast; congr 1; unfold Y; push_cast; rfl
    rw [this]; ring
  set x : V → Finset V → ℝ := fun a S => -2 * (s * e S a * M t k a S) with hx
  set ρ : V → Finset V → ℂ := fun a S => ex (x a S) - 1 - Complex.I * (x a S : ℝ) with hρ
  set Er1 : V → Finset V → ℂ := fun a S => ((e S a * Y S / 2 : ℝ) : ℂ) * (ρ a S * F t k s S) with hEr1
  have e2 : ∀ a : V, Ec (fun S => (e S a : ℂ) * ((Y S : ℂ) * F t k s S)) = phi t k s + Ec (fun S => Complex.I * (s : ℂ) * (((Y S * M t k a S : ℝ) : ℂ) * F t k s S)) - Ec (Er1 a) := by
    intro a
    rw [Ec_e]
    have hf : Ec (fun S => F t k s (fl a S)) = phi t k s := Ec_fl a (F t k s)
    rw [← hf, ← Ec_add, ← Ec_sub]
    congr 1; funext S
    have hF : F t k s (fl a S) = F t k s S * ex (x a S) := by
      unfold F; rw [← ex_add, U_fl]; congr 1; simp only [hx]; ring
    have he : (e S a : ℂ) * (e S a : ℂ) = 1 := by have := e_sq S a; exact_mod_cast this
    have hex : ex (x a S) = ρ a S + 1 + Complex.I * (x a S : ℝ) := by simp only [hρ]; ring
    simp only [hEr1]
    rw [hF, Y_fl, hex]
    simp only [hx]
    push_cast
    linear_combination (F t k s S * (ρ a S + 1 + Complex.I * (-2 * (s * e S a * M t k a S))) + F t k s S * Complex.I * s * Y S * M t k a S) * he
  have e3 : A * (1 - Complex.I * (s * (2 * Real.pi) : ℝ)) = (m : ℂ) * phi t k s + Ec (fun S => Complex.I * ((s * k * Real.pi : ℝ) : ℂ) * (((Y S * (Y S ^ 2 - m) : ℝ) : ℂ) * F t k s S)) - ∑ a : V, Ec (Er1 a) := by
    have h1 : A = (m : ℂ) * phi t k s + Ec (fun S => ∑ a : V, Complex.I * (s : ℂ) * (((Y S * M t k a S : ℝ) : ℂ) * F t k s S)) - ∑ a : V, Ec (Er1 a) := by
      rw [e1, sum_congr rfl fun a _ => e2 a, sum_sub_distrib, sum_add_distrib, Ec_sum]
      congr 2
      rw [sum_const, card_univ, nsmul_eq_mul, hm]; push_cast; rfl
    have h2 : (fun S => ∑ a : V, Complex.I * (s : ℂ) * (((Y S * M t k a S : ℝ) : ℂ) * F t k s S)) = fun S => Complex.I * (s * (2 * Real.pi) : ℝ) * (((Y S ^ 2 : ℝ) : ℂ) * F t k s S) + Complex.I * ((s * k * Real.pi : ℝ) : ℂ) * (((Y S * (Y S ^ 2 - m) : ℝ) : ℂ) * F t k s S) := by
      funext S
      have hM : ∑ a : V, M t k a S = 2 * Real.pi * Y S + k * Real.pi * (Y S ^ 2 - m) := by
        unfold M
        rw [← sum_mul, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sumQ]
        have : ∑ a : V, e S a = Y S := rfl
        rw [this, sum_const, card_univ, nsmul_eq_mul]
        linear_combination (2 * Real.pi * Y S) * hk1
      rw [← mul_sum, ← sum_mul]
      have : ∑ a : V, ((Y S * M t k a S : ℝ) : ℂ) = ((Y S * ∑ a : V, M t k a S : ℝ) : ℂ) := by rw [mul_sum]; push_cast; rfl
      rw [this, hM]; push_cast; ring
    rw [h2, Ec_add, Ec_mul] at h1
    rw [← hA] at h1
    linear_combination h1
  -- errors
  have y4 := EY4 (V := V)
  have y2 := EY2 (V := V)
  rw [← hm] at y4 y2
  have hr2 : r ^ 2 * η ^ 2 = 1 := by rw [← mul_pow, hr, one_pow]
  have hmm : m ^ 2 ≤ 4 * r ^ 4 := by
    have := pow_le_pow_left₀ (by linarith : 0 ≤ m) hn 2
    linarith [this, (by ring : (2 * r ^ 2) ^ 2 = 4 * r ^ 4)]
  have b1 : ‖Ec (fun S => Complex.I * ((s * k * Real.pi : ℝ) : ℂ) * (((Y S * (Y S ^ 2 - m) : ℝ) : ℂ) * F t k s S))‖ ≤ 4 * k * (10 * r ^ 3) := by
    refine (Ec_norm _).trans ?_
    have hpt : ∀ S : Finset V, ‖Complex.I * ((s * k * Real.pi : ℝ) : ℂ) * (((Y S * (Y S ^ 2 - m) : ℝ) : ℂ) * F t k s S)‖ ≤ (4 * k) * ((η / 2) * Y S ^ 4 + ((r / 2 + m * η / 2) * Y S ^ 2 + m * r / 2)) := by
      intro S
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, F_norm, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · rw [abs_mul, abs_mul, abs_of_nonneg hk, abs_of_pos Real.pi_pos]
        have hpi := Real.pi_lt_d2
        have hpi0 := Real.pi_pos
        have : |s| * k ≤ k := by nlinarith [abs_nonneg s]
        nlinarith [abs_nonneg s]
      · rw [abs_mul]
        have h5 : |Y S ^ 2 - m| ≤ |Y S| ^ 2 + m := by
          rw [sq_abs, abs_le]; constructor <;> nlinarith [sq_nonneg (Y S)]
        have e4 : Y S ^ 4 = |Y S| ^ 4 := by rw [show Y S ^ 4 = (Y S ^ 2) ^ 2 by ring, ← sq_abs (Y S)]; ring
        rw [e4, ← sq_abs (Y S)]
        rw [sq_abs, ← sq_abs (Y S)] at h5
        have hy := abs_nonneg (Y S)
        set y := |Y S|
        have i1 : y ^ 3 ≤ η / 2 * y ^ 4 + r / 2 * y ^ 2 := by
          have : η * y ^ 4 - 2 * y ^ 3 + r * y ^ 2 = η * y ^ 2 * (y - r) ^ 2 + (r * η - 1) * (2 * y ^ 3 - r * y ^ 2) := by ring
          rw [hr] at this
          have : 0 ≤ η * y ^ 2 * (y - r) ^ 2 := by positivity
          linarith
        have i2 : y ≤ η / 2 * y ^ 2 + r / 2 := by
          have : η * y ^ 2 - 2 * y + r = η * (y - r) ^ 2 + (r * η - 1) * (2 * y - r) := by ring
          rw [hr] at this
          have : 0 ≤ η * (y - r) ^ 2 := by positivity
          linarith
        have i3 := mul_le_mul_of_nonneg_left i2 (by linarith : 0 ≤ m)
        have i4 := mul_le_mul_of_nonneg_left h5 hy
        nlinarith
    refine (Er_mono _ _ hpt).trans ?_
    rw [Er_mul, Er_add, Er_mul, Er_add, Er_mul, Er_const, y2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have j1 : η / 2 * Er (fun S : Finset V => Y S ^ 4) ≤ η / 2 * (12 * r ^ 4) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have j2 : η / 2 * (12 * r ^ 4) = 6 * r ^ 3 := by
      have : η / 2 * (12 * r ^ 4) = 6 * r ^ 3 * (r * η) := by ring
      rw [this, hr]; ring
    have j3 : r * m ≤ 2 * r ^ 3 := by have := mul_le_mul_of_nonneg_left hn hr0.le; linarith [(by ring : r * (2 * r ^ 2) = 2 * r ^ 3)]
    have j4 : η * m ^ 2 ≤ 4 * r ^ 3 := by
      have h5 := mul_le_mul_of_nonneg_left hmm h0.le
      have : η * (4 * r ^ 4) = 4 * r ^ 3 * (r * η) := by ring
      rw [this, hr] at h5; linarith
    nlinarith
  have b2 : ∀ a : V, ‖Ec (Er1 a)‖ ≤ 6000000 * η := by
    intro a
    refine (Ec_norm _).trans ?_
    have hpt : ∀ S : Finset V, ‖Er1 a S‖ ≤ (3 * r ^ 3) * M t k a S ^ 4 + (3 * η ^ 3) * Y S ^ 2 := by
      intro S
      simp only [hEr1]
      rw [norm_mul, norm_mul, F_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, e_abs, one_mul]
      have h1 : ‖ρ a S‖ ≤ 12 * M t k a S ^ 2 := by
        simp only [hρ]
        refine (taylor2 (x a S)).trans ?_
        have hs2 : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
        have : x a S ^ 2 = 4 * s ^ 2 * (e S a * e S a) * M t k a S ^ 2 := by simp only [hx]; ring
        rw [this, e_sq]
        nlinarith [sq_nonneg (M t k a S)]
      have e8 : |(2:ℝ)| = 2 := by norm_num
      rw [e8]
      have hy := abs_nonneg (Y S)
      have h2 : |Y S| / 2 * ‖ρ a S‖ ≤ |Y S| / 2 * (12 * M t k a S ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
      refine h2.trans ?_
      rw [← sq_abs (Y S)]
      set y := |Y S|
      set q := M t k a S ^ 2
      have e4 : M t k a S ^ 4 = q ^ 2 := by simp only [q]; ring
      rw [e4]
      have hq : 0 ≤ q := sq_nonneg _
      have r3 : r ^ 3 * η ^ 3 = 1 := by rw [← mul_pow, hr, one_pow]
      have : r ^ 3 * q ^ 2 - 2 * q * y + η ^ 3 * y ^ 2 = r ^ 3 * (q - η ^ 3 * y) ^ 2 + (r ^ 3 * η ^ 3 - 1) * (2 * q * y - η ^ 3 * y ^ 2) := by ring
      rw [r3] at this
      have : 0 ≤ r ^ 3 * (q - η ^ 3 * y) ^ 2 := by positivity
      nlinarith
    refine (Er_mono _ _ hpt).trans ?_
    rw [Er_add, Er_mul, Er_mul, y2]
    have g4 := mul_le_mul_of_nonneg_left (EM4 t η r h0 hr hn hn1 a) (by positivity : 0 ≤ 3 * r ^ 3)
    have j1 : 3 * r ^ 3 * (1000000 * η ^ 4) = 3000000 * η := by
      have : 3 * r ^ 3 * (1000000 * η ^ 4) = 3000000 * η * (r * η) ^ 3 := by ring
      rw [this, hr]; ring
    have j2 : 3 * η ^ 3 * m ≤ 6 * η := by
      have h5 := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 3 * η ^ 3)
      have : 3 * η ^ 3 * (2 * r ^ 2) = 6 * η * (r * η) ^ 2 := by ring
      rw [this, hr] at h5; linarith
    linarith
  have b3 : ‖∑ a : V, Ec (Er1 a)‖ ≤ 2 * r ^ 2 * (6000000 * η) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => b2 a).trans ?_)
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  have hone : ‖A‖ ≤ ‖A * (1 - Complex.I * (s * (2 * Real.pi) : ℝ))‖ := by
    rw [norm_mul]
    have : 1 ≤ ‖(1 - Complex.I * (s * (2 * Real.pi) : ℝ) : ℂ)‖ := by
      have h := Complex.abs_re_le_norm (1 - Complex.I * (s * (2 * Real.pi) : ℝ) : ℂ)
      have h2 : (1 - Complex.I * (s * (2 * Real.pi) : ℝ) : ℂ).re = 1 := by
        rw [Complex.sub_re, Complex.mul_re]; simp
      rw [h2] at h; simpa using h
    nlinarith [norm_nonneg A]
  rw [e3] at hone
  have hfin : ‖A‖ ≤ m * ‖phi t k s‖ + 4 * k * (10 * r ^ 3) + 2 * r ^ 2 * (6000000 * η) := by
    refine hone.trans ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ b1)) b3))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h7 := mul_le_mul_of_nonneg_left hfin hk
  have h8 : k * m ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hn hk
    rw [hkd] at this ⊢
    linarith [(by linear_combination 2 * hr2 : η ^ 2 * (2 * r ^ 2) = 2)]
  have h9 : k * (4 * k * (10 * r ^ 3)) = 40 * η := by
    have : k * (4 * k * (10 * r ^ 3)) = 40 * η * (r * η) ^ 3 := by rw [hkd]; ring
    rw [this, hr]; ring
  have h10 : k * (2 * r ^ 2 * (6000000 * η)) = 12000000 * η := by
    have : k * (2 * r ^ 2 * (6000000 * η)) = 12000000 * η * (r * η) ^ 2 := by rw [hkd]; ring
    rw [this, hr]; ring
  have h11 := mul_le_mul_of_nonneg_right h8 (norm_nonneg (phi t k s))
  nlinarith

/-! ### the differential inequality -/
lemma phi_zero (k : ℝ) : phi t k 0 = 1 := by
  unfold phi F Ec
  simp only [zero_mul, ex_zero, sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, mul_one]
  push_cast; field_simp

lemma phi_deriv (k s : ℝ) : HasDerivAt (phi t k) (Ec (fun S => Complex.I * ((U t k S : ℂ) * F t k s S))) s := by
  unfold phi Ec
  refine HasDerivAt.div_const (HasDerivAt.fun_sum fun S _ => ?_) _
  unfold F ex
  have h1 : HasDerivAt (fun s : ℝ => ((s * U t k S : ℝ) : ℂ)) (U t k S : ℂ) s := by
    have := ((hasDerivAt_id s).mul_const (U t k S)).ofReal_comp
    simpa using this
  have h2 := (h1.const_mul Complex.I).cexp
  refine h2.congr_deriv ?_
  ring

lemma phi_bound (η r s : ℝ) (hs : |s| ≤ 1) (h0 : 0 < η) (h1 : η ≤ 1) (hr : r * η = 1) (hk1 : η ^ 2 * ((Fintype.card V : ℝ) - 1) = 1) (hn : (Fintype.card V : ℝ) ≤ 2 * r ^ 2) (hn1 : 1 ≤ (Fintype.card V : ℝ)) :
    ‖Ec (fun S => Complex.I * ((U t (η ^ 2) S : ℂ) * F t (η ^ 2) s S))‖ ≤ 40 * ‖phi t (η ^ 2) s‖ + 1000000000000 * η := by
  have e1 : Ec (fun S => Complex.I * ((U t (η ^ 2) S : ℂ) * F t (η ^ 2) s S)) = Complex.I * ((Real.pi : ℂ) * ((η ^ 2 : ℝ) : ℂ) * Ec (fun S => ((Y S ^ 2 : ℝ) : ℂ) * F t (η ^ 2) s S) + ((Real.pi / 9 : ℝ) : ℂ) * ((η ^ 2 : ℝ) : ℂ) * Ec (fun S => (G t S : ℂ) * F t (η ^ 2) s S)) := by
    rw [Ec_mul]
    congr 1
    rw [← Ec_mul, ← Ec_mul]
    refine Eq.trans ?_ (Ec_add (fun S => (Real.pi : ℂ) * ((η ^ 2 : ℝ) : ℂ) * (((Y S ^ 2 : ℝ) : ℂ) * F t (η ^ 2) s S)) (fun S => ((Real.pi / 9 : ℝ) : ℂ) * ((η ^ 2 : ℝ) : ℂ) * ((G t S : ℂ) * F t (η ^ 2) s S)))
    congr 1; funext S; unfold U; push_cast; ring
  rw [e1, norm_mul, Complex.norm_I, one_mul]
  refine (norm_add_le _ _).trans ?_
  have a1 := EYF t η r s hs h0 hr hk1 hn hn1
  have a2 := EGF t η r s hs h0 h1 hr hn hn1
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg η), abs_of_pos (by positivity : 0 < Real.pi / 9)]
  rw [mul_assoc, mul_assoc]
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hp := norm_nonneg (phi t (η ^ 2) s)
  have c1 : Real.pi * (η ^ 2 * ‖Ec (fun S => ((Y S ^ 2 : ℝ) : ℂ) * F t (η ^ 2) s S)‖) ≤ 3.15 * (2 * ‖phi t (η ^ 2) s‖ + 20000000 * η) :=
    mul_le_mul hpi.le a1 (by positivity) (by norm_num)
  have c2 : Real.pi / 9 * (η ^ 2 * ‖Ec (fun S => (G t S : ℂ) * F t (η ^ 2) s S)‖) ≤ 0.35 * (84 * ‖phi t (η ^ 2) s‖ + 2400000000000 * η) :=
    mul_le_mul (by linarith) a2 (by positivity) (by norm_num)
  linarith

theorem phi_lower (η r : ℝ) (h0 : 0 < η) (h1 : η ≤ 1) (hr : r * η = 1) (hk1 : η ^ 2 * ((Fintype.card V : ℝ) - 1) = 1) (hn : (Fintype.card V : ℝ) ≤ 2 * r ^ 2) (hn1 : 1 ≤ (Fintype.card V : ℝ)) :
    Real.exp (-40) - 1000000000000 * η ≤ ‖phi t (η ^ 2) 1‖ := by
  set f : ℝ → ℂ := fun x => phi t (η ^ 2) (1 - x) with hf
  set f' : ℝ → ℂ := fun x => -Ec (fun S => Complex.I * ((U t (η ^ 2) S : ℂ) * F t (η ^ 2) (1 - x) S)) with hf'
  have hd : ∀ x, HasDerivAt f (f' x) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by simpa using (hasDerivAt_id x).const_sub 1
    have := (phi_deriv t (η ^ 2) (1 - x)).scomp x h1
    simpa [hf, hf', Function.comp_def] using this
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := ‖phi t (η ^ 2) 1‖) (K := 40) (ε := 1000000000000 * η) (a := 0) (b := 1)
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => (hd x).hasDerivWithinAt) (by simp [hf])
    (fun x hx => by
      simp only [hf', norm_neg, hf]
      exact phi_bound t η r (1 - x) (abs_le.2 ⟨by linarith [hx.1, hx.2], by linarith [hx.1]⟩) h0 h1 hr hk1 hn hn1) 1 (by norm_num)
  rw [gronwallBound_of_K_ne_0 (by norm_num)] at hg
  simp only [hf, sub_self, phi_zero, norm_one, sub_zero, mul_one] at hg
  have he : Real.exp (-40) * Real.exp 40 = 1 := by rw [← Real.exp_add]; simp
  have hp : 0 < Real.exp (-40) := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_left hg hp.le
  have h3 : Real.exp (-40) * (‖phi t (η ^ 2) 1‖ * Real.exp 40 + 1000000000000 * η / 40 * (Real.exp 40 - 1)) = ‖phi t (η ^ 2) 1‖ * (Real.exp (-40) * Real.exp 40) + 1000000000000 * η / 40 * (Real.exp (-40) * Real.exp 40 - Real.exp (-40)) := by ring
  rw [h3, he] at h2
  nlinarith [mul_pos h0 hp]

/-! ### the abstract contradiction -/
noncomputable def P (X : Finset V → ℤ) (x : ℤ) : ℝ := Er (fun S => if X S = x then 1 else 0)
noncomputable def nd (u : ℝ) : ℝ := Real.exp (-(u ^ 2) / 2) / Real.sqrt (2 * Real.pi)

lemma nd_lip (u v : ℝ) : |nd u - nd v| ≤ |u - v| := by
  have hs : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.2 (by have := Real.pi_gt_three; linarith)
  have hd : ∀ x, HasDerivAt nd (Real.exp (-(x ^ 2) / 2) * (-x) / Real.sqrt (2 * Real.pi)) x := fun x => by
    unfold nd
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-x) x := by
      refine (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv ?_
      push_cast; ring
    exact (h1.exp).div_const _
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := nd) (s := Set.univ) (C := 1) (x := v) (y := u)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (by linarith : 0 < Real.sqrt (2 * Real.pi))]
      rw [div_le_one (by linarith)]
      refine le_trans ?_ hs
      have h1 : 1 + x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by have := Real.add_one_le_exp (x ^ 2 / 2); linarith
      have h2 : |x| ≤ 1 + x ^ 2 / 2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1)]
      have h3 : Real.exp (-(x ^ 2) / 2) * Real.exp (x ^ 2 / 2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
      have h4 := Real.exp_pos (-(x ^ 2) / 2)
      nlinarith) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa using h

lemma fourier (X : Finset V → ℤ) (J : Finset ℤ) (g : ℤ → ℂ) (s : ℤ) (hJ : ∀ S, X S - s ∈ J) :
    Ec (fun S => g (X S)) = ∑ x ∈ J, (P X (x + s) : ℂ) * g (x + s) := by
  have h1 : ∀ S, g (X S) = ∑ x ∈ J, (if X S = x + s then (1:ℂ) else 0) * g (x + s) := fun S => by
    rw [sum_eq_single (X S - s)]
    · simp
    · intro x _ hx
      rw [if_neg (fun h => hx (by omega)), zero_mul]
    · intro h; exact absurd (hJ S) h
  simp only [h1]
  rw [Ec_sum]
  refine sum_congr rfl fun x _ => ?_
  have h2 : (fun S => (if X S = x + s then (1:ℂ) else 0) * g (x + s)) = fun S => g (x + s) * (if X S = x + s then (1:ℂ) else 0) := by
    funext S; ring
  rw [h2, Ec_mul, mul_comm]
  congr 1
  unfold P Er Ec
  push_cast
  congr 1
  exact sum_congr rfl fun i _ => by split_ifs <;> simp

lemma P_nonneg (X : Finset V → ℤ) (x : ℤ) : 0 ≤ P X x := Er_nonneg _ fun S => by split_ifs <;> norm_num

lemma tail (X : Finset V → ℤ) (μ σ : ℝ) (hσ : 0 < σ) (hv : Er (fun S => ((X S : ℝ) - μ) ^ 2) = σ ^ 2) (L : ℝ) (hL : 0 < L) (J : Finset ℤ) (s : ℤ)
    (hJ : ∀ x ∈ J, L * σ ≤ |((x + s : ℤ) : ℝ) - μ|) : ∑ x ∈ J, P X (x + s) ≤ 1 / L ^ 2 := by
  unfold P
  rw [← Er_sum]
  have hpt : ∀ S, (∑ x ∈ J, (if X S = x + s then (1:ℝ) else 0)) ≤ (1 / (L ^ 2 * σ ^ 2)) * ((X S : ℝ) - μ) ^ 2 := by
    intro S
    by_cases h : X S - s ∈ J
    · rw [sum_eq_single (X S - s)]
      · have h1 := hJ _ h
        rw [sub_add_cancel] at h1
        rw [if_pos (by omega)]
        have h2 : (L * σ) ^ 2 ≤ ((X S : ℝ) - μ) ^ 2 := by
          rw [← sq_abs ((X S : ℝ) - μ)]; exact pow_le_pow_left₀ (by positivity) h1 2
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith [mul_pow L σ 2]
      · intro x _ hx
        rw [if_neg (fun h => hx (by omega))]
      · intro h'; exact absurd h h'
    · rw [sum_eq_zero]
      · positivity
      · intro x hx
        rw [if_neg]
        intro h'; apply h; rw [h']; simpa using hx
  refine (Er_mono _ _ hpt).trans (le_of_eq ?_)
  rw [Er_mul, hv]; field_simp

lemma window_card (μ B : ℝ) (hB : 1 ≤ B) (J : Finset ℤ) : ((J.filter (fun x : ℤ => |(x:ℝ) - μ| ≤ B)).card : ℝ) ≤ 3 * B := by
  have hsub : J.filter (fun x : ℤ => |(x:ℝ) - μ| ≤ B) ⊆ Icc ⌈μ - B⌉ ⌊μ + B⌋ := by
    intro x hx
    have := abs_le.1 (mem_filter.1 hx).2
    exact mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  have h1 := card_le_card hsub
  rw [Int.card_Icc] at h1
  have h2 : ((⌊μ + B⌋ + 1 - ⌈μ - B⌉).toNat : ℝ) ≤ 3 * B := by
    have h3 : ((⌊μ + B⌋ + 1 - ⌈μ - B⌉ : ℤ) : ℝ) ≤ 3 * B := by
      push_cast
      have := Int.floor_le (μ + B)
      have := Int.le_ceil (μ - B)
      linarith
    rcases le_total 0 (⌊μ + B⌋ + 1 - ⌈μ - B⌉) with h | h
    · have : ((⌊μ + B⌋ + 1 - ⌈μ - B⌉).toNat : ℤ) = ⌊μ + B⌋ + 1 - ⌈μ - B⌉ := Int.toNat_of_nonneg h
      have h4 : ((⌊μ + B⌋ + 1 - ⌈μ - B⌉).toNat : ℝ) = ((⌊μ + B⌋ + 1 - ⌈μ - B⌉ : ℤ) : ℝ) := by exact_mod_cast this
      rw [h4]; exact h3
    · rw [Int.toNat_of_nonpos h]; push_cast; linarith
  exact le_trans (by exact_mod_cast h1) h2

theorem contra (X : Finset V → ℤ) (μ σ ε η θ K : ℝ) (T : ℕ) (hσ : 0 < σ) (hv : Er (fun S => ((X S : ℝ) - μ) ^ 2) = σ ^ 2)
    (hex : ex (θ * T) = -1) (hη : η ≤ 1) (hT : (T:ℝ) ≤ η * σ) (h1 : 1 ≤ η * σ) (hK : 1 < K) (hε : 0 ≤ ε)
    (hX : ∀ x : ℤ, |σ * P X x - nd (((x:ℝ) - μ) / σ)| ≤ ε) :
    2 * ‖Ec (fun S => ex (θ * (X S : ℝ)))‖ ≤ 3 * K * (2 * ε + η) + 2 / (K - 1) ^ 2 := by
  classical
  set J : Finset ℤ := (univ.image X) ∪ (univ.image fun S => X S - T) with hJ
  set g : ℤ → ℂ := fun x => ex (θ * (x:ℝ)) with hg
  have f0 := fourier X J g 0 (fun S => by rw [sub_zero]; exact mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  have f1 := fourier X J g T (fun S => mem_union_right _ (mem_image_of_mem (fun S => X S - T) (mem_univ S)))
  simp only [add_zero] at f0
  have hgT : ∀ x : ℤ, g (x + T) = - g x := fun x => by
    simp only [hg]
    push_cast
    rw [mul_add, ex_add, hex]; ring
  set W := Ec (fun S => ex (θ * (X S : ℝ))) with hW
  have hW0 : W = ∑ x ∈ J, (P X x : ℂ) * g x := f0
  have hW1 : W = ∑ x ∈ J, (P X (x + T) : ℂ) * g (x + T) := f1
  have h2 : 2 * W = ∑ x ∈ J, ((P X x - P X (x + T) : ℝ) : ℂ) * g x := by
    have : ∑ x ∈ J, ((P X x - P X (x + T) : ℝ) : ℂ) * g x = ∑ x ∈ J, (P X x : ℂ) * g x + ∑ x ∈ J, (P X (x + T) : ℂ) * g (x + T) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [hgT]; push_cast; ring
    rw [this, ← hW0, ← hW1]; ring
  have h3 : 2 * ‖W‖ ≤ ∑ x ∈ J, |P X x - P X (x + T)| := by
    have : 2 * ‖W‖ = ‖2 * W‖ := by rw [norm_mul]; simp
    rw [this, h2]
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    rw [norm_mul, ex_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hKσ : 1 ≤ K * σ := by nlinarith
  rw [← sum_filter_add_sum_filter_not J (fun x : ℤ => |(x:ℝ) - μ| ≤ K * σ)] at h3
  have hin : ∑ x ∈ J.filter (fun x : ℤ => |(x:ℝ) - μ| ≤ K * σ), |P X x - P X (x + T)| ≤ 3 * K * (2 * ε + η) := by
    have hpt : ∀ x : ℤ, |P X x - P X (x + T)| ≤ (2 * ε + η) / σ := fun x => by
      rw [le_div_iff₀ hσ]
      have a1 := abs_le.1 (hX x)
      have a2 := abs_le.1 (hX (x + T))
      have a3 := nd_lip (((x:ℝ) - μ) / σ) ((((x + T : ℤ):ℝ) - μ) / σ)
      have a4 : ((x:ℝ) - μ) / σ - (((x + T : ℤ):ℝ) - μ) / σ = -(T / σ) := by push_cast; field_simp; ring
      have a5 : (T:ℝ) / σ ≤ η := by rw [div_le_iff₀ hσ]; exact hT
      rw [a4, abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ (T:ℝ) / σ)] at a3
      have a6 := abs_le.1 (a3.trans a5)
      have a7 : |P X x - P X (x + T)| * σ = |σ * P X x - σ * P X (x + T)| := by
        rw [← mul_sub, abs_mul, abs_of_pos hσ]; ring
      rw [a7, abs_le]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a6.1, a6.2]
    have hηn : 0 ≤ η := by by_contra hh; nlinarith
    calc _ ≤ ∑ x ∈ J.filter (fun x : ℤ => |(x:ℝ) - μ| ≤ K * σ), (2 * ε + η) / σ := sum_le_sum fun x _ => hpt x
      _ = ((J.filter (fun x : ℤ => |(x:ℝ) - μ| ≤ K * σ)).card : ℝ) * ((2 * ε + η) / σ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 3 * (K * σ) * ((2 * ε + η) / σ) := mul_le_mul_of_nonneg_right (window_card μ (K * σ) hKσ J) (by positivity)
      _ = _ := by field_simp
  have hout : ∑ x ∈ J.filter (fun x : ℤ => ¬ |(x:ℝ) - μ| ≤ K * σ), |P X x - P X (x + T)| ≤ 2 / (K - 1) ^ 2 := by
    have hb : ∀ x : ℤ, |P X x - P X (x + T)| ≤ P X (x + 0) + P X (x + T) := fun x => by
      rw [add_zero, abs_le]
      have := P_nonneg X x
      have := P_nonneg X (x + T)
      constructor <;> linarith
    refine (sum_le_sum fun x _ => hb x).trans ?_
    rw [sum_add_distrib]
    have t0 := tail X μ σ hσ hv (K - 1) (by linarith) (J.filter (fun x : ℤ => ¬ |(x:ℝ) - μ| ≤ K * σ)) 0 (fun x hx => by
      have := not_le.1 (mem_filter.1 hx).2
      rw [add_zero]; nlinarith)
    have t1 := tail X μ σ hσ hv (K - 1) (by linarith) (J.filter (fun x : ℤ => ¬ |(x:ℝ) - μ| ≤ K * σ)) T (fun x hx => by
      have h5 := not_le.1 (mem_filter.1 hx).2
      have h6 : |(x:ℝ) - μ| ≤ |((x + T : ℤ):ℝ) - μ| + T := by
        have : (x:ℝ) - μ = (((x + T : ℤ):ℝ) - μ) + (-(T:ℝ)) := by push_cast; ring
        rw [this]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_of_nonneg (by positivity : (0:ℝ) ≤ T)]
      have h7 : (T:ℝ) ≤ σ := hT.trans (by nlinarith)
      nlinarith)
    have : 2 / (K - 1) ^ 2 = 1 / (K - 1) ^ 2 + 1 / (K - 1) ^ 2 := by ring
    rw [this]; linarith
  linarith

/-! ### expansions in the signs -/
lemma expand (S : Finset V) : ∑ a, ∑ b, ∑ d, t.c a b d * ((1 + e S a) * (1 + e S b) * (1 + e S d)) =
    3 * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) + 9 * ((Fintype.card V : ℝ) - 1) * Y S + 9 * (Y S ^ 2 - (Fintype.card V : ℝ)) + G t S := by
  have h1 : ∀ a b, ∑ d, t.c a b d * ((1 + e S a) * (1 + e S b) * (1 + e S d)) =
      (3 * ((1 + e S a) * (1 + e S b)) - (if b = a then 3 * ((1 + e S a) * (1 + e S a)) else 0)) + (R t a b S + e S a * R t a b S + e S b * R t a b S + e S a * (e S b * R t a b S)) := by
    intro a b
    have h2 : ∑ d, t.c a b d * ((1 + e S a) * (1 + e S b) * (1 + e S d)) = (1 + e S a) * (1 + e S b) * (∑ d, t.c a b d) + (1 + e S a) * (1 + e S b) * R t a b S := by
      unfold R; rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun d _ => by ring
    rw [h2]
    split_ifs with h
    · subst h; simp only [t.d1, sum_const_zero]; ring
    · rw [t.row a b (Ne.symm h)]; ring
  simp only [h1, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  have s1 : ∑ a, ∑ b, 3 * ((1 + e S a) * (1 + e S b)) = 3 * ((Fintype.card V : ℝ) + Y S) ^ 2 := by
    have : ∑ a, (1 + e S a) = (Fintype.card V : ℝ) + Y S := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]; rfl
    simp only [← mul_sum]
    rw [← sum_mul, this]; ring
  have s2 : ∑ a, 3 * ((1 + e S a) * (1 + e S a)) = 6 * ((Fintype.card V : ℝ) + Y S) := by
    have : ∀ a, 3 * ((1 + e S a) * (1 + e S a)) = 6 + 6 * e S a := fun a => by have := e_sq S a; linarith [(by ring : 3 * ((1 + e S a) * (1 + e S a)) = 3 + 6 * e S a + 3 * (e S a * e S a))]
    simp only [this, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    have : ∑ a, e S a = Y S := rfl
    rw [this]; ring
  have s5 : ∑ a, ∑ b, e S b * R t a b S = 3 * (Y S ^ 2 - (Fintype.card V : ℝ)) := sumQ t S
  have s4 : ∑ a, ∑ b, e S a * R t a b S = 3 * (Y S ^ 2 - (Fintype.card V : ℝ)) := by
    rw [sum_comm, ← s5]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [R_symm]
  have s6 : ∑ a, ∑ b, e S a * (e S b * R t a b S) = G t S := by
    simp only [← mul_sum]; rfl
  have s3 : ∑ a, ∑ b, R t a b S = 3 * ((Fintype.card V : ℝ) - 1) * Y S := by
    have h3 : ∀ a, ∑ b, R t a b S = ∑ d, (3 * e S d - (if d = a then 3 * e S a else 0)) := fun a => by
      unfold R
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_mul]
      split_ifs with h
      · subst h; simp [t.d3]
      · have : ∑ b, t.c a b d = 3 := by rw [← t.row a d (Ne.symm h)]; exact sum_congr rfl fun b _ => by rw [t.s2]
        rw [this]; ring
    simp only [h3, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    simp only [← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    have : ∑ a, e S a = Y S := rfl
    rw [this]; ring
  rw [s1, s2, s3, s4, s5, s6]; ring

lemma Ee (a : V) : Er (fun S : Finset V => e S a) = 0 := by
  have := Er_e a (fun _ : Finset V => (1:ℝ))
  simp only [mul_one, sub_self, mul_zero, zero_div] at this
  rw [this, Er_const]

lemma EY3 : Er (fun S : Finset V => Y S ^ 3) = 0 := by
  have h : (fun S : Finset V => Y S ^ 3) = fun S => ∑ a, e S a * Y S ^ 2 := by
    funext S; rw [← sum_mul, show Y S ^ 3 = Y S * Y S ^ 2 by ring]; rfl
  rw [h, Er_sum]
  refine sum_eq_zero fun a _ => ?_
  rw [Er_e]
  have : (fun S : Finset V => e S a * (Y S ^ 2 - Y (fl a S) ^ 2) / 2) = fun S => 2 * Y S - 2 * e S a := by
    funext S; rw [Y_fl]; have := e_sq S a
    linear_combination (2 * Y S - 2 * e S a) * this
  rw [this, Er_sub, Er_mul, Er_mul, EY1, Ee]; ring

lemma EYG : Er (fun S : Finset V => Y S * G t S) = 0 := by
  have h : (fun S : Finset V => Y S * G t S) = fun S => ∑ a, e S a * G t S := by
    funext S; rw [← sum_mul]; rfl
  rw [h, Er_sum]
  have : ∀ a : V, Er (fun S => e S a * G t S) = Er (fun S => 3 * Q t a S) := fun a => by
    rw [Er_e]
    congr 1; funext S; rw [G_fl]; have := e_sq S a
    linear_combination (3 * Q t a S) * this
  simp only [this]
  rw [← Er_sum]
  have h2 : (fun S : Finset V => ∑ a, 3 * Q t a S) = fun S => 9 * Y S ^ 2 - 9 * (Fintype.card V : ℝ) := by
    funext S; rw [← mul_sum, sumQ]; ring
  rw [h2, Er_sub, Er_mul, EY2, Er_const]; ring

lemma Y_card (S : Finset V) : Y S = 2 * (S.card : ℝ) - Fintype.card V := by
  unfold Y e
  have : ∀ a, (if a ∈ S then (1:ℝ) else -1) = 2 * (if a ∈ S then 1 else 0) - 1 := fun a => by split_ifs <;> norm_num
  simp only [this, sum_sub_distrib, ← mul_sum]
  simp

/-- the main estimate for the count `X` of triples -/
theorem final (X : Finset V → ℕ) (hXc : ∀ S, 48 * (X S : ℝ) = ∑ a, ∑ b, ∑ d, t.c a b d * ((1 + e S a) * (1 + e S b) * (1 + e S d)))
    (T : ℕ) (hT : 16 * T + 1 = Fintype.card V) (hT0 : 0 < T) (hT3 : 3 ≤ T) (ε K μ σ : ℝ) (hK : 1 < K) (hε : 0 ≤ ε)
    (hμ : μ = Er (fun S => (X S : ℝ))) (hσ : σ = Real.sqrt (Er (fun S => ((X S : ℝ) - μ) ^ 2)))
    (hX : ∀ x : ℤ, |σ * P (fun S => (X S : ℤ)) x - nd (((x:ℝ) - μ) / σ)| ≤ ε) :
    2 * (Real.exp (-40) - 1000000000000 * (1 / Real.sqrt (16 * T))) ≤ 3 * K * (2 * ε + 1 / Real.sqrt (16 * T)) + 2 / (K - 1) ^ 2 := by
  set r := Real.sqrt (16 * T) with hr
  have hT0' : (0:ℝ) < T := by exact_mod_cast hT0
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = 16 * T := Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r := by
    have : (3:ℝ) ≤ T := by exact_mod_cast hT3
    nlinarith
  set η := 1 / r with hη
  have hη0 : 0 < η := by positivity
  have hrη : r * η = 1 := by rw [hη]; field_simp
  have hη1 : η ≤ 1 := by rw [hη, div_le_one hr0]; exact hr1
  set m := (Fintype.card V : ℝ) with hm
  have hm' : m = 16 * T + 1 := by rw [hm, ← hT]; push_cast; ring
  have hmr : m - 1 = r ^ 2 := by rw [hr2, hm']; ring
  have hk1 : η ^ 2 * (m - 1) = 1 := by rw [hmr, ← mul_pow, mul_comm, hrη, one_pow]
  have hn : m ≤ 2 * r ^ 2 := by have : 1 ≤ r ^ 2 := by nlinarith
                                linarith
  have hn1 : 1 ≤ m := by rw [hm']; linarith
  have hlow := phi_lower t η r hη0 hη1 hrη hk1 hn hn1
  have hXe : ∀ S, (X S : ℝ) = (3 * m * (m - 1) + 9 * (m - 1) * Y S + 9 * (Y S ^ 2 - m) + G t S) / 48 := fun S => by
    have := (hXc S).trans (expand t S)
    rw [eq_div_iff (by norm_num)]; linarith
  -- variance
  have hXY : Er (fun S => (X S : ℝ) * Y S) = 3 * T * m := by
    have h1 : (fun S => (X S : ℝ) * Y S) = fun S => ((3 * m * (m - 1) - 9 * m) / 48) * Y S + ((9 * (m - 1) / 48) * Y S ^ 2 + ((9/48) * Y S ^ 3 + (1/48) * (Y S * G t S))) := by
      funext S; rw [hXe]; ring
    rw [h1, Er_add, Er_add, Er_add, Er_mul, Er_mul, Er_mul, Er_mul, EY1, EY2, EY3, EYG, ← hm, hm']; ring
  set Vr := Er (fun S => ((X S : ℝ) - μ) ^ 2) with hVr
  have hVpos : (3 * T : ℝ) ^ 2 * m ≤ Vr := by
    have h0 : 0 ≤ Er (fun S => ((X S : ℝ) - μ - 3 * T * Y S) ^ 2) := Er_nonneg _ fun S => sq_nonneg _
    have h1 : (fun S => ((X S : ℝ) - μ - 3 * T * Y S) ^ 2) = fun S => ((X S : ℝ) - μ) ^ 2 + (((-6 * T) * ((X S : ℝ) * Y S) + (6 * T * μ) * Y S) + (9 * (T:ℝ) ^ 2) * Y S ^ 2) := by
      funext S; ring
    rw [h1, Er_add, Er_add, Er_add, Er_mul, Er_mul, Er_mul, hXY, EY1, EY2, ← hm, ← hVr] at h0
    linarith
  have hσ2 : σ ^ 2 = Vr := by rw [hσ]; exact Real.sq_sqrt (le_trans (by positivity) hVpos)
  have hσn : 0 ≤ σ := by rw [hσ]; exact Real.sqrt_nonneg _
  have hσr : 3 * T * r ≤ σ := by
    refine le_of_sq_le_sq ?_ hσn
    rw [hσ2, mul_pow]
    refine le_trans ?_ hVpos
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσr
  have hTσ : 3 * (T:ℝ) ≤ η * σ := by
    have := mul_le_mul_of_nonneg_left hσr hη0.le
    have e1 : η * (3 * T * r) = 3 * T * (r * η) := by ring
    rw [e1, hrη] at this; linarith
  set θ := Real.pi / (3 * T) with hθ
  have hex : ex (θ * ((3 * T : ℕ) : ℝ)) = -1 := by
    have : θ * ((3 * T : ℕ) : ℝ) = Real.pi := by rw [hθ]; push_cast; field_simp
    rw [this]; unfold ex; rw [mul_comm]; exact Complex.exp_pi_mul_I
  have hmain := contra (fun S => (X S : ℤ)) μ σ ε η θ K (3 * T) hσ0 (by rw [hσ2, hVr]; push_cast; rfl) hex hη1 (by push_cast; linarith) (by
    have : (1:ℝ) ≤ T := by exact_mod_cast hT0
    linarith) hK hε hX
  -- the characteristic function
  have hc : ‖Ec (fun S => ex (θ * (((X S : ℤ)) : ℝ)))‖ = ‖phi t (η ^ 2) 1‖ := by
    set c0 : ℂ := ex (θ * ((3 * m * (m - 1) - 9 * m) / 48)) * ex (-(Real.pi * m)) with hc0
    have hη2 : η ^ 2 * (16 * T) = 1 := by rw [← hk1, hm']; ring
    have h1 : (fun S => ex (θ * (((X S : ℤ)) : ℝ))) = fun S => c0 * F t (η ^ 2) 1 S := by
      funext S
      have e2 : ex (2 * Real.pi * (S.card : ℝ)) = 1 := by
        unfold ex
        have : Complex.I * ((2 * Real.pi * (S.card : ℝ) : ℝ) : ℂ) = (S.card : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [this]; exact Complex.exp_nat_mul_two_pi_mul_I _
      have hηe : η ^ 2 = 1 / (16 * T) := by rw [eq_div_iff (by positivity)]; exact hη2
      have e3 : θ * (((X S : ℤ)) : ℝ) = θ * ((3 * m * (m - 1) - 9 * m) / 48) + (-(Real.pi * m)) + 2 * Real.pi * (S.card : ℝ) + 1 * U t (η ^ 2) S := by
        have e4 : (((X S : ℤ)) : ℝ) = (X S : ℝ) := by push_cast; rfl
        have e5 := Y_card S
        rw [← hm] at e5
        have e6 : -(Real.pi * m) + 2 * Real.pi * (S.card : ℝ) = Real.pi * Y S := by rw [e5]; ring
        rw [e4, hXe, add_assoc (θ * ((3 * m * (m - 1) - 9 * m) / 48)), e6]
        unfold U
        rw [hηe, hθ, hm']
        field_simp
        ring
      rw [e3, ex_add, ex_add, ex_add, e2, hc0, mul_one]; rfl
    rw [h1, Ec_mul, norm_mul, hc0, norm_mul, ex_norm, ex_norm, one_mul, one_mul]; rfl
  rw [hc] at hmain
  linarith

/-! ### arithmetic progressions -/
open Classical in
noncomputable def apc (p : ℕ) (x y z : ZMod p) : ℝ :=
  if (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧ (x + y = 2 * z ∨ x + z = 2 * y ∨ y + z = 2 * x) then 1 else 0

lemma two_ne (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2:ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega
lemma three_ne (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have : ((3:ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

lemma ap_row (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) (x y : ZMod p) (hxy : x ≠ y) : ∑ z, apc p x y z = 3 := by
  classical
  have h2 := two_ne p h5
  have h3 := three_ne p h5
  have hf : (univ.filter fun z : ZMod p => (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧ (x + y = 2 * z ∨ x + z = 2 * y ∨ y + z = 2 * x)) = {(x + y) / 2, 2 * y - x, 2 * x - y} := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨_, h | h | h⟩
      · left; rw [eq_div_iff h2]; linear_combination -h
      · right; left; linear_combination h
      · right; right; linear_combination h
    · have hd : x - y ≠ 0 := sub_ne_zero.2 hxy
      rintro (h | h | h)
      · have h' : x + y = 2 * z := by rw [h]; field_simp
        refine ⟨⟨hxy, fun e => hd ?_, fun e => hd ?_⟩, Or.inl h'⟩
        · rw [← e] at h'; linear_combination -h'
        · rw [← e] at h'; linear_combination h'
      · refine ⟨⟨hxy, fun e => hd ?_, fun e => hd ?_⟩, Or.inr (Or.inl (by rw [h]; ring))⟩
        · have : 2 * (x - y) = 0 := by rw [h] at e; linear_combination e
          exact (mul_eq_zero.1 this).resolve_left h2
        · rw [h] at e; linear_combination e
      · refine ⟨⟨hxy, fun e => hd ?_, fun e => hd ?_⟩, Or.inr (Or.inr (by rw [h]; ring))⟩
        · rw [h] at e; linear_combination -e
        · have : 2 * (x - y) = 0 := by rw [h] at e; linear_combination -e
          exact (mul_eq_zero.1 this).resolve_left h2
  unfold apc
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one, hf]
  have hd : x - y ≠ 0 := sub_ne_zero.2 hxy
  have n1 : (x + y) / 2 ≠ 2 * y - x := by
    intro e
    rw [div_eq_iff h2] at e
    have : 3 * (x - y) = 0 := by linear_combination e
    exact hd ((mul_eq_zero.1 this).resolve_left h3)
  have n2 : (x + y) / 2 ≠ 2 * x - y := by
    intro e
    rw [div_eq_iff h2] at e
    have : 3 * (x - y) = 0 := by linear_combination -e
    exact hd ((mul_eq_zero.1 this).resolve_left h3)
  have n3 : 2 * y - x ≠ 2 * x - y := by
    intro e
    have : 3 * (x - y) = 0 := by linear_combination -e
    exact hd ((mul_eq_zero.1 this).resolve_left h3)
  rw [card_insert_of_notMem (by simp [n1, n2]), card_insert_of_notMem (by simp [n3]), card_singleton]
  norm_num

noncomputable def apT (p : ℕ) [hp : Fact p.Prime] (h5 : 5 ≤ p) : Ten (ZMod p) where
  c := apc p
  s1 := fun a b d => by
    unfold apc; congr 1; apply propext
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h⟩
      refine ⟨⟨h1.symm, h3, h2⟩, ?_⟩
      rcases h with h | h | h
      · left; rw [add_comm]; exact h
      · right; right; exact h
      · right; left; exact h
    · rintro ⟨⟨h1, h2, h3⟩, h⟩
      refine ⟨⟨h1.symm, h3, h2⟩, ?_⟩
      rcases h with h | h | h
      · left; rw [add_comm]; exact h
      · right; right; exact h
      · right; left; exact h
  s2 := fun a b d => by
    unfold apc; congr 1; apply propext
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h⟩
      refine ⟨⟨h2, h1, h3.symm⟩, ?_⟩
      rcases h with h | h | h
      · right; left; exact h
      · left; exact h
      · right; right; rw [add_comm]; exact h
    · rintro ⟨⟨h1, h2, h3⟩, h⟩
      refine ⟨⟨h2, h1, h3.symm⟩, ?_⟩
      rcases h with h | h | h
      · right; left; exact h
      · left; exact h
      · right; right; rw [add_comm]; exact h
  d1 := fun a d => by unfold apc; rw [if_neg]; rintro ⟨⟨h, _⟩, _⟩; exact h rfl
  nn := fun a b d => by unfold apc; split_ifs <;> norm_num
  row := fun a b hab => ap_row p h5 a b hab

lemma prog_iff (p : ℕ) [NeZero p] [hp : Fact p.Prime] (h5 : 5 ≤ p) (T : Finset (ZMod p)) :
    T ∈ OMA.S_arxiv_1810_02425.progressions p ↔ ∃ a b d : ZMod p, (a ≠ b ∧ a ≠ d ∧ b ≠ d) ∧ a + d = 2 * b ∧ T = {a, b, d} := by
  have h2 := two_ne p h5
  unfold OMA.S_arxiv_1810_02425.progressions
  rw [mem_image]
  constructor
  · rintro ⟨⟨a, d⟩, h, rfl⟩
    have hd : d ≠ 0 := by
      have := (mem_product.1 h).2
      exact (mem_erase.1 this).1
    refine ⟨a, a + d, a + 2 * d, ⟨fun e => hd ?_, fun e => hd ?_, fun e => hd ?_⟩, by ring, rfl⟩
    · linear_combination -e
    · have : 2 * d = 0 := by linear_combination -e
      exact (mul_eq_zero.1 this).resolve_left h2
    · linear_combination -e
  · rintro ⟨a, b, d, ⟨h1, _, _⟩, h, rfl⟩
    refine ⟨(a, b - a), mem_product.2 ⟨mem_univ _, mem_erase.2 ⟨sub_ne_zero.2 h1.symm, mem_univ _⟩⟩, ?_⟩
    have e1 : a + (b - a) = b := by ring
    have e2 : a + 2 * (b - a) = d := by linear_combination -h
    simp only [e1, e2]

lemma perm6 {α : Type} (a b d x y z : α) (k1 : x ≠ y) (k2 : x ≠ z) (k3 : y ≠ z) (hx : x = a ∨ x = b ∨ x = d) (hy : y = a ∨ y = b ∨ y = d) (hz : z = a ∨ z = b ∨ z = d) :
    (x = a ∧ y = b ∧ z = d) ∨ (x = a ∧ y = d ∧ z = b) ∨ (x = b ∧ y = a ∧ z = d) ∨ (x = b ∧ y = d ∧ z = a) ∨ (x = d ∧ y = a ∧ z = b) ∨ (x = d ∧ y = b ∧ z = a) := by
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rcases hz with hz | hz | hz <;>
    first
    | exact absurd (hx.trans hy.symm) k1
    | exact absurd (hx.trans hz.symm) k2
    | exact absurd (hy.trans hz.symm) k3
    | exact Or.inl ⟨hx, hy, hz⟩
    | exact Or.inr (Or.inl ⟨hx, hy, hz⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨hx, hy, hz⟩))
    | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy, hz⟩)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx, hy, hz⟩))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, hy, hz⟩))))

lemma set3 {α : Type} [DecidableEq α] (a b d x y z : α) (h : (x = a ∧ y = b ∧ z = d) ∨ (x = a ∧ y = d ∧ z = b) ∨ (x = b ∧ y = a ∧ z = d) ∨ (x = b ∧ y = d ∧ z = a) ∨ (x = d ∧ y = a ∧ z = b) ∨ (x = d ∧ y = b ∧ z = a)) :
    ({x, y, z} : Finset α) = {a, b, d} := by
  ext w
  simp only [mem_insert, mem_singleton]
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> tauto

open Classical in
lemma count_eq (p : ℕ) [NeZero p] [hp : Fact p.Prime] (h5 : 5 ≤ p) (S : Finset (ZMod p)) :
    6 * OMA.S_arxiv_1810_02425.count p S = ((univ : Finset (ZMod p × ZMod p × ZMod p)).filter
      fun q => ((q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2) ∧ (q.1 + q.2.1 = 2 * q.2.2 ∨ q.1 + q.2.2 = 2 * q.2.1 ∨ q.2.1 + q.2.2 = 2 * q.1)) ∧ q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2 ∈ S).card := by
  set A := (univ : Finset (ZMod p × ZMod p × ZMod p)).filter
      fun q => ((q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2) ∧ (q.1 + q.2.1 = 2 * q.2.2 ∨ q.1 + q.2.2 = 2 * q.2.1 ∨ q.2.1 + q.2.2 = 2 * q.1)) ∧ q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2 ∈ S with hA
  set B := (OMA.S_arxiv_1810_02425.progressions p).filter (fun T => T ⊆ S) with hB
  have hmap : ∀ q ∈ A, ({q.1, q.2.1, q.2.2} : Finset (ZMod p)) ∈ B := by
    rintro ⟨x, y, z⟩ hq
    obtain ⟨⟨⟨h1, h2, h3⟩, h⟩, m1, m2, m3⟩ := (mem_filter.1 hq).2
    simp only at h1 h2 h3 h m1 m2 m3
    refine mem_filter.2 ⟨(prog_iff p h5 _).2 ?_, ?_⟩
    · rcases h with h | h | h
      · exact ⟨x, z, y, ⟨h2, h1, h3.symm⟩, h, by ext w; simp only [mem_insert, mem_singleton]; tauto⟩
      · exact ⟨x, y, z, ⟨h1, h2, h3⟩, h, rfl⟩
      · exact ⟨y, x, z, ⟨h1.symm, h3, h2⟩, h, by ext w; simp only [mem_insert, mem_singleton]; tauto⟩
    · intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
  have hfib : ∀ T ∈ B, (A.filter fun q => ({q.1, q.2.1, q.2.2} : Finset (ZMod p)) = T).card = 6 := by
    intro T hT
    obtain ⟨hTp, hTS⟩ := mem_filter.1 hT
    obtain ⟨a, b, d, ⟨h1, h2, h3⟩, h, rfl⟩ := (prog_iff p h5 _).1 hTp
    have ma : a ∈ S := hTS (by simp)
    have mb : b ∈ S := hTS (by simp)
    have md : d ∈ S := hTS (by simp)
    have hset : (A.filter fun q => ({q.1, q.2.1, q.2.2} : Finset (ZMod p)) = {a, b, d}) =
        {(a, b, d), (a, d, b), (b, a, d), (b, d, a), (d, a, b), (d, b, a)} := by
      ext ⟨x, y, z⟩
      simp only [mem_filter, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hq, he⟩
        obtain ⟨⟨⟨k1, k2, k3⟩, _⟩, _⟩ := (mem_filter.1 hq).2
        simp only at k1 k2 k3
        have hx : x ∈ ({a, b, d} : Finset (ZMod p)) := by rw [← he]; simp
        have hy : y ∈ ({a, b, d} : Finset (ZMod p)) := by rw [← he]; simp
        have hz : z ∈ ({a, b, d} : Finset (ZMod p)) := by rw [← he]; simp
        simp only [mem_insert, mem_singleton] at hx hy hz
        exact perm6 a b d x y z k1 k2 k3 hx hy hz
      · have hAm : ∀ x y z : ZMod p, x ≠ y → x ≠ z → y ≠ z → x ∈ S → y ∈ S → z ∈ S → (x + y = 2 * z ∨ x + z = 2 * y ∨ y + z = 2 * x) → (x, y, z) ∈ A := fun x y z a1 a2 a3 a4 a5 a6 a7 =>
          mem_filter.2 ⟨mem_univ _, ⟨⟨a1, a2, a3⟩, a7⟩, a4, a5, a6⟩
        have h' : d + a = 2 * b := by rw [add_comm]; exact h
        intro hq
        refine ⟨?_, set3 a b d x y z hq⟩
        rcases hq with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> rw [e1, e2, e3]
        · exact hAm _ _ _ h1 h2 h3 ma mb md (Or.inr (Or.inl h))
        · exact hAm _ _ _ h2 h1 h3.symm ma md mb (Or.inl h)
        · exact hAm _ _ _ h1.symm h3 h2 mb ma md (Or.inr (Or.inr h))
        · exact hAm _ _ _ h3 h1.symm h2.symm mb md ma (Or.inr (Or.inr h'))
        · exact hAm _ _ _ h2.symm h3.symm h1 md ma mb (Or.inl h')
        · exact hAm _ _ _ h3.symm h2.symm h1.symm md mb ma (Or.inr (Or.inl h'))
    rw [hset]
    have h1' := h1.symm
    have h2' := h2.symm
    have h3' := h3.symm
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
      simp [h1, h2, h3, h1', h2', h3']
  have := card_eq_sum_card_fiberwise hmap
  rw [this, sum_congr rfl hfib, sum_const, smul_eq_mul, mul_comm]
  rfl

lemma count_sum (p : ℕ) [NeZero p] [hp : Fact p.Prime] (h5 : 5 ≤ p) (S : Finset (ZMod p)) :
    48 * (OMA.S_arxiv_1810_02425.count p S : ℝ) = ∑ a, ∑ b, ∑ d, (apT p h5).c a b d * ((1 + e S a) * (1 + e S b) * (1 + e S d)) := by
  classical
  have h := count_eq p h5 S
  have h2 : 48 * (OMA.S_arxiv_1810_02425.count p S : ℝ) = 8 * ((6 * OMA.S_arxiv_1810_02425.count p S : ℕ) : ℝ) := by push_cast; ring
  rw [h2, h, card_filter, Fintype.sum_prod_type]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  change _ = apc p a b d * _
  unfold apc e
  by_cases c1 : (a ≠ b ∧ a ≠ d ∧ b ≠ d) ∧ (a + b = 2 * d ∨ a + d = 2 * b ∨ b + d = 2 * a)
  · rw [if_pos c1]
    by_cases ma : a ∈ S
    · by_cases mb : b ∈ S
      · by_cases md : d ∈ S
        · rw [if_pos ⟨c1, ma, mb, md⟩, if_pos ma, if_pos mb, if_pos md]; norm_num
        · rw [if_neg (fun h => md h.2.2.2), if_neg md]; norm_num
      · rw [if_neg (fun h => mb h.2.2.1), if_neg mb]; norm_num
    · rw [if_neg (fun h => ma h.2.1), if_neg ma]; norm_num
  · rw [if_neg c1, if_neg (fun h => c1 h.1)]; norm_num

end LL

open LL in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_02425.main := by
  set w := Real.exp (-40) with hw
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  set K := 1 + 2 * Real.exp 20 with hK
  have he20 : 0 < Real.exp 20 := Real.exp_pos _
  have hK1 : 1 < K := by rw [hK]; linarith
  have hK2 : 2 / (K - 1) ^ 2 = w / 2 := by
    have e1 : K - 1 = 2 * Real.exp 20 := by rw [hK]; ring
    have e2 : w * Real.exp 20 ^ 2 = 1 := by
      rw [hw, ← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    rw [e1, div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-4) * e2
  refine ⟨w / (24 * K), by positivity, fun N => ?_⟩
  set Z := (2000000000000 + 3 * K) / w with hZ
  have hZ0 : 0 < Z := by positivity
  obtain ⟨p, hp, hpN, hpm⟩ := Nat.exists_prime_gt_modEq_one (k := 16) (N + 64 + ⌈Z ^ 2⌉₊) (by norm_num)
  haveI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have h5 : 5 ≤ p := by omega
  by_contra hcon
  push Not at hcon
  have hall := fun x => hcon p hp x h5 (by omega)
  have hp16 : p % 16 = 1 := hpm
  obtain ⟨T, hT⟩ : ∃ T, 16 * T + 1 = p := ⟨p / 16, by omega⟩
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hEr : ∀ g : Finset (ZMod p) → ℝ, (∑ S ∈ OMA.S_arxiv_1810_02425.samples p, g S) / 2 ^ p = Er g := fun g => by
    unfold OMA.S_arxiv_1810_02425.samples Er
    rw [hcard, Finset.powerset_univ]
  have hmean : OMA.S_arxiv_1810_02425.mean p = Er (fun S => (OMA.S_arxiv_1810_02425.count p S : ℝ)) := hEr _
  have hdev : OMA.S_arxiv_1810_02425.deviation p = Real.sqrt (Er (fun S => ((OMA.S_arxiv_1810_02425.count p S : ℝ) - OMA.S_arxiv_1810_02425.mean p) ^ 2)) := by
    unfold OMA.S_arxiv_1810_02425.deviation
    rw [hEr]
  have hpm' : ∀ x, OMA.S_arxiv_1810_02425.pointMass p x = P (fun S => (OMA.S_arxiv_1810_02425.count p S : ℤ)) x := fun x => by
    unfold OMA.S_arxiv_1810_02425.pointMass P
    rw [← hEr, Finset.card_filter]; push_cast; rfl
  have hfin := final (apT p h5) (OMA.S_arxiv_1810_02425.count p) (count_sum p h5) T (by rw [hcard]; exact hT) (by omega) (by omega)
    (w / (24 * K)) K (OMA.S_arxiv_1810_02425.mean p) (OMA.S_arxiv_1810_02425.deviation p) hK1 (by positivity) hmean hdev
    (fun x => by rw [← hpm']; exact (hall x).le)
  rw [hK2] at hfin
  have hZT : Z ^ 2 < 16 * (T:ℝ) := by
    have h1 := Nat.le_ceil (Z ^ 2)
    have h2 : ((⌈Z ^ 2⌉₊ : ℕ) : ℝ) < ((16 * T : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈Z ^ 2⌉₊ < 16 * T)
    push_cast at h2; linarith
  have hZr : Z < Real.sqrt (16 * T) := Real.lt_sqrt_of_sq_lt hZT
  have hη : 1 / Real.sqrt (16 * T) < 1 / Z := one_div_lt_one_div_of_lt hZ0 hZr
  set η := 1 / Real.sqrt (16 * T) with hηd
  have e1 : (2000000000000 + 3 * K) * (1 / Z) = w := by rw [hZ]; field_simp
  have e2 : (2000000000000 + 3 * K) * η < w := by
    rw [← e1]; exact mul_lt_mul_of_pos_left hη (by positivity)
  have e3 : 3 * K * (2 * (w / (24 * K))) = w / 4 := by field_simp; ring
  rw [← hw] at hfin
  linarith [(by ring : 3 * K * (2 * (w / (24 * K)) + η) = 3 * K * (2 * (w / (24 * K))) + 3 * K * η)]

import OMAReductions.R_oeis_a399659_R1

-- Step oeis-a399659.R1.H2: hypothesis H2 of reduction oeis-a399659.R1
-- Credit: @walterreade

noncomputable section

open Filter Topology Complex
open scoped BigOperators

namespace OMA_A399659_H2

/-! ### Section 1: Continuants and normalized continuants -/

def u (s : ℂ) : ℂ := (1 - s ^ 2) ^ 2

def d (j : ℕ) (s : ℂ) : ℂ :=
  if j = 0 then 1 - s ^ 2 - s
  else (1 - s ^ 2) ^ 2 - s ^ (2 * j + 1) * (1 + s ^ 2)

def w (j : ℕ) (s : ℂ) : ℂ := (s ^ (2 * j + 3)) ^ 2

def a (j : ℕ) (s : ℂ) : ℂ := d j s / u s

def b (j : ℕ) (s : ℂ) : ℂ := w (j - 1) s / (u s) ^ 2

def cfStep (s : ℂ) (j : ℕ) (tail : ℂ) : ℂ :=
  (d j s - w j s * tail)⁻¹

def C_fn (N : ℕ) (s : ℂ) : ℂ :=
  (1 - s ^ 4) * (List.range N).foldr (cfStep s) 0

def vecStep (s : ℂ) (j : ℕ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (v.2, d j s * v.2 - w j s * v.1)

def unnormSeq (x0 x1 : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, s => x0 s
  | 1, s => x1 s
  | n + 2, s => d (n + 1) s * unnormSeq x0 x1 (n + 1) s - w n s * unnormSeq x0 x1 n s

def p (n : ℕ) (s : ℂ) : ℂ := unnormSeq (fun _ => 0) (fun _ => 1) n s
def q (n : ℕ) (s : ℂ) : ℂ := unnormSeq (fun _ => 1) (fun s => d 0 s) n s

def normSeq (x0 x1 : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, s => x0 s
  | 1, s => x1 s
  | n + 2, s => a (n + 1) s * normSeq x0 x1 (n + 1) s - b (n + 1) s * normSeq x0 x1 n s

def P (n : ℕ) (s : ℂ) : ℂ := normSeq (fun _ => 0) (fun _ => 1) n s
def Q (n : ℕ) (s : ℂ) : ℂ := normSeq u (fun s => d 0 s) n s

lemma u_ne_zero {s : ℂ} (hs : ‖s‖ < 1) : u s ≠ 0 := by
  unfold u
  apply pow_ne_zero
  intro h
  have h1 : s ^ 2 = 1 := sub_eq_zero.mp h |>.symm
  have h2 : ‖s‖ ^ 2 = 1 := by
    rw [← norm_pow, h1, norm_one]
  nlinarith [norm_nonneg s]

lemma norm_u_ge {s : ℂ} {r : ℝ} (hs : ‖s‖ ≤ r) (hr : r < 1) :
    (1 - r ^ 2) ^ 2 ≤ ‖u s‖ := by
  unfold u
  rw [norm_pow]
  have h0 : 0 ≤ 1 - r ^ 2 := by nlinarith [norm_nonneg s]
  have h1 : 1 - r ^ 2 ≤ ‖1 - s ^ 2‖ := by
    have htr := norm_sub_norm_le (1 : ℂ) (s ^ 2)
    rw [norm_one, norm_pow] at htr
    have hsq : ‖s‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg s]
    linarith
  exact pow_le_pow_left₀ h0 h1 2

lemma a_sub_one {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hu : u s ≠ 0) :
    a n s - 1 = -(s ^ (2 * n + 1) * (1 + s ^ 2)) / u s := by
  have hn0 : n ≠ 0 := by omega
  have hd : d n s = u s - s ^ (2 * n + 1) * (1 + s ^ 2) := by
    unfold d u; rw [if_neg hn0]
  unfold a
  rw [hd]
  field_simp [hu]
  ring

lemma b_eq {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    b n s = (s ^ (2 * n + 1)) ^ 2 / (u s) ^ 2 := by
  unfold b w
  congr 2
  have h : 2 * (n - 1) + 3 = 2 * n + 1 := by omega
  rw [h]

lemma P_eq_p_div {s : ℂ} (hu : u s ≠ 0) :
    ∀ n : ℕ, P (n + 1) s = p (n + 1) s / (u s) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [P, p, normSeq, unnormSeq]
    | 1 =>
      simp only [P, p, normSeq, unnormSeq, a, b, pow_one, mul_one, mul_zero, sub_zero]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      change a (k + 2) s * P (k + 2) s - b (k + 2) s * P (k + 1) s =
        (d (k + 2) s * p (k + 2) s - w (k + 1) s * p (k + 1) s) / (u s) ^ (k + 2)
      rw [h1, h0]
      simp only [a, b, show k + 2 - 1 = k + 1 by omega]
      field_simp [hu]
      ring

lemma Q_eq_q_div {s : ℂ} (hu : u s ≠ 0) :
    ∀ n : ℕ, Q (n + 1) s = q (n + 1) s / (u s) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [Q, q, normSeq, unnormSeq]
    | 1 =>
      change a 1 s * d 0 s - b 1 s * u s = (d 1 s * d 0 s - w 0 s * 1) / (u s) ^ 1
      simp only [a, b, Nat.sub_self, pow_one, mul_one]
      field_simp [hu]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      change a (k + 2) s * Q (k + 2) s - b (k + 2) s * Q (k + 1) s =
        (d (k + 2) s * q (k + 2) s - w (k + 1) s * q (k + 1) s) / (u s) ^ (k + 2)
      rw [h1, h0]
      simp only [a, b, show k + 2 - 1 = k + 1 by omega]
      field_simp [hu]
      ring

/-! ### Section 2: Foldr continued fraction equals P/Q near 0 -/

lemma foldr_vecStep_eq (s : ℂ) (N : ℕ) :
    ∀ v : ℂ × ℂ,
      (List.range (N + 1)).foldr (vecStep s) v =
        (p (N + 1) s * v.2 - w N s * p N s * v.1,
         q (N + 1) s * v.2 - w N s * q N s * v.1) := by
  induction N with
  | zero =>
    intro v
    simp only [List.range_succ, List.range_zero, List.nil_append, List.foldr_cons, List.foldr_nil,
      vecStep, p, q, unnormSeq, Prod.mk.injEq]
    constructor <;> ring
  | succ N ih =>
    intro v
    rw [List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    rw [ih (vecStep s (N + 1) v)]
    simp only [vecStep, Prod.mk.injEq]
    change (p (N + 1) s * (d (N + 1) s * v.2 - w (N + 1) s * v.1) - w N s * p N s * v.2 =
      (d (N + 1) s * p (N + 1) s - w N s * p N s) * v.2 - w (N + 1) s * p (N + 1) s * v.1) ∧
      (q (N + 1) s * (d (N + 1) s * v.2 - w (N + 1) s * v.1) - w N s * q N s * v.2 =
      (d (N + 1) s * q (N + 1) s - w N s * q N s) * v.2 - w (N + 1) s * q (N + 1) s * v.1)
    constructor <;> ring

lemma norm_d_ge_small {s : ℂ} (hs : ‖s‖ ≤ 1 / 4) (j : ℕ) : (5 / 8 : ℝ) ≤ ‖d j s‖ := by
  unfold d
  split_ifs with hj
  · have h1 : ‖1 - s ^ 2 - s‖ = ‖(1 : ℂ) - (s ^ 2 + s)‖ := by ring_nf
    rw [h1]
    have htr := norm_sub_norm_le (1 : ℂ) (s ^ 2 + s)
    rw [norm_one] at htr
    have hle : ‖s ^ 2 + s‖ ≤ ‖s‖ ^ 2 + ‖s‖ := by
      calc ‖s ^ 2 + s‖ ≤ ‖s ^ 2‖ + ‖s‖ := norm_add_le _ _
        _ = ‖s‖ ^ 2 + ‖s‖ := by rw [norm_pow]
    nlinarith [norm_nonneg s]
  · have htr := norm_sub_norm_le ((1 - s ^ 2) ^ 2) (s ^ (2 * j + 1) * (1 + s ^ 2))
    have hu : (1 - (1 / 4 : ℝ) ^ 2) ^ 2 ≤ ‖(1 - s ^ 2) ^ 2‖ :=
      norm_u_ge hs (by norm_num)
    have hpow : ‖s‖ ^ (2 * j + 1) ≤ (1 / 4 : ℝ) ^ 3 := by
      have hj1 : 3 ≤ 2 * j + 1 := by omega
      calc ‖s‖ ^ (2 * j + 1) ≤ (1 / 4 : ℝ) ^ (2 * j + 1) :=
            pow_le_pow_left₀ (norm_nonneg s) hs _
        _ ≤ (1 / 4 : ℝ) ^ 3 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj1
    have hrem : ‖s ^ (2 * j + 1) * (1 + s ^ 2)‖ ≤ (1 / 4 : ℝ) ^ 3 * (1 + (1 / 4 : ℝ) ^ 2) := by
      rw [norm_mul, norm_pow]
      have hadd : ‖(1 : ℂ) + s ^ 2‖ ≤ 1 + (1 / 4 : ℝ) ^ 2 := by
        calc ‖(1 : ℂ) + s ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖s ^ 2‖ := norm_add_le _ _
          _ = 1 + ‖s‖ ^ 2 := by rw [norm_one, norm_pow]
          _ ≤ 1 + (1 / 4 : ℝ) ^ 2 := by nlinarith [norm_nonneg s]
      exact mul_le_mul hpow hadd (norm_nonneg _) (by positivity)
    linarith

lemma norm_w_le_small {s : ℂ} (hs : ‖s‖ ≤ 1 / 4) (j : ℕ) : ‖w j s‖ ≤ (1 / 16 : ℝ) := by
  unfold w
  rw [norm_pow, norm_pow]
  have h1 : ‖s‖ ^ (2 * j + 3) ≤ (1 / 4 : ℝ) ^ 3 := by
    calc ‖s‖ ^ (2 * j + 3) ≤ (1 / 4 : ℝ) ^ (2 * j + 3) :=
          pow_le_pow_left₀ (norm_nonneg s) hs _
      _ ≤ (1 / 4 : ℝ) ^ 3 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (‖s‖ ^ (2 * j + 3)) ^ 2 ≤ ((1 / 4 : ℝ) ^ 3) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  linarith

lemma foldr_cfStep_eq_div {s : ℂ} (hs : ‖s‖ ≤ 1 / 4) :
    ∀ (l : List ℕ) (x y : ℂ), y ≠ 0 → ‖x / y‖ ≤ 2 →
      let r := l.foldr (vecStep s) (x, y)
      r.2 ≠ 0 ∧ ‖r.1 / r.2‖ ≤ 2 ∧ l.foldr (cfStep s) (x / y) = r.1 / r.2 := by
  intro l
  induction l with
  | nil =>
    intro x y hy hle
    exact ⟨hy, hle, rfl⟩
  | cons j l ih =>
    intro x y hy hle
    obtain ⟨hq, hnorm, heq⟩ := ih x y hy hle
    set r := l.foldr (vecStep s) (x, y)
    have hden_norm : (1 / 2 : ℝ) ≤ ‖d j s - w j s * (r.1 / r.2)‖ := by
      have htr := norm_sub_norm_le (d j s) (w j s * (r.1 / r.2))
      have hd := norm_d_ge_small hs j
      have hw := norm_w_le_small hs j
      have hmul : ‖w j s * (r.1 / r.2)‖ ≤ (1 / 16 : ℝ) * 2 := by
        rw [norm_mul]
        exact mul_le_mul hw hnorm (norm_nonneg _) (by norm_num)
      linarith
    have hden_ne : d j s - w j s * (r.1 / r.2) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hden_norm
      linarith
    have hq_new : d j s * r.2 - w j s * r.1 ≠ 0 := by
      have hfac : d j s * r.2 - w j s * r.1 = r.2 * (d j s - w j s * (r.1 / r.2)) := by
        field_simp [hq]
      rw [hfac]
      exact mul_ne_zero hq hden_ne
    have hstep_eq : cfStep s j (r.1 / r.2) = r.2 / (d j s * r.2 - w j s * r.1) := by
      unfold cfStep
      have hfac : d j s - w j s * (r.1 / r.2) = (d j s * r.2 - w j s * r.1) / r.2 := by
        field_simp [hq]
      rw [hfac, inv_div]
    have hnorm_new : ‖r.2 / (d j s * r.2 - w j s * r.1)‖ ≤ 2 := by
      rw [← hstep_eq, cfStep, norm_inv]
      have hpos : (0 : ℝ) < ‖d j s - w j s * (r.1 / r.2)‖ := by linarith
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith
    refine ⟨hq_new, hnorm_new, ?_⟩
    simp only [List.foldr_cons, heq]
    exact hstep_eq

lemma C_fn_eq_div_PQ {s : ℂ} (hs : ‖s‖ ≤ 1 / 4) (N : ℕ) :
    C_fn (N + 1) s = (1 - s ^ 4) * (P (N + 1) s / Q (N + 1) s) := by
  have hu : u s ≠ 0 := u_ne_zero (by linarith)
  have h := foldr_cfStep_eq_div hs (List.range (N + 1)) 0 1 one_ne_zero (by simp)
  have hvec := foldr_vecStep_eq s N (0, 1)
  simp only [mul_one, mul_zero, sub_zero] at hvec
  have hcf : (List.range (N + 1)).foldr (cfStep s) 0 = p (N + 1) s / q (N + 1) s := by
    have h3 := h.2.2
    rw [zero_div] at h3
    rw [h3, hvec]
  unfold C_fn
  rw [hcf, P_eq_p_div hu, Q_eq_q_div hu]
  congr 1
  have hup : (u s) ^ N ≠ 0 := pow_ne_zero N hu
  rw [div_div_div_cancel_right₀ hup]

/-! ### Section 3: Uniform convergence and analyticity of P and Q -/

def epsBnd (r : ℝ) (n : ℕ) : ℝ := r ^ (2 * n + 1) * (1 + r ^ 2) / (1 - r ^ 2) ^ 2

def delBnd (r : ℝ) (n : ℕ) : ℝ := r ^ (4 * n + 2) / (1 - r ^ 2) ^ 4

def cBnd (r : ℝ) (n : ℕ) : ℝ := epsBnd r n + delBnd r n

lemma epsBnd_nonneg {r : ℝ} (hr0 : 0 ≤ r) (n : ℕ) : 0 ≤ epsBnd r n := by
  unfold epsBnd; positivity

lemma delBnd_nonneg {r : ℝ} (hr0 : 0 ≤ r) (n : ℕ) : 0 ≤ delBnd r n := by
  unfold delBnd; positivity

lemma cBnd_nonneg {r : ℝ} (hr0 : 0 ≤ r) (n : ℕ) : 0 ≤ cBnd r n :=
  add_nonneg (epsBnd_nonneg hr0 n) (delBnd_nonneg hr0 n)

lemma summable_cBnd {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => cBnd r (n + 1)) := by
  have hr2 : r ^ 2 < 1 := by nlinarith
  have hr4 : r ^ 4 < 1 := by nlinarith [sq_nonneg r]
  have h1 : Summable (fun n : ℕ => epsBnd r (n + 1)) := by
    have hgeo : Summable (fun n : ℕ => (r ^ 2) ^ n) :=
      summable_geometric_of_lt_one (sq_nonneg r) hr2
    have hmul := hgeo.mul_right (r ^ 3 * (1 + r ^ 2) / (1 - r ^ 2) ^ 2)
    refine hmul.congr fun n => ?_
    unfold epsBnd
    have hpow : r ^ (2 * (n + 1) + 1) = (r ^ 2) ^ n * r ^ 3 := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [hpow]; ring
  have h2 : Summable (fun n : ℕ => delBnd r (n + 1)) := by
    have hgeo : Summable (fun n : ℕ => (r ^ 4) ^ n) :=
      summable_geometric_of_lt_one (by positivity) hr4
    have hmul := hgeo.mul_right (r ^ 6 / (1 - r ^ 2) ^ 4)
    refine hmul.congr fun n => ?_
    unfold delBnd
    have hpow : r ^ (4 * (n + 1) + 2) = (r ^ 4) ^ n * r ^ 6 := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [hpow]; ring
  exact h1.add h2

lemma norm_a_sub_one_le {s : ℂ} {r : ℝ} (hs : ‖s‖ ≤ r) (hr : r < 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖a n s - 1‖ ≤ epsBnd r n := by
  have hr0 : 0 ≤ r := le_trans (norm_nonneg s) hs
  have hu : u s ≠ 0 := u_ne_zero (lt_of_le_of_lt hs hr)
  rw [a_sub_one hn hu, norm_div, norm_neg, norm_mul, norm_pow]
  unfold epsBnd
  have hnum : ‖s‖ ^ (2 * n + 1) * ‖(1 : ℂ) + s ^ 2‖ ≤ r ^ (2 * n + 1) * (1 + r ^ 2) := by
    apply mul_le_mul
    · exact pow_le_pow_left₀ (norm_nonneg s) hs _
    · calc ‖(1 : ℂ) + s ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖s ^ 2‖ := norm_add_le _ _
        _ = 1 + ‖s‖ ^ 2 := by rw [norm_one, norm_pow]
        _ ≤ 1 + r ^ 2 := by nlinarith [norm_nonneg s]
    · exact norm_nonneg _
    · exact pow_nonneg hr0 _
  have hden : (1 - r ^ 2) ^ 2 ≤ ‖u s‖ := norm_u_ge hs hr
  have hpos : 0 < (1 - r ^ 2) ^ 2 := by
    have : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg s]
    positivity
  exact div_le_div₀ (by positivity) hnum hpos hden

lemma norm_b_le {s : ℂ} {r : ℝ} (hs : ‖s‖ ≤ r) (hr : r < 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖b n s‖ ≤ delBnd r n := by
  have hr0 : 0 ≤ r := le_trans (norm_nonneg s) hs
  rw [b_eq hn, norm_div, norm_pow, norm_pow, norm_pow]
  unfold delBnd
  have hnum : (‖s‖ ^ (2 * n + 1)) ^ 2 ≤ r ^ (4 * n + 2) := by
    rw [← pow_mul, show (2 * n + 1) * 2 = 4 * n + 2 by omega]
    exact pow_le_pow_left₀ (norm_nonneg s) hs _
  have hden : (1 - r ^ 2) ^ 4 ≤ ‖u s‖ ^ 2 := by
    have h1 : (1 - r ^ 2) ^ 2 ≤ ‖u s‖ := norm_u_ge hs hr
    have h2 : ((1 - r ^ 2) ^ 2) ^ 2 ≤ ‖u s‖ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith
  have hpos : 0 < (1 - r ^ 2) ^ 4 := by
    have : 0 < 1 - r ^ 2 := by nlinarith [norm_nonneg s]
    positivity
  exact div_le_div₀ (by positivity) hnum hpos hden

lemma normSeq_bound {x0 x1 : ℂ → ℂ} {r K : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hK : 0 ≤ K)
    (hx : ∀ s : ℂ, ‖s‖ ≤ r → ‖x0 s‖ ≤ K ∧ ‖x1 s‖ ≤ K) :
    ∀ (n : ℕ) (s : ℂ), ‖s‖ ≤ r →
      ‖normSeq x0 x1 n s‖ ≤ K * Real.exp (∑' k : ℕ, cBnd r (k + 1)) := by
  have hstep : ∀ (n : ℕ) (s : ℂ), ‖s‖ ≤ r →
      max ‖normSeq x0 x1 n s‖ ‖normSeq x0 x1 (n + 1) s‖ ≤
        K * ∏ k ∈ Finset.range n, (1 + cBnd r (k + 1)) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      simp only [Finset.range_zero, Finset.prod_empty, mul_one, max_le_iff]
      exact hx s hs
    | succ n ih =>
      intro s hs
      have hih := ih s hs
      have ha := norm_a_sub_one_le hs hr1 (by omega : 1 ≤ n + 1)
      have hb := norm_b_le hs hr1 (by omega : 1 ≤ n + 1)
      have hc0 : 0 ≤ cBnd r (n + 1) := cBnd_nonneg hr0 (n + 1)
      set M := max ‖normSeq x0 x1 n s‖ ‖normSeq x0 x1 (n + 1) s‖
      have h1 : ‖normSeq x0 x1 (n + 1) s‖ ≤ (1 + cBnd r (n + 1)) * M := by
        have hM1 : ‖normSeq x0 x1 (n + 1) s‖ ≤ M := le_max_right _ _
        have hM0 : 0 ≤ M := le_trans (norm_nonneg _) hM1
        nlinarith
      have h2 : ‖normSeq x0 x1 (n + 2) s‖ ≤ (1 + cBnd r (n + 1)) * M := by
        have heq : normSeq x0 x1 (n + 2) s =
            normSeq x0 x1 (n + 1) s + (a (n + 1) s - 1) * normSeq x0 x1 (n + 1) s -
            b (n + 1) s * normSeq x0 x1 n s := by
          change a (n + 1) s * normSeq x0 x1 (n + 1) s - b (n + 1) s * normSeq x0 x1 n s = _
          ring
        rw [heq]
        have htr1 : ‖normSeq x0 x1 (n + 1) s + (a (n + 1) s - 1) * normSeq x0 x1 (n + 1) s -
            b (n + 1) s * normSeq x0 x1 n s‖ ≤
            ‖normSeq x0 x1 (n + 1) s‖ + ‖a (n + 1) s - 1‖ * ‖normSeq x0 x1 (n + 1) s‖ +
            ‖b (n + 1) s‖ * ‖normSeq x0 x1 n s‖ := by
          calc _ ≤ ‖normSeq x0 x1 (n + 1) s + (a (n + 1) s - 1) * normSeq x0 x1 (n + 1) s‖ +
                ‖b (n + 1) s * normSeq x0 x1 n s‖ := norm_sub_le _ _
            _ ≤ ‖normSeq x0 x1 (n + 1) s‖ + ‖(a (n + 1) s - 1) * normSeq x0 x1 (n + 1) s‖ +
                ‖b (n + 1) s * normSeq x0 x1 n s‖ := by gcongr; exact norm_add_le _ _
            _ = _ := by rw [norm_mul, norm_mul]
        have hM0 : ‖normSeq x0 x1 n s‖ ≤ M := le_max_left _ _
        have hM1 : ‖normSeq x0 x1 (n + 1) s‖ ≤ M := le_max_right _ _
        have heps : ‖a (n + 1) s - 1‖ * ‖normSeq x0 x1 (n + 1) s‖ ≤ epsBnd r (n + 1) * M :=
          mul_le_mul ha hM1 (norm_nonneg _) (epsBnd_nonneg hr0 _)
        have hdel : ‖b (n + 1) s‖ * ‖normSeq x0 x1 n s‖ ≤ delBnd r (n + 1) * M :=
          mul_le_mul hb hM0 (norm_nonneg _) (delBnd_nonneg hr0 _)
        unfold cBnd
        linarith
      rw [Finset.prod_range_succ, max_le_iff]
      constructor
      · calc ‖normSeq x0 x1 (n + 1) s‖ ≤ (1 + cBnd r (n + 1)) * M := h1
          _ ≤ (1 + cBnd r (n + 1)) * (K * ∏ k ∈ Finset.range n, (1 + cBnd r (k + 1))) :=
              mul_le_mul_of_nonneg_left hih (by linarith)
          _ = K * ((∏ k ∈ Finset.range n, (1 + cBnd r (k + 1))) * (1 + cBnd r (n + 1))) := by ring
      · calc ‖normSeq x0 x1 (n + 2) s‖ ≤ (1 + cBnd r (n + 1)) * M := h2
          _ ≤ (1 + cBnd r (n + 1)) * (K * ∏ k ∈ Finset.range n, (1 + cBnd r (k + 1))) :=
              mul_le_mul_of_nonneg_left hih (by linarith)
          _ = K * ((∏ k ∈ Finset.range n, (1 + cBnd r (k + 1))) * (1 + cBnd r (n + 1))) := by ring
  intro n s hs
  have h1 : ‖normSeq x0 x1 n s‖ ≤ K * ∏ k ∈ Finset.range n, (1 + cBnd r (k + 1)) :=
    le_trans (le_max_left _ _) (hstep n s hs)
  have hprod : ∏ k ∈ Finset.range n, (1 + cBnd r (k + 1)) ≤
      Real.exp (∑ k ∈ Finset.range n, cBnd r (k + 1)) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro k _
      linarith [cBnd_nonneg hr0 (k + 1)]
    · intro k _
      rw [add_comm]
      exact Real.add_one_le_exp _
  have hsum : ∑ k ∈ Finset.range n, cBnd r (k + 1) ≤ ∑' k : ℕ, cBnd r (k + 1) :=
    (summable_cBnd hr0 hr1).sum_le_tsum (Finset.range n) (fun k _ => cBnd_nonneg hr0 (k + 1))
  calc ‖normSeq x0 x1 n s‖ ≤ K * ∏ k ∈ Finset.range n, (1 + cBnd r (k + 1)) := h1
    _ ≤ K * Real.exp (∑ k ∈ Finset.range n, cBnd r (k + 1)) := mul_le_mul_of_nonneg_left hprod hK
    _ ≤ K * Real.exp (∑' k : ℕ, cBnd r (k + 1)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hK

lemma normSeq_diff_bound {x0 x1 : ℂ → ℂ} {r K : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hK : 0 ≤ K)
    (hx : ∀ s : ℂ, ‖s‖ ≤ r → ‖x0 s‖ ≤ K ∧ ‖x1 s‖ ≤ K) (n : ℕ) {s : ℂ} (hs : ‖s‖ ≤ r) :
    ‖normSeq x0 x1 (n + 2) s - normSeq x0 x1 (n + 1) s‖ ≤
      cBnd r (n + 1) * (K * Real.exp (∑' k : ℕ, cBnd r (k + 1))) := by
  set M := K * Real.exp (∑' k : ℕ, cBnd r (k + 1))
  have hM0 : 0 ≤ M := by positivity
  have hx1 := normSeq_bound hr0 hr1 hK hx (n + 1) s hs
  have hx0 := normSeq_bound hr0 hr1 hK hx n s hs
  have ha := norm_a_sub_one_le hs hr1 (by omega : 1 ≤ n + 1)
  have hb := norm_b_le hs hr1 (by omega : 1 ≤ n + 1)
  have heq : normSeq x0 x1 (n + 2) s - normSeq x0 x1 (n + 1) s =
      (a (n + 1) s - 1) * normSeq x0 x1 (n + 1) s - b (n + 1) s * normSeq x0 x1 n s := by
    change a (n + 1) s * normSeq x0 x1 (n + 1) s - b (n + 1) s * normSeq x0 x1 n s -
      normSeq x0 x1 (n + 1) s = _
    ring
  rw [heq]
  calc ‖(a (n + 1) s - 1) * normSeq x0 x1 (n + 1) s - b (n + 1) s * normSeq x0 x1 n s‖
      ≤ ‖(a (n + 1) s - 1) * normSeq x0 x1 (n + 1) s‖ + ‖b (n + 1) s * normSeq x0 x1 n s‖ :=
        norm_sub_le _ _
    _ = ‖a (n + 1) s - 1‖ * ‖normSeq x0 x1 (n + 1) s‖ + ‖b (n + 1) s‖ * ‖normSeq x0 x1 n s‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ epsBnd r (n + 1) * M + delBnd r (n + 1) * M :=
        add_le_add (mul_le_mul ha hx1 (norm_nonneg _) (epsBnd_nonneg hr0 _))
          (mul_le_mul hb hx0 (norm_nonneg _) (delBnd_nonneg hr0 _))
    _ = cBnd r (n + 1) * M := by unfold cBnd; ring

def normLim (x0 x1 : ℂ → ℂ) (s : ℂ) : ℂ :=
  x1 s + ∑' n : ℕ, (normSeq x0 x1 (n + 2) s - normSeq x0 x1 (n + 1) s)

lemma normSeq_telescope (x0 x1 : ℂ → ℂ) (s : ℂ) (N : ℕ) :
    x1 s + ∑ n ∈ Finset.range N, (normSeq x0 x1 (n + 2) s - normSeq x0 x1 (n + 1) s) =
      normSeq x0 x1 (N + 1) s := by
  induction N with
  | zero => simp [normSeq]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    ring

lemma tendsto_normSeq {x0 x1 : ℂ → ℂ} {s : ℂ} (hs : ‖s‖ < 1) :
    Tendsto (fun N => normSeq x0 x1 N s) atTop (𝓝 (normLim x0 x1 s)) := by
  set r := ‖s‖
  set K := max ‖x0 s‖ ‖x1 s‖
  have hr0 : 0 ≤ r := norm_nonneg s
  have hK : 0 ≤ K := le_trans (norm_nonneg _) (le_max_left _ _)
  have hsum : Summable (fun n : ℕ => normSeq x0 x1 (n + 2) s - normSeq x0 x1 (n + 1) s) := by
    apply Summable.of_norm_bounded ((summable_cBnd hr0 hs).mul_right
      (K * Real.exp (∑' k : ℕ, cBnd r (k + 1))))
    intro n
    have hM := normSeq_diff_bound (x0 := fun _ => x0 s) (x1 := fun _ => x1 s) hr0 hs hK
      (fun _ _ => ⟨le_max_left _ _, le_max_right _ _⟩) n (le_refl r)
    have hconst : ∀ m, normSeq (fun _ => x0 s) (fun _ => x1 s) m s = normSeq x0 x1 m s := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        match m with
        | 0 => rfl
        | 1 => rfl
        | k + 2 =>
          simp only [normSeq]
          rw [ih (k + 1) (by omega), ih k (by omega)]
    simpa only [hconst] using hM
  have ht := hsum.hasSum.tendsto_sum_nat
  have ht2 := ht.const_add (x1 s)
  have ht3 : Tendsto (fun N => normSeq x0 x1 (N + 1) s) atTop (𝓝 (normLim x0 x1 s)) := by
    refine ht2.congr fun N => ?_
    exact normSeq_telescope x0 x1 s N
  exact (tendsto_add_atTop_iff_nat 1).mp ht3

lemma tendstoUniformlyOn_normSeq {x0 x1 : ℂ → ℂ} {r K : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hK : 0 ≤ K) (hx : ∀ s : ℂ, ‖s‖ ≤ r → ‖x0 s‖ ≤ K ∧ ‖x1 s‖ ≤ K) :
    TendstoUniformlyOn (fun N s => normSeq x0 x1 (N + 1) s) (normLim x0 x1)
      atTop {s : ℂ | ‖s‖ ≤ r} := by
  set M := K * Real.exp (∑' k : ℕ, cBnd r (k + 1))
  have hsum : Summable (fun n : ℕ => cBnd r (n + 1) * M) :=
    (summable_cBnd hr0 hr1).mul_right M
  have hu : TendstoUniformlyOn
      (fun (t : Finset ℕ) s => ∑ n ∈ t, (normSeq x0 x1 (n + 2) s - normSeq x0 x1 (n + 1) s))
      (fun s => ∑' n : ℕ, (normSeq x0 x1 (n + 2) s - normSeq x0 x1 (n + 1) s))
      atTop {s : ℂ | ‖s‖ ≤ r} :=
    tendstoUniformlyOn_tsum hsum (fun n s hs => normSeq_diff_bound hr0 hr1 hK hx n hs)
  rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
  intro ε hε
  obtain ⟨t0, ht0⟩ := eventually_atTop.mp (hu ε hε)
  refine eventually_atTop.mpr ⟨Finset.sup t0 id + 1, fun N hN s hs => ?_⟩
  have hsub : t0 ⊆ Finset.range N := by
    intro k hk
    rw [Finset.mem_range]
    have hle : k ≤ Finset.sup t0 id := Finset.le_sup (f := id) hk
    omega
  have hdist := ht0 (Finset.range N) hsub s hs
  rw [← normSeq_telescope x0 x1 s N]
  unfold normLim
  simpa only [dist_add_left] using hdist

lemma differentiableOn_d (j : ℕ) : DifferentiableOn ℂ (d j) {s : ℂ | ‖s‖ < 1} := by
  unfold d
  split_ifs
  · fun_prop
  · fun_prop

lemma differentiableOn_u : DifferentiableOn ℂ u {s : ℂ | ‖s‖ < 1} := by
  unfold u; fun_prop

lemma differentiableOn_w (j : ℕ) : DifferentiableOn ℂ (w j) {s : ℂ | ‖s‖ < 1} := by
  unfold w; fun_prop

lemma differentiableOn_a (j : ℕ) : DifferentiableOn ℂ (a j) {s : ℂ | ‖s‖ < 1} := by
  unfold a
  exact (differentiableOn_d j).div differentiableOn_u (fun _ hs => u_ne_zero hs)

lemma differentiableOn_b (j : ℕ) : DifferentiableOn ℂ (b j) {s : ℂ | ‖s‖ < 1} := by
  unfold b
  exact (differentiableOn_w (j - 1)).div (differentiableOn_u.pow 2)
    (fun _ hs => pow_ne_zero 2 (u_ne_zero hs))

lemma differentiableOn_normSeq {x0 x1 : ℂ → ℂ}
    (h0 : DifferentiableOn ℂ x0 {s : ℂ | ‖s‖ < 1})
    (h1 : DifferentiableOn ℂ x1 {s : ℂ | ‖s‖ < 1}) :
    ∀ n : ℕ, DifferentiableOn ℂ (normSeq x0 x1 n) {s : ℂ | ‖s‖ < 1} := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | k + 2 =>
      exact ((differentiableOn_a (k + 1)).mul (ih (k + 1) (by omega))).sub
        ((differentiableOn_b (k + 1)).mul (ih k (by omega)))

lemma analyticOnNhd_normLim {x0 x1 : ℂ → ℂ}
    (h0 : DifferentiableOn ℂ x0 {s : ℂ | ‖s‖ < 1})
    (h1 : DifferentiableOn ℂ x1 {s : ℂ | ‖s‖ < 1})
    (hbdd : ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ K ≥ 0, ∀ s : ℂ, ‖s‖ ≤ r → ‖x0 s‖ ≤ K ∧ ‖x1 s‖ ≤ K) :
    AnalyticOnNhd ℂ (normLim x0 x1) {s : ℂ | ‖s‖ < 1} := by
  have hopen : IsOpen {s : ℂ | ‖s‖ < 1} := by
    simpa [Metric.ball, dist_zero_right] using (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro s hs
  set r := (‖s‖ + 1) / 2 with hr_def
  have hs1 : ‖s‖ < 1 := hs
  have hr0 : 0 ≤ r := by rw [hr_def]; linarith [norm_nonneg s]
  have hr1 : r < 1 := by rw [hr_def]; linarith
  have hsr : ‖s‖ < r := by rw [hr_def]; linarith
  obtain ⟨K, hK, hx⟩ := hbdd r hr0 hr1
  have hunif := tendstoUniformlyOn_normSeq hr0 hr1 hK hx
  have hsub : Metric.ball (0 : ℂ) r ⊆ {z : ℂ | ‖z‖ ≤ r} := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact hz.le
  have hsub1 : Metric.ball (0 : ℂ) r ⊆ {z : ℂ | ‖z‖ < 1} := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact lt_trans hz hr1
  have hloc := (hunif.mono hsub).tendstoLocallyUniformlyOn
  have hdiff_ball : DifferentiableOn ℂ (normLim x0 x1) (Metric.ball (0 : ℂ) r) :=
    hloc.differentiableOn
      (Eventually.of_forall fun N => (differentiableOn_normSeq h0 h1 (N + 1)).mono hsub1)
      Metric.isOpen_ball
  have hs_ball : s ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]; exact hsr
  exact (hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds hs_ball)).differentiableWithinAt

def P_lim : ℂ → ℂ := normLim (fun _ => 0) (fun _ => 1)
def B_fn : ℂ → ℂ := normLim u (fun s => d 0 s)
def A_fn (s : ℂ) : ℂ := (1 - s ^ 4) * P_lim s

lemma analyticOnNhd_A : AnalyticOnNhd ℂ A_fn {s : ℂ | ‖s‖ < 1} := by
  have hP : AnalyticOnNhd ℂ P_lim {s : ℂ | ‖s‖ < 1} := by
    apply analyticOnNhd_normLim
    · exact differentiableOn_const 0
    · exact differentiableOn_const 1
    · intro r _ _
      exact ⟨1, by norm_num, fun _ _ => by simp⟩
  have hopen : IsOpen {s : ℂ | ‖s‖ < 1} := by
    simpa [Metric.ball, dist_zero_right] using (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))
  have hpoly : AnalyticOnNhd ℂ (fun s : ℂ => 1 - s ^ 4) {s : ℂ | ‖s‖ < 1} :=
    DifferentiableOn.analyticOnNhd (by fun_prop) hopen
  exact hpoly.mul hP

lemma analyticOnNhd_B : AnalyticOnNhd ℂ B_fn {s : ℂ | ‖s‖ < 1} := by
  apply analyticOnNhd_normLim differentiableOn_u (differentiableOn_d 0)
  intro r hr0 hr1
  refine ⟨4, by norm_num, fun s hs => ?_⟩
  constructor
  · unfold u
    rw [norm_pow]
    have h1 : ‖(1 : ℂ) - s ^ 2‖ ≤ 2 := by
      calc ‖(1 : ℂ) - s ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖s ^ 2‖ := norm_sub_le _ _
        _ = 1 + ‖s‖ ^ 2 := by rw [norm_one, norm_pow]
        _ ≤ 2 := by nlinarith [norm_nonneg s]
    nlinarith [norm_nonneg (1 - s ^ 2)]
  · unfold d
    simp only [ite_true]
    calc ‖1 - s ^ 2 - s‖ ≤ ‖1 - s ^ 2‖ + ‖s‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖s ^ 2‖) + ‖s‖ := by gcongr; exact norm_sub_le _ _
      _ = 1 + ‖s‖ ^ 2 + ‖s‖ := by rw [norm_one, norm_pow]
      _ ≤ 4 := by nlinarith [norm_nonneg s]

lemma Q_zero_eq_one : ∀ n : ℕ, Q n 0 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [Q, normSeq, u]
    | 1 => simp [Q, normSeq, d]
    | k + 2 =>
      change a (k + 1) 0 * Q (k + 1) 0 - b (k + 1) 0 * Q k 0 = 1
      rw [ih (k + 1) (by omega), ih k (by omega)]
      simp [a, b, d, w, u]

lemma B_zero_eq_one : B_fn 0 = 1 := by
  have ht : Tendsto (fun N => Q N 0) atTop (𝓝 (B_fn 0)) :=
    tendsto_normSeq (by simp)
  have hc : Tendsto (fun N => Q N 0) atTop (𝓝 1) := by
    simpa only [Q_zero_eq_one] using tendsto_const_nhds
  exact tendsto_nhds_unique ht hc

lemma B_zero_ne_zero : B_fn 0 ≠ 0 := by
  rw [B_zero_eq_one]; exact one_ne_zero

lemma eventually_tendsto_C :
    ∀ᶠ s : ℂ in 𝓝 0, Tendsto (fun N => C_fn N s) atTop (𝓝 (A_fn s / B_fn s)) := by
  have hBcont : ContinuousAt B_fn 0 :=
    (analyticOnNhd_B 0 (by simp)).continuousAt
  have hBne : ∀ᶠ s : ℂ in 𝓝 0, B_fn s ≠ 0 :=
    hBcont.eventually_ne B_zero_ne_zero
  have hsmall : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ ≤ 1 / 4 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
    rw [Metric.mem_ball, dist_zero_right] at hs
    exact hs.le
  filter_upwards [hBne, hsmall] with s hBs hs
  have hs1 : ‖s‖ < 1 := by linarith
  have hP : Tendsto (fun N => P (N + 1) s) atTop (𝓝 (P_lim s)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_normSeq hs1)
  have hQ : Tendsto (fun N => Q (N + 1) s) atTop (𝓝 (B_fn s)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_normSeq hs1)
  have hdiv : Tendsto (fun N => (1 - s ^ 4) * (P (N + 1) s / Q (N + 1) s)) atTop
      (𝓝 ((1 - s ^ 4) * (P_lim s / B_fn s))) :=
    (hP.div hQ hBs).const_mul (1 - s ^ 4)
  have hdiv' : Tendsto (fun N => C_fn (N + 1) s) atTop (𝓝 (A_fn s / B_fn s)) := by
    have heq : (1 - s ^ 4) * (P_lim s / B_fn s) = A_fn s / B_fn s := by
      unfold A_fn; ring
    rw [← heq]
    exact hdiv.congr fun N => (C_fn_eq_div_PQ hs N).symm
  exact (tendsto_add_atTop_iff_nat 1).mp hdiv'

/-! ### Section 4: No common zeros of A and B on the unit disk -/

def W (n : ℕ) (s : ℂ) : ℂ := P (n + 1) s * Q n s - P n s * Q (n + 1) s

lemma W_succ (n : ℕ) (s : ℂ) : W (n + 1) s = b (n + 1) s * W n s := by
  unfold W
  change (a (n + 1) s * P (n + 1) s - b (n + 1) s * P n s) * Q (n + 1) s -
    P (n + 1) s * (a (n + 1) s * Q (n + 1) s - b (n + 1) s * Q n s) =
    b (n + 1) s * (P (n + 1) s * Q n s - P n s * Q (n + 1) s)
  ring

lemma W_add (N m : ℕ) (s : ℂ) :
    W (N + m) s = W N s * ∏ k ∈ Finset.range m, b (N + 1 + k) s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show N + (m + 1) = (N + m) + 1 by omega, W_succ, ih, Finset.prod_range_succ]
    have hidx : N + m + 1 = N + 1 + m := by omega
    rw [hidx]
    ring

lemma W_one {s : ℂ} (hu : u s ≠ 0) : W 1 s = w 0 s / u s := by
  unfold W
  change (a 1 s * 1 - b 1 s * 0) * d 0 s - 1 * (a 1 s * d 0 s - b 1 s * u s) = w 0 s / u s
  simp only [b, Nat.sub_self]
  field_simp [hu]
  ring

lemma b_ne_zero {s : ℂ} (hs0 : s ≠ 0) (hs1 : ‖s‖ < 1) {n : ℕ} (hn : 1 ≤ n) : b n s ≠ 0 := by
  rw [b_eq hn]
  exact div_ne_zero (pow_ne_zero 2 (pow_ne_zero _ hs0)) (pow_ne_zero 2 (u_ne_zero hs1))

lemma W_ne_zero {s : ℂ} (hs0 : s ≠ 0) (hs1 : ‖s‖ < 1) {n : ℕ} (hn : 1 ≤ n) : W n s ≠ 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 1 + m := ⟨n - 1, by omega⟩
  rw [W_add]
  apply mul_ne_zero
  · rw [W_one (u_ne_zero hs1)]
    exact div_ne_zero (pow_ne_zero 2 (pow_ne_zero 3 hs0)) (u_ne_zero hs1)
  · apply Finset.prod_ne_zero_iff.mpr
    intro k _
    exact b_ne_zero hs0 hs1 (by omega)

lemma recessive_decay {s : ℂ} (hs1 : ‖s‖ < 1) :
    ∃ N : ℕ, 1 ≤ N ∧
      (∀ k ≥ N, ‖a k s - 1‖ ≤ 1 / 8 ∧ ‖b k s‖ ≤ 1 / 32) ∧
      ∀ x : ℕ → ℂ,
        (∀ k, x (k + 2) = a (k + 1) s * x (k + 1) - b (k + 1) s * x k) →
        Tendsto x atTop (𝓝 0) →
        ∀ k ≥ N, ‖x (k + 1)‖ ≤ 3 * ‖b (k + 1) s‖ * ‖x k‖ := by
  set r := ‖s‖
  have hr0 : 0 ≤ r := norm_nonneg s
  have hsum_eps : Summable (fun k : ℕ => epsBnd r (k + 1)) := by
    have h := summable_cBnd hr0 hs1
    exact Summable.of_nonneg_of_le (fun k => epsBnd_nonneg hr0 _)
      (fun k => le_add_of_nonneg_right (delBnd_nonneg hr0 _)) h
  have hsum_del : Summable (fun k : ℕ => delBnd r (k + 1)) := by
    have h := summable_cBnd hr0 hs1
    exact Summable.of_nonneg_of_le (fun k => delBnd_nonneg hr0 _)
      (fun k => le_add_of_nonneg_left (epsBnd_nonneg hr0 _)) h
  have hsum_comb : Summable (fun k : ℕ => epsBnd r (k + 1) + 2 * delBnd r (k + 1)) :=
    hsum_eps.add (hsum_del.mul_left 2)
  have htail : Tendsto (fun M => ∑' k : ℕ, (epsBnd r (M + k + 1) + 2 * delBnd r (M + k + 1)))
      atTop (𝓝 0) := by
    have ht := hsum_comb.hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun M => (∑' k, (epsBnd r (k + 1) + 2 * delBnd r (k + 1))) -
        ∑ k ∈ Finset.range M, (epsBnd r (k + 1) + 2 * delBnd r (k + 1))) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := ∑' k : ℕ, (epsBnd r (k + 1) + 2 * delBnd r (k + 1)))).sub ht
    refine hsub.congr fun M => ?_
    have heq := hsum_comb.sum_add_tsum_nat_add M
    have hshift : (∑' k, (epsBnd r (k + M + 1) + 2 * delBnd r (k + M + 1))) =
        (∑' k, (epsBnd r (M + k + 1) + 2 * delBnd r (M + k + 1))) := by
      congr 1; ext k; rw [add_comm k M]
    rw [← hshift]
    linarith
  have heps0 : Tendsto (fun k => epsBnd r (k + 1)) atTop (𝓝 0) := hsum_eps.tendsto_atTop_zero
  have hdel0 : Tendsto (fun k => delBnd r (k + 1)) atTop (𝓝 0) := hsum_del.tendsto_atTop_zero
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (heps0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)))
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp (hdel0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 32)))
  obtain ⟨N3, hN3⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set N := max (max N1 N2) N3 + 1
  refine ⟨N, by omega, ?_, ?_⟩
  · intro k hk
    have hk1 : 1 ≤ k := by omega
    have hkm1 : k - 1 ≥ N1 := by omega
    have hkm2 : k - 1 ≥ N2 := by omega
    have h1 := norm_a_sub_one_le (le_refl r) hs1 hk1
    have h2 := norm_b_le (le_refl r) hs1 hk1
    have he1 := hN1 (k - 1) hkm1
    have hd1 := hN2 (k - 1) hkm2
    rw [Nat.sub_add_cancel hk1] at he1 hd1
    exact ⟨by linarith, by linarith⟩
  · intro x hrec hx0
    have hhalf : ∀ k ≥ N, ‖x (k + 1)‖ ≤ (1 / 2 : ℝ) * ‖x k‖ := by
      intro k hk
      by_contra hlt
      push Not at hlt
      have hxpos : 0 < ‖x (k + 1)‖ := lt_of_le_of_lt (by positivity) hlt
      set g := fun m : ℕ => epsBnd r (k + 1 + m) + 2 * delBnd r (k + 1 + m)
      have hg_nonneg : ∀ m, 0 ≤ g m := fun m => by
        dsimp only [g]
        linarith [epsBnd_nonneg hr0 (k + 1 + m), delBnd_nonneg hr0 (k + 1 + m)]
      have hg_le : ∀ m, g m ≤ 3 / 16 := by
        intro m
        dsimp only [g]
        have he1 := hN1 (k + m) (by omega)
        have hd1 := hN2 (k + m) (by omega)
        rw [show k + m + 1 = k + 1 + m by omega] at he1 hd1
        linarith
      have hsum_g : ∀ M, ∑ m ∈ Finset.range M, g m ≤ 1 / 2 := by
        intro M
        have hsum_shifted : Summable g := by
          have := (summable_nat_add_iff k).mpr hsum_comb
          refine this.congr fun m => ?_
          dsimp only [g]
          rw [show m + k + 1 = k + 1 + m by omega]
        have hle1 : ∑ m ∈ Finset.range M, g m ≤ ∑' m, g m :=
          hsum_shifted.sum_le_tsum (Finset.range M) (fun m _ => hg_nonneg m)
        have htail_k : ∑' m, g m ≤ ∑' m, (epsBnd r (N3 + m + 1) + 2 * delBnd r (N3 + m + 1)) := by
          have hsum_N3 : Summable (fun m => epsBnd r (N3 + m + 1) + 2 * delBnd r (N3 + m + 1)) := by
            have := (summable_nat_add_iff N3).mpr hsum_comb
            refine this.congr fun m => ?_
            rw [show m + N3 + 1 = N3 + m + 1 by omega]
          have hsplit := hsum_N3.sum_add_tsum_nat_add (k - N3)
          have hge0 : 0 ≤ ∑ m ∈ Finset.range (k - N3),
              (epsBnd r (N3 + m + 1) + 2 * delBnd r (N3 + m + 1)) :=
            Finset.sum_nonneg fun m _ => by
              linarith [epsBnd_nonneg hr0 (N3 + m + 1), delBnd_nonneg hr0 (N3 + m + 1)]
          have hshift : (∑' m, (epsBnd r (N3 + (m + (k - N3)) + 1) +
              2 * delBnd r (N3 + (m + (k - N3)) + 1))) = ∑' m, g m := by
            congr 1; ext m; dsimp only [g]
            have : N3 + (m + (k - N3)) + 1 = k + 1 + m := by omega
            rw [this]
          linarith
        have hlt_N3 := hN3 N3 (le_refl N3)
        linarith
      have hind : ∀ M : ℕ,
          (1 - ∑ m ∈ Finset.range M, g m) * ‖x (k + 1)‖ ≤ ‖x (k + 1 + M)‖ ∧
          (1 / 2 : ℝ) * ‖x (k + M)‖ < ‖x (k + 1 + M)‖ := by
        intro M
        induction M with
        | zero =>
          simp only [Finset.range_zero, Finset.sum_empty, sub_zero, one_mul, add_zero]
          exact ⟨le_rfl, hlt⟩
        | succ M ih =>
          obtain ⟨ih1, ih2⟩ := ih
          have hposM : 0 < ‖x (k + 1 + M)‖ := by
            have hS := hsum_g M
            nlinarith
          have haM : ‖a (k + 1 + M) s - 1‖ ≤ epsBnd r (k + 1 + M) :=
            norm_a_sub_one_le (le_refl r) hs1 (by omega)
          have hbM : ‖b (k + 1 + M) s‖ ≤ delBnd r (k + 1 + M) :=
            norm_b_le (le_refl r) hs1 (by omega)
          have hrecM : x (k + 1 + (M + 1)) =
              x (k + 1 + M) + (a (k + 1 + M) s - 1) * x (k + 1 + M) -
              b (k + 1 + M) s * x (k + M) := by
            have := hrec (k + M)
            rw [show k + M + 2 = k + 1 + (M + 1) by omega,
                show k + M + 1 = k + 1 + M by omega] at this
            rw [this]; ring
          have hstep : (1 - g M) * ‖x (k + 1 + M)‖ ≤ ‖x (k + 1 + (M + 1))‖ := by
            rw [hrecM]
            have htr1 : ‖x (k + 1 + M)‖ - ‖(a (k + 1 + M) s - 1) * x (k + 1 + M) -
                b (k + 1 + M) s * x (k + M)‖ ≤
                ‖x (k + 1 + M) + (a (k + 1 + M) s - 1) * x (k + 1 + M) -
                  b (k + 1 + M) s * x (k + M)‖ := by
              have heq2 : x (k + 1 + M) + (a (k + 1 + M) s - 1) * x (k + 1 + M) -
                  b (k + 1 + M) s * x (k + M) =
                  x (k + 1 + M) - (-(a (k + 1 + M) s - 1) * x (k + 1 + M) +
                  b (k + 1 + M) s * x (k + M)) := by ring
              rw [heq2]
              have h := norm_sub_norm_le (x (k + 1 + M))
                (-(a (k + 1 + M) s - 1) * x (k + 1 + M) + b (k + 1 + M) s * x (k + M))
              have hneg : ‖-(a (k + 1 + M) s - 1) * x (k + 1 + M) + b (k + 1 + M) s * x (k + M)‖ =
                  ‖(a (k + 1 + M) s - 1) * x (k + 1 + M) - b (k + 1 + M) s * x (k + M)‖ := by
                rw [← norm_neg]; congr 1; ring
              rw [hneg] at h
              exact h
            have htr2 : ‖(a (k + 1 + M) s - 1) * x (k + 1 + M) - b (k + 1 + M) s * x (k + M)‖ ≤
                g M * ‖x (k + 1 + M)‖ := by
              calc _ ≤ ‖(a (k + 1 + M) s - 1) * x (k + 1 + M)‖ +
                    ‖b (k + 1 + M) s * x (k + M)‖ := norm_sub_le _ _
                _ = ‖a (k + 1 + M) s - 1‖ * ‖x (k + 1 + M)‖ +
                    ‖b (k + 1 + M) s‖ * ‖x (k + M)‖ := by rw [norm_mul, norm_mul]
                _ ≤ epsBnd r (k + 1 + M) * ‖x (k + 1 + M)‖ +
                    delBnd r (k + 1 + M) * (2 * ‖x (k + 1 + M)‖) := by
                    have hxm : ‖x (k + M)‖ ≤ 2 * ‖x (k + 1 + M)‖ := by linarith
                    exact add_le_add
                      (mul_le_mul_of_nonneg_right haM (norm_nonneg _))
                      (mul_le_mul hbM hxm (norm_nonneg _) (delBnd_nonneg hr0 _))
                _ = g M * ‖x (k + 1 + M)‖ := by dsimp only [g]; ring
            linarith
          have hgM := hg_le M
          have hS_nn : 0 ≤ ∑ m ∈ Finset.range M, g m := Finset.sum_nonneg fun m _ => hg_nonneg m
          constructor
          · rw [Finset.sum_range_succ]
            have h1 : (1 - (∑ m ∈ Finset.range M, g m + g M)) * ‖x (k + 1)‖ ≤
                (1 - g M) * ((1 - ∑ m ∈ Finset.range M, g m) * ‖x (k + 1)‖) := by
              have hprod : 0 ≤ g M * (∑ m ∈ Finset.range M, g m) := mul_nonneg (hg_nonneg M) hS_nn
              nlinarith
            have h2 : (1 - g M) * ((1 - ∑ m ∈ Finset.range M, g m) * ‖x (k + 1)‖) ≤
                (1 - g M) * ‖x (k + 1 + M)‖ :=
              mul_le_mul_of_nonneg_left ih1 (by linarith)
            linarith
          · rw [show k + (M + 1) = k + 1 + M by omega]
            nlinarith
      have hlow : ∀ M : ℕ, (1 / 2 : ℝ) * ‖x (k + 1)‖ ≤ ‖x (k + 1 + M)‖ := by
        intro M
        have h1 := (hind M).1
        have hS := hsum_g M
        nlinarith
      have hnorm0 : Tendsto (fun M => ‖x (k + 1 + M)‖) atTop (𝓝 0) := by
        have h1 := hx0.norm
        rw [norm_zero] at h1
        exact (h1.comp (tendsto_add_atTop_nat (k + 1))).congr (fun M => by
          change ‖x (M + (k + 1))‖ = ‖x (k + 1 + M)‖
          rw [add_comm])
      have hlim : (1 / 2 : ℝ) * ‖x (k + 1)‖ ≤ 0 :=
        ge_of_tendsto' hnorm0 hlow
      linarith
    intro k hk
    have ha : ‖a (k + 1) s - 1‖ ≤ 1 / 8 := by
      have h1 := norm_a_sub_one_le (le_refl r) hs1 (by omega : 1 ≤ k + 1)
      have he1 := hN1 k (by omega)
      linarith
    have ha_lb : (7 / 8 : ℝ) ≤ ‖a (k + 1) s‖ := by
      have htr := norm_sub_norm_le (1 : ℂ) (1 - a (k + 1) s)
      rw [sub_sub_cancel, norm_one, norm_sub_rev] at htr
      linarith
    have hrec_k : a (k + 1) s * x (k + 1) = x (k + 2) + b (k + 1) s * x k := by
      have := hrec k
      linear_combination -this
    have htr : ‖a (k + 1) s‖ * ‖x (k + 1)‖ ≤ ‖x (k + 2)‖ + ‖b (k + 1) s‖ * ‖x k‖ := by
      rw [← norm_mul, hrec_k]
      calc ‖x (k + 2) + b (k + 1) s * x k‖ ≤ ‖x (k + 2)‖ + ‖b (k + 1) s * x k‖ := norm_add_le _ _
        _ = ‖x (k + 2)‖ + ‖b (k + 1) s‖ * ‖x k‖ := by rw [norm_mul]
    have hh : ‖x (k + 2)‖ ≤ (1 / 2 : ℝ) * ‖x (k + 1)‖ := hhalf (k + 1) (by omega)
    have h1 : (7 / 8 : ℝ) * ‖x (k + 1)‖ ≤ ‖a (k + 1) s‖ * ‖x (k + 1)‖ :=
      mul_le_mul_of_nonneg_right ha_lb (norm_nonneg _)
    have h2 : 0 ≤ ‖b (k + 1) s‖ * ‖x k‖ := by positivity
    rw [mul_assoc]
    linarith

lemma A_ne_zero_of_B_eq_zero {s : ℂ} (hs1 : ‖s‖ < 1) (hB : B_fn s = 0) : A_fn s ≠ 0 := by
  intro hA
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0] at hB; exact B_zero_ne_zero hB
  have h1s4 : (1 : ℂ) - s ^ 4 ≠ 0 := by
    intro h0
    have h1 : s ^ 4 = 1 := (sub_eq_zero.mp h0).symm
    have h2 : ‖s‖ ^ 4 = 1 := by rw [← norm_pow, h1, norm_one]
    have h3 : ‖s‖ ^ 4 < 1 := pow_lt_one₀ (norm_nonneg s) hs1 (by norm_num)
    linarith
  have hP0 : P_lim s = 0 := by
    unfold A_fn at hA
    rcases mul_eq_zero.mp hA with h | h
    · exact absurd h h1s4
    · exact h
  obtain ⟨N, hN1, hN_ab, hdecay⟩ := recessive_decay hs1
  have hP_dec := hdecay (fun n => P n s) (fun _ => rfl) (hP0 ▸ tendsto_normSeq hs1)
  have hQ_dec := hdecay (fun n => Q n s) (fun _ => rfl) (hB ▸ tendsto_normSeq hs1)
  have hP_prod : ∀ m : ℕ,
      ‖P (N + m) s‖ ≤ ‖P N s‖ * ∏ k ∈ Finset.range m, (3 * ‖b (N + 1 + k) s‖) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show N + (m + 1) = (N + m) + 1 by omega, Finset.prod_range_succ]
      have h1 : ‖P (N + m + 1) s‖ ≤ 3 * ‖b (N + m + 1) s‖ * ‖P (N + m) s‖ :=
        hP_dec (N + m) (by omega)
      rw [show N + m + 1 = N + 1 + m by omega] at h1
      have h1' : ‖P (N + m + 1) s‖ ≤ 3 * ‖b (N + 1 + m) s‖ * ‖P (N + m) s‖ := by
        simpa only [show N + m + 1 = N + 1 + m by omega] using h1
      calc ‖P (N + m + 1) s‖ ≤ 3 * ‖b (N + 1 + m) s‖ * ‖P (N + m) s‖ := h1'
        _ ≤ 3 * ‖b (N + 1 + m) s‖ * (‖P N s‖ * ∏ k ∈ Finset.range m, (3 * ‖b (N + 1 + k) s‖)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ‖P N s‖ * ((∏ k ∈ Finset.range m, (3 * ‖b (N + 1 + k) s‖)) * (3 * ‖b (N + 1 + m) s‖)) := by ring
  have hQ_prod : ∀ m : ℕ,
      ‖Q (N + m) s‖ ≤ ‖Q N s‖ * ∏ k ∈ Finset.range m, (3 * ‖b (N + 1 + k) s‖) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show N + (m + 1) = (N + m) + 1 by omega, Finset.prod_range_succ]
      have h1 : ‖Q (N + m + 1) s‖ ≤ 3 * ‖b (N + m + 1) s‖ * ‖Q (N + m) s‖ :=
        hQ_dec (N + m) (by omega)
      have h1' : ‖Q (N + m + 1) s‖ ≤ 3 * ‖b (N + 1 + m) s‖ * ‖Q (N + m) s‖ := by
        have hidx : N + m + 1 = N + 1 + m := by omega
        calc ‖Q (N + m + 1) s‖ ≤ 3 * ‖b (N + m + 1) s‖ * ‖Q (N + m) s‖ := h1
          _ = 3 * ‖b (N + 1 + m) s‖ * ‖Q (N + m) s‖ := by rw [hidx]
      calc ‖Q (N + m + 1) s‖ ≤ 3 * ‖b (N + 1 + m) s‖ * ‖Q (N + m) s‖ := h1'
        _ ≤ 3 * ‖b (N + 1 + m) s‖ * (‖Q N s‖ * ∏ k ∈ Finset.range m, (3 * ‖b (N + 1 + k) s‖)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = ‖Q N s‖ * ((∏ k ∈ Finset.range m, (3 * ‖b (N + 1 + k) s‖)) * (3 * ‖b (N + 1 + m) s‖)) := by ring
  have hW_bound : ∀ m : ℕ, ‖W N s‖ ≤ 2 * ‖P N s‖ * ‖Q N s‖ * (1 / 2 : ℝ) ^ m := by
    intro m
    have hPstep : ‖P (N + m + 1) s‖ ≤ ‖P (N + m) s‖ := by
      have h1 := hP_dec (N + m) (by omega)
      have hb1 := (hN_ab (N + m + 1) (by omega)).2
      nlinarith [norm_nonneg (P (N + m) s)]
    have hQstep : ‖Q (N + m + 1) s‖ ≤ ‖Q (N + m) s‖ := by
      have h1 := hQ_dec (N + m) (by omega)
      have hb1 := (hN_ab (N + m + 1) (by omega)).2
      nlinarith [norm_nonneg (Q (N + m) s)]
    set Pprod3 := ∏ k ∈ Finset.range m, (3 * ‖b (N + 1 + k) s‖)
    set Pprod1 := ∏ k ∈ Finset.range m, ‖b (N + 1 + k) s‖
    have hPprod1_pos : 0 < Pprod1 := Finset.prod_pos fun k _ =>
      norm_pos_iff.mpr (b_ne_zero hs0 hs1 (by omega))
    have hW_lhs : ‖W (N + m) s‖ = ‖W N s‖ * Pprod1 := by
      rw [W_add, norm_mul, norm_prod]
    have hW_rhs : ‖W (N + m) s‖ ≤ 2 * ‖P N s‖ * ‖Q N s‖ * Pprod3 ^ 2 := by
      unfold W
      have htr : ‖P (N + m + 1) s * Q (N + m) s - P (N + m) s * Q (N + m + 1) s‖ ≤
          ‖P (N + m + 1) s‖ * ‖Q (N + m) s‖ + ‖P (N + m) s‖ * ‖Q (N + m + 1) s‖ := by
        calc _ ≤ ‖P (N + m + 1) s * Q (N + m) s‖ + ‖P (N + m) s * Q (N + m + 1) s‖ := norm_sub_le _ _
          _ = _ := by rw [norm_mul, norm_mul]
      have hPQ : ‖P (N + m) s‖ * ‖Q (N + m) s‖ ≤ (‖P N s‖ * Pprod3) * (‖Q N s‖ * Pprod3) :=
        mul_le_mul (hP_prod m) (hQ_prod m) (norm_nonneg _) (by positivity)
      have h1 : ‖P (N + m + 1) s‖ * ‖Q (N + m) s‖ ≤ ‖P (N + m) s‖ * ‖Q (N + m) s‖ :=
        mul_le_mul_of_nonneg_right hPstep (norm_nonneg _)
      have h2 : ‖P (N + m) s‖ * ‖Q (N + m + 1) s‖ ≤ ‖P (N + m) s‖ * ‖Q (N + m) s‖ :=
        mul_le_mul_of_nonneg_left hQstep (norm_nonneg _)
      linarith
    have hPprod3_sq : Pprod3 ^ 2 = (∏ k ∈ Finset.range m, (9 * ‖b (N + 1 + k) s‖)) * Pprod1 := by
      dsimp only [Pprod3, Pprod1]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro k _
      ring
    have hPprod9 : ∏ k ∈ Finset.range m, (9 * ‖b (N + 1 + k) s‖) ≤ (1 / 2 : ℝ) ^ m := by
      calc ∏ k ∈ Finset.range m, (9 * ‖b (N + 1 + k) s‖)
          ≤ ∏ _k ∈ Finset.range m, (1 / 2 : ℝ) := by
            apply Finset.prod_le_prod
            · intro k _; positivity
            · intro k _
              have hb1 := (hN_ab (N + 1 + k) (by omega)).2
              linarith
        _ = (1 / 2 : ℝ) ^ m := by simp
    have hmul : ‖W N s‖ * Pprod1 ≤ (2 * ‖P N s‖ * ‖Q N s‖ * (1 / 2 : ℝ) ^ m) * Pprod1 := by
      calc ‖W N s‖ * Pprod1 = ‖W (N + m) s‖ := hW_lhs.symm
        _ ≤ 2 * ‖P N s‖ * ‖Q N s‖ * Pprod3 ^ 2 := hW_rhs
        _ = 2 * ‖P N s‖ * ‖Q N s‖ * (∏ k ∈ Finset.range m, (9 * ‖b (N + 1 + k) s‖)) * Pprod1 := by
            rw [hPprod3_sq]; ring
        _ ≤ 2 * ‖P N s‖ * ‖Q N s‖ * (1 / 2 : ℝ) ^ m * Pprod1 := by
            gcongr
    exact le_of_mul_le_mul_right hmul hPprod1_pos
  have htend : Tendsto (fun m : ℕ => 2 * ‖P N s‖ * ‖Q N s‖ * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (2 * ‖P N s‖ * ‖Q N s‖)
  have hle0 : ‖W N s‖ ≤ 0 := ge_of_tendsto' htend hW_bound
  have hpos : 0 < ‖W N s‖ := norm_pos_iff.mpr (W_ne_zero hs0 hs1 hN1)
  linarith

/-! ### Section 5: Real restriction and Sturm sign-change argument -/

def ur (t : ℝ) : ℝ := (1 - t ^ 2) ^ 2

def dr (j : ℕ) (t : ℝ) : ℝ :=
  if j = 0 then 1 - t ^ 2 - t
  else (1 - t ^ 2) ^ 2 - t ^ (2 * j + 1) * (1 + t ^ 2)

def wr (j : ℕ) (t : ℝ) : ℝ := (t ^ (2 * j + 3)) ^ 2

def ar (j : ℕ) (t : ℝ) : ℝ := dr j t / ur t

def br (j : ℕ) (t : ℝ) : ℝ := wr (j - 1) t / (ur t) ^ 2

def qr : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => dr 0 t
  | n + 2, t => dr (n + 1) t * qr (n + 1) t - wr n t * qr n t

def Qr : ℕ → ℝ → ℝ
  | 0, t => ur t
  | 1, t => dr 0 t
  | n + 2, t => ar (n + 1) t * Qr (n + 1) t - br (n + 1) t * Qr n t

def Br (t : ℝ) : ℝ := (B_fn (t : ℂ)).re

lemma u_ofReal (t : ℝ) : u (t : ℂ) = (ur t : ℂ) := by
  unfold u ur; push_cast; rfl

lemma d_ofReal (j : ℕ) (t : ℝ) : d j (t : ℂ) = (dr j t : ℂ) := by
  unfold d dr; split_ifs <;> (push_cast; rfl)

lemma w_ofReal (j : ℕ) (t : ℝ) : w j (t : ℂ) = (wr j t : ℂ) := by
  unfold w wr; push_cast; rfl

lemma a_ofReal (j : ℕ) (t : ℝ) : a j (t : ℂ) = (ar j t : ℂ) := by
  unfold a ar; rw [d_ofReal, u_ofReal]; push_cast; rfl

lemma b_ofReal (j : ℕ) (t : ℝ) : b j (t : ℂ) = (br j t : ℂ) := by
  unfold b br; rw [w_ofReal, u_ofReal]; push_cast; rfl

lemma q_ofReal : ∀ (n : ℕ) (t : ℝ), q n (t : ℂ) = (qr n t : ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t
    match n with
    | 0 => simp [q, unnormSeq, qr]
    | 1 => simp [q, unnormSeq, qr, d_ofReal]
    | k + 2 =>
      change d (k + 1) (t : ℂ) * q (k + 1) (t : ℂ) - w k (t : ℂ) * q k (t : ℂ) =
        ((dr (k + 1) t * qr (k + 1) t - wr k t * qr k t : ℝ) : ℂ)
      rw [d_ofReal, w_ofReal, ih (k + 1) (by omega), ih k (by omega)]
      push_cast; rfl

lemma Q_ofReal : ∀ (n : ℕ) (t : ℝ), Q n (t : ℂ) = (Qr n t : ℂ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t
    match n with
    | 0 => simp [Q, normSeq, Qr, u_ofReal]
    | 1 => simp [Q, normSeq, Qr, d_ofReal]
    | k + 2 =>
      change a (k + 1) (t : ℂ) * Q (k + 1) (t : ℂ) - b (k + 1) (t : ℂ) * Q k (t : ℂ) =
        ((ar (k + 1) t * Qr (k + 1) t - br (k + 1) t * Qr k t : ℝ) : ℂ)
      rw [a_ofReal, b_ofReal, ih (k + 1) (by omega), ih k (by omega)]
      push_cast; rfl

lemma B_ofReal_eq {t : ℝ} (ht : |t| < 1) : B_fn (t : ℂ) = (Br t : ℂ) := by
  have ht' : ‖(t : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht
  have hQ : Tendsto (fun N => Q N (t : ℂ)) atTop (𝓝 (B_fn (t : ℂ))) := tendsto_normSeq ht'
  have him : Tendsto (fun N => (Q N (t : ℂ)).im) atTop (𝓝 (B_fn (t : ℂ)).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hQ
  have him0 : (fun N => (Q N (t : ℂ)).im) = fun _ => 0 := by
    ext N; rw [Q_ofReal, Complex.ofReal_im]
  rw [him0] at him
  have hBim : (B_fn (t : ℂ)).im = 0 := tendsto_nhds_unique him tendsto_const_nhds
  apply Complex.ext
  · simp [Br]
  · simp [hBim]

lemma tendsto_Qr {t : ℝ} (ht : |t| < 1) : Tendsto (fun N => Qr N t) atTop (𝓝 (Br t)) := by
  have ht' : ‖(t : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht
  have hQ : Tendsto (fun N => Q N (t : ℂ)) atTop (𝓝 (B_fn (t : ℂ))) := tendsto_normSeq ht'
  have hre : Tendsto (fun N => (Q N (t : ℂ)).re) atTop (𝓝 (B_fn (t : ℂ)).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp hQ
  refine hre.congr fun N => ?_
  rw [Q_ofReal, Complex.ofReal_re]

lemma ur_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 0 < ur t := by
  unfold ur
  have : 0 < 1 - t ^ 2 := by nlinarith
  positivity

lemma br_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {n : ℕ} (_hn : 1 ≤ n) : 0 < br n t := by
  unfold br wr
  have hu := ur_pos ht0 ht1
  positivity

lemma Qr_eq_qr_div {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (n : ℕ) :
    Qr (n + 1) t = qr (n + 1) t / (ur t) ^ n := by
  have ht' : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht1
  have h := Q_eq_q_div (u_ne_zero ht') n
  rw [Q_ofReal, q_ofReal, u_ofReal] at h
  exact_mod_cast h

lemma qr_at_one : ∀ n : ℕ, qr n 1 = (-1 : ℝ) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [qr]
    | 1 => simp [qr, dr]
    | k + 2 =>
      change dr (k + 1) 1 * qr (k + 1) 1 - wr k 1 * qr k 1 = (-1 : ℝ) ^ (k + 2)
      rw [ih (k + 1) (by omega), ih k (by omega)]
      simp only [dr, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, one_pow,
        sub_self, zero_pow (by norm_num : 2 ≠ 0), one_mul, wr]
      ring

lemma continuous_qr : ∀ n : ℕ, Continuous (qr n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact continuous_const
    | 1 =>
      change Continuous (fun t : ℝ => 1 - t ^ 2 - t)
      fun_prop
    | k + 2 =>
      have hd : Continuous (dr (k + 1)) := by
        unfold dr; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]; fun_prop
      have hw : Continuous (wr k) := by unfold wr; fun_prop
      exact (hd.mul (ih (k + 1) (by omega))).sub (hw.mul (ih k (by omega)))

lemma continuousOn_Qr : ∀ n : ℕ, ContinuousOn (Qr n) (Set.Ioo 0 1) := by
  intro n
  match n with
  | 0 =>
    have hc : Continuous (Qr 0) := by
      change Continuous (fun t : ℝ => (1 - t ^ 2) ^ 2)
      fun_prop
    exact hc.continuousOn
  | k + 1 =>
    have hc : ContinuousOn (fun t => qr (k + 1) t / (ur t) ^ k) (Set.Ioo 0 1) := by
      apply ContinuousOn.div (continuous_qr (k + 1)).continuousOn
      · exact (by unfold ur; fun_prop : Continuous (fun t => (ur t) ^ k)).continuousOn
      · intro t ht; exact pow_ne_zero k (ur_pos ht.1 ht.2).ne'
    exact hc.congr fun t ht => Qr_eq_qr_div ht.1 ht.2 k

lemma Qr_not_both_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ n : ℕ, ¬ (Qr n t = 0 ∧ Qr (n + 1) t = 0) := by
  intro n
  induction n with
  | zero =>
    rintro ⟨h0, _⟩
    have := ur_pos ht0 ht1
    change ur t = 0 at h0
    linarith
  | succ n ih =>
    rintro ⟨h1, h2⟩
    apply ih
    refine ⟨?_, h1⟩
    have hrec : Qr (n + 2) t = ar (n + 1) t * Qr (n + 1) t - br (n + 1) t * Qr n t := rfl
    rw [h1, h2, mul_zero, zero_sub] at hrec
    have hb := br_pos ht0 ht1 (by omega : 1 ≤ n + 1)
    nlinarith

lemma Qr_sturm_zero {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {n : ℕ} (h0 : Qr (n + 1) t = 0) :
    Qr n t * Qr (n + 2) t < 0 := by
  have hne : Qr n t ≠ 0 := fun h => Qr_not_both_zero ht0 ht1 n ⟨h, h0⟩
  have hrec : Qr (n + 2) t = ar (n + 1) t * Qr (n + 1) t - br (n + 1) t * Qr n t := rfl
  rw [h0, mul_zero, zero_sub] at hrec
  rw [hrec]
  have hb := br_pos ht0 ht1 (by omega : 1 ≤ n + 1)
  have hsq : 0 < (Qr n t) ^ 2 := sq_pos_of_ne_zero hne
  nlinarith

def scTerm (t : ℝ) (j : ℕ) : ℕ :=
  if Qr j t * Qr (j + 1) t < 0 ∨ Qr j t = 0 then 1 else 0

def V (N : ℕ) (t : ℝ) : ℕ :=
  ∑ j ∈ Finset.range N, scTerm t j

lemma scTerm_pair_one {x y z : ℝ} (hxz : x * z < 0) :
    (if x * y < 0 ∨ x = 0 then (1 : ℕ) else 0) +
    (if y * z < 0 ∨ y = 0 then (1 : ℕ) else 0) = 1 := by
  have hx0 : x ≠ 0 := fun h => by rw [h, zero_mul] at hxz; exact lt_irrefl 0 hxz
  have hz0 : z ≠ 0 := fun h => by rw [h, mul_zero] at hxz; exact lt_irrefl 0 hxz
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rcases lt_or_gt_of_ne hx0 with hx | hx
    · have hz : 0 < z := by nlinarith
      have h1 : ¬ (x * y < 0 ∨ x = 0) := by
        push Not; exact ⟨by nlinarith, hx0⟩
      have h2 : y * z < 0 ∨ y = 0 := Or.inl (by nlinarith)
      simp [h1, h2]
    · have hz : z < 0 := by nlinarith
      have h1 : x * y < 0 ∨ x = 0 := Or.inl (by nlinarith)
      have h2 : ¬ (y * z < 0 ∨ y = 0) := by
        push Not; exact ⟨by nlinarith, hy.ne⟩
      simp [h1, h2]
  · simp [hx0]
  · rcases lt_or_gt_of_ne hx0 with hx | hx
    · have hz : 0 < z := by nlinarith
      have h1 : x * y < 0 ∨ x = 0 := Or.inl (by nlinarith)
      have h2 : ¬ (y * z < 0 ∨ y = 0) := by
        push Not; exact ⟨by nlinarith, hy.ne'⟩
      simp [h1, h2]
    · have hz : z < 0 := by nlinarith
      have h1 : ¬ (x * y < 0 ∨ x = 0) := by
        push Not; exact ⟨by nlinarith, hx0⟩
      have h2 : y * z < 0 ∨ y = 0 := Or.inl (by nlinarith)
      simp [h1, h2]

lemma mul_neg_iff_of_same_sign {a a' b b' : ℝ} (ha : 0 < a * a') (hb : 0 < b * b') :
    a * b < 0 ↔ a' * b' < 0 := by
  have hprod : 0 < (a * a') * (b * b') := mul_pos ha hb
  constructor
  · intro hab
    by_contra h
    push Not at h
    have : (a * b) * (a' * b') ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hab.le h
    nlinarith
  · intro hab'
    by_contra h
    push Not at h
    have : (a * b) * (a' * b') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h hab'.le
    nlinarith

lemma V_eq_of_close {N : ℕ} {t t' : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (_ht'0 : 0 < t') (_ht'1 : t' < 1) (hN : Qr N t ≠ 0)
    (hsign : ∀ j ≤ N, Qr j t ≠ 0 → 0 < Qr j t * Qr j t') :
    V N t' = V N t := by
  have hind : ∀ m ≤ N, Qr m t ≠ 0 → V m t' = V m t := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hmN hmt
      match m with
      | 0 => simp [V]
      | k + 1 =>
        by_cases hk : Qr k t ≠ 0
        · have hprev := ih k (by omega) (by omega) hk
          unfold V at hprev ⊢
          rw [Finset.sum_range_succ, Finset.sum_range_succ, hprev]
          congr 1
          unfold scTerm
          have hsk := hsign k (by omega) hk
          have hsk1 := hsign (k + 1) hmN hmt
          have hk' : Qr k t' ≠ 0 := fun h => by rw [h, mul_zero] at hsk; exact lt_irrefl 0 hsk
          have hiff := mul_neg_iff_of_same_sign hsk hsk1
          simp [hk, hk', hiff]
        · push Not at hk
          match k with
          | 0 =>
            have := ur_pos ht0 ht1
            change ur t = 0 at hk
            linarith
          | r + 1 =>
            have hsturm := Qr_sturm_zero ht0 ht1 hk
            have hrne : Qr r t ≠ 0 := fun h => by
              rw [h, zero_mul] at hsturm; exact lt_irrefl 0 hsturm
            have hprev := ih r (by omega) (by omega) hrne
            have hsr := hsign r (by omega) hrne
            have hsr2 := hsign (r + 2) hmN hmt
            have hsturm' : Qr r t' * Qr (r + 2) t' < 0 :=
              (mul_neg_iff_of_same_sign hsr hsr2).mp hsturm
            have hp1 : scTerm t r + scTerm t (r + 1) = 1 :=
              scTerm_pair_one (y := Qr (r + 1) t) hsturm
            have hp2 : scTerm t' r + scTerm t' (r + 1) = 1 :=
              scTerm_pair_one (y := Qr (r + 1) t') hsturm'
            unfold V at hprev ⊢
            rw [Finset.sum_range_succ, Finset.sum_range_succ,
                Finset.sum_range_succ, Finset.sum_range_succ, hprev]
            omega
  exact hind N (le_refl N) hN

lemma V_const_on_Icc {N : ℕ} {r0 s1 : ℝ} (hr0 : 0 < r0) (hrs : r0 ≤ s1) (hs1 : s1 < 1)
    (hQ : ∀ t ∈ Set.Icc r0 s1, Qr N t ≠ 0) :
    V N s1 = V N r0 := by
  let f : Set.Icc r0 s1 → ℕ := fun x => V N x.1
  have hloc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hx_oo : x.1 ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le hr0 x.2.1, lt_of_le_of_lt x.2.2 hs1⟩
    have hfor : ∀ j ∈ Finset.range (N + 1),
        ∀ᶠ y : Set.Icc r0 s1 in 𝓝 x, Qr j x.1 ≠ 0 → 0 < Qr j x.1 * Qr j y.1 := by
      intro j _
      by_cases hj : Qr j x.1 = 0
      · exact Eventually.of_forall fun _ h => absurd hj h
      · have hcont : ContinuousAt (fun y : Set.Icc r0 s1 => Qr j x.1 * Qr j y.1) x := by
          have hc1 : ContinuousAt (Qr j) x.1 :=
            (continuousOn_Qr j).continuousAt (isOpen_Ioo.mem_nhds hx_oo)
          exact continuousAt_const.mul (hc1.comp continuous_subtype_val.continuousAt)
        have hpos : 0 < Qr j x.1 * Qr j x.1 := mul_self_pos.mpr hj
        filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with y hy _
        exact hy
    have hall := Filter.eventually_all_finset (Finset.range (N + 1)) |>.mpr hfor
    filter_upwards [hall] with y hy
    have hy_oo : y.1 ∈ Set.Ioo 0 1 := ⟨lt_of_lt_of_le hr0 y.2.1, lt_of_le_of_lt y.2.2 hs1⟩
    exact V_eq_of_close hx_oo.1 hx_oo.2 hy_oo.1 hy_oo.2 (hQ x.1 x.2)
      (fun j hj => hy j (Finset.mem_range.mpr (by omega)))
  have hconn : IsPreconnected (Set.univ : Set (Set.Icc r0 s1)) := by
    have : ConnectedSpace (Set.Icc r0 s1) :=
      Subtype.connectedSpace (isConnected_Icc hrs)
    exact isPreconnected_univ
  exact hloc.apply_eq_of_isPreconnected hconn (Set.mem_univ ⟨s1, hrs, le_refl s1⟩)
    (Set.mem_univ ⟨r0, le_refl r0, hrs⟩)

lemma infinite_real_zeros_B : Set.Infinite {t : ℝ | 0 < t ∧ t < 1 ∧ Br t = 0} := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  -- Pick r0 in (0, 1) strictly above all real zeros of Br in (0, 1)
  obtain ⟨r0, hr0_pos, hr0_lt, hr0_nz⟩ :
      ∃ r0 : ℝ, 0 < r0 ∧ r0 < 1 ∧ ∀ t : ℝ, r0 ≤ t → t < 1 → Br t ≠ 0 := by
    by_cases hempty : {t : ℝ | 0 < t ∧ t < 1 ∧ Br t = 0}.Nonempty
    · set F := hfin.toFinset
      have hFne : F.Nonempty := by
        obtain ⟨t, ht⟩ := hempty
        exact ⟨t, hfin.mem_toFinset.mpr ht⟩
      set m := F.max' hFne
      have hm_mem : m ∈ {t : ℝ | 0 < t ∧ t < 1 ∧ Br t = 0} :=
        hfin.mem_toFinset.mp (F.max'_mem hFne)
      refine ⟨(m + 1) / 2, by linarith [hm_mem.1], by linarith [hm_mem.2.1], ?_⟩
      intro t ht1 ht2 hBt
      have ht_mem : t ∈ F := hfin.mem_toFinset.mpr ⟨by linarith [hm_mem.1], ht2, hBt⟩
      have hle : t ≤ m := F.le_max' t ht_mem
      linarith [hm_mem.2.1]
    · rw [Set.not_nonempty_iff_eq_empty] at hempty
      refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
      intro t ht1 ht2 hBt
      have hmem : t ∈ ({t : ℝ | 0 < t ∧ t < 1 ∧ Br t = 0} : Set ℝ) := ⟨by linarith, ht2, hBt⟩
      rw [hempty] at hmem
      exact hmem
  -- Stabilize V N r0 for N >= N0
  have hBr0_ne : Br r0 ≠ 0 := hr0_nz r0 (le_refl r0) hr0_lt
  have hQr0_lim : Tendsto (fun n => Qr n r0 * Br r0) atTop (𝓝 (Br r0 * Br r0)) :=
    (tendsto_Qr (by rw [abs_of_pos hr0_pos]; exact hr0_lt)).mul_const (Br r0)
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    (hQr0_lim.eventually (lt_mem_nhds (mul_self_pos.mpr hBr0_ne)))
  have hV_stab : ∀ N ≥ N0, V N r0 = V N0 r0 := by
    intro N hN
    unfold V
    have hsplit : ∑ j ∈ Finset.range N, scTerm r0 j =
        ∑ j ∈ Finset.range N0, scTerm r0 j +
        ∑ j ∈ Finset.range (N - N0), scTerm r0 (N0 + j) := by
      have := Finset.sum_range_add (scTerm r0) N0 (N - N0)
      rw [Nat.add_sub_of_le hN] at this
      exact this
    rw [hsplit]
    have hzero : ∑ j ∈ Finset.range (N - N0), scTerm r0 (N0 + j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      unfold scTerm
      have hj1 := hN0 (N0 + j) (by omega)
      have hj2 := hN0 (N0 + j + 1) (by omega)
      have hne1 : Qr (N0 + j) r0 ≠ 0 := fun h => by
        rw [h, zero_mul] at hj1; exact lt_irrefl 0 hj1
      have hpos_prod : 0 < Qr (N0 + j) r0 * Qr (N0 + j + 1) r0 := by
        have hsq : 0 < Br r0 * Br r0 := mul_self_pos.mpr hBr0_ne
        have hmul : 0 < (Qr (N0 + j) r0 * Br r0) * (Qr (N0 + j + 1) r0 * Br r0) := mul_pos hj1 hj2
        nlinarith
      simp [hne1, not_lt.mpr hpos_prod.le]
    omega
  -- Choose M = V N0 r0 + 1 and s1 close to 1 where Qr 0..M alternate signs
  set M := V N0 r0 + 1
  have hnear1 : ∀ n ∈ Finset.range (M + 1),
      ∀ᶠ t : ℝ in 𝓝 1, 0 < (-1 : ℝ) ^ n * qr n t := by
    intro n _
    have hcont : ContinuousAt (fun t => (-1 : ℝ) ^ n * qr n t) 1 :=
      continuousAt_const.mul (continuous_qr n).continuousAt
    have hval : (-1 : ℝ) ^ n * qr n 1 = 1 := by
      rw [qr_at_one, ← mul_pow]; norm_num
    exact hcont.eventually (by dsimp only; rw [hval]; exact lt_mem_nhds zero_lt_one)
  have hall_near1 := Filter.eventually_all_finset (Finset.range (M + 1)) |>.mpr hnear1
  rw [Metric.eventually_nhds_iff] at hall_near1
  obtain ⟨δ, hδ_pos, hδ⟩ := hall_near1
  set s1 := max ((r0 + 1) / 2) (1 - δ / 2)
  have hr0_lt_s1 : r0 < s1 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hs1_lt_1 : s1 < 1 := max_lt (by linarith) (by linarith)
  have hs1_pos : 0 < s1 := lt_trans hr0_pos hr0_lt_s1
  have hs1_dist : dist s1 1 < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have : 1 - δ / 2 ≤ s1 := le_max_right _ _
    linarith
  have halt_qr : ∀ n ≤ M, 0 < (-1 : ℝ) ^ n * qr n s1 :=
    fun n hn => hδ hs1_dist n (Finset.mem_range.mpr (by omega))
  have halt_Qr : ∀ n ≤ M, 0 < (-1 : ℝ) ^ n * Qr n s1 := by
    intro n hn
    match n with
    | 0 =>
      simp only [pow_zero, one_mul, Qr]
      exact ur_pos hs1_pos hs1_lt_1
    | k + 1 =>
      rw [Qr_eq_qr_div hs1_pos hs1_lt_1 k, ← mul_div_assoc]
      exact div_pos (halt_qr (k + 1) hn) (pow_pos (ur_pos hs1_pos hs1_lt_1) k)
  have hV_s1 : ∀ N ≥ M, M ≤ V N s1 := by
    intro N hN
    unfold V
    have hsub : Finset.range M ⊆ Finset.range N := Finset.range_mono hN
    calc M = ∑ _j ∈ Finset.range M, 1 := by simp
      _ = ∑ j ∈ Finset.range M, scTerm s1 j := by
          apply Finset.sum_congr rfl
          intro j hj
          have hjM : j < M := Finset.mem_range.mp hj
          have h1 := halt_Qr j (by omega)
          have h2 := halt_Qr (j + 1) (by omega)
          have hneg : Qr j s1 * Qr (j + 1) s1 < 0 := by
            have hprod : 0 < ((-1 : ℝ) ^ j * Qr j s1) * ((-1 : ℝ) ^ (j + 1) * Qr (j + 1) s1) :=
              mul_pos h1 h2
            have heq : ((-1 : ℝ) ^ j * Qr j s1) * ((-1 : ℝ) ^ (j + 1) * Qr (j + 1) s1) =
                -(Qr j s1 * Qr (j + 1) s1) := by
              have hpow : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1) = -1 := by
                rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
              calc _ = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (j + 1)) * (Qr j s1 * Qr (j + 1) s1) := by ring
                _ = -(Qr j s1 * Qr (j + 1) s1) := by rw [hpow]; ring
            linarith
          unfold scTerm
          simp [hneg]
      _ ≤ ∑ j ∈ Finset.range N, scTerm s1 j := Finset.sum_le_sum_of_subset hsub
  -- Uniform convergence of Qr to Br on [r0, s1] gives N >= max M N0 with Qr N != 0 on [r0, s1]
  have hBr_cont : ContinuousOn Br (Set.Icc r0 s1) := by
    intro t ht
    have ht_norm : ‖(t : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hr0_pos ht.1)]
      exact lt_of_le_of_lt ht.2 hs1_lt_1
    have hBc : ContinuousAt B_fn (t : ℂ) := (analyticOnNhd_B (t : ℂ) ht_norm).continuousAt
    exact (Complex.continuous_re.continuousAt.comp
      (hBc.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hcomp : IsCompact (Set.Icc r0 s1) := isCompact_Icc
  have hne_Icc : (Set.Icc r0 s1).Nonempty := ⟨r0, le_refl r0, hr0_lt_s1.le⟩
  obtain ⟨tmin, htmin_mem, htmin_le⟩ :=
    hcomp.exists_isMinOn hne_Icc (hBr_cont.abs)
  have hc_pos : 0 < |Br tmin| :=
    abs_pos.mpr (hr0_nz tmin htmin_mem.1 (lt_of_le_of_lt htmin_mem.2 hs1_lt_1))
  have hunif_B : TendstoUniformlyOn (fun N s => Q (N + 1) s) B_fn atTop {s : ℂ | ‖s‖ ≤ s1} := by
    apply tendstoUniformlyOn_normSeq hs1_pos.le hs1_lt_1 (by norm_num : (0 : ℝ) ≤ 4)
    intro s hs
    constructor
    · unfold u; rw [norm_pow]
      have h1 : ‖(1 : ℂ) - s ^ 2‖ ≤ 2 := by
        calc ‖(1 : ℂ) - s ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖s ^ 2‖ := norm_sub_le _ _
          _ = 1 + ‖s‖ ^ 2 := by rw [norm_one, norm_pow]
          _ ≤ 2 := by nlinarith [norm_nonneg s]
      nlinarith [norm_nonneg (1 - s ^ 2)]
    · unfold d; simp only [ite_true]
      calc ‖1 - s ^ 2 - s‖ ≤ ‖1 - s ^ 2‖ + ‖s‖ := norm_sub_le _ _
        _ ≤ (‖(1 : ℂ)‖ + ‖s ^ 2‖) + ‖s‖ := by gcongr; exact norm_sub_le _ _
        _ = 1 + ‖s‖ ^ 2 + ‖s‖ := by rw [norm_one, norm_pow]
        _ ≤ 4 := by nlinarith [norm_nonneg s]
  rw [Metric.tendstoUniformlyOn_iff] at hunif_B
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp (hunif_B (|Br tmin| / 2) (by positivity))
  set N := max (max M N0) (N1 + 1)
  have hQrN_ne : ∀ t ∈ Set.Icc r0 s1, Qr N t ≠ 0 := by
    intro t ht
    have ht_norm : ‖(t : ℂ)‖ ≤ s1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hr0_pos ht.1)]
      exact ht.2
    have hdist := hN1 (N - 1) (by omega) (t : ℂ) ht_norm
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at hdist
    have hre_dist : |Br t - Qr N t| < |Br tmin| / 2 := by
      calc |Br t - Qr N t| = |(B_fn (t : ℂ) - Q N (t : ℂ)).re| := by
            rw [Complex.sub_re, Q_ofReal, Complex.ofReal_re]; rfl
        _ ≤ ‖B_fn (t : ℂ) - Q N (t : ℂ)‖ := Complex.abs_re_le_norm _
        _ = dist (B_fn (t : ℂ)) (Q N (t : ℂ)) := (dist_eq_norm _ _).symm
        _ < |Br tmin| / 2 := hdist
    have hmin_t : |Br tmin| ≤ |Br t| := htmin_le ht
    intro h0
    rw [h0, sub_zero] at hre_dist
    linarith
  have heq := V_const_on_Icc hr0_pos hr0_lt_s1.le hs1_lt_1 hQrN_ne
  have h1 := hV_stab N (by omega)
  have h2 := hV_s1 N (by omega)
  omega

lemma infinite_poles : Set.Infinite {s : ℂ | ‖s‖ < 1 ∧ B_fn s = 0 ∧ A_fn s ≠ 0} := by
  have hinj : Set.InjOn (fun t : ℝ => (t : ℂ)) {t : ℝ | 0 < t ∧ t < 1 ∧ Br t = 0} :=
    Complex.ofReal_injective.injOn
  have hinf := infinite_real_zeros_B.image hinj
  refine hinf.mono ?_
  rintro s ⟨t, ⟨ht0, ht1, hBt⟩, rfl⟩
  have hnorm : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]; exact ht1
  have hB0 : B_fn (t : ℂ) = 0 := by
    rw [B_ofReal_eq (by rw [abs_of_pos ht0]; exact ht1), hBt, Complex.ofReal_zero]
  exact ⟨hnorm, hB0, A_ne_zero_of_B_eq_zero hnorm hB0⟩

end OMA_A399659_H2

theorem OMA.solution : OMA.R_oeis_a399659_R1.H2 := by
  refine ⟨OMA_A399659_H2.A_fn, OMA_A399659_H2.B_fn,
    OMA_A399659_H2.analyticOnNhd_A,
    OMA_A399659_H2.analyticOnNhd_B,
    OMA_A399659_H2.B_zero_ne_zero,
    OMA_A399659_H2.eventually_tendsto_C,
    OMA_A399659_H2.infinite_poles⟩

end

import OMAStatements.S_mo_467768
import Mathlib

-- The graph distance equals the inversion count, which gives the two permutohedron bounds; the
-- lower bound for every map is a Poincare inequality (exact sum-of-squares certificate) on S_4.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_467768
open OMA.S_mo_467768

/-- number of inversions of the word (pg 0, pg 1, pg 2, pg 3) -/
def ninv (pg : G) : ℕ :=
  ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2 ∧ pg p.2 < pg p.1)).card

lemma inv_step : ∀ pg : G, ∀ i : Fin 3, ninv (pg * s i) ≤ ninv pg + 1 := by decide
lemma inv_eq_zero : ∀ pg : G, ninv pg = 0 → pg = 1 := by decide
lemma inv_one : ninv 1 = 0 := by decide
lemma descent : ∀ pg : G, pg ≠ 1 → ∃ i : Fin 3, ninv (pg * s i) + 1 = ninv pg := by decide
lemma s_sq : ∀ i : Fin 3, s i * s i = 1 := by decide
lemma s_ne : ∀ i : Fin 3, s i ≠ 1 := by decide

lemma ne_mul (sg : G) (i : Fin 3) : sg ≠ sg * s i := by
  intro h
  apply s_ne i
  have h2 := congrArg (fun x => sg⁻¹ * x) h
  simpa using h2.symm

lemma adj_mul (sg : G) (i : Fin 3) : cay.Adj sg (sg * s i) := by
  rw [cay, SimpleGraph.fromRel_adj]
  exact ⟨ne_mul sg i, Or.inl ⟨i, rfl⟩⟩

lemma adj_cases {sg tg : G} (h : cay.Adj sg tg) : ∃ i, tg = sg * s i := by
  rw [cay, SimpleGraph.fromRel_adj] at h
  rcases h with ⟨_, ⟨i, hi⟩ | ⟨i, hi⟩⟩
  · exact ⟨i, hi⟩
  · exact ⟨i, by rw [hi, mul_assoc, s_sq, mul_one]⟩

lemma walk_bound (sg : G) {u w : G} (p : cay.Walk u w) :
    ninv (sg⁻¹ * w) ≤ ninv (sg⁻¹ * u) + p.length := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    obtain ⟨i, hi⟩ := adj_cases h
    subst hi
    have h1 := inv_step (sg⁻¹ * a) i
    rw [mul_assoc] at h1
    simp only [SimpleGraph.Walk.length_cons]
    omega

lemma walk_exists (n : ℕ) : ∀ sg tg : G, ninv (sg⁻¹ * tg) = n → ∃ p : cay.Walk sg tg, p.length = n := by
  induction n with
  | zero =>
    intro sg tg h
    have h1 := inv_eq_zero _ h
    have : tg = sg := by
      have := congrArg (fun x => sg * x) h1
      simpa using this
    subst this
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    intro sg tg h
    have hne : sg⁻¹ * tg ≠ 1 := by
      intro h1; rw [h1, inv_one] at h; omega
    obtain ⟨i, hi⟩ := descent _ hne
    have h' : ninv (sg⁻¹ * (tg * s i)) = n := by rw [← mul_assoc]; omega
    obtain ⟨p, hp⟩ := ih sg (tg * s i) h'
    have hadj : cay.Adj (tg * s i) tg := by
      have := adj_mul (tg * s i) i
      rwa [mul_assoc, s_sq, mul_one] at this
    exact ⟨p.concat hadj, by simp [hp]⟩

lemma dist_eq (sg tg : G) : cay.dist sg tg = ninv (sg⁻¹ * tg) := by
  obtain ⟨p, hp⟩ := walk_exists _ sg tg rfl
  apply le_antisymm
  · exact hp ▸ SimpleGraph.dist_le p
  · obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    have := walk_bound sg q
    rw [inv_mul_cancel, inv_one] at this
    omega

/-- squared distance in the permutohedron, as an integer -/
def sqd (pg : G) : ℤ := ∑ k : Fin 4, (((k : ℕ) : ℤ) - ((pg⁻¹ k : ℕ) : ℤ)) ^ 2

lemma sqd_le : ∀ pg : G, sqd pg ≤ 2 * (ninv pg : ℤ) ^ 2 := by decide
lemma sqd_ge : ∀ pg : G, 5 * (ninv pg : ℤ) ^ 2 ≤ 9 * sqd pg := by decide

lemma norm_perm_sq (sg tg : G) : ‖perm sg - perm tg‖ ^ 2 = (sqd (sg⁻¹ * tg) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [perm, PiLp.sub_apply, sqd]
  push_cast
  rw [← Equiv.sum_comp sg]
  apply Finset.sum_congr rfl
  intro k _
  simp [mul_inv_rev]

lemma part1 (sg tg : G) : ‖perm sg - perm tg‖ ≤ Real.sqrt 2 * cay.dist sg tg := by
  rw [dist_eq]
  have h := sqd_le (sg⁻¹ * tg)
  have h2 : ‖perm sg - perm tg‖ ^ 2 ≤ (Real.sqrt 2 * (ninv (sg⁻¹ * tg) : ℝ)) ^ 2 := by
    rw [norm_perm_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    exact_mod_cast h
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2

lemma part2 (sg tg : G) : (cay.dist sg tg : ℝ) ≤ 3 / Real.sqrt 5 * ‖perm sg - perm tg‖ := by
  rw [dist_eq]
  have h := sqd_ge (sg⁻¹ * tg)
  have h2 : ((ninv (sg⁻¹ * tg) : ℕ) : ℝ) ^ 2 ≤ (3 / Real.sqrt 5 * ‖perm sg - perm tg‖) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), norm_perm_sq]
    have h3 : (5 : ℝ) * ((ninv (sg⁻¹ * tg) : ℕ) : ℝ) ^ 2 ≤ 9 * (sqd (sg⁻¹ * tg) : ℝ) := by exact_mod_cast h
    have h5 : (0 : ℝ) < 5 := by norm_num
    rw [div_mul_eq_mul_div, le_div_iff₀ h5]
    linarith
  exact (sq_le_sq₀ (by positivity) (by positivity)).1 h2

def w0 : G := s 0 * s 1 * s 0 * s 2 * s 1 * s 0

def T : Fin 24 → G := ![1, s 0, s 1, s 2, s 0 * s 1, s 0 * s 2, s 1 * s 0, s 1 * s 2, s 2 * s 1, s 0 * s 1 * s 0, s 0 * s 1 * s 2, s 0 * s 2 * s 1, s 1 * s 0 * s 2, s 1 * s 2 * s 1, s 2 * s 1 * s 0, s 0 * s 1 * s 0 * s 2, s 0 * s 1 * s 2 * s 1, s 0 * s 2 * s 1 * s 0, s 1 * s 0 * s 2 * s 1, s 1 * s 2 * s 1 * s 0, s 0 * s 1 * s 0 * s 2 * s 1, s 0 * s 1 * s 2 * s 1 * s 0, s 1 * s 0 * s 2 * s 1 * s 0, s 0 * s 1 * s 0 * s 2 * s 1 * s 0]
def n0 : Fin 24 → Fin 24 := ![1, 0, 6, 5, 9, 3, 2, 12, 14, 4, 15, 17, 7, 19, 8, 10, 21, 11, 22, 13, 23, 16, 18, 20]
def n1 : Fin 24 → Fin 24 := ![2, 4, 0, 8, 1, 11, 9, 13, 3, 6, 16, 5, 18, 7, 17, 20, 10, 14, 12, 22, 15, 23, 19, 21]
def n2 : Fin 24 → Fin 24 := ![3, 5, 7, 0, 10, 1, 12, 2, 13, 15, 4, 16, 6, 8, 19, 9, 11, 21, 20, 14, 18, 17, 23, 22]
def nw : Fin 24 → Fin 24 := ![23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

lemma hT : Function.Bijective T := by decide
lemma hT0 : ∀ k, T k * s 0 = T (n0 k) := by decide
lemma hT1 : ∀ k, T k * s 1 = T (n1 k) := by decide
lemma hT2 : ∀ k, T k * s 2 = T (n2 k) := by decide
lemma hTw : ∀ k, T k * w0 = T (nw k) := by decide

set_option maxRecDepth 20000 in
lemma key (x : Fin 24 → ℝ) :
    ∑ k, (x k - x (nw k)) ^ 2 ≤
      ∑ k, (3 * (x k - x (n0 k)) ^ 2 + 4 * (x k - x (n1 k)) ^ 2 + 3 * (x k - x (n2 k)) ^ 2) := by
  have hpos : 0 ≤ (9) * ((1/9) * x 3 + (-4/9) * x 15 + (-1/3) * x 18 + (1) * x 20 + (-1/3) * x 23) ^ 2 +
    (9) * ((1/9) * x 6 + (-1/3) * x 11 + (-4/9) * x 14 + (1) * x 17 + (-1/3) * x 21) ^ 2 +
    (9) * ((-1/3) * x 6 + (-1/3) * x 7 + (1/9) * x 11 + (1) * x 12 + (-4/9) * x 18) ^ 2 +
    (8) * ((-3/8) * x 2 + (-1/8) * x 6 + (1) * x 7 + (1/24) * x 11 + (-1/2) * x 13 + (1/8) * x 16 + (-1/6) * x 18) ^ 2 +
    (9) * ((-1/3) * x 4 + (-4/9) * x 6 + (1) * x 9 + (1/9) * x 14 + (-1/3) * x 15) ^ 2 +
    (7) * ((-3/14) * x 2 + (-1/14) * x 6 + (-3/7) * x 8 + (1/7) * x 10 + (1/42) * x 11 + (1) * x 13 + (1/14) * x 16 + (-2/21) * x 18 + (-3/7) * x 19) ^ 2 +
    (423/56) * ((-224/423) * x 0 + (1) * x 2 + (-65/141) * x 6 + (-4/47) * x 8 + (4/141) * x 10 + (1/47) * x 11 + (3/47) * x 16 + (-4/47) * x 18 + (-4/47) * x 19 + (56/423) * x 21) ^ 2 +
    (414/47) * ((2/69) * x 0 + (1/23) * x 6 + (2/69) * x 8 + (-32/69) * x 10 + (-8/23) * x 11 + (1) * x 16 + (2/69) * x 18 + (2/69) * x 19 + (-8/23) * x 21) ^ 2 +
    (64/9) * ((3/64) * x 4 + (1/8) * x 6 + (-27/64) * x 8 + (-3/16) * x 11 + (1) * x 14 + (3/64) * x 15 + (-27/64) * x 19 + (-3/16) * x 21) ^ 2 +
    (160/23) * ((1/30) * x 0 + (-69/160) * x 4 + (1/20) * x 6 + (13/160) * x 8 + (1) * x 10 + (-5/24) * x 11 + (-69/160) * x 15 + (1/30) * x 18 + (13/160) * x 19 + (-5/24) * x 21) ^ 2 +
    (21/5) * ((-4/9) * x 0 + (-7/24) * x 4 + (1) * x 6 + (-1/24) * x 8 + (5/18) * x 11 + (-7/24) * x 15 + (-4/9) * x 18 + (-1/24) * x 19 + (5/18) * x 21) ^ 2 +
    (19/3) * ((-4/57) * x 0 + (4/19) * x 4 + (-8/19) * x 8 + (-2/57) * x 11 + (1/19) * x 15 + (-4/57) * x 18 + (1) * x 19 + (-2/57) * x 21 + (-12/19) * x 22) ^ 2 +
    (99/19) * ((-4/33) * x 0 + (-76/99) * x 3 + (17/99) * x 4 + (1) * x 8 + (-2/33) * x 11 + (28/99) * x 15 + (-4/33) * x 18 + (-2/33) * x 21 + (-32/99) * x 22) ^ 2 +
    (8) * ((1/8) * x 0 + (1/24) * x 3 + (-1/6) * x 15 + (-1/8) * x 18 + (-1/2) * x 21 + (-3/8) * x 22 + (1) * x 23) ^ 2 +
    (584/99) * ((-3/73) * x 0 + (-99/146) * x 1 + (17/146) * x 3 + (1) * x 4 + (-3/146) * x 11 + (-37/73) * x 15 + (-3/73) * x 18 + (-3/146) * x 21 + (14/73) * x 22) ^ 2 +
    (2679/584) * ((-37/2679) * x 0 + (344/893) * x 1 + (-253/893) * x 3 + (-128/2679) * x 11 + (148/893) * x 15 + (-2227/2679) * x 18 + (-1004/2679) * x 21 + (1) * x 22) ^ 2 +
    (13055/8037) * ((-1978/2611) * x 0 + (2097/2611) * x 1 + (-9339/13055) * x 3 + (8037/13055) * x 5 + (1084/1865) * x 11 + (-1416/1865) * x 15 + (1) * x 18 + (-1432/1865) * x 21) ^ 2 +
    (2464/1865) * ((-785/924) * x 0 + (-155/154) * x 1 + (153/154) * x 3 + (177/308) * x 5 + (19/44) * x 11 + (1) * x 15 + (-151/132) * x 21) ^ 2 +
    (248/77) * ((-379/372) * x 0 + (1) * x 1 + (1) * x 3 + (-117/124) * x 5 + (-7/124) * x 11 + (7/372) * x 21) ^ 2 +
    (35/62) * ((1) * x 0 + (-3) * x 5 + (3) * x 11 + (-1) * x 21) ^ 2 := by positivity
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, n0, n1, n2, nw, Matrix.cons_val_succ,
    Matrix.cons_val_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, Fin.isValue]
  linear_combination 2 * hpos

lemma scal (g : G → ℝ) :
    ∑ sg : G, (g sg - g (sg * w0)) ^ 2 ≤
      ∑ sg : G, (3 * (g sg - g (sg * s 0)) ^ 2 + 4 * (g sg - g (sg * s 1)) ^ 2 +
        3 * (g sg - g (sg * s 2)) ^ 2) := by
  rw [← Fintype.sum_bijective T hT _ _ (fun _ => rfl),
    ← Fintype.sum_bijective T hT _ _ (fun _ => rfl)]
  simp only [hT0, hT1, hT2, hTw]
  exact key (fun k => g (T k))

lemma poinc (m : ℕ) (f : G → EuclideanSpace ℝ (Fin m)) :
    ∑ sg : G, ‖f sg - f (sg * w0)‖ ^ 2 ≤
      ∑ sg : G, (3 * ‖f sg - f (sg * s 0)‖ ^ 2 + 4 * ‖f sg - f (sg * s 1)‖ ^ 2 +
        3 * ‖f sg - f (sg * s 2)‖ ^ 2) := by
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset G))]
  exact Finset.sum_le_sum (fun j _ => scal (fun sg => f sg j))

lemma inv_w0 : ninv w0 = 6 := by decide
lemma inv_s : ∀ i : Fin 3, ninv (s i) = 1 := by decide

lemma part3 (m : ℕ) (f : G → EuclideanSpace ℝ (Fin m)) (a b : ℝ) (ha : 0 < a)
    (hf : ∀ sg tg : G, a * cay.dist sg tg ≤ ‖f sg - f tg‖ ∧ ‖f sg - f tg‖ ≤ b * cay.dist sg tg) :
    Real.sqrt 2 * (3 / Real.sqrt 5) ≤ b / a := by
  have dw : ∀ sg : G, cay.dist sg (sg * w0) = 6 := by
    intro sg; rw [dist_eq, ← mul_assoc, inv_mul_cancel, one_mul, inv_w0]
  have ds : ∀ sg : G, ∀ i, cay.dist sg (sg * s i) = 1 := by
    intro sg i; rw [dist_eq, ← mul_assoc, inv_mul_cancel, one_mul, inv_s]
  have hb : a ≤ b := by
    have h := hf 1 (1 * s 0)
    rw [ds] at h
    simp only [Nat.cast_one, mul_one] at h
    linarith [h.1, h.2]
  have lo : ∀ sg : G, (6 * a) ^ 2 ≤ ‖f sg - f (sg * w0)‖ ^ 2 := by
    intro sg
    have h := (hf sg (sg * w0)).1
    rw [dw] at h
    push_cast at h
    have : 0 ≤ 6 * a := by linarith
    nlinarith
  have up : ∀ sg : G, ∀ i, ‖f sg - f (sg * s i)‖ ^ 2 ≤ b ^ 2 := by
    intro sg i
    have h := (hf sg (sg * s i)).2
    rw [ds] at h
    simp only [Nat.cast_one, mul_one] at h
    have := norm_nonneg (f sg - f (sg * s i))
    nlinarith
  have hP := poinc m f
  have hL : ∑ sg : G, (6 * a) ^ 2 ≤ ∑ sg : G, ‖f sg - f (sg * w0)‖ ^ 2 :=
    Finset.sum_le_sum (fun sg _ => lo sg)
  have hR : ∑ sg : G, (3 * ‖f sg - f (sg * s 0)‖ ^ 2 + 4 * ‖f sg - f (sg * s 1)‖ ^ 2 +
        3 * ‖f sg - f (sg * s 2)‖ ^ 2) ≤ ∑ sg : G, (10 * b ^ 2) := by
    apply Finset.sum_le_sum
    intro sg _
    have := up sg 0; have := up sg 1; have := up sg 2
    linarith
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hL hR
  have hcard : (Fintype.card G : ℝ) = 24 := by
    rw [Fintype.card_perm, Fintype.card_fin]; norm_num
  rw [hcard] at hL hR
  have key2 : 18 / 5 * a ^ 2 ≤ b ^ 2 := by nlinarith
  have hsq : Real.sqrt 2 * (3 / Real.sqrt 5) = Real.sqrt (18 / 5) := by
    rw [mul_div_assoc', div_eq_iff (by positivity), ← Real.sqrt_mul (by norm_num)]
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [hsq, le_div_iff₀ ha]
  have hb0 : 0 ≤ b := by linarith
  calc Real.sqrt (18 / 5) * a = Real.sqrt (18 / 5 * a ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq ha.le]
    _ ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt key2
    _ = b := Real.sqrt_sq hb0

theorem solution :
    (∀ x y : G, ‖perm x - perm y‖ ≤ Real.sqrt 2 * cay.dist x y) ∧
    (∀ x y : G, (cay.dist x y : ℝ) ≤ 3 / Real.sqrt 5 * ‖perm x - perm y‖) ∧
    ∀ (m : ℕ) (f : G → EuclideanSpace ℝ (Fin m)) (a b : ℝ), 0 < a →
      (∀ x y : G, a * cay.dist x y ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ b * cay.dist x y) →
      Real.sqrt 2 * (3 / Real.sqrt 5) ≤ b / a :=
  ⟨part1, part2, part3⟩

end OMA.P_mo_467768

theorem OMA.solution : type_of% @OMA.S_mo_467768.main := OMA.P_mo_467768.solution

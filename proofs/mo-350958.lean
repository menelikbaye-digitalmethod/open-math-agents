import OMAStatements.S_mo_350958

/-!
MathOverflow 350958: comparing two-round majority schemes.

Part 1 (near `p = 1/2`). Write `F_n` for `f_n` as a sum of Bernstein polynomials. Bernstein
telescoping gives `F_{2h+1}' = (2h+1) C(2h,h) (X(1-X))^h`, so at `1/2` we get `F = 1/2`,
`F' = W_h`, `F'' = 0` and `F''' = -8 h W_h`, where `W_h = (2h+1) C(2h,h) / 4^h` (a Wallis
product). For `D = F_n ∘ F_m - F_m ∘ F_n` (`m = 2a+1`, `n = 2b+1`) this gives `D = D' = D'' = 0`
at `1/2` and `D'''(1/2) = 8 W_a W_b (a (W_b^2 - 1) - b (W_a^2 - 1))`. This is positive because
`(W_h^2 - 1)/h` is strictly increasing, which follows from `W_{h+1} = W_h (2h+3)/(2h+2)` and the
bound `W_h^2 (3h+4) < 4 (h+1)^2`. So `D''' > 0` near `1/2`, and three monotonicity steps give
`D > 0` on some interval `(1/2, 1/2 + δ)`.

Part 2 (`f_m ∘ f_n < f_{mn}` on `(1/2, 1)`, following the MO answer). Index outcomes by subsets
`I` of the `m × n` grid, with weight `p^|I| (1-p)^(mn-|I|)`. `f_{mn}` sums the weights of the sets
with a strict majority of ones, and `f_m ∘ f_n` sums those with a strict majority of majority rows.
Pairing each `I` with its complement `Iᶜ` makes every term of the difference nonnegative. The set
made of `(m+1)/2` rows with `(n+1)/2` ones each gives a strictly positive term.
-/

open Polynomial

namespace OMA.MO350958

open OMA.S_mo_350958 (f)

/-- `f n` as a sum of Bernstein polynomials. -/
noncomputable def F (n : ℕ) : ℝ[X] := ∑ k ∈ Finset.Icc ((n + 1) / 2) n, bernsteinPolynomial ℝ n k

lemma eval_F (n : ℕ) (p : ℝ) : (F n).eval p = f n p := by
  simp [F, f, eval_finsetSum, bernsteinPolynomial]

/-- `K h = (2h+1) C(2h,h)`, so that `f_{2h+1}' = K h (p(1-p))^h`. -/
noncomputable def K (h : ℕ) : ℝ := (2 * h + 1) * ((2 * h).choose h : ℝ)

lemma derivative_F (h : ℕ) : derivative (F (2 * h + 1)) = C (K h) * (X * (1 - X)) ^ h := by
  have e1 : (2 * h + 1 + 1) / 2 = h + 1 := by omega
  rw [F, e1, derivative_sum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show 2 * h + 1 + 1 - (h + 1) = h + 1 by omega]
  have e2 : ∀ k ∈ Finset.range (h + 1), derivative (bernsteinPolynomial ℝ (2 * h + 1) (h + 1 + k)) =
      ((2 * h + 1 : ℕ) : ℝ[X]) * (bernsteinPolynomial ℝ (2 * h) (h + k) -
        bernsteinPolynomial ℝ (2 * h) (h + (k + 1))) := fun k _ => by
    rw [show h + 1 + k = (h + k) + 1 by ring, bernsteinPolynomial.derivative_succ]
    simp only [Nat.add_sub_cancel]
    rfl
  rw [Finset.sum_congr rfl e2, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun k => bernsteinPolynomial ℝ (2 * h) (h + k))]
  have hz : bernsteinPolynomial ℝ (2 * h) (h + (h + 1)) = 0 := by
    simp [bernsteinPolynomial, Nat.choose_eq_zero_of_lt (show 2 * h < h + (h + 1) by omega)]
  rw [hz, add_zero, sub_zero]
  simp only [bernsteinPolynomial, show 2 * h - h = h by omega, K]
  rw [mul_pow]
  simp only [map_mul, map_add, map_natCast, map_one, map_ofNat]
  push_cast
  ring

lemma sum_upper (h : ℕ) : ∑ k ∈ Finset.Icc (h + 1) (2 * h + 1), (2 * h + 1).choose k = 4 ^ h := by
  have h1 := Nat.sum_range_choose (2 * h + 1)
  have h2 := Nat.sum_range_choose_halfway h
  have h3 := Finset.sum_range_add_sum_Ico (fun k => (2 * h + 1).choose k)
    (show h + 1 ≤ 2 * h + 1 + 1 by omega)
  rw [Finset.Ico_add_one_right_eq_Icc] at h3
  have h4 : 2 ^ (2 * h + 1) = 2 * 4 ^ h := by rw [pow_succ, pow_mul]; norm_num; ring
  omega

lemma F_half (h : ℕ) : (F (2 * h + 1)).eval (1 / 2) = 1 / 2 := by
  have e1 : (2 * h + 1 + 1) / 2 = h + 1 := by omega
  rw [F, e1, eval_finsetSum]
  have : ∀ k ∈ Finset.Icc (h + 1) (2 * h + 1), (bernsteinPolynomial ℝ (2 * h + 1) k).eval (1 / 2) =
      ((2 * h + 1).choose k : ℝ) * (1 / 2) ^ (2 * h + 1) := fun k hk => by
    simp only [bernsteinPolynomial, eval_mul, eval_pow, eval_natCast, eval_X, eval_sub, eval_one]
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      Nat.add_sub_cancel' (Finset.mem_Icc.1 hk).2]
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← Nat.cast_sum, sum_upper]
  push_cast
  rw [pow_succ, pow_mul, ← mul_assoc, ← mul_pow]
  norm_num

/-- `W h = f_{2h+1}'(1/2)`, the Wallis-type product `∏_{j ≤ h} (2j+1)/(2j)`. -/
noncomputable def W (h : ℕ) : ℝ := K h * (1 / 4) ^ h

lemma F_vals (h : ℕ) (hh : 1 ≤ h) :
    (derivative (F (2 * h + 1))).eval (1 / 2) = W h ∧
    (derivative (derivative (F (2 * h + 1)))).eval (1 / 2) = 0 ∧
    (derivative (derivative (derivative (F (2 * h + 1))))).eval (1 / 2) =
      -8 * h * W h := by
  rw [derivative_F, W]
  obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one]
    norm_num
  · simp only [derivative_mul, derivative_C, derivative_pow, derivative_X, derivative_sub,
      derivative_one, eval_mul, eval_add, eval_C, eval_pow, eval_X, eval_sub, eval_one, eval_zero]
    norm_num
  · simp only [derivative_mul, derivative_C, derivative_pow, derivative_X, derivative_sub,
      derivative_one, derivative_add, derivative_zero, map_natCast, derivative_natCast, eval_mul,
      eval_add, eval_C, eval_pow, eval_X, eval_sub, eval_one, eval_zero, eval_natCast, zero_mul]
    simp only [Nat.add_sub_cancel]
    push_cast
    rw [pow_succ (1 / 4 : ℝ) j]
    ring

lemma comp_vals (P Q : ℝ[X]) (hQ : Q.eval (1 / 2) = 1 / 2) :
    (derivative (P.comp Q)).eval (1 / 2) =
      (derivative Q).eval (1 / 2) * (derivative P).eval (1 / 2) ∧
    (derivative (derivative (P.comp Q))).eval (1 / 2) =
      (derivative (derivative Q)).eval (1 / 2) * (derivative P).eval (1 / 2) +
        (derivative Q).eval (1 / 2) ^ 2 * (derivative (derivative P)).eval (1 / 2) ∧
    (derivative (derivative (derivative (P.comp Q)))).eval (1 / 2) =
      (derivative (derivative (derivative Q))).eval (1 / 2) * (derivative P).eval (1 / 2) +
      3 * (derivative (derivative Q)).eval (1 / 2) * (derivative Q).eval (1 / 2) *
        (derivative (derivative P)).eval (1 / 2) +
      (derivative Q).eval (1 / 2) ^ 3 * (derivative (derivative (derivative P))).eval (1 / 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [derivative_comp, derivative_mul, derivative_add, eval_mul, eval_add, eval_comp,
      hQ] <;> ring

lemma W_pos (h : ℕ) : 0 < W h := by
  unfold W K
  have : 0 < (2 * h).choose h := Nat.choose_pos (by omega)
  positivity

lemma W_succ (h : ℕ) : W (h + 1) * (2 * h + 2) = W h * (2 * h + 3) := by
  have hc := Nat.succ_mul_centralBinom_succ h
  simp only [Nat.centralBinom_eq_two_mul_choose] at hc
  have hc' : ((h : ℝ) + 1) * ((2 * (h + 1)).choose (h + 1) : ℝ) =
      2 * (2 * h + 1) * ((2 * h).choose h : ℝ) := by exact_mod_cast hc
  unfold W K
  push_cast
  rw [pow_succ]
  linear_combination (2 * (h : ℝ) + 3) * (1 / 4) ^ h * (1 / 2) * hc'

lemma W_sq_lt (h : ℕ) (hh : 1 ≤ h) : W h ^ 2 * (3 * h + 4) < 4 * ((h : ℝ) + 1) ^ 2 := by
  induction h, hh using Nat.le_induction with
  | base => norm_num [W, K]
  | succ k hk ih =>
    have hs := W_succ k
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hW : W (k + 1) = W k * (2 * k + 3) / (2 * k + 2) := by
      rw [eq_div_iff (by positivity)]; exact hs
    rw [hW, div_pow]
    push_cast
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have hx := sq_nonneg (W k)
    nlinarith [mul_le_mul_of_nonneg_left hk' hx]

lemma g_step (h : ℕ) (hh : 1 ≤ h) :
    (W h ^ 2 - 1) / h < (W (h + 1) ^ 2 - 1) / ((h + 1 : ℕ) : ℝ) := by
  have key := W_sq_lt h hh
  have hs := W_succ h
  have h1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hW : W (h + 1) = W h * (2 * h + 3) / (2 * h + 2) := by
    rw [eq_div_iff (by positivity)]; exact hs
  rw [hW, div_pow, mul_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  have hpos : (0 : ℝ) < (2 * h + 2) ^ 2 := by positivity
  rw [div_sub_one hpos.ne', div_mul_eq_mul_div, lt_div_iff₀ hpos]
  nlinarith [key]

lemma g_mono (a b : ℕ) (ha : 1 ≤ a) (hab : a < b) :
    (W a ^ 2 - 1) / a < (W b ^ 2 - 1) / b := by
  induction b, hab using Nat.le_induction with
  | base => exact g_step a ha
  | succ k hk ih => exact ih.trans (g_step k (by omega))

lemma pos_of_deriv_pos {P : ℝ[X]} {a b : ℝ}
    (hd : ∀ x ∈ Set.Ioo a b, 0 < (derivative P).eval x) (ha : P.eval a = 0) :
    ∀ x ∈ Set.Ioo a b, 0 < P.eval x := by
  have hmono : StrictMonoOn (fun x => P.eval x) (Set.Ico a b) :=
    strictMonoOn_of_deriv_pos (convex_Ico a b) P.continuous.continuousOn fun x hx => by
      rw [interior_Ico] at hx
      rw [Polynomial.deriv]
      exact hd x hx
  intro x hx
  have := hmono ⟨le_rfl, hx.1.trans hx.2⟩ ⟨hx.1.le, hx.2⟩ hx.1
  simpa [ha] using this

theorem part1 (m n : ℕ) (hm : Odd m) (hn : Odd n) (hm3 : 3 ≤ m) (hmn : m < n) :
    ∃ δ > 0, ∀ p : ℝ, 1 / 2 < p → p < 1 / 2 + δ → f m (f n p) < f n (f m p) := by
  obtain ⟨a, rfl⟩ := hm
  obtain ⟨b, rfl⟩ := hn
  have ha : 1 ≤ a := by omega
  have hab : a < b := by omega
  set D := (F (2 * b + 1)).comp (F (2 * a + 1)) - (F (2 * a + 1)).comp (F (2 * b + 1))
  obtain ⟨A1, A2, A3⟩ := F_vals a ha
  obtain ⟨B1, B2, B3⟩ := F_vals b (by omega)
  obtain ⟨C1, C2, C3⟩ := comp_vals (F (2 * b + 1)) (F (2 * a + 1)) (F_half a)
  obtain ⟨E1, E2, E3⟩ := comp_vals (F (2 * a + 1)) (F (2 * b + 1)) (F_half b)
  have hg := g_mono a b ha hab
  have hWa := W_pos a
  have hWb := W_pos b
  have hD0 : D.eval (1 / 2) = 0 := by
    simp only [D, eval_sub, eval_comp, F_half]; ring
  have hD1 : (derivative D).eval (1 / 2) = 0 := by
    simp only [D, derivative_sub, eval_sub, C1, E1, A1, B1]; ring
  have hD2 : (derivative (derivative D)).eval (1 / 2) = 0 := by
    simp only [D, derivative_sub, eval_sub, C2, E2, A1, B1, A2, B2]; ring
  have hD3 : 0 < (derivative (derivative (derivative D))).eval (1 / 2) := by
    simp only [D, derivative_sub, eval_sub, C3, E3, A1, B1, A2, B2, A3, B3]
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    rw [div_lt_div_iff₀ ha' hb'] at hg
    have : 0 < W a * W b := mul_pos hWa hWb
    nlinarith [mul_lt_mul_of_pos_left hg this]
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (continuousAt_const.eventually_lt
      (derivative (derivative (derivative D))).continuous.continuousAt hD3)
  refine ⟨δ, hδ, fun p hp1 hp2 => ?_⟩
  have h3 : ∀ x ∈ Set.Ioo (1 / 2 : ℝ) (1 / 2 + δ),
      0 < (derivative (derivative (derivative D))).eval x := fun x hx => by
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have h2 := pos_of_deriv_pos h3 hD2
  have h1 := pos_of_deriv_pos h2 hD1
  have h0 := pos_of_deriv_pos h1 hD0 p ⟨hp1, hp2⟩
  simp only [D, eval_sub, eval_comp, eval_F] at h0
  linarith

end OMA.MO350958

namespace OMA.MO350958Part2

open Finset

open OMA.S_mo_350958 (f)

lemma prod_ite_eq {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (x : ℝ) :
    ∏ i, (if i ∈ S then x else 1 - x) = x ^ S.card * (1 - x) ^ (Fintype.card α - S.card) := by
  rw [Finset.prod_ite, prod_const, prod_const, Finset.filter_mem_eq_inter, univ_inter]
  have : (univ.filter fun i => i ∉ S) = Sᶜ := by ext; simp
  rw [this, card_compl]

lemma f_eq {α : Type*} [Fintype α] [DecidableEq α] (x : ℝ) :
    f (Fintype.card α) x = ∑ S : Finset α,
      if (Fintype.card α + 1) / 2 ≤ S.card then ∏ i, (if i ∈ S then x else 1 - x) else 0 := by
  simp_rw [prod_ite_eq]
  have h := Finset.sum_powerset_apply_card (fun k => if (Fintype.card α + 1) / 2 ≤ k then
    x ^ k * (1 - x) ^ (Fintype.card α - k) else (0 : ℝ)) (x := (univ : Finset α))
  rw [powerset_univ, card_univ] at h
  rw [h, f]
  simp_rw [nsmul_eq_mul, mul_ite, mul_zero]
  rw [← sum_filter]
  refine sum_congr (by ext; simp; omega) fun k _ => by ring

lemma sum_w {α : Type*} [Fintype α] [DecidableEq α] (x : ℝ) :
    ∑ S : Finset α, ∏ i, (if i ∈ S then x else 1 - x) = 1 := by
  simp_rw [prod_ite_eq]
  rw [← powerset_univ, ← card_univ, sum_pow_mul_eq_add_pow]
  simp

lemma regroup {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] (c : β → Prop)
    [DecidablePred c] (R : γ → β) (W : γ → ℝ) :
    (∑ T, if c T then ∑ g, (if T = R g then W g else 0) else 0) =
      ∑ g, if c (R g) then W g else 0 := by
  calc _ = ∑ T, ∑ g, if T = R g then (if c T then W g else 0) else 0 := by
          refine sum_congr rfl fun T _ => ?_
          split_ifs with h <;> simp
    _ = _ := by rw [sum_comm]; simp

lemma comp_eq (m n : ℕ) (p : ℝ) :
    f m (f n p) = ∑ g : Fin m → Finset (Fin n),
      if (m + 1) / 2 ≤ (univ.filter fun i => (n + 1) / 2 ≤ (g i).card).card
      then ∏ i, ∏ j, (if j ∈ g i then p else 1 - p) else 0 := by
  have hn := f_eq (α := Fin n) p
  have hc := sum_w (α := Fin n) p
  rw [Fintype.card_fin] at hn
  have hm := f_eq (α := Fin m) (f n p)
  rw [Fintype.card_fin] at hm
  rw [hm]
  have h1 : f n p + ∑ S : Finset (Fin n), (if (n + 1) / 2 ≤ S.card then 0
      else ∏ j, (if j ∈ S then p else 1 - p)) = 1 := by
    rw [hn, ← sum_add_distrib]
    refine (sum_congr rfl fun S _ => ?_).trans hc
    split_ifs <;> simp
  have h2 : 1 - f n p = ∑ S : Finset (Fin n), (if (n + 1) / 2 ≤ S.card then 0
      else ∏ j, (if j ∈ S then p else 1 - p)) := by linarith
  have key : ∀ (T : Finset (Fin m)) (i : Fin m), (if i ∈ T then f n p else 1 - f n p) =
      ∑ S : Finset (Fin n), if (i ∈ T ↔ (n + 1) / 2 ≤ S.card)
        then ∏ j, (if j ∈ S then p else 1 - p) else 0 := by
    intro T i
    by_cases hi : i ∈ T
    · simp [hi, hn]
    · rw [if_neg hi, h2]
      refine sum_congr rfl fun S _ => ?_
      by_cases h : (n + 1) / 2 ≤ S.card <;> simp [hi, h]
  have hiff : ∀ (T : Finset (Fin m)) (g : Fin m → Finset (Fin n)),
      (∀ i ∈ univ, (i ∈ T ↔ (n + 1) / 2 ≤ (g i).card)) ↔
        T = univ.filter fun i => (n + 1) / 2 ≤ (g i).card := by
    intro T g; simp [Finset.ext_iff]
  simp_rw [key, Fintype.prod_sum, prod_ite_zero, hiff]
  exact regroup _ _ _

def row {m n : ℕ} (I : Finset (Fin m × Fin n)) (i : Fin m) : Finset (Fin n) :=
  univ.filter fun j => (i, j) ∈ I

def rowEquiv (m n : ℕ) : Finset (Fin m × Fin n) ≃ (Fin m → Finset (Fin n)) where
  toFun I := row I
  invFun g := univ.filter fun x => x.2 ∈ g x.1
  left_inv I := by ext ⟨i, j⟩; simp [row]
  right_inv g := by funext i; ext j; simp [row]

lemma pow_lt {p q : ℝ} (hq : 0 < q) (hqp : q < p) {a b : ℕ} (h : b < a) :
    p ^ b * q ^ a < p ^ a * q ^ b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  have hp : 0 < p := hq.trans hqp
  have h1 : q ^ (d + 1) < p ^ (d + 1) := pow_lt_pow_left₀ hqp hq.le (by omega)
  have hpos : 0 < p ^ b * q ^ b := by positivity
  calc p ^ b * q ^ (b + d + 1) = (p ^ b * q ^ b) * q ^ (d + 1) := by ring
    _ < (p ^ b * q ^ b) * p ^ (d + 1) := mul_lt_mul_of_pos_left h1 hpos
    _ = _ := by ring

lemma card_lt (k s : ℕ) (h : s ≤ k) : (univ.filter fun i : Fin k => i.val < s).card = s := by
  have : (univ.filter fun i : Fin k => i.val < s).map Fin.valEmbedding = range s := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    exact ⟨fun ⟨i, hi, hx⟩ => hx ▸ hi, fun hx => ⟨⟨x, by omega⟩, hx, rfl⟩⟩
  rw [← card_map, this, card_range]

theorem part2 (m n : ℕ) (hm : Odd m) (hn : Odd n) (hm3 : 3 ≤ m) (hn3 : 3 ≤ n)
    (p : ℝ) (hp : 1 / 2 < p) (hp1 : p < 1) : f m (f n p) < f (m * n) p := by
  classical
  let W : Finset (Fin m × Fin n) → ℝ := fun I => ∏ x, if x ∈ I then p else 1 - p
  let A : Finset (Fin m × Fin n) → Prop := fun I =>
    (m + 1) / 2 ≤ (univ.filter fun i => (n + 1) / 2 ≤ (row I i).card).card
  let B : Finset (Fin m × Fin n) → Prop := fun I => (m * n + 1) / 2 ≤ I.card
  have hA : f m (f n p) = ∑ I, if A I then W I else 0 := by
    rw [comp_eq]
    symm
    refine Fintype.sum_equiv (rowEquiv m n) _ _ fun I => ?_
    simp only [W, A, rowEquiv, Equiv.coe_fn_mk, Fintype.prod_prod_type]
    simp only [row, mem_filter, mem_univ, true_and]
    split_ifs <;> rfl
  have hB : f (m * n) p = ∑ I, if B I then W I else 0 := by
    have := f_eq (α := Fin m × Fin n) p
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    exact this
  obtain ⟨r, hr⟩ := hm.mul hn
  have hM : Fintype.card (Fin m × Fin n) = m * n := by simp
  have hWI : ∀ I, W I = p ^ I.card * (1 - p) ^ (m * n - I.card) := by
    intro I; simp only [W]; rw [prod_ite_eq, hM]
  have hWc : ∀ I, W Iᶜ = p ^ (m * n - I.card) * (1 - p) ^ I.card := by
    intro I
    have := card_le_univ I
    rw [hWI, card_compl, hM, Nat.sub_sub_self (by omega)]
  have hq : 0 < 1 - p := by linarith
  have hqp : 1 - p < p := by linarith
  have hW1 : ∀ I, B I → W Iᶜ < W I := by
    intro I hb
    have := card_le_univ I
    simp only [B] at hb
    rw [hWc, hWI]; exact pow_lt hq hqp (by omega)
  have hW2 : ∀ I, ¬ B I → W I < W Iᶜ := by
    intro I hb
    have := card_le_univ I
    simp only [B] at hb
    rw [hWc, hWI]; exact pow_lt hq hqp (by omega)
  have hBc : ∀ I, B Iᶜ ↔ ¬ B I := by
    intro I
    have := card_le_univ I
    simp only [B]; rw [card_compl, hM]; omega
  have hAc : ∀ I, A Iᶜ ↔ ¬ A I := by
    intro I
    obtain ⟨a, ha⟩ := hm
    obtain ⟨b, hb⟩ := hn
    have hrow : ∀ i, (row Iᶜ i).card = n - (row I i).card := by
      intro i
      have : row Iᶜ i = (row I i)ᶜ := by ext j; simp [row]
      rw [this, card_compl, Fintype.card_fin]
    have hfil : (univ.filter fun i => (n + 1) / 2 ≤ (row Iᶜ i).card) =
        (univ.filter fun i => (n + 1) / 2 ≤ (row I i).card)ᶜ := by
      ext i
      have := card_le_univ (row I i)
      simp only [Fintype.card_fin] at this
      simp only [mem_filter, mem_univ, true_and, mem_compl, hrow]
      omega
    have := card_le_univ (univ.filter fun i => (n + 1) / 2 ≤ (row I i).card)
    simp only [Fintype.card_fin] at this
    simp only [A]
    rw [hfil, card_compl, Fintype.card_fin]
    omega
  -- the witness: (m+1)/2 rows, each with (n+1)/2 ones
  obtain ⟨s, hs⟩ : ∃ s, s = (m + 1) / 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (n + 1) / 2 := ⟨_, rfl⟩
  let I0 : Finset (Fin m × Fin n) :=
    (univ.filter fun i : Fin m => i.val < s) ×ˢ (univ.filter fun j : Fin n => j.val < t)
  have hst : s * t < (m * n + 1) / 2 := by
    obtain ⟨a, rfl⟩ := hm
    obtain ⟨b, rfl⟩ := hn
    have h1 : s = a + 1 := by omega
    have h2 : t = b + 1 := by omega
    have h3 : ((2 * a + 1) * (2 * b + 1) + 1) / 2 = 2 * a * b + a + b + 1 := by
      have : (2 * a + 1) * (2 * b + 1) + 1 = 2 * (2 * a * b + a + b + 1) := by ring
      rw [this, Nat.mul_div_cancel_left _ two_pos]
    rw [h1, h2, h3]
    have : 1 ≤ a := by omega
    have : 1 ≤ b := by omega
    nlinarith
  have hB0 : ¬ B I0 := by
    simp only [B, I0, card_product]
    rw [card_lt m s (by omega), card_lt n t (by omega)]
    omega
  have hA0 : A I0 := by
    have hrow : ∀ i, (row I0 i).card = if i.val < s then t else 0 := by
      intro i
      split_ifs with hi
      · rw [← card_lt n t (by omega)]
        congr 1; ext j; simp [row, I0, hi]
      · rw [card_eq_zero]; ext j; simp [row, I0, hi]
    have : (univ.filter fun i => (n + 1) / 2 ≤ (row I0 i).card) =
        univ.filter fun i : Fin m => i.val < s := by
      ext i
      simp only [mem_filter, mem_univ, true_and, hrow]
      split_ifs with hi
      · simp only [hi, iff_true]; omega
      · simp only [hi, iff_false]; omega
    simp only [A]
    rw [this, card_lt m s (by omega)]
    omega
  rw [hA, hB]
  let F : Finset (Fin m × Fin n) → ℝ := fun I =>
    (if B I then W I else 0) - (if A I then W I else 0)
  have hsum : ∑ I, F Iᶜ = ∑ I, F I := compl_involutive.bijective.sum_comp F
  suffices h : 0 < ∑ I, (F I + F Iᶜ) by
    rw [sum_add_distrib, hsum] at h
    have : ∑ I, F I = (∑ I, if B I then W I else 0) - ∑ I, if A I then W I else 0 :=
      sum_sub_distrib _ _
    linarith
  apply sum_pos'
  · intro I _
    have hb' := hBc I
    have ha' := hAc I
    simp only [F]
    by_cases hb : B I
    · have := hW1 I hb
      have hnb : ¬ B Iᶜ := fun h => hb'.mp h hb
      by_cases ha : A I
      · rw [if_pos hb, if_pos ha, if_neg hnb, if_neg (fun h => ha'.mp h ha)]; linarith
      · rw [if_pos hb, if_neg ha, if_neg hnb, if_pos (ha'.mpr ha)]; linarith
    · have := hW2 I hb
      have hnb : B Iᶜ := hb'.mpr hb
      by_cases ha : A I
      · rw [if_neg hb, if_pos ha, if_pos hnb, if_neg (fun h => ha'.mp h ha)]; linarith
      · rw [if_neg hb, if_neg ha, if_pos hnb, if_pos (ha'.mpr ha)]; linarith
  · refine ⟨I0, mem_univ _, ?_⟩
    have := hW2 I0 hB0
    simp only [F]
    rw [if_neg hB0, if_pos hA0, if_pos ((hBc I0).mpr hB0), if_neg (fun h => (hAc I0).mp h hA0)]
    linarith

end OMA.MO350958Part2

theorem OMA.solution : type_of% @OMA.S_mo_350958.main :=
  ⟨fun m n hm hn hm3 hmn => OMA.MO350958.part1 m n hm hn hm3 hmn,
    fun m n hm hn hm3 hn3 p hp hp1 => OMA.MO350958Part2.part2 m n hm hn hm3 hn3 p hp hp1⟩

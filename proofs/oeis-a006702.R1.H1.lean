import OMAReductions.R_oeis_a006702_R1
import Mathlib

-- Step oeis-a006702.R1.H1: Lagrange's theorem for √n, the partial quotients of the continued
-- fraction of √n (n not a square) are periodic from index 1. With s = ⌊√n⌋, every complete quotient
-- after the first is (P + √n) / Q for integers with Q ∣ n - P² and the reduced bounds 0 < P ≤ s,
-- s < P + Q, Q ≤ s + P; one step of the expansion maps (P, Q) to (a Q - P, (n - (a Q - P)²) / Q) with
-- a = ⌊(P + s) / Q⌋, and keeps the bounds. The bounds leave finitely many pairs, so two states agree;
-- the step is injective on reduced pairs (Q is recovered from Q Q' = n - P'², then P by the bounds),
-- so the state after the first step recurs, and the expansion is periodic from index 1.

namespace OMAa006702H1

open OMA.S_oeis_a006702

/-- `(P + √n) / Q` for a pair `(P, Q)`. -/
noncomputable def val (n : ℕ) (pq : ℤ × ℤ) : ℝ := ((pq.1 : ℝ) + Real.sqrt n) / pq.2

/-- One step of the continued fraction algorithm for `√n` on the pair `(P, Q)`. -/
def stepP (n s : ℕ) (pq : ℤ × ℤ) : ℤ × ℤ :=
  ((pq.1 + s) / pq.2 * pq.2 - pq.1,
    ((n : ℤ) - ((pq.1 + s) / pq.2 * pq.2 - pq.1) ^ 2) / pq.2)

/-- The reduced pairs: `(P + √n) / Q > 1` and its conjugate lies in `(-1, 0)`, in integers. -/
def Red (n s : ℕ) (pq : ℤ × ℤ) : Prop :=
  0 < pq.2 ∧ pq.2 ∣ (n : ℤ) - pq.1 ^ 2 ∧ 0 < pq.1 ∧ pq.1 ≤ s ∧ (s : ℤ) < pq.1 + pq.2 ∧
    pq.2 ≤ s + pq.1

theorem sqrt_facts (n : ℕ) (hn : ¬ IsSquare n) :
    (Nat.sqrt n : ℝ) < Real.sqrt n ∧ Real.sqrt n < Nat.sqrt n + 1 ∧ Real.sqrt n ^ 2 = n ∧
      Irrational (Real.sqrt n) := by
  have hs1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hs2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hne : Nat.sqrt n * Nat.sqrt n ≠ n := fun h => hn ⟨Nat.sqrt n, h.symm⟩
  refine ⟨?_, ?_, Real.sq_sqrt (Nat.cast_nonneg n), irrational_sqrt_natCast_iff.2 hn⟩
  · rw [Real.lt_sqrt (Nat.cast_nonneg _)]
    have : Nat.sqrt n * Nat.sqrt n < n := lt_of_le_of_ne hs1 hne
    exact_mod_cast (by nlinarith : Nat.sqrt n ^ 2 < n)
  · rw [Real.sqrt_lt' (by positivity)]
    exact_mod_cast (by nlinarith : n < (Nat.sqrt n + 1) ^ 2)

theorem floor_val (n : ℕ) (hn : ¬ IsSquare n) (P Q : ℤ) (hQ : 0 < Q) :
    ⌊((P : ℝ) + Real.sqrt n) / Q⌋ = (P + Nat.sqrt n) / Q := by
  obtain ⟨h1, h2, -, -⟩ := sqrt_facts n hn
  rw [Int.floor_eq_iff]
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hlo : (P + Nat.sqrt n) / Q * Q ≤ P + Nat.sqrt n := Int.ediv_mul_le _ (ne_of_gt hQ)
  have hhi : P + Nat.sqrt n + 1 ≤ ((P + Nat.sqrt n) / Q + 1) * Q :=
    Int.add_one_le_iff.2 (Int.lt_ediv_add_one_mul_self _ hQ)
  have hlo' : (((P + Nat.sqrt n) / Q : ℤ) : ℝ) * Q ≤ (P : ℝ) + Nat.sqrt n := by exact_mod_cast hlo
  have hhi' : (P : ℝ) + Nat.sqrt n + 1 ≤ ((((P + Nat.sqrt n) / Q : ℤ) : ℝ) + 1) * Q := by
    exact_mod_cast hhi
  constructor
  · rw [le_div_iff₀ hQr]
    linarith
  · rw [div_lt_iff₀ hQr]
    linarith

/-- One step: the continued fraction map sends `val (P, Q)` to `val (stepP (P, Q))`, and reduced
pairs stay reduced. -/
theorem step_val' (n : ℕ) (hn : ¬ IsSquare n) (P Q : ℤ) (hR : Red n (Nat.sqrt n) (P, Q)) :
    cfStep (val n (P, Q)) = val n (stepP n (Nat.sqrt n) (P, Q)) ∧
      Red n (Nat.sqrt n) (stepP n (Nat.sqrt n) (P, Q)) := by
  obtain ⟨hQ, hdvd, hP, hPs, hsPQ, hQs⟩ := hR
  obtain ⟨h1, h2, hsq, hirr⟩ := sqrt_facts n hn
  obtain ⟨a, ha⟩ : ∃ a, a = (P + Nat.sqrt n) / Q := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P', P' = a * Q - P := ⟨_, rfl⟩
  have hdvd' : Q ∣ (n : ℤ) - P' ^ 2 := by
    have e : (n : ℤ) - P' ^ 2 = ((n : ℤ) - P ^ 2) + Q * (2 * a * P - a ^ 2 * Q) := by
      rw [hP']; ring
    rw [e]
    exact dvd_add hdvd (dvd_mul_right _ _)
  obtain ⟨Q', hQ'⟩ := hdvd'
  have hstep : stepP n (Nat.sqrt n) (P, Q) = (P', Q') := by
    simp only [stepP]
    rw [← ha, ← hP', hQ', Int.mul_ediv_cancel_left _ (ne_of_gt hQ)]
  rw [hstep]
  -- real-number facts
  set r := Real.sqrt n with hr
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hfl : ⌊((P : ℝ) + r) / Q⌋ = a := by rw [ha]; exact floor_val n hn P Q hQ
  have hxa1 : (a : ℝ) ≤ ((P : ℝ) + r) / Q := by rw [← hfl]; exact Int.floor_le _
  have hxa2 : ((P : ℝ) + r) / Q < a + 1 := by rw [← hfl]; exact Int.lt_floor_add_one _
  have hne : ((P : ℝ) + r) / Q ≠ a := by
    intro h
    apply hirr.ne_int (a * Q - P)
    rw [div_eq_iff (ne_of_gt hQr)] at h
    push_cast
    linarith
  have hxa : (a : ℝ) < ((P : ℝ) + r) / Q := lt_of_le_of_ne hxa1 (Ne.symm hne)
  have hP'r : (P' : ℝ) = a * Q - P := by rw [hP']; push_cast; ring
  -- (A): 0 < r - P' < Q
  have hA1 : 0 < r - P' := by
    rw [lt_div_iff₀ hQr] at hxa
    rw [hP'r]
    linarith
  have hA2 : r - P' < Q := by
    rw [div_lt_iff₀ hQr] at hxa2
    rw [hP'r]
    linarith
  -- a ≥ 1 since the value exceeds 1
  have hPsr : (P : ℝ) ≤ Nat.sqrt n := by exact_mod_cast hPs
  have hQsr : (Q : ℝ) ≤ Nat.sqrt n + P := by exact_mod_cast hQs
  have hsPQr : (Nat.sqrt n : ℝ) + 1 ≤ P + Q := by
    have : (Nat.sqrt n : ℤ) + 1 ≤ P + Q := hsPQ
    exact_mod_cast this
  have ha1 : (1 : ℝ) ≤ a := by
    have : (1 : ℤ) ≤ a := by
      rw [← hfl, Int.le_floor, le_div_iff₀ hQr]
      push_cast
      linarith
    exact_mod_cast this
  -- (B): Q < r + P'
  have hB : (Q : ℝ) < r + P' := by
    rw [hP'r]
    nlinarith
  -- Q Q' = (r - P') (r + P')
  have hQQ : (Q : ℝ) * Q' = (r - P') * (r + P') := by
    have e : ((Q * Q' : ℤ) : ℝ) = ((n : ℤ) - P' ^ 2 : ℤ) := by rw [hQ']
    push_cast at e
    rw [e]
    nlinarith [hsq]
  have hQ'pos : (0 : ℝ) < Q' := by
    have hprod : 0 < (r - P') * (r + P') := mul_pos hA1 (by linarith)
    rw [← hQQ] at hprod
    exact pos_of_mul_pos_right hprod (le_of_lt hQr)
  have hC1 : (Q' : ℝ) < P' + r := by nlinarith
  have hC2 : r - P' < Q' := by nlinarith
  refine ⟨?_, ?_⟩
  · -- the value
    unfold cfStep val
    simp only
    rw [hfl, if_neg hne]
    have hrP : r - P' ≠ 0 := ne_of_gt hA1
    have hQ'ne : (Q' : ℝ) ≠ 0 := ne_of_gt hQ'pos
    have e1 : ((P : ℝ) + r) / Q - a = (r - P') / Q := by
      rw [hP'r]
      field_simp
      ring
    rw [e1, one_div_div, div_eq_div_iff hrP hQ'ne]
    linarith [hQQ]
  · -- reducedness of (P', Q')
    have hQ'int : (0 : ℤ) < Q' := by exact_mod_cast hQ'pos
    have hP'int : (0 : ℤ) < P' := by
      have : (0 : ℝ) < P' := by linarith
      exact_mod_cast this
    have hP's : P' ≤ Nat.sqrt n := by
      have : (P' : ℝ) < Nat.sqrt n + 1 := by linarith
      have : P' < (Nat.sqrt n : ℤ) + 1 := by exact_mod_cast this
      omega
    have hsP'Q' : (Nat.sqrt n : ℤ) < P' + Q' := by
      have : (Nat.sqrt n : ℝ) < P' + Q' := by linarith
      exact_mod_cast this
    have hQ's : Q' ≤ Nat.sqrt n + P' := by
      have : (Q' : ℝ) < Nat.sqrt n + 1 + P' := by linarith
      have : Q' < (Nat.sqrt n : ℤ) + 1 + P' := by exact_mod_cast this
      omega
    exact ⟨hQ'int, ⟨Q, by rw [hQ']; ring⟩, hP'int, hP's, hsP'Q', hQ's⟩

theorem step_val (n : ℕ) (hn : ¬ IsSquare n) (pq : ℤ × ℤ) (hR : Red n (Nat.sqrt n) pq) :
    cfStep (val n pq) = val n (stepP n (Nat.sqrt n) pq) ∧
      Red n (Nat.sqrt n) (stepP n (Nat.sqrt n) pq) := by
  obtain ⟨P, Q⟩ := pq
  exact step_val' n hn P Q hR

/-- The first step: `cfStep √n = (s + √n) / (n - s^2)`, a reduced pair. -/
theorem first (n : ℕ) (hn : ¬ IsSquare n) :
    cfStep (Real.sqrt n) = val n (Nat.sqrt n, (n : ℤ) - Nat.sqrt n ^ 2) ∧
      Red n (Nat.sqrt n) (Nat.sqrt n, (n : ℤ) - Nat.sqrt n ^ 2) := by
  obtain ⟨h1, h2, hsq, hirr⟩ := sqrt_facts n hn
  have hs1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hs2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hne : Nat.sqrt n * Nat.sqrt n ≠ n := fun h => hn ⟨Nat.sqrt n, h.symm⟩
  have hlt : Nat.sqrt n * Nat.sqrt n < n := lt_of_le_of_ne hs1 hne
  have hspos : 0 < Nat.sqrt n := by
    rcases Nat.eq_zero_or_pos (Nat.sqrt n) with h0 | h0
    · exfalso
      rw [h0] at hs2
      have : n = 0 := by omega
      exact hn ⟨0, by rw [this]⟩
    · exact h0
  refine ⟨?_, ?_⟩
  · unfold cfStep val
    simp only
    have hfl : ⌊Real.sqrt n⌋ = Nat.sqrt n := by
      rw [Real.floor_real_sqrt_eq_nat_sqrt]
    rw [hfl]
    have hne' : Real.sqrt n ≠ ((Nat.sqrt n : ℤ) : ℝ) := hirr.ne_int _
    rw [if_neg hne']
    have hd : Real.sqrt n - ((Nat.sqrt n : ℤ) : ℝ) ≠ 0 := sub_ne_zero.2 hne'
    have hD : ((n : ℤ) - (Nat.sqrt n : ℤ) ^ 2 : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (n : ℝ) - (Nat.sqrt n : ℝ) ^ 2 := by
        have : (Nat.sqrt n : ℝ) ^ 2 < n := by exact_mod_cast (by nlinarith : Nat.sqrt n ^ 2 < n)
        linarith
      push_cast
      exact ne_of_gt this
    push_cast at hd hD ⊢
    rw [div_eq_div_iff hd hD]
    nlinarith [hsq]
  · refine ⟨?_, dvd_refl _, ?_, le_refl _, ?_, ?_⟩
    · have : (Nat.sqrt n : ℤ) ^ 2 < n := by exact_mod_cast (by nlinarith : Nat.sqrt n ^ 2 < n)
      show (0 : ℤ) < (n : ℤ) - (Nat.sqrt n : ℤ) ^ 2
      linarith
    · show (0 : ℤ) < (Nat.sqrt n : ℤ)
      exact_mod_cast hspos
    · have : (Nat.sqrt n : ℤ) ^ 2 < n := by exact_mod_cast (by nlinarith : Nat.sqrt n ^ 2 < n)
      show (Nat.sqrt n : ℤ) < (Nat.sqrt n : ℤ) + ((n : ℤ) - (Nat.sqrt n : ℤ) ^ 2)
      linarith
    · have : (n : ℤ) < ((Nat.sqrt n : ℤ) + 1) ^ 2 := by exact_mod_cast (by nlinarith : n < (Nat.sqrt n + 1) ^ 2)
      show (n : ℤ) - (Nat.sqrt n : ℤ) ^ 2 ≤ (Nat.sqrt n : ℤ) + (Nat.sqrt n : ℤ)
      nlinarith

/-- The state after `k + 1` steps of the continued fraction of `√n`. -/
def state (n : ℕ) (k : ℕ) : ℤ × ℤ :=
  (stepP n (Nat.sqrt n))^[k] (Nat.sqrt n, (n : ℤ) - Nat.sqrt n ^ 2)

theorem iter (n : ℕ) (hn : ¬ IsSquare n) : ∀ k : ℕ,
    Nat.iterate cfStep (k + 1) (Real.sqrt n) = val n (state n k) ∧ Red n (Nat.sqrt n) (state n k) := by
  intro k
  induction k with
  | zero =>
    simp only [state, Function.iterate_zero, id, zero_add, Function.iterate_one]
    exact first n hn
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hs : state n (k + 1) = stepP n (Nat.sqrt n) (state n k) := by
      simp only [state]
      rw [Function.iterate_succ_apply']
    have := step_val n hn (state n k) ih2
    rw [hs, Function.iterate_succ_apply', ih1]
    exact this

/-- `stepP` is injective on reduced pairs. -/
theorem step_inj (n : ℕ) (hn : ¬ IsSquare n) (x y : ℤ × ℤ) (hx : Red n (Nat.sqrt n) x)
    (hy : Red n (Nat.sqrt n) y) (h : stepP n (Nat.sqrt n) x = stepP n (Nat.sqrt n) y) : x = y := by
  obtain ⟨P1, Q1⟩ := x
  obtain ⟨P2, Q2⟩ := y
  have hx' := (step_val' n hn P1 Q1 hx).2
  obtain ⟨hQ1, hd1, hP1, hP1s, hs1, -⟩ := hx
  obtain ⟨hQ2, hd2, hP2, hP2s, hs2, -⟩ := hy
  simp only [stepP, Prod.mk.injEq] at h
  obtain ⟨hPP, hQQ⟩ := h
  set a1 := (P1 + Nat.sqrt n) / Q1
  set a2 := (P2 + Nat.sqrt n) / Q2
  set P' := a1 * Q1 - P1 with hP'
  have hQ'pos : 0 < ((n : ℤ) - P' ^ 2) / Q1 := by
    have := hx'.1
    simp only [stepP] at this
    exact this
  -- Q1 * Q' = n - P'^2 = Q2 * Q'
  have hdv1 : Q1 ∣ (n : ℤ) - P' ^ 2 := by
    have e : (n : ℤ) - P' ^ 2 = ((n : ℤ) - P1 ^ 2) + Q1 * (2 * a1 * P1 - a1 ^ 2 * Q1) := by
      rw [hP']; ring
    rw [e]
    exact dvd_add hd1 (dvd_mul_right _ _)
  have hdv2 : Q2 ∣ (n : ℤ) - P' ^ 2 := by
    rw [hPP]
    have e : (n : ℤ) - (a2 * Q2 - P2) ^ 2 = ((n : ℤ) - P2 ^ 2) + Q2 * (2 * a2 * P2 - a2 ^ 2 * Q2) := by
      ring
    rw [e]
    exact dvd_add hd2 (dvd_mul_right _ _)
  obtain ⟨c1, hc1⟩ := hdv1
  obtain ⟨c2, hc2⟩ := hdv2
  have hc1' : ((n : ℤ) - P' ^ 2) / Q1 = c1 := by rw [hc1, Int.mul_ediv_cancel_left _ (ne_of_gt hQ1)]
  have hc2' : ((n : ℤ) - (a2 * Q2 - P2) ^ 2) / Q2 = c2 := by
    rw [← hPP, hc2, Int.mul_ediv_cancel_left _ (ne_of_gt hQ2)]
  rw [hc1', hc2'] at hQQ
  rw [hc1'] at hQ'pos
  have hQeq : Q1 = Q2 := by
    have : Q1 * c1 = Q2 * c1 := by rw [← hc1, hQQ, ← hc2]
    exact Int.eq_of_mul_eq_mul_right (ne_of_gt hQ'pos) this
  subst hQeq
  -- P1 and P2 agree modulo Q1 and differ by less than Q1
  have hdiff : P1 - P2 = (a1 - a2) * Q1 := by
    have : a1 * Q1 - P1 = a2 * Q1 - P2 := hPP
    linarith
  have hlt1 : P1 - P2 < Q1 := by omega
  have hlt2 : P2 - P1 < Q1 := by omega
  have ha : a1 = a2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have : (a1 - a2) * Q1 ≤ -Q1 := by nlinarith
      omega
    · have : Q1 ≤ (a1 - a2) * Q1 := by nlinarith
      omega
  have hP : P1 = P2 := by rw [ha, sub_self, zero_mul] at hdiff; omega
  rw [hP]

end OMAa006702H1

open OMAa006702H1 in
theorem OMA.solution : OMA.R_oeis_a006702_R1.H1 := by
  intro n hn
  -- the reduced states lie in a finite box
  have hbox : ∀ k, state n k ∈ (Finset.Icc (1 : ℤ) (Nat.sqrt n) ×ˢ Finset.Icc (1 : ℤ) (2 * Nat.sqrt n)) := by
    intro k
    obtain ⟨hQ, -, hP, hPs, -, hQs⟩ := (iter n hn k).2
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  -- pigeonhole
  have hcard : (Finset.Icc (1 : ℤ) (Nat.sqrt n) ×ˢ Finset.Icc (1 : ℤ) (2 * Nat.sqrt n)).card <
      (Finset.range (2 * Nat.sqrt n * Nat.sqrt n + 1)).card := by
    rw [Finset.card_product, Int.card_Icc, Int.card_Icc, Finset.card_range]
    have e1 : ((Nat.sqrt n : ℤ) + 1 - 1).toNat = Nat.sqrt n := by omega
    have e2 : ((2 * Nat.sqrt n : ℤ) + 1 - 1).toNat = 2 * Nat.sqrt n := by omega
    rw [e1, e2]
    nlinarith
  obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := fun k => state n k) (fun k _ => hbox k)
  -- WLOG i < j
  obtain ⟨i, j, hlt, heq⟩ : ∃ i j, i < j ∧ state n i = state n j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, heq⟩
    · exact ⟨j, i, h, heq.symm⟩
  set m := j - i with hm
  -- go back to the start by injectivity
  have hback : ∀ t, t ≤ i → state n (i - t) = state n (i - t + m) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [Nat.sub_zero, show i + m = j by omega]
      exact heq
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have e1 : state n (i - t) = stepP n (Nat.sqrt n) (state n (i - (t + 1))) := by
        simp only [state]
        rw [show i - t = (i - (t + 1)) + 1 by omega, Function.iterate_succ_apply']
      have e2 : state n (i - t + m) = stepP n (Nat.sqrt n) (state n (i - (t + 1) + m)) := by
        simp only [state]
        rw [show i - t + m = (i - (t + 1) + m) + 1 by omega, Function.iterate_succ_apply']
      rw [e1, e2] at h1
      exact step_inj n hn _ _ (iter n hn _).2 (iter n hn _).2 h1
  have h0 : state n 0 = state n m := by
    have := hback i le_rfl
    rwa [Nat.sub_self, zero_add] at this
  have h0' : (stepP n (Nat.sqrt n))^[m] ((Nat.sqrt n, (n : ℤ) - Nat.sqrt n ^ 2) : ℤ × ℤ) =
      ((Nat.sqrt n, (n : ℤ) - Nat.sqrt n ^ 2) : ℤ × ℤ) := by
    have := h0
    simp only [state, Function.iterate_zero, id] at this
    exact this.symm
  have hper : ∀ k, state n k = state n (k + m) := by
    intro k
    simp only [state]
    rw [Function.iterate_add_apply, h0']
  refine ⟨m, by omega, fun k hk => ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold OMA.S_oeis_a006702.cfCoeff
  rw [show k' + 1 + m = (k' + m) + 1 by ring, (iter n hn (k' + m)).1, (iter n hn k').1, ← hper k']

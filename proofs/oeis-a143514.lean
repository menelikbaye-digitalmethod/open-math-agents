import OMAStatements.S_oeis_a143514

namespace OMA.S_oeis_a143514
open scoped goldenRatio

-- The lower convergents, written as denominator and numerator. The error
-- coordinate changes the lattice coordinates from (q, p) to (q, qφ - p).
private def X (i : ℕ) : ℤ := Nat.fib (2 * i + 1)
private def Y (i : ℕ) : ℤ := Nat.fib (2 * i + 2)
private noncomputable def e (q p : ℤ) : ℝ := (q : ℝ) * phi - p
private noncomputable def E (i : ℕ) : ℝ := e (X i) (Y i)
private noncomputable def r : ℝ := -Real.goldenConj

private lemma rpos : 0 < r := neg_pos.mpr Real.goldenConj_neg
private lemma rlt : r < 1 := by
  rw [r, ← Real.inv_goldenRatio]
  exact inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio

private lemma E_eq (i : ℕ) : E i = r ^ (2 * i + 1) := by
  have h := Real.fib_succ_sub_goldenRatio_mul_fib (2 * i + 1)
  simp only [E, e, X, Y, Int.cast_natCast, phi, mul_comm (↑(Nat.fib (2 * i + 1)) : ℝ)]
  rw [← neg_sub, h, r, Odd.neg_pow (⟨i, rfl⟩ : Odd (2 * i + 1))]

private lemma E_pos (i : ℕ) : 0 < E i := by rw [E_eq]; exact pow_pos rpos _
private lemma E_step (i : ℕ) : E (i + 1) < E i := by
  rw [E_eq, E_eq, show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega, pow_add]
  have h := rpos
  have h' := rlt
  have h'' : r^2 < 1 := by nlinarith [mul_pos h (sub_pos.mpr h')]
  have hp : 0 < r^(2 * i + 1) := pow_pos h _
  nlinarith [mul_pos hp (sub_pos.mpr h'')]

private lemma X_pos (i : ℕ) : 0 < X i := by
  unfold X
  exact_mod_cast Nat.fib_pos.mpr (by omega : 0 < 2 * i + 1)

private lemma X_step (i : ℕ) : X i < X (i + 1) := by
  unfold X
  cases i with
  | zero => decide
  | succ i => exact_mod_cast (Nat.fib_lt_fib (by omega : 2 ≤ 2 * (i + 1) + 1)).2 (by omega : 2 * (i + 1) + 1 < 2 * (i + 1 + 1) + 1)

private lemma det (i : ℕ) : X i * Y (i + 1) - Y i * X (i + 1) = 1 := by
  have hx (j : ℕ) : X (j + 1) = X j + Y j := by
    unfold X Y
    rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega, Nat.fib_add_two]
    push_cast
    rfl
  have hy (j : ℕ) : Y (j + 1) = X j + 2 * Y j := by
    unfold X Y
    rw [show 2 * (j + 1) + 2 = (2 * j + 2) + 2 by omega, Nat.fib_add_two,
      show 2 * j + 2 + 1 = (2 * j + 1) + 2 by omega, Nat.fib_add_two (n := 2 * j + 1)]
    push_cast
    ring
  induction i with
  | zero => decide
  | succ i ih =>
    rw [hx (i + 1), hy (i + 1), hx i, hy i]
    rw [hx i, hy i] at ih
    linear_combination ih

-- Integer coordinates in the basis of two neighboring lower convergents.
private def A (i : ℕ) (q p : ℤ) : ℤ := q * Y (i + 1) - p * X (i + 1)
private def B (i : ℕ) (q p : ℤ) : ℤ := X i * p - Y i * q
private def L (i : ℕ) (q p : ℤ) : ℤ := A i q p + B i q p

private lemma coords (i : ℕ) (q p : ℤ) :
    q = A i q p * X i + B i q p * X (i + 1) ∧
    p = A i q p * Y i + B i q p * Y (i + 1) := by
  constructor
  · unfold A B
    linear_combination -q * det i
  · unfold A B
    linear_combination -p * det i

private lemma castA (i : ℕ) (q p : ℤ) :
    (A i q p : ℝ) = (X (i + 1) : ℝ) * e q p - q * E (i + 1) := by
  unfold A E e
  push_cast
  ring

private lemma castB (i : ℕ) (q p : ℤ) :
    (B i q p : ℝ) = q * E i - (X i : ℝ) * e q p := by
  unfold B E e
  push_cast
  ring

-- The sum of the coordinates is positive on the positive-error quadrant,
-- even for a point outside the sector of this particular basis.
private lemma L_pos (i : ℕ) {q p : ℤ} (hq : 0 < q) (he : 0 < e q p) :
    1 ≤ L i q p := by
  have hx : (X i : ℝ) < X (i + 1) := by exact_mod_cast X_step i
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h : (0 : ℝ) < L i q p := by
    simp only [L, Int.cast_add, castA, castB]
    nlinarith [mul_pos (sub_pos.mpr hx) he, mul_pos hq' (sub_pos.mpr (E_step i))]
  exact_mod_cast (show (0 : ℝ) < (L i q p : ℝ) from h)

private lemma E_small {δ : ℝ} (hδ : 0 < δ) : ∃ i, E i < δ := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one rpos.le rlt).eventually
    (gt_mem_nhds hδ)
  obtain ⟨i, hi⟩ := Filter.eventually_atTop.mp h
  exact ⟨i, by rw [E_eq]; exact hi _ (by omega)⟩

private noncomputable def f (q : ℕ) : ℝ := Int.fract ((q : ℝ) * phi)
private noncomputable def P (q : ℕ) : ℤ := ⌊(q : ℝ) * phi⌋

private lemma eP (q : ℕ) : e q (P q) = f q := by
  rfl

private lemma fpos {q : ℕ} (hq : 0 < q) : 0 < f q := by
  have h := Int.fract_nonneg ((q : ℝ) * phi)
  by_contra! hn
  have hz : e q (P q) = 0 := by rw [eP]; exact le_antisymm hn h
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hv : phi = ((P q : ℚ) / (q : ℚ) : ℚ) := by
    push_cast
    apply (eq_div_iff hq').2
    simp only [e, Int.cast_natCast, sub_eq_zero] at hz
    linarith
  exact Real.goldenRatio_irrational ⟨_, hv.symm⟩

private lemma f_lt_one (q : ℕ) : f q < 1 := Int.fract_lt_one _

private lemma sector {q : ℕ} (hq : 0 < q) :
    ∃ i, 0 < A i q (P q) ∧ 0 ≤ B i q (P q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hbase : f q ≤ (q : ℝ) * E 0 := by
    rcases eq_or_lt_of_le (show 1 ≤ q by omega) with he | he
    · subst q
      have hp : P 1 = 1 := by
        unfold P
        norm_num
        exact Int.floor_eq_iff.mpr ⟨by exact_mod_cast Real.one_lt_goldenRatio.le, by norm_num; exact Real.goldenRatio_lt_two⟩
      simpa [E, X, Y, hp, eP] using (le_of_eq (eP 1).symm)
    · have hE : (1:ℝ)/2 < E 0 := by
        have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
        have hp := Real.sqrt_nonneg (5:ℝ)
        norm_num [E, X, Y, e, phi, Nat.fib]
        nlinarith
      have hq2 : (2:ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
      nlinarith [f_lt_one q, mul_nonneg (sub_nonneg.mpr hq2) (E_pos 0).le]
  have hex : ∃ i, (q : ℝ) * E (i + 1) < (X (i + 1) : ℝ) * f q := by
    obtain ⟨j, hj⟩ := E_small (div_pos (fpos hq) hq')
    refine ⟨j, ?_⟩
    have hx : (1:ℝ) ≤ X (j + 1) := by exact_mod_cast (X_pos (j + 1))
    have hh := (lt_div_iff₀ hq').mp hj
    nlinarith [E_step j, mul_pos hq' (sub_pos.mpr (E_step j)),
      mul_nonneg (sub_nonneg.mpr hx) (fpos hq).le]
  let i := Nat.find hex
  refine ⟨i, ?_, ?_⟩
  · have hh := Nat.find_spec hex
    have ht : (0:ℝ) < (A i q (P q) : ℝ) := by
      rw [castA, eP]
      push_cast
      exact sub_pos.mpr hh
    exact_mod_cast ht
  · have hb : (X i : ℝ) * f q ≤ (q : ℝ) * E i := by
      cases hi : i with
      | zero => simpa [X, Nat.fib] using hbase
      | succ j =>
        exact le_of_not_gt (Nat.find_min hex (show j < Nat.find hex by change j < i; omega))
    have ht : (0:ℝ) ≤ (B i q (P q) : ℝ) := by
      rw [castB, eP]
      push_cast
      exact sub_nonneg.mpr hb
    exact_mod_cast ht

-- The sector is half-open at its right endpoint, so the coefficient of the
-- left basis vector is positive. The coordinate sum gives the row rank.
private def R (n : ℤ) (q : ℕ) : Prop :=
  ∃ (i : ℕ) (a b : ℤ), 0 < a ∧ 0 ≤ b ∧ a + b = n ∧
    (q : ℤ) = a * X i + b * X (i + 1) ∧ P q = a * Y i + b * Y (i + 1)

private lemma R_exists {q : ℕ} (hq : 0 < q) : ∃ n : ℤ, R n q := by
  obtain ⟨i, ha, hb⟩ := sector hq
  obtain ⟨hx, hy⟩ := coords i q (P q)
  exact ⟨_, i, _, _, ha, hb, rfl, hx, hy⟩

private lemma R_pos {n q} (h : R n q) : 0 < n ∧ 0 < q := by
  obtain ⟨i, a, b, ha, hb, hn, hq, _⟩ := h
  have hh : (0:ℤ) < q := by
    rw [hq]
    exact add_pos_of_pos_of_nonneg (mul_pos ha (X_pos i)) (mul_nonneg hb (X_pos _).le)
  exact ⟨by omega, by exact_mod_cast hh⟩

private lemma L_add (i j : ℕ) (a b : ℤ) :
    L j (a * X i + b * X (i + 1)) (a * Y i + b * Y (i + 1)) =
      a * L j (X i) (Y i) + b * L j (X (i + 1)) (Y (i + 1)) := by
  unfold L A B
  ring

private lemma R_bound {n q} (h : R n q) (j : ℕ) : n ≤ L j q (P q) := by
  obtain ⟨i, a, b, ha, hb, hn, hq, hp⟩ := h
  rw [hq, hp, L_add, ← hn]
  have h₁ := L_pos j (X_pos i) (E_pos i)
  have h₂ := L_pos j (X_pos (i + 1)) (E_pos (i + 1))
  nlinarith [mul_nonneg ha.le (sub_nonneg.mpr h₁), mul_nonneg hb (sub_nonneg.mpr h₂)]

private lemma R_attain {n q} (h : R n q) : ∃ i, L i q (P q) = n := by
  obtain ⟨i, a, b, _, _, hn, hq, hp⟩ := h
  refine ⟨i, ?_⟩
  rw [hq, hp, L_add, ← hn]
  unfold L A B
  linear_combination (a + b) * det i

private lemma R_unique {n m q} (hn : R n q) (hm : R m q) : n = m := by
  obtain ⟨i, hi⟩ := R_attain hn
  obtain ⟨j, hj⟩ := R_attain hm
  exact le_antisymm ((R_bound hn j).trans_eq hj) ((R_bound hm i).trans_eq hi)

private lemma R_strict {n m p q} (hp : R n p) (hq : R m q)
    (hx : p < q) (hf : f p < f q) : n < m := by
  obtain ⟨i, hi⟩ := R_attain hq
  have h := R_bound hp i
  have hd : 0 < e ((q:ℤ)-p) (P q-P p) := by
    have h₁ := eP p
    have h₂ := eP q
    unfold e at *
    push_cast at *
    linarith
  have hl := L_pos i (show 0 < (q:ℤ)-p by omega) hd
  have he : L i ((q:ℤ)-p) (P q-P p) = L i q (P q)-L i p (P p) := by
    unfold L A B
    ring
  omega

private lemma combo_error (i : ℕ) (a b : ℤ) :
    e (a * X i + b * X (i + 1)) (a * Y i + b * Y (i + 1)) = (a:ℝ) * E i + (b:ℝ) * E (i + 1) := by
  unfold E e
  push_cast
  ring

private lemma combo {i : ℕ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hn : 0 < a + b) (he : (a:ℝ) * E i + (b:ℝ) * E (i + 1) < 1) :
    ∃ q : ℕ, R (a + b) q ∧ (q:ℤ) = a * X i + b * X (i + 1) ∧
      P q = a * Y i + b * Y (i + 1) ∧ f q = (a:ℝ) * E i + (b:ℝ) * E (i + 1) := by
  let z := a * X i + b * X (i + 1)
  have hz : 0 ≤ z := add_nonneg (mul_nonneg ha (X_pos _).le) (mul_nonneg hb (X_pos _).le)
  refine ⟨z.toNat, ?_⟩
  have hq : (z.toNat:ℤ) = z := Int.toNat_of_nonneg hz
  have herror : e z (a * Y i + b * Y (i + 1)) = (a:ℝ) * E i + (b:ℝ) * E (i + 1) := combo_error i a b
  have hlow : 0 ≤ (a:ℝ) * E i + (b:ℝ) * E (i + 1) :=
    add_nonneg (mul_nonneg (by exact_mod_cast ha) (E_pos _).le)
      (mul_nonneg (by exact_mod_cast hb) (E_pos _).le)
  have hp : P z.toNat = a * Y i + b * Y (i + 1) := by
    unfold P
    apply Int.floor_eq_iff.mpr
    have hcast : (z.toNat:ℝ) = (z:ℝ) := by exact_mod_cast hq
    rw [hcast]
    unfold e at herror
    constructor <;> linarith
  have hf := eP z.toNat
  rw [hq, hp, herror] at hf
  refine ⟨?_, hq, hp, hf.symm⟩
  by_cases hh : 0 < a
  · exact ⟨i, a, b, hh, hb, rfl, hq, hp⟩
  · have hzero : a = 0 := by omega
    change (z.toNat:ℤ) = a * X i + b * X (i + 1) at hq
    subst a
    exact ⟨i + 1, b,0, by omega, le_rfl, by omega, by simpa only [zero_mul, zero_add, mul_zero, add_zero] using hq, by simpa only [zero_mul, zero_add, mul_zero, add_zero] using hp⟩

private lemma R_nonempty {n : ℤ} (hn : 0 < n) : ∃ q, R n q := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨i, hi⟩ := E_small (div_pos (by norm_num : (0:ℝ) < 1) hn')
  obtain ⟨q, hq,-⟩ := combo (i := i) (a := n) (b := 0) hn.le le_rfl (by omega)
    (by push_cast; rw [zero_mul, add_zero]; nlinarith [(lt_div_iff₀ hn').mp hi])
  exact ⟨q, by simpa using hq⟩

-- A point of higher rank has a point of rank n below it in both coordinates.
private lemma R_pred {n m : ℤ} {q : ℕ} (hn : 0 < n) (hm : n < m) (hq : R m q) :
    ∃ p, R n p ∧ p < q ∧ f p < f q := by
  obtain ⟨i, a, b, ha, hb, hs, hx, hy⟩ := hq
  let c := min a n
  let d := n-c
  have hc : 0 ≤ c := le_min ha.le hn.le
  have hca : c ≤ a := min_le_left ..
  have hcn : c ≤ n := min_le_right ..
  have hd : 0 ≤ d := sub_nonneg.mpr hcn
  have hdb : d ≤ b := by
    dsimp [d, c]
    grind
  have hcd : c + d = n := by dsimp [d]; omega
  have hmore : c < a ∨ d < b := by omega
  have hdiffZ (x y : ℤ) (hxx : 0 < x) (hyy : 0 < y) :
      c * x + d * y < a * x + b * y := by
    rcases hmore with h | h
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right h hxx) (mul_le_mul_of_nonneg_right hdb hyy.le)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right hca hxx.le) (mul_lt_mul_of_pos_right h hyy)
  have hdiffR (x y : ℝ) (hxx : 0 < x) (hyy : 0 < y) :
      (c:ℝ) * x + (d:ℝ) * y < (a:ℝ) * x + (b:ℝ) * y := by
    rcases hmore with h | h
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right (by exact_mod_cast h) hxx)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hdb) hyy.le)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hca) hxx.le)
        (mul_lt_mul_of_pos_right (by exact_mod_cast h) hyy)
  have hf := eP q
  rw [hx, hy, combo_error] at hf
  have hfe := hdiffR (E i) (E (i + 1)) (E_pos _) (E_pos _)
  rw [hf] at hfe
  obtain ⟨p, hp, hpx, _, hpf⟩ := combo hc hd (hcd.symm ▸ hn) (hfe.trans (f_lt_one q))
  rw [hcd] at hp
  refine ⟨p, hp, ?_, hpf.trans_lt hfe⟩
  have h := hdiffZ (X i) (X (i + 1)) (X_pos _) (X_pos _)
  rw [← hx, ← hpx] at h
  exact_mod_cast h

private lemma X_mono : Monotone X := (strictMono_nat_of_lt_succ X_step).monotone

private lemma R_interval {n q i a b}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : a + b = n)
    (hx : (q:ℤ) = a * X i + b * X (i + 1)) :
    n * X i ≤ (q:ℤ) ∧ (q:ℤ) ≤ n * X (i + 1) := by
  rw [hx, ← hn]
  constructor <;> nlinarith [
    mul_nonneg ha (sub_nonneg.mpr (X_step i).le),
    mul_nonneg hb (sub_nonneg.mpr (X_step i).le)]

-- The next point on the rank-n chain replaces one copy of the left basis
-- vector with one copy of the right basis vector.
private lemma R_succ {n q} (hq : R n q) :
    ∃ t i, R n t ∧ q < t ∧ f t < f q ∧
      (∀ u, R n u → q < u → t ≤ u) ∧
      (t:ℤ)-(q:ℤ) = X (i + 1)-X i ∧ P t-P q = Y (i + 1)-Y i ∧
      (q:ℤ) * P t-P q * (t:ℤ) = n := by
  have hn := (R_pos hq).1
  obtain ⟨i, a, b, ha, hb, hs, hx, hy⟩ := hq
  have hcasta : ((a-1:ℤ):ℝ) = (a:ℝ)-1 := by push_cast; rfl
  have hcastb : ((b + 1:ℤ):ℝ) = (b:ℝ) + 1 := by push_cast; rfl
  have hf := eP q
  rw [hx, hy, combo_error] at hf
  have ht' : (((a-1:ℤ):ℝ)) * E i + (((b + 1:ℤ):ℝ)) * E (i + 1) < f q := by
    rw [hcasta, hcastb]
    nlinarith [E_step i]
  obtain ⟨t, ht, htx, hty, htf⟩ := combo (i := i) (a := a-1) (b := b + 1)
    (by omega) (by omega) (by omega) (ht'.trans (f_lt_one q))
  have hsum : (a-1) + (b + 1) = n := by omega
  rw [hsum] at ht
  have hdx : (t:ℤ)-(q:ℤ) = X (i + 1)-X i := by rw [htx, hx]; ring
  have hdy : P t-P q = Y (i + 1)-Y i := by rw [hty, hy]; ring
  refine ⟨t, i, ht, ?_, htf.trans_lt ht', ?_, hdx, hdy, ?_⟩
  · have hh : (q:ℤ) < (t:ℤ) := by have := X_step i; omega
    exact_mod_cast hh
  · intro u hu hqu
    obtain ⟨j, c, d, hc, hd, hcd, hux, _⟩ := hu
    have hqu' : (q:ℤ) < (u:ℤ) := by exact_mod_cast hqu
    have hi := R_interval ha.le hb hs hx
    have hj := R_interval hc.le hd hcd hux
    have hk := R_interval (show 0 ≤ a-1 by omega) (show 0 ≤ b + 1 by omega) hsum htx
    have htu : (t:ℤ) ≤ (u:ℤ) := by
      rcases lt_trichotomy j i with h | h | h
      · have hh := mul_le_mul_of_nonneg_left (X_mono (show j + 1 ≤ i by omega)) hn.le
        omega
      · subst j
        have heq : (u:ℤ)-(q:ℤ) = (d-b) * (X (i + 1)-X i) := by
          rw [hux, hx]
          have hh : c = a + b-d := by omega
          rw [hh]
          ring
        have hpos : 0 < X (i + 1)-X i := sub_pos.mpr (X_step i)
        have hdb : 1 ≤ d-b := by
          by_contra! h
          have hh := mul_nonpos_of_nonpos_of_nonneg (show d-b ≤ 0 by omega) hpos.le
          omega
        have hmul := mul_le_mul_of_nonneg_right hdb hpos.le
        linarith
      · have hh := mul_le_mul_of_nonneg_left (X_mono (show i + 1 ≤ j by omega)) hn.le
        omega
    exact_mod_cast htu
  · rw [hx, hy, htx, hty, ← hs]
    linear_combination (a + b) * det i

private lemma least_nat {S : Set ℕ} {t : ℕ} (ht : t ∈ S)
    (hle : ∀ u ∈ S, t ≤ u) : sInf S = t :=
  le_antisymm (csInf_le' ht) (le_csInf ⟨t, ht⟩ hle)

private lemma first_rank {U : Set ℕ} {m : ℕ}
    (hU : ∀ q, q ∈ U ↔ ∃ n : ℤ, n ≤ m ∧ R n q) :
    R ((m:ℤ) + 1) (firstTerm U) ∧
      ∀ q, R ((m:ℤ) + 1) q → firstTerm U ≤ q := by
  classical
  let n : ℤ := (m:ℤ) + 1
  have hn : 0 < n := by dsimp [n]; omega
  have hex := R_nonempty hn
  let t := Nat.find hex
  have ht : R n t := Nat.find_spec hex
  have he : firstTerm U = t := by
    unfold firstTerm
    apply least_nat
    · refine ⟨(R_pos ht).2, ?_⟩
      intro hh
      obtain ⟨j, hj, hjt⟩ := (hU t).mp hh
      have := R_unique hjt ht
      dsimp [n] at this
      omega
    · intro q hq
      change 0 < q ∧ q ∉ U at hq
      obtain ⟨j, hj⟩ := R_exists hq.1
      have hnj : n ≤ j := by
        by_contra! hh
        apply hq.2
        exact (hU q).mpr ⟨j, by dsimp [n] at hh; omega, hj⟩
      obtain heq | hlt := eq_or_lt_of_le hnj
      · exact Nat.find_min' hex (heq ▸ hj)
      · obtain ⟨u, hu, huq, _⟩ := R_pred hn hlt hj
        exact (Nat.find_min' hex hu).trans huq.le
  rw [he]
  exact ⟨ht, fun q hq => Nat.find_min' hex hq⟩

-- A higher-rank candidate cannot be the least eligible denominator, because
-- its rank-(m + 1) predecessor is also eligible and has a smaller denominator.
private lemma next_rank {U : Set ℕ} {m q : ℕ}
    (hU : ∀ q, q ∈ U ↔ ∃ n : ℤ, n ≤ m ∧ R n q)
    (hq : R ((m:ℤ) + 1) q) :
    let t := nextTerm U q
    R ((m:ℤ) + 1) t ∧ q < t ∧
      (∀ u, R ((m:ℤ) + 1) u → q < u → t ≤ u) ∧
      ∃ i, (t:ℤ)-(q:ℤ) = X (i + 1)-X i ∧ P t-P q = Y (i + 1)-Y i ∧
        (q:ℤ) * P t-P q * (t:ℤ) = (m:ℤ) + 1 := by
  dsimp
  obtain ⟨t, i, ht, hqt, hft, hmin, hdx, hdy, hdet⟩ := R_succ hq
  have he : nextTerm U q = t := by
    unfold nextTerm
    apply least_nat
    · refine ⟨(R_pos ht).2, ?_, hft⟩
      intro hh
      obtain ⟨j, hj, hjt⟩ := (hU t).mp hh
      have := R_unique hjt ht
      omega
    · intro u hu
      change 0 < u ∧ u ∉ U ∧ f u < f q at hu
      obtain ⟨j, hj⟩ := R_exists hu.1
      have hnj : (m:ℤ) + 1 ≤ j := by
        by_contra! hh
        exact hu.2.1 ((hU u).mpr ⟨j, by omega, hj⟩)
      obtain heq | hlt := eq_or_lt_of_le hnj
      · have hur : R ((m:ℤ) + 1) u := heq ▸ hj
        apply hmin u hur
        by_contra! hh
        rcases lt_or_eq_of_le hh with hh | rfl
        · have := R_strict hur hq hh hu.2.2
          omega
        · exact (lt_irrefl _ hu.2.2)
      · obtain ⟨v, hv, hvu, hfv⟩ := R_pred (R_pos hq).1 hlt hj
        have hvq : q < v := by
          by_contra! hh
          rcases lt_or_eq_of_le hh with hh | rfl
          · have := R_strict hv hq hh (hfv.trans hu.2.2)
            omega
          · exact (lt_irrefl _ (hfv.trans hu.2.2))
        exact (hmin v hv hvq).trans hvu.le
  rw [he]
  exact ⟨ht, hqt, hmin, i, hdx, hdy, hdet⟩

private lemma row_rank {U : Set ℕ} {m : ℕ}
    (hU : ∀ q, q ∈ U ↔ ∃ n : ℤ, n ≤ m ∧ R n q) (k : ℕ) :
    R ((m:ℤ) + 1) (row U k) := by
  induction k with
  | zero => exact (first_rank hU).1
  | succ k ih => exact (next_rank hU ih).1

private lemma row_range {U : Set ℕ} {m : ℕ}
    (hU : ∀ q, q ∈ U ↔ ∃ n : ℤ, n ≤ m ∧ R n q) (q : ℕ) :
    q ∈ Set.range (row U) ↔ R ((m:ℤ) + 1) q := by
  constructor
  · rintro ⟨k, rfl⟩
    exact row_rank hU k
  · intro hq
    have hbound (k : ℕ) : k ≤ row U k := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have h : row U k < row U (k + 1) := (next_rank hU (row_rank hU k)).2.1
        omega
    have hex : ∃ k, q ≤ row U k := ⟨q, hbound q⟩
    let k := Nat.find hex
    have hk : q ≤ row U k := Nat.find_spec hex
    refine ⟨k, le_antisymm ?_ hk⟩
    cases he : k with
    | zero => simpa [he, row] using (first_rank hU).2 q hq
    | succ j =>
      have hj : row U j < q := by
        exact lt_of_not_ge (Nat.find_min hex (show j < Nat.find hex by change j < k; omega))
      exact (next_rank hU (row_rank hU j)).2.2.1 q hq hj

private lemma used_rank (m : ℕ) (q : ℕ) :
    q ∈ used m ↔ ∃ n : ℤ, n ≤ m ∧ R n q := by
  induction m generalizing q with
  | zero =>
    simp only [used, Set.mem_empty_iff_false, Nat.cast_zero, false_iff]
    rintro ⟨n, hn, hq⟩
    have := (R_pos hq).1
    omega
  | succ m ih =>
    rw [used, Set.mem_union, row_range ih]
    push_cast
    constructor
    · rintro (hu | hq)
      · obtain ⟨n, hn, hq⟩ := (ih q).mp hu
        exact ⟨n, by omega, hq⟩
      · exact ⟨_, le_rfl, hq⟩
    · rintro ⟨n, hn, hq⟩
      by_cases h : n ≤ (m:ℤ)
      · exact Or.inl ((ih q).mpr ⟨n, h, hq⟩)
      · exact Or.inr ((show n = (m:ℤ) + 1 by omega) ▸ hq)

private lemma D_step (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∃ i, (D n (k + 1):ℤ)-(D n k:ℤ) = X (i + 1)-X i ∧
      N n (k + 1)-N n k = Y (i + 1)-Y i ∧
      (D n k:ℤ) * N n (k + 1)-N n k * (D n (k + 1):ℤ) = (n:ℤ) := by
  have hm : ((n-1:ℕ):ℤ) + 1 = (n:ℤ) := by omega
  have hj : k + 1-1 = (k-1) + 1 := by omega
  unfold N D
  rw [hj, row]
  rw [← hm]
  exact (next_rank (used_rank (n-1)) (row_rank (used_rank (n-1)) (k-1))).2.2.2

private lemma X_diff (i : ℕ) : X (i + 1)-X i = Nat.fib (2 * i + 2) := by
  unfold X
  rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, Nat.fib_add_two]
  push_cast
  ring

private lemma Y_diff (i : ℕ) : Y (i + 1)-Y i = Nat.fib (2 * i + 2 + 1) := by
  unfold Y
  rw [show 2 * (i + 1) + 2 = (2 * i + 2) + 2 by omega, Nat.fib_add_two]
  push_cast
  ring

end OMA.S_oeis_a143514

open OMA.S_oeis_a143514 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143514.main := by
  constructor
  · intro n k hn hk
    obtain ⟨i, hx, hy, _⟩ := D_step n k hn hk
    refine ⟨2 * i + 2, by omega, ?_⟩
    rw [hx, hy, X_diff, Y_diff]
    push_cast
    rfl
  · intro n k hn hk
    obtain ⟨_, _, _, h⟩ := D_step n k hn hk
    exact h

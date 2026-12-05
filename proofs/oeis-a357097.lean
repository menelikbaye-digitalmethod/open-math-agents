import OMAStatements.S_oeis_a357097

-- Problem: oeis-a357097 (statement written in this run, statements/oeis-a357097.lean)
-- Credit: @julianibarz

open OMA.S_oeis_a357097 Function

namespace OMA.A357097

noncomputable section

abbrev φ : ℝ := Real.goldenRatio
abbrev q : ℝ := φ - 1

lemma q_pos : 0 < q := by linarith [Real.one_lt_goldenRatio]
lemma q_lt_one : q < 1 := by linarith [Real.goldenRatio_lt_two]
lemma q_phi : q * φ = 1 := by
  dsimp [q]
  nlinarith [Real.goldenRatio_sq]
lemma q_sq : q ^ 2 = 1 - q := by
  dsimp [q]
  nlinarith [Real.goldenRatio_sq]
lemma q_sq_lt : q ^ 2 < q := by nlinarith [mul_pos q_pos (sub_pos.mpr q_lt_one)]

/-- Evaluate the pair at the conjugate of q. The Fibonacci step scales this
coordinate by -q, and the pair product multiplies it. -/
def err (p : ℤ × ℤ) : ℝ := (p.1 : ℝ) - φ * p.2

/-- This interval has width one, so its pairs are determined by their second coordinate. -/
def core (p : ℤ × ℤ) : Prop := -(q ^ 2) < err p ∧ err p < q

def back (p : ℤ × ℤ) : ℤ × ℤ := (p.2, p.1 - p.2)

lemma back_step (p : ℤ × ℤ) : back (step p) = p := by
  rcases p with ⟨a,b⟩
  simp [back, step]

lemma step_back (p : ℤ × ℤ) : step (back p) = p := by
  rcases p with ⟨a,b⟩
  simp [back, step]

lemma step_injective : Injective step := fun p r h => by
  simpa only [back_step] using congrArg back h

lemma err_step (p : ℤ × ℤ) : err (step p) = -q * err p := by
  simp only [err, step, Int.cast_add]
  dsimp [q]
  linear_combination -(p.2 : ℝ) * Real.goldenRatio_sq

lemma err_back (p : ℤ × ℤ) : err (back p) = -φ * err p := by
  rw [← step_back p, err_step]
  rw [step_back]
  calc
    err (back p) = (φ * q) * err (back p) := by rw [mul_comm φ q, q_phi, one_mul]
    _ = -φ * (-q * err (back p)) := by ring

lemma phi_mul_ne (b a : ℤ) (hb : 0 ≤ b) : φ * ((b : ℝ) + 1) ≠ a := by
  have hb' : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  intro h
  apply Real.goldenRatio_irrational.ne_rational a (b+1)
  apply (eq_div_iff ?_).mpr
  · simpa using h
  · simpa using hb'.ne'

lemma base_bounds (r : ℕ) : q < err (basePair r) ∧ err (basePair r) < φ := by
  have h₁ := Int.floor_le (((r : ℝ) + 1) * φ)
  have h₂ := Int.lt_floor_add_one (((r : ℝ) + 1) * φ)
  have h₃ : (((r : ℝ) + 1) * φ) ≠ (⌊((r : ℝ) + 1) * φ⌋ : ℤ) := by
    simpa [mul_comm] using
      phi_mul_ne (r : ℤ) ⌊((r : ℝ) + 1) * φ⌋ (by positivity)
  have h₄ := lt_of_le_of_ne h₁ (Ne.symm h₃)
  simp only [err, basePair, Int.cast_natCast]
  dsimp [q]
  constructor <;> linarith

lemma base_of_bounds (p : ℤ × ℤ) (hb : 0 ≤ p.2)
    (hlo : q ≤ err p) (hhi : err p < φ) : p = basePair p.2.toNat := by
  have hne : q ≠ err p := by
    intro h
    apply phi_mul_ne p.2 (p.1 + 1) hb
    push_cast
    dsimp [err, q] at h
    linarith
  have hlt := lt_of_le_of_ne hlo hne
  have hcast : (p.2.toNat : ℤ) = p.2 := Int.toNat_of_nonneg hb
  have hreal : (p.2.toNat : ℝ) = (p.2 : ℝ) := by exact_mod_cast hcast
  apply Prod.ext
  · change p.1 = ⌊((p.2.toNat : ℝ) + 1) * φ⌋
    rw [hreal]
    symm
    apply Int.floor_eq_iff.mpr
    dsimp [err, q] at *
    constructor <;> linarith
  · exact hcast.symm

lemma core_step (p : ℤ × ℤ) (h : core p) : core (step p) := by
  rw [core, err_step]
  have h₁ := mul_lt_mul_of_pos_left h.1 q_pos
  have h₂ := mul_lt_mul_of_pos_left h.2 q_pos
  have h₃ := mul_lt_mul_of_pos_left q_sq_lt q_pos
  constructor <;> nlinarith [q_pos, q_lt_one]

lemma base_step_sq (r : ℕ) : core (step (step (basePair r))) := by
  have h := base_bounds r
  have hpos : 0 < err (basePair r) := q_pos.trans h.1
  rw [core, err_step, err_step]
  constructor
  · nlinarith [mul_pos (sq_pos_of_pos q_pos) hpos, sq_pos_of_pos q_pos]
  · have h₁ := mul_lt_mul_of_pos_left h.2 (sq_pos_of_pos q_pos)
    have h₂ : q ^ 2 * φ = q := by linear_combination q * q_phi
    nlinarith

lemma base_core (r k : ℕ) : core ((step^[k+2]) (basePair r)) := by
  induction k with
  | zero => exact base_step_sq r
  | succ k ih =>
    rw [show k + 1 + 2 = (k + 2).succ by omega, iterate_succ_apply']
    exact core_step _ ih

lemma core_unique (p r : ℤ × ℤ) (hp : core p) (hr : core r)
    (he : p.2 = r.2) : p = r := by
  have h₁ := hp.1
  have h₂ := hp.2
  have h₃ := hr.1
  have h₄ := hr.2
  simp only [err, he] at h₁ h₂ h₃ h₄
  have h₅ : (p.1 : ℝ) < (r.1 : ℝ) + 1 := by linarith [q_sq]
  have h₆ : (r.1 : ℝ) < (p.1 : ℝ) + 1 := by linarith [q_sq]
  have hi₁ : p.1 < r.1 + 1 := by exact_mod_cast h₅
  have hi₂ : r.1 < p.1 + 1 := by exact_mod_cast h₆
  exact Prod.ext (by omega) he

lemma base_no_return (r s n : ℕ) (hn : 0 < n) :
    (step^[n]) (basePair r) ≠ basePair s := by
  intro h
  obtain _ | _ | k := n
  · omega
  · have hh := congrArg err h
    change err (step (basePair r)) = err (basePair s) at hh
    rw [err_step] at hh
    have h₁ := q_pos.trans (base_bounds r).1
    have h₂ := q_pos.trans (base_bounds s).1
    nlinarith [mul_pos q_pos h₁]
  · have hh : core (basePair s) := h ▸ base_core r k
    exact (not_lt_of_ge (base_bounds s).1.le) hh.2

lemma base_sameRow_eq {r s : ℕ} (h : sameRow (basePair r) (basePair s)) : r = s := by
  obtain ⟨a,b,hab⟩ := h
  wlog hle : a ≤ b generalizing a b r s
  · exact (this b a hab.symm (by omega)).symm
  have he : basePair r = (step^[b-a]) (basePair s) := by
    apply step_injective.iterate a
    rw [← iterate_add_apply, show a + (b - a) = b by omega]
    exact hab
  by_cases h' : a = b
  · have hh := congrArg Prod.snd he
    simpa [h', basePair] using hh
  · exact (base_no_return s r (b-a) (by omega) he.symm).elim

lemma core_first_gt (a b : ℤ) (hb : 0 < b) (hc : core (a,b)) : b < a := by
  by_contra! h
  have haR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hmul := mul_le_mul_of_nonneg_left hbR q_pos.le
  have hlo : -(q^2) < (a : ℝ) - φ * b := hc.1
  nlinarith [q_sq_lt]

lemma core_first_le (a b : ℤ) (hb : 0 < b) (hc : core (a,b)) : a ≤ 2*b := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hmul := mul_lt_mul_of_pos_right Real.goldenRatio_lt_two hbR
  have hhi : (a : ℝ) - φ * b < q := hc.2
  have ha : (a : ℝ) < 2 * (b : ℝ) + 1 := by linarith [q_lt_one]
  have hh : a < 2*b+1 := by exact_mod_cast ha
  omega

/-- While a backward step stays in the interval, the first coordinate decreases.
When it leaves the interval, the next backward step reaches a row base. -/
lemma reaches_base_aux (n : ℕ) : ∀ p : ℤ × ℤ, p.1.toNat = n → 0 < p.2 → core p →
    ∃ r k : ℕ, (step^[k+2]) (basePair r) = p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro ⟨a,b⟩ hn hb hc
    change 0 < b at hb
    change a.toNat = n at hn
    have hab := core_first_gt a b hb hc
    have hb₂ := core_first_le a b hb hc
    let p : ℤ × ℤ := (a,b)
    have hbacklo : -1 < err (back p) := by
      rw [err_back]
      nlinarith [mul_lt_mul_of_pos_left hc.2 Real.goldenRatio_pos, q_phi]
    have hφsq : φ * q ^ 2 = q := by linear_combination q * q_phi
    have hbackhi : err (back p) < q := by
      rw [err_back]
      nlinarith [mul_lt_mul_of_pos_left hc.1 Real.goldenRatio_pos]
    by_cases hback : -(q^2) < err (back p)
    · have hlt : (back p).1.toNat < n := by
        change b.toNat < n
        omega
      obtain ⟨r,k,hk⟩ := ih _ hlt (back p) rfl (by change 0 < a-b; omega)
        ⟨hback, hbackhi⟩
      refine ⟨r, k+1, ?_⟩
      rw [show k+1+2 = (k+2).succ by omega, iterate_succ_apply', hk, step_back]
    · have hlo : q ≤ err (back (back p)) := by
        rw [err_back]
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_gt hback) Real.goldenRatio_pos.le]
      have hhi : err (back (back p)) < φ := by
        rw [err_back]
        nlinarith [mul_lt_mul_of_pos_left hbacklo Real.goldenRatio_pos]
      have hnonneg : 0 ≤ (back (back p)).2 := by
        change 0 ≤ b - (a-b)
        omega
      have he := base_of_bounds _ hnonneg hlo hhi
      refine ⟨(back (back p)).2.toNat, 0, ?_⟩
      change step (step (basePair (back (back p)).2.toNat)) = p
      rw [← he, step_back, step_back]

lemma reaches_base (p : ℤ × ℤ) (hb : 0 < p.2) (hc : core p) :
    ∃ r k : ℕ, (step^[k+2]) (basePair r) = p :=
  reaches_base_aux _ p rfl hb hc

def powerSum (l : List ℕ) : ℝ := (l.map fun i => (-q)^i).sum

lemma powerSum_concat (l : List ℕ) (i : ℕ) :
    powerSum (l ++ [i]) = powerSum l + (-q)^i := by simp [powerSum]

/-- The spacing between Zeckendorf indices bounds the absolute sum by a geometric series. -/
lemma powerSum_abs (l : List ℕ) (n : ℕ)
    (hl : l.Pairwise (fun a b => b + 2 ≤ a)) (hn : ∀ a ∈ l, n ≤ a) :
    |powerSum l| < q^n * φ := by
  induction l using List.reverseRecOn generalizing n with
  | nil =>
    simp only [powerSum, List.map_nil, List.sum_nil, abs_zero]
    exact mul_pos (pow_pos q_pos _) Real.goldenRatio_pos
  | append_singleton l a ih =>
    rw [List.pairwise_append] at hl
    have hgap : ∀ i ∈ l, a+2 ≤ i := fun i hi => hl.2.2 i hi a (by simp)
    have hpow : |(-q)^a| = q^a := by rw [abs_pow, abs_neg, abs_of_pos q_pos]
    have hrec := ih (a+2) hl.1 hgap
    have hid : q^2 * φ + 1 = φ := by
      have hh : q ^ 2 * φ = q := by linear_combination q * q_phi
      rw [hh]
      dsimp [q]
      ring
    calc
      |powerSum (l ++ [a])| ≤ |powerSum l| + |(-q)^a| := by
        rw [powerSum_concat]
        exact abs_add_le _ _
      _ < q^(a+2) * φ + q^a := by rw [hpow]; gcongr
      _ = q^a * φ := by rw [pow_add]; linear_combination q^a * hid
      _ ≤ q^n * φ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one q_pos.le q_lt_one.le (hn a (by simp)))
          Real.goldenRatio_pos.le

lemma powerSum_window (l : List ℕ) (hl : l.Pairwise (fun a b => b+2 ≤ a))
    (hn : ∀ a ∈ l, 2 ≤ a) : -(q^2) < powerSum l ∧ powerSum l < q := by
  have hp₂ : q^2 * φ = q := by linear_combination q * q_phi
  have hp₃ : q^3 * φ = q^2 := by linear_combination q^2 * q_phi
  have hp₄ : q^4 * φ = q^3 := by linear_combination q^3 * q_phi
  have hupper := powerSum_abs l 2 hl hn
  rw [hp₂, abs_lt] at hupper
  refine ⟨?_, hupper.2⟩
  cases l using List.reverseRecOn with
  | nil =>
    simp only [powerSum, List.map_nil, List.sum_nil]
    exact neg_lt_zero.mpr (sq_pos_of_pos q_pos)
  | append_singleton l a =>
    have ha := hn a (by simp)
    have hgap : ∀ i ∈ l, a+2 ≤ i := fun i hi =>
      (List.pairwise_append.mp hl).2.2 i hi a (by simp)
    by_cases h : a = 2
    · subst a
      have hh := powerSum_abs l 4 (List.pairwise_append.mp hl).1 hgap
      rw [hp₄, abs_lt] at hh
      rw [powerSum_concat, neg_sq]
      have hle : q^3 ≤ q^2 := pow_le_pow_of_le_one q_pos.le q_lt_one.le (by decide)
      linarith [hh.1, sq_nonneg q]
    · have hh := powerSum_abs (l ++ [a]) 3 hl (by
        intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · have := hgap i hi
          omega
        · simp only [List.mem_singleton] at hi
          omega)
      rw [hp₃, abs_lt] at hh
      exact hh.1

def fibPair (n : ℕ) : ℤ × ℤ := (Nat.fib (n+1), Nat.fib n)

def liftList (l : List ℕ) : ℤ × ℤ := (l.map fibPair).sum

/-- Pair each Zeckendorf summand with its next Fibonacci number. -/
def lift (x : ℕ) : ℤ × ℤ := liftList x.zeckendorf

lemma err_liftList (l : List ℕ) : err (liftList l) = powerSum l := by
  induction l with
  | nil => simp [liftList, powerSum, err]
  | cons i l ih =>
    change err (fibPair i + liftList l) = (-q)^i + powerSum l
    rw [← ih]
    have h := Real.fib_succ_sub_goldenRatio_mul_fib i
    rw [← Real.one_sub_goldenConj] at h
    simp only [err, fibPair, Prod.fst_add, Prod.snd_add, Int.cast_add,
      Int.cast_natCast]
    have he : -q = 1 - φ := by dsimp [q]; ring
    rw [he]
    linarith

lemma zeckendorf_bounds (x : ℕ) :
    x.zeckendorf.Pairwise (fun a b => b+2 ≤ a) ∧ ∀ a ∈ x.zeckendorf, 2 ≤ a := by
  have : IsTrans ℕ (fun a b => b+2 ≤ a) := ⟨by intro a b c hab hbc; omega⟩
  have h := Nat.isZeckendorfRep_zeckendorf x
  rw [List.IsZeckendorfRep, List.isChain_iff_pairwise, List.pairwise_append] at h
  exact ⟨h.1, fun a ha => h.2.2 a ha 0 (by simp)⟩

lemma lift_core (x : ℕ) : core (lift x) := by
  rw [core, lift, err_liftList]
  exact powerSum_window _ (zeckendorf_bounds x).1 (zeckendorf_bounds x).2

lemma liftList_snd (l : List ℕ) : (liftList l).2 = ((l.map Nat.fib).sum : ℤ) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (Nat.fib a : ℤ) + (liftList l).2 = ((Nat.fib a + (l.map Nat.fib).sum : ℕ) : ℤ)
    rw [Nat.cast_add, ih]

lemma lift_snd (x : ℕ) : (lift x).2 = x := by
  rw [lift, liftList_snd, Nat.sum_zeckendorf_fib]

lemma mul_step (p r : ℤ × ℤ) :
    multiply (step p) r = step (multiply p r) := by
  apply Prod.ext <;> simp only [multiply, step] <;> ring

lemma mul_comm_pair (p r : ℤ × ℤ) : multiply p r = multiply r p := by
  apply Prod.ext <;> simp only [multiply] <;> ring

lemma mul_add_pair (p r s : ℤ × ℤ) :
    multiply (p + r) s = multiply p s + multiply r s := by
  apply Prod.ext <;> simp only [multiply, Prod.fst_add, Prod.snd_add] <;> ring

lemma fibPair_step (i : ℕ) : fibPair (i+1) = step (fibPair i) := by
  simp only [fibPair, step, Nat.fib_add_two, Nat.cast_add]
  rw [add_comm]

lemma fibPair_mul (i j : ℕ) : multiply (fibPair i) (fibPair j) = fibPair (i+j) := by
  induction i with
  | zero =>
    apply Prod.ext <;> simp [multiply, fibPair]
  | succ i ih =>
    rw [fibPair_step, mul_step, ih, show i.succ+j = (i+j)+1 by omega, fibPair_step]

lemma mul_fibPair_snd (i : ℕ) (l : List ℕ) :
    (multiply (fibPair i) (liftList l)).2 = ((l.map (fun j => Nat.fib (i+j))).sum : ℤ) := by
  induction l with
  | nil => simp [liftList, multiply]
  | cons j l ih =>
    change (multiply (fibPair i) (fibPair j + liftList l)).2 =
      ((Nat.fib (i+j) + (l.map (fun j => Nat.fib (i+j))).sum : ℕ) : ℤ)
    rw [mul_comm_pair (fibPair i), mul_add_pair, Prod.snd_add,
      mul_comm_pair (fibPair j), fibPair_mul, mul_comm_pair (liftList l), ih, Nat.cast_add]
    rfl

lemma mul_liftList_snd (l m : List ℕ) :
    (multiply (liftList l) (liftList m)).2 =
      ((l.map (fun i => (m.map (fun j => Nat.fib (i+j))).sum)).sum : ℤ) := by
  induction l with
  | nil => simp [liftList, multiply]
  | cons i l ih =>
    change (multiply (fibPair i + liftList l) (liftList m)).2 =
      (((m.map (fun j => Nat.fib (i+j))).sum +
        (l.map (fun i => (m.map (fun j => Nat.fib (i+j))).sum)).sum : ℕ) : ℤ)
    rw [mul_add_pair, Prod.snd_add, mul_fibPair_snd, ih, Nat.cast_add]

lemma mul_lift_snd (x y : ℕ) : (multiply (lift x) (lift y)).2 = circle x y :=
  mul_liftList_snd _ _

lemma err_mul (p r : ℤ × ℤ) : err (multiply p r) = err p * err r := by
  simp only [err, multiply, Int.cast_sub, Int.cast_add, Int.cast_mul]
  linear_combination -(p.2 : ℝ) * (r.2 : ℝ) * Real.goldenRatio_sq

lemma core_mul (p r : ℤ × ℤ) (hp : core p) (hr : core r) : core (multiply p r) := by
  have hp' : |err p| < q := abs_lt.mpr ⟨(neg_lt_neg q_sq_lt).trans hp.1, hp.2⟩
  have hr' : |err r| < q := abs_lt.mpr ⟨(neg_lt_neg q_sq_lt).trans hr.1, hr.2⟩
  have hmul : |err p| * |err r| < q^2 := by
    rw [pow_two]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hp' hr'.le (abs_nonneg _) q_pos
  rw [core, err_mul]
  rw [← abs_mul, abs_lt] at hmul
  exact ⟨hmul.1, hmul.2.trans q_sq_lt⟩

lemma sameRow_shift (p r : ℤ × ℤ) (n : ℕ) :
    sameRow ((step^[n]) p) r ↔ sameRow p r := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a+n,b,by simpa only [iterate_add_apply] using h⟩
  · rintro ⟨a,b,h⟩
    refine ⟨a,n+b,?_⟩
    calc
      (step^[a]) ((step^[n]) p) = (step^[a+n]) p := (iterate_add_apply step a n p).symm
      _ = (step^[n+a]) p := by rw [Nat.add_comm a n]
      _ = (step^[n+b]) r := by simp only [iterate_add_apply, h]

lemma mul_iterate (p r : ℤ × ℤ) (n : ℕ) :
    multiply ((step^[n]) p) r = (step^[n]) (multiply p r) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', mul_step, ih, iterate_succ_apply']

lemma mul_iterates (p r : ℤ × ℤ) (m n : ℕ) :
    multiply ((step^[m]) p) ((step^[n]) r) = (step^[m+n]) (multiply p r) := by
  rw [mul_iterate, mul_comm_pair p, mul_iterate, mul_comm_pair r p, iterate_add_apply]

lemma inRow_lift (x r : ℕ) :
    inRow x r ↔ ∃ k : ℕ, (step^[k+2]) (basePair r) = lift x := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k, core_unique _ _ (base_core r k) (lift_core x) ?_⟩
    exact h.trans (lift_snd x).symm
  · rintro ⟨k,h⟩
    exact ⟨k, (congrArg Prod.snd h).trans (lift_snd x)⟩

lemma lift_reaches (x : ℕ) (hx : 0 < x) :
    ∃ r k : ℕ, (step^[k+2]) (basePair r) = lift x :=
  reaches_base _ (by rw [lift_snd]; exact_mod_cast hx) (lift_core x)

lemma inRow_sameRow (x r : ℕ) (hx : 0 < x) :
    inRow x r ↔ sameRow (lift x) (basePair r) := by
  rw [inRow_lift]
  constructor
  · rintro ⟨k,h⟩
    exact ⟨0,k+2,h.symm⟩
  · intro h
    obtain ⟨s,k,hk⟩ := lift_reaches x hx
    rw [← hk, sameRow_shift] at h
    rw [← base_sameRow_eq h]
    exact ⟨k,hk⟩

lemma lift_mul (x y : ℕ) : lift (circle x y) = multiply (lift x) (lift y) :=
  core_unique _ _ (lift_core _) (core_mul _ _ (lift_core x) (lift_core y))
    ((lift_snd _).trans (mul_lift_snd x y).symm)

lemma circle_pos (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : 0 < circle x y := by
  have hsecond (z : ℕ) (hz : 0 < z) : 0 < (lift z).2 := by
    rw [lift_snd]
    exact_mod_cast hz
  have hfirst (z : ℕ) (hz : 0 < z) : 0 < (lift z).1 :=
    (hsecond z hz).trans (core_first_gt _ _ (hsecond z hz) (lift_core z))
  have hp : 0 < (multiply (lift x) (lift y)).1 := by
    change 0 < (lift x).1 * (lift y).1 + (lift x).2 * (lift y).2
    exact add_pos (mul_pos (hfirst x hx) (hfirst y hy)) (mul_pos (hsecond x hx) (hsecond y hy))
  by_contra! h
  have hz : circle x y = 0 := by omega
  have he := congrArg Prod.fst (lift_mul x y)
  have hzero : (lift 0).1 = 0 := by simp [lift, liftList]
  rw [hz, hzero] at he
  exact (ne_of_gt hp) he.symm

end
end OMA.A357097

open OMA.A357097

theorem OMA.solution : type_of% @OMA.S_oeis_a357097.main := by
  constructor
  · intro x hx
    obtain ⟨r,k,hk⟩ := lift_reaches x hx
    refine ⟨r, (inRow_lift x r).2 ⟨k,hk⟩, ?_⟩
    intro s hs
    have hh := (inRow_sameRow x s hx).1 hs
    rw [← hk, sameRow_shift] at hh
    exact (base_sameRow_eq hh).symm
  · intro x y hx hy r s hr hs
    obtain ⟨i,hi⟩ := (inRow_lift x r).1 hr
    obtain ⟨j,hj⟩ := (inRow_lift y s).1 hs
    have hpos := circle_pos x y hx hy
    refine ⟨hpos, fun t => ?_⟩
    rw [inRow_sameRow _ _ hpos, lift_mul, ← hi, ← hj, mul_iterates, sameRow_shift]

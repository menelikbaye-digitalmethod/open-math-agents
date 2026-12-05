import OMAStatements.S_oeis_a143515

-- Problem: oeis-a143515
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a143515.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A143515

noncomputable def num (q : ℕ) : ℕ := ⌊(q : ℝ) * Real.goldenRatio⌋₊ + 1

noncomputable def err (x : ℕ × ℕ) : ℝ := x.2 - (x.1 : ℝ) * Real.goldenRatio

noncomputable def beta : ℝ := 2 - Real.goldenRatio

theorem beta_pos : 0 < beta := sub_pos.mpr Real.goldenRatio_lt_two

theorem twice_phi : 3 < 2 * Real.goldenRatio := by
  unfold Real.goldenRatio
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]

theorem num_valid (q : ℕ) : err (q,num q) ≤ 1 := by
  have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg q) Real.goldenRatio_pos.le)
  simp only [err, num, Nat.cast_add, Nat.cast_one]
  linarith

theorem num_err_pos (q : ℕ) : 0 < err (q,num q) := by
  have h := Nat.lt_floor_add_one ((q : ℝ)*Real.goldenRatio)
  simp only [err, num, Nat.cast_add, Nat.cast_one]
  linarith

theorem fract_num (q : ℕ) : Int.fract ((q : ℝ)*Real.goldenRatio) = 1 - err (q,num q) := by
  have h := natCast_floor_eq_intCast_floor (mul_nonneg (Nat.cast_nonneg q) Real.goldenRatio_pos.le)
  simp only [Int.fract, err, num, Nat.cast_add, Nat.cast_one]
  linarith

def trans (x : ℕ × ℕ) : ℕ × ℕ := (x.1+x.2, x.1+2*x.2)

def lift : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, x => x
  | j+1, x => trans (lift j x)

theorem lift_trans (j : ℕ) (x : ℕ × ℕ) : lift j (trans x) = trans (lift j x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg trans ih

theorem err_trans (x : ℕ × ℕ) : err (trans x) = beta * err x := by
  simp only [err, trans, beta, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination (x.1 : ℝ) * (-Real.goldenRatio_sq)

theorem err_lift (j : ℕ) (x : ℕ × ℕ) : err (lift j x) = beta^j * err x := by
  induction j with
  | zero => simp [lift]
  | succ j ih => rw [lift, err_trans, ih, pow_succ]; ring

def basePt (n t : ℕ) : ℕ × ℕ := (n+2*t, 2*n+3*t)

def pt (n l : ℕ) : ℕ × ℕ := lift (l/n) (basePt n (l%n))

theorem at_index {n : ℕ} (hn : 0 < n) (j : ℕ) {t : ℕ} (ht : t < n) :
    pt n (t+n*j) = lift j (basePt n t) := by
  simp [pt, Nat.add_mul_div_left, hn, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]

theorem aligned {n : ℕ} (hn : 0 < n) (l : ℕ) :
    pt n (l+1) = lift (l/n) (basePt n (l%n+1)) := by
  let t := l%n
  let j := l/n
  have ht : t < n := Nat.mod_lt _ hn
  have hj : t+n*j = l := Nat.mod_add_div l n
  change pt n (l+1) = lift j (basePt n (t+1))
  by_cases h : t+1 < n
  · rw [← at_index hn j h]
    congr 1
    omega
  · have he : t+1 = n := by omega
    have idx : l+1 = 0+n*(j+1) := by rw [Nat.mul_succ]; omega
    rw [idx, at_index hn (j+1) (t := 0) hn, lift, ← lift_trans, he]
    congr 1
    apply Prod.ext <;> simp [trans,basePt]
    omega

theorem lift_qpos {x : ℕ × ℕ} (h : 0 < x.1) (j : ℕ) : 0 < (lift j x).1 := by
  induction j with
  | zero => exact h
  | succ j ih => change 0 < (lift j x).1 + (lift j x).2; omega

theorem qpos {n : ℕ} (hn : 0 < n) (l : ℕ) : 0 < (pt n l).1 :=
  lift_qpos (x := basePt n _) (by simp [basePt]; omega) _

theorem lift_sum (j : ℕ) (x y : ℕ × ℕ) :
    lift j (x.1+y.1,x.2+y.2) =
      ((lift j x).1+(lift j y).1,(lift j x).2+(lift j y).2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [lift, ih, trans, Prod.mk.injEq]
    constructor <;> omega

theorem step_pt {n : ℕ} (hn : 0 < n) (l : ℕ) :
    pt n (l+1) = ((pt n l).1+(lift (l/n) (2,3)).1,
      (pt n l).2+(lift (l/n) (2,3)).2) := by
  rw [aligned hn, pt, ← lift_sum (l/n) (basePt n (l%n)) (2,3)]
  congr 1

theorem qmono {n : ℕ} (hn : 0 < n) : StrictMono (fun l => (pt n l).1) := by
  apply strictMono_nat_of_lt_succ
  intro l
  rw [step_pt hn l]
  exact Nat.lt_add_of_pos_right (lift_qpos (x := (2,3)) (by decide) _)

theorem emono {n : ℕ} (hn : 0 < n) : StrictAnti (fun l => err (pt n l)) := by
  apply strictAnti_nat_of_succ_lt
  intro l
  rw [aligned hn, pt, err_lift, err_lift]
  apply mul_lt_mul_of_pos_left _ (pow_pos beta_pos _)
  simp only [basePt, err, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  linarith only [twice_phi]

theorem err_base (a b : ℕ) : err (basePt (a+b) b) = a*beta + b*beta^2 := by
  simp only [err, basePt, beta, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination -(b : ℝ) * Real.goldenRatio_sq

theorem epos {n : ℕ} (hn : 0 < n) (l : ℕ) : 0 < err (pt n l) := by
  let b := l%n
  have hb : b < n := Nat.mod_lt _ hn
  have ha : 0 < n-b := by omega
  change 0 < err (lift (l/n) (basePt n b))
  rw [err_lift]
  apply mul_pos (pow_pos beta_pos _)
  rw [show err (basePt n b) = ((n-b : ℕ) : ℝ)*beta + b*beta^2 by
    simpa only [Nat.sub_add_cancel hb.le] using err_base (n-b) b]
  exact add_pos_of_pos_of_nonneg (mul_pos (by exact_mod_cast ha) beta_pos)
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem point_num {n l : ℕ} (hn : 0 < n) (h : err (pt n l) ≤ 1) :
    num (pt n l).1 = (pt n l).2 := by
  generalize hx : pt n l = x at *
  have hp := epos hn l
  rw [hx] at hp
  obtain ⟨q,p⟩ := x
  cases p with
  | zero =>
    simp only [err, Nat.cast_zero, zero_sub] at hp
    linarith [mul_nonneg (Nat.cast_nonneg q) Real.goldenRatio_pos.le]
  | succ p =>
    simp only [err, Nat.cast_succ] at h hp
    unfold num
    congr 1
    apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg q) Real.goldenRatio_pos.le)).2
    constructor <;> linarith

theorem eventual {n : ℕ} (hn : 0 < n) : ∃ l, err (pt n l) ≤ 1 := by
  have hb : beta ≤ 1/2 := by unfold beta; linarith [twice_phi]
  have bound (i : ℕ) : ((i : ℝ)+1)*beta^i ≤ 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ, pow_succ]
      have h : ((i:ℝ)+1+1)*beta ≤ (i:ℝ)+1 := by
        nlinarith [mul_nonneg (Nat.cast_nonneg i) (sub_nonneg.mpr hb)]
      nlinarith only [ih, mul_nonneg (pow_nonneg beta_pos.le i) (sub_nonneg.mpr h)]
  refine ⟨0+n*n, ?_⟩
  rw [at_index hn n (t:=0) hn, err_lift]
  have e : err (basePt n 0) = (n : ℝ)*beta := by simp [err,basePt,beta]; ring
  rw [e]
  have h : (n:ℝ)*beta ≤ (n:ℝ)+1 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hb)]
  nlinarith only [bound n, mul_nonneg (pow_nonneg beta_pos.le n) (sub_nonneg.mpr h)]

theorem lift_order {x y : ℕ × ℕ} (hq : x.1 ≤ y.1) (hp : x.2 ≤ y.2) (j : ℕ) :
    (lift j x).1 ≤ (lift j y).1 ∧ (lift j x).2 ≤ (lift j y).2 := by
  induction j with
  | zero => exact ⟨hq,hp⟩
  | succ j ih =>
    obtain ⟨h₁,h₂⟩ := ih
    simp only [lift,trans]
    constructor <;> omega

theorem shrink {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) (l : ℕ) :
    ∃ k, (pt n k).1 ≤ (pt m l).1 ∧ err (pt n k) ≤ err (pt m l) := by
  let b := l%m
  let c := min b (n-1)
  have hb : b < m := Nat.mod_lt l (by omega)
  have hc : c < n := by dsimp [c]; omega
  have hcb : c ≤ b := min_le_left _ _
  have ha : n-c ≤ m-b := by dsimp [c]; omega
  refine ⟨c+n*(l/m), ?_⟩
  rw [at_index hn _ hc]
  change (lift (l/m) (basePt n c)).1 ≤ (lift (l/m) (basePt m b)).1 ∧ _
  constructor
  · apply (lift_order (x := basePt n c) (y := basePt m b) ?_ ?_ _).1 <;>
      simp only [basePt] <;> omega
  · change err (lift (l/m) (basePt n c)) ≤ err (lift (l/m) (basePt m b))
    rw [err_lift, err_lift]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg beta_pos.le _)
    have e (r s : ℕ) (hs : s ≤ r) :
        err (basePt r s) = ((r-s : ℕ) : ℝ)*beta + s*beta^2 := by
      simpa only [Nat.sub_add_cancel hs] using err_base (r-s) s
    rw [e n c hc.le, e m b hb.le]
    exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) beta_pos.le)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcb) (sq_nonneg _))

def area (x y : ℕ × ℕ) : ℤ := (x.2 : ℤ)*y.1 - (x.1 : ℤ)*y.2

theorem area_lift (j : ℕ) (x y : ℕ × ℕ) : area (lift j x) (lift j y) = area x y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    calc
      _ = area (lift j x) (lift j y) := by
        simp only [area, lift, trans, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        ring
      _ = _ := ih

theorem diff_fib (j : ℕ) :
    lift j (2,3) = (Nat.fib (2*j+3), Nat.fib (2*j+3+1)) := by
  induction j with
  | zero => norm_num [lift]
  | succ j ih =>
    let m := 2*j+3
    have h : 2*(j+1)+3 = m+2 := by dsimp [m]; omega
    rw [lift, ih, h]
    change (Nat.fib m + Nat.fib (m+1), Nat.fib m + 2*Nat.fib (m+1)) =
      (Nat.fib (m+2), Nat.fib ((m+2)+1))
    have e : Nat.fib (m+2) = Nat.fib m + Nat.fib (m+1) := Nat.fib_add_two
    have f : Nat.fib ((m+2)+1) = Nat.fib (m+1) + Nat.fib (m+2) := Nat.fib_add_two
    apply Prod.ext <;> dsimp only <;> omega

theorem consecutive {n : ℕ} (hn : 0 < n) (l : ℕ) :
    ∃ m, 1 ≤ m ∧ (pt n (l+1)).1 = (pt n l).1 + Nat.fib m ∧
      (pt n (l+1)).2 = (pt n l).2 + Nat.fib (m+1) ∧
      ((pt n l).2 : ℤ) * (pt n (l+1)).1 - ((pt n l).1 : ℤ) * (pt n (l+1)).2 = n := by
  refine ⟨2*(l/n)+3, by omega, ?_, ?_, ?_⟩
  · rw [step_pt hn, diff_fib]
  · rw [step_pt hn, diff_fib]
  · change area (pt n l) (pt n (l+1)) = _
    rw [aligned hn, pt, area_lift]
    simp only [area, basePt, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring

private theorem cone_rep (q : ℕ) : ∀ p : ℕ, 0 < q → 0 < err (q,p) → p ≤ 2*q →
    ∃ n t j : ℕ, t < n ∧ lift j (basePt n t) = (q,p) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hq he hu
    by_cases hs : 5*q < 3*p
    · refine ⟨2*p-3*q, 2*q-p, 0, by omega, ?_⟩
      apply Prod.ext <;> dsimp [lift, basePt] <;> omega
    · have hqp : q < p := by
        have hphi : (1 : ℝ) < Real.goldenRatio := by linarith [twice_phi]
        have hpq := mul_lt_mul_of_pos_left hphi (show 0 < (q : ℝ) by exact_mod_cast hq)
        change 0 < (p : ℝ) - (q : ℝ) * Real.goldenRatio at he
        have hreal : (q : ℝ) < (p : ℝ) := by linarith
        exact_mod_cast hreal
      have inv : trans (2*q-p,p-q) = (q,p) := by
        apply Prod.ext <;> dsimp [trans] <;> omega
      have hev : 0 < err (2*q-p,p-q) := by
        have hpos : 0 < beta * err (2*q-p,p-q) := by rw [← err_trans, inv]; exact he
        by_contra! hh
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos beta_pos.le hh)) hpos
      obtain ⟨n,t,j,ht,hy⟩ := ih (2*q-p) (by omega) (p-q) (by omega) hev (by omega)
      refine ⟨n,t,j+1,ht,?_⟩
      change trans (lift j (basePt n t)) = (q,p)
      rw [hy, inv]

theorem cover {q : ℕ} (hq : 0 < q) : ∃ n l, 0 < n ∧ pt n l = (q,num q) := by
  have hw := num_valid q
  change (num q : ℝ) - (q : ℝ) * Real.goldenRatio ≤ 1 at hw
  have hm := mul_lt_mul_of_pos_left Real.goldenRatio_lt_two (show 0 < (q : ℝ) by exact_mod_cast hq)
  have hu : (num q : ℝ) < ((2*q+1 : ℕ) : ℝ) := by push_cast; linarith
  have hnat : num q < 2*q+1 := by exact_mod_cast hu
  obtain ⟨n,t,j,ht,h⟩ := cone_rep q (num q) hq (num_err_pos q) (by omega)
  have hn : 0 < n := by omega
  exact ⟨n,t+n*j,hn,(at_index hn j ht).trans h⟩

private theorem cone_bound (j n t : ℕ) :
    (lift j (basePt n t)).2 ≤ 2*(lift j (basePt n t)).1 := by
  cases j with
  | zero => change 2*n+3*t ≤ 2*(n+2*t); omega
  | succ j =>
    change (lift j (basePt n t)).1 + 2*(lift j (basePt n t)).2 ≤
      2*((lift j (basePt n t)).1 + (lift j (basePt n t)).2)
    omega

private theorem base_separated {n t : ℕ} (ht : t < n) {x : ℕ × ℕ} (hx : x.2 ≤ 2*x.1) :
    basePt n t ≠ trans x := by
  intro e
  have hq := congrArg Prod.fst e
  have hp := congrArg Prod.snd e
  change n+2*t = x.1+x.2 at hq
  change 2*n+3*t = x.1+2*x.2 at hp
  omega

private theorem trans_injective : Function.Injective trans := by
  intro x y e
  have hq := congrArg Prod.fst e
  have hp := congrArg Prod.snd e
  change x.1+x.2 = y.1+y.2 at hq
  change x.1+2*x.2 = y.1+2*y.2 at hp
  exact Prod.ext (by omega) (by omega)

private theorem cone_unique {n t m s : ℕ} (ht : t < n) (hs : s < m) (j k : ℕ)
    (e : lift j (basePt n t) = lift k (basePt m s)) : n = m := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero =>
      have hq := congrArg Prod.fst e
      have hp := congrArg Prod.snd e
      change n+2*t = m+2*s at hq
      change 2*n+3*t = 2*m+3*s at hp
      omega
    | succ k => exact False.elim (base_separated ht (cone_bound k m s) e)
  | succ j ih =>
    cases k with
    | zero => exact False.elim (base_separated hs (cone_bound j n t) e.symm)
    | succ k => exact ih k (trans_injective e)

theorem unique_layer {n m l k : ℕ} (hn : 0 < n) (hm : 0 < m) (h : pt n l = pt m k) :
    n = m := cone_unique (Nat.mod_lt l hn) (Nat.mod_lt k hm) (l/n) (k/m) h

private noncomputable def headIndex {n : ℕ} (hn : 0 < n) : ℕ := by
  classical
  exact Nat.find (eventual hn)

private theorem head_le {n i : ℕ} (hn : 0 < n) (hi : err (pt n i) ≤ 1) :
    headIndex hn ≤ i := by
  classical
  exact Nat.find_min' (eventual hn) hi

private theorem tail_valid {n : ℕ} (hn : 0 < n) (k : ℕ) :
    err (pt n (headIndex hn + k)) ≤ 1 := by
  classical
  have h : err (pt n (headIndex hn)) ≤ 1 := Nat.find_spec (eventual hn)
  exact ((emono hn).antitone (Nat.le_add_right _ _)).trans h

private theorem tail_fract {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Int.fract (((pt n (headIndex hn + k)).1 : ℝ) * Real.goldenRatio) =
      1 - err (pt n (headIndex hn + k)) := by
  rw [fract_num, point_num hn (tail_valid hn k)]

private def Fresh (D : ℕ → ℕ → ℕ) (n q : ℕ) : Prop :=
  ∀ m, 1 ≤ m → m < n → ∀ j, 1 ≤ j → D m j ≠ q

private def Row (D : ℕ → ℕ → ℕ) {n : ℕ} (hn : 0 < n) : Prop :=
  ∀ k, D n (k + 1) = (pt n (headIndex hn + k)).1

private theorem fresh_layer {D : ℕ → ℕ → ℕ} {n i : ℕ} (hn : 0 < n)
    (prev : ∀ m, m < n → ∀ hm : 0 < m, Row D hm)
    (hv : err (pt n i) ≤ 1) : Fresh D n (pt n i).1 := by
  intro m hm hmn j hj he
  let k := j - 1
  have hjk : j = k + 1 := by dsimp [k]; omega
  rw [hjk, prev m hmn hm k] at he
  have hp : (pt m (headIndex hm + k)).2 = (pt n i).2 :=
    (point_num hm (tail_valid hm k)).symm.trans ((congrArg num he).trans (point_num hn hv))
  exact (Nat.ne_of_lt hmn) (unique_layer hm hn (Prod.ext he hp))

private theorem reduce_fresh {D : ℕ → ℕ → ℕ} {n q : ℕ} (hn : 0 < n)
    (prev : ∀ m, m < n → ∀ hm : 0 < m, Row D hm)
    (hq : 0 < q) (hf : Fresh D n q) :
    ∃ i, headIndex hn ≤ i ∧ (pt n i).1 ≤ q ∧ err (pt n i) ≤ err (q, num q) := by
  obtain ⟨m, l, hm, hp⟩ := cover hq
  have hmvalid : err (pt m l) ≤ 1 := by rw [hp]; exact num_valid q
  have hnm : n ≤ m := by
    by_contra! hmn
    have hl := head_le hm hmvalid
    let k := l - headIndex hm
    have hkl : headIndex hm + k = l := by dsimp [k]; omega
    apply hf m hm hmn (k+1) (by omega)
    rw [prev m hmn hm k, hkl, hp]
  obtain ⟨i, hiq, hie⟩ := shrink hn hnm l
  rw [hp] at hiq hie
  exact ⟨i, head_le hn (hie.trans (num_valid q)), hiq, hie⟩

private theorem minimum_nat {s : Set ℕ} {a : ℕ}
    (ha : a ∈ s) (hb : ∀ q ∈ s, a ≤ q) : sInf s = a :=
  le_antisymm (Nat.sInf_le ha) (le_csInf ⟨a, ha⟩ hb)

private theorem enumerate_rows (D : ℕ → ℕ → ℕ)
    (hfirst : ∀ n, 1 ≤ n → D n 1 = sInf {q : ℕ | 0 < q ∧ Fresh D n q})
    (hnext : ∀ n k, 1 ≤ n → 1 ≤ k → D n (k+1) = sInf {q : ℕ | 0 < q ∧
      Fresh D n q ∧ Int.fract ((q : ℝ) * Real.goldenRatio) >
        Int.fract ((D n k : ℝ) * Real.goldenRatio)}) :
    ∀ n, ∀ hn : 0 < n, Row D hn := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n prev =>
    intro hn k
    induction k with
    | zero =>
      change D n 1 = (pt n (headIndex hn)).1
      rw [hfirst n hn]
      apply minimum_nat
      · exact ⟨qpos hn _, fresh_layer hn prev (tail_valid hn 0)⟩
      · rintro q ⟨hq, hf⟩
        obtain ⟨i, hi, hq', _⟩ := reduce_fresh hn prev hq hf
        exact ((qmono hn).monotone hi).trans hq'
    | succ k ih =>
      rw [hnext n (k+1) hn (by omega), ih]
      apply minimum_nat
      · refine ⟨qpos hn _, fresh_layer hn prev (tail_valid hn (k+1)), ?_⟩
        rw [tail_fract hn (k+1), tail_fract hn k]
        have hlt := emono hn (show headIndex hn + k < headIndex hn + (k+1) by omega)
        linarith
      · rintro q ⟨hq, hf, hfrac⟩
        obtain ⟨i, _, hiq, hie⟩ := reduce_fresh hn prev hq hf
        rw [fract_num q, tail_fract hn k] at hfrac
        have hlt : headIndex hn + k < i := by
          by_contra! hle
          have hrev := (emono hn).antitone hle
          linarith
        exact ((qmono hn).monotone (show headIndex hn + (k+1) ≤ i by omega)).trans hiq

end A143515

open A143515 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143515.main := by
  intro D hfirst hnext n k hn hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k-1, by omega⟩
  have row := enumerate_rows D hfirst hnext n hn
  let i := headIndex hn + j
  have hd : D n (j+1) = (pt n i).1 := row j
  have hd' : D n ((j+1)+1) = (pt n (i+1)).1 := row (j+1)
  have hp : OMA.S_oeis_a143515.N D n (j+1) = (pt n i).2 := by
    change num (D n (j+1)) = _
    rw [hd]
    exact point_num hn (tail_valid hn j)
  have hp' : OMA.S_oeis_a143515.N D n ((j+1)+1) = (pt n (i+1)).2 := by
    change num (D n ((j+1)+1)) = _
    rw [hd']
    exact point_num hn (tail_valid hn (j+1))
  obtain ⟨m, hm, hx, hy, hdet⟩ := consecutive hn i
  rw [hp', hp, hd', hd]
  refine ⟨⟨m, hm, ?_⟩, hdet⟩
  rw [hx, hy]
  push_cast
  ring_nf

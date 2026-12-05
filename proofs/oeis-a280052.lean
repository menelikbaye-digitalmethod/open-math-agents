import OMAStatements.S_oeis_a280052

namespace OMA.S_oeis_a280052

private theorem carry_split {n s x : ℕ} (hn : 2 ≤ n) :
    NoCarry n s x ↔ s % n + x % n < n ∧ NoCarry n (s / n) (x / n) := by
  simp only [NoCarry, Nat.getD_digits _ _ hn]
  constructor
  · intro h
    refine ⟨by simpa using h 0, fun i => ?_⟩
    simpa [Nat.div_div_eq_div_mul, pow_succ'] using h (i + 1)
  · rintro ⟨h, ht⟩ (_ | i)
    · simpa using h
    · simpa [Nat.div_div_eq_div_mul, pow_succ'] using ht i

private theorem carry_zero {n s : ℕ} (hn : 2 ≤ n) : NoCarry n s 0 := by
  intro i
  simp only [Nat.getD_digits _ _ hn, Nat.zero_div, Nat.zero_mod, Nat.add_zero]
  exact Nat.mod_lt _ (by omega)

private def fits (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, s, x => decide (s % n + x % n < n) && fits n f (s / n) (x / n)

private theorem fits_correct {n : ℕ} (hn : 2 ≤ n) (f s x : ℕ) (hf : s < n ^ f ∧ x < n ^ f) :
    fits n f s x = true ↔ NoCarry n s x := by
  induction f generalizing s x with
  | zero =>
    simp only [pow_zero] at hf
    obtain rfl : x = 0 := by omega
    simp [fits, carry_zero hn]
  | succ f ih =>
    have hnp : 0 < n := by omega
    simp only [pow_succ] at hf
    have hf' := And.intro ((Nat.div_lt_iff_lt_mul hnp).2 hf.1)
      ((Nat.div_lt_iff_lt_mul hnp).2 hf.2)
    exact (by
      rw [fits, Bool.and_eq_true, decide_eq_true_eq, ih _ _ hf']
      exact (carry_split hn).symm)

/-- If increasing the units digit by one fails, the quotient must increase.
The least possible units digit for the new quotient is zero. -/
private def next (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, c, s =>
    if c % n + 1 < n ∧ fits n (f + 2) s (c + 1) = true then c + 1
    else n * next n f (c / n) (s / n)

private theorem mul_digits {n a d : ℕ} (hn : 2 ≤ n) (hd : d < n) :
    (n * a + d) / n = a ∧ (n * a + d) % n = d := by
  rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hd, Nat.mod_eq_of_lt hd,
    Nat.add_zero]
  exact ⟨rfl, rfl⟩

private theorem next_correct {n : ℕ} (hn : 2 ≤ n) (f c s : ℕ) (hf : c < n ^ f ∧ s < n ^ f) :
    let z := next n f c s
    c < z ∧ NoCarry n s z ∧ ∀ y, c < y → NoCarry n s y → z ≤ y := by
  induction f generalizing c s with
  | zero =>
    simp only [pow_zero] at hf
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ s = 0 := by omega
    simp only [next]
    refine ⟨by omega, ?_, fun y hy _ => hy⟩
    intro i
    simpa only [Nat.getD_digits _ _ hn, Nat.zero_div, Nat.zero_mod, Nat.zero_add] using Nat.mod_lt (1 / n ^ i) (by omega : 0 < n)
  | succ f ih =>
    simp only [next]
    have hnp : 0 < n := by omega
    have hf'' : s < n ^ (f + 2) ∧ c + 1 < n ^ (f + 2) := by
      rw [show f + 2 = f + 1 + 1 by omega, pow_succ]
      have := Nat.mul_le_mul_left (n ^ (f + 1)) hn
      have := pow_pos hnp (f + 1)
      omega
    have hcfit := fits_correct hn _ _ _ hf''
    split
    · rename_i h
      exact ⟨by omega, hcfit.mp h.2, fun y hy _ => hy⟩
    · rename_i h
      simp only [pow_succ] at hf
      have hf' := And.intro ((Nat.div_lt_iff_lt_mul hnp).2 hf.1)
        ((Nat.div_lt_iff_lt_mul hnp).2 hf.2)
      obtain ⟨hlt, hfit, hmin⟩ := ih _ _ hf'
      have hz := mul_digits (a := next n f (c / n) (s / n)) hn (show 0 < n by omega)
      rw [Nat.add_zero] at hz
      refine ⟨Nat.lt_of_div_lt_div (hz.1 ▸ hlt), (carry_split hn).mpr
        ⟨by simpa [hz.2] using Nat.mod_lt s hnp, hz.1.symm ▸ hfit⟩, ?_⟩
      intro y hy hyfit
      have ha := (carry_split hn).mp hyfit
      have hq : c / n < y / n := by
        by_contra! hq
        have he : y / n = c / n := le_antisymm hq (Nat.div_le_div_right hy.le)
        have hc := Nat.mod_add_div c n
        have hy' := Nat.mod_add_div y n
        rw [he] at hy'
        have hr : c % n + 1 ≤ y % n := by omega
        have hd : c % n + 1 < n := lt_of_le_of_lt hr (Nat.mod_lt _ hnp)
        have hh : c + 1 = n * (c / n) + (c % n + 1) := by omega
        have hh' := mul_digits (a := c / n) hn hd
        apply h
        refine ⟨hd, hcfit.mpr ((carry_split hn).mpr ?_)⟩
        rw [hh, hh'.1, hh'.2]
        rw [he] at ha
        exact ⟨by omega, ha.2⟩
      simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hnp).mp (hmin (y / n) hq ha.2)

private noncomputable def advance (n : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  let x := sInf {x : ℕ | v.1 < x ∧ NoCarry n v.2 x}
  (x, v.2 + x)

private theorem advance_eq {n a s x : ℕ} (hx : a < x ∧ NoCarry n s x)
    (hm : ∀ y, a < y → NoCarry n s y → x ≤ y) :
    advance n (a, s) = (x, s + x) := by
  let A := {y : ℕ | a < y ∧ NoCarry n s y}
  have hx' : x ∈ A := hx
  have h := Nat.sInf_mem (Set.nonempty_of_mem hx')
  have he : sInf A = x := le_antisymm (Nat.sInf_le hx') (hm _ h.1 h.2)
  change (sInf A, s + sInf A) = _
  rw [he]

private theorem advance_next {n f a s : ℕ} (hn : 2 ≤ n)
    (hf : a < n ^ f ∧ s < n ^ f) :
    advance n (a, s) = (next n f a s, s + next n f a s) := by
  obtain ⟨h₁, h₂, h₃⟩ := next_correct hn f a s hf
  exact advance_eq ⟨h₁, h₂⟩ h₃

/-- Scaling by a base power appends zero digits to the last term and
saturated digits to the partial sum. -/
private def scale (d : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  (d * v.1, d * v.2 + (d - 1))

private theorem scale_mul (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (v : ℕ × ℕ) :
    scale a (scale b v) = scale (a * b) v := by
  obtain ⟨x, s⟩ := v
  have he : a * (b - 1) + (a - 1) = a * b - 1 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have := Nat.le_mul_of_pos_right a hb
    omega
  simp [scale, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc, he]

private theorem advance_scale_base {n : ℕ} (hn : 2 ≤ n) (v : ℕ × ℕ) :
    advance n (scale n v) = scale n (advance n v) := by
  obtain ⟨a, s⟩ := v
  have hf : a < n ^ (a + s + 1) ∧ s < n ^ (a + s + 1) := by
    have h := Nat.lt_two_pow_self (n := a + s + 1)
    have h' := Nat.pow_le_pow_left hn (a + s + 1)
    omega
  obtain ⟨ha, hs, hm⟩ := next_correct hn (a + s + 1) a s hf
  let x := next n (a + s + 1) a s
  have he := advance_eq ⟨ha, hs⟩ hm
  rw [he]
  have hd := mul_digits (a := s) hn (show n - 1 < n by omega)
  have hnp : 0 < n := by omega
  have hc (y : ℕ) : NoCarry n (n * s + (n - 1)) y ↔
      y % n = 0 ∧ NoCarry n s (y / n) := by
    rw [carry_split hn, hd.1, hd.2]
    have : (n - 1 + y % n < n) ↔ y % n = 0 := by omega
    rw [this]
  change advance n (n * a, n * s + (n - 1)) =
    (n * x, n * (s + x) + (n - 1))
  rw [Nat.mul_add, Nat.add_right_comm (n * s)]
  apply advance_eq
  · refine ⟨Nat.mul_lt_mul_of_pos_left ha hnp, (hc _).mpr ?_⟩
    simpa [Nat.mul_div_cancel_left _ hnp] using hs
  · intro y hy hyc
    obtain ⟨hy₀, hyc⟩ := (hc y).mp hyc
    have hy' : y = n * (y / n) := by have := Nat.mod_add_div y n; omega
    have hq : a < y / n := by
      rw [hy'] at hy
      exact Nat.lt_of_mul_lt_mul_left hy
    rw [hy']
    exact Nat.mul_le_mul_left _ (hm _ hq hyc)

private theorem advance_scale {n : ℕ} (hn : 2 ≤ n) (b : ℕ) (v : ℕ × ℕ) :
    advance n (scale (n ^ b) v) = scale (n ^ b) (advance n v) := by
  induction b with
  | zero => simp [scale]
  | succ b ih =>
    rw [pow_succ', ← scale_mul _ _ (by omega) (pow_pos (by omega : 0 < n) _),
      advance_scale_base hn, ih, scale_mul _ _ (by omega) (pow_pos (by omega : 0 < n) _)]

private theorem st_succ (n k : ℕ) : st n (k + 1) = advance n (st n k) := by
  rw [st]
  cases st n k
  rfl

private theorem st_shift {n : ℕ} (hn : 2 ≤ n) {K P b : ℕ}
    (h : st n (K + P) = scale (n ^ b) (st n K)) (t : ℕ) :
    st n (K + t + P) = scale (n ^ b) (st n (K + t)) := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    rw [show K + (t + 1) + P = (K + t + P) + 1 by omega,
      show K + (t + 1) = (K + t) + 1 by omega, st_succ, st_succ,
      ih, advance_scale hn]

private def run (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let v := run n k
    let x := next n 12 v.1 v.2
    (x, v.2 + x)

private theorem run_eq {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (h : ∀ i : Fin k, (run n i).1 < n ^ 12 ∧ (run n i).2 < n ^ 12) :
    st n k = run n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [st_succ, ih (fun i => h ⟨i, by omega⟩)]
    rcases hv : run n k with ⟨a, s⟩
    have hh := h ⟨k, by omega⟩
    change (run n k).1 < n ^ 12 ∧ (run n k).2 < n ^ 12 at hh
    rw [hv] at hh
    rw [advance_next hn hh]
    simp [run, hv]

/-- Candidate starting index and period for each base from 2 through 88.
The certificate checks these data against the greedy recurrence. -/
private def cycles : List (ℕ × ℕ) := [
  (1, 1), (1, 3), (1, 2), (1, 5), (1, 9), (1, 3), (1, 7), (4, 4), (1, 17), (1, 4),
  (1, 9), (1, 15), (1, 21), (1, 11), (1, 5), (1, 11), (1, 25), (1, 25), (1, 13), (14, 7),
  (1, 6), (1, 13), (23, 7), (1, 29), (1, 15), (16, 16), (12, 25), (1, 7), (1, 15), (12, 9),
  (1, 33), (1, 17), (8, 10), (13, 28), (1, 57), (1, 8), (1, 17), (1, 49), (1, 37), (1, 19),
  (25, 10), (14, 31), (1, 63), (1, 21), (1, 9), (1, 19), (1, 43), (1, 41), (1, 21), (1, 34),
  (15, 34), (1, 69), (1, 23), (28, 12), (1, 10), (1, 21), (30, 13), (1, 45), (1, 23), (1, 51),
  (16, 37), (1, 75), (1, 25), (30, 13), (30, 67), (1, 11), (1, 23), (16, 42), (1, 49), (1, 25),
  (19, 15), (17, 40), (1, 81), (1, 27), (32, 14), (32, 72), (35, 88), (1, 12), (1, 25), (17, 46),
  (1, 53), (1, 27), (34, 28), (18, 43), (1, 87), (1, 29), (34, 15)]

private def start (n : ℕ) := (cycles.getD (n - 2) (0, 0)).1
private def period (n : ℕ) := (cycles.getD (n - 2) (0, 0)).2
private def exponent (n : ℕ) := bData.getD (n - 2) 0

private def bounded (n : ℕ) : Prop :=
  ∀ i : Fin (start n + period n + 2),
    (run n i).1 < n ^ 12 ∧ (run n i).2 < n ^ 12

/-- A shorter period with the same growth rate fails at one of two pairs
of indices within the certified block. -/
private def primitive (n : ℕ) : Prop :=
  ∀ p : Fin (period n), 0 < p.val → ∀ e : Fin (exponent n + 1),
    p.val * exponent n = period n * e.val →
    (run n (start n + p)).1 ≠ (run n (start n)).1 * n ^ e.val ∨
    (run n (start n + period n)).1 ≠
      (run n (start n + (period n - p.val))).1 * n ^ e.val

private def certificate (n : ℕ) : Prop :=
  0 < period n ∧ bounded n ∧
  run n (start n + period n) = scale (n ^ exponent n) (run n (start n)) ∧
  0 < (run n (start n)).1 ∧ primitive n

private instance (n : ℕ) : Decidable (certificate n) := by
  unfold certificate bounded primitive
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem certified (n : ℕ) (hn : 2 ≤ n) (h89 : n < 89) : certificate n := by
  interval_cases n <;> decide

private theorem iterate_period {n K P b : ℕ}
    (h : ∀ k, K ≤ k → c n (k + P) = c n k * n ^ b)
    {k : ℕ} (hk : K ≤ k) (t : ℕ) :
    c n (k + t * P) = c n k * n ^ (t * b) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih, Nat.succ_mul, pow_add, Nat.mul_assoc]

private theorem period_from_state {n K P b : ℕ} (hn : 2 ≤ n)
    (h : st n (K + P) = scale (n ^ b) (st n K)) :
    ∀ k, K ≤ k → c n (k + P) = c n k * n ^ b := by
  intro k hk
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa only [c, scale, Nat.mul_comm] using congrArg Prod.fst (st_shift hn h t)

private theorem solve (n : ℕ) (hn : 2 ≤ n) (h89 : n < 89) :
    ∃ k0 : ℕ, ∀ k, k0 < k → c n (k + ord n) = c n k * n ^ bData.getD (n - 2) 0 := by
  let K := start n
  let P := period n
  let b := exponent n
  obtain ⟨hP, hbnd, hcycle, hpos, hprim⟩ := certified n hn h89
  change 0 < P at hP
  have hrun (j : ℕ) (hj : j ≤ K + P + 2) : st n j = run n j :=
    run_eq hn j (fun i => hbnd ⟨i.val, by omega⟩)
  have hc (j : ℕ) (hj : j ≤ K + P + 2) : c n j = (run n j).1 :=
    congrArg Prod.fst (hrun j hj)
  have hstep : ∀ k, K ≤ k → c n (k + P) = c n k * n ^ b := by
    apply period_from_state hn
    rw [hrun (K + P) (by omega), hrun K (by omega)]
    exact hcycle
  let A := {p : ℕ | 0 < p ∧ ∃ k0 e : ℕ, ∀ k, k0 < k →
    c n (k + p) = c n k * n ^ e}
  have hPA : P ∈ A := ⟨hP, K, b, fun k hk => hstep k (by omega)⟩
  let p := ord n
  have hpP : p ≤ P := Nat.sInf_le hPA
  obtain ⟨hp, L, e, hL⟩ : p ∈ A := Nat.sInf_mem (Set.nonempty_of_mem hPA)
  change 0 < p at hp
  have hp_eq : p = P := by
    by_contra! hne
    have hp_lt : p < P := lt_of_le_of_ne hpP hne
    have hnpos : 0 < n := by omega
    -- Translate both indices into the eventual range and cancel the common scale factor.
    have hpull (j : ℕ) (hj : K ≤ j) : c n (j + p) = c n j * n ^ e := by
      let t := L + 1
      have ht : L < j + t * P := by
        have htP := Nat.mul_le_mul_left t (show 1 ≤ P by omega)
        simp only [Nat.mul_one] at htP
        change L + 1 ≤ t * P at htP
        omega
      have h := hL (j + t * P) ht
      rw [show j + t * P + p = (j + p) + t * P by omega,
        iterate_period hstep (show K ≤ j + p by omega) t,
        iterate_period hstep hj t, Nat.mul_right_comm (c n j)] at h
      exact Nat.mul_right_cancel (pow_pos hnpos _) h
    have hrates : p * b = P * e := by
      have ha := iterate_period hstep (k := K) le_rfl p
      have he := iterate_period hpull (k := K) le_rfl P
      rw [Nat.mul_comm P p, ha] at he
      have hC : 0 < c n K := by
        rw [hc K (by omega)]
        exact hpos
      have hpow := Nat.eq_of_mul_eq_mul_left hC he
      exact le_antisymm
        ((pow_le_pow_iff_right₀ (show 1 < n by omega)).mp hpow.le)
        ((pow_le_pow_iff_right₀ (show 1 < n by omega)).mp hpow.ge)
    have heb : e ≤ b := by
      apply Nat.le_of_mul_le_mul_left _ hP
      calc
        P * e = p * b := hrates.symm
        _ ≤ P * b := Nat.mul_le_mul_right _ hpP
    have h₀ := hpull K le_rfl
    have h₁ := hpull (K + (P - p)) (by omega)
    rw [show K + (P - p) + p = K + P by omega] at h₁
    rw [hc (K + p) (by omega), hc K (by omega)] at h₀
    rw [hc (K + P) (by omega), hc (K + (P - p)) (by omega)] at h₁
    exact (hprim ⟨p, hp_lt⟩ hp ⟨e, by omega⟩ hrates).elim
      (fun h => h h₀) (fun h => h h₁)
  refine ⟨K, fun k hk => ?_⟩
  change c n (k + p) = c n k * n ^ b
  rw [hp_eq]
  exact hstep k (by omega)

end OMA.S_oeis_a280052

theorem OMA.solution : type_of% @OMA.S_oeis_a280052.main :=
  OMA.S_oeis_a280052.solve

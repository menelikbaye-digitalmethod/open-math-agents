import OMAStatements.S_oeis_a189007

/-! De Vlieger's formula for A189007.

Idea (it follows N. J. A. Sloane's comment in the entry: the configurations are concentric diamonds).
1. `grid_ring`: the state of `(x, y)` only depends on `d = |x| + |y|`, and as a function of `d` it is
   Rule 90 on the half line reflected at 0: `f (t+1) d = f t (d+1) xor f t (d-1)` for `d ≥ 1`,
   `f (t+1) 0 = false`.
2. `f_double`: `f (2t) (2d) = f t d` and `f (2t) (2d+1) = false` (two steps of Rule 90 are Rule 90 at
   distance 2); `f_supp`: `f t d` is ON only for `d ≤ t` with `t + d` even.
3. `count_eq`: the number of ON cells is `W t = Σ_{d ≤ t} [f t d] r(d)` with `r 0 = 1`, `r d = 4 d`
   (a diamond `|x| + |y| = d` has `4 d` cells, `ringcount`).
4. `W (2t) = 2 W t` and `W (2t+1) = 4 W t` for `t ≥ 1`, `W 1 = 4`; and the exponent
   (weight + length of the binary expansion) grows by 1 and 2 under `t ↦ 2t`, `t ↦ 2t+1`.
-/

namespace OMA.P189007

open OMA.S_oeis_a189007 Finset

/-- Rule 90 on the half line, reflected at 0. -/
def f : ℕ → ℕ → Bool
  | 0, d => decide (d = 0)
  | t + 1, d => if d = 0 then false else (f t (d + 1) != f t (d - 1))

theorem f_zero (d : ℕ) : f 0 d = decide (d = 0) := rfl

theorem f_succ (t d : ℕ) : f (t + 1) d = if d = 0 then false else (f t (d + 1) != f t (d - 1)) := rfl

theorem grid_succ (t : ℕ) (x y : ℤ) : grid (t + 1) x y =
    ((grid t (x - 1) y != grid t (x + 1) y) || (grid t x (y - 1) != grid t x (y + 1))) := rfl

theorem pairX (g : ℕ → Bool) (x : ℤ) (m : ℕ) :
    (g ((x - 1).natAbs + m) != g ((x + 1).natAbs + m)) =
      (decide (x ≠ 0) && (g (x.natAbs + m + 1) != g (x.natAbs + m - 1))) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have e1 : (x - 1).natAbs + m = x.natAbs + m + 1 := by omega
    have e2 : (x + 1).natAbs + m = x.natAbs + m - 1 := by omega
    have hd : decide (x ≠ 0) = true := decide_eq_true (by omega)
    rw [e1, e2, hd, Bool.true_and]
  · subst hx
    simp
  · have e1 : (x - 1).natAbs + m = x.natAbs + m - 1 := by omega
    have e2 : (x + 1).natAbs + m = x.natAbs + m + 1 := by omega
    have hd : decide (x ≠ 0) = true := decide_eq_true (by omega)
    rw [e1, e2, hd, Bool.true_and]
    generalize g (x.natAbs + m - 1) = u
    generalize g (x.natAbs + m + 1) = v
    cases u <;> cases v <;> rfl

theorem pairY (g : ℕ → Bool) (y : ℤ) (m : ℕ) :
    (g (m + (y - 1).natAbs) != g (m + (y + 1).natAbs)) =
      (decide (y ≠ 0) && (g (m + y.natAbs + 1) != g (m + y.natAbs - 1))) := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have e1 : m + (y - 1).natAbs = m + y.natAbs + 1 := by omega
    have e2 : m + (y + 1).natAbs = m + y.natAbs - 1 := by omega
    have hd : decide (y ≠ 0) = true := decide_eq_true (by omega)
    rw [e1, e2, hd, Bool.true_and]
  · subst hy
    simp
  · have e1 : m + (y - 1).natAbs = m + y.natAbs - 1 := by omega
    have e2 : m + (y + 1).natAbs = m + y.natAbs + 1 := by omega
    have hd : decide (y ≠ 0) = true := decide_eq_true (by omega)
    rw [e1, e2, hd, Bool.true_and]
    generalize g (m + y.natAbs - 1) = u
    generalize g (m + y.natAbs + 1) = v
    cases u <;> cases v <;> rfl

/-- The configuration is a union of diamonds `|x| + |y| = d`. -/
theorem grid_ring (t : ℕ) : ∀ x y : ℤ, grid t x y = f t (x.natAbs + y.natAbs) := by
  induction t with
  | zero =>
    intro x y
    show decide (x = 0 ∧ y = 0) = decide (x.natAbs + y.natAbs = 0)
    by_cases h : x = 0 ∧ y = 0
    · have h2 : x.natAbs + y.natAbs = 0 := by omega
      rw [decide_eq_true h, decide_eq_true h2]
    · have h2 : ¬ (x.natAbs + y.natAbs = 0) := by omega
      rw [decide_eq_false h, decide_eq_false h2]
  | succ t ih =>
    intro x y
    rw [grid_succ, ih, ih, ih, ih, pairX (f t) x y.natAbs, pairY (f t) y x.natAbs, f_succ]
    generalize (f t (x.natAbs + y.natAbs + 1) != f t (x.natAbs + y.natAbs - 1)) = B
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · have h0 : x.natAbs + y.natAbs = 0 := by omega
      rw [if_pos h0]
      simp [hx, hy]
    · have h0 : ¬ (x.natAbs + y.natAbs = 0) := by omega
      rw [if_neg h0]
      simp [hx, hy]
    · have h0 : ¬ (x.natAbs + y.natAbs = 0) := by omega
      rw [if_neg h0]
      simp [hx, hy]
    · have h0 : ¬ (x.natAbs + y.natAbs = 0) := by omega
      rw [if_neg h0]
      simp [hx, hy]

/-- Two steps of the reflected Rule 90. -/
theorem f_two (t d : ℕ) : f (t + 2) d =
    if d = 0 then false else if d = 1 then (f t 3 != f t 1) else (f t (d + 2) != f t (d - 2)) := by
  show f (t + 1 + 1) d = _
  rw [f_succ (t + 1) d, f_succ t (d + 1)]
  rcases Nat.lt_or_ge d 2 with h | h
  · interval_cases d
    · simp
    · simp [f_succ]
  · rw [f_succ t (d - 1)]
    have h0 : d ≠ 0 := by omega
    have h1 : d ≠ 1 := by omega
    have h2 : d - 1 ≠ 0 := by omega
    have h3 : d + 1 ≠ 0 := by omega
    have e1 : d + 1 + 1 = d + 2 := by omega
    have e2 : d + 1 - 1 = d := by omega
    have e3 : d - 1 + 1 = d := by omega
    have e4 : d - 1 - 1 = d - 2 := by omega
    rw [if_neg h0, if_neg h0, if_neg h1, if_neg h3, if_neg h2, e1, e2, e3, e4]
    generalize f t (d + 2) = u
    generalize f t d = v
    generalize f t (d - 2) = w
    cases u <;> cases v <;> cases w <;> rfl

theorem f_double (t : ℕ) : ∀ d : ℕ, f (2 * t) (2 * d) = f t d ∧ f (2 * t) (2 * d + 1) = false := by
  induction t with
  | zero =>
    intro d
    simp only [Nat.mul_zero, f_zero]
    constructor
    · by_cases hd : d = 0
      · rw [decide_eq_true (by omega : 2 * d = 0), decide_eq_true hd]
      · rw [decide_eq_false (by omega : ¬ 2 * d = 0), decide_eq_false hd]
    · exact decide_eq_false (by omega)
  | succ t ih =>
    intro d
    have e : 2 * (t + 1) = 2 * t + 2 := by ring
    rw [e, f_two, f_two]
    constructor
    · rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd
        simp [f_succ]
      · have h0 : 2 * d ≠ 0 := by omega
        have h1 : 2 * d ≠ 1 := by omega
        rw [if_neg h0, if_neg h1, f_succ, if_neg (by omega : d ≠ 0)]
        have e1 : 2 * d + 2 = 2 * (d + 1) := by ring
        have e2 : 2 * d - 2 = 2 * (d - 1) := by omega
        rw [e1, e2, (ih (d + 1)).1, (ih (d - 1)).1]
    · have h0 : 2 * d + 1 ≠ 0 := by omega
      rw [if_neg h0]
      rcases Nat.eq_zero_or_pos d with hd | hd
      · subst hd
        have a1 : f (2 * t) 3 = false := (ih 1).2
        have a0 : f (2 * t) 1 = false := (ih 0).2
        rw [if_pos (show 2 * 0 + 1 = 1 by norm_num), a1, a0] <;> rfl
      · have h1 : 2 * d + 1 ≠ 1 := by omega
        have e1 : 2 * d + 1 + 2 = 2 * (d + 1) + 1 := by ring
        have e2 : 2 * d + 1 - 2 = 2 * (d - 1) + 1 := by omega
        rw [if_neg h1, e1, e2, (ih (d + 1)).2, (ih (d - 1)).2] <;> rfl

theorem f_supp (t : ℕ) : ∀ d : ℕ, f t d = true → d ≤ t ∧ (t + d) % 2 = 0 := by
  induction t with
  | zero =>
    intro d h
    rw [f_zero] at h
    have := of_decide_eq_true h
    omega
  | succ t ih =>
    intro d h
    rw [f_succ] at h
    by_cases h0 : d = 0
    · rw [if_pos h0] at h
      simp at h
    · rw [if_neg h0] at h
      by_cases h1 : f t (d + 1) = true
      · have := ih (d + 1) h1
        omega
      · have h2 : f t (d - 1) = true := by
          revert h h1
          generalize f t (d + 1) = u
          generalize f t (d - 1) = v
          cases u <;> cases v <;> simp
        have := ih (d - 1) h2
        omega

theorem f_off (t d : ℕ) (h : t < d) : f t d = false := by
  by_contra hc
  have := f_supp t d (by simpa using hc)
  omega

theorem f_par (t d : ℕ) (h : (t + d) % 2 = 1) : f t d = false := by
  by_contra hc
  have := f_supp t d (by simpa using hc)
  omega

theorem f_at0 (t : ℕ) (ht : 1 ≤ t) : f t 0 = false := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  rw [f_succ, if_pos rfl]

/-! Counting. -/

def r (d : ℕ) : ℕ := if d = 0 then 1 else 4 * d

def A (t d : ℕ) : ℕ := if f t d = true then 1 else 0

def W (t : ℕ) : ℕ := ∑ d ∈ range (t + 1), A t d * r d

theorem L1 (φ : ℕ → ℕ) (N : ℕ) :
    ∑ x ∈ Icc (-(N : ℤ)) N, φ x.natAbs = φ 0 + 2 * ∑ a ∈ range N, φ (a + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hs : Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N : ℤ) + 1)) (insert ((N : ℤ) + 1) (Icc (-(N : ℤ)) N)) := by
      ext z
      simp only [mem_insert, mem_Icc]
      omega
    have n1 : ((N : ℤ) + 1) ∉ Icc (-(N : ℤ)) N := by
      rw [mem_Icc]
      omega
    have n2 : (-((N : ℤ) + 1)) ∉ insert ((N : ℤ) + 1) (Icc (-(N : ℤ)) N) := by
      rw [mem_insert, mem_Icc]
      omega
    rw [hs, sum_insert n2, sum_insert n1, ih, sum_range_succ]
    have e1 : (-((N : ℤ) + 1)).natAbs = N + 1 := by omega
    have e2 : ((N : ℤ) + 1).natAbs = N + 1 := by omega
    rw [e1, e2]
    ring

theorem sum_one_hit (N j : ℕ) (P : ℕ → Prop) [DecidablePred P] (h : ∀ b, P b ↔ b = j)
    (hj : j < N) : ∑ b ∈ range N, (if P b then 1 else 0) = 1 := by
  rw [← card_filter]
  have : (range N).filter P = {j} := by
    ext b
    rw [mem_filter, mem_range, mem_singleton, h]
    constructor
    · intro hb
      exact hb.2
    · intro hb
      exact ⟨by omega, hb⟩
  rw [this, card_singleton]

theorem sum_no_hit (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (h : ∀ b, ¬ P b) :
    ∑ b ∈ range N, (if P b then 1 else 0) = 0 := by
  apply sum_eq_zero
  intro b _
  rw [if_neg (h b)]

theorem sum_below_k (N k : ℕ) (hk : k ≤ N) :
    ∑ a ∈ range N, (if a + 1 < k then 1 else 0) = k - 1 := by
  rw [← card_filter]
  have : (range N).filter (fun a => a + 1 < k) = range (k - 1) := by
    ext a
    rw [mem_filter, mem_range, mem_range]
    constructor
    · intro ha
      omega
    · intro ha
      constructor <;> omega
  rw [this, card_range]

/-- A diamond `|x| + |y| = k` inside the square has `r k` cells. -/
theorem ringcount (N k : ℕ) (hk : k ≤ N) :
    ∑ x ∈ Icc (-(N : ℤ)) N, ∑ y ∈ Icc (-(N : ℤ)) N,
      (if x.natAbs + y.natAbs = k then 1 else 0) = r k := by
  have inner : ∀ x : ℤ, (∑ y ∈ Icc (-(N : ℤ)) N, (if x.natAbs + y.natAbs = k then 1 else 0)) =
      (if x.natAbs = k then 1 else 0) + 2 * (if x.natAbs < k then 1 else 0) := by
    intro x
    have h1 : (∑ y ∈ Icc (-(N : ℤ)) N, (if x.natAbs + y.natAbs = k then 1 else 0)) =
        (if x.natAbs + 0 = k then 1 else 0) +
          2 * ∑ b ∈ range N, (if x.natAbs + (b + 1) = k then 1 else 0) :=
      L1 (fun n => if x.natAbs + n = k then 1 else 0) N
    refine h1.trans ?_
    rw [Nat.add_zero]
    by_cases hx : x.natAbs < k
    · rw [sum_one_hit N (k - x.natAbs - 1) (fun b => x.natAbs + (b + 1) = k)
        (fun b => show x.natAbs + (b + 1) = k ↔ b = k - x.natAbs - 1 by
          constructor <;> intro hb <;> omega)
        (by omega), if_pos hx]
    · rw [sum_no_hit N (fun b => x.natAbs + (b + 1) = k)
        (fun b => show ¬ (x.natAbs + (b + 1) = k) by omega), if_neg hx]
  rw [sum_congr rfl (fun x _ => inner x)]
  have h2 : (∑ x ∈ Icc (-(N : ℤ)) N,
      ((if x.natAbs = k then 1 else 0) + 2 * (if x.natAbs < k then 1 else 0))) =
      ((if 0 = k then 1 else 0) + 2 * (if 0 < k then 1 else 0)) +
        2 * ∑ a ∈ range N, ((if a + 1 = k then 1 else 0) + 2 * (if a + 1 < k then 1 else 0)) :=
    L1 (fun n => (if n = k then 1 else 0) + 2 * (if n < k then 1 else 0)) N
  refine h2.trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_below_k N k hk]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0
    rw [sum_no_hit N (fun a => a + 1 = 0) (fun b => show ¬ (b + 1 = 0) by omega)]
    simp [r]
  · rw [sum_one_hit N (k - 1) (fun a => a + 1 = k)
      (fun b => show b + 1 = k ↔ b = k - 1 by constructor <;> intro hb <;> omega) (by omega)]
    have h3 : ¬ (0 = k) := by omega
    rw [if_neg h3, if_pos h0]
    simp only [r, if_neg (show k ≠ 0 by omega)]
    omega

theorem expand (t n : ℕ) : A t n = ∑ k ∈ range (t + 1), A t k * (if n = k then 1 else 0) := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]
  by_cases hn : n ≤ t
  · rw [if_pos (mem_range.mpr (by omega))]
  · rw [if_neg (show n ∉ range (t + 1) by rw [mem_range]; omega)]
    simp [A, f_off t n (by omega)]

theorem count_eq (t : ℕ) :
    ((Icc (-(t : ℤ)) t ×ˢ Icc (-(t : ℤ)) t).filter (fun p => grid t p.1 p.2 = true)).card
      = W t := by
  rw [card_filter, sum_product]
  have h1 : ∀ x y : ℤ, (if grid t (x, y).1 (x, y).2 = true then 1 else 0) =
      ∑ k ∈ range (t + 1), A t k * (if x.natAbs + y.natAbs = k then 1 else 0) := by
    intro x y
    rw [← expand]
    simp only [A, grid_ring]
  calc (∑ x ∈ Icc (-(t : ℤ)) t, ∑ y ∈ Icc (-(t : ℤ)) t,
        (if grid t (x, y).1 (x, y).2 = true then 1 else 0))
      = ∑ x ∈ Icc (-(t : ℤ)) t, ∑ y ∈ Icc (-(t : ℤ)) t,
          ∑ k ∈ range (t + 1), A t k * (if x.natAbs + y.natAbs = k then 1 else 0) := by
        apply sum_congr rfl
        intro x _
        apply sum_congr rfl
        intro y _
        exact h1 x y
    _ = ∑ x ∈ Icc (-(t : ℤ)) t, ∑ k ∈ range (t + 1), ∑ y ∈ Icc (-(t : ℤ)) t,
          A t k * (if x.natAbs + y.natAbs = k then 1 else 0) := by
        apply sum_congr rfl
        intro x _
        exact sum_comm
    _ = ∑ k ∈ range (t + 1), ∑ x ∈ Icc (-(t : ℤ)) t, ∑ y ∈ Icc (-(t : ℤ)) t,
          A t k * (if x.natAbs + y.natAbs = k then 1 else 0) := sum_comm
    _ = ∑ k ∈ range (t + 1), A t k * r k := by
        apply sum_congr rfl
        intro k hk
        rw [← ringcount t k (by rw [mem_range] at hk; omega), mul_sum]
        apply sum_congr rfl
        intro x _
        rw [mul_sum]
    _ = W t := rfl

/-! The recursion for `W`. -/

theorem W_ext (t M : ℕ) (hM : t + 1 ≤ M) : ∑ d ∈ range M, A t d * r d = W t := by
  unfold W
  symm
  have hsub : range (t + 1) ⊆ range M := by
    intro x hx
    rw [mem_range] at hx ⊢
    omega
  apply sum_subset hsub
  intro d _ hd
  have : t < d := by
    rw [mem_range] at hd
    omega
  simp [A, f_off t d this]

theorem split2 (G : ℕ → ℕ) (M : ℕ) :
    ∑ d ∈ range (2 * M), G d = ∑ e ∈ range M, (G (2 * e) + G (2 * e + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, sum_range_succ G (2 * M + 1),
      sum_range_succ G (2 * M), ih, sum_range_succ (fun e => G (2 * e) + G (2 * e + 1)) M]
    ring

theorem W_even (t : ℕ) (ht : 1 ≤ t) : W (2 * t) = 2 * W t := by
  rw [← W_ext (2 * t) (2 * (t + 1)) (by omega), split2]
  unfold W
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  simp only [A]
  rw [(f_double t e).1, (f_double t e).2]
  by_cases h : f t e = true
  · have he : e ≠ 0 := by
      intro he
      rw [he, f_at0 t ht] at h
      simp at h
    have hr : r (2 * e) = 2 * r e := by
      simp only [r, if_neg he, if_neg (show 2 * e ≠ 0 by omega)]
      ring
    rw [if_pos h, hr]
    simp
  · simp [h]

theorem W_odd (t : ℕ) (ht : 1 ≤ t) : W (2 * t + 1) = 4 * W t := by
  rw [← W_ext (2 * t + 1) (2 * (t + 1)) (by omega), split2]
  have term : ∀ e : ℕ, A (2 * t + 1) (2 * e) * r (2 * e) + A (2 * t + 1) (2 * e + 1) * r (2 * e + 1) =
      A t (e + 1) * (8 * e + 4) + A t e * (8 * e + 4) := by
    intro e
    have z : f (2 * t + 1) (2 * e) = false := f_par _ _ (by omega)
    have o : f (2 * t + 1) (2 * e + 1) = (f t (e + 1) != f t e) := by
      rw [f_succ, if_neg (show ¬ (2 * e + 1 = 0) by omega), show 2 * e + 1 + 1 = 2 * (e + 1) by ring,
        show 2 * e + 1 - 1 = 2 * e by omega, (f_double t (e + 1)).1, (f_double t e).1]
    have ex : ¬ (f t (e + 1) = true ∧ f t e = true) := by
      rintro ⟨h1, h2⟩
      have k1 := f_supp t _ h1
      have k2 := f_supp t _ h2
      omega
    have r1 : r (2 * e + 1) = 8 * e + 4 := by
      simp only [r, if_neg (show 2 * e + 1 ≠ 0 by omega)]
      ring
    simp only [A, z, o, r1]
    revert ex
    generalize f t (e + 1) = u
    generalize f t e = v
    cases u <;> cases v <;> simp
  have a0 : A t 0 = 0 := by simp [A, f_at0 t ht]
  have a1 : A t (t + 1) = 0 := by simp [A, f_off t (t + 1) (by omega)]
  rw [sum_congr rfl (fun e _ => term e), sum_add_distrib,
    sum_range_succ (fun e => A t (e + 1) * (8 * e + 4)) t,
    sum_range_succ' (fun e => A t e * (8 * e + 4)) t]
  unfold W
  rw [sum_range_succ' (fun d => A t d * r d) t, a0, a1]
  simp only [zero_mul, add_zero, mul_zero]
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [r, if_neg (show e + 1 ≠ 0 by omega)]
  ring

/-! The exponent. -/

def E (m : ℕ) : ℕ := (Nat.digits 2 m).count 1 + (Nat.digits 2 m).length

theorem E_even (m : ℕ) (hm : 1 ≤ m) : E (2 * m) = E m + 1 := by
  unfold E
  rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * m)]
  rw [show 2 * m % 2 = 0 by omega, show 2 * m / 2 = m by omega]
  simp [List.count_cons] <;> omega

theorem E_odd (m : ℕ) (hm : 1 ≤ m) : E (2 * m + 1) = E m + 2 := by
  unfold E
  rw [Nat.digits_def' (by norm_num : 1 < 2) (by omega : 0 < 2 * m + 1)]
  rw [show (2 * m + 1) % 2 = 1 by omega, show (2 * m + 1) / 2 = m by omega]
  simp [List.count_cons] <;> omega

theorem E_one : E 1 = 2 := by
  unfold E
  rw [Nat.digits_def' (by norm_num : 1 < 2) (by norm_num : 0 < 1)]
  simp

theorem W_one : W 1 = 4 := by
  first
  | decide
  | simp [W, sum_range_succ, A, r, f_succ, f_zero]

theorem W_zero : W 0 = 1 := by
  first
  | decide
  | simp [W, A, r, f_zero]

theorem W_pow (m : ℕ) : 1 ≤ m → W m = 2 ^ E m := by
  refine Nat.strong_induction_on m (fun m ih => ?_)
  intro hm
  obtain ⟨s, hs | hs⟩ := Nat.even_or_odd' m
  · subst hs
    have hs1 : 1 ≤ s := by omega
    rw [W_even s hs1, E_even s hs1, ih s (by omega) hs1, pow_succ]
    ring
  · subst hs
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · subst h0
      show W 1 = 2 ^ E 1
      rw [W_one, E_one]
      norm_num
    · rw [W_odd s (by omega), E_odd s (by omega), ih s (by omega) (by omega), pow_add]
      ring

theorem main' : a 1 = 1 ∧ ∀ n : ℕ, 1 < n → a n = 2 ^ A056791 (n - 1) := by
  constructor
  · exact (count_eq (1 - 1)).trans W_zero
  · intro n hn
    exact (count_eq (n - 1)).trans (W_pow (n - 1) (by omega))

end OMA.P189007

theorem OMA.solution : type_of% @OMA.S_oeis_a189007.main := OMA.P189007.main'

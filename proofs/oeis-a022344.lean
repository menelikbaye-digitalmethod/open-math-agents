import OMAStatements.S_oeis_a022344
import Mathlib

open OMA.S_oeis_a022344

theorem OMA.q_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
theorem OMA.q_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
theorem OMA.q_lt2 : Real.goldenRatio < 2 := Real.goldenRatio_lt_two

noncomputable def OMA.dd (F : ℤ → ℤ) (i : ℤ) : ℝ := (F (i + 1) : ℝ) - Real.goldenRatio * F i
noncomputable def OMA.ee (F : ℤ → ℤ) (i : ℤ) : ℝ :=
  (F (i + 1) : ℝ) + (Real.goldenRatio - 1) * F i

theorem OMA.fib2 {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) : F (i + 1 + 1) = F (i + 1) + F i := by
  rw [show i + 1 + 1 = i + 2 by ring]; exact hF i

theorem OMA.dd_succ {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) :
    OMA.dd F (i + 1) = (1 - Real.goldenRatio) * OMA.dd F i := by
  unfold OMA.dd
  rw [OMA.fib2 hF i]
  push_cast
  linear_combination (-(F i : ℝ)) * OMA.q_sq

theorem OMA.ee_succ {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) :
    OMA.ee F (i + 1) = Real.goldenRatio * OMA.ee F i := by
  unfold OMA.ee
  rw [OMA.fib2 hF i]
  push_cast
  linear_combination (-(F i : ℝ)) * OMA.q_sq

theorem OMA.diff (F : ℤ → ℤ) (i : ℤ) :
    OMA.ee F i - OMA.dd F i = (2 * Real.goldenRatio - 1) * F i := by
  unfold OMA.ee OMA.dd; ring

theorem OMA.dd_nat {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) (t : ℕ) :
    OMA.dd F (i + t) = (1 - Real.goldenRatio) ^ t * OMA.dd F i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ, ← add_assoc, OMA.dd_succ hF, ih, pow_succ]
    ring

theorem OMA.ee_nat {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) (t : ℕ) :
    OMA.ee F (i + t) = Real.goldenRatio ^ t * OMA.ee F i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.cast_succ, ← add_assoc, OMA.ee_succ hF, ih, pow_succ]
    ring

theorem OMA.fib_eq {G H : ℤ → ℤ} (hG : IsFibSeq G) (hH : IsFibSeq H)
    (h0 : G 0 = H 0) (h1 : G 1 = H 1) : ∀ i, G i = H i := by
  have hpos : ∀ k : ℕ, G k = H k ∧ G (k + 1) = H (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ k ih =>
      have e1 := hG k
      have e2 := hH k
      rw [show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring,
        show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring]
      exact ⟨ih.2, by rw [e1, e2, ih.1, ih.2]⟩
  have hneg : ∀ k : ℕ, G (-(k : ℤ)) = H (-(k : ℤ)) ∧ G (-(k : ℤ) + 1) = H (-(k : ℤ) + 1) := by
    intro k
    induction k with
    | zero => exact ⟨by simpa using h0, by simpa using h1⟩
    | succ k ih =>
      have hj : (-(((k + 1 : ℕ)) : ℤ)) = -(k : ℤ) - 1 := by push_cast; ring
      have e1 := hG (-(k : ℤ) - 1)
      have e2 := hH (-(k : ℤ) - 1)
      rw [show -(k : ℤ) - 1 + 2 = -(k : ℤ) + 1 by ring,
        show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at e1 e2
      rw [hj, show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring]
      exact ⟨by linarith [ih.1, ih.2], ih.1⟩
  intro i
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · exact (hpos k).1
  · exact (hneg k).1

theorem OMA.fib_shift {F : ℤ → ℤ} (hF : IsFibSeq F) (s : ℤ) : IsFibSeq (fun i => F (i + s)) := by
  intro i
  show F (i + 2 + s) = F (i + 1 + s) + F (i + s)
  rw [show i + 2 + s = (i + s) + 2 by ring, show i + 1 + s = (i + s) + 1 by ring]
  exact hF (i + s)

theorem OMA.fibExt_fib (a b : ℤ) : IsFibSeq (fibExt a b) := by
  intro i
  rcases i with k | k
  · show fibNat a b (k + 2) = fibNat a b (k + 1) + fibNat a b k
    rfl
  · rcases k with _ | _ | m
    · show b = a + (b - a)
      ring
    · show a = (b - a) + (2 * a - b)
      ring
    · have h2 : Int.negSucc (m + 2) + 2 = Int.negSucc m := by
        rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring
      have h1 : Int.negSucc (m + 2) + 1 = Int.negSucc (m + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring
      rw [h2, h1]
      show fibNeg a b m = fibNeg a b (m + 1) + (fibNeg a b m - fibNeg a b (m + 1))
      ring

def OMA.cc (F : ℤ → ℤ) (i : ℤ) : ℤ := F (i + 1) ^ 2 - F i * F (i + 2)

theorem OMA.cc_succ {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) : OMA.cc F (i + 1) = - OMA.cc F i := by
  unfold OMA.cc
  have e1 := hF i
  have e2 := hF (i + 1)
  rw [show i + 1 + 1 = i + 2 by ring] at e2 ⊢
  rw [e2, e1]
  ring

theorem OMA.cc_abs {F : ℤ → ℤ} (hF : IsFibSeq F) (i : ℤ) :
    (OMA.cc F i).natAbs = (OMA.cc F 0).natAbs := by
  have hp : ∀ k : ℕ, (OMA.cc F k).natAbs = (OMA.cc F 0).natAbs := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Nat.cast_succ, OMA.cc_succ hF, Int.natAbs_neg, ih]
  have hn : ∀ k : ℕ, (OMA.cc F (-(k : ℤ))).natAbs = (OMA.cc F 0).natAbs := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have := OMA.cc_succ hF (-((k : ℤ)) - 1)
      rw [show -(k : ℤ) - 1 + 1 = -(k : ℤ) by ring] at this
      rw [show -(((k + 1 : ℕ)) : ℤ) = -(k : ℤ) - 1 by push_cast; ring]
      rw [← ih, this, Int.natAbs_neg]
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg i
  · exact hp k
  · exact hn k

theorem OMA.char_cc (F : ℤ → ℤ) : fibChar F = (OMA.cc F 0).natAbs := by
  unfold fibChar OMA.cc; norm_num

theorem OMA.row0 (n : ℕ) : wythoffRow n 0 = n := rfl
theorem OMA.row1 (n : ℕ) : wythoffRow n 1 = ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋ := rfl
theorem OMA.row2 (n : ℕ) :
    wythoffRow n 2 = ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋ + n := rfl

theorem OMA.floor_iff (n : ℕ) (z : ℤ) :
    ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋ = z ↔
      (Real.goldenRatio - 1 < (z : ℝ) - Real.goldenRatio * n ∧
        (z : ℝ) - Real.goldenRatio * n ≤ Real.goldenRatio) := by
  rw [Int.floor_eq_iff]
  push_cast
  have e : ((n : ℝ) + 1) * Real.goldenRatio = Real.goldenRatio * n + Real.goldenRatio := by ring
  rw [e]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

theorem OMA.row_good (n : ℕ) :
    Real.goldenRatio - 1 < OMA.dd (wythoffRow n) 0 ∧ OMA.dd (wythoffRow n) 0 ≤ Real.goldenRatio := by
  have h := (OMA.floor_iff n (wythoffRow n 1)).1 rfl
  have e : OMA.dd (wythoffRow n) 0 = (wythoffRow n 1 : ℝ) - Real.goldenRatio * n := by
    unfold OMA.dd; rw [zero_add, OMA.row0]; push_cast; ring
  rw [e]; exact h

theorem OMA.appear_good {F : ℤ → ℤ} {n : ℕ} {s : ℤ} (h : ∀ i, F (i + s) = wythoffRow n i) :
    Real.goldenRatio - 1 < OMA.dd F s ∧ OMA.dd F s ≤ Real.goldenRatio := by
  have e : OMA.dd F s = OMA.dd (wythoffRow n) 0 := by
    have h0 := h 0
    have h1 := h 1
    rw [zero_add] at h0
    rw [add_comm] at h1
    unfold OMA.dd
    rw [zero_add, h0, h1]
  rw [e]; exact OMA.row_good n

theorem OMA.good_unique {F : ℤ → ℤ} (hF : IsFibSeq F) {s s' : ℤ}
    (hs : Real.goldenRatio - 1 < OMA.dd F s ∧ OMA.dd F s ≤ Real.goldenRatio)
    (hs' : Real.goldenRatio - 1 < OMA.dd F s' ∧ OMA.dd F s' ≤ Real.goldenRatio) : s = s' := by
  have key : ∀ a b : ℤ,
      (Real.goldenRatio - 1 < OMA.dd F a ∧ OMA.dd F a ≤ Real.goldenRatio) →
      (Real.goldenRatio - 1 < OMA.dd F b ∧ OMA.dd F b ≤ Real.goldenRatio) → a ≤ b → a = b := by
    intro a b ha hb hab
    by_contra hne
    obtain ⟨t, ht⟩ : ∃ t : ℕ, b = a + ((t + 1 : ℕ) : ℤ) := ⟨(b - a - 1).toNat, by omega⟩
    have hd := OMA.dd_nat hF a (t + 1)
    rw [← ht] at hd
    have hda : 0 < OMA.dd F a := by linarith [ha.1, OMA.q_gt1]
    rcases t with _ | t
    · have e : OMA.dd F b = -((Real.goldenRatio - 1) * OMA.dd F a) := by rw [hd]; ring
      have := mul_pos (sub_pos.2 OMA.q_gt1) hda
      linarith [hb.1, OMA.q_gt1]
    · have hd' : OMA.dd F b = (1 - Real.goldenRatio) ^ 2 *
          ((1 - Real.goldenRatio) ^ t * OMA.dd F a) := by rw [hd]; ring
      have hq : |(1 - Real.goldenRatio)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [OMA.q_gt1, OMA.q_lt2]
      have hpt : |(1 - Real.goldenRatio) ^ t| ≤ 1 := by
        rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hq
      have hx : (1 - Real.goldenRatio) ^ t * OMA.dd F a ≤ OMA.dd F a := by
        have := (abs_le.1 hpt).2
        nlinarith
      have hsq : (1 - Real.goldenRatio) ^ 2 * Real.goldenRatio = Real.goldenRatio - 1 := by
        linear_combination (Real.goldenRatio - 1) * OMA.q_sq
      have h2 : 0 ≤ (1 - Real.goldenRatio) ^ 2 := sq_nonneg _
      have : OMA.dd F b ≤ Real.goldenRatio - 1 := by
        rw [hd']
        calc (1 - Real.goldenRatio) ^ 2 * ((1 - Real.goldenRatio) ^ t * OMA.dd F a)
            ≤ (1 - Real.goldenRatio) ^ 2 * OMA.dd F a := mul_le_mul_of_nonneg_left hx h2
          _ ≤ (1 - Real.goldenRatio) ^ 2 * Real.goldenRatio := mul_le_mul_of_nonneg_left ha.2 h2
          _ = Real.goldenRatio - 1 := hsq
      linarith [hb.1]
  rcases le_total s s' with h | h
  · exact key s s' hs hs' h
  · exact (key s' s hs' hs h).symm

theorem OMA.good_exists {F : ℤ → ℤ} (hF : IsFibSeq F) (hpos : EventuallyPos F) :
    ∃ s, Real.goldenRatio - 1 < OMA.dd F s ∧ OMA.dd F s ≤ Real.goldenRatio := by
  obtain ⟨I, hI⟩ := hpos
  have hFI : 0 < F I := hI I le_rfl
  have hne : OMA.dd F I ≠ 0 := by
    intro h0
    unfold OMA.dd at h0
    have hFIr : (F I : ℝ) ≠ 0 := by exact_mod_cast hFI.ne'
    have : Real.goldenRatio = (F (I + 1) : ℝ) / (F I : ℝ) := by
      rw [eq_div_iff hFIr]; linarith
    exact Real.goldenRatio_irrational ⟨(F (I + 1) : ℚ) / (F I : ℚ), by push_cast; exact this.symm⟩
  obtain ⟨i1, hi1⟩ : ∃ i1, 0 < OMA.dd F i1 := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨I + 1, ?_⟩
      rw [OMA.dd_succ hF]
      nlinarith [OMA.q_gt1]
    · exact ⟨I, h⟩
  have hq2pos : 0 < (1 - Real.goldenRatio) ^ 2 := by
    have : 1 - Real.goldenRatio ≠ 0 := by linarith [OMA.q_gt1]
    positivity
  have hq2lt : (1 - Real.goldenRatio) ^ 2 < 1 := by nlinarith [OMA.q_gt1, OMA.q_lt2]
  have hstep2 : ∀ j, OMA.dd F (j + 2) = (1 - Real.goldenRatio) ^ 2 * OMA.dd F j := by
    intro j; have := OMA.dd_nat hF j 2; simpa using this
  have hfwd : ∀ (j : ℤ) (t : ℕ),
      OMA.dd F (j + 2 * t) = ((1 - Real.goldenRatio) ^ 2) ^ t * OMA.dd F j := by
    intro j t; induction t with
    | zero => simp
    | succ t ih =>
      rw [show j + 2 * ((t + 1 : ℕ) : ℤ) = (j + 2 * t) + 2 by push_cast; ring, hstep2, ih,
        pow_succ]
      ring
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hi1 Real.goldenRatio_pos) hq2lt
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos Real.goldenRatio_pos hi1) hq2lt
  have hstart : Real.goldenRatio < OMA.dd F (i1 - 2 * M) := by
    have e := hfwd (i1 - 2 * M) M
    rw [show i1 - 2 * (M : ℤ) + 2 * M = i1 by ring] at e
    have hpM : 0 < ((1 - Real.goldenRatio) ^ 2) ^ M := pow_pos hq2pos M
    rw [lt_div_iff₀ Real.goldenRatio_pos] at hM
    by_contra hcon
    push_neg at hcon
    have := mul_le_mul_of_nonneg_left hcon hpM.le
    linarith
  have hex : ∃ k : ℕ, OMA.dd F (i1 - 2 * M + 2 * k) ≤ Real.goldenRatio := by
    refine ⟨M + N, ?_⟩
    rw [show i1 - 2 * (M : ℤ) + 2 * ((M + N : ℕ) : ℤ) = i1 + 2 * N by push_cast; ring, hfwd]
    rw [lt_div_iff₀ hi1] at hN
    linarith
  classical
  have hk0 := Nat.find_spec hex
  have hk0pos : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hk0
    simp at hk0
    linarith
  obtain ⟨k', hk'⟩ : ∃ k', Nat.find hex = k' + 1 := Nat.exists_eq_succ_of_ne_zero hk0pos
  have hprev : Real.goldenRatio < OMA.dd F (i1 - 2 * M + 2 * k') := by
    have := Nat.find_min hex (show k' < Nat.find hex by omega)
    push_neg at this
    exact this
  refine ⟨i1 - 2 * M + 2 * (Nat.find hex), ?_, hk0⟩
  rw [hk', show i1 - 2 * (M : ℤ) + 2 * ((k' + 1 : ℕ) : ℤ) = (i1 - 2 * M + 2 * k') + 2 by
    push_cast; ring, hstep2]
  have hqφ : (1 - Real.goldenRatio) ^ 2 * Real.goldenRatio = Real.goldenRatio - 1 := by
    linear_combination (Real.goldenRatio - 1) * OMA.q_sq
  have := mul_lt_mul_of_pos_left hprev hq2pos
  linarith

theorem OMA.good_nonneg {F : ℤ → ℤ} (hF : IsFibSeq F) (hpos : EventuallyPos F) {s : ℤ}
    (hs : OMA.dd F s ≤ Real.goldenRatio) : 0 ≤ F s := by
  by_contra hneg
  push_neg at hneg
  have h1 : F (s + 1) ≤ 0 := by
    have hle : (F s : ℝ) + 1 ≤ 0 := by
      have : F s + 1 ≤ 0 := by omega
      exact_mod_cast this
    unfold OMA.dd at hs
    have hm := mul_le_mul_of_nonneg_left hle Real.goldenRatio_pos.le
    have : (F (s + 1) : ℝ) ≤ 0 := by nlinarith
    exact_mod_cast this
  have hall : ∀ t : ℕ, F (s + t) ≤ 0 ∧ F (s + t + 1) ≤ 0 := by
    intro t; induction t with
    | zero => simp only [Nat.cast_zero, add_zero]; exact ⟨hneg.le, h1⟩
    | succ t ih =>
      have := hF (s + t)
      refine ⟨by rw [Nat.cast_succ, ← add_assoc]; exact ih.2, ?_⟩
      rw [Nat.cast_succ, show s + ((t : ℤ) + 1) + 1 = s + t + 2 by ring, this]
      linarith [ih.1, ih.2]
  obtain ⟨I, hI⟩ := hpos
  have h := hI (max I s) (le_max_left _ _)
  obtain ⟨t, ht⟩ : ∃ t : ℕ, max I s = s + t := ⟨(max I s - s).toNat, by omega⟩
  rw [ht] at h
  linarith [(hall t).1]

theorem OMA.ee_pos_of {F : ℤ → ℤ} (hF : IsFibSeq F) (hpos : EventuallyPos F) :
    0 < OMA.ee F 0 := by
  obtain ⟨I, hI⟩ := hpos
  have hk1 : 0 < F (I.toNat : ℤ) := hI _ (by omega)
  have hk2 : 0 < F ((I.toNat : ℤ) + 1) := hI _ (by omega)
  have he : OMA.ee F (0 + (I.toNat : ℤ)) = Real.goldenRatio ^ I.toNat * OMA.ee F 0 :=
    OMA.ee_nat hF 0 I.toNat
  rw [zero_add] at he
  have hek : 0 < OMA.ee F (I.toNat : ℤ) := by
    unfold OMA.ee
    have a1 : (0 : ℝ) < F ((I.toNat : ℤ) + 1) := by exact_mod_cast hk2
    have a2 : (0 : ℝ) < F (I.toNat : ℤ) := by exact_mod_cast hk1
    nlinarith [OMA.q_gt1]
  rw [he] at hek
  have hp := pow_pos Real.goldenRatio_pos I.toNat
  by_contra hc
  push_neg at hc
  nlinarith

theorem OMA.evpos_of {F : ℤ → ℤ} (hF : IsFibSeq F) (he : 0 < OMA.ee F 0) : EventuallyPos F := by
  have hq : |1 - Real.goldenRatio| < 1 := by
    rw [abs_lt]; constructor <;> linarith [OMA.q_gt1, OMA.q_lt2]
  have hD : (0 : ℝ) < |OMA.dd F 0| + 1 := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos he hD) hq
  refine ⟨N, fun i hi => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = t := ⟨i.toNat, by omega⟩
  have hNt : N ≤ t := by omega
  have hd := OMA.dd_nat hF 0 t
  have hee := OMA.ee_nat hF 0 t
  rw [zero_add] at hd hee
  have hdiff := OMA.diff F t
  have h1 : |OMA.dd F t| ≤ |1 - Real.goldenRatio| ^ N * |OMA.dd F 0| := by
    rw [hd, abs_mul, abs_pow]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact pow_le_pow_of_le_one (abs_nonneg _) hq.le hNt
  have h2 : |1 - Real.goldenRatio| ^ N * |OMA.dd F 0| < OMA.ee F 0 := by
    rw [lt_div_iff₀ hD] at hN
    have := pow_nonneg (abs_nonneg (1 - Real.goldenRatio)) N
    nlinarith
  have h3 : OMA.ee F 0 ≤ OMA.ee F t := by
    rw [hee]
    have : 1 ≤ Real.goldenRatio ^ t := one_le_pow₀ OMA.q_gt1.le
    nlinarith
  have h4 : OMA.dd F t < OMA.ee F t := by
    have := le_abs_self (OMA.dd F t)
    linarith
  have h5 : (0 : ℝ) < (2 * Real.goldenRatio - 1) * F t := by linarith
  have h6 : (0 : ℝ) < F t := by
    have : 0 < 2 * Real.goldenRatio - 1 := by linarith [OMA.q_gt1]
    by_contra hc
    push_neg at hc
    nlinarith
  exact_mod_cast h6

theorem OMA.appear_char {F : ℤ → ℤ} (hF : IsFibSeq F) {n : ℕ} (h : AppearsInRow F n) :
    fibChar F = a022344 n := by
  obtain ⟨s, hs⟩ := h
  rw [OMA.char_cc, ← OMA.cc_abs hF s]
  unfold OMA.cc a022344
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  rw [zero_add] at h0
  rw [add_comm] at h1 h2
  rw [h0, h1, h2, OMA.row0, OMA.row1, OMA.row2]
  congr 1
  ring

theorem OMA.part1 {F : ℤ → ℤ} (hF : IsFibSeq F) (hpos : EventuallyPos F) :
    ∃! n : ℕ, AppearsInRow F n ∧ fibChar F = a022344 n := by
  obtain ⟨s, hs1, hs2⟩ := OMA.good_exists hF hpos
  have hnn := OMA.good_nonneg hF hpos hs2
  have happ : AppearsInRow F (F s).toNat := by
    refine ⟨s, ?_⟩
    have hrow := OMA.fib_eq (OMA.fib_shift hF s) (OMA.fibExt_fib ((F s).toNat : ℤ)
      ⌊(((F s).toNat + 1 : ℕ) : ℝ) * Real.goldenRatio⌋) ?_ ?_
    · exact hrow
    · show F (0 + s) = ((F s).toNat : ℤ)
      rw [zero_add, Int.toNat_of_nonneg hnn]
    · show F (1 + s) = ⌊(((F s).toNat + 1 : ℕ) : ℝ) * Real.goldenRatio⌋
      symm
      rw [OMA.floor_iff]
      have hc : (((F s).toNat : ℕ) : ℝ) = (F s : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hc, add_comm 1 s]
      unfold OMA.dd at hs1 hs2
      exact ⟨hs1, hs2⟩
  refine ⟨(F s).toNat, ⟨happ, OMA.appear_char hF happ⟩, ?_⟩
  rintro n' ⟨⟨s', hs'⟩, _⟩
  have hg := OMA.appear_good hs'
  have hss : s = s' := OMA.good_unique hF ⟨hs1, hs2⟩ hg
  have h0 := hs' 0
  rw [zero_add, OMA.row0, ← hss] at h0
  omega

def OMA.T3 (F1 F2 : ℤ → ℤ) (j : ℤ) : ℤ → ℤ := fun i => F1 i * F2 (j + 1) - F1 (i + 1) * F2 j

theorem OMA.T_fib {F1 : ℤ → ℤ} (hF1 : IsFibSeq F1) (F2 : ℤ → ℤ) (j : ℤ) :
    IsFibSeq (OMA.T3 F1 F2 j) := by
  intro i
  simp only [OMA.T3]
  have e1 := hF1 i
  have e2 := hF1 (i + 1)
  rw [show i + 1 + 2 = i + 3 by ring, show i + 1 + 1 = i + 2 by ring] at e2
  rw [show i + 2 + 1 = i + 3 by ring, show i + 1 + 1 = i + 2 by ring, e2, e1]
  ring

theorem OMA.T_shift {F1 F2 : ℤ → ℤ} (hF1 : IsFibSeq F1) (hF2 : IsFibSeq F2) (j i : ℤ) :
    OMA.T3 F1 F2 (j + 1) (i + 1) = - OMA.T3 F1 F2 j i := by
  simp only [OMA.T3]
  rw [show j + 1 + 1 = j + 2 by ring, show i + 1 + 1 = i + 2 by ring, hF1 i, hF2 j]
  ring

theorem OMA.T_cc {F1 F2 : ℤ → ℤ} (hF1 : IsFibSeq F1) (hF2 : IsFibSeq F2) (j : ℤ) :
    OMA.cc (OMA.T3 F1 F2 j) 0 = OMA.cc F1 0 * OMA.cc F2 j := by
  have a1 : F1 2 = F1 1 + F1 0 := hF1 0
  have a2 : F1 3 = F1 2 + F1 1 := hF1 1
  have b1 : F2 (j + 2) = F2 (j + 1) + F2 j := hF2 j
  simp only [OMA.cc, OMA.T3, zero_add]
  rw [show (1 : ℤ) + 1 = 2 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num, a2, a1, b1]
  ring

theorem OMA.T_ee {F1 : ℤ → ℤ} (hF1 : IsFibSeq F1) (F2 : ℤ → ℤ) (j i : ℤ) :
    OMA.ee (OMA.T3 F1 F2 j) i = OMA.ee F1 i * OMA.dd F2 j := by
  simp only [OMA.ee, OMA.dd, OMA.T3]
  rw [show i + 1 + 1 = i + 2 by ring, hF1 i]
  push_cast
  linear_combination ((F1 i : ℝ) * (F2 j : ℝ)) * OMA.q_sq

theorem OMA.T_rel {F1 F2 : ℤ → ℤ} (hF1 : IsFibSeq F1) (hF2 : IsFibSeq F2) (j0 j : ℤ) :
    (∃ t, ∀ i, OMA.T3 F1 F2 j (i + t) = OMA.T3 F1 F2 j0 i) ∨
    (∃ t, ∀ i, OMA.T3 F1 F2 j (i + t) = - OMA.T3 F1 F2 j0 i) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = j0 + k := ⟨j - j0, by ring⟩
  induction k using Int.induction_on with
  | zero => left; exact ⟨0, fun i => by simp⟩
  | succ k ih =>
    rcases ih with ⟨t, ht⟩ | ⟨t, ht⟩
    · right; refine ⟨t + 1, fun i => ?_⟩
      rw [show j0 + ((k : ℤ) + 1) = (j0 + k) + 1 by ring, show i + (t + 1) = (i + t) + 1 by ring,
        OMA.T_shift hF1 hF2, ht]
    · left; refine ⟨t + 1, fun i => ?_⟩
      rw [show j0 + ((k : ℤ) + 1) = (j0 + k) + 1 by ring, show i + (t + 1) = (i + t) + 1 by ring,
        OMA.T_shift hF1 hF2, ht, neg_neg]
  | pred k ih =>
    rcases ih with ⟨t, ht⟩ | ⟨t, ht⟩
    · right; refine ⟨t - 1, fun i => ?_⟩
      have := OMA.T_shift hF1 hF2 (j0 + (-(k : ℤ) - 1)) (i + (t - 1))
      rw [show j0 + (-(k : ℤ) - 1) + 1 = j0 + -(k : ℤ) by ring, show i + (t - 1) + 1 = i + t by ring,
        ht] at this
      linarith
    · left; refine ⟨t - 1, fun i => ?_⟩
      have := OMA.T_shift hF1 hF2 (j0 + (-(k : ℤ) - 1)) (i + (t - 1))
      rw [show j0 + (-(k : ℤ) - 1) + 1 = j0 + -(k : ℤ) by ring, show i + (t - 1) + 1 = i + t by ring,
        ht] at this
      linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a022344.main := by
  refine ⟨fun F hF hpos => OMA.part1 hF hpos, ?_⟩
  intro F1 F2 hF1 hpos1 hF2 hpos2 n m hn hm
  obtain ⟨s2, hs2⟩ := hm
  have hg2 := OMA.appear_good hs2
  have hT : EventuallyPos (OMA.T3 F1 F2 s2) := by
    apply OMA.evpos_of (OMA.T_fib hF1 F2 s2)
    rw [OMA.T_ee hF1]
    exact mul_pos (OMA.ee_pos_of hF1 hpos1) (by linarith [hg2.1, OMA.q_gt1])
  obtain ⟨p, ⟨hpA, hpC⟩, hpU⟩ := OMA.part1 (OMA.T_fib hF1 F2 s2) hT
  have hchar : ∀ j, fibChar (OMA.T3 F1 F2 j) = a022344 n * a022344 m := by
    intro j
    rw [OMA.char_cc, OMA.T_cc hF1 hF2, Int.natAbs_mul, OMA.cc_abs hF2 j, ← OMA.char_cc,
      ← OMA.char_cc, OMA.appear_char hF1 hn, OMA.appear_char hF2 ⟨s2, hs2⟩]
  refine ⟨p, ⟨?_, ⟨s2, OMA.T_fib hF1 F2 s2, hT, hpA, hpC⟩, fun j => ?_⟩, ?_⟩
  · rw [← hpC, hchar]
  · refine ⟨OMA.T_fib hF1 F2 j, (hchar j).trans ((hchar s2).symm.trans hpC), ?_⟩
    obtain ⟨s3, hs3⟩ := hpA
    rcases OMA.T_rel hF1 hF2 s2 j with ⟨t, ht⟩ | ⟨t, ht⟩
    · left; refine ⟨s3 + t, fun i => ?_⟩
      show OMA.T3 F1 F2 j (i + (s3 + t)) = wythoffRow p i
      rw [← add_assoc, ht, hs3]
    · right; refine ⟨s3 + t, fun i => ?_⟩
      show - OMA.T3 F1 F2 j (i + (s3 + t)) = wythoffRow p i
      rw [← add_assoc, ht, neg_neg, hs3]
  · rintro p' ⟨_, ⟨j', _, hpos', ⟨s', hs'⟩, _⟩, _⟩
    have happ' : AppearsInRow (OMA.T3 F1 F2 s2) p' := by
      rcases OMA.T_rel hF1 hF2 s2 j' with ⟨t, ht⟩ | ⟨t, ht⟩
      · refine ⟨s' - t, fun i => ?_⟩
        rw [← ht, show i + (s' - t) + t = i + s' by ring]
        exact hs' i
      · exfalso
        obtain ⟨I1, hI1⟩ := hpos'
        obtain ⟨I2, hI2⟩ := hT
        have h1 : 0 < OMA.T3 F1 F2 j' (max I1 (I2 + t)) := hI1 _ (le_max_left _ _)
        have h2 : 0 < OMA.T3 F1 F2 s2 (max I1 (I2 + t) - t) := hI2 _ (by omega)
        have h3 := ht (max I1 (I2 + t) - t)
        rw [show max I1 (I2 + t) - t + t = max I1 (I2 + t) by ring] at h3
        linarith
    exact hpU p' ⟨happ', OMA.appear_char (OMA.T_fib hF1 F2 s2) happ'⟩

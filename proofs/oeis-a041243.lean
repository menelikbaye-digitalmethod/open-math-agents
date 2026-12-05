import OMAStatements.S_oeis_a041243

open GenContFract OMA.S_oeis_a041243 Int

def nxt (x : ℤ × ℤ) : ℤ × ℤ :=
  let m := (x.1 + 11) / x.2 * x.2 - x.1; (m, (133 - m ^ 2) / x.2)

def st : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 => nxt (st n)

def pq (n : ℕ) : ℤ := ((st n).1 + 11) / (st n).2

abbrev Good (x : ℤ × ℤ) : Prop :=
  0 < x.2 ∧ 0 < (nxt x).2 ∧ (nxt x).1 ≤ 11 ∧ 12 ≤ (nxt x).1 + x.2 ∧
    x.2 * (nxt x).2 = 133 - (nxt x).1 ^ 2

theorem sp (n : ℕ) : st (n + 17) = st (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => exact congrArg nxt ih

theorem gs (n : ℕ) : Good (st n) := by
  refine Nat.strong_induction_on n fun n ih => ?_
  if h : n < 17 then interval_cases n <;> decide
  else rw [show n = n - 17 + 17 by omega, sp]; exact ih _ (by omega)

theorem R (x : ℤ × ℤ) : Good x → ⌊(√133 + x.1) / x.2⌋ = (x.1 + 11) / x.2 ∧
    fract ((√133 + x.1) / x.2) ≠ 0 ∧
    (fract ((√133 + x.1) / x.2))⁻¹ = (√133 + (nxt x).1) / (nxt x).2 := by
  rintro ⟨h0, h1, h2, h3, h4⟩
  simp only [nxt] at *
  generalize (x.1 + 11) / x.2 = q at *
  push_cast
  rify at h0 h1 h2 h3 h4
  have hs : √133 ^ 2 = 133 := by simp
  have : 11 < √133 := by nlinarith [Real.sqrt_nonneg 133]
  have : √133 < 12 := by nlinarith
  have ht : 0 < √133 + x.1 - x.2 * q := by linarith
  have hf : ⌊(√133 + x.1) / x.2⌋ = q := by
    rw [floor_eq_iff, le_div_iff₀ h0, div_lt_iff₀ h0]; constructor <;> linarith
  rw [fract, hf, div_sub' h0.ne', inv_div, div_eq_div_iff ht.ne' h1.ne']
  exact ⟨rfl, (div_pos ht h0).ne', by linear_combination h4 - hs⟩

theorem S (n k : ℕ) : (GenContFract.of ((√133 + (st k).1) / (st k).2)).s.get? n = some ⟨1, pq (k + n + 1)⟩ := by
  induction n generalizing k with
  | zero =>
    exact (of_s_head (R _ (gs k)).2.1).trans
      (by rw [(R _ (gs k)).2.2, (R (nxt _) (gs (k + 1))).1]; rfl)
  | succ n ih =>
    rw [of_s_succ, (R _ (gs k)).2.2]; exact (ih (k + 1)).trans (by ring_nf)

theorem hs (n : ℕ) : (GenContFract.of √133).s.get? n = some ⟨1, pq (n + 1)⟩ := by simpa [st] using S n 0

def p : ℕ → ℤ × ℤ
  | 0 => (1, pq 1)
  | n + 1 => ((p n).2, pq (n + 2) * (p n).2 + (p n).1)

theorem ap (n : ℕ) : a n = (p n).1 ∧ a (n + 1) = (p n).2 := by
  induction n with
  | zero => simp [a, p, first_den_eq (hs 0)]
  | succ n ih => exact ⟨ih.2, (dens_recurrence (hs (n + 1)) ih.1 ih.2).trans (by simp [p])⟩

theorem Z (n : ℕ) : (p (n + 32)).1 = 5177198 * (p (n + 16)).1 - (p n).1 ∧
    (p (n + 33)).1 = 5177198 * (p (n + 17)).1 - (p (n + 1)).1 := by
  induction n with
  | zero => set_option maxRecDepth 9999 in decide
  | succ n ih =>
    have r : ∀ m, (p (m + 2)).1 = pq (m + 2) * (p (m + 1)).1 + (p m).1 := fun _ => rfl
    have h : ∀ m, pq (m + 17) = pq (m + 1) := fun m => by simp only [pq, sp]
    have a : pq (n + 16 + 2) = pq (n + 2) := h (n + 1)
    refine ⟨ih.2, ?_⟩
    linear_combination r (n + 32) - 5177198 * r (n + 16) + r n + ih.1 + pq (n + 2) * ih.2 +
      (p (n + 33)).1 * ((h (n + 17)).trans a) - 5177198 * (p (n + 17)).1 * a

theorem OMA.solution : type_of% @OMA.S_oeis_a041243.main := fun n => by
  rw [(ap _).1, (ap _).1, (ap n).1]; exact_mod_cast (Z n).1

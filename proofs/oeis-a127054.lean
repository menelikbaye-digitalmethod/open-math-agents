import OMAStatements.S_oeis_a127054
import Mathlib

/-!
Proof of Kurkov's conjecture on OEIS A127054: `A(n,k) = A(n-1,k) + A396981(n,k)` for `n ≥ 1`.

Write `T m = m(m+1)/2`. Every `k ≥ 1` is `T m + r` with `1 ≤ r ≤ m+1`, and then `f k = m+1`.
The kept columns are `c(i) = i + f(i)`. The key identity is
`B(n+1,k) = B(n+1,k-1) + B(n, k + f k)` for `k ≥ 1`, proved by induction on `n` and then
on `k` from the defining recurrence. Summing it gives `B(n+2,k) = Sum_{i ≤ k} B(n+1, c(i))`,
which is the row rule of A127054 applied to the differences `A(n+1,·) - A(n,·)`.
-/

namespace OMA.A127054Proof

open OMA.S_oeis_a127054

/-- Triangular numbers. -/
def T (m : ℕ) : ℕ := m * (m + 1) / 2

theorem two_T (m : ℕ) : 2 * T m = m * (m + 1) := by
  unfold T; exact Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

theorem T_succ (m : ℕ) : T (m + 1) = T m + m + 1 := by
  have h1 := two_T m
  have h2 := two_T (m + 1)
  have : 2 * T (m + 1) = 2 * T m + 2 * m + 2 := by
    rw [h2, h1]; ring
  omega

theorem T_mono {a b : ℕ} (h : a ≤ b) : T a ≤ T b :=
  Nat.div_le_div_right (Nat.mul_le_mul h (by omega))

theorem le_T (m : ℕ) : m ≤ T m := by
  have := two_T m
  nlinarith

theorem f_eq (m r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ m + 1) : f (T m + r) = m + 1 := by
  unfold f
  have h := two_T m
  have e1 : (2 * m + 1) * (2 * m + 1) = 4 * (m * m) + 4 * m + 1 := by ring
  have e2 : (2 * m + 3) * (2 * m + 3) = 4 * (m * m) + 12 * m + 9 := by ring
  have e3 : m * (m + 1) = m * m + m := by ring
  have hs1 : 2 * m + 1 ≤ Nat.sqrt (8 * (T m + r) - 7) := by
    rw [Nat.le_sqrt, e1]; omega
  have hs2 : Nat.sqrt (8 * (T m + r) - 7) < 2 * m + 3 := by
    rw [Nat.sqrt_lt, e2]; omega
  omega

theorem f_zero : f 0 = 0 := by decide +kernel

theorem decomp : ∀ k, 1 ≤ k → ∃ m r, 1 ≤ r ∧ r ≤ m + 1 ∧ k = T m + r := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact ⟨0, 1, le_rfl, le_rfl, by simp [hk, T]⟩
    · obtain ⟨m, r, h1, h2, rfl⟩ := ih hk
      rcases Nat.lt_or_ge r (m + 1) with h | h
      · exact ⟨m, r + 1, by omega, by omega, by omega⟩
      · refine ⟨m + 1, 1, le_rfl, by omega, ?_⟩
        rw [T_succ]; omega

theorem f_bounds (k : ℕ) (hk : 1 ≤ k) : 1 ≤ f k ∧ f k ≤ k := by
  obtain ⟨m, r, h1, h2, rfl⟩ := decomp k hk
  rw [f_eq m r h1 h2]
  have := le_T m
  omega

theorem B_zero (k : ℕ) : B 0 k = 1 := by rw [B]

theorem B_succ_zero (n : ℕ) : B (n + 1) 0 = 0 := by rw [B]

theorem B_rec (n k : ℕ) (hk : 1 ≤ k) : B (n + 1) k = B (n + 1) (k - f k) + (n + f k) * B n k := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [B]
  congr 2
  omega

theorem B_one (k : ℕ) : B 1 k = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; exact B_succ_zero 0
    · obtain ⟨h1, h2⟩ := f_bounds k hk
      rw [B_rec 0 k hk, ih _ (by omega), B_zero]
      omega

/-- The key identity `B(n+1,k) = B(n+1,k-1) + B(n,k+f k)`. -/
theorem key (n : ℕ) : ∀ k, 1 ≤ k → B (n + 1) k = B (n + 1) (k - 1) + B n (k + f k) := by
  induction n with
  | zero =>
    intro k hk
    rw [B_one, B_one, B_zero]; omega
  | succ n ihn =>
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro hk
      obtain ⟨m, r, h1, h2, rfl⟩ := decomp k hk
      have hf : f (T m + r) = m + 1 := f_eq m r h1 h2
      -- B(n+1, k + M) with M = m + 1
      have hkM : T m + r + f (T m + r) = T (m + 1) + r := by rw [hf, T_succ]; omega
      have hfkM : f (T (m + 1) + r) = m + 2 := f_eq (m + 1) r h1 (by omega)
      have e1 : B (n + 1) (T (m + 1) + r) =
          B (n + 1) (T m + r - 1) + (n + (m + 2)) * B n (T (m + 1) + r) := by
        have hidx : T (m + 1) + r - (m + 2) = T m + r - 1 := by rw [T_succ]; omega
        rw [B_rec n (T (m + 1) + r) (by omega), hfkM, hidx]
      have e2 := ihn (T m + r) hk
      rw [hkM] at e2
      have e3 : B (n + 1 + 1) (T m + r) =
          B (n + 1 + 1) (T m + r - (m + 1)) + (n + 1 + (m + 1)) * B (n + 1) (T m + r) := by
        rw [B_rec (n + 1) _ hk, hf]
      -- claim C
      have C : B (n + 1 + 1) (T m + r - 1) =
          B (n + 1 + 1) (T m + r - (m + 1)) + (n + 1 + m) * B (n + 1) (T m + r - 1) := by
        rcases Nat.lt_or_ge 1 r with hr | hr
        · -- r ≥ 2, so m ≥ 1
          obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
          have ht := T_succ m'
          have hA : T (m' + 1) + r - 1 = T (m' + 1) + (r - 1) := by omega
          have hfA : f (T (m' + 1) + r - 1) = m' + 2 := by
            rw [hA]; exact f_eq _ _ (by omega) (by omega)
          have hK : T (m' + 1) + r - (m' + 1 + 1) = T m' + (r - 1) := by omega
          have hfK : f (T (m' + 1) + r - (m' + 1 + 1)) = m' + 1 := by
            rw [hK]; exact f_eq _ _ (by omega) (by omega)
          have i1 := ihk (T (m' + 1) + r - (m' + 1 + 1)) (by omega) (by omega)
          rw [hfK] at i1
          have hidx : T (m' + 1) + r - (m' + 1 + 1) + (m' + 1) = T (m' + 1) + r - 1 := by omega
          have hidx2 : T (m' + 1) + r - (m' + 1 + 1) - 1 = T (m' + 1) + r - 1 - (m' + 2) := by
            omega
          rw [hidx, hidx2] at i1
          have i2 := B_rec (n + 1) (T (m' + 1) + r - 1) (by omega)
          rw [hfA] at i2
          rw [i2]
          rw [i1]
          ring
        · -- r = 1
          have hr1 : r = 1 := by omega
          subst hr1
          rcases Nat.eq_zero_or_pos m with hm | hm
          · subst hm
            simp [T, B_succ_zero]
          · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            have ht := T_succ m'
            have hfA : f (T (m' + 1) + 1 - 1) = m' + 1 := by
              rw [show T (m' + 1) + 1 - 1 = T m' + (m' + 1) by omega]
              exact f_eq _ _ (by omega) (by omega)
            rw [B_rec (n + 1) _ (by omega), hfA]
            congr 2
            omega
      rw [e3, hkM, e1, C, e2]
      ring

theorem sum_B (n k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), B (n + 1) (i + f i) = B (n + 2) k := by
  induction k with
  | zero => simp [f_zero, B_succ_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, key (n + 1) (k + 1) (by omega)]
    rfl

theorem p_T (m : ℕ) (hm : 1 ≤ m) : ¬ p (T m) := fun h => h m hm rfl

theorem p_between (m j : ℕ) (h1 : T m < j) (h2 : j < T (m + 1)) : p j := by
  intro t ht hj
  change j = T t at hj
  rcases Nat.lt_or_ge m t with h | h
  · have := T_mono (show m + 1 ≤ t by omega); omega
  · have := T_mono h; omega

open Classical in
theorem count_add (x : ℕ) : Nat.count p x + Nat.count (fun j => ¬ p j) x = x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.count_succ, Nat.count_succ]
    by_cases h : p x <;> simp [h] <;> omega

open Classical in
theorem count_not (m : ℕ) : ∀ s, 1 ≤ s → s ≤ m + 1 →
    Nat.count (fun j => ¬ p j) (T m + s) = m := by
  induction m with
  | zero =>
    intro s h1 h2
    have hs : s = 1 := by omega
    subst hs
    have : p 0 := fun t ht h => by
      have := le_T t
      change 0 = T t at h
      omega
    simp [T, Nat.count_succ, this]
  | succ m ihm =>
    intro s h1 h2
    induction s with
    | zero => omega
    | succ s ihs =>
      rcases Nat.eq_zero_or_pos s with hs | hs
      · subst hs
        rw [Nat.count_succ]
        have := ihm (m + 1) (by omega) le_rfl
        rw [show T m + (m + 1) = T (m + 1) by rw [T_succ]; omega] at this
        rw [this, if_pos (p_T _ (by omega))]
      · rw [← add_assoc, Nat.count_succ, ihs hs (by omega)]
        have : p (T (m + 1) + s) := p_between (m + 1) _ (by omega) (by rw [T_succ (m + 1)]; omega)
        simp [this]

open Classical in
theorem nth_p (i : ℕ) : Nat.nth p i = i + f i := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    rw [f_zero]
    have h0 : p 0 := fun t ht h => by
      have := le_T t
      change 0 = T t at h
      omega
    have := Nat.nth_count h0
    simpa using this
  · obtain ⟨m, r, h1, h2, rfl⟩ := decomp i hi
    rw [f_eq m r h1 h2]
    have hx : T m + r + (m + 1) = T (m + 1) + r := by rw [T_succ]; omega
    have hc := count_not (m + 1) r h1 (by omega)
    have hadd := count_add (T (m + 1) + r)
    have hp : p (T (m + 1) + r) := p_between (m + 1) _ (by omega) (by rw [T_succ (m + 1)]; omega)
    have hcount : Nat.count p (T (m + 1) + r) = T m + r := by
      rw [T_succ] at hadd hc ⊢; omega
    have := Nat.nth_count hp
    rw [hcount] at this
    rw [this, hx]

theorem A_zero_eq (k : ℕ) : A 0 k = 1 := rfl

theorem A_succ_eq (n k : ℕ) : A (n + 1) k = ∑ i ∈ Finset.range (k + 1), A n (Nat.nth p i) := rfl

theorem A_succ (n k : ℕ) : A (n + 1) k = A n k + B (n + 1) k := by
  induction n generalizing k with
  | zero =>
    rw [A_succ_eq, B_one]
    simp [A_zero_eq]
    omega
  | succ n ih =>
    rw [A_succ_eq]
    simp only [ih, Finset.sum_add_distrib]
    rw [← A_succ_eq]
    simp only [nth_p]
    rw [sum_B, ih]

end OMA.A127054Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a127054.main := by
  intro n k hn
  obtain ⟨n, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  simpa using OMA.A127054Proof.A_succ n k

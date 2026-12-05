import OMAReductions.R_OeisA166944_conjecture_R2

-- Reduction OeisA166944.conjecture.R2.H2.R2 of step OeisA166944.conjecture.R2.H2
-- Credit: @yuyongsh

/-! For r above the finite prefix, split the odd nonunit increments at a
threshold determined by the exact quota. Telescoping the excess increments
bounds the number of large jumps, leaving a small-jump counting problem.
The finite prefix includes the tight record r=2659. The recurrence, parity
and growth lemmas below are adapted from @MrSeizy's merged R2 (#19450),
which credits @desenyon and Shevelev for the preceding reduction. -/

namespace OMA.R_OeisA166944_conjecture_R2_H2_R2

open OeisA166944
namespace RowlandJumpBudget

theorem step {n : ℕ} (hn : 2 ≤ n) :
    a n = a (n - 1) + (if n % 2 = 0 then n else n - 2).gcd (a (n - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a, Nat.add_sub_cancel]
  split <;> rfl

theorem diff {n : ℕ} (hn : 2 ≤ n) : d n = (if n % 2 = 0 then n else n - 2).gcd (a (n - 1)) := by
  unfold d
  rw [step hn, Nat.add_sub_cancel_left]

theorem growth {n : ℕ} (hn : 2 ≤ n) : a (n - 1) + 1 ≤ a n := by
  by_cases h : n = 2
  · subst n; decide
  have hi : 0 < (if n % 2 = 0 then n else n - 2) := by split <;> omega
  rw [step hn]
  have := Nat.gcd_pos_of_pos_left (a (n - 1)) hi
  omega

theorem offset_mono {n b : ℕ} (hb : 2 ≤ b) (h : b ≤ n) :
    a b + n ≤ a n + b := by
  induction n, h using Nat.le_induction with
  | base => omega
  | succ n hn ih =>
    have := growth (n := n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at this
    omega

theorem parity {n : ℕ} (hn : 2 ≤ n) : a n % 2 = n % 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hstep := step (n := n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have ho : (if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2).gcd (a n) % 2 = 1 := by
      by_contra h
      have he : 2 ∣ (if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2).gcd (a n) := Nat.dvd_of_mod_eq_zero (by omega)
      have h₁ := Nat.mod_eq_zero_of_dvd (he.trans (Nat.gcd_dvd_left ..))
      have h₂ := Nat.mod_eq_zero_of_dvd (he.trans (Nat.gcd_dvd_right ..))
      split at h₁ <;> omega
    omega

/-- The gcd divides the distance of the preceding value from three times
the gcd index. This bounds every term by the line of slope three. -/
theorem upper (n : ℕ) : a n ≤ 3 * n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hs : n < 3
    · interval_cases n <;> decide
    let i := if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2
    let g := i.gcd (a n)
    have hstep : a (n + 1) = a n + g := by simpa [g, i] using step (n := n + 1) (by omega)
    have hx : g ∣ 3 * i := dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) 3
    have ha : g ∣ a n := Nat.gcd_dvd_right ..
    by_cases h : a n < 3 * i
    · have := Nat.le_of_dvd (by omega : 0 < 3 * i - a n) (Nat.dvd_sub hx ha)
      have hi : i ≤ n + 1 := by dsimp [i]; split <;> omega
      omega
    · have par := parity (n := n) (by omega)
      dsimp only [i] at hx h
      split at h <;> rename_i e
      · omega
      · rw [if_neg e] at hx
        have odd : 3 * (n + 1 - 2) < a n := by omega
        have := Nat.le_of_dvd (by omega : 0 < a n - 3 * (n + 1 - 2)) (Nat.dvd_sub ha hx)
        omega

theorem add_diff {n : ℕ} (hn : 2 ≤ n) : a n = a (n - 1) + d n := by
  have := growth hn
  unfold d
  omega

theorem record_values {r : ℕ} (hr : 661 ≤ r) (hd : d (r + 2) = r) :
    a (r + 1) = 2*r ∧ a (r + 2) = 3*r := by
  have hsum := add_diff (n := r+2) (by omega)
  rw [show r+2-1 = r+1 by omega, hd] at hsum
  have hodd := parity (n := r+2) (by omega)
  have hpar := parity (n := r+1) (by omega)
  have hdiv := Nat.gcd_dvd_right (if (r+2)%2 = 0 then r+2 else r+2-2) (a (r+2-1))
  rw [← diff (n := r+2) (by omega), hd, show r+2-1 = r+1 by omega] at hdiv
  obtain ⟨k, hk⟩ := hdiv
  have pos := growth (n := r+1) (by omega)
  have up := upper (r+1)
  have kr : k < 4 := by
    by_contra! h
    have := Nat.mul_le_mul_left r h
    omega
  have rodd : r % 2 = 1 := by omega
  rw [hk, Nat.mul_mod, rodd] at hpar
  simp only [Nat.one_mul, Nat.mod_mod] at hpar
  have keven : k % 2 = 0 := by omega
  have kpos : k ≠ 0 := by
    intro hk0
    rw [hk0, Nat.mul_zero] at hk
    omega
  have hk2 : k = 2 := by omega
  rw [hk2, Nat.mul_comm] at hk
  omega

theorem excess_sum {b e : ℕ} (hb : 2 ≤ b) (he : b ≤ e) :
    (∑ n ∈ Finset.Ioc b e, (d n - 1)) + a b + (e - b) = a e := by
  induction e, he using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ioc_succ_top (by omega : b ≤ n)]
    have hs := add_diff (n := n+1) (by omega)
    have hg := growth (n := n+1) (by omega)
    simp only [Nat.add_sub_cancel] at hs hg
    omega

theorem jump_budget {r : ℕ} (hr : 661 ≤ r) (hd : d (r+2) = r) :
    (∑ n ∈ Finset.Ioc (r+2) (2*r), (d n - 1)) ≤ 2*r+2 := by
  have h := excess_sum (b := r+2) (e := 2*r) (by omega) (by omega)
  rw [(record_values hr hd).2] at h
  have := upper (2*r)
  omega

theorem large_jump_budget {r : ℕ} (hr : 661 ≤ r) (hd : d (r+2) = r) (t : ℕ) :
    t * ((Finset.Ioc (r+2) (2*r)).filter (fun n ↦ t+1 ≤ d n)).card ≤ 2*r+2 := by
  classical
  apply le_trans _ (jump_budget hr hd)
  let s := Finset.Ioc (r+2) (2*r)
  let filtered := s.filter (fun n ↦ t+1 ≤ d n)
  calc
    _ = ∑ _ ∈ filtered, t := by simp [filtered, s, Nat.mul_comm]
    _ ≤ ∑ n ∈ filtered, (d n - 1) := by
      apply Finset.sum_le_sum
      intro n hn
      have ht := (Finset.mem_filter.mp hn).2
      omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (by intros; omega)

end RowlandJumpBudget

open OeisA166944
namespace RowlandSmallJumpSplit

/-- Setting the threshold one above the average excess allowed to h+1
large jumps forces their number to be at most h. -/
theorem large_card_le (r h : ℕ) (hr : 661 ≤ r) (hd : d (r+2) = r) :
    let t := (2*r+2)/(h+1)+1
    ((Finset.Ioc (r+2) (2*r)).filter (fun n ↦ t < d n)).card ≤ h := by
  dsimp only
  let t := (2*r+2)/(h+1)+1
  let s := (Finset.Ioc (r+2) (2*r)).filter (fun n ↦ t < d n)
  change s.card ≤ h
  have budget : t * s.card ≤ 2*r+2 := RowlandJumpBudget.large_jump_budget hr hd t
  have shortage : 2*r+2 < t*(h+1) := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < h+1)).mp
    exact Nat.lt_succ_self _
  by_contra! many
  exact (Nat.not_lt_of_ge budget) (shortage.trans_le (Nat.mul_le_mul_left t many))

/-- At the balanced threshold for quota q it suffices to count odd
nonunit jumps of size at most t. The budget controls all larger jumps. -/
theorem odd_card_le_of_small (r q : ℕ) (hr : 661 ≤ r) (hd : d (r+2) = r) :
    let h := q/2
    let t := (2*r+2)/(h+1)+1
    let s := ((Finset.Ioc (r+2) (2*r)).filter (fun n ↦ 1 < d n)).filter (fun n ↦ n%2 ≠ 0)
    (s.filter (fun n ↦ d n ≤ t)).card ≤ q-h → s.card ≤ q := by
  dsimp only
  let h := q/2
  let t := (2*r+2)/(h+1)+1
  let I := Finset.Ioc (r+2) (2*r)
  let s := (I.filter (fun n ↦ 1 < d n)).filter (fun n ↦ n%2 ≠ 0)
  change (s.filter (fun n ↦ d n ≤ t)).card ≤ q-h → s.card ≤ q
  intro small
  have hl := large_card_le r h hr hd
  change (I.filter (fun n ↦ t < d n)).card ≤ h at hl
  have sub : s.filter (fun n ↦ ¬d n ≤ t) ⊆ I.filter (fun n ↦ t < d n) := by
    intro n hn
    simp only [s, Finset.mem_filter] at hn ⊢
    exact ⟨hn.1.1.1, Nat.lt_of_not_ge hn.2⟩
  have large := (Finset.card_le_card sub).trans hl
  have total := Finset.card_filter_add_card_filter_not (s := s) (fun n ↦ d n ≤ t)
  have hq : h ≤ q := Nat.div_le_self q 2
  omega

end RowlandSmallJumpSplit

open OeisA166944

/-- The finite initial range contains three qualifying values, including
the value 2659 where four odd-index jumps exhaust the quota of four. -/
def H1 : Prop :=
  ∀ r : ℕ, 661 ≤ r → r ≤ 2659 → d (r+2) = r →
    let b := (r-2)/(2*(4*r+1).sqrt)
    (((Finset.Ioc (r+2) (2*r)).filter (fun n ↦ 1 < d n)).filter
      (fun n ↦ n%2 ≠ 0)).card ≤ b-2*b/3

/-- Beyond the finite prefix, only odd-index nonunit jumps at or below
the displayed threshold enter this arithmetic counting condition. -/
def H2 : Prop :=
  ∀ r : ℕ, 2659 < r → d (r+2) = r →
    let b := (r-2)/(2*(4*r+1).sqrt)
    let q := b-2*b/3
    let h := q/2
    let t := (2*r+2)/(h+1)+1
    let s := ((Finset.Ioc (r+2) (2*r)).filter (fun n ↦ 1 < d n)).filter (fun n ↦ n%2 ≠ 0)
    (s.filter (fun n ↦ d n ≤ t)).card ≤ q-h

theorem main : H1 → H2 → OMA.R_OeisA166944_conjecture_R2.H2 := by
  intro initialCases tail r hr hd
  by_cases small : r ≤ 2659
  · exact initialCases r hr small hd
  · let b := (r-2)/(2*(4*r+1).sqrt)
    exact RowlandSmallJumpSplit.odd_card_le_of_small r (b-2*b/3) hr hd
      (tail r (Nat.lt_of_not_ge small) hd)

end OMA.R_OeisA166944_conjecture_R2_H2_R2

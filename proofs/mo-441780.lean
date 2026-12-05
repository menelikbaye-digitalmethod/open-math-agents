import OMAStatements.S_mo_441780
import Mathlib

namespace OMA.W251
open OMA.S_mo_441780

def U (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, 0 => k + U k r 1
  | r+1, j+1 => if j < k then (U k r j + U k r (j+2))/2 else 0

theorem U_zero (k j : ℕ) : U k 0 j = 0 := rfl
theorem U_s0 (k r : ℕ) : U k (r+1) 0 = k + U k r 1 := rfl
theorem U_ss (k r j : ℕ) : U k (r+1) (j+1) = if j < k then (U k r j + U k r (j+2))/2 else 0 := rfl

theorem tri_s (n : ℕ) : tri (n+1) = tri n + (n+1) := rfl

theorem cap_ge (k j : ℕ) (h : k ≤ j) : cap k j = 0 := by
  simp only [cap]; rw [Nat.sub_eq_zero_of_le h]; rfl

theorem U_le_cap (k : ℕ) : ∀ r j, U k r j ≤ cap k j := by
  intro r
  induction r with
  | zero => intro j; simp [U_zero]
  | succ r ih =>
    intro j
    cases j with
    | zero =>
      rw [U_s0]
      have h1 := ih 1
      cases k with
      | zero => rw [cap_ge 0 1 (by omega)] at h1; simp [cap, tri]; omega
      | succ m =>
        simp only [cap] at h1 ⊢
        rw [show m + 1 - 1 = m by omega] at h1
        rw [show m + 1 - 0 = m + 1 by omega, tri_s]
        omega
    | succ j =>
      rw [U_ss]
      split_ifs with hj
      · have h1 := ih j
        have h2 := ih (j+2)
        simp only [cap] at h1 h2 ⊢
        obtain ⟨n, hn⟩ : ∃ n, k - j = n + 1 := ⟨k - j - 1, by omega⟩
        rw [hn] at h1
        rcases n with _ | m
        · rw [show k - (j+1) = 0 by omega]
          rw [show k - (j+2) = 0 by omega] at h2
          simp [tri] at h1 h2 ⊢; omega
        · rw [show k - (j+1) = m + 1 by omega]
          rw [show k - (j+2) = m by omega] at h2
          rw [tri_s, tri_s] at h1
          rw [tri_s]
          omega
      · exact Nat.zero_le _

theorem U_ge (k r j : ℕ) (h : k ≤ j) : U k r j = 0 := by
  have := U_le_cap k r j; rw [cap_ge k j h] at this; omega

theorem valid_U (k T : ℕ) : valid k T (U k) := by
  refine ⟨fun j => rfl, fun r j _ => U_le_cap k r j, fun r _ => by rw [U_s0], ?_⟩
  intro r _ j hj
  rw [U_ss, if_pos hj]
  omega

theorem le_U (k T : ℕ) (F : ℕ → ℕ → ℕ) (hF : valid k T F) : ∀ r ≤ T, ∀ j, F r j ≤ U k r j := by
  intro r
  induction r with
  | zero => intro _ j; rw [hF.1 j]; exact Nat.zero_le _
  | succ r ih =>
    intro hr j
    cases j with
    | zero =>
      rw [U_s0]
      have := hF.2.2.1 r (by omega)
      have := ih (by omega) 1
      omega
    | succ j =>
      rw [U_ss]
      split_ifs with hj
      · have := hF.2.2.2 r (by omega) j hj
        have := ih (by omega) j
        have := ih (by omega) (j+2)
        omega
      · have := hF.2.1 (r+1) (j+1) hr
        rw [cap_ge k (j+1) (by omega)] at this
        omega

theorem cell_eq (k r j : ℕ) : cell k r j = U k (min r (cutoff k)) j := by
  simp only [cell]
  apply IsGreatest.csSup_eq
  refine ⟨⟨U k, valid_U k _, rfl⟩, ?_⟩
  rintro a ⟨F, hF, rfl⟩
  exact le_U k _ F hF _ le_rfl j

theorem U_mono (k : ℕ) : ∀ r j, U k r j ≤ U k (r+1) j := by
  intro r
  induction r with
  | zero => intro j; rw [U_zero]; exact Nat.zero_le _
  | succ r ih =>
    intro j
    cases j with
    | zero => rw [U_s0, U_s0]; have := ih 1; omega
    | succ j =>
      rw [U_ss, U_ss k (r+1)]
      split_ifs
      · have := ih j; have := ih (j+2); omega
      · exact le_rfl

theorem U_step (k r : ℕ) (h : U k r = U k (r+1)) : U k (r+1) = U k (r+2) := by
  funext j
  cases j with
  | zero => rw [U_s0, U_s0, h]
  | succ j => rw [U_ss, U_ss k (r+1), h]

def S (k r : ℕ) : ℕ := ∑ j ∈ Finset.range (k+1), U k r j

theorem S_lt (k r : ℕ) (h : U k r ≠ U k (r+1)) : S k r < S k (r+1) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  have hjk : j < k + 1 := by
    by_contra hc
    exact hj (by rw [U_ge k r j (by omega), U_ge k (r+1) j (by omega)])
  apply Finset.sum_lt_sum (fun i _ => U_mono k r i)
  exact ⟨j, Finset.mem_range.mpr hjk, lt_of_le_of_ne (U_mono k r j) hj⟩

theorem S_grow (k : ℕ) : ∀ r, U k r ≠ U k (r+1) → r + 1 ≤ S k (r+1) := by
  intro r
  induction r with
  | zero => intro h; have := S_lt k 0 h; omega
  | succ r ih =>
    intro h
    have h' : U k r ≠ U k (r+1) := fun e => h (U_step k r e)
    have := ih h'
    have := S_lt k (r+1) h
    omega

theorem S_le (k r : ℕ) : S k r ≤ cutoff k :=
  Finset.sum_le_sum (fun j _ => U_le_cap k r j)

theorem U_fix (k : ℕ) : U k (cutoff k) = U k (cutoff k + 1) := by
  by_contra h
  have := S_grow k _ h
  have := S_le k (cutoff k + 1)
  omega

theorem U_eqs (k : ℕ) : ∀ n, U k (cutoff k + n) = U k (cutoff k + n + 1) := by
  intro n
  induction n with
  | zero => exact U_fix k
  | succ n ih => exact U_step k _ ih

theorem U_stable (k : ℕ) : ∀ n, U k (cutoff k + n) = U k (cutoff k) := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [show cutoff k + (n+1) = cutoff k + n + 1 from rfl, ← U_eqs k n, ih]

theorem cell_U (k r j : ℕ) : cell k r j = U k r j := by
  rw [cell_eq]
  rcases le_total r (cutoff k) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [U_stable k n]

theorem U_cap (k : ℕ) : ∀ j, U k (cutoff k) j = cap k j := by
  have hf := U_fix k
  have h0 : U k (cutoff k) 0 = k + U k (cutoff k) 1 := by
    rw [congrFun hf 0, U_s0]
  have hs : ∀ j, j < k → U k (cutoff k) (j+1) = (U k (cutoff k) j + U k (cutoff k) (j+2))/2 := by
    intro j hj
    rw [congrFun hf (j+1), U_ss, if_pos hj]
  have A : ∀ j, j < k → U k (cutoff k) (j+1) + (k - j) ≤ U k (cutoff k) j := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.zero_add, Nat.sub_zero]; omega
    | succ j ih =>
      intro hj
      show U k (cutoff k) (j+2) + (k - (j+1)) ≤ U k (cutoff k) (j+1)
      have := ih (by omega)
      have := hs j (by omega)
      omega
  have B : ∀ m, m ≤ k → tri m ≤ U k (cutoff k) (k - m) := by
    intro m
    induction m with
    | zero => intro _; simp [tri]
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := A (k - (m+1)) (by omega)
      rw [show k - (m+1) + 1 = k - m by omega, show k - (k - (m+1)) = m + 1 by omega] at h2
      rw [tri_s]
      omega
  intro j
  apply le_antisymm (U_le_cap k _ j)
  rcases le_or_gt j k with h | h
  · have := B (k - j) (by omega)
    rw [show k - (k - j) = j by omega] at this
    simpa [cap] using this
  · rw [cap_ge k j (by omega)]; exact Nat.zero_le _

theorem U_conc (k : ℕ) : ∀ r j, 2 * U k r (j+1) ≤ U k r j + U k r (j+2) := by
  intro r j
  cases r with
  | zero => simp [U_zero]
  | succ r =>
    rw [U_ss]
    split_ifs
    · have := U_mono k r j; have := U_mono k r (j+2); omega
    · omega

theorem U_top (k : ℕ) : ∀ r, U k r 0 ≤ k + U k r 1 := by
  intro r
  cases r with
  | zero => simp [U_zero]
  | succ r => rw [U_s0]; have := U_mono k r 1; omega

def c (k r : ℕ) (y : ℤ) : ℤ := (U k r y.natAbs : ℤ)

theorem c_neg (k r : ℕ) (y : ℤ) : c k r (-y) = c k r y := by simp [c, Int.natAbs_neg]

theorem c_rec (k r : ℕ) (y : ℤ) :
    c k (r+1) y = if y = 0 then (k : ℤ) + c k r 1 else (c k r (y-1) + c k r (y+1))/2 := by
  split_ifs with hy
  · subst hy; simp [c, U_s0]
  · obtain ⟨j, hj⟩ : ∃ j, y.natAbs = j + 1 := ⟨y.natAbs - 1, by omega⟩
    have e : U k r (y-1).natAbs + U k r (y+1).natAbs = U k r j + U k r (j+2) := by
      rcases lt_or_gt_of_ne hy with h | h
      · rw [show (y-1).natAbs = j+2 by omega, show (y+1).natAbs = j by omega]; ring
      · rw [show (y-1).natAbs = j by omega, show (y+1).natAbs = j+2 by omega]
    simp only [c]
    rw [hj, U_ss]
    split_ifs with hk
    · have : ((U k r (y-1).natAbs : ℤ) + U k r (y+1).natAbs) = ((U k r j + U k r (j+2) : ℕ) : ℤ) := by
        rw [← e]; push_cast; ring
      rw [this]; push_cast; omega
    · have h1 := U_ge k r j (by omega)
      have h2 := U_ge k r (j+2) (by omega)
      rw [h1, h2] at e
      omega

def E (M r : ℕ) (q : ℤ) : ℤ :=
  (if 0 ≤ q then (M:ℤ) else 0) + (if -1 ≤ q then (M:ℤ) else 0) + c (M/2) r (q+2) - c (M/2) r q

theorem c_one (k r : ℕ) : c k r (-1) = c k r 1 := c_neg k r 1

theorem under_eq (M : ℕ) : ∀ r (w : ℤ), (under M r w : ℤ) = E M r (2*w - r) := by
  intro r
  induction r with
  | zero =>
    intro w
    simp only [under, E, c, U_zero]
    split_ifs <;> push_cast <;> omega
  | succ r ih =>
    intro w
    have h1 := ih w
    have h2 := ih (w-1)
    show ((under M r w / 2 + (under M r (w-1) + 1) / 2 : ℕ) : ℤ) = _
    obtain ⟨q, hq⟩ : ∃ q : ℤ, q = 2*w - ((r:ℤ)+1) := ⟨_, rfl⟩
    simp only [E] at h1 h2 ⊢
    rw [show 2*w - ((r+1 : ℕ) : ℤ) = q by push_cast; omega, c_rec, c_rec]
    rw [show 2*w - (r:ℤ) + 2 = q + 3 by omega, show 2*w - (r:ℤ) = q + 1 by omega] at h1
    rw [show 2*(w-1) - (r:ℤ) + 2 = q + 1 by omega, show 2*(w-1) - (r:ℤ) = q - 1 by omega] at h2
    rw [show q + 2 - 1 = q + 1 by ring, show q + 2 + 1 = q + 3 by ring]
    have hk : ((M/2 : ℕ) : ℤ) = (M:ℤ)/2 := by omega
    rcases (show q = 0 ∨ q = -2 ∨ (q ≠ 0 ∧ q + 2 ≠ 0) by omega) with h0 | h0 | ⟨h0, h0'⟩
    · subst h0
      have e1 : c (M/2) r (0 - 1) = c (M/2) r (0+1) := by norm_num [c_one]
      have e2 : c (M/2) r 1 = c (M/2) r (0+1) := by norm_num
      simp only [if_true, show (0:ℤ) + 2 ≠ 0 by norm_num, if_false] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> omega
    · subst h0
      have e1 : c (M/2) r (-2 + 3) = c (M/2) r (-2+1) := by norm_num [c_one]
      have e2 : c (M/2) r 1 = c (M/2) r (-2+3) := by norm_num
      simp only [show (-2:ℤ) + 2 = 0 by norm_num, show (-2:ℤ) ≠ 0 by norm_num, if_true,
        if_false] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> omega
    · rw [if_neg h0, if_neg h0']
      split_ifs at h1 h2 ⊢ <;> omega

theorem U_supp (k : ℕ) : ∀ r j, r ≤ j → U k r j = 0 := by
  intro r
  induction r with
  | zero => intro j _; rfl
  | succ r ih =>
    intro j hj
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [U_ss]
    split_ifs
    · rw [ih j (by omega), ih (j+2) (by omega)]
    · rfl

theorem c_supp (k r : ℕ) (y : ℤ) (h : (r:ℤ) ≤ y ∨ y ≤ -(r:ℤ)) : c k r y = 0 := by
  simp only [c]
  rw [U_supp k r y.natAbs (by omega)]
  rfl

theorem ind_eq (a b : ℤ) : (if a ≤ b then (1:ℤ) else 0) = max 0 (min 1 (b - a + 1)) := by
  split_ifs <;> omega

def O (M r : ℕ) (q : ℤ) : ℤ :=
  E M r q + (if -(r:ℤ) ≤ q then 1 else 0) + (if (r:ℤ) ≤ q then 1 else 0)

theorem over_eq (M : ℕ) : ∀ r (w : ℤ), (overdog (M+1) r w : ℤ) = O M r (2*w - r) := by
  intro r
  induction r with
  | zero =>
    intro w
    simp only [overdog, O, E, c, U_zero]
    split_ifs <;> push_cast <;> omega
  | succ r ih =>
    intro w
    have h1 := ih w
    have h2 := ih (w-1)
    show (((overdog (M+1) r w + 1) / 2 + overdog (M+1) r (w-1) / 2 : ℕ) : ℤ) = _
    obtain ⟨q, hq⟩ : ∃ q : ℤ, q = 2*w - ((r:ℤ)+1) := ⟨_, rfl⟩
    simp only [O, E] at h1 h2 ⊢
    rw [show 2*w - ((r+1 : ℕ) : ℤ) = q by push_cast; omega, c_rec, c_rec]
    rw [show 2*w - (r:ℤ) + 2 = q + 3 by omega, show 2*w - (r:ℤ) = q + 1 by omega] at h1
    rw [show 2*(w-1) - (r:ℤ) + 2 = q + 1 by omega, show 2*(w-1) - (r:ℤ) = q - 1 by omega] at h2
    rw [show q + 2 - 1 = q + 1 by ring, show q + 2 + 1 = q + 3 by ring]
    push_cast
    simp only [ind_eq] at h1 h2 ⊢
    have s1 := c_supp (M/2) r (q+3)
    have s2 := c_supp (M/2) r (q+1)
    have s3 := c_supp (M/2) r (q-1)
    have hk : ((M/2 : ℕ) : ℤ) = (M:ℤ)/2 := by omega
    rcases (show q = 0 ∨ q = -2 ∨ (q ≠ 0 ∧ q + 2 ≠ 0) by omega) with h0 | h0 | ⟨h0, h0'⟩
    · subst h0
      have e1 : c (M/2) r (0 - 1) = c (M/2) r (0+1) := by norm_num [c_one]
      have e2 : c (M/2) r 1 = c (M/2) r (0+1) := by norm_num
      simp only [if_true, show (0:ℤ) + 2 ≠ 0 by norm_num, if_false] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> omega
    · subst h0
      have e1 : c (M/2) r (-2 + 3) = c (M/2) r (-2+1) := by norm_num [c_one]
      have e2 : c (M/2) r 1 = c (M/2) r (-2+3) := by norm_num
      simp only [show (-2:ℤ) + 2 = 0 by norm_num, show (-2:ℤ) ≠ 0 by norm_num, if_true,
        if_false] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> omega
    · rw [if_neg h0, if_neg h0']
      split_ifs at h1 h2 ⊢ <;> omega

theorem chips_eq (M r : ℕ) (j : ℤ) : (chips M r j : ℤ) =
    (if j = 0 then (M:ℤ) else 0) + c (M/2) r (j-1) + c (M/2) r (j+1) - 2 * c (M/2) r j := by
  simp only [chips, cell_U, c]
  have hle : 2 * U (M/2) r j.natAbs ≤ (if j = 0 then M else 0) +
      (U (M/2) r (j-1).natAbs + U (M/2) r (j+1).natAbs) := by
    by_cases hj : j = 0
    · subst hj
      have := U_top (M/2) r
      simp
      omega
    · obtain ⟨i, hi⟩ : ∃ i, j.natAbs = i + 1 := ⟨j.natAbs - 1, by omega⟩
      have := U_conc (M/2) r i
      rw [if_neg hj, hi]
      rcases lt_or_gt_of_ne hj with h | h
      · rw [show (j-1).natAbs = i+2 by omega, show (j+1).natAbs = i by omega]; omega
      · rw [show (j-1).natAbs = i by omega, show (j+1).natAbs = i+2 by omega]; omega
  split_ifs at hle ⊢ <;> omega

theorem c_congr (k r : ℕ) {a b : ℤ} (h : a = b) : c k r a = c k r b := by rw [h]

theorem tri_lap (k i : ℕ) : ((tri (k-i) + tri (k-(i+2)) : ℕ) : ℤ) - 2 * tri (k-(i+1)) =
    if i + 1 ≤ k then 1 else 0 := by
  split_ifs with h
  · obtain ⟨n, hn⟩ : ∃ n, k - (i+1) = n := ⟨_, rfl⟩
    rw [hn, show k - i = n + 1 by omega]
    rcases n with _ | m
    · rw [show k - (i+2) = 0 by omega]; simp [tri]
    · rw [show k - (i+2) = m by omega, tri_s, tri_s]; push_cast; ring
  · rw [show k - i = 0 by omega, show k - (i+2) = 0 by omega, show k - (i+1) = 0 by omega]
    simp [tri]

theorem chips_prof (M r : ℕ) (hr : cutoff (M/2) ≤ r) (j : ℤ) : chips M r j = profile M j := by
  have hU : ∀ i, U (M/2) r i = tri (M/2 - i) := by
    intro i
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hr
    rw [U_stable, U_cap]; rfl
  have h := chips_eq M r j
  simp only [c, hU] at h
  have hz : (chips M r j : ℤ) = (profile M j : ℤ) := by
    rw [h]
    simp only [profile]
    by_cases hj : j = 0
    · subst hj
      simp only [if_true]
      norm_num
      rcases Nat.eq_zero_or_pos (M/2) with h0 | h0
      · rw [h0]; simp [tri]; omega
      · obtain ⟨m, hm⟩ : ∃ m, M/2 = m + 1 := ⟨M/2 - 1, by omega⟩
        rw [hm, show m + 1 - 1 = m by omega, tri_s]; push_cast; omega
    · obtain ⟨i, hi⟩ : ∃ i, j.natAbs = i + 1 := ⟨j.natAbs - 1, by omega⟩
      have hl := tri_lap (M/2) i
      rw [if_neg hj, if_neg hj, hi]
      rcases lt_or_gt_of_ne hj with h | h
      · rw [show (j-1).natAbs = i+2 by omega, show (j+1).natAbs = i by omega]
        push_cast at hl ⊢
        split_ifs at hl ⊢ <;> omega
      · rw [show (j-1).natAbs = i by omega, show (j+1).natAbs = i+2 by omega]
        push_cast at hl ⊢
        split_ifs at hl ⊢ <;> omega
  exact_mod_cast hz

end OMA.W251

open OMA.W251 OMA.S_mo_441780 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_441780.main := by
  intro M r w
  have hu1 := under_eq M r w
  have hu2 := under_eq M r (w-1)
  have ho1 := over_eq M r w
  have ho2 := over_eq M r (w-1)
  have hc1 := chips_eq M r (2*w - (r:ℤ) - 1)
  have hc2 := chips_eq M r (2*w - (r:ℤ))
  have hc3 := chips_eq M r (2*w - (r:ℤ) + 1)
  have a1 := c_congr (M/2) r (show 2*(w-1) - (r:ℤ) + 2 = 2*w - r by ring)
  have a2 := c_congr (M/2) r (show 2*(w-1) - (r:ℤ) = 2*w - r - 1 - 1 by ring)
  have a3 := c_congr (M/2) r (show 2*w - (r:ℤ) - 1 + 1 = 2*w - r by ring)
  have a4 := c_congr (M/2) r (show 2*w - (r:ℤ) + 1 - 1 = 2*w - r by ring)
  have a5 := c_congr (M/2) r (show 2*w - (r:ℤ) + 1 + 1 = 2*w - r + 2 by ring)
  simp only [O, E] at hu1 hu2 ho1 ho2
  simp only [ind_eq] at ho1 ho2
  have hT : (OMA.S_mo_441780.under M r w : ℤ) - OMA.S_mo_441780.under M r (w-1) =
      ((row (chips M r) r w : ℕ) : ℤ) := by
    simp only [row]
    push_cast
    split_ifs at hu1 hu2 hc1 hc2 hc3 <;> omega
  have T1 : teams (OMA.S_mo_441780.under M r) w = row (chips M r) r w := by
    have : ((teams (OMA.S_mo_441780.under M r) w : ℕ) : ℤ) = (row (chips M r) r w : ℤ) := by
      simp only [teams]
      omega
    exact_mod_cast this
  have hd1 : (overdog (M+1) r w : ℤ) = OMA.S_mo_441780.under M r w +
      max 0 (min 1 (2 * w - (r:ℤ) - -(r:ℤ) + 1)) + max 0 (min 1 (2 * w - (r:ℤ) - (r:ℤ) + 1)) := by
    rw [ho1, hu1]
  have hd2 : (overdog (M+1) r (w-1) : ℤ) = OMA.S_mo_441780.under M r (w-1) +
      max 0 (min 1 (2 * (w-1) - (r:ℤ) - -(r:ℤ) + 1)) +
      max 0 (min 1 (2 * (w-1) - (r:ℤ) - (r:ℤ) + 1)) := by
    rw [ho2, hu2]
  refine ⟨T1, ?_, ?_⟩
  · have : ((teams (overdog (M+1) r) w : ℕ) : ℤ) =
        ((row (chips M r) r w + (if w = 0 then 1 else 0) + (if w = (r:ℤ) then 1 else 0) : ℕ) : ℤ) := by
      simp only [teams]
      push_cast
      split_ifs <;> omega
    exact_mod_cast this
  · intro hr
    rw [T1]
    have : chips M r = profile M := funext (chips_prof M r hr)
    rw [this]

import OMAStatements.S_oeis_a352322
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.IntervalCases

/-!
# No four consecutive Pell–Niven numbers

Amiram Eldar recorded the conjecture in OEIS A352322. The greedy digit sums
below successive Pell cutoffs form three consecutive blocks. The second is
a copy of the first with counts increased by one, and the third is a copy of
the preceding Pell block with counts increased by two. A two-step induction
reduces each four-term window to a smaller block or one of the seams.
-/

namespace OMA.A352322
open OMA.S_oeis_a352322

theorem pell_rec (k : ℕ) : pell (k + 2) = 2 * pell (k + 1) + pell k := rfl

private theorem pell_pos_succ (k : ℕ) : 0 < pell (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 0 < pell (k + 2)
    rw [pell_rec]
    omega

theorem pell_strictMono : StrictMono pell := by
  apply strictMono_nat_of_lt_succ
  intro k
  cases k with
  | zero => decide
  | succ k =>
    change pell (k + 1) < pell (k + 2)
    rw [pell_rec]
    have h := pell_pos_succ k
    omega

theorem pell_index_le (k : ℕ) : k ≤ pell k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : pell k < pell (k + 1) := pell_strictMono (Nat.lt_succ_self k)
    omega

private theorem largestPell_le (n : ℕ) : largestPell n ≤ n := by
  unfold largestPell
  exact Nat.findGreatest_spec (P := fun k => pell k ≤ n) (Nat.zero_le n) (Nat.zero_le n)

private theorem largestPell_pos {n : ℕ} (h : 0 < n) : 0 < largestPell n := by
  have hk : 1 ≤ Nat.findGreatest (fun k => pell k ≤ n) n :=
    Nat.le_findGreatest h (show pell 1 ≤ n from h)
  unfold largestPell
  exact hk.trans (pell_index_le _)

theorem largestPell_eq_of_interval {k n : ℕ}
    (hlo : pell k ≤ n) (hhi : n < pell (k + 1)) : largestPell n = pell k := by
  unfold largestPell
  congr 1
  apply Nat.findGreatest_eq_iff.2
  refine ⟨(pell_index_le k).trans hlo, fun _ => hlo, ?_⟩
  intro j hj _
  exact not_le_of_gt (hhi.trans_le (pell_strictMono.monotone hj))

private theorem greedyAux_fuel (n fuel₁ fuel₂ : ℕ) (h₁ : n ≤ fuel₁) (h₂ : n ≤ fuel₂) :
    greedyAux fuel₁ n = greedyAux fuel₂ n := by
  induction n using Nat.strongRecOn generalizing fuel₁ fuel₂ with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      cases fuel₁ <;> cases fuel₂ <;> rfl
    · have hs := largestPell_pos (Nat.pos_of_ne_zero hn)
      cases fuel₁ with
      | zero => omega
      | succ fuel₁ =>
        cases fuel₂ with
        | zero => omega
        | succ fuel₂ =>
          simp only [greedyAux, if_neg hn]
          rw [ih (n - largestPell n) (by omega) fuel₁ fuel₂ (by omega) (by omega)]

theorem digit_step {n : ℕ} (hn : 0 < n) :
    pellDigitSum n = 1 + pellDigitSum (n - largestPell n) := by
  cases n with
  | zero => omega
  | succ n =>
    unfold pellDigitSum
    rw [greedyAux]
    simp only [Nat.succ_ne_zero, if_false]
    congr 1
    apply greedyAux_fuel
    · have hs := largestPell_pos hn
      omega
    · exact le_rfl

theorem digit_interval {k n : ℕ} (hk : 0 < k)
    (hlo : pell k ≤ n) (hhi : n < pell (k + 1)) :
    pellDigitSum n = 1 + pellDigitSum (n - pell k) := by
  have hn : 0 < n := hk.trans_le ((pell_index_le _).trans hlo)
  rw [digit_step hn, largestPell_eq_of_interval hlo hhi]

theorem digit_shift {k r : ℕ} (hk : 0 < k) (hhi : pell k + r < pell (k + 1)) :
    pellDigitSum (pell k + r) = 1 + pellDigitSum r := by
  rw [digit_interval hk (Nat.le_add_right _ _) hhi, Nat.add_sub_cancel_left]

theorem digit_double_shift {k r : ℕ} (hk : 0 < k) (hr : r < pell k)
    (hhi : 2 * pell k + r < pell (k + 1)) :
    pellDigitSum (2 * pell k + r) = 2 + pellDigitSum r := by
  have hfirst : pell k + (pell k + r) < pell (k + 1) := by omega
  have hsecond : pell k + r < pell (k + 1) := by omega
  rw [show 2 * pell k + r = pell k + (pell k + r) by omega,
    digit_shift hk hfirst, digit_shift hk hsecond]
  omega

end OMA.A352322

namespace OMA.A352322
open OMA.S_oeis_a352322

private theorem tail_shift {k j : ℕ} (hj : 0 < j) (hjle : j ≤ pell k) :
    pellDigitSum (pell (k + 2) - j) = 2 + pellDigitSum (pell k - j) := by
  have ht : pell k - j < pell k := by omega
  have hk : pell k < pell (k + 1) := pell_strictMono (Nat.lt_succ_self k)
  have hp := pell_rec k
  rw [show pell (k + 2) - j = 2 * pell (k + 1) + (pell k - j) by omega]
  apply digit_double_shift (Nat.zero_lt_succ k) (ht.trans hk)
  change 2 * pell (k + 1) + (pell k - j) < pell (k + 2)
  omega

private theorem digit_tail_offset (j : ℕ) :
    pellDigitSum (pell (j + 3) - 1) = j + 2 ∧
    pellDigitSum (pell (j + 3) - 2) = (if (j + 3) % 2 = 0 then j + 1 else j + 2) ∧
    pellDigitSum (pell (j + 3) - 3) = (if (j + 3) % 2 = 0 then j + 2 else j + 1) := by
  induction j using Nat.twoStepInduction with
  | zero => decide +kernel
  | one => decide +kernel
  | more j ih _ =>
    have hsize : 3 ≤ pell (j + 3) := (show 3 ≤ j + 3 by omega).trans (pell_index_le _)
    obtain ⟨h₁,h₂,h₃⟩ := ih
    change _ ∧ pellDigitSum (pell ((j + 3) + 2) - 2) = _ ∧
      pellDigitSum (pell ((j + 3) + 2) - 3) = _
    rw [tail_shift (k := j + 3) (j := 1) (by decide) (by omega), h₁,
      tail_shift (k := j + 3) (j := 2) (by decide) (by omega), h₂,
      tail_shift (k := j + 3) (j := 3) (by decide) (by omega), h₃]
    by_cases h : (j + 3) % 2 = 0
    · have h' : (j + 2 + 3) % 2 = 0 := by omega
      simp [h, h', Nat.add_comm, Nat.add_left_comm]
    · have h' : (j + 2 + 3) % 2 ≠ 0 := by omega
      simp [h, h', Nat.add_comm, Nat.add_left_comm]

theorem digit_tail (k : ℕ) (hk : 3 ≤ k) :
    pellDigitSum (pell k - 1) = k - 1 ∧
    pellDigitSum (pell k - 2) = (if k % 2 = 0 then k - 2 else k - 1) ∧
    pellDigitSum (pell k - 3) = (if k % 2 = 0 then k - 1 else k - 2) := by
  let j := k - 3
  have he : k = j + 3 := by omega
  rw [he]
  have h₁ : j + 3 - 1 = j + 2 := by omega
  have h₂ : j + 3 - 2 = j + 1 := by omega
  rw [h₁,h₂]
  exact digit_tail_offset j

theorem head_digits :
    pellDigitSum 0 = 0 ∧ pellDigitSum 1 = 1 ∧ pellDigitSum 2 = 1 := by
  decide +kernel

end OMA.A352322

namespace OMA.A352322
open OMA.S_oeis_a352322

/-- The four counts cannot divide consecutive integers, even after a common shift of the counts. -/
def Blocked (a b c d : ℕ) : Prop :=
  ∀ s t : ℕ, ¬ ((t + a) ∣ s ∧ (t + b) ∣ (s + 1) ∧ (t + c) ∣ (s + 2) ∧ (t + d) ∣ (s + 3))

theorem blocked_shift {a b c d : ℕ} (h : Blocked a b c d) (r : ℕ) :
    Blocked (r + a) (r + b) (r + c) (r + d) := by
  intro s t
  simpa only [Nat.add_assoc] using h s (t + r)

private theorem gap {s i j d : ℕ} (hij : i < j) (h : j - i < d)
    (hi : d ∣ s + i) (hj : d ∣ s + j) : False := by
  have hu := Nat.dvd_sub hj hi
  rw [show (s + j) - (s + i) = j - i by omega] at hu
  exact (not_le_of_gt h) (Nat.le_of_dvd (by omega) hu)

private theorem odd_gap {s i j : ℕ} (hij : i < j) (h : (j - i) % 2 = 1)
    (hi : 2 ∣ s + i) (hj : 2 ∣ s + j) : False := by
  have hd := Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hj hi)
  omega

private theorem first_eq (a c d : ℕ) (h : 2 ≤ a) : Blocked a a c d := by
  intro s t ⟨h₁,h₂,_,_⟩
  exact gap (i := 0) (j := 1) (by decide) (by omega) (by simpa using h₁) h₂

private theorem middle_eq (a b d : ℕ) (h : 2 ≤ b) : Blocked a b b d := by
  intro s t ⟨_,h₂,h₃,_⟩
  exact gap (by decide) (by omega) h₂ h₃

private theorem last_eq (a b c : ℕ) (h : 2 ≤ c) : Blocked a b c c := by
  intro s t ⟨_,_,h₃,h₄⟩
  exact gap (by decide) (by omega) h₃ h₄

private theorem first_third_eq (a b d : ℕ) (h : 3 ≤ a) : Blocked a b a d := by
  intro s t ⟨h₁,_,h₃,_⟩
  exact gap (i := 0) (j := 2) (by decide) (by omega) (by simpa using h₁) h₃

private theorem base_zero : Blocked 0 1 1 2 := by
  intro s t ⟨h₁,h₂,h₃,h₄⟩
  by_cases h : t % 2 = 0
  · exact odd_gap (i := 0) (j := 3) (by decide) (by decide)
      (dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) (by simpa using h₁))
      (dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) h₄)
  · exact odd_gap (i := 1) (j := 2) (by decide) (by decide)
      (dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) h₂)
      (dvd_trans (Nat.dvd_of_mod_eq_zero (by omega)) h₃)

private theorem even_seam (k : ℕ) (hk : 3 ≤ k) (he : k % 2 = 0) :
    Blocked (k - 2) (k - 1) 1 2 := by
  intro s t ⟨h₁,h₂,h₃,h₄⟩
  by_cases h : t % 2 = 0
  · exact odd_gap (i := 0) (j := 3) (by decide) (by decide)
      (dvd_trans (Nat.dvd_of_mod_eq_zero (show (t + (k - 2)) % 2 = 0 by omega)) (by simpa using h₁))
      (dvd_trans (Nat.dvd_of_mod_eq_zero (show (t + 2) % 2 = 0 by omega)) h₄)
  · exact odd_gap (i := 1) (j := 2) (by decide) (by decide)
      (dvd_trans (Nat.dvd_of_mod_eq_zero (show (t + (k - 1)) % 2 = 0 by omega)) h₂)
      (dvd_trans (Nat.dvd_of_mod_eq_zero (show (t + 1) % 2 = 0 by omega)) h₃)

theorem blocked_seams (k : ℕ) (hk : 3 ≤ k) :
    Blocked (pellDigitSum (pell k - 3)) (pellDigitSum (pell k - 2)) (pellDigitSum (pell k - 1)) 1 ∧
    Blocked (pellDigitSum (pell k - 2)) (pellDigitSum (pell k - 1)) 1 2 ∧
    Blocked (pellDigitSum (pell k - 1)) 1 2 2 := by
  obtain ⟨h₁,h₂,h₃⟩ := digit_tail k hk
  rw [h₁,h₂,h₃]
  by_cases h : k % 2 = 0
  · rw [if_pos h, if_pos h]
    exact ⟨first_third_eq _ _ _ (by omega), even_seam _ hk h, last_eq _ _ _ (by decide)⟩
  · rw [if_neg h, if_neg h]
    exact ⟨middle_eq _ _ _ (by omega), first_eq _ _ _ (by omega), last_eq _ _ _ (by decide)⟩

theorem blocked_base (i : ℕ) (hi : i + 3 < pell 4) :
    Blocked (pellDigitSum i) (pellDigitSum (i + 1)) (pellDigitSum (i + 2)) (pellDigitSum (i + 3)) := by
  have hb : pell 4 = 12 := rfl
  rw [hb] at hi
  have hbound : i ≤ 8 := by omega
  interval_cases i
  · exact base_zero
  · exact last_eq 1 1 2 (by decide)
  · exact middle_eq 1 2 1 (by decide)
  · exact first_eq 2 1 2 (by decide)
  · exact last_eq 2 1 2 (by decide)
  · exact middle_eq 1 2 3 (by decide)
  · exact first_eq 2 3 3 (by decide)
  · exact middle_eq 2 3 2 (by decide)
  · exact first_eq 3 2 3 (by decide)

end OMA.A352322

namespace OMA.A352322
open OMA.S_oeis_a352322

private def WindowBlocked (i : ℕ) : Prop :=
  Blocked (pellDigitSum i) (pellDigitSum (i + 1)) (pellDigitSum (i + 2)) (pellDigitSum (i + 3))

private theorem window_shift {i j t : ℕ} (h : WindowBlocked j)
    (hd : ∀ u < 4, pellDigitSum (i + u) = t + pellDigitSum (j + u)) : WindowBlocked i := by
  have hd₀ := hd 0 (by decide)
  simp only [Nat.add_zero] at hd₀
  unfold WindowBlocked
  rw [hd₀, hd 1 (by decide), hd 2 (by decide), hd 3 (by decide)]
  exact blocked_shift h t

private theorem seam_window (k base t i : ℕ) (hk : 3 ≤ k) (hs : base ≤ i)
    (hi : i < base + pell k) (hj : base + pell k ≤ i + 3)
    (hL : ∀ j < pell k, pellDigitSum (base + j) = t + pellDigitSum j)
    (hR : ∀ j < 3, pellDigitSum (base + pell k + j) = t + 1 + pellDigitSum j) :
    WindowBlocked i := by
  have hp : 3 ≤ pell k := hk.trans (pell_index_le _)
  obtain ⟨h0,h1,h2⟩ := head_digits
  obtain ⟨hb₃,hb₂,hb₁⟩ := blocked_seams k hk
  have hpart : i = base + (pell k - 3) ∨ i = base + (pell k - 2) ∨ i = base + (pell k - 1) := by omega
  unfold WindowBlocked
  rcases hpart with he | he | he
  · have u₀ : pellDigitSum i = t + pellDigitSum (pell k - 3) := he ▸ hL _ (by omega)
    have u₁ : pellDigitSum (i + 1) = t + pellDigitSum (pell k - 2) := by
      rw [show i + 1 = base + (pell k - 2) by omega]
      exact hL _ (by omega)
    have u₂ : pellDigitSum (i + 2) = t + pellDigitSum (pell k - 1) := by
      rw [show i + 2 = base + (pell k - 1) by omega]
      exact hL _ (by omega)
    have u₃ : pellDigitSum (i + 3) = t + 1 := by
      rw [show i + 3 = base + pell k + 0 by omega, hR 0 (by decide), h0, Nat.add_zero]
    rw [u₀,u₁,u₂,u₃]
    exact blocked_shift hb₃ t
  · have u₀ : pellDigitSum i = t + pellDigitSum (pell k - 2) := he ▸ hL _ (by omega)
    have u₁ : pellDigitSum (i + 1) = t + pellDigitSum (pell k - 1) := by
      rw [show i + 1 = base + (pell k - 1) by omega]
      exact hL _ (by omega)
    have u₂ : pellDigitSum (i + 2) = t + 1 := by
      rw [show i + 2 = base + pell k + 0 by omega, hR 0 (by decide), h0, Nat.add_zero]
    have u₃ : pellDigitSum (i + 3) = t + 2 := by
      rw [show i + 3 = base + pell k + 1 by omega, hR 1 (by decide), h1]
    rw [u₀,u₁,u₂,u₃]
    exact blocked_shift hb₂ t
  · have u₀ : pellDigitSum i = t + pellDigitSum (pell k - 1) := he ▸ hL _ (by omega)
    have u₁ : pellDigitSum (i + 1) = t + 1 := by
      rw [show i + 1 = base + pell k + 0 by omega, hR 0 (by decide), h0, Nat.add_zero]
    have u₂ : pellDigitSum (i + 2) = t + 2 := by
      rw [show i + 2 = base + pell k + 1 by omega, hR 1 (by decide), h1]
    have u₃ : pellDigitSum (i + 3) = t + 2 := by
      rw [show i + 3 = base + pell k + 2 by omega, hR 2 (by decide), h2]
    rw [u₀,u₁,u₂,u₃]
    exact blocked_shift hb₁ t

private theorem window_step (k : ℕ) (hk : 3 ≤ k)
    (small : ∀ i, i + 3 < pell k → WindowBlocked i)
    (large : ∀ i, i + 3 < pell (k + 1) → WindowBlocked i)
    (i : ℕ) (hi : i + 3 < pell (k + 2)) : WindowBlocked i := by
  have hp : 3 ≤ pell k := hk.trans (pell_index_le _)
  have hp' : pell k < pell (k + 1) := pell_strictMono (Nat.lt_succ_self _)
  have hn := pell_rec k
  have middle (j : ℕ) (hj : j < pell (k + 1)) :
      pellDigitSum (pell (k + 1) + j) = 1 + pellDigitSum j := by
    apply digit_shift (Nat.zero_lt_succ k)
    change pell (k + 1) + j < pell (k + 2)
    omega
  have last (j : ℕ) (hj : j < pell k) :
      pellDigitSum (2 * pell (k + 1) + j) = 2 + pellDigitSum j := by
    apply digit_double_shift (Nat.zero_lt_succ k) (hj.trans hp')
    change 2 * pell (k + 1) + j < pell (k + 2)
    omega
  by_cases hwithin : i + 3 < pell (k + 1)
  · exact large i hwithin
  by_cases hfirst : i < pell (k + 1)
  · apply seam_window (k + 1) 0 0 i (by omega) (by omega) (by omega) (by omega)
    · simp
    · intro j hj
      simpa only [Nat.zero_add] using middle j (by omega)
  by_cases hmid : i + 3 < 2 * pell (k + 1)
  · apply window_shift (j := i - pell (k + 1)) (t := 1) (large _ (by omega))
    intro j hj
    rw [show i + j = pell (k + 1) + (i - pell (k + 1) + j) by omega]
    exact middle _ (by omega)
  by_cases hseam : i < 2 * pell (k + 1)
  · apply seam_window (k + 1) (pell (k + 1)) 1 i (by omega) (by omega) (by omega) (by omega) middle
    intro j hj
    rw [show pell (k + 1) + pell (k + 1) + j = 2 * pell (k + 1) + j by omega]
    exact last j (by omega)
  · apply window_shift (j := i - 2 * pell (k + 1)) (t := 2) (small _ (by omega))
    intro j hj
    rw [show i + j = 2 * pell (k + 1) + (i - 2 * pell (k + 1) + j) by omega]
    exact last _ (by omega)

private theorem prefix_blocked (k : ℕ) : ∀ i, i + 3 < pell (k + 3) → WindowBlocked i := by
  induction k using Nat.twoStepInduction with
  | zero =>
    intro i hi
    exact blocked_base i (lt_trans hi (pell_strictMono (show 3 < 4 by decide)))
  | one =>
    exact blocked_base
  | more k h₀ h₁ =>
    exact window_step (k + 3) (by omega) h₀ h₁

theorem pell_no_four :
    ¬ ∃ n : ℕ, PellNiven n ∧ PellNiven (n + 1) ∧ PellNiven (n + 2) ∧ PellNiven (n + 3) := by
  rintro ⟨n, h₀, h₁, h₂, h₃⟩
  have hsz : n + 3 < pell (n + 1 + 3) := (show n + 3 < n + 1 + 3 by omega).trans_le (pell_index_le _)
  have hb := prefix_blocked (n + 1) n hsz
  exact hb n 0 (by simpa only [Nat.zero_add] using And.intro h₀.2 ⟨h₁.2,h₂.2,h₃.2⟩)

end OMA.A352322


theorem OMA.solution : type_of% @OMA.S_oeis_a352322.main :=
  OMA.A352322.pell_no_four

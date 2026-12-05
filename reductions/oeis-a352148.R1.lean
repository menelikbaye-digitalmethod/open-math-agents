import OMAStatements.S_oeis_a352148
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring

/-!
# Triangular numbers whose nonzero decimal digits agree

OEIS A352148 asks whether every index following the first 16 is a power of ten.
Write the positive index as `h * 10^k`, with `h` its decimal core, not divisible
by ten. This file rules out every nontrivial odd core when `5*h < 10^k` and
every even core when `h < 2*10^k`. In particular each fixed nontrivial core
occurs for only finitely many exponents. Only the overlapping-block cases
remain. Their two statements together are equivalent to the catalog assertion.

For odd h the triangular number, after shifting away initial zeros, splits
into decimal blocks 5h and 5h². The corresponding blocks for even h are h/2
and h²/2. When both blocks have digits in {0,d}, removing the common digit
yields decimal 0/1 masks M and hM. Their least nonzero digits force h to end
in 1, excluding even h. In the odd case the common digit is 5, so h and h²
are both 0/1 masks. If h had a second nonzero digit its square would have a
2 at that position. The finite starting count is verified in the kernel.

Source: https://oeis.org/A352148 ; conjecture by Steven Lu, 2022.
The catalog formalization is by @JeremyDevs.
-/

namespace A352148


theorem allowed_zero (d : ℕ) : (∀ x ∈ Nat.digits 10 0, x = 0 ∨ x = d) := by simp

theorem allowed_step (d n : ℕ) : (∀ x ∈ Nat.digits 10 n, x = 0 ∨ x = d) ↔
    (n % 10 = 0 ∨ n % 10 = d) ∧ (∀ x ∈ Nat.digits 10 (n / 10), x = 0 ∨ x = d) := by
  by_cases hn : n = 0
  · simp [hn, allowed_zero]
  simp [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn]

theorem allowed_cons {d r n : ℕ} (hr : r < 10) :
    (∀ x ∈ Nat.digits 10 (r + 10 * n), x = 0 ∨ x = d) ↔ (r = 0 ∨ r = d) ∧ (∀ x ∈ Nat.digits 10 n, x = 0 ∨ x = d) := by
  rw [allowed_step]
  have hm : (r + 10 * n) % 10 = r := by omega
  have hq : (r + 10 * n) / 10 = n := by omega
  rw [hm, hq]

/-- Splitting a decimal at a prescribed power of ten preserves the digit test. -/
theorem allowed_blocks {d l u : ℕ} (k : ℕ) (hl : l < 10 ^ k) :
    (∀ x ∈ Nat.digits 10 (l + 10 ^ k * u), x = 0 ∨ x = d) ↔ (∀ x ∈ Nat.digits 10 l, x = 0 ∨ x = d) ∧ (∀ x ∈ Nat.digits 10 u, x = 0 ∨ x = d) := by
  induction k generalizing l with
  | zero =>
    have : l = 0 := by simpa using hl
    simp [this, allowed_zero]
  | succ k ih =>
    rw [pow_succ] at hl ⊢
    have hl' : l / 10 < 10 ^ k := by omega
    have he : l + 10 ^ k * 10 * u = l % 10 + 10 * (l / 10 + 10 ^ k * u) := by
      calc
        _ = (l % 10 + 10 * (l / 10)) + 10 ^ k * 10 * u := by rw [Nat.mod_add_div]
        _ = _ := by ring
    rw [he, allowed_cons (Nat.mod_lt _ (by decide : 0 < 10)), ih hl', allowed_step d l]
    exact and_assoc.symm

theorem allowed_shift (d n k : ℕ) : (∀ x ∈ Nat.digits 10 (10 ^ k * n), x = 0 ∨ x = d) ↔ (∀ x ∈ Nat.digits 10 n, x = 0 ∨ x = d) := by
  simpa [allowed_zero] using (allowed_blocks (d := d) (l := 0) (u := n) k (by positivity))

/-- Dividing each nonzero digit by its common value gives a decimal 0/1 mask. -/
theorem mask_of_allowed {d n : ℕ} (h : (∀ x ∈ Nat.digits 10 n, x = 0 ∨ x = d)) :
    ∃ m, n = d * m ∧ (∀ x ∈ Nat.digits 10 m, x = 0 ∨ x = 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · exact ⟨0, by simp [hn], allowed_zero _⟩
    obtain ⟨hr, htail⟩ := (allowed_step d n).1 h
    obtain ⟨m, hm, hmask⟩ := ih (n / 10) (Nat.div_lt_self (by omega) (by decide)) htail
    have he := Nat.mod_add_div n 10
    rcases hr with hr | hr
    · refine ⟨0 + 10 * m, ?_, (allowed_cons (by decide : 0 < 10)).2 ⟨Or.inl rfl, hmask⟩⟩
      rw [hm, hr] at he
      simpa [Nat.mul_left_comm] using he.symm
    · refine ⟨1 + 10 * m, ?_, (allowed_cons (by decide : 1 < 10)).2 ⟨Or.inr rfl, hmask⟩⟩
      rw [hr, hm] at he
      rw [← he]
      ring

/-- A nonzero mask and its nonzero last-digit scalar multiple can both be masks
only when the scalar ends in 1. -/
theorem mask_multiplier {h m : ℕ} (hh : h % 10 ≠ 0) (hm : m ≠ 0)
    (h1 : (∀ x ∈ Nat.digits 10 m, x = 0 ∨ x = 1)) (h2 : (∀ x ∈ Nat.digits 10 (h * m), x = 0 ∨ x = 1)) : h % 10 = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨last, tail⟩ := (allowed_step 1 m).1 h1
    rcases last with hz | ho
    · have he : m = 10 * (m / 10) := by omega
      have he' : h * m = 0 + 10 * (h * (m / 10)) := by nth_rw 1 [he]; ring
      rw [he'] at h2
      exact ih (m / 10) (Nat.div_lt_self (by omega) (by decide)) (by omega) tail
        ((allowed_cons (by decide : 0 < 10)).1 h2).2
    · have last' := ((allowed_step 1 (h * m)).1 h2).1
      rw [Nat.mul_mod, ho] at last'
      simpa [hh] using last'

/-- The sole 0/1 decimal integer ending in one whose square is also a 0/1
integer is one. The first further nonzero digit would double in the square. -/
theorem mask_square {h : ℕ} (hu : h % 10 = 1) (h1 : (∀ x ∈ Nat.digits 10 h, x = 0 ∨ x = 1))
    (h2 : (∀ x ∈ Nat.digits 10 (h * h), x = 0 ∨ x = 1)) : h = 1 := by
  obtain ⟨_, ht⟩ := (allowed_step 1 h).1 h1
  obtain ⟨_, ht'⟩ := (allowed_step 1 (h * h)).1 h2
  have he : h = 1 + 10 * (h / 10) := by omega
  have hm : h * h = 1 + 10 * ((h + 1) * (h / 10)) := by
    calc
      h * h = h * (1 + 10 * (h / 10)) := congrArg (h * ·) he
      _ = h + 10 * (h * (h / 10)) := by ring
      _ = _ := by nth_rw 1 [he]; ring
  have hq : (h * h) / 10 = (h + 1) * (h / 10) := by rw [hm]; omega
  rw [hq] at ht'
  by_contra hn
  have hmult := mask_multiplier (h := h + 1) (by omega) (by omega : h / 10 ≠ 0) ht ht'
  omega

end A352148

namespace A352148
open OMA.S_oeis_a352148

/-- The triangular number at a decimal shift, written as two blocks. -/
theorem triangular_shift (h k : ℕ) :
    (h * 10 ^ (k + 1)) * (h * 10 ^ (k + 1) + 1) / 2 =
      10 ^ k * (5 * h + 10 ^ (k + 1) * (h * (5 * h))) := by
  apply Nat.div_eq_of_eq_mul_left (by decide : 0 < 2)
  rw [pow_succ]
  ring

theorem power_mem (k : ℕ) : P (10 ^ k) := by
  cases k with
  | zero => exact ⟨1, by decide⟩
  | succ k =>
    refine ⟨5, ?_⟩
    change (∀ x ∈ Nat.digits 10 ((10 ^ (k + 1)) * (10 ^ (k + 1) + 1) / 2), x = 0 ∨ x = 5)
    have he := triangular_shift 1 k
    simp only [one_mul, mul_one] at he
    rw [he, allowed_shift]
    have hlt : 5 < 10 ^ (k + 1) := by
      rw [pow_succ]
      have hpos : 0 < 10 ^ k := by positivity
      omega
    apply (allowed_blocks (k + 1) hlt).2
    have h5 : (∀ x ∈ Nat.digits 10 5, x = 0 ∨ x = 5) := by rw [allowed_step]; exact ⟨Or.inr rfl, allowed_zero _⟩
    exact ⟨h5, h5⟩

/-- Once the low and high decimal blocks are disjoint, both would have to
have the same permitted digit; their ratio forces the unshifted core to be 1. -/
theorem separated_blocks {h k : ℕ} (hh : h % 10 ≠ 0) (hs : 5 * h < 10 ^ k)
    (hp : P (h * 10 ^ k)) : h = 1 := by
  cases k with
  | zero => simp at hs; omega
  | succ k =>
    obtain ⟨d, hd⟩ := hp
    change (∀ x ∈ Nat.digits 10 ((h * 10 ^ (k + 1)) * (h * 10 ^ (k + 1) + 1) / 2), x = 0 ∨ x = d) at hd
    rw [triangular_shift, allowed_shift, allowed_blocks (k + 1) hs] at hd
    obtain ⟨u, eu, hu⟩ := mask_of_allowed hd.1
    obtain ⟨v, ev, hv⟩ := mask_of_allowed hd.2
    have dh : d ≠ 0 := by intro h0; rw [h0, zero_mul] at eu; omega
    have uh : u ≠ 0 := by intro h0; rw [h0, mul_zero] at eu; omega
    have hvu : v = h * u := by
      apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < d)
      rw [← ev, eu]; ring
    rw [hvu] at hv
    have hlast := mask_multiplier hh uh hu hv
    have dl : d = 5 := by
      have hlast5 := ((allowed_step d (5 * h)).1 hd.1).1
      omega
    subst d
    have uh' : u = h := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5) eu.symm
    subst u
    exact mask_square hlast hu hv

theorem separated_blocks_iff {h k : ℕ} (hh : h % 10 ≠ 0) (hs : 5 * h < 10 ^ k) :
    P (h * 10 ^ k) ↔ h = 1 := by
  refine ⟨separated_blocks hh hs, ?_⟩
  rintro rfl
  simpa using power_mem k

end A352148

namespace A352148
open OMA.S_oeis_a352148

theorem scan_spec (k d n : ℕ) (hn : n < 10 ^ k) :
    (Nat.rec (motive := fun _ => ℕ → Bool) (fun v => v == 0) (fun _ tail v => ((v % 10 == 0) || (v % 10 == d)) && tail (v / 10)) k n) = true ↔ (∀ x ∈ Nat.digits 10 n, x = 0 ∨ x = d) := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, allowed_zero]
  | succ k ih =>
    have hdiv : n / 10 < 10 ^ k := by rw [pow_succ] at hn; omega
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, ih _ hdiv]
    exact (allowed_step d n).symm

theorem smallTest_spec {m : ℕ} (hm : m < 1096) : ((List.range 10).any fun d => (Nat.rec (motive := fun _ => ℕ → Bool) (fun v => v == 0) (fun _ tail v => ((v % 10 == 0) || (v % 10 == d)) && tail (v / 10)) 6 (m * (m + 1) / 2))) = true ↔ P m := by
  have ht : m * (m + 1) / 2 < 10 ^ 6 := by
    have hb := Nat.mul_le_mul (show m ≤ 1095 by omega) (show m + 1 ≤ 1096 by omega)
    omega
  simp only [List.any_eq_true, List.mem_range, scan_spec _ _ _ ht, P]
  constructor
  · rintro ⟨d, -, hd⟩; exact ⟨d, hd⟩
  · rintro ⟨d, hd⟩
    by_cases hb : d < 10
    · exact ⟨d, hb, hd⟩
    · refine ⟨0, by decide, ?_⟩
      intro x hx
      have hdx := hd x hx
      have hxb := Nat.digits_lt_base (by decide : 1 < 10) hx
      omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- The 16 terms up to 1095 are the entire irregular prefix. -/
theorem initial_count [DecidablePred P] : Nat.count P 1096 = 16 := by
  let Q : ℕ → Prop := fun m => ((List.range 10).any fun d => (Nat.rec (motive := fun _ => ℕ → Bool) (fun v => v == 0) (fun _ tail v => ((v % 10 == 0) || (v % 10 == d)) && tail (v / 10)) 6 (m * (m + 1) / 2))) = true
  letI : DecidablePred Q := fun _ => inferInstanceAs (Decidable (_ = true))
  have cert : Nat.count Q 1096 = 16 := by decide +kernel
  rw [← cert, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro m hm
  exact (smallTest_spec (Finset.mem_range.1 hm)).symm

end A352148

namespace A352148
open OMA.S_oeis_a352148

theorem decimal_core {m : ℕ} (hm : m ≠ 0) :
    ∃ h k : ℕ, h % 10 ≠ 0 ∧ m = h * 10 ^ k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hz : m % 10 = 0
    · have he : m = (m / 10) * 10 := by omega
      obtain ⟨h, k, hh, hk⟩ := ih (m / 10) (Nat.div_lt_self (by omega) (by decide)) (by omega)
      exact ⟨h, k+1, hh, by rw [he, hk, pow_succ, Nat.mul_assoc]⟩
    · exact ⟨m, 0, hz, by simp⟩

theorem mem_above_prefix (hr : (∀ h k : ℕ, h % 10 ≠ 0 → h ≠ 1 → 1095 < h * 10 ^ k → 10 ^ k ≤ 5 * h → ¬ OMA.S_oeis_a352148.P (h * 10 ^ k))) {m : ℕ} (hm : 1095 < m) (hp : P m) :
    ∃ k : ℕ, m = 10 ^ k := by
  obtain ⟨h, k, hh, rfl⟩ := decimal_core (by omega : m ≠ 0)
  by_cases hsep : 5 * h < 10 ^ k
  · exact ⟨k, by rw [separated_blocks hh hsep hp, one_mul]⟩
  by_cases he : h = 1
  · exact ⟨k, by simp [he]⟩
  exact (hr h k hh he hm (by omega) hp).elim

private theorem count_gap [DecidablePred P] {a b : ℕ} (hab : a ≤ b)
    (hg : ∀ m, a ≤ m → m < b → ¬ P m) : Nat.count P b = Nat.count P a := by
  apply Nat.le_antisymm _ (Nat.count_monotone P hab)
  by_contra tooBig
  obtain ⟨m, hm, hp⟩ := Nat.exists_of_count_lt_count (by omega : Nat.count P a < Nat.count P b)
  exact hg m hm.1 hm.2 hp

theorem power_rank [DecidablePred P] (hr : (∀ h k : ℕ, h % 10 ≠ 0 → h ≠ 1 → 1095 < h * 10 ^ k → 10 ^ k ≤ 5 * h → ¬ OMA.S_oeis_a352148.P (h * 10 ^ k))) (k : ℕ) :
    Nat.count P (10 ^ (k + 4)) = k + 16 := by
  induction k with
  | zero =>
    change Nat.count P 10000 = 16
    rw [← initial_count]
    apply count_gap (by decide)
    intro m hlo hhi hp
    obtain ⟨j, rfl⟩ := mem_above_prefix hr (by omega) hp
    have hj := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).1 (show 10 ^ j < 10 ^ 4 by exact hhi)
    have hj' := Nat.pow_le_pow_right (by decide : 0 < 10) (show j ≤ 3 by omega)
    omega
  | succ k ih =>
    have hstep : 10 ^ (k + 4) + 1 ≤ 10 ^ (k + 1 + 4) := by
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have gap := count_gap hstep (by
      intro m hlo hhi hp
      have hbase := Nat.pow_le_pow_right (by decide : 0 < 10) (show 4 ≤ k + 4 by omega)
      obtain ⟨j, rfl⟩ := mem_above_prefix hr (by omega) hp
      have lower := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).1
        (show 10 ^ (k + 4) < 10 ^ j by omega)
      have upper := (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).1 hhi
      omega)
    rw [gap, Nat.count_succ, if_pos (power_mem _), ih]

theorem reduction (hr : (∀ h k : ℕ, h % 10 ≠ 0 → h ≠ 1 → 1095 < h * 10 ^ k → 10 ^ k ≤ 5 * h → ¬ OMA.S_oeis_a352148.P (h * 10 ^ k))) :
    ∀ n : ℕ, 17 ≤ n → Nat.nth P (n - 1) = 10 ^ (n - 13) := by
  classical
  intro n hn
  let k := n - 17
  have h1 : n - 1 = k + 16 := by dsimp [k]; omega
  have h2 : n - 13 = k + 4 := by dsimp [k]; omega
  rw [h1, h2, ← power_rank hr k]
  exact Nat.nth_count (power_mem _)

/-- The restricted residual follows back from the catalog assertion. -/
theorem remaining_of_catalog
    (hall : ∀ n : ℕ, 17 ≤ n → Nat.nth P (n - 1) = 10 ^ (n - 13)) : (∀ h k : ℕ, h % 10 ≠ 0 → h ≠ 1 → 1095 < h * 10 ^ k → 10 ^ k ≤ 5 * h → ¬ OMA.S_oeis_a352148.P (h * 10 ^ k)) := by
  classical
  intro h k hh hne hm _ hp
  let m := h * 10 ^ k
  have hbase := Nat.count_monotone P (show 1096 ≤ m by exact hm)
  rw [initial_count] at hbase
  have he := hall (Nat.count P m + 1) (by omega)
  simp only [Nat.add_sub_cancel] at he
  rw [Nat.nth_count (show P m from hp)] at he
  let j := Nat.count P m + 1 - 13
  have heq : h * 10 ^ k = 10 ^ j := he
  have hh' : 1 ≤ h := by omega
  have hp' := Nat.mul_le_mul_right (10 ^ k) hh'
  rw [one_mul, heq] at hp'
  have hkj := (Nat.pow_le_pow_iff_right (by decide : 1 < 10)).1 hp'
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hkj
  rw [ht, pow_add, Nat.mul_comm (10 ^ k)] at heq
  have hn : h = 10 ^ t := Nat.eq_of_mul_eq_mul_right (by positivity) heq
  cases t with
  | zero => exact hne (by simpa using hn)
  | succ t => rw [hn, pow_succ] at hh; simp at hh

end A352148

namespace A352148
open OMA.S_oeis_a352148

/-- For an even decimal core the lower block has length determined by h/2,
which gives a tenfold larger interval of excluded cores. -/
theorem even_core_excluded {h k : ℕ} (hh : h % 10 ≠ 0) (he : h % 2 = 0)
    (hsmall : h < 2 * 10 ^ k) : ¬ P (h * 10 ^ k) := by
  rintro ⟨d, hd⟩
  let u := h / 2
  have hu : h = 2 * u := by dsimp [u]; omega
  have hform : (h * 10 ^ k) * (h * 10 ^ k + 1) / 2 = 10 ^ k * (u + 10 ^ k * (h * u)) := by
    apply Nat.div_eq_of_eq_mul_left (by decide : 0 < 2)
    rw [hu]; ring
  change (∀ x ∈ Nat.digits 10 ((h * 10 ^ k) * (h * 10 ^ k + 1) / 2), x = 0 ∨ x = d) at hd
  have hul : u < 10 ^ k := by omega
  rw [hform, allowed_shift, allowed_blocks k hul] at hd
  obtain ⟨a, ea, ha⟩ := mask_of_allowed hd.1
  obtain ⟨b, eb, hb⟩ := mask_of_allowed hd.2
  have hdpos : 0 < d := by
    by_contra! hz
    have hzero : d = 0 := by omega
    rw [hzero, zero_mul] at ea
    omega
  have hapos : a ≠ 0 := by rintro rfl; simp at ea; omega
  have eqb : b = h * a := by apply Nat.eq_of_mul_eq_mul_left hdpos; rw [← eb, ea]; ring
  rw [eqb] at hb
  have := mask_multiplier hh hapos ha hb
  omega

end A352148

namespace OMA.R_oeis_a352148_R1
open OMA.S_oeis_a352148

/-- Even cores whose triangular-number blocks can overlap. -/
def H1 : Prop := ∀ h k : ℕ, h % 10 ≠ 0 → h % 2 = 0 → 1095 < h * 10 ^ k →
  2 * 10 ^ k ≤ h → ¬ P (h * 10 ^ k)

/-- Odd cores other than one whose triangular-number blocks can overlap. -/
def H2 : Prop := ∀ h k : ℕ, h % 10 ≠ 0 → h % 2 = 1 → h ≠ 1 → 1095 < h * 10 ^ k →
  10 ^ k ≤ 5 * h → ¬ P (h * 10 ^ k)

theorem necessary (hall : type_of% @OMA.S_oeis_a352148.main) : H1 ∧ H2 := by
  have hr := A352148.remaining_of_catalog hall
  constructor
  · intro h k hh he hm hs
    exact hr h k hh (by omega) hm (by omega)
  · intro h k hh _ hne hm hs; exact hr h k hh hne hm hs

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352148.main := by
  intro h1 h2
  apply A352148.reduction
  intro h k hh hne hm hs
  by_cases he : h % 2 = 0
  · by_cases hover : 2 * 10 ^ k ≤ h
    · exact h1 h k hh he hm hover
    · exact A352148.even_core_excluded hh he (by omega)
  · exact h2 h k hh (by omega) hne hm hs

end OMA.R_oeis_a352148_R1

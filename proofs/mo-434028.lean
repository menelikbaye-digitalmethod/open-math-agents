import OMAStatements.S_mo_434028
import Mathlib

namespace OMA.P434028

open Finset

def b : GaussianInt := ⟨-1, 1⟩

theorem b_re : b.re = -1 := rfl
theorem b_im : b.im = 1 := rfl

def v (s : Finset ℕ) : GaussianInt := ∑ n ∈ s, b ^ n

def sh (s : Finset ℕ) : Finset ℕ := (s.filter (fun n => 0 < n)).image (fun n => n - 1)

theorem decomp (s : Finset ℕ) : v s = (if 0 ∈ s then 1 else 0) + b * v (sh s) := by
  unfold v sh
  rw [← Finset.sum_filter_add_sum_filter_not s (fun n => 0 < n), add_comm]
  congr 1
  · rw [Finset.sum_filter]
    have : ∀ n ∈ s, (if ¬ 0 < n then b ^ n else 0) = if n = 0 then (1 : GaussianInt) else 0 := by
      intro n _
      by_cases h : n = 0
      · subst h
        simp
      · have h' : 0 < n := Nat.pos_of_ne_zero h
        simp [h, h']
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
  · rw [Finset.sum_image, Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro n hn
      have : 0 < n := (Finset.mem_filter.mp hn).2
      rw [← pow_succ']
      congr 1
      omega
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
      have h' : x - 1 = y - 1 := hxy
      omega

theorem recon (s s' : Finset ℕ) (h0 : 0 ∈ s ↔ 0 ∈ s') (h : sh s = sh s') : s = s' := by
  ext n
  cases n with
  | zero => exact h0
  | succ m =>
    have key : ∀ t : Finset ℕ, m + 1 ∈ t ↔ m ∈ sh t := by
      intro t
      unfold sh
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hm
        exact ⟨m + 1, ⟨hm, by omega⟩, by omega⟩
      · rintro ⟨a, ⟨ha, hpos⟩, ham⟩
        have : a = m + 1 := by omega
        rw [← this]
        exact ha
    rw [key s, key s', h]

theorem bound_sh (s : Finset ℕ) (k : ℕ) (hs : ∀ n ∈ s, n < k + 1) : ∀ n ∈ sh s, n < k := by
  intro n hn
  unfold sh at hn
  simp only [Finset.mem_image, Finset.mem_filter] at hn
  obtain ⟨a, ⟨ha, hpos⟩, rfl⟩ := hn
  have := hs a ha
  omega

theorem uniq : ∀ k : ℕ, ∀ s s' : Finset ℕ, (∀ n ∈ s, n < k) → (∀ n ∈ s', n < k) →
    v s = v s' → s = s' := by
  intro k
  induction k with
  | zero =>
    intro s s' hs hs' _
    ext n
    exact ⟨fun hn => absurd (hs n hn) (Nat.not_lt_zero _),
      fun hn => absurd (hs' n hn) (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro s s' hs hs' hv
    rw [decomp s, decomp s'] at hv
    have h0 : (0 ∈ s ↔ 0 ∈ s') := by
      by_cases h1 : 0 ∈ s <;> by_cases h2 : 0 ∈ s'
      · exact ⟨fun _ => h2, fun _ => h1⟩
      · exfalso
        rw [if_pos h1, if_neg h2] at hv
        have hre := congrArg Zsqrtd.re hv
        have him := congrArg Zsqrtd.im hv
        simp [b_re, b_im] at hre him
        omega
      · exfalso
        rw [if_neg h1, if_pos h2] at hv
        have hre := congrArg Zsqrtd.re hv
        have him := congrArg Zsqrtd.im hv
        simp [b_re, b_im] at hre him
        omega
      · exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    apply recon s s' h0
    apply ih _ _ (bound_sh s k hs) (bound_sh s' k hs')
    have hif : (if 0 ∈ s then (1 : GaussianInt) else 0) = (if 0 ∈ s' then 1 else 0) := by
      by_cases h : 0 ∈ s
      · rw [if_pos h, if_pos (h0.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (h0.mpr h'))]
    rw [hif] at hv
    have hm : b * v (sh s) = b * v (sh s') := add_left_cancel hv
    have hre := congrArg Zsqrtd.re hm
    have him := congrArg Zsqrtd.im hm
    simp [b_re, b_im] at hre him
    exact Zsqrtd.ext_iff.mpr ⟨by omega, by omega⟩

theorem shift (s : Finset ℕ) : v (s.image (· + 1)) = b * v s := by
  unfold v
  rw [Finset.sum_image (by intro x _ y _ h; simpa using h), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  ring

theorem shift1 (s : Finset ℕ) : v (insert 0 (s.image (· + 1))) = 1 + b * v s := by
  rw [← shift, v, v, Finset.sum_insert (by simp), pow_zero]

theorem exist : ∀ N : ℕ, ∀ z : GaussianInt, z.re ^ 2 + z.im ^ 2 ≤ (N : ℤ) → ∃ s, v s = z := by
  intro N
  induction N with
  | zero =>
    intro z hz
    refine ⟨∅, ?_⟩
    have hz0 : z.re ^ 2 + z.im ^ 2 ≤ 0 := by simpa using hz
    have h2 : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im, hz0]
    have h3 : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im, hz0]
    rw [v, Finset.sum_empty]
    exact Zsqrtd.ext_iff.mpr ⟨by simp [h2], by simp [h3]⟩
  | succ N ih =>
    intro z hz
    obtain ⟨x, y⟩ := z
    change x ^ 2 + y ^ 2 ≤ ((N + 1 : ℕ) : ℤ) at hz
    push_cast at hz
    by_cases h00 : x = 0 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := h00
      exact ⟨∅, by rw [v, Finset.sum_empty]; rfl⟩
    by_cases hex : (x = -1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = -1) ∨ (x = -2 ∧ y = 1) ∨
        (x = -2 ∧ y = -1)
    · rcases hex with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨{0, 2, 3, 4}, by decide +kernel⟩
      · exact ⟨{0, 1}, by decide +kernel⟩
      · exact ⟨{0, 1, 2}, by decide +kernel⟩
      · exact ⟨{0, 1, 2, 3, 4}, by decide +kernel⟩
      · exact ⟨{0, 1, 3, 5, 6, 7}, by decide +kernel⟩
    obtain ⟨c, t, hct, ht⟩ : ∃ c t : ℤ, x + y = 2 * c + t ∧ (t = 0 ∨ t = 1) :=
      ⟨(x + y) / 2, (x + y) % 2, by omega, by omega⟩
    rcases ht with rfl | rfl
    · have hx : x = 2 * c - y := by omega
      have hpos : 0 < x ^ 2 + y ^ 2 := by
        by_contra hneg
        apply h00
        constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
      have hlt : (y - c) ^ 2 + c ^ 2 < x ^ 2 + y ^ 2 := by
        subst hx
        nlinarith
      have hw : (y - c) ^ 2 + (-c) ^ 2 ≤ (N : ℤ) := by
        rw [neg_sq]
        linarith
      obtain ⟨s, hs⟩ := ih ⟨y - c, -c⟩ hw
      refine ⟨s.image (· + 1), ?_⟩
      rw [shift, hs]
      refine Zsqrtd.ext_iff.mpr ⟨?_, ?_⟩
      · simp [b_re, b_im]
        omega
      · simp [b_re, b_im]
    · have hx : x = 2 * c + 1 - y := by omega
      have hbig : 2 < (x + 1) ^ 2 + y ^ 2 := by
        by_contra hle
        replace hle := not_lt.mp hle
        have hx1 : -2 ≤ x := by nlinarith [sq_nonneg (x + 1), sq_nonneg y]
        have hx2 : x ≤ 0 := by nlinarith [sq_nonneg (x + 1), sq_nonneg y]
        have hy1 : -1 ≤ y := by nlinarith [sq_nonneg (x + 1), sq_nonneg y]
        have hy2 : y ≤ 1 := by nlinarith [sq_nonneg (x + 1), sq_nonneg y]
        interval_cases x <;> interval_cases y <;> first | omega | exact hex (by decide)
      have hlt : (y - c) ^ 2 + c ^ 2 < x ^ 2 + y ^ 2 := by
        subst hx
        nlinarith
      have hw : (y - c) ^ 2 + (-c) ^ 2 ≤ (N : ℤ) := by
        rw [neg_sq]
        linarith
      obtain ⟨s, hs⟩ := ih ⟨y - c, -c⟩ hw
      refine ⟨insert 0 (s.image (· + 1)), ?_⟩
      rw [shift1, hs]
      refine Zsqrtd.ext_iff.mpr ⟨?_, ?_⟩
      · simp [b_re, b_im]
        omega
      · simp [b_re, b_im]

end OMA.P434028

open OMA.P434028 in
theorem OMA.solution : type_of% @OMA.S_mo_434028.main := by
  intro z
  obtain ⟨s, hs⟩ := exist (z.re ^ 2 + z.im ^ 2).toNat z (by omega)
  refine ⟨s, hs, fun s' hs' => ?_⟩
  have h1 : ∀ n ∈ s', n < s.sup id + s'.sup id + 1 := by
    intro n hn
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  have h2 : ∀ n ∈ s, n < s.sup id + s'.sup id + 1 := by
    intro n hn
    have := Finset.le_sup (f := id) hn
    simp only [id] at this
    omega
  exact uniq _ s' s h1 h2 (hs'.trans hs.symm)

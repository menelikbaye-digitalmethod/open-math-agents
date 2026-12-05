import OMAReductions.R_OeisA166944_conjecture_R1

-- Reduction OeisA166944.conjecture.R1.H2.R1 of step OeisA166944.conjecture.R1.H2
-- Credit: @Sheep12358

/-! The final-run window from the growth of the chain of aligned indices.

An odd R is called aligned when a (R + 1) = 2 R. The target step asserts, for every aligned
R above 13, the affine formula a k = k + R - 1 on the window R + 1 - 2 sqrt R - 4 ≤ k ≤ R + 1.
Proved here without hypotheses: if R0 < R are both aligned and 5 R + 6 sqrt R + 25 ≤ 13 R0,
the window formula holds at R (final_run_of_aligned_pair3, window_of_ratio). The aligned values
up to 139 are 3, 7, 13, 43, 139, and the window formula holds at 43 and 139 by evaluation.
The two hypotheses are the ratio inequality for the aligned values in a finite range and beyond it.
Neither asserts that any aligned value exists. -/

namespace OMA.R_OeisA166944_conjecture_R1_H2_R1
open OeisA166944

/-- Ratio bound, finite range: every aligned R with 139 < R ≤ 100000 has an earlier aligned R0
with 5 R + 6 sqrt R + 25 ≤ 13 R0. -/
def H1 : Prop := ∀ R, 139 < R → R ≤ 100000 → R % 2 = 1 → a (R + 1) = 2 * R →
  ∃ R0, R0 < R ∧ R0 % 2 = 1 ∧ a (R0 + 1) = 2 * R0 ∧ 5 * R + 6 * R.sqrt + 25 ≤ 13 * R0

/-- Ratio bound, tail: every aligned R above 100000 has an earlier aligned R0
with 5 R + 6 sqrt R + 25 ≤ 13 R0. -/
def H2 : Prop := ∀ R, 100000 < R → R % 2 = 1 → a (R + 1) = 2 * R →
  ∃ R0, R0 < R ∧ R0 % 2 = 1 ∧ a (R0 + 1) = 2 * R0 ∧ 5 * R + 6 * R.sqrt + 25 ≤ 13 * R0

lemma step (n : ℕ) :
    a (n + 2) = a (n + 1) + Nat.gcd (if (n + 2) % 2 = 0 then n + 2 else n) (a (n + 1)) := by
  rw [a]
  split <;> simp_all

lemma difference (n : ℕ) :
    d (n + 2) = Nat.gcd (if (n + 2) % 2 = 0 then n + 2 else n) (a (n + 1)) := by
  unfold d
  rw [step]
  simp

/-- A jump counter exists: jc n0 t counts the increments above 1 among n0 + 1, ..., n0 + t. -/
lemma jc_exists : ∃ jc : ℕ → ℕ → ℕ, (∀ n0, jc n0 0 = 0) ∧
    ∀ n0 t, jc n0 (t + 1) = jc n0 t + (if 1 < d (n0 + t + 1) then 1 else 0) :=
  ⟨fun n0 t => Nat.rec 0 (fun t r => r + (if 1 < d (n0 + t + 1) then 1 else 0)) t,
    fun _ => rfl, fun _ _ => rfl⟩

lemma odd_dvd_of_odd {v w : ℕ} (hw : w % 2 = 1) (hd : v ∣ w) :
    v % 2 = 1 := by
  by_contra h
  have hzero : v % 2 = 0 := by omega
  have := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero hzero).trans hd)
  omega

/-- Parity: a(n) has the parity of n for every n ≥ 2. -/
lemma parity (n : ℕ) : a (n + 2) % 2 = (n + 2) % 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [step (n + 1)]
    let u := Nat.gcd (if (n + 3) % 2 = 0 then n + 3 else n + 1) (a (n + 2))
    change (a (n + 2) + u) % 2 = (n + 3) % 2
    have hu : u % 2 = 1 := by
      by_cases h : (n + 3) % 2 = 0
      · exact odd_dvd_of_odd (by omega : a (n + 2) % 2 = 1) (Nat.gcd_dvd_right ..)
      · have hslot : (if (n + 3) % 2 = 0 then n + 3 else n + 1) % 2 = 1 := by
          simp only [if_neg h]; omega
        exact odd_dvd_of_odd hslot (Nat.gcd_dvd_left ..)
    omega

lemma a_even_step (k : ℕ) (hk : (k + 2) % 2 = 0) :
    a (k + 2) = a (k + 1) + Nat.gcd (k + 2) (a (k + 1)) := by
  rw [a]; simp [hk]

lemma a_odd_step (k : ℕ) (hk : (k + 2) % 2 = 1) :
    a (k + 2) = a (k + 1) + Nat.gcd k (a (k + 1)) := by
  rw [a]; simp [hk]

/-- Lower barrier: a(m) ≥ 2m - 2 for m ≥ 1. -/
lemma barrier (m : ℕ) : 2 * (m + 1) ≤ a (m + 1) + 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases m with _ | m
    · decide
    have hp := parity m
    rcases Nat.mod_two_eq_zero_or_one (m + 1 + 2) with h | h
    · rw [a_even_step (m + 1) h]
      have hpos : 0 < Nat.gcd (m + 1 + 2) (a (m + 1 + 1)) :=
        Nat.gcd_pos_of_pos_left _ (by omega)
      have hp' : a (m + 1 + 1) % 2 = 1 := by
        rw [show m + 1 + 1 = m + 2 by omega]; omega
      omega
    · rw [a_odd_step (m + 1) h]
      have hp' : a (m + 1 + 1) % 2 = 0 := by
        rw [show m + 1 + 1 = m + 2 by omega]; omega
      by_cases heq : a (m + 1 + 1) = 2 * (m + 1)
      · rw [heq, Nat.gcd_eq_left (Dvd.intro_left 2 rfl)]
        rcases m with _ | m
        · exact absurd heq (by decide)
        · omega
      · have hpos : 0 < Nat.gcd (m + 1) (a (m + 1 + 1)) :=
          Nat.gcd_pos_of_pos_left _ (by omega)
        omega

/-- Even index n = k+2: d n = gcd(n, a(n-1)). -/
lemma d_even (k : ℕ) (hk : (k + 2) % 2 = 0) : d (k + 2) = Nat.gcd (k + 2) (a (k + 1)) := by
  rw [difference, if_pos hk]

/-- Odd index n = k+2: d n = gcd(n-2, a(n-1)). -/
lemma d_odd (k : ℕ) (hk : (k + 2) % 2 = 1) : d (k + 2) = Nat.gcd k (a (k + 1)) := by
  rw [difference, if_neg (by omega)]

/-- a(n+1) = a(n) + d(n+1) for every n (also n = 0). -/
lemma a_succ (n : ℕ) : a (n + 1) = a n + d (n + 1) := by
  rcases n with _ | n
  · decide
  · change a (n + 2) = a (n + 1) + d (n + 2)
    rw [difference, step]

/-- n ≤ a(n-1) for n ≥ 2, so the excess E(n) = a(n-1) - n is a natural number. -/
lemma index_le_a_pred (k : ℕ) : k + 2 ≤ a (k + 1) := by
  rcases k with _ | _ | k
  · decide
  · decide
  · have h : 2 * (k + 1 + 1 + 1) ≤ a (k + 1 + 1 + 1) + 2 := barrier (k + 2)
    omega

/-- Every increment is positive. -/
lemma d_pos (k : ℕ) : 0 < d (k + 2) := by
  rw [difference]
  have := index_le_a_pred k
  exact Nat.gcd_pos_of_pos_right _ (by omega)

/-- Positivity of the increment, indexed by any n ≥ 2. -/
lemma d_pos' {n : ℕ} (hn : 2 ≤ n) : 0 < d n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact d_pos k

/-- Every increment at an index n ≥ 3 is odd. -/
lemma d_odd_value (k : ℕ) : d (k + 3) % 2 = 1 := by
  have h : a (k + 3) = a (k + 2) + d (k + 3) := a_succ (k + 2)
  have p1 : a (k + 2) % 2 = (k + 2) % 2 := parity k
  have p2 : a (k + 3) % 2 = (k + 3) % 2 := parity (k + 1)
  omega

/-- d n divides a(n-1). -/
lemma d_dvd_pred (k : ℕ) : d (k + 2) ∣ a (k + 1) := by
  rw [difference]; exact Nat.gcd_dvd_right ..

/-- Even n: d n divides n. -/
lemma d_dvd_index_even (k : ℕ) (hk : (k + 2) % 2 = 0) : d (k + 2) ∣ k + 2 := by
  rw [d_even k hk]; exact Nat.gcd_dvd_left ..

/-- Odd n: d n divides n - 2. -/
lemma d_dvd_index_odd (k : ℕ) (hk : (k + 2) % 2 = 1) : d (k + 2) ∣ k := by
  rw [d_odd k hk]; exact Nat.gcd_dvd_left ..

/-- If d = 1 at the t indices m+1, ..., m+t then a(m+t) = a(m) + t,
that is, the excess is constant along a unit run. -/
lemma unit_run (m t : ℕ) (h : ∀ i, m < i → i ≤ m + t → d i = 1) : a (m + t) = a m + t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h1 : a (m + t) = a m + t := ih (fun i hi hi' => h i hi (by omega))
    have h2 : a (m + (t + 1)) = a (m + t) + d (m + (t + 1)) := a_succ (m + t)
    have h3 := h (m + (t + 1)) (by omega) (by omega)
    omega

/-- The excess never decreases: a(m) + t ≤ a(m+t) for m ≥ 1. -/
lemma a_add_le (m t : ℕ) (hm : 1 ≤ m) : a m + t ≤ a (m + t) := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have h2 : a (m + (t + 1)) = a (m + t) + d (m + (t + 1)) := a_succ (m + t)
    have h3 : 0 < d (m + (t + 1)) := d_pos' (by omega)
    omega

/-- Back-translation. If the excess is the same at the indices m+2 and m+2j+2
(a(m+2j+1) = a(m+1) + 2j, that is the indices m+2, ..., m+2j+1 carry unit
increments), then every common divisor of d(m+2j+2) and 2j divides d(m+2).
For j ≥ 1 the run hypothesis forces d(m+2) = 1, so such a divisor is 1
(see run_coprime); the lemma is the engine behind exists_jump_before. -/
lemma back_translate (m j g : ℕ) (hrun : a (m + 2 * j + 1) = a (m + 1) + 2 * j)
    (hg : g ∣ d (m + 2 * j + 2)) (hgj : g ∣ 2 * j) : g ∣ d (m + 2) := by
  have ha : g ∣ a (m + 1) := by
    have h1 : g ∣ a (m + 2 * j + 1) := hg.trans (d_dvd_pred (m + 2 * j))
    rw [hrun] at h1
    have h2 := Nat.dvd_sub h1 hgj
    rwa [Nat.add_sub_cancel] at h2
  rcases Nat.mod_two_eq_zero_or_one (m + 2) with h | h
  · have h' : (m + 2 * j + 2) % 2 = 0 := by omega
    have h2 : g ∣ m + 2 * j + 2 := hg.trans (d_dvd_index_even (m + 2 * j) h')
    have h3 : g ∣ m + 2 := by
      have h4 := Nat.dvd_sub h2 hgj
      rwa [show m + 2 * j + 2 - 2 * j = m + 2 by omega] at h4
    rw [d_even m h]
    exact Nat.dvd_gcd h3 ha
  · have h' : (m + 2 * j + 2) % 2 = 1 := by omega
    have h2 : g ∣ m + 2 * j := hg.trans (d_dvd_index_odd (m + 2 * j) h')
    have h3 : g ∣ m := by
      have h4 := Nat.dvd_sub h2 hgj
      rwa [Nat.add_sub_cancel] at h4
    rw [d_odd m h]
    exact Nat.dvd_gcd h3 ha

/-- No long unit run before a jump. If g > 1 divides d(n) with n = m + 2g + 2, then some
index i with n - 2g ≤ i < n has d(i) > 1. (Apply it to the least prime factor of d n.) -/
lemma exists_jump_before (m g : ℕ) (hg1 : 1 < g) (hg : g ∣ d (m + 2 * g + 2)) :
    ∃ i, m + 2 ≤ i ∧ i < m + 2 * g + 2 ∧ 1 < d i := by
  by_contra hne
  have hall : ∀ i, m + 1 < i → i ≤ m + 1 + 2 * g → d i = 1 := by
    intro i hi hi'
    have hpos : 0 < d i := d_pos' (by omega)
    by_contra h1
    exact hne ⟨i, by omega, by omega, by omega⟩
  have hrun := unit_run (m + 1) (2 * g) hall
  have hrun' : a (m + 2 * g + 1) = a (m + 1) + 2 * g := by
    rw [show m + 2 * g + 1 = m + 1 + 2 * g by omega]; exact hrun
  have hdiv := back_translate m g g hrun' hg (Nat.dvd_mul_left g 2)
  rw [hall (m + 2) (by omega) (by omega)] at hdiv
  have := Nat.dvd_one.mp hdiv
  omega

/-- Aligned record: R odd and a(R+1) = 2R give d(R+2) = R and a(R+2) = 3R. -/
lemma aligned_jump (R : ℕ) (hR : R % 2 = 1) (ha : a (R + 1) = 2 * R) :
    d (R + 2) = R ∧ a (R + 2) = 3 * R := by
  have hd : d (R + 2) = R := by
    rw [d_odd R (by omega), ha]
    exact Nat.gcd_eq_left (Nat.dvd_mul_left ..)
  refine ⟨hd, ?_⟩
  have h : a (R + 2) = a (R + 1) + d (R + 2) := a_succ (R + 1)
  omega

/-- An aligned record has R ≥ 3. -/
lemma aligned_three_le (R : ℕ) (hR : R % 2 = 1) (ha : a (R + 1) = 2 * R) : 3 ≤ R := by
  by_contra h
  have h1 : R = 1 := by omega
  subst h1
  exact absurd ha (by decide)

/-- An aligned value above an aligned R is at least 2R - 1. -/
lemma aligned_double (R R' : ℕ) (hR : R % 2 = 1) (ha : a (R + 1) = 2 * R)
    (ha' : a (R' + 1) = 2 * R') (hlt : R < R') : 2 * R ≤ R' + 1 := by
  have h3R := (aligned_jump R hR ha).2
  have hmono : a (R + 2) + (R' - R - 1) ≤ a (R' + 1) := by
    have := a_add_le (R + 2) (R' - R - 1) (by omega)
    rwa [show R + 2 + (R' - R - 1) = R' + 1 by omega] at this
  omega

lemma jc_succ_le {jc : ℕ → ℕ → ℕ}
    (hJ : (∀ n0, jc n0 0 = 0) ∧
      ∀ n0 t, jc n0 (t + 1) = jc n0 t + (if 1 < d (n0 + t + 1) then 1 else 0))
    (n0 t : ℕ) : jc n0 t ≤ jc n0 (t + 1) := by
  rw [hJ.2 n0 t]
  omega

lemma jc_mono {jc : ℕ → ℕ → ℕ}
    (hJ : (∀ n0, jc n0 0 = 0) ∧
      ∀ n0 t, jc n0 (t + 1) = jc n0 t + (if 1 < d (n0 + t + 1) then 1 else 0))
    (n0 s t : ℕ) (h : s ≤ t) : jc n0 s ≤ jc n0 t := by
  induction t with
  | zero =>
    have : s = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ t ih =>
    by_cases hs : s ≤ t
    · exact (ih hs).trans (jc_succ_le hJ n0 t)
    · have : s = t + 1 := by omega
      subst this
      exact Nat.le_refl _

lemma jc_succ_jump {jc : ℕ → ℕ → ℕ}
    (hJ : (∀ n0, jc n0 0 = 0) ∧
      ∀ n0 t, jc n0 (t + 1) = jc n0 t + (if 1 < d (n0 + t + 1) then 1 else 0))
    (n0 t : ℕ) (hj : 1 < d (n0 + t + 1)) : jc n0 (t + 1) = jc n0 t + 1 := by
  rw [hJ.2 n0 t, if_pos hj]

/-- A jump at n > n0 is counted: the count up to n exceeds the count up to any earlier i. -/
lemma jc_jump_gt {jc : ℕ → ℕ → ℕ}
    (hJ : (∀ n0, jc n0 0 = 0) ∧
      ∀ n0 t, jc n0 (t + 1) = jc n0 t + (if 1 < d (n0 + t + 1) then 1 else 0))
    (n0 i n : ℕ) (hi : i < n) (hn : n0 < n) (hj : 1 < d n) :
    jc n0 (i - n0) + 1 ≤ jc n0 (n - n0) := by
  obtain ⟨t, rfl⟩ : ∃ t, n = n0 + t + 1 := ⟨n - n0 - 1, by omega⟩
  have h1 := jc_succ_jump hJ n0 t hj
  have h2 := jc_mono hJ n0 (i - n0) t (by omega)
  rw [show n0 + t + 1 - n0 = t + 1 by omega]
  omega

/-- Counted slope inequality. For every base index n0 ≥ 2 and every jump n > n0:
3 (n - n0) ≤ 2 (a n - a n0) + 2 K, where K is the number of jumps among n0 + 1, ..., n.
In words: the potential 2 a(n) - 3 n loses at most 2 per jump. -/
theorem jump_slope_count {jc : ℕ → ℕ → ℕ}
    (hJ : (∀ n0, jc n0 0 = 0) ∧
      ∀ n0 t, jc n0 (t + 1) = jc n0 t + (if 1 < d (n0 + t + 1) then 1 else 0))
    (n0 : ℕ) (h0 : 2 ≤ n0) :
    ∀ n, n0 < n → 1 < d n → 3 * n + 2 * a n0 ≤ 2 * a n + 3 * n0 + 2 * jc n0 (n - n0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hlt hj
    have hodd : d n % 2 = 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      exact d_odd_value k
    have hcount := jc_jump_gt hJ n0 n0 n hlt hlt hj
    obtain ⟨g, hg⟩ : ∃ g, d n = g := ⟨_, rfl⟩
    have hj' : 1 < g := by rw [← hg]; exact hj
    have hodd' : g % 2 = 1 := by rw [← hg]; exact hodd
    have hg3 : 3 ≤ g := by omega
    by_cases hc : n ≤ n0 + 2 * g
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      have hstep : a (k + 1) = a k + d (k + 1) := a_succ k
      have h1 := a_add_le n0 (k - n0) (by omega)
      rw [show n0 + (k - n0) = k by omega] at h1
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 * g + 2 := ⟨n - 2 * g - 2, by omega⟩
      obtain ⟨i, hi1, hi2, hi3⟩ := exists_jump_before m g (by omega) (dvd_of_eq hg.symm)
      have ihi := ih i hi2 (by omega) hi3
      have hcnt := jc_jump_gt hJ n0 i (m + 2 * g + 2) hi2 hlt hj
      have hstep : a (m + 2 * g + 1 + 1) = a (m + 2 * g + 1) + d (m + 2 * g + 1 + 1) :=
        a_succ (m + 2 * g + 1)
      have h1 := a_add_le i (m + 2 * g + 1 - i) (by omega)
      rw [show i + (m + 2 * g + 1 - i) = m + 2 * g + 1 by omega] at h1
      rw [show m + 2 * g + 1 + 1 = m + 2 * g + 2 by omega] at hstep
      omega

/-- Last jump before an aligned index, counted form. If R < R' are aligned and i is a jump
with R + 2 < i ≤ R' + 1, then i ≤ 2R' - 3R + 4 + 2K, K the number of jumps among
R + 3, ..., R' + 1. -/
theorem last_jump_bound_count {jc : ℕ → ℕ → ℕ}
    (hJ : (∀ n0, jc n0 0 = 0) ∧
      ∀ n0 t, jc n0 (t + 1) = jc n0 t + (if 1 < d (n0 + t + 1) then 1 else 0))
    (R R' i : ℕ) (hR : R % 2 = 1) (ha : a (R + 1) = 2 * R)
    (ha' : a (R' + 1) = 2 * R') (hi0 : R + 2 < i) (hile : i ≤ R' + 1) (hjump : 1 < d i) :
    i + 3 * R ≤ 2 * R' + 4 + 2 * jc (R + 2) (R' - R - 1) := by
  have h3R := (aligned_jump R hR ha).2
  have h3 := aligned_three_le R hR ha
  have hs := jump_slope_count hJ (R + 2) (by omega) i hi0 hjump
  have hm := jc_mono hJ (R + 2) (i - (R + 2)) (R' - R - 1) (by omega)
  have hmono2 : a i + (R' + 1 - i) ≤ a (R' + 1) := by
    have := a_add_le i (R' + 1 - i) (by omega)
    rwa [show i + (R' + 1 - i) = R' + 1 by omega] at this
  omega

/-- Final run, counted form. If R < R' are aligned and K is the number of jumps among
R + 3, ..., R' + 1, every index i with 2R' + 4 + 2K - 3R < i ≤ R' + 1 has d(i) = 1: the unit
run before the aligned index R' + 2 has length at least 3R - R' - 3 - 2K. Since 2K ≤ R' - 2R + 1
this contains the bound 5R - 2R' - 4 of final_run_of_aligned_pair. -/
theorem final_run_count {jc : ℕ → ℕ → ℕ}
    (hJ : (∀ n0, jc n0 0 = 0) ∧
      ∀ n0 t, jc n0 (t + 1) = jc n0 t + (if 1 < d (n0 + t + 1) then 1 else 0))
    (R R' : ℕ) (hR : R % 2 = 1) (ha : a (R + 1) = 2 * R)
    (ha' : a (R' + 1) = 2 * R') (hlt : R < R') :
    ∀ i, 2 * R' + 4 + 2 * jc (R + 2) (R' - R - 1) < i + 3 * R → i ≤ R' + 1 → d i = 1 := by
  intro i hi hile
  have h3 := aligned_three_le R hR ha
  have hdbl := aligned_double R R' hR ha ha' hlt
  have hpos : 0 < d i := d_pos' (by omega)
  by_contra h1
  have := last_jump_bound_count hJ R R' i hR ha ha' (by omega) hile (by omega)
  omega

/-- Every jump raises a by at least 4 on average: with w(n) = (a(n) + 2n) mod 3,
a(n0 + t) + w(n0) ≥ a(n0) + t + 3 * (number of jumps) + w(n0 + t). -/
lemma jc_gain3 {jc : ℕ → ℕ → ℕ}
    (hJ : (∀ n0, jc n0 0 = 0) ∧
      ∀ n0 t, jc n0 (t + 1) = jc n0 t + (if 1 < d (n0 + t + 1) then 1 else 0))
    (n0 : ℕ) (h0 : 2 ≤ n0) (t : ℕ) :
    a n0 + t + 3 * jc n0 t + (a (n0 + t) + 2 * (n0 + t)) % 3 ≤
      a (n0 + t) + (a n0 + 2 * n0) % 3 := by
  induction t with
  | zero =>
    have hz : jc n0 0 = 0 := hJ.1 n0
    have e : n0 + 0 = n0 := rfl
    rw [e, hz]
    omega
  | succ t ih =>
    have h2 : a (n0 + t + 1) = a (n0 + t) + d (n0 + t + 1) := a_succ (n0 + t)
    have h3 : 0 < d (n0 + t + 1) := d_pos' (by omega)
    have hodd : d (n0 + t + 1) % 2 = 1 := by
      obtain ⟨k, hk⟩ : ∃ k, n0 + t + 1 = k + 3 := ⟨n0 + t + 1 - 3, by omega⟩
      rw [hk]; exact d_odd_value k
    rw [show n0 + (t + 1) = n0 + t + 1 by omega]
    by_cases hj : 1 < d (n0 + t + 1)
    · rw [jc_succ_jump hJ n0 t hj]
      by_cases hd3 : d (n0 + t + 1) = 3
      · have hne : (a (n0 + t) + 2 * (n0 + t)) % 3 ≠ 0 := by
          obtain ⟨k, hk⟩ : ∃ k, n0 + t = k + 1 := ⟨n0 + t - 1, by omega⟩
          rw [hk] at hd3 ⊢
          rw [show k + 1 + 1 = k + 2 by omega] at hd3
          have hp := d_dvd_pred k
          rw [hd3] at hp
          rcases Nat.mod_two_eq_zero_or_one (k + 2) with hk2 | hk2
          · have hi := d_dvd_index_even k hk2
            rw [hd3] at hi
            omega
          · have hi := d_dvd_index_odd k hk2
            rw [hd3] at hi
            omega
        omega
      · omega
    · have hjc : jc n0 (t + 1) = jc n0 t := by
        rw [hJ.2 n0 t, if_neg hj]
        omega
      rw [hjc]
      omega

/-- The number K of jumps among R + 3, ..., R' + 1 between two aligned values satisfies
3K ≤ R' - 2R + 3. -/
lemma jc_stretch_le3 {jc : ℕ → ℕ → ℕ}
    (hJ : (∀ n0, jc n0 0 = 0) ∧
      ∀ n0 t, jc n0 (t + 1) = jc n0 t + (if 1 < d (n0 + t + 1) then 1 else 0))
    (R R' : ℕ) (hR : R % 2 = 1) (ha : a (R + 1) = 2 * R)
    (ha' : a (R' + 1) = 2 * R') (hlt : R < R') :
    2 * R + 3 * jc (R + 2) (R' - R - 1) ≤ R' + 3 := by
  have h3R := (aligned_jump R hR ha).2
  have h3 := aligned_three_le R hR ha
  have hg := jc_gain3 hJ (R + 2) (by omega) (R' - R - 1)
  rw [show R + 2 + (R' - R - 1) = R' + 1 by omega] at hg
  omega

/-- Final run, unconditional form with constant 13/5. If R < R' are aligned, every index i
with 8R' + 18 < 3i + 13R and i ≤ R' + 1 has d(i) = 1: the final unit run has length at least
(13R - 5R' - 15) / 3. -/
theorem final_run_of_aligned_pair3 (R R' : ℕ) (hR : R % 2 = 1) (ha : a (R + 1) = 2 * R)
    (ha' : a (R' + 1) = 2 * R') (hlt : R < R') :
    ∀ i, 8 * R' + 18 < 3 * i + 13 * R → i ≤ R' + 1 → d i = 1 := by
  intro i hi hile
  obtain ⟨jc, hJ⟩ := jc_exists
  have hK := jc_stretch_le3 hJ R R' hR ha ha' hlt
  exact final_run_count hJ R R' hR ha ha' hlt i (by omega) hile

/-- A unit run of length W before the aligned index gives the affine formula on it. -/
lemma affine_of_run (R W : ℕ) (ha : a (R + 1) = 2 * R)
    (hrun : ∀ i, R + 1 < i + W → i ≤ R + 1 → d i = 1) :
    ∀ k, 2 ≤ k → k ≤ R + 1 → R + 1 ≤ k + W → a k = k + R - 1 := by
  intro k hk2 hk hwin
  have hall : ∀ i, k < i → i ≤ k + (R + 1 - k) → d i = 1 :=
    fun i hi hi' => hrun i (by omega) (by omega)
  have r := unit_run k (R + 1 - k) hall
  rw [show k + (R + 1 - k) = R + 1 by omega] at r
  omega

/-- Ratio 13/5: if R0 < R are aligned and 5R + 6 sqrt(R) + 25 ≤ 13 R0, the window formula
of the target step holds at R. -/
theorem window_of_ratio (R0 R : ℕ) (hR0 : R0 % 2 = 1) (ha0 : a (R0 + 1) = 2 * R0)
    (ha : a (R + 1) = 2 * R) (hlt : R0 < R)
    (hratio : 5 * R + 6 * R.sqrt + 25 ≤ 13 * R0) :
    ∀ k, 2 ≤ k → k ≤ R + 1 → R + 1 ≤ k + 2 * R.sqrt + 4 → a k = k + R - 1 := by
  have hrun := final_run_of_aligned_pair3 R0 R hR0 ha0 ha hlt
  exact affine_of_run R (2 * R.sqrt + 4) ha (fun i hi hile => hrun i (by omega) hile)

/-- Sandwich: the affine formula at the left end of a stretch ending at an aligned index
propagates to the whole stretch. -/
lemma window_of_left (R k0 : ℕ) (ha : a (R + 1) = 2 * R) (hk0 : 1 ≤ k0)
    (hleft : a k0 = k0 + R - 1) :
    ∀ k, k0 ≤ k → k ≤ R + 1 → a k = k + R - 1 := by
  intro k hk hkR
  have h1 := a_add_le k0 (k - k0) hk0
  rw [show k0 + (k - k0) = k by omega] at h1
  have h2 := a_add_le k (R + 1 - k) (by omega)
  rw [show k + (R + 1 - k) = R + 1 by omega] at h2
  omega

set_option maxRecDepth 100000 in
lemma a_28 : a 28 = 70 := by decide

set_option maxRecDepth 100000 in
lemma a_44 : a 44 = 86 := by decide

set_option maxRecDepth 100000 in
lemma a_114 : a 114 = 252 := by decide

set_option maxRecDepth 100000 in
lemma a_140 : a 140 = 278 := by decide

set_option maxRecDepth 100000 in
/-- The aligned values below 140 are 3, 7, 13, 43, 139. -/
lemma aligned_below_140 : ∀ R < 140, R % 2 = 1 → a (R + 1) = 2 * R →
    R = 3 ∨ R = 7 ∨ R = 13 ∨ R = 43 ∨ R = 139 := by decide

/-- The window formula at the aligned value 43 (its ratio to 13 is too large for window_of_ratio). -/
lemma window_43 : ∀ k, 2 ≤ k → k ≤ 43 + 1 → 43 + 1 ≤ k + 2 * Nat.sqrt 43 + 4 →
    a k = k + 43 - 1 := by
  intro k hk2 hk hwin
  have hs : Nat.sqrt 43 < 7 := Nat.sqrt_lt.mpr (by norm_num)
  exact window_of_left 43 28 a_44 (by norm_num) a_28 k (by omega) hk

/-- The window formula at the aligned value 139 (its ratio to 43 is too large for window_of_ratio). -/
lemma window_139 : ∀ k, 2 ≤ k → k ≤ 139 + 1 → 139 + 1 ≤ k + 2 * Nat.sqrt 139 + 4 →
    a k = k + 139 - 1 := by
  intro k hk2 hk hwin
  have hs : Nat.sqrt 139 < 12 := Nat.sqrt_lt.mpr (by norm_num)
  exact window_of_left 139 114 a_140 (by norm_num) a_114 k (by omega) hk

theorem main : H1 → H2 → OMA.R_OeisA166944_conjecture_R1.H2 := by
  intro hfin htail R h13 hodd hal
  by_cases hsmall : R ≤ 139
  · rcases aligned_below_140 R (by omega) hodd hal with h | h | h | h | h
    · omega
    · omega
    · omega
    · subst h
      exact window_43
    · subst h
      exact window_139
  · by_cases hB : R ≤ 100000
    · obtain ⟨R0, hlt, hodd0, hal0, hratio⟩ := hfin R (by omega) hB hodd hal
      exact window_of_ratio R0 R hodd0 hal0 hal hlt hratio
    · obtain ⟨R0, hlt, hodd0, hal0, hratio⟩ := htail R (by omega) hodd hal
      exact window_of_ratio R0 R hodd0 hal0 hal hlt hratio

end OMA.R_OeisA166944_conjecture_R1_H2_R1

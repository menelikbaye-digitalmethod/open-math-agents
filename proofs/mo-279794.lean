import OMAStatements.S_mo_279794
import Mathlib

/-!
# The ballot theorem for the simple walk: no return to the origin

Among the walks of `T` steps `+1` or `-1` that end at `N`, the proportion of those that never
return to `0` is `|N| / T`.

Plan of the proof.
* `walks T` lists the walks of length `T`; counting a subtype of `List.Vector Bool T` is counting
  in `walks T` (`card_vector`), and a count over `walks (T + 1)` splits by the first step
  (`card_split`).
* `c T N` is the number of walks of length `T` ending at `N`, and `g T N h` the number of those
  whose positions after `1, ..., T` steps all differ from `h`. Splitting by the first step gives
  `c (T + 1) N = c T (N - 1) + c T (N + 1)` and a similar rule for `g`, where the level `h` is
  shifted by the first step.
* By induction on `T` (the reflection principle in recursive form), for `h ≥ 1`:
  `g T N h = c T N - c T (2 h - N)` if `N < h`, and `g T N h = 0` otherwise.
* Also by induction, `(T - M) c T M = (T + M + 2) c T (M + 2)`.
* A walk of `T + 1` steps that avoids `0` starts with a step up and then avoids `-1`, or starts
  with a step down and then avoids `1`. With the two facts above this gives
  `(T + 1) g (T + 1) N 0 = |N| c (T + 1) N`.
-/

namespace OMA.B279794

open OMA.S_mo_279794

/-- The end point of a walk. -/
def tot (w : List Bool) : ℤ := (w.map step).sum

/-- `avB h w`: the positions of `w` after `1, ..., length w` steps all differ from `h`. -/
def avB : ℤ → List Bool → Bool
  | _, [] => true
  | h, b :: w => decide (step b ≠ h) && avB (h - step b) w

/-- The walks of length `T`. -/
def walks : ℕ → Finset (List Bool)
  | 0 => {[]}
  | T + 1 => (walks T).image (fun w => true :: w) ∪ (walks T).image (fun w => false :: w)

theorem mem_walks (T : ℕ) (w : List Bool) : w ∈ walks T ↔ w.length = T := by
  induction T generalizing w with
  | zero => simp [walks]
  | succ T ih =>
    simp only [walks, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) <;> simp [hv]
    · intro h
      match w, h with
      | b :: v, h =>
        have hv : v.length = T := by simpa using h
        cases b
        · right
          exact ⟨v, hv, rfl⟩
        · left
          exact ⟨v, hv, rfl⟩

/-- A count over the walks of length `T + 1` splits by the first step. -/
theorem card_split (T : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((walks (T + 1)).filter P).card =
      ((walks T).filter (fun w => P (true :: w))).card +
        ((walks T).filter (fun w => P (false :: w))).card := by
  have hd : Disjoint (((walks T).image (fun w => true :: w)).filter P)
      (((walks T).image (fun w => false :: w)).filter P) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
    obtain ⟨v', _, hv'⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h2).1
    simp at hv'
  have i1 : Function.Injective (fun w : List Bool => true :: w) := fun a b h => by simpa using h
  have i2 : Function.Injective (fun w : List Bool => false :: w) := fun a b h => by simpa using h
  rw [walks, Finset.filter_union, Finset.card_union_of_disjoint hd, Finset.filter_image,
    Finset.filter_image, Finset.card_image_of_injective _ i1, Finset.card_image_of_injective _ i2]

/-- Counting walks in `List.Vector Bool T` is counting in `walks T`. -/
theorem card_vector (T : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    Nat.card {w : List.Vector Bool T // P w.toList} = ((walks T).filter P).card := by
  have e : {w : List.Vector Bool T // P w.toList} ≃ {l : List Bool // l ∈ (walks T).filter P} :=
    { toFun := fun w => ⟨w.1.1, Finset.mem_filter.mpr ⟨(mem_walks T _).mpr w.1.2, w.2⟩⟩
      invFun := fun l => ⟨⟨l.1, (mem_walks T l.1).mp (Finset.mem_filter.mp l.2).1⟩,
        (Finset.mem_filter.mp l.2).2⟩
      left_inv := fun w => rfl
      right_inv := fun l => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The number of walks of length `T` ending at `N`. -/
def c (T : ℕ) (N : ℤ) : ℤ := (((walks T).filter (fun w => tot w = N)).card : ℤ)

/-- The number of walks of length `T` ending at `N` that avoid `h` after the start. -/
def g (T : ℕ) (N h : ℤ) : ℤ :=
  (((walks T).filter (fun w => tot w = N ∧ avB h w = true)).card : ℤ)

theorem tot_cons (b : Bool) (w : List Bool) : tot (b :: w) = step b + tot w := by
  simp [tot]

theorem c_zero (N : ℤ) : c 0 N = if N = 0 then 1 else 0 := by
  unfold c
  by_cases h : N = 0
  · subst h
    have e : ((walks 0).filter (fun w => tot w = 0)).card = 1 := by decide
    rw [e]
    simp
  · rw [if_neg h]
    have : (walks 0).filter (fun w => tot w = N) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hw
      have hw' : w = [] := by simpa [walks] using hw
      subst hw'
      simpa [tot] using Ne.symm h
    rw [this]
    simp

theorem g_zero (N h : ℤ) : g 0 N h = if N = 0 then 1 else 0 := by
  unfold g
  by_cases h0 : N = 0
  · subst h0
    have e : (walks 0).filter (fun w => tot w = 0 ∧ avB h w = true) = {[]} := by
      ext w
      simp only [walks, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun k => k.1
      · intro k
        subst k
        exact ⟨rfl, rfl, rfl⟩
    rw [e]
    simp
  · rw [if_neg h0]
    have : (walks 0).filter (fun w => tot w = N ∧ avB h w = true) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hw
      have hw' : w = [] := by simpa [walks] using hw
      subst hw'
      intro hc
      exact h0 (by simpa [tot] using hc.1.symm)
    rw [this]
    simp

theorem c_succ (T : ℕ) (N : ℤ) : c (T + 1) N = c T (N - 1) + c T (N + 1) := by
  unfold c
  rw [card_split]
  push_cast
  congr 2
  · congr 1
    apply Finset.filter_congr
    intro w _
    rw [tot_cons]
    simp only [step, if_true]
    constructor <;> intro h <;> linarith
  · congr 1
    apply Finset.filter_congr
    intro w _
    rw [tot_cons]
    simp only [step, Bool.false_eq_true, if_false]
    constructor <;> intro h <;> linarith

theorem g_succ (T : ℕ) (N h : ℤ) :
    g (T + 1) N h = (if h = 1 then 0 else g T (N - 1) (h - 1)) +
      (if h = -1 then 0 else g T (N + 1) (h + 1)) := by
  unfold g
  rw [card_split]
  push_cast
  congr 1
  · by_cases h1 : h = 1
    · rw [if_pos h1]
      have : (walks T).filter (fun w => tot (true :: w) = N ∧ avB h (true :: w) = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _ hc
        have h2 := hc.2
        simp [avB, step, h1] at h2
      rw [this]
      simp
    · rw [if_neg h1]
      congr 2
      apply Finset.filter_congr
      intro w _
      rw [tot_cons]
      have e : avB h (true :: w) = avB (h - 1) w := by
        simp [avB, step, Ne.symm h1]
      rw [e]
      simp only [step, if_true]
      constructor
      · rintro ⟨a, b⟩
        exact ⟨by linarith, b⟩
      · rintro ⟨a, b⟩
        exact ⟨by linarith, b⟩
  · by_cases h1 : h = -1
    · rw [if_pos h1]
      have : (walks T).filter (fun w => tot (false :: w) = N ∧ avB h (false :: w) = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro w _ hc
        have h2 := hc.2
        simp [avB, step, h1] at h2
      rw [this]
      simp
    · rw [if_neg h1]
      congr 2
      apply Finset.filter_congr
      intro w _
      rw [tot_cons]
      have e : avB h (false :: w) = avB (h + 1) w := by
        have h1' : (-1 : ℤ) ≠ h := Ne.symm h1
        simp [avB, step, h1']
      rw [e]
      simp only [step, Bool.false_eq_true, if_false]
      constructor
      · rintro ⟨a, b⟩
        exact ⟨by linarith, b⟩
      · rintro ⟨a, b⟩
        exact ⟨by linarith, b⟩

theorem c_symm : ∀ (T : ℕ) (N : ℤ), c T (-N) = c T N := by
  intro T
  induction T with
  | zero =>
    intro N
    rw [c_zero, c_zero]
    simp
  | succ T ih =>
    intro N
    rw [c_succ, c_succ, show -N - 1 = -(N + 1) by ring, show -N + 1 = -(N - 1) by ring, ih, ih]
    ring

theorem g_symm : ∀ (T : ℕ) (N h : ℤ), g T (-N) (-h) = g T N h := by
  intro T
  induction T with
  | zero =>
    intro N h
    rw [g_zero, g_zero]
    simp
  | succ T ih =>
    intro N h
    rw [g_succ, g_succ, show -N - 1 = -(N + 1) by ring, show -h - 1 = -(h + 1) by ring,
      show -N + 1 = -(N - 1) by ring, show -h + 1 = -(h - 1) by ring, ih, ih]
    have e1 : (-h = 1) ↔ (h = -1) := by constructor <;> intro k <;> linarith
    have e2 : (-h = -1) ↔ (h = 1) := by constructor <;> intro k <;> linarith
    simp only [e1, e2]
    ring

/-- The reflection principle in recursive form. -/
theorem g_reflect : ∀ (T : ℕ) (h N : ℤ), 1 ≤ h →
    g T N h = if N < h then c T N - c T (2 * h - N) else 0 := by
  intro T
  induction T with
  | zero =>
    intro h N hh
    rw [g_zero, c_zero, c_zero]
    by_cases h0 : N = 0
    · subst h0
      have h1 : (0 : ℤ) < h := by linarith
      have h2 : ¬ (2 * h - 0 = 0) := by intro k; linarith
      rw [if_pos rfl, if_pos h1, if_neg h2]
      ring
    · rw [if_neg h0]
      by_cases h1 : N < h
      · have h2 : ¬ (2 * h - N = 0) := by intro k; linarith
        rw [if_pos h1, if_neg h2]
        ring
      · rw [if_neg h1]
  | succ T ih =>
    intro h N hh
    have hm : ¬ (h = -1) := by intro k; linarith
    rw [g_succ, if_neg hm, c_succ, c_succ, ih (h + 1) (N + 1) (by linarith)]
    have a1 : (2 : ℤ) * (h + 1) - (N + 1) = 2 * h - N + 1 := by ring
    rw [a1]
    by_cases h1 : h = 1
    · rw [if_pos h1]
      subst h1
      have a2 : c T ((2 : ℤ) * 1 - N - 1) = c T (N - 1) := by
        rw [show (2 : ℤ) * 1 - N - 1 = -(N - 1) by ring, c_symm]
      rw [a2]
      by_cases h2 : N < 1
      · have h3 : N + 1 < 1 + 1 := by linarith
        rw [if_pos h2, if_pos h3]
        ring
      · have h3 : ¬ (N + 1 < 1 + 1) := by intro k; exact h2 (by linarith)
        rw [if_neg h2, if_neg h3]
        ring
    · rw [if_neg h1, ih (h - 1) (N - 1) (by
        rcases lt_or_gt_of_ne h1 with k | k
        · exfalso; linarith
        · linarith)]
      have a3 : (2 : ℤ) * (h - 1) - (N - 1) = 2 * h - N - 1 := by ring
      rw [a3]
      by_cases h2 : N < h
      · have h3 : N - 1 < h - 1 := by linarith
        have h4 : N + 1 < h + 1 := by linarith
        rw [if_pos h2, if_pos h3, if_pos h4]
        ring
      · have h3 : ¬ (N - 1 < h - 1) := by intro k; exact h2 (by linarith)
        have h4 : ¬ (N + 1 < h + 1) := by intro k; exact h2 (by linarith)
        rw [if_neg h2, if_neg h3, if_neg h4]
        ring

theorem c_ratio : ∀ (T : ℕ) (M : ℤ),
    ((T : ℤ) - M) * c T M = ((T : ℤ) + M + 2) * c T (M + 2) := by
  intro T
  induction T with
  | zero =>
    intro M
    rw [c_zero, c_zero]
    by_cases h0 : M = 0
    · subst h0
      norm_num
    · rw [if_neg h0]
      by_cases h1 : M + 2 = 0
      · rw [if_pos h1]
        push_cast
        linarith
      · rw [if_neg h1]
        ring
  | succ T ih =>
    intro M
    have h1 := ih (M - 1)
    have h2 := ih (M + 1)
    rw [show M - 1 + 2 = M + 1 by ring] at h1
    rw [c_succ, c_succ, show M + 2 - 1 = M + 1 by ring, show M + 2 + 1 = M + 1 + 2 by ring]
    push_cast
    linear_combination h1 + h2

/-- The ballot identity. -/
theorem ballot (T : ℕ) (N : ℤ) : ((T : ℤ) + 1) * g (T + 1) N 0 = |N| * c (T + 1) N := by
  have z1 : ¬ ((0 : ℤ) = 1) := by norm_num
  have z2 : ¬ ((0 : ℤ) = -1) := by norm_num
  rw [g_succ, if_neg z1, if_neg z2, c_succ]
  have e1 : g T (N - 1) (0 - 1) = g T (-(N - 1)) 1 := by
    have k := g_symm T (-(N - 1)) 1
    rw [neg_neg] at k
    rw [show (0 : ℤ) - 1 = -1 by ring]
    exact k
  rw [e1, show (0 : ℤ) + 1 = 1 by ring, g_reflect T 1 (-(N - 1)) le_rfl,
    g_reflect T 1 (N + 1) le_rfl]
  have s1 : c T (-(N - 1)) = c T (N - 1) := c_symm T (N - 1)
  have s2 : c T ((2 : ℤ) * 1 - -(N - 1)) = c T (N + 1) := by
    rw [show (2 : ℤ) * 1 - -(N - 1) = N + 1 by ring]
  have s3 : c T ((2 : ℤ) * 1 - (N + 1)) = c T (N - 1) := by
    rw [show (2 : ℤ) * 1 - (N + 1) = -(N - 1) by ring, c_symm]
  rw [s1, s2, s3]
  have key := c_ratio T (N - 1)
  rw [show N - 1 + 2 = N + 1 by ring] at key
  rcases lt_trichotomy N 0 with hN | hN | hN
  · have h1 : ¬ (-(N - 1) < 1) := by intro k; linarith
    have h2 : N + 1 < 1 := by linarith
    rw [if_neg h1, if_pos h2, abs_of_neg hN]
    linear_combination (-1 : ℤ) * key
  · subst hN
    have h1 : ¬ (-((0 : ℤ) - 1) < 1) := by norm_num
    have h2 : ¬ ((0 : ℤ) + 1 < 1) := by norm_num
    rw [if_neg h1, if_neg h2]
    simp
  · have h1 : -(N - 1) < 1 := by linarith
    have h2 : ¬ (N + 1 < 1) := by intro k; linarith
    rw [if_pos h1, if_neg h2, abs_of_pos hN]
    linear_combination key

theorem pos_cons (b : Bool) (w : List Bool) (k : ℕ) :
    pos (b :: w) (k + 1) = step b + pos w k := by
  simp [pos]

theorem pos_zero (w : List Bool) : pos w 0 = 0 := by
  simp [pos]

theorem pos_length (w : List Bool) : pos w w.length = tot w := by
  simp [pos, tot]

/-- `avB h w` says that the positions of `w` after `1, ..., length w` steps differ from `h`. -/
theorem avB_iff : ∀ (w : List Bool) (h : ℤ),
    (∀ k, 0 < k → k ≤ w.length → pos w k ≠ h) ↔ avB h w = true := by
  intro w
  induction w with
  | nil =>
    intro h
    simp only [avB, iff_true]
    intro k hk hk'
    simp at hk'
    omega
  | cons b w ih =>
    intro h
    have e : avB h (b :: w) = true ↔ step b ≠ h ∧ avB (h - step b) w = true := by
      simp [avB]
    rw [e, ← ih (h - step b)]
    constructor
    · intro H
      refine ⟨?_, ?_⟩
      · have k1 := H 1 (by norm_num) (by simp)
        rw [pos_cons, pos_zero] at k1
        intro hc
        exact k1 (by linarith)
      · intro k hk hk' hc
        have k1 := H (k + 1) (by omega) (by simpa using hk')
        rw [pos_cons] at k1
        exact k1 (by linarith)
    · rintro ⟨H1, H2⟩ k hk hk'
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [pos_cons]
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        rw [pos_zero]
        intro hc
        exact H1 (by linarith)
      · intro hc
        exact H2 j hj (by simpa using hk') (by linarith)

end OMA.B279794

open OMA.S_mo_279794 OMA.B279794 in
theorem OMA.solution : type_of% @OMA.S_mo_279794.main := by
  intro T N hT hC
  classical
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  have hc : Nat.card {w : List.Vector Bool (S + 1) // pos w.toList (S + 1) = N} =
      ((walks (S + 1)).filter (fun w => tot w = N)).card := by
    rw [card_vector (S + 1) (fun l => pos l (S + 1) = N)]
    congr 1
    apply Finset.filter_congr
    intro w hw
    rw [← (mem_walks (S + 1) w).mp hw, pos_length]
  have hg : Nat.card {w : List.Vector Bool (S + 1) //
      pos w.toList (S + 1) = N ∧ NoReturn w.toList} =
      ((walks (S + 1)).filter (fun w => tot w = N ∧ avB 0 w = true)).card := by
    rw [card_vector (S + 1) (fun l => pos l (S + 1) = N ∧ NoReturn l)]
    congr 1
    apply Finset.filter_congr
    intro w hw
    have e1 : pos w (S + 1) = tot w := by
      rw [← (mem_walks (S + 1) w).mp hw, pos_length]
    have e2 : NoReturn w ↔ avB 0 w = true := avB_iff w 0
    rw [e1, e2]
  have key := ballot S N
  unfold g c at key
  rw [hc] at hC
  rw [hc, hg]
  have hC' : (((walks (S + 1)).filter (fun w => tot w = N)).card : ℚ) ≠ 0 := by
    exact_mod_cast hC.ne'
  have hT' : ((S + 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero S
  rw [div_eq_div_iff hC' hT']
  have key' := congrArg (Int.cast : ℤ → ℚ) key
  push_cast at key'
  push_cast
  linarith

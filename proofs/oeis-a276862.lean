import OMAStatements.S_oeis_a276862
import Mathlib

/-! Proof of the A276862 conjectures (A097509 by a Beatty count; A245219 via the orbit run ends,
alternating comparison of reversed continued fractions, Pell record minima of fract(m sqrt 2)). -/

namespace OMA.P276862

/-- shift of a digit sequence -/
def sh (w : ℕ → ℕ) : ℕ → ℕ := fun i => w (i + 1)

/-- G K w t = [w 0; w 1, ..., w (K-1), t] -/
noncomputable def G : ℕ → (ℕ → ℕ) → ℝ → ℝ
  | 0, _, t => t
  | K + 1, w, t => (w 0 : ℝ) + 1 / G K (sh w) t

lemma G_zero (w : ℕ → ℕ) (t : ℝ) : G 0 w t = t := rfl
lemma G_succ (K : ℕ) (w : ℕ → ℕ) (t : ℝ) : G (K + 1) w t = (w 0 : ℝ) + 1 / G K (sh w) t := rfl

lemma G_pos (K : ℕ) : ∀ (w : ℕ → ℕ) (t : ℝ), 0 < t → 0 < G K w t := by
  induction K with
  | zero => intro w t ht; simpa [G] using ht
  | succ K ih =>
    intro w t ht
    rw [G_succ]
    have := ih (sh w) t ht
    positivity

lemma G_ge (K : ℕ) : ∀ (w : ℕ → ℕ) (t : ℝ), 1 ≤ t → (∀ i, 1 ≤ w i) → 1 ≤ G K w t := by
  induction K with
  | zero => intro w t ht _; simpa [G] using ht
  | succ K ih =>
    intro w t ht hw
    rw [G_succ]
    have h1 := ih (sh w) t ht (fun i => hw (i + 1))
    have h2 : (1 : ℝ) ≤ w 0 := by exact_mod_cast hw 0
    have h3 : 0 < 1 / G K (sh w) t := by positivity
    linarith

lemma G_mono (K : ℕ) : ∀ (w : ℕ → ℕ) (s t : ℝ), 0 < s → s < t →
    (Even K → G K w s < G K w t) ∧ (¬ Even K → G K w t < G K w s) := by
  induction K with
  | zero => intro w s t _ hst; simp [G, hst]
  | succ K ih =>
    intro w s t hs hst
    have ht : 0 < t := hs.trans hst
    obtain ⟨h1, h2⟩ := ih (sh w) s t hs hst
    have ps := G_pos K (sh w) s hs
    have pt := G_pos K (sh w) t ht
    rw [G_succ, G_succ]
    constructor
    · intro he
      have : ¬ Even K := by rw [Nat.even_add_one] at he; exact he
      have := h2 this
      have : 1 / G K (sh w) s < 1 / G K (sh w) t := one_div_lt_one_div_of_lt pt this
      linarith
    · intro he
      have : Even K := by rw [Nat.even_add_one] at he; push Not at he; exact he
      have := h1 this
      have : 1 / G K (sh w) t < 1 / G K (sh w) s := one_div_lt_one_div_of_lt ps this
      linarith

lemma G_append (K : ℕ) : ∀ (w : ℕ → ℕ) (t : ℝ), G K w ((w K : ℝ) + 1 / t) = G (K + 1) w t := by
  induction K with
  | zero => intro w t; simp [G]
  | succ K ih =>
    intro w t
    rw [G_succ, G_succ (K + 1)]
    have := ih (sh w) t
    simp only [sh] at this ⊢
    rw [this]

lemma G_add (a : ℕ) : ∀ (n : ℕ) (w : ℕ → ℕ) (t : ℝ),
    G (a + n) w t = G a w (G n (fun i => w (a + i)) t) := by
  induction a with
  | zero => intro n w t; simp [G]
  | succ a ih =>
    intro n w t
    rw [show a + 1 + n = (a + n) + 1 by omega, G_succ, G_succ, ih]
    have : (fun i => sh w (a + i)) = (fun i => w (a + 1 + i)) := by
      funext i; simp only [sh]; congr 1; omega
    rw [this]

lemma G_congr (n : ℕ) : ∀ (m m' : ℕ → ℕ) (t : ℝ), (∀ i < n, m i = m' i) → G n m t = G n m' t := by
  induction n with
  | zero => intro m m' t _; rfl
  | succ n ih =>
    intro m m' t h
    rw [G_succ, G_succ, h 0 (by omega), ih (sh m) (sh m') t (fun i hi => h (i + 1) (by omega))]

/-- value of a word of length n+1 is at least its first digit -/
lemma G_val_ge (n : ℕ) : ∀ (m : ℕ → ℕ), (∀ i, 1 ≤ m i) → (m 0 : ℝ) ≤ G n m (m n) := by
  intro m hm
  cases n with
  | zero => simp [G]
  | succ n =>
    rw [G_succ]
    have : 0 < G n (sh m) (m (n + 1)) := G_pos _ _ _ (by exact_mod_cast hm (n + 1))
    have : 0 < 1 / G n (sh m) (m (n + 1)) := by positivity
    linarith

/-- bounds: B true K w = upper end of the K-th cylinder, B false K w = lower end -/
noncomputable def B : Bool → ℕ → (ℕ → ℕ) → ℝ
  | b, 0, w => (w 0 : ℝ) + if b then 1 else 0
  | b, K + 1, w => (w 0 : ℝ) + 1 / B (!b) K (sh w)

lemma B_t0 (w : ℕ → ℕ) : B true 0 w = (w 0 : ℝ) + 1 := by simp [B]
lemma B_f0 (w : ℕ → ℕ) : B false 0 w = (w 0 : ℝ) := by simp [B]
lemma B_s (b : Bool) (K : ℕ) (w : ℕ → ℕ) : B b (K + 1) w = (w 0 : ℝ) + 1 / B (!b) K (sh w) := rfl

lemma B_ge (K : ℕ) : ∀ (b : Bool) (w : ℕ → ℕ), (∀ i, 1 ≤ w i) → 1 ≤ B b K w := by
  induction K with
  | zero =>
    intro b w hw
    have h2 : (1 : ℝ) ≤ w 0 := by exact_mod_cast hw 0
    cases b
    · rw [B_f0]; exact h2
    · rw [B_t0]; linarith
  | succ K ih =>
    intro b w hw
    have h1 := ih (!b) (sh w) (fun i => hw (i + 1))
    have h2 : (1 : ℝ) ≤ w 0 := by exact_mod_cast hw 0
    simp only [B]
    have : 0 < 1 / B (!b) K (sh w) := by positivity
    linarith

lemma B_bounds (K : ℕ) (b : Bool) (w : ℕ → ℕ) (hw : ∀ i, 1 ≤ w i) :
    (w 0 : ℝ) ≤ B b K w ∧ B b K w ≤ (w 0 : ℝ) + 1 := by
  cases K with
  | zero => cases b <;> simp [B]
  | succ K =>
    simp only [B]
    have h1 := B_ge K (!b) (sh w) (fun i => hw (i + 1))
    have : 0 < 1 / B (!b) K (sh w) := by positivity
    have : 1 / B (!b) K (sh w) ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
    constructor <;> linarith

lemma B_eq (K : ℕ) : ∀ (b : Bool) (w : ℕ → ℕ),
    B b K w = G K w ((w K : ℝ) + if (b = true ↔ Even K) then 1 else 0) := by
  induction K with
  | zero => intro b w; cases b <;> simp [B, G]
  | succ K ih =>
    intro b w
    rw [G_succ]
    simp only [B]
    rw [ih]
    congr 4
    cases b <;> simp [Nat.even_add_one]

/-- alternating comparison predicate: P true n m w means the word m 0 .. m n is at most w
in the alternating order; P false n m w means it is above. -/
def P : Bool → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → Prop
  | true, 0, m, w => m 0 ≤ w 0
  | false, 0, m, w => w 0 < m 0
  | true, n + 1, m, w => m 0 < w 0 ∨ (m 0 = w 0 ∧ P false n (sh m) (sh w))
  | false, n + 1, m, w => w 0 < m 0 ∨ (m 0 = w 0 ∧ P true n (sh m) (sh w))

lemma P_bound (K : ℕ) : ∀ (n : ℕ) (m w : ℕ → ℕ), (∀ i, 1 ≤ m i) → (∀ i, 1 ≤ w i) →
    (P true n m w → G n m (m n) ≤ B true K w) ∧ (P false n m w → B false K w ≤ G n m (m n)) := by
  induction K with
  | zero =>
    intro n m w hm hw
    cases n with
    | zero =>
      simp only [P, G_zero, B_t0, B_f0]
      constructor
      · intro h; have : (m 0 : ℝ) ≤ w 0 := by exact_mod_cast h
        linarith
      · intro h; have : (w 0 : ℝ) < m 0 := by exact_mod_cast h
        linarith
    | succ n =>
      have hy := G_ge n (sh m) (m (n + 1)) (by exact_mod_cast hm (n + 1)) (fun i => hm (i + 1))
      have hy1 : 1 / G n (sh m) (m (n + 1)) ≤ 1 := by rw [div_le_one (by linarith)]; exact hy
      have hy0 : 0 < 1 / G n (sh m) (m (n + 1)) := by positivity
      simp only [P, G_succ, B_t0, B_f0]
      constructor
      · rintro (h | ⟨h, _⟩)
        · have : (m 0 : ℝ) + 1 ≤ w 0 := by exact_mod_cast h
          linarith
        · rw [h]; linarith
      · rintro (h | ⟨h, _⟩)
        · have : (w 0 : ℝ) + 1 ≤ m 0 := by exact_mod_cast h
          linarith
        · rw [h]; linarith
  | succ K ih =>
    intro n m w hm hw
    have hBt := B_ge K true (sh w) (fun i => hw (i + 1))
    have hBf := B_ge K false (sh w) (fun i => hw (i + 1))
    have hBt1 : 1 / B true K (sh w) ≤ 1 := by rw [div_le_one (by linarith)]; exact hBt
    have hBf1 : 1 / B false K (sh w) ≤ 1 := by rw [div_le_one (by linarith)]; exact hBf
    have hBt0 : 0 < 1 / B true K (sh w) := by positivity
    have hBf0 : 0 < 1 / B false K (sh w) := by positivity
    cases n with
    | zero =>
      simp only [P, G_zero, B_s, Bool.not_true, Bool.not_false]
      constructor
      · intro h; have : (m 0 : ℝ) ≤ w 0 := by exact_mod_cast h
        linarith
      · intro h; have : (w 0 : ℝ) + 1 ≤ m 0 := by exact_mod_cast h
        linarith
    | succ n =>
      have hy := G_ge n (sh m) (m (n + 1)) (by exact_mod_cast hm (n + 1)) (fun i => hm (i + 1))
      have hy1 : 1 / G n (sh m) (m (n + 1)) ≤ 1 := by rw [div_le_one (by linarith)]; exact hy
      have hy0 : 0 < 1 / G n (sh m) (m (n + 1)) := by positivity
      obtain ⟨ih1, ih2⟩ := ih n (sh m) (sh w) (fun i => hm (i + 1)) (fun i => hw (i + 1))
      have e : sh m n = m (n + 1) := rfl
      rw [e] at ih1 ih2
      simp only [P, G_succ, B_s, Bool.not_true, Bool.not_false]
      constructor
      · rintro (h | ⟨h, h'⟩)
        · have : (m 0 : ℝ) + 1 ≤ w 0 := by exact_mod_cast h
          linarith
        · rw [h]
          have := ih2 h'
          have : 1 / G n (sh m) (m (n + 1)) ≤ 1 / B false K (sh w) :=
            one_div_le_one_div_of_le (by linarith) this
          linarith
      · rintro (h | ⟨h, h'⟩)
        · have : (w 0 : ℝ) + 1 ≤ m 0 := by exact_mod_cast h
          linarith
        · rw [h]
          have := ih1 h'
          have : 1 / B true K (sh w) ≤ 1 / G n (sh m) (m (n + 1)) :=
            one_div_le_one_div_of_le (by linarith) this
          linarith

lemma P_of_diff (i : ℕ) : ∀ (b : Bool) (n : ℕ) (m w : ℕ → ℕ), i ≤ n → (∀ i' < i, m i' = w i') →
    ((b = true ↔ Even i) → m i < w i) → (¬ (b = true ↔ Even i) → w i < m i) → P b n m w := by
  induction i with
  | zero =>
    intro b n m w _ _ h1 h2
    cases b <;> cases n <;> simp_all [P] <;> omega
  | succ i ih =>
    intro b n m w hin heq h1 h2
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h0 : m 0 = w 0 := heq 0 (by omega)
    have := ih (!b) n (sh m) (sh w) (by omega) (fun i' hi' => heq (i' + 1) (by omega))
      (fun h => h1 (by cases b <;> simp_all [Nat.even_add_one]))
      (fun h => h2 (by cases b <;> simp_all [Nat.even_add_one]))
    cases b
    · exact Or.inr ⟨h0, this⟩
    · exact Or.inr ⟨h0, this⟩

lemma P_of_eq (n : ℕ) : ∀ (b : Bool) (m w : ℕ → ℕ), (∀ i ≤ n, m i = w i) →
    (b = true ↔ Even n) → P b n m w := by
  induction n with
  | zero =>
    intro b m w h hb
    cases b
    · simp at hb
    · simp [P, h 0 le_rfl]
  | succ n ih =>
    intro b m w h hb
    have h0 : m 0 = w 0 := h 0 (by omega)
    have := ih (!b) (sh m) (sh w) (fun i hi => h (i + 1) (by omega))
      (by cases b <;> simp_all [Nat.even_add_one])
    cases b
    · exact Or.inr ⟨h0, this⟩
    · exact Or.inr ⟨h0, this⟩

/-- cylinder lemma: from the bounds, the continued fraction algorithm reproduces w. -/
lemma cyl_strict (w : ℕ → ℕ) (hw : ∀ i, 2 ≤ w i) (c : ℝ)
    (hU : ∀ K, c ≤ B true K w)
    (hL : ∀ K, ∃ j, K < j ∧ G j w (w j) ≤ c) (K : ℕ) :
    (Even K → G K w (w K) < c ∧ c < G K w ((w K : ℝ) + 1)) ∧
    (¬ Even K → G K w ((w K : ℝ) + 1) < c ∧ c < G K w (w K)) := by
  have hw1 : ∀ i, 1 ≤ w i := fun i => le_trans (by norm_num) (hw i)
  have hwK : (0 : ℝ) < w K := by have := hw K; exact_mod_cast (by omega : 0 < w K)
  have hwK1 : (2 : ℝ) ≤ w (K + 1) := by exact_mod_cast hw (K + 1)
  -- upper
  have hu := hU (K + 1)
  rw [B_eq, ← G_append] at hu
  -- lower
  obtain ⟨j, hj, hjc⟩ := hL K
  obtain ⟨n, rfl⟩ : ∃ n, j = (K + 1) + n := ⟨j - (K + 1), by omega⟩
  rw [G_add, ← G_append] at hjc
  set y := G n (fun i => w (K + 1 + i)) (w (K + 1 + n)) with hy
  have hy2 : (2 : ℝ) ≤ y := by
    have := G_val_ge n (fun i => w (K + 1 + i)) (fun i => hw1 _)
    simp only [add_zero] at this
    linarith
  have hy0 : 0 < 1 / y := by positivity
  have hy1 : 1 / y < 1 := by rw [div_lt_one (by linarith)]; linarith
  constructor
  · intro he
    have hne : ¬ Even (K + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
    rw [if_neg (by simp [hne]), add_zero] at hu
    constructor
    · have := (G_mono K w (w K) ((w K : ℝ) + 1 / y) hwK (by linarith)).1 he
      linarith
    · have h1 : 1 / (w (K + 1) : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have := (G_mono K w ((w K : ℝ) + 1 / (w (K + 1) : ℝ)) ((w K : ℝ) + 1)
        (by positivity) (by linarith)).1 he
      linarith
  · intro he
    have hne : Even (K + 1) := by rw [Nat.even_add_one]; exact he
    rw [if_pos (by simp [hne])] at hu
    constructor
    · have := (G_mono K w ((w K : ℝ) + 1 / y) ((w K : ℝ) + 1) (by positivity) (by linarith)).2 he
      linarith
    · have h1 : 0 < 1 / ((w (K + 1) : ℝ) + 1) := by positivity
      have := (G_mono K w (w K) ((w K : ℝ) + 1 / ((w (K + 1) : ℝ) + 1)) hwK (by linarith)).2 he
      linarith

lemma cyl_inside (w : ℕ → ℕ) (K : ℕ) (c t : ℝ) (ht : 0 < t) (hwK : (0 : ℝ) < w K)
    (hc : c = G K w t)
    (h : (Even K → G K w (w K) < c ∧ c < G K w ((w K : ℝ) + 1)) ∧
      (¬ Even K → G K w ((w K : ℝ) + 1) < c ∧ c < G K w (w K))) :
    (w K : ℝ) < t ∧ t < (w K : ℝ) + 1 := by
  subst hc
  constructor
  · by_contra hn
    push Not at hn
    rcases hn.lt_or_eq with hlt | heq
    · by_cases he : Even K
      · have := (G_mono K w t (w K) ht hlt).1 he
        have := (h.1 he).1; linarith
      · have := (G_mono K w t (w K) ht hlt).2 he
        have := (h.2 he).2; linarith
    · subst heq
      by_cases he : Even K
      · have := (h.1 he).1; linarith
      · have := (h.2 he).2; linarith
  · by_contra hn
    push Not at hn
    rcases hn.lt_or_eq with hlt | heq
    · by_cases he : Even K
      · have := (G_mono K w ((w K : ℝ) + 1) t (by linarith) hlt).1 he
        have := (h.1 he).2; linarith
      · have := (G_mono K w ((w K : ℝ) + 1) t (by linarith) hlt).2 he
        have := (h.2 he).1; linarith
    · rw [← heq] at h
      by_cases he : Even K
      · have := (h.1 he).2; linarith
      · have := (h.2 he).1; linarith

theorem cf_digits (w : ℕ → ℕ) (hw : ∀ i, 2 ≤ w i) (c : ℝ)
    (hU : ∀ K, c ≤ B true K w)
    (hL : ∀ K, ∃ j, K < j ∧ G j w (w j) ≤ c)
    (x : ℕ → ℝ) (hx0 : x 0 = c) (hxs : ∀ K, x (K + 1) = 1 / Int.fract (x K)) :
    ∀ K, ⌊x K⌋ = (w K : ℤ) := by
  have hwp : ∀ K, (0 : ℝ) < w K := fun K => by
    have := hw K; exact_mod_cast (by omega : 0 < w K)
  have hcs := cyl_strict w hw c hU hL
  have inv : ∀ K, c = G K w (x K) ∧ 0 < x K := by
    intro K
    induction K with
    | zero =>
      refine ⟨hx0.symm, ?_⟩
      rw [hx0]
      obtain ⟨j, -, hj⟩ := hL 0
      have := G_pos j w (w j) (hwp j)
      linarith
    | succ K ih =>
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨a1, a2⟩ := cyl_inside w K c (x K) h2 (hwp K) h1 (hcs K)
      have hfl : ⌊x K⌋ = (w K : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast; exact ⟨a1.le, a2⟩
      have hfr : Int.fract (x K) = x K - w K := by
        rw [Int.fract, hfl]; push_cast; ring
      have hpos : 0 < x K - w K := by linarith
      refine ⟨?_, ?_⟩
      · rw [hxs, hfr, ← G_append, h1]
        congr 1
        field_simp
        ring
      · rw [hxs, hfr]; positivity
  intro K
  obtain ⟨h1, h2⟩ := inv K
  obtain ⟨a1, a2⟩ := cyl_inside w K c (x K) h2 (hwp K) h1 (hcs K)
  rw [Int.floor_eq_iff]; push_cast; exact ⟨a1.le, a2⟩

end OMA.P276862

namespace OMA.P276862

noncomputable def cl (m : ℕ) : ℤ := ⌈(m : ℝ) * Real.sqrt 2⌉
noncomputable def fr (m : ℕ) : ℝ := Int.fract ((m : ℝ) * Real.sqrt 2)
noncomputable def wZ (k : ℕ) : ℤ := 1 + cl (k + 1) - cl k
noncomputable def w (k : ℕ) : ℕ := (wZ k).toNat
noncomputable def dl (J m : ℕ) : ℤ := if 0 < m ∧ m < J ∧ fr m ≤ fr J then 1 else 0

lemma s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
lemma s_pos : 0 < Real.sqrt 2 := by positivity
lemma s_gt : 1 < Real.sqrt 2 := by
  have := s2; nlinarith [Real.sqrt_nonneg 2]
lemma s_lt : Real.sqrt 2 < 7 / 4 := by
  have := s2; nlinarith [Real.sqrt_nonneg 2]

lemma irr (m : ℕ) (hm : 1 ≤ m) (z : ℤ) : (m : ℝ) * Real.sqrt 2 ≠ z :=
  (irrational_sqrt_two.natCast_mul (by omega : m ≠ 0)).ne_int z

lemma fr_pos (m : ℕ) (hm : 1 ≤ m) : 0 < fr m := by
  unfold fr; rw [Int.fract_pos]; exact irr m hm _

lemma fr_lt (m : ℕ) : fr m < 1 := Int.fract_lt_one _
lemma fr_nn (m : ℕ) : 0 ≤ fr m := Int.fract_nonneg _

lemma cl_eq (m : ℕ) (hm : 1 ≤ m) : cl m = ⌊(m : ℝ) * Real.sqrt 2⌋ + 1 := by
  unfold cl
  rw [Int.ceil_eq_iff]
  push_cast
  have h1 := Int.floor_le ((m : ℝ) * Real.sqrt 2)
  have h2 := Int.lt_floor_add_one ((m : ℝ) * Real.sqrt 2)
  have h3 := irr m hm ⌊(m : ℝ) * Real.sqrt 2⌋
  constructor
  · have : (⌊(m : ℝ) * Real.sqrt 2⌋ : ℝ) < (m : ℝ) * Real.sqrt 2 := lt_of_le_of_ne h1 (Ne.symm h3)
    linarith
  · linarith

lemma cl_zero : cl 0 = 0 := by simp [cl]

lemma floor_add' (x y : ℝ) :
    ⌊x + y⌋ = ⌊x⌋ + ⌊y⌋ + if Int.fract x + Int.fract y < 1 then 0 else 1 := by
  have hx := Int.fract_nonneg x
  have hy := Int.fract_nonneg y
  have hx1 := Int.fract_lt_one x
  have hy1 := Int.fract_lt_one y
  have e : x + y = ((⌊x⌋ + ⌊y⌋ : ℤ) : ℝ) + (Int.fract x + Int.fract y) := by
    push_cast; rw [Int.fract, Int.fract]; ring
  rw [e, Int.floor_intCast_add]
  split_ifs with h
  · rw [Int.floor_eq_zero_iff.mpr ⟨by linarith, h⟩]
  · push Not at h
    have h1 : ⌊Int.fract x + Int.fract y⌋ = 1 := by
      rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
    rw [h1]

lemma key (J m : ℕ) (h0 : 0 < m) (hJ : m < J) :
    cl m + cl (J - m) = cl J + if fr m ≤ fr J then 1 else 0 := by
  have hc : ((J - m : ℕ) : ℝ) = (J : ℝ) - m := by rw [Nat.cast_sub hJ.le]
  set x := (m : ℝ) * Real.sqrt 2 with hxdef
  set y := ((J - m : ℕ) : ℝ) * Real.sqrt 2 with hydef
  have hxy : (J : ℝ) * Real.sqrt 2 = x + y := by rw [hxdef, hydef, hc]; ring
  rw [cl_eq m (by omega), cl_eq (J - m) (by omega), cl_eq J (by omega)]
  rw [← hxdef, ← hydef, hxy, floor_add']
  have hfJ : fr J = Int.fract (x + y) := by unfold fr; rw [hxy]
  have hfm : fr m = Int.fract x := rfl
  rw [hfJ, hfm]
  have hy0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have hy1 : Int.fract y < 1 := Int.fract_lt_one y
  have hfxy : Int.fract (x + y) = Int.fract x + Int.fract y -
      (if Int.fract x + Int.fract y < 1 then 0 else 1) := by
    have := floor_add' x y
    split_ifs with hc
    · rw [if_pos hc] at this; unfold Int.fract; rw [this]; push_cast; ring
    · rw [if_neg hc] at this; unfold Int.fract; rw [this]; push_cast; ring
  split_ifs with h1 h2 h2
  · omega
  · exfalso; apply h2; rw [hfxy, if_pos h1]; linarith
  · exfalso; rw [hfxy, if_neg h1] at h2; linarith
  · omega

lemma key' (J m : ℕ) (hJ : m ≤ J) : cl m + cl (J - m) = cl J + dl J m := by
  unfold dl
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp [cl_zero]
  rcases hJ.lt_or_eq with h' | h'
  · rw [key J m h h']
    simp [h, h']
  · subst h'; simp [cl_zero]

lemma wZ_diff (J i : ℕ) (hi : i + 1 ≤ J) : wZ (J - 1 - i) - wZ i = dl J i - dl J (i + 1) := by
  unfold wZ
  have e1 : J - 1 - i + 1 = J - i := by omega
  have e2 : J - 1 - i = J - (i + 1) := by omega
  rw [e1, e2]
  have a1 := key' J i (by omega)
  have a2 := key' J (i + 1) hi
  linarith

lemma wZ_ge (k : ℕ) : 2 ≤ wZ k := by
  unfold wZ cl
  have : ⌈(k : ℝ) * Real.sqrt 2⌉ + 1 ≤ ⌈((k + 1 : ℕ) : ℝ) * Real.sqrt 2⌉ := by
    rw [← Int.ceil_add_one]
    apply Int.ceil_mono
    push_cast
    nlinarith [s_gt]
  linarith

lemma w_cast (k : ℕ) : (w k : ℤ) = wZ k := by
  unfold w; rw [Int.toNat_of_nonneg (by linarith [wZ_ge k])]

lemma w_ge (k : ℕ) : 2 ≤ w k := by
  have := w_cast k; have := wZ_ge k; omega

/-! Pell numbers -/

def pell : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | t + 1 => (3 * (pell t).1 + 2 * (pell t).2, 4 * (pell t).1 + 3 * (pell t).2)

lemma pell_inv (t : ℕ) : (((pell t).2 : ℕ) : ℤ) ^ 2 + 1 = 2 * (((pell t).1 : ℕ) : ℤ) ^ 2 := by
  induction t with
  | zero => simp [pell]
  | succ t ih => simp only [pell]; push_cast; linear_combination ih

lemma pell_ge (t : ℕ) : t + 1 ≤ (pell t).1 ∧ 1 ≤ (pell t).2 := by
  induction t with
  | zero => simp [pell]
  | succ t ih => simp only [pell]; omega

lemma exists_pell (m : ℕ) (hm : 2 ≤ m) :
    ∃ t, (pell t).1 < m ∧ m ≤ 3 * (pell t).1 + 2 * (pell t).2 := by
  have hex : ∃ t, m ≤ (pell t).1 := ⟨m, by have := (pell_ge m).1; omega⟩
  classical
  set T := Nat.find hex with hT
  have hT1 : m ≤ (pell T).1 := Nat.find_spec hex
  have hT0 : T ≠ 0 := by
    intro h; rw [h] at hT1; simp [pell] at hT1; omega
  obtain ⟨t, ht⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  refine ⟨t, ?_, ?_⟩
  · have := Nat.find_min hex (show t < T by omega)
    omega
  · rw [ht] at hT1; simpa [pell] using hT1

lemma fr_id (m : ℕ) : fr m * ((m : ℝ) * Real.sqrt 2 + ⌊(m : ℝ) * Real.sqrt 2⌋) =
    2 * (m : ℝ) ^ 2 - (⌊(m : ℝ) * Real.sqrt 2⌋ : ℝ) ^ 2 := by
  unfold fr; rw [Int.fract]
  have := s2
  linear_combination ((m : ℝ) ^ 2) * this

lemma pell_floor (p q : ℕ) (h : (q : ℤ) ^ 2 + 1 = 2 * (p : ℤ) ^ 2) (hq : 1 ≤ q) :
    ⌊(p : ℝ) * Real.sqrt 2⌋ = q := by
  have hr : (q : ℝ) ^ 2 + 1 = 2 * (p : ℝ) ^ 2 := by exact_mod_cast h
  have hs := s2
  have hsp := s_pos
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0 : ℝ) ≤ p := by positivity
  have hps : ((p : ℝ) * Real.sqrt 2) * ((p : ℝ) * Real.sqrt 2) = 2 * (p : ℝ) ^ 2 := by
    linear_combination ((p : ℝ) ^ 2) * hs
  have h0 : 0 ≤ (p : ℝ) * Real.sqrt 2 := by positivity
  rw [Int.floor_eq_iff]
  push_cast
  constructor
  · by_contra hc; push Not at hc
    have := mul_self_lt_mul_self h0 hc
    nlinarith
  · by_contra hc; push Not at hc
    have := mul_self_le_mul_self (by positivity) hc
    nlinarith

lemma fr_pell (p q : ℕ) (h : (q : ℤ) ^ 2 + 1 = 2 * (p : ℤ) ^ 2) (hq : 1 ≤ q) :
    fr p * ((p : ℝ) * Real.sqrt 2 + q) = 1 := by
  have := fr_id p
  rw [pell_floor p q h hq] at this
  push_cast at this
  rw [this]
  have hr : (q : ℝ) ^ 2 + 1 = 2 * (p : ℝ) ^ 2 := by exact_mod_cast h
  push_cast; linarith

lemma pell_p_pos (p q : ℕ) (h : (q : ℤ) ^ 2 + 1 = 2 * (p : ℤ) ^ 2) : 1 ≤ p := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp; push_cast at h; nlinarith [sq_nonneg (q : ℤ)]
  · exact hp

/-- Pell numbers are record minima of fract(m √2). -/
lemma pell_record (p q : ℕ) (h : (q : ℤ) ^ 2 + 1 = 2 * (p : ℤ) ^ 2) (hq : 1 ≤ q)
    (m : ℕ) (hm : 1 ≤ m) (hmp : m < p) : fr p < fr m := by
  have hP := fr_pell p q h hq
  have hid := fr_id m
  set l := ⌊(m : ℝ) * Real.sqrt 2⌋ with hl
  have hl0 : 0 ≤ l := by
    rw [hl]; apply Int.floor_nonneg.mpr; positivity
  have hfm := fr_pos m hm
  have hfp := fr_pos p (by omega)
  have hsp := s_pos
  -- l ≤ q
  have hlq : l ≤ q := by
    have h1 : (l : ℝ) ≤ (m : ℝ) * Real.sqrt 2 := Int.floor_le _
    have h2 : (m : ℝ) * Real.sqrt 2 < (p : ℝ) * Real.sqrt 2 := by
      have : (m : ℝ) < p := by exact_mod_cast hmp
      nlinarith
    have h3 : (p : ℝ) * Real.sqrt 2 < q + 1 := by
      have := Int.lt_floor_add_one ((p : ℝ) * Real.sqrt 2)
      rw [pell_floor p q h hq] at this; push_cast at this; exact this
    have : (l : ℝ) < q + 1 := by linarith
    have : l < (q : ℤ) + 1 := by exact_mod_cast this
    omega
  -- integer k = 2m^2 - l^2 ≥ 1
  have hk : (1 : ℝ) ≤ 2 * (m : ℝ) ^ 2 - (l : ℝ) ^ 2 := by
    have hA : 0 < (m : ℝ) * Real.sqrt 2 + l := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have : (0 : ℝ) ≤ l := by exact_mod_cast hl0
      nlinarith
    have : 0 < 2 * (m : ℝ) ^ 2 - (l : ℝ) ^ 2 := by rw [← hid]; positivity
    have hz : (0 : ℤ) < 2 * (m : ℤ) ^ 2 - l ^ 2 := by exact_mod_cast this
    have : (1 : ℤ) ≤ 2 * (m : ℤ) ^ 2 - l ^ 2 := hz
    exact_mod_cast this
  have hAB : (m : ℝ) * Real.sqrt 2 + l < (p : ℝ) * Real.sqrt 2 + q := by
    have : (m : ℝ) < p := by exact_mod_cast hmp
    have : (l : ℝ) ≤ q := by exact_mod_cast hlq
    nlinarith
  by_contra hcon
  push Not at hcon
  have hA : 0 ≤ (m : ℝ) * Real.sqrt 2 + l := by
    have : (0 : ℝ) ≤ l := by exact_mod_cast hl0
    positivity
  have e1 : fr m * ((m : ℝ) * Real.sqrt 2 + l) ≤ fr p * ((m : ℝ) * Real.sqrt 2 + l) :=
    mul_le_mul_of_nonneg_right hcon hA
  have e2 : fr p * ((m : ℝ) * Real.sqrt 2 + l) < fr p * ((p : ℝ) * Real.sqrt 2 + q) :=
    mul_lt_mul_of_pos_left hAB hfp
  linarith

/-- An even m ≥ 2 is never a record minimum of fract(m √2). -/
lemma even_not_record (n : ℕ) (hn : 1 ≤ n) : ∃ m', 1 ≤ m' ∧ m' < 2 * n ∧ fr m' < fr (2 * n) := by
  have hsp := s_pos
  have hs := s2
  set x := (n : ℝ) * Real.sqrt 2 with hx
  have h2x : ((2 * n : ℕ) : ℝ) * Real.sqrt 2 = 2 * x := by push_cast; rw [hx]; ring
  have hfn := fr_pos n hn
  have hf2 := fr_pos (2 * n) (by omega)
  have hfnx : fr n = Int.fract x := rfl
  have hf2x : fr (2 * n) = Int.fract (2 * x) := by unfold fr; rw [h2x]
  by_cases hc : Int.fract x < 1 / 2
  · refine ⟨n, hn, by omega, ?_⟩
    have : Int.fract (2 * x) = 2 * Int.fract x := by
      rw [Int.fract_eq_iff]
      refine ⟨by linarith [Int.fract_nonneg x], by linarith, 2 * ⌊x⌋, ?_⟩
      push_cast; rw [Int.fract]; ring
    rw [hf2x, this, hfnx]; rw [hfnx] at hfn; linarith
  · push Not at hc
    set F := ⌊x⌋ with hF
    have hfl2 : ⌊2 * x⌋ = 2 * F + 1 := by
      rw [Int.floor_eq_iff]
      have := Int.fract_lt_one x
      have e : x = F + Int.fract x := by rw [Int.fract]; ring
      push_cast
      constructor <;> linarith
    have hfr2 : fr (2 * n) = 2 * x - (2 * F + 1) := by
      rw [hf2x, Int.fract, hfl2]; push_cast; ring
    have hF0 : 0 ≤ F := by rw [hF]; apply Int.floor_nonneg.mpr; positivity
    -- k = 8 n^2 - (2F+1)^2
    have hid : fr (2 * n) * (2 * x + (2 * F + 1)) = 8 * (n : ℝ) ^ 2 - (2 * F + 1) ^ 2 := by
      rw [hfr2]
      have : x * x = 2 * (n : ℝ) ^ 2 := by rw [hx]; linear_combination ((n : ℝ) ^ 2) * hs
      linear_combination 4 * this
    have hApos : 0 < 2 * x + (2 * F + 1) := by
      have : (0 : ℝ) ≤ F := by exact_mod_cast hF0
      have : 0 < x := by rw [hx]; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                         positivity
      linarith
    have hk7 : (7 : ℝ) ≤ 8 * (n : ℝ) ^ 2 - (2 * F + 1) ^ 2 := by
      have hpos : (0 : ℝ) < 8 * (n : ℝ) ^ 2 - (2 * F + 1) ^ 2 := by rw [← hid]; positivity
      have hz : (0 : ℤ) < 8 * (n : ℤ) ^ 2 - (2 * F + 1) ^ 2 := by exact_mod_cast hpos
      obtain ⟨u, hu⟩ := Int.even_mul_succ_self F
      have e : 8 * (n : ℤ) ^ 2 - (2 * F + 1) ^ 2 = 8 * ((n : ℤ) ^ 2 - u) - 1 := by
        linear_combination (-4 : ℤ) * hu
      rw [e] at hz
      have : (7 : ℤ) ≤ 8 * (n : ℤ) ^ 2 - (2 * F + 1) ^ 2 := by
        rw [e]; generalize (n : ℤ) ^ 2 = N at hz ⊢; omega
      exact_mod_cast this
    obtain ⟨t, ht1, ht2⟩ := exists_pell (2 * n) (by omega)
    set p := (pell t).1
    set q := (pell t).2
    have hpq := pell_inv t
    have hq1 := (pell_ge t).2
    refine ⟨p, pell_p_pos p q hpq, ht1, ?_⟩
    have hP := fr_pell p q hpq hq1
    have hfp := fr_pos p (pell_p_pos p q hpq)
    -- A < 7 B
    have hAB : 2 * x + (2 * F + 1) < 7 * ((p : ℝ) * Real.sqrt 2 + q) := by
      have h1 : ((2 * F + 1 : ℤ) : ℝ) ≤ 2 * x := by rw [← hfl2]; exact Int.floor_le _
      push_cast at h1
      have h2 : (2 * n : ℝ) ≤ 3 * p + 2 * q := by exact_mod_cast ht2
      have hsl := s_lt
      have hq0 : (0 : ℝ) ≤ q := by positivity
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast pell_p_pos p q hpq
      have : 4 * x ≤ 2 * Real.sqrt 2 * (3 * p + 2 * q) := by
        rw [hx]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsl.le hq0]
    by_contra hcon
    push Not at hcon
    have e1 : fr (2 * n) * (2 * x + (2 * F + 1)) ≤ fr p * (2 * x + (2 * F + 1)) :=
      mul_le_mul_of_nonneg_right hcon hApos.le
    have e2 : fr p * (2 * x + (2 * F + 1)) < fr p * (7 * ((p : ℝ) * Real.sqrt 2 + q)) :=
      mul_lt_mul_of_pos_left hAB hfp
    nlinarith

/-- the reversed word versus w -/
theorem rev_cmp (J : ℕ) (hJ : 1 ≤ J) :
    ((∀ i ≤ J - 1, w (J - 1 - i) = w i) ∧ Even (J - 1)) ∨
    (∃ i ≤ J - 1, Even i ∧ (∀ i' < i, w (J - 1 - i') = w i') ∧ w (J - 1 - i) < w i) := by
  classical
  have hex : ∃ m, 1 ≤ m ∧ fr m ≤ fr J := ⟨J, hJ, le_rfl⟩
  set M := Nat.find hex with hM
  have hM1 : 1 ≤ M ∧ fr M ≤ fr J := Nat.find_spec hex
  have hMmin : ∀ m < M, ¬ (1 ≤ m ∧ fr m ≤ fr J) := fun m hm => Nat.find_min hex hm
  have hMJ : M ≤ J := Nat.find_min' hex ⟨hJ, le_rfl⟩
  have hodd : ¬ Even M := by
    rintro ⟨n, hn⟩
    have hn1 : 1 ≤ n := by omega
    obtain ⟨m', h1, h2, h3⟩ := even_not_record n hn1
    rw [show n + n = 2 * n by ring] at hn
    rw [← hn] at h2 h3
    exact hMmin m' h2 ⟨h1, by linarith [hM1.2]⟩
  have dl0 : ∀ i < M, dl J i = 0 := by
    intro i hi
    unfold dl
    rw [if_neg]
    rintro ⟨h1, _, h3⟩
    exact hMmin i hi ⟨h1, h3⟩
  have weq : ∀ i, i + 1 < M → w (J - 1 - i) = w i := by
    intro i hi
    have := wZ_diff J i (by omega)
    rw [dl0 i (by omega), dl0 (i + 1) hi] at this
    have a := w_cast (J - 1 - i); have b := w_cast i
    omega
  rcases hMJ.lt_or_eq with hlt | heq
  · right
    refine ⟨M - 1, by omega, ?_, fun i' hi' => weq i' (by omega), ?_⟩
    · rcases Nat.even_or_odd (M - 1) with h | h
      · exact h
      · exfalso; apply hodd; obtain ⟨k, hk⟩ := h; exact ⟨k + 1, by omega⟩
    · have := wZ_diff J (M - 1) (by omega)
      rw [dl0 (M - 1) (by omega), show M - 1 + 1 = M by omega] at this
      have hd : dl J M = 1 := by
        unfold dl; rw [if_pos ⟨by omega, hlt, hM1.2⟩]
      rw [hd] at this
      have a := w_cast (J - 1 - (M - 1)); have b := w_cast (M - 1)
      omega
  · left
    refine ⟨fun i hi => ?_, ?_⟩
    · rcases (show i + 1 < M ∨ i + 1 = M by omega) with h | h
      · exact weq i h
      · have := wZ_diff J i (by omega)
        rw [dl0 i (by omega)] at this
        have hd : dl J (i + 1) = 0 := by
          unfold dl; rw [if_neg]; rintro ⟨_, h2, _⟩; omega
        rw [hd] at this
        have a := w_cast (J - 1 - i); have b := w_cast i
        omega
    · rcases Nat.even_or_odd (J - 1) with h | h
      · exact h
      · exfalso; apply hodd; obtain ⟨k, hk⟩ := h; exact ⟨k + 1, by omega⟩

/-- palindromic prefixes at Pell numbers -/
theorem pell_palin (t : ℕ) : ∀ i ≤ (pell t).1 - 1, w ((pell t).1 - 1 - i) = w i := by
  have hpq := pell_inv t
  have hq1 := (pell_ge t).2
  have hp1 := pell_p_pos _ _ hpq
  rcases rev_cmp (pell t).1 hp1 with h | ⟨i, hi, _, heq, hlt⟩
  · exact h.1
  · exfalso
    -- the first difference forces a record below p; derive contradiction via record property
    -- reuse: in rev_cmp the difference happens at M - 1 with M < p and fr M ≤ fr p
    have key2 : ∀ m, 1 ≤ m → m < (pell t).1 → fr (pell t).1 < fr m :=
      fun m hm hmp => pell_record _ _ hpq hq1 m hm hmp
    -- recompute via dl: all dl vanish
    have dlz : ∀ m ≤ (pell t).1, dl (pell t).1 m = 0 := by
      intro m hm
      unfold dl; rw [if_neg]
      rintro ⟨h1, h2, h3⟩
      have := key2 m h1 h2
      linarith
    have := wZ_diff (pell t).1 i (by omega)
    rw [dlz i (by omega), dlz (i + 1) (by omega)] at this
    have a := w_cast ((pell t).1 - 1 - i); have b := w_cast i
    omega

end OMA.P276862

namespace OMA.P276862
open OMA.S_oeis_a276862

/-- starts of the runs: the non-members ⌊k (2 + √2)⌋ of A001951 -/
noncomputable def Nn (k : ℕ) : ℕ := 2 * k + ⌊(k : ℝ) * Real.sqrt 2⌋₊

lemma Nn_zero : Nn 0 = 0 := by simp [Nn]

lemma fl_step (k : ℕ) : ⌊(k : ℝ) * Real.sqrt 2⌋₊ + 1 ≤ ⌊((k + 1 : ℕ) : ℝ) * Real.sqrt 2⌋₊ := by
  rw [← Nat.floor_add_one (by positivity)]
  apply Nat.floor_mono
  push_cast
  nlinarith [s_gt]

lemma Nn_succ (k : ℕ) : Nn k + 3 ≤ Nn (k + 1) := by
  unfold Nn; have := fl_step k; omega

lemma Nn_mono : StrictMono Nn := strictMono_nat_of_lt_succ (fun k => by have := Nn_succ k; omega)

lemma Nn_ge (k : ℕ) : k ≤ Nn k := by unfold Nn; omega

lemma holder : Real.HolderConjugate (Real.sqrt 2) (2 + Real.sqrt 2) := by
  have hs := s2
  have hp := s_pos
  refine ⟨?_, hp, by positivity⟩
  have h1 : Real.sqrt 2 ≠ 0 := hp.ne'
  have h2 : 2 + Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  nlinarith

lemma mem_iff (n : ℕ) (hn : 1 ≤ n) : InA001951 n ↔ ¬ ∃ k, 1 ≤ k ∧ Nn k = n := by
  have H := Irrational.beattySeq_symmDiff_beattySeq_pos holder irrational_sqrt_two
  have hmem : (n : ℤ) ∈ symmDiff {beattySeq (Real.sqrt 2) k | k > 0} {beattySeq (2 + Real.sqrt 2) k | k > 0} := by
    rw [H]; show (0 : ℤ) < n; omega
  have eA : InA001951 n ↔ (n : ℤ) ∈ {beattySeq (Real.sqrt 2) k | k > 0} := by
    constructor
    · rintro ⟨k, hk, hkn⟩
      exact ⟨k, by omega, by simp [beattySeq, hkn]⟩
    · rintro ⟨k, hk, hkn⟩
      refine ⟨k.toNat, by omega, ?_⟩
      have : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        have : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [this]; exact hkn
  have eB : (∃ k, 1 ≤ k ∧ Nn k = n) ↔ (n : ℤ) ∈ {beattySeq (2 + Real.sqrt 2) k | k > 0} := by
    have hfl : ∀ k : ℕ, ⌊((k : ℤ) : ℝ) * (2 + Real.sqrt 2)⌋ = (Nn k : ℤ) := by
      intro k
      unfold Nn
      have : ((k : ℤ) : ℝ) * (2 + Real.sqrt 2) = ((2 * k : ℤ) : ℝ) + (k : ℝ) * Real.sqrt 2 := by
        push_cast; ring
      rw [this, Int.floor_intCast_add]
      push_cast
      rw [Int.natCast_floor_eq_floor (by positivity)]
    constructor
    · rintro ⟨k, hk, hkn⟩
      exact ⟨k, by omega, by simp only [beattySeq]; rw [hfl, hkn]⟩
    · rintro ⟨k, hk, hkn⟩
      refine ⟨k.toNat, by omega, ?_⟩
      have e : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
      have := hfl k.toNat
      rw [e] at this
      simp only [beattySeq] at hkn
      rw [hkn] at this
      exact_mod_cast this.symm
  rw [eA, eB]
  rw [Set.mem_symmDiff] at hmem
  tauto

lemma not_mem_Nn (k : ℕ) (hk : 1 ≤ k) : ¬ InA001951 (Nn k) := by
  rw [mem_iff _ (by have := Nn_mono (show 0 < k by omega); rw [Nn_zero] at this; omega)]
  push Not; exact ⟨k, hk, rfl⟩

lemma mem_between (k n : ℕ) (h1 : Nn k < n) (h2 : n < Nn (k + 1)) : InA001951 n := by
  rw [mem_iff _ (by omega)]
  rintro ⟨k', _, rfl⟩
  have a := Nn_mono.lt_iff_lt.mp h1
  have b := Nn_mono.lt_iff_lt.mp h2
  omega

/-- start values of the runs -/
noncomputable def rr : ℕ → ℝ
  | 0 => 1
  | k + 1 => 1 / (rr k + ((Nn (k + 1) - 1 - Nn k : ℕ) : ℝ))

open Classical in
lemma orbit_succ (n : ℕ) :
    orbit (n + 1) = if InA001951 (n + 1) then orbit n + 1 else 1 / orbit n := by
  rw [orbit]

lemma run (k : ℕ) (h0 : orbit (Nn k) = rr k) :
    ∀ d, Nn k + d < Nn (k + 1) → orbit (Nn k + d) = rr k + d := by
  intro d
  induction d with
  | zero => intro _; simpa using h0
  | succ d ih =>
    intro hd
    rw [← add_assoc, orbit_succ, if_pos (mem_between k (Nn k + d + 1) (by omega) (by omega)),
      ih (by omega)]
    push_cast; ring

lemma start (k : ℕ) : orbit (Nn k) = rr k := by
  induction k with
  | zero => rw [Nn_zero]; rfl
  | succ k ih =>
    have hs := Nn_succ k
    have e : Nn (k + 1) = (Nn k + (Nn (k + 1) - 1 - Nn k)) + 1 := by omega
    rw [e, orbit_succ, ← e, if_neg (not_mem_Nn (k + 1) (by omega)),
      run k ih _ (by omega)]
    rfl

noncomputable def ee (k : ℕ) : ℝ := rr k + ((Nn (k + 1) - 1 - Nn k : ℕ) : ℝ)

lemma orbit_le (n : ℕ) : ∃ k, orbit n ≤ ee k := by
  classical
  have hex : ∃ K, n < Nn K := ⟨n + 1, by have := Nn_ge (n + 1); omega⟩
  set K := Nat.find hex
  have hK : n < Nn K := Nat.find_spec hex
  have hK0 : K ≠ 0 := by intro h; rw [h, Nn_zero] at hK; omega
  obtain ⟨k, hk⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  have hmin : ¬ n < Nn k := Nat.find_min hex (show k < K by omega)
  rw [hk] at hK
  refine ⟨k, ?_⟩
  have := run k (start k) (n - Nn k) (by omega)
  rw [show Nn k + (n - Nn k) = n by omega] at this
  rw [this, ee]
  have : ((n - Nn k : ℕ) : ℝ) ≤ ((Nn (k + 1) - 1 - Nn k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n - Nn k ≤ Nn (k + 1) - 1 - Nn k)
  linarith

lemma orbit_eq (k : ℕ) : orbit (Nn (k + 1) - 1) = ee k := by
  have hs := Nn_succ k
  have := run k (start k) (Nn (k + 1) - 1 - Nn k) (by omega)
  rw [show Nn k + (Nn (k + 1) - 1 - Nn k) = Nn (k + 1) - 1 by omega] at this
  rw [this, ee]

lemma gap_eq (k : ℕ) (hk : 1 ≤ k) : ((Nn (k + 1) - 1 - Nn k : ℕ) : ℤ) = wZ k := by
  have hs := Nn_succ k
  unfold wZ
  rw [cl_eq k hk, cl_eq (k + 1) (by omega)]
  have e1 := Int.natCast_floor_eq_floor (show (0 : ℝ) ≤ (k : ℝ) * Real.sqrt 2 by positivity)
  have e2 := Int.natCast_floor_eq_floor
    (show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.sqrt 2 by positivity)
  unfold Nn at hs ⊢
  rw [← e1, ← e2]
  omega

lemma w_zero : w 0 = 3 := by
  have h : wZ 0 = 3 := by
    unfold wZ
    rw [cl_zero, cl_eq 1 le_rfl]
    have : ⌊((1 : ℕ) : ℝ) * Real.sqrt 2⌋ = 1 := by
      rw [Int.floor_eq_iff]; push_cast
      constructor <;> nlinarith [s_gt, s_lt]
    rw [this]; norm_num
  have := w_cast 0; omega

/-- run-end values = reversed continued fractions -/
noncomputable def vv (j : ℕ) : ℝ := G j (fun i => w (j - i)) (w 0)

lemma vv_succ (j : ℕ) : vv (j + 1) = (w (j + 1) : ℝ) + 1 / vv j := by
  unfold vv
  rw [G_succ]
  have : sh (fun i => w (j + 1 - i)) = fun i => w (j - i) := by
    funext i; simp only [sh]; congr 1; omega
  rw [this]
  simp

lemma ee_eq (k : ℕ) : ee k = vv k := by
  induction k with
  | zero =>
    unfold ee vv
    rw [G_zero, w_zero]
    have : Nn 1 = 3 := by
      unfold Nn
      have : ⌊((1 : ℕ) : ℝ) * Real.sqrt 2⌋₊ = 1 := by
        rw [Nat.floor_eq_iff (by positivity)]; push_cast
        constructor <;> nlinarith [s_gt, s_lt]
      rw [this]
    rw [this, Nn_zero]
    simp [rr]; norm_num
  | succ k ih =>
    rw [vv_succ, ← ih]
    unfold ee
    have h := gap_eq (k + 1) (by omega)
    have h' : ((Nn (k + 1 + 1) - 1 - Nn (k + 1) : ℕ) : ℝ) = (w (k + 1) : ℝ) := by
      have := w_cast (k + 1)
      rw [← this] at h
      exact_mod_cast h
    rw [h']
    simp only [rr]
    ring

end OMA.P276862

namespace OMA.P276862
open OMA.S_oeis_a276862

/-! The A097509 half: a Beatty count. -/

lemma a_eq_wZ (n : ℕ) (hn : 1 ≤ n) : a n = wZ n := by
  unfold a wZ
  rw [cl_eq n hn, cl_eq (n + 1) (by omega)]
  have e1 : ((n : ℝ) + 1) * (1 + Real.sqrt 2) =
      (((n + 1 : ℕ) : ℤ) : ℝ) + ((n + 1 : ℕ) : ℝ) * Real.sqrt 2 := by push_cast; ring
  have e2 : (n : ℝ) * (1 + Real.sqrt 2) = ((n : ℤ) : ℝ) + (n : ℝ) * Real.sqrt 2 := by
    push_cast; ring
  rw [e1, e2, Int.floor_intCast_add, Int.floor_intCast_add]
  push_cast; ring

lemma A097509_eq (n : ℕ) (hn : 1 ≤ n) : (A097509 n : ℤ) = a n := by
  set r := 1 + Real.sqrt 2 with hrdef
  have hr : 0 < r := by positivity
  have hirr : ∀ m : ℕ, 1 ≤ m → ∀ z : ℤ, (m : ℝ) * r ≠ z := by
    intro m hm z h
    have : (m : ℝ) * Real.sqrt 2 = ((z - m : ℤ) : ℝ) := by push_cast; rw [← h, hrdef]; ring
    exact irr m hm _ this
  have hset : {k : ℕ | ⌊(k : ℝ) * Real.sqrt 2⌋ - k = n} =
      ↑(Finset.Ico (⌊(n : ℝ) * r⌋₊ + 1) (⌊((n : ℝ) + 1) * r⌋₊ + 1)) := by
    ext k
    simp only [Set.mem_setOf_eq, Finset.coe_Ico, Set.mem_Ico]
    have e : (k : ℝ) = ((k : ℝ) * Real.sqrt 2 - k) * r := by
      rw [hrdef]; linear_combination (-(k : ℝ)) * s2
    rw [← Int.floor_sub_natCast, Int.floor_eq_iff]
    push_cast
    set u := (k : ℝ) * Real.sqrt 2 - k with hu
    constructor
    · rintro ⟨h1, h2⟩
      have a1 : (n : ℝ) * r ≤ k := by rw [e]; exact mul_le_mul_of_nonneg_right h1 hr.le
      have a2 : (k : ℝ) < ((n : ℝ) + 1) * r := by rw [e]; exact mul_lt_mul_of_pos_right h2 hr
      constructor
      · have : (n : ℝ) * r < k := lt_of_le_of_ne a1 (by exact_mod_cast hirr n hn k)
        exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr this)
      · exact Nat.lt_succ_of_le (Nat.le_floor a2.le)
    · rintro ⟨h1, h2⟩
      have a1 : (n : ℝ) * r < k := (Nat.floor_lt (by positivity)).mp h1
      have a2 : (k : ℝ) ≤ ((n : ℝ) + 1) * r :=
        (Nat.le_floor_iff (by positivity)).mp (Nat.lt_succ_iff.mp h2)
      have a2' : (k : ℝ) < ((n : ℝ) + 1) * r := by
        refine lt_of_le_of_ne a2 ?_
        have := hirr (n + 1) (by omega) k
        push_cast at this
        exact fun h => this h.symm
      rw [e] at a1 a2'
      constructor
      · exact (le_of_mul_le_mul_right a1.le hr)
      · exact lt_of_mul_lt_mul_right a2' hr.le
  unfold A097509
  rw [hset, Set.ncard_coe_finset, Nat.card_Ico]
  have hmono : ⌊(n : ℝ) * r⌋₊ ≤ ⌊((n : ℝ) + 1) * r⌋₊ :=
    Nat.floor_mono (by nlinarith)
  unfold a
  rw [← hrdef, show ⌊((n : ℝ) + 1) * r⌋₊ + 1 - (⌊(n : ℝ) * r⌋₊ + 1) =
    ⌊((n : ℝ) + 1) * r⌋₊ - ⌊(n : ℝ) * r⌋₊ by omega, Nat.cast_sub hmono,
    Int.natCast_floor_eq_floor (by positivity), Int.natCast_floor_eq_floor (by positivity)]

/-! The A245219 half: assembly. -/

lemma revP (j : ℕ) : P true j (fun i => w (j - i)) w := by
  rcases rev_cmp (j + 1) (by omega) with ⟨h1, h2⟩ | ⟨i, hi, hev, heq, hlt⟩
  · simp only [Nat.add_sub_cancel] at h1 h2
    exact P_of_eq j true _ w (fun i hi => h1 i hi) (by simp [h2])
  · simp only [Nat.add_sub_cancel] at hi heq hlt
    exact P_of_diff i true j _ w hi heq (fun _ => hlt) (fun h => absurd (by simp [hev]) h)

lemma w_ge1 : ∀ i, 1 ≤ w i := fun i => le_trans (by norm_num) (w_ge i)

lemma vv_le (j K : ℕ) : vv j ≤ B true K w := by
  have := (P_bound K j (fun i => w (j - i)) w (fun i => w_ge1 _) w_ge1).1 (revP j)
  unfold vv
  simpa using this

lemma orbit_bdd : BddAbove (Set.range orbit) := by
  refine ⟨B true 0 w, ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨k, hk⟩ := orbit_le n
  rw [ee_eq] at hk
  exact hk.trans (vv_le k 0)

lemma c_le (K : ℕ) : c ≤ B true K w := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨n, rfl⟩
  obtain ⟨k, hk⟩ := orbit_le n
  rw [ee_eq] at hk
  exact hk.trans (vv_le k K)

lemma c_ge (K : ℕ) : ∃ j, K < j ∧ G j w (w j) ≤ c := by
  have hp := (pell_ge (K + 1)).1
  have hpal := pell_palin (K + 1)
  set p := (pell (K + 1)).1
  refine ⟨p - 1, by omega, ?_⟩
  have e : G (p - 1) w (w (p - 1)) = vv (p - 1) := by
    unfold vv
    have h0 : w (p - 1 - (p - 1)) = w (p - 1) := hpal (p - 1) le_rfl
    rw [Nat.sub_self] at h0
    rw [← h0]
    exact G_congr _ _ _ _ (fun i hi => (hpal i hi.le).symm)
  rw [e, ← ee_eq, ← orbit_eq]
  exact le_csSup orbit_bdd ⟨_, rfl⟩

lemma digits (K : ℕ) : A245219 K = (w K : ℤ) :=
  cf_digits w w_ge c c_le c_ge cfx rfl (fun _ => rfl) K

end OMA.P276862

theorem OMA.solution : type_of% @OMA.S_oeis_a276862.main := by
  intro n hn
  refine ⟨(OMA.P276862.A097509_eq n hn).symm, ?_⟩
  rw [OMA.P276862.digits n, OMA.P276862.a_eq_wZ n hn, OMA.P276862.w_cast]

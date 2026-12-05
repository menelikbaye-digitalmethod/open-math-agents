import OMAStatements.S_mo_507990
import Mathlib

/-!
Disproof of the statement of mo-507990: there is NO sequence of positive integers with
liminf x(n+1)/x(n) = 3 for which the property Star fails.

What is proved (theorem `star_of_ratio`): if x(n+1)/x(n) >= 2999/1000 for all n from some index
on, then there are alpha in [0,1] and eps > 0 with {alpha x(n)} in [eps, 1/2] for all n.

Method. Fix a level N with x(N) >= x(n) for all n <= N and put y = alpha * x(n). The windows are
[k + 1/1000, k + 1/2]. At every level n >= N we keep a set of admissible y of one of three shapes:
a top part of a window with deficit <= 0.0155, a bottom part of a window with deficit <= 0.0155,
or a top part of window k together with a bottom part of window k+1 with deficits a + b <= 1/20.
Passing to the next level multiplies y by r = x(n+1)/x(n) >= 2.999 (theorem `step`):
* one piece of deficit d: its image contains a whole window, or it splits into two pieces in
  adjacent windows with deficit sum 1 + w - r (w - d) <= 0.049 (w = 499/1000);
* two adjacent pieces, neither image containing a whole window: the window indices of the two
  images differ by exactly 4, so the two inner children have deficit sum exactly
  c = r * 501/1000 + 499/1000 - 2. If c <= 0.031 we keep the smaller inner child; otherwise
  r > 3.0578 and the two children of the member with the smaller deficit have deficit sum <= 0.0496.
Nested nonempty compact sets then give alpha, and the terms before N are handled by starting in
window 0 at level N (so alpha * x(n) <= 1/2 for n <= N); the final eps is (1/1000)/x(N).
-/

namespace OMA.Lac507990

/-- top part of the window `[k + 1/1000, k + 1/2]`, cut from below by `b` -/
def BP (k : ℤ) (b y : ℝ) : Prop := (k : ℝ) + 1 / 1000 + b ≤ y ∧ y ≤ (k : ℝ) + 1 / 2

/-- bottom part of the window `[k + 1/1000, k + 1/2]`, cut from above by `a` -/
def TP (k : ℤ) (a y : ℝ) : Prop := (k : ℝ) + 1 / 1000 ≤ y ∧ y ≤ (k : ℝ) + 1 / 2 - a

/-- the three admissible shapes of a set of survivors -/
def Shape (S : Set ℝ) : Prop :=
  (∃ (k : ℤ) (b : ℝ), 0 ≤ b ∧ b ≤ 155 / 10000 ∧ S = {y | BP k b y}) ∨
  (∃ (k : ℤ) (a : ℝ), 0 ≤ a ∧ a ≤ 155 / 10000 ∧ S = {y | TP k a y}) ∨
  (∃ (k : ℤ) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 / 20 ∧ S = {y | BP k b y ∨ TP (k + 1) a y})

lemma exB (r : ℝ) (k : ℤ) :
    ∃ (j : ℤ) (θ : ℝ), 0 ≤ θ ∧ θ < 1 ∧ (j : ℝ) + 1 / 2 + θ = r * ((k : ℝ) + 1 / 2) := by
  refine ⟨⌊r * ((k : ℝ) + 1 / 2) - 1 / 2⌋,
    r * ((k : ℝ) + 1 / 2) - 1 / 2 - ⌊r * ((k : ℝ) + 1 / 2) - 1 / 2⌋, ?_, ?_, by ring⟩
  · linarith [Int.floor_le (r * ((k : ℝ) + 1 / 2) - 1 / 2)]
  · linarith [Int.lt_floor_add_one (r * ((k : ℝ) + 1 / 2) - 1 / 2)]

lemma exT (r : ℝ) (k : ℤ) :
    ∃ (j : ℤ) (φ : ℝ), 0 ≤ φ ∧ φ < 1 ∧ (j : ℝ) + 1 / 1000 - φ = r * ((k : ℝ) + 1 / 1000) := by
  refine ⟨⌈r * ((k : ℝ) + 1 / 1000) - 1 / 1000⌉,
    ⌈r * ((k : ℝ) + 1 / 1000) - 1 / 1000⌉ + 1 / 1000 - r * ((k : ℝ) + 1 / 1000), ?_, ?_, by ring⟩
  · linarith [Int.le_ceil (r * ((k : ℝ) + 1 / 1000) - 1 / 1000)]
  · linarith [Int.ceil_lt_add_one (r * ((k : ℝ) + 1 / 1000) - 1 / 1000)]

lemma B_full {r b θ : ℝ} {k j : ℤ} (hr : 0 < r) (hθ : 0 ≤ θ)
    (he : (j : ℝ) + 1 / 2 + θ = r * ((k : ℝ) + 1 / 2))
    (hf : θ + 499 / 1000 ≤ r * (499 / 1000 - b)) (y : ℝ) (hy : BP j 0 (r * y)) : BP k b y := by
  obtain ⟨h1, h2⟩ := hy
  constructor
  · have key : r * ((k : ℝ) + 1 / 1000 + b) ≤ r * y := by
      have e1 : r * ((k : ℝ) + 1 / 1000 + b) = r * ((k : ℝ) + 1 / 2) - r * (499 / 1000 - b) := by
        ring
      rw [e1]; linarith
    exact le_of_mul_le_mul_left key hr
  · have key : r * y ≤ r * ((k : ℝ) + 1 / 2) := by linarith
    exact le_of_mul_le_mul_left key hr

lemma B_low {r b θ : ℝ} {k j : ℤ} (hr : 0 < r) (hθ : 0 ≤ θ)
    (he : (j : ℝ) + 1 / 2 + θ = r * ((k : ℝ) + 1 / 2))
    (y : ℝ) (hy : BP j (θ + 499 / 1000 - r * (499 / 1000 - b)) (r * y)) : BP k b y := by
  obtain ⟨h1, h2⟩ := hy
  constructor
  · have key : r * ((k : ℝ) + 1 / 1000 + b) ≤ r * y := by
      have e1 : r * ((k : ℝ) + 1 / 1000 + b) = r * ((k : ℝ) + 1 / 2) - r * (499 / 1000 - b) := by
        ring
      rw [e1]; linarith
    exact le_of_mul_le_mul_left key hr
  · have key : r * y ≤ r * ((k : ℝ) + 1 / 2) := by linarith
    exact le_of_mul_le_mul_left key hr

lemma B_up {r b θ : ℝ} {k j : ℤ} (hr : 0 < r) (hθ : θ < 1)
    (he : (j : ℝ) + 1 / 2 + θ = r * ((k : ℝ) + 1 / 2))
    (hP : 1 / 2 ≤ r * (499 / 1000 - b))
    (y : ℝ) (hy : TP (j + 1) (1 - θ) (r * y)) : BP k b y := by
  obtain ⟨h1, h2⟩ := hy
  push_cast at h1 h2
  constructor
  · have key : r * ((k : ℝ) + 1 / 1000 + b) ≤ r * y := by
      have e1 : r * ((k : ℝ) + 1 / 1000 + b) = r * ((k : ℝ) + 1 / 2) - r * (499 / 1000 - b) := by
        ring
      rw [e1]; linarith
    exact le_of_mul_le_mul_left key hr
  · have key : r * y ≤ r * ((k : ℝ) + 1 / 2) := by linarith
    exact le_of_mul_le_mul_left key hr

lemma T_full {r a φ : ℝ} {k j : ℤ} (hr : 0 < r) (hφ : 0 ≤ φ)
    (he : (j : ℝ) + 1 / 1000 - φ = r * ((k : ℝ) + 1 / 1000))
    (hf : φ + 499 / 1000 ≤ r * (499 / 1000 - a)) (y : ℝ) (hy : TP j 0 (r * y)) : TP k a y := by
  obtain ⟨h1, h2⟩ := hy
  constructor
  · have key : r * ((k : ℝ) + 1 / 1000) ≤ r * y := by linarith
    exact le_of_mul_le_mul_left key hr
  · have key : r * y ≤ r * ((k : ℝ) + 1 / 2 - a) := by
      have e1 : r * ((k : ℝ) + 1 / 2 - a) = r * ((k : ℝ) + 1 / 1000) + r * (499 / 1000 - a) := by
        ring
      rw [e1]; linarith
    exact le_of_mul_le_mul_left key hr

lemma T_up {r a φ : ℝ} {k j : ℤ} (hr : 0 < r) (hφ : 0 ≤ φ)
    (he : (j : ℝ) + 1 / 1000 - φ = r * ((k : ℝ) + 1 / 1000))
    (y : ℝ) (hy : TP j (φ + 499 / 1000 - r * (499 / 1000 - a)) (r * y)) : TP k a y := by
  obtain ⟨h1, h2⟩ := hy
  constructor
  · have key : r * ((k : ℝ) + 1 / 1000) ≤ r * y := by linarith
    exact le_of_mul_le_mul_left key hr
  · have key : r * y ≤ r * ((k : ℝ) + 1 / 2 - a) := by
      have e1 : r * ((k : ℝ) + 1 / 2 - a) = r * ((k : ℝ) + 1 / 1000) + r * (499 / 1000 - a) := by
        ring
      rw [e1]; linarith
    exact le_of_mul_le_mul_left key hr

lemma T_low {r a φ : ℝ} {k j : ℤ} (hr : 0 < r) (hφ : φ < 1)
    (he : (j : ℝ) + 1 / 1000 - φ = r * ((k : ℝ) + 1 / 1000))
    (hP : 1 / 2 ≤ r * (499 / 1000 - a))
    (y : ℝ) (hy : BP (j - 1) (1 - φ) (r * y)) : TP k a y := by
  obtain ⟨h1, h2⟩ := hy
  push_cast at h1 h2
  constructor
  · have key : r * ((k : ℝ) + 1 / 1000) ≤ r * y := by linarith
    exact le_of_mul_le_mul_left key hr
  · have key : r * y ≤ r * ((k : ℝ) + 1 / 2 - a) := by
      have e1 : r * ((k : ℝ) + 1 / 2 - a) = r * ((k : ℝ) + 1 / 1000) + r * (499 / 1000 - a) := by
        ring
      rw [e1]; linarith
    exact le_of_mul_le_mul_left key hr

/-- one step: from a set of an admissible shape at one level to one at the next level -/
theorem step (S : Set ℝ) (hS : Shape S) (r : ℝ) (hr : 2999 / 1000 ≤ r) :
    ∃ S' : Set ℝ, Shape S' ∧ ∀ y, r * y ∈ S' → y ∈ S := by
  have hr0 : 0 < r := by linarith
  rcases hS with ⟨k, b, hb0, hb1, rfl⟩ | ⟨k, a, ha0, ha1, rfl⟩ | ⟨k, a, b, ha0, hb0, hab, rfl⟩
  · -- one piece, top aligned
    obtain ⟨j, θ, hθ0, hθ1, he⟩ := exB r k
    have hP : (145 / 100 : ℝ) ≤ r * (499 / 1000 - b) := by
      have h := mul_le_mul hr (show (499 / 1000 - 155 / 10000 : ℝ) ≤ 499 / 1000 - b by linarith)
        (by norm_num) (by linarith)
      linarith [show (145 / 100 : ℝ) ≤ 2999 / 1000 * (499 / 1000 - 155 / 10000) by norm_num]
    by_cases hf : θ + 499 / 1000 ≤ r * (499 / 1000 - b)
    · exact ⟨{y | BP j 0 y}, Or.inl ⟨j, 0, le_refl _, by norm_num, rfl⟩,
        fun y hy => B_full hr0 hθ0 he hf y hy⟩
    · rw [not_le] at hf
      refine ⟨{y | BP j (θ + 499 / 1000 - r * (499 / 1000 - b)) y ∨ TP (j + 1) (1 - θ) y},
        Or.inr (Or.inr ⟨j, 1 - θ, θ + 499 / 1000 - r * (499 / 1000 - b), by linarith,
          by linarith, by linarith, rfl⟩), fun y hy => ?_⟩
      rcases hy with hy | hy
      · exact B_low hr0 hθ0 he y hy
      · exact B_up hr0 hθ1 he (by linarith) y hy
  · -- one piece, bottom aligned
    obtain ⟨j, φ, hφ0, hφ1, he⟩ := exT r k
    have hP : (145 / 100 : ℝ) ≤ r * (499 / 1000 - a) := by
      have h := mul_le_mul hr (show (499 / 1000 - 155 / 10000 : ℝ) ≤ 499 / 1000 - a by linarith)
        (by norm_num) (by linarith)
      linarith [show (145 / 100 : ℝ) ≤ 2999 / 1000 * (499 / 1000 - 155 / 10000) by norm_num]
    by_cases hf : φ + 499 / 1000 ≤ r * (499 / 1000 - a)
    · exact ⟨{y | TP j 0 y}, Or.inr (Or.inl ⟨j, 0, le_refl _, by norm_num, rfl⟩),
        fun y hy => T_full hr0 hφ0 he hf y hy⟩
    · rw [not_le] at hf
      refine ⟨{y | BP (j - 1) (1 - φ) y ∨ TP (j - 1 + 1) (φ + 499 / 1000 - r * (499 / 1000 - a)) y},
        Or.inr (Or.inr ⟨j - 1, φ + 499 / 1000 - r * (499 / 1000 - a), 1 - φ, by linarith,
          by linarith, by linarith, rfl⟩), fun y hy => ?_⟩
      rcases hy with hy | hy
      · exact T_low hr0 hφ1 he (by linarith) y hy
      · rw [sub_add_cancel] at hy
        exact T_up hr0 hφ0 he y hy
  · -- two pieces in adjacent windows
    obtain ⟨j, θ, hθ0, hθ1, heB⟩ := exB r k
    obtain ⟨j', φ, hφ0, hφ1, heT⟩ := exT r (k + 1)
    have hb1 : b ≤ 1 / 20 := by linarith
    have ha1 : a ≤ 1 / 20 := by linarith
    have hrb : r * b ≤ r * (1 / 20) := mul_le_mul_of_nonneg_left hb1 hr0.le
    have hra : r * a ≤ r * (1 / 20) := mul_le_mul_of_nonneg_left ha1 hr0.le
    have hrab : r * a + r * b ≤ r * (1 / 20) := by
      have h := mul_le_mul_of_nonneg_left hab hr0.le
      linarith [mul_add r a b]
    have eB : r * (499 / 1000 - b) = 499 / 1000 * r - r * b := by ring
    have eA : r * (499 / 1000 - a) = 499 / 1000 * r - r * a := by ring
    have hPB : (1 / 2 : ℝ) ≤ r * (499 / 1000 - b) := by rw [eB]; linarith
    have hPA : (1 / 2 : ℝ) ≤ r * (499 / 1000 - a) := by rw [eA]; linarith
    by_cases hfB : θ + 499 / 1000 ≤ r * (499 / 1000 - b)
    · exact ⟨{y | BP j 0 y}, Or.inl ⟨j, 0, le_refl _, by norm_num, rfl⟩,
        fun y hy => Or.inl (B_full hr0 hθ0 heB hfB y hy)⟩
    by_cases hfT : φ + 499 / 1000 ≤ r * (499 / 1000 - a)
    · exact ⟨{y | TP j' 0 y}, Or.inr (Or.inl ⟨j', 0, le_refl _, by norm_num, rfl⟩),
        fun y hy => Or.inr (T_full hr0 hφ0 heT hfT y hy)⟩
    rw [not_le] at hfB hfT
    rw [eB] at hfB
    rw [eA] at hfT
    have heT' : (j' : ℝ) + 1 / 1000 - φ = r * ((k : ℝ) + 1 + 1 / 1000) := by
      have h := heT
      push_cast at h
      linarith
    have hdiff : ((j' - j : ℤ) : ℝ) = θ + φ + r * (501 / 1000) + 499 / 1000 := by
      push_cast
      have e : r * ((k : ℝ) + 1 + 1 / 1000) - r * ((k : ℝ) + 1 / 2) = r * (501 / 1000) := by ring
      linarith
    have hlow : (3 : ℝ) < ((j' - j : ℤ) : ℝ) := by rw [hdiff]; linarith
    have hup : ((j' - j : ℤ) : ℝ) < 5 := by rw [hdiff]; linarith
    have hj : j' - j = 4 := by
      have a1 : (3 : ℤ) < j' - j := by exact_mod_cast hlow
      have a2 : j' - j < 5 := by exact_mod_cast hup
      omega
    have hc : (1 - θ) + (1 - φ) = r * (501 / 1000) + 499 / 1000 - 2 := by
      have h4 : ((j' - j : ℤ) : ℝ) = 4 := by rw [hj]; norm_num
      linarith
    by_cases hcs : r * (501 / 1000) + 499 / 1000 - 2 ≤ 31 / 1000
    · by_cases hmin : (1 - θ) ≤ (1 - φ)
      · exact ⟨{y | TP (j + 1) (1 - θ) y},
          Or.inr (Or.inl ⟨j + 1, 1 - θ, by linarith, by linarith, rfl⟩),
          fun y hy => Or.inl (B_up hr0 hθ1 heB hPB y hy)⟩
      · rw [not_le] at hmin
        exact ⟨{y | BP (j' - 1) (1 - φ) y},
          Or.inl ⟨j' - 1, 1 - φ, by linarith, by linarith, rfl⟩,
          fun y hy => Or.inr (T_low hr0 hφ1 heT hPA y hy)⟩
    · rw [not_le] at hcs
      by_cases hba : b ≤ a
      · have hb40 : r * b ≤ r * (1 / 40) := mul_le_mul_of_nonneg_left (by linarith) hr0.le
        refine ⟨{y | BP j (θ + 499 / 1000 - r * (499 / 1000 - b)) y ∨ TP (j + 1) (1 - θ) y},
          Or.inr (Or.inr ⟨j, 1 - θ, θ + 499 / 1000 - r * (499 / 1000 - b), by linarith,
            by rw [eB]; linarith, by rw [eB]; linarith, rfl⟩), fun y hy => ?_⟩
        rcases hy with hy | hy
        · exact Or.inl (B_low hr0 hθ0 heB y hy)
        · exact Or.inl (B_up hr0 hθ1 heB hPB y hy)
      · rw [not_le] at hba
        have ha40 : r * a ≤ r * (1 / 40) := mul_le_mul_of_nonneg_left (by linarith) hr0.le
        refine ⟨{y | BP (j' - 1) (1 - φ) y ∨
            TP (j' - 1 + 1) (φ + 499 / 1000 - r * (499 / 1000 - a)) y},
          Or.inr (Or.inr ⟨j' - 1, φ + 499 / 1000 - r * (499 / 1000 - a), 1 - φ,
            by rw [eA]; linarith, by linarith, by rw [eA]; linarith, rfl⟩), fun y hy => ?_⟩
        rcases hy with hy | hy
        · exact Or.inr (T_low hr0 hφ1 heT hPA y hy)
        · rw [sub_add_cancel] at hy
          exact Or.inr (T_up hr0 hφ0 heT y hy)


lemma Shape.fract {S : Set ℝ} (hS : Shape S) {y : ℝ} (hy : y ∈ S) :
    1 / 1000 ≤ Int.fract y ∧ Int.fract y ≤ 1 / 2 := by
  have hB : ∀ (k : ℤ) (b : ℝ), 0 ≤ b → BP k b y → 1 / 1000 ≤ Int.fract y ∧ Int.fract y ≤ 1 / 2 := by
    intro k b hb h
    obtain ⟨h1, h2⟩ := h
    have hf : Int.fract y = y - k :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⟨k, by ring⟩⟩
    rw [hf]; constructor <;> linarith
  have hT : ∀ (k : ℤ) (a : ℝ), 0 ≤ a → TP k a y → 1 / 1000 ≤ Int.fract y ∧ Int.fract y ≤ 1 / 2 := by
    intro k a ha h
    obtain ⟨h1, h2⟩ := h
    have hf : Int.fract y = y - k :=
      Int.fract_eq_iff.2 ⟨by linarith, by linarith, ⟨k, by ring⟩⟩
    rw [hf]; constructor <;> linarith
  rcases hS with ⟨k, b, hb0, _, rfl⟩ | ⟨k, a, ha0, _, rfl⟩ | ⟨k, a, b, ha0, hb0, _, rfl⟩
  · exact hB k b hb0 hy
  · exact hT k a ha0 hy
  · rcases hy with h | h
    · exact hB k b hb0 h
    · exact hT (k + 1) a ha0 h

lemma Shape.nonempty {S : Set ℝ} (hS : Shape S) : S.Nonempty := by
  rcases hS with ⟨k, b, hb0, hb1, rfl⟩ | ⟨k, a, ha0, ha1, rfl⟩ | ⟨k, a, b, ha0, hb0, hab, rfl⟩
  · exact ⟨(k : ℝ) + 1 / 2, by constructor <;> linarith⟩
  · exact ⟨(k : ℝ) + 1 / 1000, by constructor <;> linarith⟩
  · exact ⟨(k : ℝ) + 1 / 2, Or.inl (by constructor <;> linarith)⟩

lemma Shape.closed {S : Set ℝ} (hS : Shape S) : IsClosed S := by
  rcases hS with ⟨k, b, hb0, hb1, rfl⟩ | ⟨k, a, ha0, ha1, rfl⟩ | ⟨k, a, b, ha0, hb0, hab, rfl⟩
  · exact (isClosed_Icc : IsClosed (Set.Icc ((k : ℝ) + 1 / 1000 + b) ((k : ℝ) + 1 / 2)))
  · exact (isClosed_Icc : IsClosed (Set.Icc ((k : ℝ) + 1 / 1000) ((k : ℝ) + 1 / 2 - a)))
  · exact ((isClosed_Icc : IsClosed (Set.Icc ((k : ℝ) + 1 / 1000 + b) ((k : ℝ) + 1 / 2))).union
      (isClosed_Icc : IsClosed (Set.Icc (((k + 1 : ℤ) : ℝ) + 1 / 1000)
        (((k + 1 : ℤ) : ℝ) + 1 / 2 - a))))

/-- iterate the step along a sequence of ratios -/
lemma exists_seq (r : ℕ → ℝ) (hr : ∀ m, 2999 / 1000 ≤ r m) (S0 : Set ℝ) (h0 : Shape S0) :
    ∃ S : ℕ → Set ℝ, S 0 = S0 ∧ (∀ m, Shape (S m)) ∧ ∀ m y, r m * y ∈ S (m + 1) → y ∈ S m := by
  have hstep : ∀ (p : {S : Set ℝ // Shape S}) (m : ℕ),
      ∃ q : {S : Set ℝ // Shape S}, ∀ y, r m * y ∈ q.1 → y ∈ p.1 := by
    intro p m
    obtain ⟨S', hS', hsub⟩ := step p.1 p.2 (r m) (hr m)
    exact ⟨⟨S', hS'⟩, hsub⟩
  choose nxt hnxt using hstep
  refine ⟨fun m => (Nat.rec (motive := fun _ => {S : Set ℝ // Shape S}) ⟨S0, h0⟩
    (fun m p => nxt p m) m).1, rfl, fun m => Subtype.property _, fun m y hy => ?_⟩
  exact hnxt _ m y hy

/-- the property holds as soon as all ratios from some index on are at least `2999/1000` -/
theorem star_of_ratio (x : ℕ → ℕ) (hpos : ∀ n, 0 < x n) (N0 : ℕ)
    (hrat : ∀ n, N0 ≤ n → (2999 / 1000 : ℝ) ≤ (x (n + 1) : ℝ) / (x n : ℝ)) :
    OMA.S_mo_507990.Star x := by
  have hposR : ∀ n, (0 : ℝ) < (x n : ℝ) := fun n => by exact_mod_cast hpos n
  have hone : ∀ n, (1 : ℝ) ≤ (x n : ℝ) := fun n => by exact_mod_cast hpos n
  -- growth after N0
  have hgrow : ∀ n, N0 ≤ n → (2999 / 1000 : ℝ) * (x n : ℝ) ≤ (x (n + 1) : ℝ) := by
    intro n hn
    have h := hrat n hn
    rwa [le_div_iff₀ (hposR n)] at h
  have hmono1 : ∀ n, N0 ≤ n → (x n : ℝ) + 1 ≤ (x (n + 1) : ℝ) := by
    intro n hn
    have h := hgrow n hn
    have h1 := hone n
    linarith
  have hlin : ∀ m : ℕ, (m : ℝ) ≤ (x (N0 + m) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := hmono1 (N0 + m) (Nat.le_add_right _ _)
      have e : N0 + (m + 1) = N0 + m + 1 := by ring
      rw [e]; push_cast; linarith
  have hmono : ∀ m n : ℕ, N0 ≤ n → (x n : ℝ) ≤ (x (n + m) : ℝ) := by
    intro m
    induction m with
    | zero => intro n _; simp
    | succ m ih =>
      intro n hn
      have h1 := ih n hn
      have h2 := hmono1 (n + m) (by omega)
      have e : n + (m + 1) = n + m + 1 := by ring
      rw [e]; linarith
  -- a level N that dominates all earlier terms
  obtain ⟨N, hN0, hNmax⟩ : ∃ N, N0 ≤ N ∧ ∀ n, n ≤ N → (x n : ℝ) ≤ (x N : ℝ) := by
    refine ⟨N0 + (Finset.range (N0 + 1)).sup x, Nat.le_add_right _ _, fun n hn => ?_⟩
    by_cases hc : n ≤ N0
    · have h1 : x n ≤ (Finset.range (N0 + 1)).sup x :=
        Finset.le_sup (f := x) (Finset.mem_range.2 (by omega))
      have h2 := hlin ((Finset.range (N0 + 1)).sup x)
      have h3 : (x n : ℝ) ≤ (((Finset.range (N0 + 1)).sup x : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    · have hn0 : N0 ≤ n := by omega
      have h := hmono (N0 + (Finset.range (N0 + 1)).sup x - n) n hn0
      have e : n + (N0 + (Finset.range (N0 + 1)).sup x - n) = N0 + (Finset.range (N0 + 1)).sup x := by
        omega
      rwa [e] at h
  -- the ratios from level N on
  have hr : ∀ m, (2999 / 1000 : ℝ) ≤ (x (N + m + 1) : ℝ) / (x (N + m) : ℝ) :=
    fun m => hrat (N + m) (by omega)
  have h0 : Shape {y | BP 0 0 y} := Or.inl ⟨0, 0, le_refl _, by norm_num, rfl⟩
  obtain ⟨S, hS0, hShape, hstep⟩ :=
    exists_seq (fun m => (x (N + m + 1) : ℝ) / (x (N + m) : ℝ)) hr _ h0
  -- the sets of admissible alpha
  have hnest : ∀ m, {α : ℝ | α * (x (N + (m + 1)) : ℝ) ∈ S (m + 1)} ⊆
      {α : ℝ | α * (x (N + m) : ℝ) ∈ S m} := by
    intro m α hα
    apply hstep m
    have e : (x (N + m + 1) : ℝ) / (x (N + m) : ℝ) * (α * (x (N + m) : ℝ)) =
        α * (x (N + (m + 1)) : ℝ) := by
      have hne : (x (N + m) : ℝ) ≠ 0 := (hposR _).ne'
      have e2 : N + (m + 1) = N + m + 1 := by ring
      rw [e2]; field_simp
    show (x (N + m + 1) : ℝ) / (x (N + m) : ℝ) * (α * (x (N + m) : ℝ)) ∈ S (m + 1)
    rw [e]; exact hα
  have hne : ∀ m, {α : ℝ | α * (x (N + m) : ℝ) ∈ S m}.Nonempty := by
    intro m
    obtain ⟨y, hy⟩ := (hShape m).nonempty
    refine ⟨y / (x (N + m) : ℝ), ?_⟩
    show y / (x (N + m) : ℝ) * (x (N + m) : ℝ) ∈ S m
    rw [div_mul_cancel₀ _ (hposR _).ne']; exact hy
  have hcl : ∀ m, IsClosed {α : ℝ | α * (x (N + m) : ℝ) ∈ S m} := by
    intro m
    exact (hShape m).closed.preimage (continuous_id.mul continuous_const)
  have hA0 : ∀ α : ℝ, α * (x (N + 0) : ℝ) ∈ S 0 →
      1 / 1000 ≤ α * (x N : ℝ) ∧ α * (x N : ℝ) ≤ 1 / 2 := by
    intro α hα
    rw [hS0] at hα
    obtain ⟨h1, h2⟩ := hα
    simp only [Int.cast_zero, zero_add, add_zero] at h1 h2
    exact ⟨h1, h2⟩
  have hcpt : IsCompact {α : ℝ | α * (x (N + 0) : ℝ) ∈ S 0} := by
    refine IsCompact.of_isClosed_subset (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)) (hcl 0) ?_
    intro α hα
    obtain ⟨h1, h2⟩ := hA0 α hα
    have hxN := hone N
    have hxp := hposR N
    constructor
    · by_contra hneg
      rw [not_le] at hneg
      have : α * (x N : ℝ) < 0 := mul_neg_of_neg_of_pos hneg hxp
      linarith
    · by_contra hgt
      rw [not_le] at hgt
      have : 1 * 1 < α * (x N : ℝ) := mul_lt_mul hgt hxN (by norm_num) (by linarith)
      linarith
  obtain ⟨α, hα⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun m => {α : ℝ | α * (x (N + m) : ℝ) ∈ S m}) hnest hne hcpt hcl
  have hαm : ∀ m, α * (x (N + m) : ℝ) ∈ S m := fun m => Set.mem_iInter.1 hα m
  obtain ⟨hy1, hy2⟩ := hA0 α (hαm 0)
  have hxN := hone N
  have hxp := hposR N
  have hα0 : 0 ≤ α := by
    by_contra hneg
    rw [not_le] at hneg
    have : α * (x N : ℝ) < 0 := mul_neg_of_neg_of_pos hneg hxp
    linarith
  have hα1 : α ≤ 1 := by
    by_contra hgt
    rw [not_le] at hgt
    have : 1 * 1 < α * (x N : ℝ) := mul_lt_mul hgt hxN (by norm_num) (by linarith)
    linarith
  have hεle : (1 / 1000 : ℝ) / (x N : ℝ) ≤ 1 / 1000 := div_le_self (by norm_num) hxN
  have hαlow : (1 / 1000 : ℝ) / (x N : ℝ) ≤ α := by
    rw [div_le_iff₀ hxp]; exact hy1
  refine ⟨α, ⟨hα0, hα1⟩, (1 / 1000 : ℝ) / (x N : ℝ), by positivity, fun n => ?_⟩
  by_cases hn : n ≤ N
  · -- early terms: the fractional part is the number itself
    have hxn := hNmax n hn
    have h1 : α * (x n : ℝ) ≤ α * (x N : ℝ) := mul_le_mul_of_nonneg_left hxn hα0
    have h2 : α * 1 ≤ α * (x n : ℝ) := mul_le_mul_of_nonneg_left (hone n) hα0
    have hfr : Int.fract (α * (x n : ℝ)) = α * (x n : ℝ) :=
      Int.fract_eq_self.2 ⟨by linarith, by linarith⟩
    rw [hfr]
    constructor <;> linarith
  · -- later terms: inside a window
    have e : n = N + (n - N) := by omega
    have hmem := hαm (n - N)
    rw [← e] at hmem
    obtain ⟨hf1, hf2⟩ := (hShape (n - N)).fract hmem
    constructor <;> linarith

end OMA.Lac507990

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507990.main) := by
  rintro ⟨x, hpos, hlim, hns⟩
  apply hns
  have hb : (2999 / 1000 : ℝ) <
      Filter.liminf (fun n => (x (n + 1) : ℝ) / (x n : ℝ)) Filter.atTop := by
    rw [hlim]; norm_num
  have hbd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun n => (x (n + 1) : ℝ) / (x n : ℝ)) :=
    Filter.isBoundedUnder_of ⟨0, fun n => by positivity⟩
  have hev := Filter.eventually_lt_of_lt_liminf hb hbd
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 hev
  exact OMA.Lac507990.star_of_ratio x hpos N0 (fun n hn => (hN0 n hn).le)

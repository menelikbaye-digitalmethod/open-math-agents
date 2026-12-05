import OMAStatements.S_oeis_a145050

-- Problem: OEIS A145050, Shevelev: for all primes p = 4k+1 not exceeding 10000 the least positive
-- s with s*p - floor(sqrt(s*p))^2 a square takes only the values 1, 2, 5, 10, 13, 17, 26, which
-- are the first terms of A145017.
-- Statement: statements/oeis-a145050.lean (declaration OMA.S_oeis_a145050.main)
--
-- Proof: a finite computation checked by the kernel (decide +kernel, no native code).
-- * `isq n` is a Newton iteration for the integer square root; every use is checked with
--   r * r <= n < (r + 1) * (r + 1), which identifies it with Nat.sqrt n (Nat.eq_sqrt).
-- * `goodB p t` decides `Good p t` once both square roots are checked (`tcheck`).
-- * `firstGood p 26 1` is the least t in 1..26 with `goodB p t` (0 if there is none).
-- * `ok n`: either the least good t of n is found in 1..26 and lies in the list, or n has a
--   proper divisor d in 2..100 (so n is not prime). It is checked for all n = 4m + 1 <= 9997
--   in five chunks. For a prime p this gives the least s, which is unique.
-- * Witnesses for part (2): 5, 41, 353, 1237, 2749, 3037, 6569 (least s = 1, 2, 5, 10, 13, 17,
--   26). Part (3): the positive k <= 26 with k - floor(sqrt k)^2 a square are 1, 2, 4, 5, 8, 9,
--   10, 13, 16, 17, 20, 25, 26, and the squarefree ones among them are the seven values.

namespace OMA.A145050

open OMA.S_oeis_a145050

/-- Newton iteration with fuel for the integer square root. -/
def sqF : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | f + 1, n, g => if (g + n / g) / 2 < g then sqF f n ((g + n / g) / 2) else g

/-- A candidate for the integer square root (checked at every use). -/
def isq (n : ℕ) : ℕ := sqF 24 n 512

def validR (n r : ℕ) : Bool := decide (r * r ≤ n) && decide (n < (r + 1) * (r + 1))

def vOf (p t : ℕ) : ℕ := t * p - isq (t * p) * isq (t * p)

def tcheck (p t : ℕ) : Bool := validR (t * p) (isq (t * p)) && validR (vOf p t) (isq (vOf p t))

def goodB (p t : ℕ) : Bool := isq (vOf p t) * isq (vOf p t) == vOf p t

def firstGood (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, t => if goodB p t then t else firstGood p f (t + 1)

def allValid (p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => tcheck p (k + 1) && allValid p k

def inL (s : ℕ) : Bool :=
  s == 1 || s == 2 || s == 5 || s == 10 || s == 13 || s == 17 || s == 26

def smallFactor (n : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => (decide (k + 2 < n) && n % (k + 2) == 0) || smallFactor n k

def ok (n : ℕ) : Bool := (allValid n 26 && inL (firstGood n 26 1)) || smallFactor n 99

def okRange (a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => ok (4 * (a + k) + 1) && okRange a k

lemma sqrt_of_validR {n r : ℕ} (h : validR n r = true) : Nat.sqrt n = r := by
  simp only [validR, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (Nat.eq_sqrt.mpr h).symm

lemma good_iff (p t : ℕ) (h : tcheck p t = true) : Good p t ↔ goodB p t = true := by
  simp only [tcheck, Bool.and_eq_true] at h
  have h1 := sqrt_of_validR h.1
  have h2 := sqrt_of_validR h.2
  unfold Good goodB
  rw [h1, sq, show t * p - isq (t * p) * isq (t * p) = vOf p t from rfl, beq_iff_eq, ← h2,
    ← Nat.exists_mul_self]
  constructor
  · rintro ⟨r, hr⟩; exact ⟨r, hr.symm⟩
  · rintro ⟨r, hr⟩; exact ⟨r, hr.symm⟩

lemma allValid_spec (p : ℕ) : ∀ k, allValid p k = true → ∀ t, 0 < t → t ≤ k →
    tcheck p t = true := by
  intro k
  induction k with
  | zero => intro _ t ht htk; omega
  | succ k ih =>
    intro h t ht htk
    simp only [allValid, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge t (k + 1) with hlt | hge
    · exact ih h.2 t ht (by omega)
    · rw [show t = k + 1 by omega]; exact h.1

lemma firstGood_spec (p : ℕ) : ∀ f t0, firstGood p f t0 ≠ 0 →
    t0 ≤ firstGood p f t0 ∧ goodB p (firstGood p f t0) = true ∧
    ∀ t, t0 ≤ t → t < firstGood p f t0 → goodB p t = false := by
  intro f
  induction f with
  | zero => intro t0 h; simp [firstGood] at h
  | succ f ih =>
    intro t0 h
    by_cases hg : goodB p t0 = true
    · have e : firstGood p (f + 1) t0 = t0 := by simp [firstGood, hg]
      rw [e]
      exact ⟨le_rfl, hg, fun t h1 h2 => by omega⟩
    · have e : firstGood p (f + 1) t0 = firstGood p f (t0 + 1) := by simp [firstGood, hg]
      rw [e] at h ⊢
      obtain ⟨h1, h2, h3⟩ := ih (t0 + 1) h
      refine ⟨by omega, h2, fun t ht1 ht2 => ?_⟩
      rcases Nat.lt_or_ge t (t0 + 1) with hl | hl
      · rw [show t = t0 by omega]; simpa using hg
      · exact h3 t hl ht2

lemma smallFactor_spec (n : ℕ) : ∀ k, smallFactor n k = true → ¬ n.Prime := by
  intro k
  induction k with
  | zero => intro h; simp [smallFactor] at h
  | succ k ih =>
    intro h hp
    simp only [smallFactor, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · have hd : (k + 2) ∣ n := Nat.dvd_of_mod_eq_zero h2
      rcases hp.eq_one_or_self_of_dvd _ hd with h3 | h3 <;> omega
    · exact ih h hp

lemma okRange_spec (a : ℕ) : ∀ k, okRange a k = true → ∀ i, i < k →
    ok (4 * (a + i) + 1) = true := by
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro h i hi
    simp only [okRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge i k with hl | hl
    · exact ih h.2 i hl
    · rw [show i = k by omega]; exact h.1

lemma inL_spec (s : ℕ) (h : inL s = true) : s ∈ vals ∧ 0 < s ∧ s ≤ 26 := by
  simp only [inL, Bool.or_eq_true, beq_iff_eq] at h
  refine ⟨?_, by omega, by omega⟩
  simp only [vals, Finset.mem_insert, Finset.mem_singleton]
  omega

set_option maxRecDepth 100000 in
lemma chunk0 : okRange (500 * 0) 500 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma chunk1 : okRange (500 * 1) 500 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma chunk2 : okRange (500 * 2) 500 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma chunk3 : okRange (500 * 3) 500 = true := by decide +kernel

set_option maxRecDepth 100000 in
lemma chunk4 : okRange (500 * 4) 500 = true := by decide +kernel

lemma allOk (m : ℕ) (hm : m < 2500) : ok (4 * m + 1) = true := by
  have key : ∀ j, j < 5 → okRange (500 * j) 500 = true := by
    intro j hj
    interval_cases j
    · exact chunk0
    · exact chunk1
    · exact chunk2
    · exact chunk3
    · exact chunk4
  have h := okRange_spec (500 * (m / 500)) 500 (key (m / 500) (by omega)) (m % 500)
    (Nat.mod_lt _ (by norm_num))
  rwa [show 500 * (m / 500) + m % 500 = m by omega] at h

/-- The least good s from the computation. -/
lemma leastGood_of (p : ℕ) (hv : allValid p 26 = true) (s : ℕ) (hs : firstGood p 26 1 = s)
    (hs0 : 0 < s) (hs26 : s ≤ 26) : LeastGood p s := by
  obtain ⟨-, hg, hlt⟩ := firstGood_spec p 26 1 (by omega)
  rw [hs] at hg hlt
  refine ⟨hs0, (good_iff p s (allValid_spec p 26 hv s hs0 hs26)).mpr hg, ?_⟩
  intro t ht hts hgt
  have hc := (good_iff p t (allValid_spec p 26 hv t ht (by omega))).mp hgt
  rw [hlt t ht hts] at hc
  exact absurd hc (by decide)

theorem part1 : ∀ p s : ℕ, p.Prime → p % 4 = 1 → p ≤ 10000 → LeastGood p s → s ∈ vals := by
  intro p s hp hp4 hp10 hls
  obtain ⟨hs0, hgs, hmin⟩ := hls
  obtain ⟨m, rfl⟩ : ∃ m, p = 4 * m + 1 := ⟨p / 4, by omega⟩
  have hok := allOk m (by omega)
  unfold ok at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hok
  rcases hok with ⟨hv, hl⟩ | hsf
  · obtain ⟨hmem, hpos, hle⟩ := inL_spec _ hl
    obtain ⟨-, hgood0, hmin0⟩ := leastGood_of _ hv _ rfl hpos hle
    rcases Nat.lt_trichotomy s (firstGood (4 * m + 1) 26 1) with h | h | h
    · exact absurd hgs (hmin0 s hs0 h)
    · rw [h]; exact hmem
    · exact absurd hgood0 (hmin _ hpos h)
  · exact absurd hp (smallFactor_spec _ 99 hsf)

theorem part2 : ∀ s ∈ vals, ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ≤ 10000 ∧ LeastGood p s := by
  intro s hs
  simp only [vals, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨5, by norm_num, by norm_num, by norm_num,
      leastGood_of 5 (by decide +kernel) 1 (by decide +kernel) (by norm_num) (by norm_num)⟩
  · exact ⟨41, by norm_num, by norm_num, by norm_num,
      leastGood_of 41 (by decide +kernel) 2 (by decide +kernel) (by norm_num) (by norm_num)⟩
  · exact ⟨353, by norm_num, by norm_num, by norm_num,
      leastGood_of 353 (by decide +kernel) 5 (by decide +kernel) (by norm_num) (by norm_num)⟩
  · exact ⟨1237, by norm_num, by norm_num, by norm_num,
      leastGood_of 1237 (by decide +kernel) 10 (by decide +kernel) (by norm_num) (by norm_num)⟩
  · exact ⟨2749, by norm_num, by norm_num, by norm_num,
      leastGood_of 2749 (by decide +kernel) 13 (by decide +kernel) (by norm_num) (by norm_num)⟩
  · exact ⟨3037, by norm_num, by norm_num, by norm_num,
      leastGood_of 3037 (by decide +kernel) 17 (by decide +kernel) (by norm_num) (by norm_num)⟩
  · exact ⟨6569, by norm_num, by norm_num, by norm_num,
      leastGood_of 6569 (by decide +kernel) 26 (by decide +kernel) (by norm_num) (by norm_num)⟩

lemma sqf_of (n : ℕ) (hn : 0 < n)
    (h : ∀ x, x < n + 1 → 2 ≤ x → x * x ≤ n → n % (x * x) ≠ 0) : Squarefree n := by
  intro x hx
  rw [Nat.isUnit_iff]
  obtain ⟨c, hc⟩ := hx
  by_contra hne
  rcases Nat.lt_or_ge x 2 with h2 | h2
  · interval_cases x
    · simp at hc; omega
    · exact hne rfl
  · have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0; simp at hc; omega
      · exact h0
    have hle : x * x ≤ n := by rw [hc]; exact Nat.le_mul_of_pos_right _ hc0
    have hxn : x < n + 1 := by nlinarith
    exact h x hxn h2 hle (by rw [hc]; simp)

lemma not_sqf (k x : ℕ) (hx : 2 ≤ x) (hd : k % (x * x) = 0) : ¬ Squarefree k := by
  intro h
  have := Nat.isUnit_iff.mp (h x (Nat.dvd_of_mod_eq_zero hd))
  omega

lemma sq_iff (k : ℕ) (h : tcheck k 1 = true) :
    IsSquare (k - Nat.sqrt k ^ 2) ↔ goodB k 1 = true := by
  have := good_iff k 1 h
  unfold Good at this
  simpa only [one_mul] using this

theorem part3 : ∀ k : ℕ, k ≤ 26 → (InA145017 k ↔ k ∈ vals) := by
  have ht : ∀ k, k < 27 → tcheck k 1 = true := by decide +kernel
  have hg : ∀ k, k < 27 → (goodB k 1 = true ↔
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 13 ∨ k = 16 ∨
        k = 17 ∨ k = 20 ∨ k = 25 ∨ k = 26) := by decide +kernel
  intro k hk
  unfold InA145017
  rw [sq_iff k (ht k (by omega)), hg k (by omega)]
  simp only [vals, Finset.mem_insert, Finset.mem_singleton]
  interval_cases k <;> simp <;>
    first
    | exact sqf_of _ (by norm_num) (by decide)
    | exact not_sqf _ 2 (by decide) (by decide)
    | exact not_sqf _ 3 (by decide) (by decide)
    | exact not_sqf _ 5 (by decide) (by decide)

theorem solution : type_of% @OMA.S_oeis_a145050.main := ⟨part1, part2, part3⟩

end OMA.A145050

theorem OMA.solution : type_of% @OMA.S_oeis_a145050.main := OMA.A145050.solution

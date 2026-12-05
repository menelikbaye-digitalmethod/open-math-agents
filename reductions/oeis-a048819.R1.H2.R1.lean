import OMAReductions.R_oeis_a048819_R1

/-!
# Localizing the uniqueness question for Minkowski's question-mark function

A maximum argument bounds the function on the unit interval. Iterating the left
functional equation then gives f(x) < x for 0 < x ≤ 1/4. Reflection and two
more iterations give f(x) > x for 5/11 ≤ x < 1/2.

The first hypothesis concerns uniqueness inside the crossing interval (2/5, 3/7).
The second asks for exclusion in the two remaining bands. These bands have
rational endpoints and can be studied separately by the functional equations.
-/

namespace OMA.R_oeis_a048819_R1_H2_R1

open Set

/-- There is at most one fixed point in the crossing interval. -/
def H1 : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1, f (t / (1 + t)) = f t / 2) →
    (∀ t ∈ Icc (0 : ℝ) 1, f (1 - t) = 1 - f t) →
    ∀ x ∈ Ioo (2/5 : ℝ) (3/7), f x = x →
    ∀ y ∈ Ioo (2/5 : ℝ) (3/7), f y = y → x = y

/-- The two bands adjoining the crossing interval contain no fixed point. -/
def H2 : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
    (∀ t ∈ Icc (0 : ℝ) 1, f (t / (1 + t)) = f t / 2) →
    (∀ t ∈ Icc (0 : ℝ) 1, f (1 - t) = 1 - f t) →
    ∀ x : ℝ, x ∈ Ioc (1/4 : ℝ) (2/5) ∨ x ∈ Ico (3/7 : ℝ) (5/11) → f x ≠ x

lemma minkBound (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 1))
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, f (x / (1 + x)) = f x / 2)
    (hS : ∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = 1 - f x) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ 1 := by
  have low (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
      ∃ t ∈ Icc (0 : ℝ) 1, f x = f t / 2 := by
    have hd : 0 < 1 - x := by linarith
    let t := x / (1 - x)
    have ht : t ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hx hd.le, (div_le_iff₀ hd).2 (by linarith)⟩
    refine ⟨t, ht, ?_⟩
    have he : t / (1 + t) = x := by
      apply (div_eq_iff (by linarith [ht.1] : 1 + t ≠ 0)).2
      dsimp [t]
      field_simp
      <;> ring
    simpa only [he] using hL t ht
  obtain ⟨m, hm, hm'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (by norm_num)) hc
  have mx := isMaxOn_iff.mp hm'
  suffices h : f m ≤ 1 by
    exact fun x hx ↦ (mx x hx).trans h
  by_cases hh : m ≤ 1 / 2
  · obtain ⟨t, ht, he⟩ := low m hm.1 hh
    linarith [mx t ht]
  · obtain ⟨t, ht, he⟩ := low (1-m) (by linarith [hm.2]) (by linarith)
    have hst := hS t ht
    have hmst := mx (1-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    linarith [hS m hm]

lemma minkSmall (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 1))
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, f (x / (1 + x)) = f x / 2)
    (hS : ∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = 1 - f x)
    (x : ℝ) (hx : 0 < x) (hx' : x ≤ 1/4) : f x < x := by
  have iter (b : ℝ) (hb : 1 ≤ b) (n : ℕ) :
      f (1 / (b + n)) = f (1 / b) / 2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hd : 0 < b + n := by positivity
      have ht : 1 / (b + n) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_iff₀ hd).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
      have hh := hL _ ht
      have he : (1 / (b + n)) / (1 + 1 / (b + n)) = 1 / (b + (n + 1 : ℕ)) := by
        push_cast
        field_simp
        <;> ring
      rw [he, ih] at hh
      rw [hh, pow_succ]
      ring
  have hfour : 4 ≤ 1/x := (le_div_iff₀ hx).2 (by linarith)
  let n := ⌊1/x - 1⌋₊
  let b : ℝ := 1/x - n
  have hn : 3 ≤ n := Nat.le_floor (by
    change (3 : ℝ) ≤ 1/x - 1
    linarith)
  have hb : 1 ≤ b := by
    dsimp [b,n]
    linarith [Nat.floor_le (by linarith : 0 ≤ 1/x - 1)]
  have hb' : b < 2 := by
    dsimp [b,n]
    linarith [Nat.lt_floor_add_one (1/x - 1)]
  have he : b + n = 1/x := by dsimp [b]; ring
  have hfb := minkBound f hc hL hS (1 / b)
    ⟨by positivity, (div_le_iff₀ (by linarith : 0 < b)).2 (by linarith)⟩
  have hv := iter b hb n
  rw [he, one_div_one_div] at hv
  have power (k : ℕ) (hk : 3 ≤ k) : (k : ℝ) + 2 < 2^k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => push_cast; rw [pow_succ]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hh : 1/x < 2^n := by linarith [power n hn]
  have hi := (div_lt_iff₀ hx).mp hh
  rw [hv]
  exact (div_lt_iff₀ (by positivity)).2 (by linarith)

lemma minkUpper (f : ℝ → ℝ) (hc : ContinuousOn f (Icc 0 1))
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, f (x / (1 + x)) = f x / 2)
    (hS : ∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = 1 - f x)
    (x : ℝ) (hx : 5/11 ≤ x) (hx' : x < 1/2) : x < f x := by
  let u := (1 - 2*x) / (1 - x)
  have hdx : 0 < 1-x := by linarith
  have hu : 0 < u := div_pos (by linarith) hdx
  have hu' : u ≤ 1/6 := (div_le_iff₀ hdx).2 (by linarith)
  have hux : u * (1-x) = 1-2*x := (div_mul_cancel₀ _ hdx.ne')
  let y := u / (1-2*u)
  have hd : 0 < 1-2*u := by linarith
  have hy : 0 < y := div_pos hu hd
  have hy' : y ≤ 1/4 := (div_le_iff₀ hd).2 (by linarith)
  have hy'' : y ≤ 2*u := (div_le_iff₀ hd).2 (by
    nlinarith [mul_nonneg hu.le (show 0 ≤ 1/4-u by linarith)])
  have hys := minkSmall f hc hL hS y hy hy'
  let z := y / (1+y)
  have hz : z ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hy.le (by linarith),
    (div_le_iff₀ (by linarith : 0 < 1+y)).2 (by linarith)⟩
  have hzy : f z = f y / 2 := hL y ⟨hy.le, by linarith⟩
  have huz : z / (1+z) = u := by
    apply (div_eq_iff (by linarith [hz.1] : 1+z ≠ 0)).2
    dsimp only [z]
    field_simp [show 1+y ≠ 0 by linarith]
    have hyu : y * (1-2*u) = u := div_mul_cancel₀ _ hd.ne'
    nlinarith
  have hfz := hL z hz
  rw [huz] at hfz
  have hfu : f u < u/2 := by linarith
  have he : (1-u) / (1+(1-u)) = x := by
    apply (div_eq_iff (by linarith : 1+(1-u) ≠ 0)).2
    linarith only [show u - u*x = 1-2*x by linarith only [hux]]
  have hfx := hL (1-u) ⟨by linarith, by linarith⟩
  rw [he, hS u ⟨hu.le, by linarith⟩] at hfx
  nlinarith [mul_nonneg hu.le (show 0 ≤ 1/2-x by linarith)]

theorem main : H1 → H2 → OMA.R_oeis_a048819_R1.H2 := by
  rintro unique exclude f ⟨hc, hL, hS⟩ x hx hfx y hy hfy
  have locate (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (1/2)) (hf : f t = t) :
      t ∈ Ioo (2/5 : ℝ) (3/7) := by
    have small : 1/4 < t := lt_of_not_ge fun h ↦ (minkSmall f hc hL hS t ht.1 h).ne hf
    have large : t < 5/11 := lt_of_not_ge fun h ↦ (minkUpper f hc hL hS t h ht.2).ne hf.symm
    constructor
    · exact lt_of_not_ge fun h ↦ exclude f hc hL hS t (Or.inl ⟨small, h⟩) hf
    · exact lt_of_not_ge fun h ↦ exclude f hc hL hS t (Or.inr ⟨h, large⟩) hf
  exact unique f hc hL hS x (locate x hx hfx) hfx y (locate y hy hfy) hfy

end OMA.R_oeis_a048819_R1_H2_R1

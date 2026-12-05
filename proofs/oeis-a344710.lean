import OMAStatements.S_oeis_a344710
import Mathlib

open OMA.S_oeis_a344710

theorem OMA.L344710 (n x y z : ℤ) (hn : 0 ≤ n) (hx : n ≤ x) (hxy : x ≤ y) (hyz : y ≤ z)
    (hz : z ≤ x + y) : 3 * n ^ 2 ≤ 2 * x * y + 2 * y * z + 2 * z * x - x ^ 2 - y ^ 2 - z ^ 2 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hyz) (sub_nonneg.mpr hz),
    mul_nonneg (by linarith : (0 : ℤ) ≤ x) (by linarith : (0 : ℤ) ≤ z + 3 * y - 4 * x),
    mul_le_mul hx hx hn (by linarith)]

theorem OMA.S344710 (n x y z : ℤ) (hn : 0 ≤ n) (hx : n ≤ x) (hy : n ≤ y) (hz : n ≤ z)
    (h1 : z ≤ x + y) (h2 : x ≤ y + z) (h3 : y ≤ z + x) :
    3 * n ^ 2 ≤ 2 * x * y + 2 * y * z + 2 * z * x - x ^ 2 - y ^ 2 - z ^ 2 := by
  rcases le_total x y with a | a <;> rcases le_total y z with b | b <;>
    rcases le_total x z with c | c <;>
    first
    | (have := OMA.L344710 n x y z hn (by linarith) (by linarith) (by linarith) (by linarith)
       linarith)
    | (have := OMA.L344710 n x z y hn (by linarith) (by linarith) (by linarith) (by linarith)
       linarith)
    | (have := OMA.L344710 n y x z hn (by linarith) (by linarith) (by linarith) (by linarith)
       linarith)
    | (have := OMA.L344710 n y z x hn (by linarith) (by linarith) (by linarith) (by linarith)
       linarith)
    | (have := OMA.L344710 n z x y hn (by linarith) (by linarith) (by linarith) (by linarith)
       linarith)
    | (have := OMA.L344710 n z y x hn (by linarith) (by linarith) (by linarith) (by linarith)
       linarith)

theorem OMA.solution : type_of% @OMA.S_oeis_a344710.main := by
  intro n hn
  have hne : {d : ℕ | ∃ A B C : ℤ × ℤ, Valid n A B C ∧ (d : ℤ) = |det2 A B C|}.Nonempty := by
    refine ⟨n * n, (0, 0), ((n : ℤ), 0), (0, (n : ℤ)), ?_, ?_⟩
    · have hn' : (1 : ℤ) ≤ n := by exact_mod_cast hn
      simp only [Valid, det2, dot, Prod.fst_sub, Prod.snd_sub]
      refine ⟨by norm_num; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
    · simp only [det2]
      push_cast
      rw [abs_of_nonneg (by nlinarith)]
      ring
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, hv, hd⟩ := Nat.sInf_mem hne
  change ((a n : ℕ) : ℤ) = _ at hd
  simp only [Valid, det2, dot, Prod.fst_sub, Prod.snd_sub] at hv hd
  obtain ⟨hD0, p1, p2, p3, s1, s2, s3⟩ := hv
  set D := (b1 - a1) * (c2 - a2) - (b2 - a2) * (c1 - a1) with hDdef
  have key := OMA.S344710 n ((b1 - a1) * (b1 - a1) + (b2 - a2) * (b2 - a2))
    ((c1 - b1) * (c1 - b1) + (c2 - b2) * (c2 - b2))
    ((a1 - c1) * (a1 - c1) + (a2 - c2) * (a2 - c2)) (by positivity)
    (by linarith) (by linarith) (by linarith) (by nlinarith) (by nlinarith) (by nlinarith)
  have h4 : 3 * (n : ℤ) ^ 2 ≤ 4 * D ^ 2 := by
    rw [hDdef]; nlinarith [key]
  have hne3 : 3 * (n : ℤ) ^ 2 ≠ 4 * D ^ 2 := by
    intro heq
    have hirr : Irrational (Real.sqrt 3) := by simpa using Nat.prime_three.irrational_sqrt
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hr : ((2 * D : ℤ) : ℝ) ^ 2 = 3 * (n : ℝ) ^ 2 := by
      have := congrArg (fun z : ℤ => (z : ℝ)) heq
      push_cast at this ⊢
      linarith
    have hs : Real.sqrt 3 = |((2 * D : ℤ) : ℝ)| / n := by
      rw [eq_div_iff hnpos.ne', ← Real.sqrt_sq_eq_abs, hr, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq hnpos.le]
    apply hirr.ne_rat (|2 * D| / n)
    rw [hs]
    push_cast
    ring
  have hlt : 3 * (n : ℤ) ^ 2 < 4 * D ^ 2 := lt_of_le_of_ne h4 hne3
  have hlt' : (3 / 4 : ℝ) * (n : ℝ) ^ 2 < (D : ℝ) ^ 2 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hd
    have h' : (3 : ℝ) * (n : ℝ) ^ 2 < 4 * (D : ℝ) ^ 2 := by exact_mod_cast hlt
    linarith
  have hcast : (a n : ℝ) = |(D : ℝ)| := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hd
    push_cast at this
    rw [this]
  rw [hcast, ← Real.sqrt_sq_eq_abs]
  have hn0 : (0 : ℝ) ≤ n := by positivity
  calc Real.sqrt (3 / 4) * n = Real.sqrt (3 / 4 * (n : ℝ) ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hn0]
    _ < Real.sqrt ((D : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt'

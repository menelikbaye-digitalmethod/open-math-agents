import FormalConjectures.GreensOpenProblems.«16»

/-! Ruzsa's bound `f(N) ≫ √N`. Let `Q` apply `r ↦ r ^ 2` to every base-5 digit, so `Q t ≤ 4 * t`.
With `m = ⌊√N⌋ / 4`, the set of `1 + t + 4 * m * Q t` for `t < m` lies in `[1, N]`: a relation
`x + 3y = 2z + 2w` there splits into the same relation for `t` and for `Q t`, and comparing
the last base-5 digits and recursing on `t / 5` gives `x = y`.

Reused from the incumbent proof: the parabola identity over `ZMod 5` checked by `decide` (its
`parabola_eq`), the plan of coding base-5 digits together with their squares, taken as
`1 + (linear part) + M * (quadratic part)`, the separation of the two parts modulo/below `M`,
the lowest-digit comparison, the `le_csSup`/`BddAbove` argument for `f`, and the
`Asymptotics.IsBigO.of_bound` + `Real.sqrt_eq_rpow` finish. New here: the linear part is `t` itself,
the squares are not reduced modulo 5, `m` is arbitrary (no powers of 5), the digit map is built by
induction together with its solution-freeness, and injectivity comes from solution-freeness.
-/

open Finset

theorem OMA.solution : type_of% @Green16.green_16_lower_bound := by
  have L : ∀ a b c d : Fin 5, (a + 3 * b : ℕ) % 5 = (2 * c + 2 * d) % 5 →
      (a * a + 3 * (b * b) : ℕ) % 5 = (2 * (c * c) + 2 * (d * d)) % 5 →
      (a : ℕ) = b ∧ (b : ℕ) = c ∧ (c : ℕ) = d := by
    decide +kernel
  have H (k : ℕ) : ∃ Q : ℕ → ℕ, (∀ t, Q t ≤ 4 * t) ∧ ∀ x ≤ k, ∀ y ≤ k, ∀ z w,
      x + 3 * y = 2 * z + 2 * w → Q x + 3 * Q y = 2 * Q z + 2 * Q w → x = y := by
    induction k with
    | zero => exact ⟨id, by simp; omega, by omega⟩
    | succ k h =>
      obtain ⟨Q, h, i⟩ := h
      refine ⟨fun t ↦ t % 5 * (t % 5) + 5 * Q (t / 5), fun t ↦ ?_, fun x _ y _ z w u v ↦ ?_⟩
      · have : t % 5 ≤ 4 := by omega
        dsimp
        linarith [h (t / 5), Nat.mul_le_mul_left (t % 5) this, t.div_add_mod 5]
      · dsimp at v
        have ⟨a, b, c⟩ := L ⟨x % 5, by omega⟩ ⟨y % 5, by omega⟩ ⟨z % 5, by omega⟩ ⟨w % 5, by omega⟩
          (by dsimp; omega) (by dsimp; omega)
        dsimp at a b c
        rw [a, b, c] at v
        have := i (x / 5) (by omega) (y / 5) (by omega) (z / 5) (w / 5) (by omega) (by omega)
        omega
  apply Asymptotics.IsBigO.of_bound 8
  filter_upwards [Filter.eventually_ge_atTop 16] with N _
  let m := N.sqrt / 4
  obtain ⟨Q, h, i⟩ := H m
  let F t := 1 + t + 4 * m * Q t
  have K : ∀ x < m, ∀ y < m, ∀ z < m, ∀ w < m, F x + 3 * F y = 2 * F z + 2 * F w → x = y := by
    intro x _ y _ z _ w _ u
    dsimp only [F] at u
    have e : Q x + 3 * Q y = 2 * Q z + 2 * Q w := by
      by_contra e
      rcases lt_or_gt_of_ne e with e | e <;> nlinarith
    exact i x (by omega) y (by omega) z w (by nlinarith) e
  have a := N.sqrt_le'
  have b := N.lt_succ_sqrt'
  have : m ≤ Green16.f N := by
    refine le_csSup ⟨N, ?_⟩ ⟨(range m).image F, ?_, ?_, ?_⟩
    · rintro _ ⟨B, h, _, rfl⟩
      simpa using card_le_card h
    · simp only [image_subset_iff, mem_range, mem_Icc, F]
      intro t _
      have := h t
      have : 4 * m ≤ N.sqrt := by omega
      constructor <;> nlinarith
    · simp only [Green16.SolutionFree, forall_mem_image, mem_range]
      intro x p y q z r w s n e
      simp [K x p y q z r w s e] at n
    · rw [card_image_of_injOn, card_range]
      intro x p y q e
      simp at p q
      exact K x p y q x p x p (by omega)
  have : 4 ≤ N.sqrt := Nat.le_sqrt'.2 (by omega)
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity), Real.norm_natCast, Real.sqrt_le_iff]
  exact ⟨by positivity, mod_cast (by nlinarith [(by omega : N.sqrt + 1 ≤ 8 * Green16.f N)])⟩

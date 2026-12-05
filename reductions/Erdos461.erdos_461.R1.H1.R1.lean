import OMAReductions.R_Erdos461_erdos_461_R1

/-!
Reduction of step Erdos461.erdos_461.R1.H1 (`f(n,t) ≥ c t` for large `t`, uniformly in `n`) by the height `n`.

* H1, heights `n ≤ t^2`. For `n ≤ t^(3/2)`: `(t-1)!` divides `∏_{j ≤ t} (n+j)` and is `t`-smooth, while each
  non-smooth `n+j` loses a factor `≥ t` to its smooth component, so `(t-1)! t^B ≤ (n+t)^t` for the number `B`
  of non-smooth positions; hence at least `15t/64` positions are `t`-smooth, and those carry distinct labels.
  For `t^(3/2) ≤ n ≤ t^2`: the argument of H2 with `q = 2` (four primes, the second-difference test), where
  `n ≥ t^(3/2)` keeps the phase derivative `≥ t^(-13/10)`. (Alternatively, Friedlander–Lagarias, J. Number
  Theory 25 (1987), Theorem 2.4, gives `≫ t` smooth integers in each window with `n ≤ t^2`.)
* H2, each power layer `t^(q-1) ≤ n ≤ t^q`, `q ≥ 3`, with a constant depending on `q`. Proof sketch: count
  positions divisible by some `d = p₁⋯p_{2q}`, distinct primes in `(t^a, t^b)`, `a = (1+ξ)/(2q)`,
  `b = (1+2ξ)/(2q)`, `ξ = 1/(100(2^q-2))`. Such `d > t`, so these positions carry distinct labels, and each
  position has at most `C(J, 2q)` such divisors, `J = ⌈(q+1)/a⌉`. The main term is `t ∑ 1/d ≫_q t`; the error
  `∑_d [ψ((n+t)/d) - ψ(n/d)]` is `O(t^(1-α/10))`, `α = 1/(2^q-2)`, by Vaaler's approximation and the
  classical `q`-th derivative test (as stated in Heath-Brown, arXiv:1601.04493, (1)) after Cauchy–Schwarz
  over `d = r v`. The literature has the linear bound only for `n + t ≤ t^(43/30)`.
* H3, the open core: the linear bound above some fixed polynomial height `t^K` (any `K` will do).
-/

-- Reduction Erdos461.erdos_461.R1.H1.R1 of step Erdos461.erdos_461.R1.H1
-- Splits the uniform linear bound by height: `n ≤ t^2`, each fixed power layer `t^(q-1) ≤ n ≤ t^q`
-- (`q ≥ 3`), and the range above some `t^K`.

namespace OMA.R_Erdos461_erdos_461_R1_H1_R1

open Filter Erdos461

/-- Heights up to `t^2`: for large `t`, `f(n,t) ≥ c t` for every `n ≤ t^2`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, n ≤ t ^ 2 → c * (t : ℝ) ≤ (f n t : ℝ)

/-- Linear bound on each fixed power layer `t^(q-1) ≤ n ≤ t^q`, with a constant depending on `q`. -/
def H2 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, t ^ (q - 1) ≤ n → n ≤ t ^ q →
    c * (t : ℝ) ≤ (f n t : ℝ)

/-- Open core: the linear bound above some fixed polynomial height. -/
def H3 : Prop :=
  ∃ K : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, t ^ K < n → c * (t : ℝ) ≤ (f n t : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos461_erdos_461_R1.H1 := by
  rintro ⟨c₁, hc₁, ev₁⟩ h₂ ⟨K, c₃, hc₃, ev₃⟩
  -- the linear bound below every fixed polynomial height
  have low : ∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ t : ℕ in atTop, ∀ n : ℕ, n ≤ t ^ k → c * (t : ℝ) ≤ (f n t : ℝ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      exact ⟨c₁, hc₁, ev₁⟩
    | succ k hk ih =>
      obtain ⟨c, hc, ev⟩ := ih
      obtain ⟨c', hc', ev'⟩ := h₂ (k + 1) (by omega)
      refine ⟨min c c', lt_min hc hc', (ev.and ev').mono fun t ht n hn => ?_⟩
      obtain ⟨h, h'⟩ := ht
      rcases le_or_gt n (t ^ k) with hn' | hn'
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans (h n hn')
      · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans (h' n ?_ hn)
        rw [Nat.add_sub_cancel]
        exact hn'.le
  obtain ⟨c, hc, ev⟩ := low (max K 2) (le_max_right _ _)
  refine ⟨min c c₃, lt_min hc hc₃, ((ev.and ev₃).and (eventually_ge_atTop 1)).mono fun t ht n => ?_⟩
  obtain ⟨⟨h, h₃⟩, ht1⟩ := ht
  rcases le_or_gt n (t ^ max K 2) with hn | hn
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans (h n hn)
  · have hK : t ^ K ≤ t ^ max K 2 := Nat.pow_le_pow_right ht1 (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans (h₃ n (by omega))

end OMA.R_Erdos461_erdos_461_R1_H1_R1

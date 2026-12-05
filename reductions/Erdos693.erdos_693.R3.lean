import FormalConjectures.ErdosProblems.«693»

/-!
# Reduction R3 of Erdős Problem 693: remove `n` and `k`
Credit: @MikhailLevit1987

Both hypotheses are statements about a single pair `(X, y)`: every window
`[X, X + (log X)^C]` contains a multiple of some `d ∈ (y, 2y)`.
`H1` covers the unbalanced range `y³ ≤ X`, `H2` the balanced range
`X ≤ y³`, `y² ≤ X` (almost squares). Neither mentions `k`, and `main`
derives the bound for all `k ≥ 2` with one exponent:

* `x ≥ n²`: apply the hypothesis with `X = x`, `y = n`;
* `x < n²`, small quotient `x/(n+1)`: lemma `rounded_hit` (from R1);
* `x < n²` otherwise: swap factors, `y = N = x / (2n)`; take two hits in
  `(N, 2N)`; their cofactors lie in `(n, 2n]`, and at most one of them can
  equal `2n`.

Conversely, the case `k = 2` of the target implies `H1` and `H2` (the same swap
with `n = X / (2y)`), so nothing is lost: R1.H2 (the part above `n²`) is
absorbed, and the open core is the symmetric two-regime statement.
-/

open Filter


namespace OMA.R_Erdos693_erdos_693_R3

open Erdos693

/-- Unbalanced range: a divisor `d ∈ (y, 2y)` with `y³ ≤ X`, in every window
`[X, X + (log X)^C]`. Uniform in `y`, no `n` and no `k`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, 2 ≤ y → y ^ 3 ≤ X →
    ∃ z d : ℕ, X ≤ z ∧ (z : ℝ) ≤ X + (Real.log X) ^ C ∧
      y < d ∧ d < 2 * y ∧ d ∣ z

/-- Balanced range (almost squares): a divisor `d ∈ (y, 2y)` with `X ≤ y³`, `y² ≤ X`,
in every window `[X, X + (log X)^C]`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, X ≤ y ^ 3 → y ^ 2 ≤ X →
    ∃ z d : ℕ, X ≤ z ∧ (z : ℝ) ≤ X + (Real.log X) ^ C ∧
      y < d ∧ d < 2 * y ∧ d ∣ z

/-- Small quotients (lemma `rounded_hit` from reduction R1 by Pixelstorm44). -/
lemma rounded_hit {m n B : ℕ} (hn : 5 ≤ n) (hm : n ≤ m)
    (hb : 3 ≤ B) (hsmall : m / (n+1) ≤ B) :
    ∃ z d : ℕ, m < z ∧ z ≤ m+B ∧ n < d ∧ d < 2*n ∧ d ∣ z := by
  by_cases hfirst : m+1 < 2*n
  · exact ⟨m+1, m+1, by omega, by omega, by omega, hfirst, dvd_refl _⟩
  by_cases hsecond : m < 2*(n+1)
  · exact ⟨(n+1)*2, n+1, by omega, by omega, by omega, by omega, dvd_mul_right _ _⟩
  let q := m / (n+1)
  have hq : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  have hqp : 0 < q := by omega
  have hlo : n+1 ≤ m/q := (Nat.le_div_iff_mul_le hqp).2 (Nat.mul_div_le _ _)
  have hnext : m < (n+1)*(q+1) := Nat.lt_mul_div_succ _ (by omega)
  have hsize : (n+1)*(q+1)+q ≤ (2*n)*q := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨b, hb'⟩ := Nat.exists_eq_add_of_le hq
    rw [ha, hb']
    nlinarith
  have hhi : m/q+1 < 2*n := by
    by_contra! h
    have := Nat.mul_le_mul_right q h
    have := Nat.div_mul_le_self m q
    nlinarith
  refine ⟨(m/q+1)*q, m/q+1, ?_, ?_, by omega, hhi, dvd_mul_right _ _⟩
  · simpa [Nat.mul_comm] using Nat.lt_mul_div_succ m hqp
  · have : q ≤ B := hsmall
    nlinarith [Nat.div_mul_le_self m q]

lemma one_le_log_of_three_le {X : ℕ} (hX : 3 ≤ X) : 1 ≤ Real.log X := by
  have he : Real.exp 1 ≤ (X : ℝ) := by
    have h1 := Real.exp_one_lt_d9
    have h2 : (3 : ℝ) ≤ X := by exact_mod_cast hX
    linarith
  have := Real.log_le_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at this

/-- H1 and H2 together: every `2 ≤ y` with `y² ≤ X`, window as a natural bound. -/
lemma S_nat (h1 : H1) (h2 : H2) : ∃ C X0 : ℕ, ∀ X Y y : ℕ, X0 ≤ X → X ≤ Y → 2 ≤ y →
    y ^ 2 ≤ X → ∃ z d : ℕ, X ≤ z ∧ z ≤ X + ⌊(Real.log (Y : ℝ)) ^ C⌋₊ ∧
      y < d ∧ d < 2 * y ∧ d ∣ z := by
  obtain ⟨C1, hC1⟩ := h1
  obtain ⟨C2, hC2⟩ := h2
  obtain ⟨X1, hX1⟩ := eventually_atTop.mp hC1
  obtain ⟨X2, hX2⟩ := eventually_atTop.mp hC2
  refine ⟨max C1 C2, max (max X1 X2) 3, ?_⟩
  intro X Y y hX hXY hy hy2
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hlog1 : 1 ≤ Real.log X := one_le_log_of_three_le hX3
  have hlogXY : Real.log X ≤ Real.log Y :=
    Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (by exact_mod_cast hXY)
  -- common step from a bound with exponent C' ≤ max C1 C2
  have key : ∀ C' : ℕ, C' ≤ max C1 C2 → ∀ z d : ℕ, X ≤ z →
      (z : ℝ) ≤ X + (Real.log X) ^ C' → y < d → d < 2 * y → d ∣ z →
      ∃ z d : ℕ, X ≤ z ∧ z ≤ X + ⌊(Real.log (Y : ℝ)) ^ (max C1 C2)⌋₊ ∧
        y < d ∧ d < 2 * y ∧ d ∣ z := by
    intro C' hC' z d hz1 hz2 hd1 hd2 hd3
    refine ⟨z, d, hz1, ?_, hd1, hd2, hd3⟩
    have hp1 : (Real.log X) ^ C' ≤ (Real.log X) ^ (max C1 C2) :=
      pow_le_pow_right₀ hlog1 hC'
    have hp2 : (Real.log X) ^ (max C1 C2) ≤ (Real.log Y) ^ (max C1 C2) :=
      pow_le_pow_left₀ (by linarith) hlogXY _
    have hcast : ((z - X : ℕ) : ℝ) ≤ (Real.log (Y : ℝ)) ^ (max C1 C2) := by
      rw [Nat.cast_sub hz1]
      linarith
    have := Nat.le_floor hcast
    omega
  by_cases hcube : y ^ 3 ≤ X
  · obtain ⟨z, d, h1, h2, h3, h4, h5⟩ :=
      hX1 X (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX) y hy hcube
    exact key C1 (le_max_left _ _) z d h1 h2 h3 h4 h5
  · obtain ⟨z, d, h1, h2, h3, h4, h5⟩ :=
      hX2 X (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX) y
        (by omega) hy2
    exact key C2 (le_max_right _ _) z d h1 h2 h3 h4 h5

/-- After swapping factors, the cofactor lies in `(n, 2n]`. -/
lemma cof_bound {n N W x z q e : ℕ} (hn : 1 ≤ n) (hNmul : N * (2 * n) ≤ x)
    (hNlt : x < 2 * n * (N + 1)) (hN : 2 * W + 2 ≤ N) (hz1 : x ≤ z)
    (hz2 : z ≤ x + (2 * W + 1)) (hq1 : N < q) (hq2 : q < 2 * N) (hz : z = q * e) :
    n < e ∧ e ≤ 2 * n := by
  constructor
  · by_contra h
    have h' : e ≤ n := not_lt.mp h
    have h1 : q * e ≤ q * n := Nat.mul_le_mul_left _ h'
    have h2 : (q + 1) * n ≤ (2 * N) * n := Nat.mul_le_mul_right _ hq2
    have h3 : (q + 1) * n = q * n + n := by ring
    have h4 : (2 * N) * n = N * (2 * n) := by ring
    rw [h3, h4] at h2
    linarith
  · by_contra h
    have h' : 2 * n < e := not_le.mp h
    have h1 : (N + 1) * (2 * n + 1) ≤ q * e := Nat.mul_le_mul hq1 h'
    have h2 : (N + 1) * (2 * n + 1) = 2 * n * (N + 1) + N + 1 := by ring
    rw [h2] at h1
    linarith

/-- Two points with divisors in `(N, 2N)`: one of them has a divisor in `(n, 2n)`
(a window shorter than `2n` holds at most one multiple of `2n`). -/
lemma swap_two_points {n N W x z1 q1 z2 q2 : ℕ} (hn : 1 ≤ n) (hW : 4 * W + 4 ≤ n)
    (hNmul : N * (2 * n) ≤ x) (hNlt : x < 2 * n * (N + 1)) (hN : 2 * W + 2 ≤ N)
    (hz1a : x ≤ z1) (hz1b : z1 ≤ x + W) (hq1a : N < q1) (hq1b : q1 < 2 * N)
    (hq1c : q1 ∣ z1)
    (hz2a : z1 + 1 ≤ z2) (hz2b : z2 ≤ z1 + 1 + W) (hq2a : N < q2) (hq2b : q2 < 2 * N)
    (hq2c : q2 ∣ z2) :
    ∃ z d : ℕ, x ≤ z ∧ z ≤ x + (4 * W + 3) ∧ n < d ∧ d < 2 * n ∧ d ∣ z := by
  obtain ⟨e1, he1⟩ := hq1c
  obtain ⟨e2, he2⟩ := hq2c
  obtain ⟨he1a, he1b⟩ :=
    cof_bound hn hNmul hNlt hN hz1a (by omega) hq1a hq1b he1
  obtain ⟨he2a, he2b⟩ :=
    cof_bound hn hNmul hNlt hN (by omega) (by omega) hq2a hq2b he2
  by_cases h1 : e1 = 2 * n
  · by_cases h2 : e2 = 2 * n
    · exfalso
      rw [h1] at he1
      rw [h2] at he2
      have hlt : q1 < q2 := by
        by_contra h
        have h' : q2 ≤ q1 := not_lt.mp h
        have : q2 * (2 * n) ≤ q1 * (2 * n) := Nat.mul_le_mul_right _ h'
        omega
      have h3 : (q1 + 1) * (2 * n) ≤ q2 * (2 * n) := Nat.mul_le_mul_right _ hlt
      have h4 : (q1 + 1) * (2 * n) = q1 * (2 * n) + 2 * n := by ring
      rw [h4] at h3
      omega
    · exact ⟨z2, e2, by omega, by omega, he2a, by omega, Dvd.intro_left q2 he2.symm⟩
  · exact ⟨z1, e1, hz1a, by omega, he1a, by omega, Dvd.intro_left q1 he1.symm⟩

/-- A hit within distance `4W+3` of every `n < x ≤ n^k`. -/
lemma hit {n k W X0 : ℕ}
    (hS : ∀ X y : ℕ, X0 ≤ X → X ≤ n ^ (k+1) → 2 ≤ y → y ^ 2 ≤ X →
      ∃ z d : ℕ, X ≤ z ∧ z ≤ X + W ∧ y < d ∧ d < 2 * y ∧ d ∣ z)
    (hn5 : 5 ≤ n) (hX0 : X0 ≤ n) (hW : 4 * W + 4 ≤ n) (hk : 2 ≤ k)
    (x : ℕ) (hx1 : n < x) (hx2 : x ≤ n ^ k) :
    ∃ z d : ℕ, x ≤ z ∧ z ≤ x + (4 * W + 3) ∧ n < d ∧ d < 2 * n ∧ d ∣ z := by
  have hpow : n ^ 3 ≤ n ^ (k+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow2 : n ^ 2 ≤ n ^ k := Nat.pow_le_pow_right (by omega) hk
  have hk1 : n ^ k ≤ n ^ (k+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hxY : x ≤ n ^ (k+1) := le_trans hx2 hk1
  by_cases hA : n ^ 2 ≤ x
  · -- above the square: a divisor in (n, 2n) directly
    obtain ⟨z, d, h1, h2, h3, h4, h5⟩ := hS x n (by omega) hxY (by omega) hA
    exact ⟨z, d, h1, by omega, h3, h4, h5⟩
  have hA' : x < n ^ 2 := not_le.mp hA
  by_cases hB0 : (x - 1) / (n + 1) ≤ 4 * W + 4
  · -- small quotients
    obtain ⟨z, d, h1, h2, h3, h4, h5⟩ :=
      rounded_hit (m := x - 1) (B := 4 * W + 4) hn5 (by omega) (by omega) hB0
    exact ⟨z, d, by omega, by omega, h3, h4, h5⟩
  have hB0' : 4 * W + 4 < (x - 1) / (n + 1) := not_le.mp hB0
  -- swap the factors: N = x / (2n)
  have hT : (4 * W + 5) * (n + 1) ≤ x - 1 :=
    (Nat.le_div_iff_mul_le (by omega)).1 hB0'
  have hT' : (4 * W + 5) * (n + 1) ≤ x := le_trans hT (Nat.sub_le x 1)
  obtain ⟨N, hNdef⟩ : ∃ N, N = x / (2 * n) := ⟨_, rfl⟩
  have hNmul : N * (2 * n) ≤ x := by
    rw [hNdef]; exact Nat.div_mul_le_self x (2 * n)
  have hNlt : x < 2 * n * (N + 1) := by
    rw [hNdef]; exact Nat.lt_mul_div_succ x (by omega)
  have hN : 2 * W + 2 ≤ N := by
    have e : (2 * W + 2) * (2 * n) ≤ (4 * W + 5) * (n + 1) := by nlinarith
    rw [hNdef]
    exact (Nat.le_div_iff_mul_le (by omega)).2 (le_trans e hT')
  have hNn : N ≤ 2 * n := by
    by_contra h
    have h' : 2 * n + 1 ≤ N := not_le.mp h
    have h1 : (2 * n + 1) * (2 * n) ≤ N * (2 * n) := Nat.mul_le_mul_right _ h'
    have h2 : n ^ 2 ≤ (2 * n + 1) * (2 * n) := by nlinarith
    omega
  have hNsq : N ^ 2 ≤ x := by
    have h1 : N * N ≤ N * (2 * n) := Nat.mul_le_mul_left _ hNn
    have h2 : N ^ 2 = N * N := by ring
    omega
  obtain ⟨z1, q1, hz1a, hz1b, hq1a, hq1b, hq1c⟩ :=
    hS x N (by omega) hxY (by omega) hNsq
  have hcube : n ^ 2 + n ≤ n ^ 3 := by
    have h3 : n ^ 3 = n * n ^ 2 := by ring
    have h4 : 2 * n ≤ n ^ 2 := by nlinarith
    have h5 : 2 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨z2, q2, hz2a, hz2b, hq2a, hq2b, hq2c⟩ :=
    hS (z1 + 1) N (by omega) (by omega) (by omega) (by omega)
  exact swap_two_points (by omega) hW hNmul hNlt hN hz1a hz1b hq1a hq1b hq1c
    hz2a hz2b hq2a hq2b hq2c

/-- Hits within distance `M` bound the maximal gap. -/
lemma gap_of_hit {k n M : ℕ} {L : ℝ} (hL : (M : ℝ) + 1 ≤ L)
    (h : ∀ x : ℕ, n < x → x ≤ n ^ k →
      ∃ z d : ℕ, x ≤ z ∧ z ≤ x + M ∧ n < d ∧ d < 2 * n ∧ d ∣ z) :
    MaxGapAtMost (divisorWindowSet k n) L := by
  intro a b ⟨ha, hb, hab, hcons⟩
  by_contra hgap'
  have hgap : L < (b : ℝ) - a := not_le.mp hgap'
  have hlt : a + M + 1 < b := by
    have : ((a + M + 1 : ℕ) : ℝ) < b := by push_cast; linarith
    exact_mod_cast this
  simp only [divisorWindowSet, Finset.mem_filter, Finset.mem_Icc] at ha hb
  obtain ⟨z, d, hz1, hz2, hd1, hd2, hd3⟩ := h (a + 1) (by omega) (by omega)
  apply hcons z _ (by omega) (by omega)
  simp only [divisorWindowSet, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨⟨by omega, by omega⟩, ⟨d, ?_⟩⟩
  simp only [Finset.mem_filter, Finset.mem_Ioo]
  exact ⟨⟨hd1, hd2⟩, hd3⟩

theorem main : H1 → H2 → type_of% @Erdos693.erdos_693 := by
  intro h1 h2
  obtain ⟨C, X0, hS⟩ := S_nat h1 h2
  refine ⟨C + 2, fun k hk => ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ^ (C + 2) ≤ n := by
    have hb := (Real.isLittleO_pow_log_id_atTop (n := C + 2)).bound zero_lt_one
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hb] with n hn
    simp only [Real.norm_eq_abs, id, one_mul] at hn
    calc Real.log (n : ℝ) ^ (C + 2) ≤ |Real.log (n : ℝ) ^ (C + 2)| := le_abs_self _
      _ ≤ |(n : ℝ)| := hn
      _ = n := abs_of_nonneg (Nat.cast_nonneg n)
  filter_upwards [hlog.eventually_ge_atTop (4 * ((k : ℝ) + 1) ^ C + 4), hsmall,
    eventually_ge_atTop (max X0 5)] with n hn1 hn2 hn3
  have hn5 : 5 ≤ n := le_trans (le_max_right _ _) hn3
  have hnX0 : X0 ≤ n := le_trans (le_max_left _ _) hn3
  set a := Real.log (n : ℝ) with ha
  set K : ℝ := ((k : ℝ) + 1) ^ C with hK
  have hK1 : 1 ≤ K := one_le_pow₀ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have ha1 : 1 ≤ a := by linarith
  set W := ⌊(Real.log ((n ^ (k + 1) : ℕ) : ℝ)) ^ C⌋₊ with hWdef
  have hW : (W : ℝ) ≤ K * a ^ C := by
    have hlogY : Real.log ((n ^ (k + 1) : ℕ) : ℝ) = ((k : ℝ) + 1) * a := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      ring
    have hnn : 0 ≤ (Real.log ((n ^ (k + 1) : ℕ) : ℝ)) ^ C := by
      rw [hlogY]; positivity
    calc (W : ℝ) ≤ (Real.log ((n ^ (k + 1) : ℕ) : ℝ)) ^ C := Nat.floor_le hnn
      _ = K * a ^ C := by rw [hlogY, mul_pow]
  have haC : 1 ≤ a ^ C := one_le_pow₀ ha1
  have hF1 : 4 * (W : ℝ) + 4 ≤ a ^ (C + 2) := by
    have ha2 : 4 * K + 4 ≤ a ^ 2 := by nlinarith
    calc 4 * (W : ℝ) + 4 ≤ 4 * (K * a ^ C) + 4 * a ^ C := by linarith
      _ = a ^ C * (4 * K + 4) := by ring
      _ ≤ a ^ C * a ^ 2 := by gcongr
      _ = a ^ (C + 2) := by ring
  have hF2 : 4 * W + 4 ≤ n := by
    have : ((4 * W + 4 : ℕ) : ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  apply gap_of_hit (M := 4 * W + 3)
  · push_cast; linarith
  · intro x hx1 hx2
    exact hit (fun X y h0 h1 => hS X (n ^ (k + 1)) y h0 h1) hn5 hnX0 hF2 hk x hx1 hx2

end OMA.R_Erdos693_erdos_693_R3

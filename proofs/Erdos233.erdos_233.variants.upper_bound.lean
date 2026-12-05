import FormalConjectures.ErdosProblems.«233»

/-!
Cramér's conditional bound for Erdős Problem 233: under the Riemann hypothesis the sum of the
squares of the first `N` prime gaps is `O(N (log N)^4)`.

Route (Selberg 1943, with a second difference of `psi1` in place of `theta(y + h) - theta(y)`).
* Reduction: large gaps in a dyadic block force `d^2 y^2 - D2(d, y)` to be large on a set of
  measure comparable to the gap, where `D2` is the second difference of
  `psi1(t) = sum of Lambda(n) (t - n)`; a dyadic summation over gap sizes and blocks finishes.
* `H1`: the explicit formula for `D2` over the nontrivial zeros of zeta (Hadamard product of xi
  and a weighted Perron formula).
* `H2`: under RH, the mean square of the zero sum over `[x, 4x]`, from the zero density and a
  Gaussian-weighted mean value.
* The Hadamard quotient of an entire function of order one is shown to have constant logarithmic
  derivative through the Poisson-Jensen formula and the first main theorem bound for the
  proximity function, followed by a Cauchy estimate.
-/
namespace OMA.R_Erdos233_erdos_233_variants_upper_bound_R1

/-- The explicit formula for the second difference of `psi1`, over the nontrivial zeros of `ζ`
counted with multiplicity. -/
def H1 : Prop :=
  ∀ δ y : ℝ, 0 < δ → 1 ≤ y →
    ‖((((∑ n ∈ Finset.range (⌊y * (1 + 2 * δ)⌋₊ + 1),
            (ArithmeticFunction.vonMangoldt n : ℝ) * (y * (1 + 2 * δ) - n))
        - 2 * (∑ n ∈ Finset.range (⌊y * (1 + δ)⌋₊ + 1),
            (ArithmeticFunction.vonMangoldt n : ℝ) * (y * (1 + δ) - n))
        + (∑ n ∈ Finset.range (⌊y⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * (y - n)))
        - δ ^ 2 * y ^ 2 : ℝ) : ℂ)
      + ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * ((y : ℂ) ^ ((ρ : ℂ) + 1) *
            ((((1 + 2 * δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 2 * ((1 + δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) + 1)
              / ((ρ : ℂ) * ((ρ : ℂ) + 1))))‖ ≤ 6

/-- Under RH, the mean square over `[x, 4x]` of the zero sum of `H1` is
`≪ x⁴ δ³ log²(2/δ)`. -/
def H2 : Prop :=
  RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
    IntervalIntegrable (fun y : ℝ =>
      ‖∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * ((y : ℂ) ^ ((ρ : ℂ) + 1) *
            ((((1 + 2 * δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 2 * ((1 + δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) + 1)
              / ((ρ : ℂ) * ((ρ : ℂ) + 1))))‖ ^ 2) MeasureTheory.volume x (4 * x) ∧
    ∫ y in x..4 * x,
      ‖∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * ((y : ℂ) ^ ((ρ : ℂ) + 1) *
            ((((1 + 2 * δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 2 * ((1 + δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) + 1)
              / ((ρ : ℂ) * ((ρ : ℂ) + 1))))‖ ^ 2
      ≤ C * x ^ 4 * δ ^ 3 * Real.log (2 / δ) ^ 2

section

open Nat

lemma nth_lt_of_lt_idx {n m : ℕ} (h : n < Nat.primeCounting' m) : nth Nat.Prime n < m :=
  Nat.nth_lt_of_lt_count h

lemma le_nth_of_idx_le {n m : ℕ} (h : Nat.primeCounting' m ≤ n) : m ≤ nth Nat.Prime n :=
  (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).1 h

lemma mem_block {x n : ℕ} (h : n ∈ (Finset.Ico (Nat.primeCounting' x) (Nat.primeCounting' (2 * x)))) :
    x ≤ nth Nat.Prime n ∧ nth Nat.Prime n < 2 * x := by
  rw [Finset.mem_Ico] at h
  exact ⟨le_nth_of_idx_le h.1, nth_lt_of_lt_idx h.2⟩

lemma not_prime_between {n m : ℕ} (h1 : nth Nat.Prime n < m) (h2 : m < nth Nat.Prime (n + 1)) :
    ¬ m.Prime := by
  intro hm
  have e := Nat.nth_count hm
  rw [← e] at h1 h2
  rw [Nat.nth_lt_nth Nat.infinite_setOfPred_prime] at h1 h2
  omega

lemma nth_succ_le_two_mul (n : ℕ) : nth Nat.Prime (n + 1) ≤ 2 * nth Nat.Prime n := by
  have h0 : nth Nat.Prime n ≠ 0 := (Nat.prime_nth_prime n).ne_zero
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ h0
  have e := Nat.nth_count hq
  rw [← e] at hlt hle
  rw [Nat.nth_lt_nth Nat.infinite_setOfPred_prime] at hlt
  exact le_trans ((Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 hlt) hle

lemma nth_le_nth_succ (n : ℕ) : nth Nat.Prime n ≤ nth Nat.Prime (n + 1) :=
  (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 (Nat.le_succ n)

lemma primeGap_cast (n : ℕ) :
    (primeGap n : ℝ) = (nth Nat.Prime (n + 1) : ℝ) - nth Nat.Prime n := by
  unfold primeGap
  rw [Nat.cast_sub (nth_le_nth_succ n)]

lemma sum_Ico_primeGap (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (primeGap n : ℝ) = (nth Nat.Prime b : ℝ) - nth Nat.Prime a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Finset.sum_Ico_eq_sum_range, show a + k - a = k by omega]
  simp_rw [primeGap_cast, show ∀ i, a + i + 1 = a + (i + 1) from fun i => by ring]
  exact Finset.sum_range_sub (fun i => (nth Nat.Prime (a + i) : ℝ)) k

lemma sum_block_primeGap_le (x : ℕ) :
    ∑ n ∈ (Finset.Ico (Nat.primeCounting' x) (Nat.primeCounting' (2 * x))), (primeGap n : ℝ) ≤ 4 * x := by
  by_cases hab : Nat.primeCounting' x < Nat.primeCounting' (2 * x)
  · rw [sum_Ico_primeGap _ _ hab.le]
    have hb : Nat.primeCounting' (2 * x) - 1 ∈ (Finset.Ico (Nat.primeCounting' x) (Nat.primeCounting' (2 * x))) := by
      rw [Finset.mem_Ico]; omega
    have h1 := (mem_block hb).2
    have h2 := nth_succ_le_two_mul (Nat.primeCounting' (2 * x) - 1)
    rw [show Nat.primeCounting' (2 * x) - 1 + 1 = Nat.primeCounting' (2 * x) by omega] at h2
    have h3 : (nth Nat.Prime (Nat.primeCounting' (2 * x)) : ℝ) ≤ 4 * x := by
      exact_mod_cast (by omega : nth Nat.Prime (Nat.primeCounting' (2 * x)) ≤ 4 * x)
    have h4 : (0 : ℝ) ≤ nth Nat.Prime (Nat.primeCounting' x) := Nat.cast_nonneg _
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

end

section

open Real Chebyshev Finset

lemma theta_sub_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    θ b - θ a ≤ Real.log b * (b - a + 1) := by
  have hfl : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
  have hsplit : θ b = θ a + ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊ with p.Prime, Real.log p := by
    simp only [theta, sum_filter]
    rw [sum_Ioc_consecutive _ (Nat.zero_le _) hfl]
  rw [hsplit, add_sub_cancel_left]
  have hb1 : 1 ≤ b := ha.trans hab
  calc ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊ with p.Prime, Real.log p
      ≤ ∑ p ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, Real.log b := by
        rw [sum_filter]
        refine sum_le_sum fun p hp => ?_
        split_ifs with h
        · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast h.one_lt.le
          have hpb : (p : ℝ) ≤ b := by
            have := (mem_Ioc.1 hp).2
            exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
          exact Real.log_le_log (by linarith) hpb
        · exact Real.log_nonneg hb1
    _ = ((⌊b⌋₊ - ⌊a⌋₊ : ℕ) : ℝ) * Real.log b := by
        rw [sum_const, Nat.card_Ioc, nsmul_eq_mul]
    _ ≤ (b - a + 1) * Real.log b := by
        gcongr
        · exact Real.log_nonneg hb1
        · rw [Nat.cast_sub hfl]
          have h1 := Nat.floor_le (show 0 ≤ b by linarith)
          have h2 := Nat.lt_floor_add_one a
          linarith
    _ = Real.log b * (b - a + 1) := by ring

lemma rpow_sub_rpow_le_sqrt {A B : ℝ} (hA : 1 ≤ A) (hAB : A ≤ B) {k : ℕ} (hk : 2 ≤ k) :
    B ^ ((1 : ℝ) / k) - A ^ ((1 : ℝ) / k) ≤ (B - A) / Real.sqrt A := by
  have hA0 : 0 < A := by linarith
  have hk' : (1 : ℝ) / k ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (by omega : 1 * 2 ≤ 1 * k)
  have hk0 : (0 : ℝ) ≤ 1 / k := by positivity
  have hq : 1 ≤ B / A := by rw [le_div_iff₀ hA0]; linarith
  have e1 : B ^ ((1 : ℝ) / k) = A ^ ((1 : ℝ) / k) * (B / A) ^ ((1 : ℝ) / k) := by
    rw [Real.div_rpow (by linarith) hA0.le, mul_div_cancel₀]
    exact (Real.rpow_pos_of_pos hA0 _).ne'
  have h1 : A ^ ((1 : ℝ) / k) ≤ A ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hA hk'
  have h2 : (B / A) ^ ((1 : ℝ) / k) ≤ (B / A) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hq hk'
  have h3 : 1 ≤ (B / A) ^ ((1 : ℝ) / k) := Real.one_le_rpow hq hk0
  have hsA : A ^ ((1 : ℝ) / 2) = Real.sqrt A := (Real.sqrt_eq_rpow A).symm
  have hsq : (B / A) ^ ((1 : ℝ) / 2) = Real.sqrt B / Real.sqrt A := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div' _ hA0.le]
  have hsA0 : 0 < Real.sqrt A := Real.sqrt_pos.2 hA0
  have key : B ^ ((1 : ℝ) / k) - A ^ ((1 : ℝ) / k) ≤ Real.sqrt B - Real.sqrt A := by
    rw [e1]
    have : A ^ ((1 : ℝ) / k) * ((B / A) ^ ((1 : ℝ) / k) - 1)
        ≤ A ^ ((1 : ℝ) / 2) * ((B / A) ^ ((1 : ℝ) / 2) - 1) :=
      mul_le_mul h1 (by linarith) (by linarith) (Real.rpow_nonneg hA0.le _)
    rw [hsA, hsq, mul_sub, mul_sub, mul_div_cancel₀ _ hsA0.ne', mul_one, mul_one] at this
    linarith
  have hsB : Real.sqrt A ≤ Real.sqrt B := Real.sqrt_le_sqrt hAB
  have : Real.sqrt B - Real.sqrt A ≤ (B - A) / Real.sqrt A := by
    rw [le_div_iff₀ hsA0]
    have hA' := Real.mul_self_sqrt hA0.le
    have hB' := Real.mul_self_sqrt (show 0 ≤ B by linarith)
    nlinarith
  linarith

/-- The proper prime powers in `(A, B]` carry `Λ`-mass at most
`(log B / log 2) · log B · ((B − A)/√A + 1)`. -/
theorem psi_sub_theta_window {A B : ℝ} (hA : 2 ≤ A) (hAB : A ≤ B) :
    (ψ B - θ B) - (ψ A - θ A)
      ≤ (Real.log B / Real.log 2) * Real.log B * ((B - A) / Real.sqrt A + 1) := by
  set N := ⌊Real.log B / Real.log 2⌋₊ with hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNA : ⌊Real.log A / Real.log 2⌋₊ ≤ N :=
    Nat.floor_le_floor (div_le_div_of_nonneg_right
      (Real.log_le_log (by linarith) hAB) hl2.le)
  rw [psi_eq_theta_add_sum_theta' (hA.trans hAB) le_rfl,
    psi_eq_theta_add_sum_theta' hA hNA, ← hN]
  simp only [add_sub_cancel_left]
  rw [← sum_sub_distrib]
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hlB : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hterm : ∀ k ∈ Icc 2 N, θ (B ^ ((1 : ℝ) / k)) - θ (A ^ ((1 : ℝ) / k))
      ≤ Real.log B * ((B - A) / Real.sqrt A + 1) := by
    intro k hk
    have hk2 : 2 ≤ k := (mem_Icc.1 hk).1
    have hk0 : (0 : ℝ) ≤ 1 / k := by positivity
    have ha1 : 1 ≤ A ^ ((1 : ℝ) / k) := Real.one_le_rpow (by linarith) hk0
    have hab : A ^ ((1 : ℝ) / k) ≤ B ^ ((1 : ℝ) / k) :=
      Real.rpow_le_rpow (by linarith) hAB hk0
    refine (theta_sub_le ha1 hab).trans ?_
    have hlog : Real.log (B ^ ((1 : ℝ) / k)) ≤ Real.log B := by
      rw [Real.log_rpow (by linarith)]
      have : (1 : ℝ) / k ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
    have hd := rpow_sub_rpow_le_sqrt (by linarith) hAB hk2
    have hpos : 0 ≤ B ^ ((1 : ℝ) / k) - A ^ ((1 : ℝ) / k) + 1 := by linarith
    calc Real.log (B ^ ((1 : ℝ) / k)) * (B ^ ((1 : ℝ) / k) - A ^ ((1 : ℝ) / k) + 1)
        ≤ Real.log B * (B ^ ((1 : ℝ) / k) - A ^ ((1 : ℝ) / k) + 1) :=
          mul_le_mul_of_nonneg_right hlog hpos
      _ ≤ Real.log B * ((B - A) / Real.sqrt A + 1) := by gcongr
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
  have hcard : ((N + 1 - 2 : ℕ) : ℝ) ≤ Real.log B / Real.log 2 := by
    have : ((N + 1 - 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : N + 1 - 2 ≤ N)
    exact this.trans (Nat.floor_le (div_nonneg hlB hl2.le))
  have hnn : 0 ≤ Real.log B * ((B - A) / Real.sqrt A + 1) := by
    have : 0 ≤ (B - A) / Real.sqrt A := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    positivity
  calc ((N + 1 - 2 : ℕ) : ℝ) * (Real.log B * ((B - A) / Real.sqrt A + 1))
      ≤ Real.log B / Real.log 2 * (Real.log B * ((B - A) / Real.sqrt A + 1)) :=
        mul_le_mul_of_nonneg_right hcard hnn
    _ = _ := by ring

end

section

open Complex MeasureTheory intervalIntegral Chebyshev ArithmeticFunction

lemma psi1_eq_sum_pos (f : ℝ → ℝ) (hf : ∀ t, f t = ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * (t - n)) {t : ℝ} (ht : 0 ≤ t) {M : ℕ} (hM : ⌊t⌋₊ + 1 ≤ M) :
    f t = ∑ n ∈ Finset.range M, (Λ n : ℝ) * max (t - n) 0 := by
  rw [hf]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hM)]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hn
    have : (n : ℝ) ≤ t := (Nat.cast_le.2 hn).trans (Nat.floor_le ht)
    rw [max_eq_left (by linarith)]
  · intro n _ hn
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hn
    have : t < n := (Nat.floor_lt ht).1 hn
    rw [max_eq_right (by linarith), mul_zero]

lemma tent_le (y H a : ℝ) (hH : 0 < H) :
    max (y + 2 * H - a) 0 - 2 * max (y + H - a) 0 + max (y - a) 0
      ≤ if y < a ∧ a < y + 2 * H then H else 0 := by
  rcases le_or_gt a y with h1 | h1
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
      if_neg (show ¬(y < a ∧ a < y + 2 * H) by intro h; linarith [h.1])]
    linarith
  rcases lt_or_ge a (y + H) with h2 | h2
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
      if_pos ⟨h1, by linarith⟩]
    linarith
  rcases lt_or_ge a (y + 2 * H) with h3 | h3
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith),
      if_pos ⟨h1, h3⟩]
    linarith
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  split_ifs <;> linarith

/-- The Λ-side of `D2` when the window `(y, y(1+2δ))` contains no prime. -/
lemma D2_le (f : ℝ → ℝ) (hf : ∀ t, f t = ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * (t - n)) {δ y : ℝ} (hy : 0 < y) (hδ : 0 < δ)
    (hnp : ∀ n : ℕ, y < n → (n : ℝ) < y * (1 + 2 * δ) → ¬ n.Prime) :
    (f (y * (1 + 2 * δ)) - 2 * f (y * (1 + δ)) + f y) ≤ δ * y * ((ψ (y * (1 + 2 * δ)) - θ (y * (1 + 2 * δ))) - (ψ y - θ y)) := by
  set B := y * (1 + 2 * δ) with hB
  set H := δ * y with hH
  have hH0 : 0 < H := mul_pos hδ hy
  set M := ⌊B⌋₊ + 1 with hM
  have hyB : y ≤ B := by rw [hB]; nlinarith
  have hyM : y * (1 + δ) ≤ B := by rw [hB]; nlinarith
  have e1 := psi1_eq_sum_pos f hf (t := B) (by linarith) (M := M) le_rfl
  have e2 := psi1_eq_sum_pos f hf (t := y * (1 + δ)) (by nlinarith) (M := M)
    (by have := Nat.floor_le_floor hyM; omega)
  have e3 := psi1_eq_sum_pos f hf (t := y) hy.le (M := M)
    (by have := Nat.floor_le_floor hyB; omega)
  have hD : (f (y * (1 + 2 * δ)) - 2 * f (y * (1 + δ)) + f y) = ∑ n ∈ Finset.range M, (Λ n : ℝ) *
      (max (y + 2 * H - n) 0 - 2 * max (y + H - n) 0 + max (y - n) 0) := by
    rw [← hB, e1, e2, e3, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show y + 2 * H = B by rw [hB, hH]; ring, show y + H = y * (1 + δ) by rw [hH]; ring]
    ring
  set P : ℕ → Prop := fun n => ⌊y⌋₊ < n ∧ n ≤ ⌊B⌋₊ ∧ ¬ n.Prime with hP
  have hstep : (f (y * (1 + 2 * δ)) - 2 * f (y * (1 + δ)) + f y) ≤ ∑ n ∈ Finset.range M, (Λ n : ℝ) * (if P n then H else 0) := by
    rw [hD]
    refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
    refine (tent_le y H n hH0).trans ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso
      apply h2
      refine ⟨(Nat.floor_lt hy.le).2 h1.1, Nat.le_floor ?_, hnp n h1.1 ?_⟩
      · have : y + 2 * H = B := by rw [hB, hH]; ring
        linarith [h1.2]
      · have : y + 2 * H = B := by rw [hB, hH]; ring
        linarith [h1.2]
    · exact hH0.le
    · exact le_rfl
  have hsum : ∑ n ∈ Finset.range M, (Λ n : ℝ) * (if P n then H else 0)
      = H * ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊B⌋₊ with ¬ n.Prime, (Λ n : ℝ) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    rw [← Finset.sum_subset (s₁ := Finset.Ioc ⌊y⌋₊ ⌊B⌋₊) (s₂ := Finset.range M)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Ioc] at hn
      by_cases hp : n.Prime
      · simp [hP, hp]
      · simp [hP, hp, hn.1, hn.2, mul_comm]
    · intro n hn; rw [Finset.mem_Ioc] at hn; rw [Finset.mem_range]; omega
    · intro n _ hn
      rw [Finset.mem_Ioc] at hn
      have : ¬ P n := fun h => hn ⟨h.1, h.2.1⟩
      simp [this]
  have hpt : (ψ B - θ B) - (ψ y - θ y) = ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊B⌋₊ with ¬ n.Prime, (Λ n : ℝ) := by
    rw [psi_sub_theta_eq_sum_not_prime, psi_sub_theta_eq_sum_not_prime, Finset.sum_filter,
      Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_Ioc_consecutive _ (Nat.zero_le ⌊y⌋₊) (Nat.floor_le_floor hyB)]
    ring
  rw [hpt]
  exact hstep.trans hsum.le

/-- Eventually `16 log²(5x)/log 2 ≤ √x`. -/
lemma eventually_log_sq_le_sqrt :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 16 * (Real.log (5 * X) ^ 2 / Real.log 2) ≤ Real.sqrt X := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ho := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show 0 < Real.log 2 / 64 by positivity)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.1 ho
  refine ⟨max X₁ 5, fun X hX => ?_⟩
  have hX5 : 5 ≤ X := le_of_max_le_right hX
  have hX0 : 0 < X := by linarith
  have h := hX₁ X (le_of_max_le_left hX)
  have hlX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hlX _),
    abs_of_nonneg (Real.rpow_nonneg hX0.le _), Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have h5 : Real.log (5 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) hX0.ne']
    have : Real.log 5 ≤ Real.log X := Real.log_le_log (by norm_num) hX5
    linarith
  have h5' : 0 ≤ Real.log (5 * X) := Real.log_nonneg (by linarith)
  have hsq : Real.log (5 * X) ^ 2 ≤ 4 * Real.log X ^ 2 := by nlinarith
  rw [div_eq_mul_inv]
  have : 16 * (Real.log (5 * X) ^ 2 * (Real.log 2)⁻¹) ≤ 64 * Real.log X ^ 2 / Real.log 2 := by
    rw [mul_comm (Real.log (5 * X) ^ 2), ← mul_assoc, le_div_iff₀ hl2]
    field_simp
    nlinarith
  refine this.trans ?_
  rw [div_le_iff₀ hl2]
  nlinarith

lemma gap_arith {Sg Cm X h δ : ℝ} (hCm : 0 < Cm) (hX5 : 5 ≤ X) (hh0 : 0 < h) (hh1 : 1 ≤ h)
    (hhx : h ≤ X / 8) (hδdef : δ = h / X) (_hSnn : 0 ≤ Sg)
    (htot : Sg * (h ^ 4 / 4 / 2) ≤ Cm * X ^ 4 * δ ^ 3 * Real.log (2 / δ) ^ 2) :
    Sg ≤ 32 * Cm * X * Real.log X ^ 2 / h := by
  have hX0 : 0 < X := by linarith
  have hδ0 : 0 < δ := by rw [hδdef]; positivity
  have hlog2δ : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by
    rw [le_div_iff₀ hδ0, one_mul, hδdef, div_le_iff₀ hX0]; linarith)
  have hlog2δ' : Real.log (2 / δ) ≤ 2 * Real.log X := by
    have : 2 / δ ≤ X ^ 2 := by
      rw [div_le_iff₀ hδ0, hδdef]
      field_simp
      nlinarith
    calc Real.log (2 / δ) ≤ Real.log (X ^ 2) := Real.log_le_log (by positivity) this
      _ = 2 * Real.log X := by rw [Real.log_pow]; push_cast; ring
  have hL2 : Real.log (2 / δ) ^ 2 ≤ 4 * Real.log X ^ 2 := by nlinarith
  have hX4 : X ^ 4 * δ ^ 3 = X * h ^ 3 := by rw [hδdef]; field_simp
  rw [mul_assoc Cm, mul_assoc Cm, hX4] at htot
  rw [le_div_iff₀ hh0]
  have hh3 : 0 < h ^ 3 := by positivity
  have key : Sg * h * (h ^ 3 / 8) ≤ (32 * Cm * X * Real.log X ^ 2) * (h ^ 3 / 8) := by
    have e : Sg * h * (h ^ 3 / 8) = Sg * (h ^ 4 / 4 / 2) := by ring
    rw [e]
    refine htot.trans ?_
    have : Cm * (X * h ^ 3 * Real.log (2 / δ) ^ 2) ≤ Cm * (X * h ^ 3 * (4 * Real.log X ^ 2)) := by
      gcongr
    nlinarith
  have := le_of_mul_le_mul_right key (by positivity)
  linarith

theorem gap_sum (f : ℝ → ℝ) (hf : ∀ t, f t = ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * (t - n)) (G : ℝ → ℝ → ℝ)
    (hD : ∀ δ y : ℝ, 0 < δ → 1 ≤ y → |(f (y * (1 + 2 * δ)) - 2 * f (y * (1 + δ)) + f y) - δ ^ 2 * y ^ 2| ≤ 6 + G δ y)
    (hms : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      IntervalIntegrable (fun y => G δ y ^ 2) volume x (4 * x) ∧
      ∫ y in x..4 * x, G δ y ^ 2 ≤ C * x ^ 4 * δ ^ 3 * Real.log (2 / δ) ^ 2) : ∃ C X₀ : ℝ, 0 < C ∧ ∀ x : ℕ, X₀ ≤ x →
    ∀ h : ℝ, 16 * (Real.log (5 * x) ^ 2 / Real.log 2) ≤ h → h ≤ x / 8 →
    ∑ n ∈ ((Finset.Ico (Nat.primeCounting' x) (Nat.primeCounting' (2 * x)))).filter (fun n => 16 * h ≤ primeGap n), (primeGap n : ℝ)
      ≤ C * x * Real.log x ^ 2 / h := by
  obtain ⟨Cm, hCm, hms⟩ := hms
  obtain ⟨X₁, hX₁⟩ := eventually_log_sq_le_sqrt
  refine ⟨32 * Cm, max X₁ 5, by positivity, fun x hx h hh hhx => ?_⟩
  set X : ℝ := (x : ℝ) with hXdef
  have hX5 : 5 ≤ X := le_of_max_le_right hx
  have hX0 : 0 < X := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  set Lx := Real.log (5 * X) ^ 2 / Real.log 2 with hLx
  have hl5 : 1 ≤ Real.log (5 * X) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9; linarith
  have hLx1 : 1 ≤ Lx := by
    rw [hLx, le_div_iff₀ hl2]; nlinarith
  have hsqrt : 16 * Lx ≤ Real.sqrt X := hX₁ X (le_of_max_le_left hx)
  have hh16 : 16 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  set δ := h / X with hδdef
  have hδ0 : 0 < δ := div_pos hh0 hX0
  have hδ8 : δ ≤ 1 / 8 := by rw [hδdef, div_le_iff₀ hX0]; linarith
  have hδX : δ * X = h := by rw [hδdef]; field_simp
  obtain ⟨hII, hMS⟩ := hms X (by linarith) δ hδ0 (by linarith)
  set W : ℝ → ℝ := fun y => G δ y ^ 2 with hW
  set S := ((Finset.Ico (Nat.primeCounting' x) (Nat.primeCounting' (2 * x)))).filter (fun n => 16 * h ≤ primeGap n) with hS
  set a : ℕ → ℝ := fun n => (Nat.nth Nat.Prime n : ℝ) with ha
  set b : ℕ → ℝ := fun n => (Nat.nth Nat.Prime (n + 1) : ℝ) / (1 + 2 * δ) with hb
  set c : ℝ := h ^ 4 / 4 with hc
  have hc0 : 0 ≤ c := by positivity
  have han : ∀ k, a k = (Nat.nth Nat.Prime k : ℝ) := fun k => by rw [ha]
  have hbn : ∀ k, b k = (Nat.nth Nat.Prime (k + 1) : ℝ) / (1 + 2 * δ) := fun k => by rw [hb]
  clear_value W S a b c
  -- facts about one gap
  have hgap : ∀ n ∈ S, X ≤ a n ∧ a n ≤ b n ∧ b n ≤ 4 * X ∧
      (primeGap n : ℝ) / 2 ≤ b n - a n ∧ (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ 4 * X := by
    intro n hn
    rw [hS, Finset.mem_filter] at hn
    obtain ⟨hn1, hn2⟩ := mem_block hn.1
    have hd := hn.2
    have h2 := nth_succ_le_two_mul n
    have hq4 : (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ 4 * X := by
      rw [hXdef]; exact_mod_cast (by omega : Nat.nth Nat.Prime (n + 1) ≤ 4 * x)
    have hxa : X ≤ a n := by rw [han, hXdef]; exact_mod_cast hn1
    have hpg := primeGap_cast n
    have hq0 : (0 : ℝ) ≤ Nat.nth Nat.Prime (n + 1) := Nat.cast_nonneg _
    have hbq : b n ≤ (Nat.nth Nat.Prime (n + 1) : ℝ) := by
      rw [hbn, div_le_iff₀ (by linarith)]; nlinarith
    have hbl : (Nat.nth Nat.Prime (n + 1) : ℝ) * (1 - 2 * δ) ≤ b n := by
      rw [hbn, le_div_iff₀ (by linarith)]
      have e : (Nat.nth Nat.Prime (n + 1) : ℝ) * (1 - 2 * δ) * (1 + 2 * δ)
          = (Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime (n + 1) : ℝ) * (4 * δ ^ 2) := by ring
      rw [e]
      have : 0 ≤ (Nat.nth Nat.Prime (n + 1) : ℝ) * (4 * δ ^ 2) := by positivity
      linarith
    have hlen : (primeGap n : ℝ) / 2 ≤ b n - a n := by
      have : (Nat.nth Nat.Prime (n + 1) : ℝ) * (2 * δ) ≤ 8 * h := by
        have : (Nat.nth Nat.Prime (n + 1) : ℝ) * δ ≤ 4 * X * δ :=
          mul_le_mul_of_nonneg_right hq4 hδ0.le
        nlinarith
      have hd' : 16 * h ≤ (primeGap n : ℝ) := by exact_mod_cast hd
      rw [han]
      linarith
    have hpg0 : (0 : ℝ) ≤ primeGap n := Nat.cast_nonneg _
    exact ⟨hxa, by linarith, by linarith, hlen, hq4⟩
  -- on `G_n` the zero contribution is large
  have hbig : ∀ n ∈ S, ∀ y ∈ Set.Ioo (a n) (b n), c ≤ W y := by
    intro n hn y hy
    obtain ⟨hxa, -, hb4, -, hq4⟩ := hgap n hn
    have hyX : X ≤ y := by linarith [hy.1]
    have hy0 : 0 < y := by linarith
    set B := y * (1 + 2 * δ) with hBdef
    have hBq : B < (Nat.nth Nat.Prime (n + 1) : ℝ) := by
      have := hy.2; rw [hbn, lt_div_iff₀ (by linarith)] at this; rw [hBdef]; linarith
    have hnp : ∀ m : ℕ, y < m → (m : ℝ) < B → ¬ m.Prime := by
      intro m h1 h2
      refine not_prime_between (n := n) ?_ ?_
      · have : (Nat.nth Nat.Prime n : ℝ) < m := by
          have := hy.1; rw [han] at this; linarith
        exact_mod_cast this
      · exact_mod_cast h2.trans hBq
    have hD2 : (f (y * (1 + 2 * δ)) - 2 * f (y * (1 + δ)) + f y) ≤ δ * y * ((ψ B - θ B) - (ψ y - θ y)) := D2_le f hf hy0 hδ0 hnp
    have hyB : y ≤ B := by rw [hBdef]; nlinarith
    have hwin := psi_sub_theta_window (A := y) (B := B) (by linarith) hyB
    have hDb := hD δ y hδ0 (show 1 ≤ y by linarith)
    set H := δ * y with hHdef
    clear_value H B
    have hHh : h ≤ H := by rw [hHdef, ← hδX]; exact mul_le_mul_of_nonneg_left hyX hδ0.le
    have hB5 : B ≤ 5 * X := by linarith
    have hlB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
    have hlB5 : Real.log B ≤ Real.log (5 * X) := Real.log_le_log (by linarith) hB5
    have hLw : Real.log B / Real.log 2 * Real.log B ≤ Lx := by
      rw [hLx, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl2, sq]
      exact mul_le_mul hlB5 hlB5 hlB (hlB.trans hlB5)
    have hsy : Real.sqrt X ≤ Real.sqrt y := Real.sqrt_le_sqrt hyX
    have hsy0 : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
    have hT : (B - y) / Real.sqrt y = 2 * H / Real.sqrt y := by
      congr 1; rw [hBdef, hHdef]; ring
    set T := 2 * H / Real.sqrt y with hTdef
    have hT0 : 0 ≤ T := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hHT : H * Lx * T ≤ H ^ 2 / 8 := by
      rw [hTdef]
      have : H * Lx * (2 * H / Real.sqrt y) = 2 * Lx * H ^ 2 / Real.sqrt y := by ring
      rw [this, div_le_iff₀ hsy0]
      have hH2 : 0 ≤ H ^ 2 := sq_nonneg H
      have := mul_le_mul_of_nonneg_left (hsqrt.trans hsy) hH2
      linarith
    have hP : (ψ B - θ B) - (ψ y - θ y) ≤ Lx * (T + 1) := by
      rw [← hT]
      refine hwin.trans ?_
      have : 0 ≤ (B - y) / Real.sqrt y + 1 := by
        have : 0 ≤ (B - y) / Real.sqrt y := div_nonneg (by linarith) (Real.sqrt_nonneg _)
        linarith
      exact mul_le_mul_of_nonneg_right hLw this
    have hH0 : 0 < H := by linarith
    have hDle : (f (y * (1 + 2 * δ)) - 2 * f (y * (1 + δ)) + f y) ≤ H * (Lx * (T + 1)) := hD2.trans (mul_le_mul_of_nonneg_left hP hH0.le)
    have hHL : H * Lx ≤ H ^ 2 / 8 := by
      have := mul_le_mul_of_nonneg_left (show 8 * Lx ≤ H by linarith) hH0.le
      have hsq : H ^ 2 = H * H := sq H
      linarith
    have hab := (abs_le.1 hDb).1
    have hWy : H ^ 2 / 2 ≤ G δ y := by
      have e : δ ^ 2 * y ^ 2 = H ^ 2 := by rw [hHdef]; ring
      rw [e] at hab
      have e2 : H * (Lx * (T + 1)) = H * Lx * T + H * Lx := by ring
      have h16 : 16 ≤ H := by linarith
      have h256 : 256 ≤ H ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) h16 2; norm_num at this; linarith
      linarith
    have hh2 : h ^ 2 / 2 ≤ H ^ 2 / 2 := by
      have := pow_le_pow_left₀ hh0.le hHh 2; linarith
    rw [hW, hc]
    have h3 : h ^ 2 / 2 ≤ G δ y := hh2.trans hWy
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    have e3 : (h ^ 2 / 2) ^ 2 = h ^ 4 / 4 := by ring
    linarith
  -- disjointness
  have hdisj : ∀ n ∈ S, ∀ n' ∈ S, ∀ y, y ∈ Set.Ioo (a n) (b n) →
      y ∈ Set.Ioo (a n') (b n') → n = n' := by
    intro n hn n' hn' y hy hy'
    by_contra hne
    have hbq : ∀ k ∈ S, b k ≤ (Nat.nth Nat.Prime (k + 1) : ℝ) := by
      intro k hk
      obtain ⟨hxa, hab, -, -, hq4⟩ := hgap k hk
      rw [hbn, div_le_iff₀ (by linarith)]
      have : (0 : ℝ) ≤ Nat.nth Nat.Prime (k + 1) := Nat.cast_nonneg _
      nlinarith
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ Nat.nth Nat.Prime n' := by
        exact_mod_cast (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 hlt
      have := hbq n hn
      have h1 := hy.2; have h2 := hy'.1; rw [han] at h2; linarith
    · have : (Nat.nth Nat.Prime (n' + 1) : ℝ) ≤ Nat.nth Nat.Prime n := by
        exact_mod_cast (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 hlt
      have := hbq n' hn'
      have h1 := hy'.2; have h2 := hy.1; rw [han] at h2; linarith
  -- the lower function
  set g : ℝ → ℝ := fun y => ∑ n ∈ S, (Set.Ioo (a n) (b n)).indicator (fun _ => c) y with hg
  have hind_int : ∀ n, IntervalIntegrable ((Set.Ioo (a n) (b n)).indicator fun _ => c)
      volume X (4 * X) := by
    intro n
    refine Integrable.intervalIntegrable ?_
    exact (integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))
  have hgI : IntervalIntegrable g volume X (4 * X) := by
    have := IntervalIntegrable.sum S fun n _ => hind_int n
    have e : g = ∑ i ∈ S, (Set.Ioo (a i) (b i)).indicator fun _ => c := by
      funext y; simp [hg, Finset.sum_apply]
    rw [e]; exact this
  have hgW : ∀ y ∈ Set.Icc X (4 * X), g y ≤ W y := by
    intro y _
    have hW0 : 0 ≤ W y := by rw [hW]; positivity
    rw [hg]
    simp only [Set.indicator_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    set K := S.filter (fun n => y ∈ Set.Ioo (a n) (b n)) with hK
    have hK1 : K.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro n hn n' hn'
      rw [hK, Finset.mem_filter] at hn hn'
      exact hdisj n hn.1 n' hn'.1 y hn.2 hn'.2
    rcases Nat.eq_zero_or_pos K.card with h0 | h0
    · rw [h0]; simp [hW0]
    · obtain ⟨n, hn⟩ := Finset.card_pos.1 h0
      rw [hK, Finset.mem_filter] at hn
      have := hbig n hn.1 y hn.2
      have hK1' : (K.card : ℝ) ≤ 1 := by exact_mod_cast hK1
      nlinarith
  have hint_ind : ∀ n ∈ S, ∫ y in X..4 * X, (Set.Ioo (a n) (b n)).indicator (fun _ => c) y
      = c * (b n - a n) := by
    intro n hn
    obtain ⟨hxa, hab, hb4, -, -⟩ := hgap n hn
    rw [integral_of_le (by linarith), setIntegral_indicator measurableSet_Ioo]
    have hset : Set.Ioc X (4 * X) ∩ Set.Ioo (a n) (b n) = Set.Ioo (a n) (b n) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩
    rw [hset, setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul, mul_comm]
  have hint_g : ∫ y in X..4 * X, g y = ∑ n ∈ S, c * (b n - a n) := by
    rw [hg, intervalIntegral.integral_finsetSum fun n _ => hind_int n]
    exact Finset.sum_congr rfl hint_ind
  have hmono : ∫ y in X..4 * X, g y ≤ ∫ y in X..4 * X, W y :=
    integral_mono_on (by linarith) hgI hII hgW
  have hlow : (∑ n ∈ S, (primeGap n : ℝ)) * (c / 2) ≤ ∑ n ∈ S, c * (b n - a n) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n hn => ?_
    have h1 := mul_le_mul_of_nonneg_left (hgap n hn).2.2.2.1 hc0
    have e : (primeGap n : ℝ) * (c / 2) = c * ((primeGap n : ℝ) / 2) := by ring
    rw [e]; exact h1
  have htot : (∑ n ∈ S, (primeGap n : ℝ)) * (c / 2)
      ≤ Cm * X ^ 4 * δ ^ 3 * Real.log (2 / δ) ^ 2 := by
    calc _ ≤ ∑ n ∈ S, c * (b n - a n) := hlow
      _ = ∫ y in X..4 * X, g y := hint_g.symm
      _ ≤ ∫ y in X..4 * X, W y := hmono
      _ ≤ _ := hMS
  have hSnn : 0 ≤ ∑ n ∈ S, (primeGap n : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [hc] at htot
  exact gap_arith hCm hX5 hh0 (by linarith) hhx hδdef hSnn htot

end

section

open Real

lemma sq_le_dyadic {d h0 : ℝ} (hh0 : 0 < h0) (hd0 : 0 ≤ d) (I : ℕ)
    (hI : d < 16 * h0 * 2 ^ (I + 1)) :
    d ^ 2 ≤ 16 * h0 * d + 32 * ∑ i ∈ Finset.range (I + 1),
      (if 16 * (2 ^ i * h0) ≤ d then 2 ^ i * h0 * d else 0) := by
  have hS0 : 0 ≤ ∑ i ∈ Finset.range (I + 1),
      (if 16 * (2 ^ i * h0) ≤ d then 2 ^ i * h0 * d else 0) :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  by_cases hsmall : d < 16 * h0
  · have : d ^ 2 ≤ 16 * h0 * d := by nlinarith
    linarith
  push Not at hsmall
  have h16 : 0 < 16 * h0 := by positivity
  set q := d / (16 * h0) with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ h16]; linarith
  set m := ⌊q⌋₊ with hm
  have hm1 : 1 ≤ m := by rw [hm]; exact Nat.le_floor (by exact_mod_cast hq1)
  set j := Nat.log 2 m with hj
  have hjm : 2 ^ j ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hmj : m < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hmq : (m : ℝ) ≤ q := Nat.floor_le (by linarith)
  have hqm : q < m + 1 := Nat.lt_floor_add_one q
  have h2j : (2 : ℝ) ^ j ≤ q := by
    have : ((2 ^ j : ℕ) : ℝ) ≤ m := by exact_mod_cast hjm
    push_cast at this; linarith
  have hq2 : q < (2 : ℝ) ^ (j + 1) := by
    have : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hmj
    push_cast at this; linarith
  have hjI : j < I + 1 := by
    have hqI : q < (2 : ℝ) ^ (I + 1) := by
      rw [hq, div_lt_iff₀ h16]; linarith
    have : (2 : ℝ) ^ j < 2 ^ (I + 1) := lt_of_le_of_lt h2j hqI
    exact (pow_lt_pow_iff_right₀ (by norm_num)).1 this
  have hlow : 16 * (2 ^ j * h0) ≤ d := by
    have := mul_le_mul_of_nonneg_left h2j h16.le
    rw [hq, mul_div_cancel₀ _ h16.ne'] at this; linarith
  have hup : d < 32 * (2 ^ j * h0) := by
    have := mul_lt_mul_of_pos_left hq2 h16
    rw [hq, mul_div_cancel₀ _ h16.ne', pow_succ] at this; linarith
  have hterm : 2 ^ j * h0 * d ≤ ∑ i ∈ Finset.range (I + 1),
      (if 16 * (2 ^ i * h0) ≤ d then 2 ^ i * h0 * d else 0) := by
    have := Finset.single_le_sum (f := fun i =>
      (if 16 * (2 ^ i * h0) ≤ d then 2 ^ i * h0 * d else 0))
      (fun i _ => by split_ifs <;> positivity) (Finset.mem_range.2 hjI)
    simp only [hlow, ↓reduceIte] at this
    exact this
  have : d ^ 2 ≤ 32 * (2 ^ j * h0 * d) := by nlinarith
  nlinarith

theorem block_sq (f : ℝ → ℝ) (hf : ∀ t, f t = ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * (t - n))
    (G : ℝ → ℝ → ℝ)
    (hD : ∀ δ y : ℝ, 0 < δ → 1 ≤ y → |(f (y * (1 + 2 * δ)) - 2 * f (y * (1 + δ)) + f y) - δ ^ 2 * y ^ 2| ≤ 6 + G δ y)
    (hms : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      IntervalIntegrable (fun y => G δ y ^ 2) MeasureTheory.volume x (4 * x) ∧
      ∫ y in x..4 * x, G δ y ^ 2 ≤ C * x ^ 4 * δ ^ 3 * Real.log (2 / δ) ^ 2) : ∃ C X₀ : ℝ, 0 < C ∧ ∀ x : ℕ, X₀ ≤ x →
    ∑ n ∈ (Finset.Ico (Nat.primeCounting' x) (Nat.primeCounting' (2 * x))), (primeGap n : ℝ) ^ 2 ≤ C * x * Real.log x ^ 3 := by
  obtain ⟨Cg, Xg, hCg, hgap⟩ := gap_sum f hf G hD hms
  refine ⟨6000 + 96 * Cg, max Xg 5, by positivity, fun x hx => ?_⟩
  have hX5 : (5 : ℝ) ≤ x := le_of_max_le_right hx
  have hX0 : (0 : ℝ) < x := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlX : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hX0]; have := Real.exp_one_lt_d9; linarith
  set h0 := 16 * (Real.log (5 * x) ^ 2 / Real.log 2) with hh0
  have hl5 : Real.log (5 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hX0.ne']
    have : Real.log 5 ≤ Real.log x := Real.log_le_log (by norm_num) hX5
    linarith
  have hl5' : 1 ≤ Real.log (5 * x) := by
    rw [Real.le_log_iff_exp_le (by positivity)]; have := Real.exp_one_lt_d9; linarith
  have hh0pos : 16 ≤ h0 := by
    rw [hh0]
    have : 1 ≤ Real.log (5 * x) ^ 2 / Real.log 2 := by
      have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      rw [le_div_iff₀ hl2]; nlinarith
    linarith
  have hh0le : h0 ≤ 93 * Real.log x ^ 2 := by
    rw [hh0, mul_div_assoc', div_le_iff₀ hl2]
    have : Real.log (5 * x) ^ 2 ≤ 4 * Real.log x ^ 2 := by nlinarith
    nlinarith
  set I := Nat.log 2 x with hI
  have hxI : x < 2 ^ (I + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  -- pointwise
  have hpt : ∀ n ∈ (Finset.Ico (Nat.primeCounting' x) (Nat.primeCounting' (2 * x))), (primeGap n : ℝ) ^ 2 ≤ 16 * h0 * primeGap n + 32 *
      ∑ i ∈ Finset.range (I + 1),
        (if 16 * (2 ^ i * h0) ≤ (primeGap n : ℝ) then 2 ^ i * h0 * primeGap n else 0) := by
    intro n hn
    refine sq_le_dyadic (by linarith) (Nat.cast_nonneg _) I ?_
    have h1 := (mem_block hn).2
    have h2 := nth_succ_le_two_mul n
    have hd : (primeGap n : ℝ) < 2 * x := by
      rw [primeGap_cast]
      have : (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ 2 * Nat.nth Nat.Prime n := by exact_mod_cast h2
      have : (Nat.nth Nat.Prime n : ℝ) < 2 * x := by exact_mod_cast h1
      linarith
    have : (x : ℝ) < 2 ^ (I + 1) := by exact_mod_cast hxI
    nlinarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm] at hsum
  -- level bounds
  have hlevel : ∀ i ∈ Finset.range (I + 1), ∑ n ∈ (Finset.Ico (Nat.primeCounting' x) (Nat.primeCounting' (2 * x))),
      (if 16 * (2 ^ i * h0) ≤ (primeGap n : ℝ) then 2 ^ i * h0 * primeGap n else 0)
      ≤ Cg * x * Real.log x ^ 2 := by
    intro i _
    have hhi : 0 < 2 ^ i * h0 := by positivity
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    by_cases hbig : 2 ^ i * h0 ≤ x / 8
    · have := hgap x (le_of_max_le_left hx) (2 ^ i * h0) (by
        have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
        rw [← hh0]; nlinarith) hbig
      rw [le_div_iff₀ hhi] at this
      linarith
    · push Not at hbig
      have hempty : ((Finset.Ico (Nat.primeCounting' x) (Nat.primeCounting' (2 * x)))).filter (fun n => 16 * (2 ^ i * h0) ≤ (primeGap n : ℝ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn
        have h1 := (mem_block hn).2
        have h2 := nth_succ_le_two_mul n
        rw [primeGap_cast, not_le]
        have : (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ 2 * Nat.nth Nat.Prime n := by exact_mod_cast h2
        have : (Nat.nth Nat.Prime n : ℝ) < 2 * x := by exact_mod_cast h1
        linarith
      rw [hempty, Finset.sum_empty, mul_zero]
      positivity
  have hlev := Finset.sum_le_sum hlevel
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlev
  have hIl : ((I + 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
    have hI' : (2 : ℝ) ^ I ≤ x := by exact_mod_cast Nat.pow_log_le_self 2 (by
      have : (5 : ℝ) ≤ x := hX5; exact_mod_cast (show x ≠ 0 by rintro rfl; norm_num at this))
    have : (I : ℝ) * Real.log 2 ≤ Real.log x := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hI'
    push_cast
    have : (I : ℝ) ≤ Real.log x / 0.69 := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith [(Nat.cast_nonneg I : (0 : ℝ) ≤ I)]
    have : Real.log x / 0.69 ≤ 2 * Real.log x := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    linarith
  have hgsum := sum_block_primeGap_le x
  have hgsum0 : 0 ≤ ∑ n ∈ (Finset.Ico (Nat.primeCounting' x) (Nat.primeCounting' (2 * x))), (primeGap n : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hA : 16 * h0 * ∑ n ∈ (Finset.Ico (Nat.primeCounting' x) (Nat.primeCounting' (2 * x))), (primeGap n : ℝ) ≤ 6000 * x * Real.log x ^ 3 := by
    have : 16 * h0 * ∑ n ∈ (Finset.Ico (Nat.primeCounting' x) (Nat.primeCounting' (2 * x))), (primeGap n : ℝ) ≤ 16 * (93 * Real.log x ^ 2) * (4 * x) := by
      gcongr
    have : Real.log x ^ 2 ≤ Real.log x ^ 3 := by
      have := pow_le_pow_right₀ hlX (show 2 ≤ 3 by norm_num); exact this
    nlinarith
  have hB : 32 * (((I + 1 : ℕ) : ℝ) * (Cg * x * Real.log x ^ 2))
      ≤ 96 * Cg * x * Real.log x ^ 3 := by
    have h1 : 0 ≤ Cg * x * Real.log x ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_right hIl h1
    nlinarith
  have hB' : 32 * ∑ i ∈ Finset.range (I + 1), ∑ n ∈ (Finset.Ico (Nat.primeCounting' x) (Nat.primeCounting' (2 * x))),
      (if 16 * (2 ^ i * h0) ≤ (primeGap n : ℝ) then 2 ^ i * h0 * primeGap n else 0)
      ≤ 32 * (((I + 1 : ℕ) : ℝ) * (Cg * x * Real.log x ^ 2)) := by
    have := hlev; push_cast at this ⊢; linarith
  nlinarith

end

section

open Real Filter Asymptotics

lemma sum_Ico_blocks (f : ℕ → ℝ) (x₀ J : ℕ) :
    ∑ n ∈ Finset.Ico (Nat.primeCounting' x₀) (Nat.primeCounting' (2 ^ J * x₀)), f n
      = ∑ j ∈ Finset.range J, ∑ n ∈ (Finset.Ico (Nat.primeCounting' (2 ^ j * x₀)) (Nat.primeCounting' (2 * (2 ^ j * x₀)))), f n := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ← ih, show 2 * (2 ^ J * x₀) = 2 ^ (J + 1) * x₀ by ring]
    refine (Finset.sum_Ico_consecutive _ ?_ ?_).symm
    · exact Nat.monotone_primeCounting' (by
        have : 1 ≤ 2 ^ J := Nat.one_le_two_pow; nlinarith)
    · exact Nat.monotone_primeCounting' (by
        rw [pow_succ, mul_comm (2 ^ J) 2, mul_assoc]
        exact Nat.le_mul_of_pos_left _ (by norm_num))

/-- `p_N ≤ 18 N log N` for `N ≥ 3`. -/
lemma nth_prime_le (N : ℕ) (hN : 3 ≤ N) :
    (Nat.nth Nat.Prime N : ℝ) ≤ 18 * N * Real.log N := by
  set X := Nat.nth Nat.Prime N with hX
  have hX4 : 4 ≤ X := by have := Nat.add_two_le_nth_prime N; omega
  have hpi : Nat.primeCounting X = N + 1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime N
  have hcheb := Chebyshev.pi_ge X
  rw [hpi] at hcheb
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX4r : (4 : ℝ) ≤ X := by exact_mod_cast hX4
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlX0 : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (X : ℝ) * Real.log 2 - Real.log (X + 1) ≤ (N + 1) * Real.log X := by
    rw [div_le_iff₀ hlX0] at hcheb; push_cast at hcheb; linarith
  have hl1 : Real.log ((X : ℝ) + 1) ≤ 2 * Real.log X := by
    have : (X : ℝ) + 1 ≤ (X : ℝ) ^ 2 := by nlinarith
    calc Real.log ((X : ℝ) + 1) ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log (by positivity) this
      _ = 2 * Real.log X := by rw [Real.log_pow]; push_cast; ring
  have h1 : (X : ℝ) * Real.log 2 ≤ 2 * N * Real.log X := by nlinarith
  -- `log X ≤ 2√X`
  have hsX : Real.log X ≤ 2 * Real.sqrt X := by
    have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
    have := Real.log_le_sub_one_of_pos hs0
    rw [Real.log_sqrt hX0.le] at this
    linarith
  have hsq : Real.sqrt X ≤ 6 * N := by
    have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
    have hXs : (X : ℝ) = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX0.le).symm
    have : Real.sqrt X * Real.sqrt X * 0.69 ≤ 2 * N * (2 * Real.sqrt X) := by
      rw [← hXs]
      calc (X : ℝ) * 0.69 ≤ X * Real.log 2 := by gcongr
        _ ≤ 2 * N * Real.log X := h1
        _ ≤ 2 * N * (2 * Real.sqrt X) := by gcongr
    nlinarith
  have hXN : (X : ℝ) ≤ 36 * (N : ℝ) ^ 2 := by
    have := Real.mul_self_sqrt hX0.le
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  have hlN : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]; have := Real.exp_one_lt_d9; linarith
  have hlogX : Real.log X ≤ 6 * Real.log N := by
    have hNN : (36 : ℝ) * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 6 := by
      have h3 : (81 : ℝ) ≤ (N : ℝ) ^ 4 := by
        have : (9 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        nlinarith
      have : (N : ℝ) ^ 6 = (N : ℝ) ^ 4 * (N : ℝ) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg (N : ℝ)]
    calc Real.log X ≤ Real.log ((N : ℝ) ^ 6) := Real.log_le_log hX0 (hXN.trans hNN)
      _ = 6 * Real.log N := by rw [Real.log_pow]; push_cast; ring
  have : (X : ℝ) * 0.69 ≤ 2 * N * (6 * Real.log N) := by
    calc (X : ℝ) * 0.69 ≤ X * Real.log 2 := by gcongr
      _ ≤ 2 * N * Real.log X := h1
      _ ≤ 2 * N * (6 * Real.log N) := by gcongr
  nlinarith

theorem upper_bound_of (f : ℝ → ℝ) (hf : ∀ t, f t = ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * (t - n))
    (G : ℝ → ℝ → ℝ)
    (hD : ∀ δ y : ℝ, 0 < δ → 1 ≤ y → |(f (y * (1 + 2 * δ)) - 2 * f (y * (1 + δ)) + f y) - δ ^ 2 * y ^ 2| ≤ 6 + G δ y)
    (hms : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      IntervalIntegrable (fun y => G δ y ^ 2) MeasureTheory.volume x (4 * x) ∧
      ∫ y in x..4 * x, G δ y ^ 2 ≤ C * x ^ 4 * δ ^ 3 * Real.log (2 / δ) ^ 2) :
    (fun N => ((∑ n ∈ Finset.range N, (primeGap n) ^ 2) : ℝ)) =O[atTop] fun N => N * (Real.log N)^4 := by
  obtain ⟨Cb, Xb, hCb, hblock⟩ := block_sq f hf G hD hms
  set x₀ : ℕ := ⌈max Xb 5⌉₊ with hx₀
  have hx₀X : max Xb 5 ≤ (x₀ : ℝ) := Nat.le_ceil _
  have hx₀5 : (5 : ℝ) ≤ x₀ := le_trans (le_max_right _ _) hx₀X
  have hx₀pos : 0 < x₀ := by exact_mod_cast (show (0 : ℝ) < x₀ by linarith)
  set K₀ := ∑ n ∈ Finset.range (Nat.primeCounting' x₀), (primeGap n : ℝ) ^ 2 with hK₀
  set a := Real.log (2 * x₀) with ha
  have ha0 : 0 ≤ a := Real.log_nonneg (by linarith)
  set C₁ := 36 * Cb * x₀ * (a + 6) ^ 3 with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hK0 : 0 ≤ K₀ := Finset.sum_nonneg fun _ _ => by positivity
  refine IsBigO.of_bound (C₁ + 1) ?_
  rw [eventually_atTop]
  refine ⟨max 3 ⌈K₀⌉₊, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := le_of_max_le_left hN
  have hNK : K₀ ≤ N := (Nat.le_ceil K₀).trans (by exact_mod_cast le_of_max_le_right hN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlN : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]
    have := Real.exp_one_lt_d9
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    linarith
  set X := Nat.nth Nat.Prime N with hX
  set J := Nat.log 2 X + 1 with hJ
  have hXJ : X < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) X
  have hJX : 2 ^ J ≤ 2 * X := by
    rw [hJ, pow_succ]
    have := Nat.pow_log_le_self 2 (show X ≠ 0 from (Nat.prime_nth_prime N).ne_zero)
    omega
  have hNidx : N ≤ Nat.primeCounting' (2 ^ J * x₀) := by
    have : X < 2 ^ J * x₀ := by nlinarith
    exact ((Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).2 this).le
  have hidx : Nat.primeCounting' x₀ ≤ Nat.primeCounting' (2 ^ J * x₀) :=
    Nat.monotone_primeCounting' (by have : 1 ≤ 2 ^ J := Nat.one_le_two_pow; nlinarith)
  -- the sum up to `N`
  have hsplit : ∑ n ∈ Finset.range N, (primeGap n : ℝ) ^ 2
      ≤ K₀ + ∑ j ∈ Finset.range J, ∑ n ∈ (Finset.Ico (Nat.primeCounting' (2 ^ j * x₀)) (Nat.primeCounting' (2 * (2 ^ j * x₀)))), (primeGap n : ℝ) ^ 2 := by
    rw [← sum_Ico_blocks, hK₀, Finset.sum_range_add_sum_Ico _ hidx]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hNidx)
      fun _ _ _ => by positivity
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (Nat.prime_nth_prime N).pos
  have hlog0 : 0 ≤ Real.log (2 * x₀ * X) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ X := by exact_mod_cast (Nat.prime_nth_prime N).one_lt.le
    nlinarith)
  have hblocks : ∑ j ∈ Finset.range J, ∑ n ∈ (Finset.Ico (Nat.primeCounting' (2 ^ j * x₀)) (Nat.primeCounting' (2 * (2 ^ j * x₀)))), (primeGap n : ℝ) ^ 2
      ≤ Cb * x₀ * Real.log (2 * x₀ * X) ^ 3 * 2 ^ J := by
    have hL : ∀ j ∈ Finset.range J, Real.log ((2 ^ j * x₀ : ℕ) : ℝ) ≤ Real.log (2 * x₀ * X) := by
      intro j hj
      refine Real.log_le_log (by positivity) ?_
      have : 2 ^ j * x₀ ≤ 2 * x₀ * X := by
        have : 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.1 hj).le
        nlinarith
      exact_mod_cast this
    calc ∑ j ∈ Finset.range J, ∑ n ∈ (Finset.Ico (Nat.primeCounting' (2 ^ j * x₀)) (Nat.primeCounting' (2 * (2 ^ j * x₀)))), (primeGap n : ℝ) ^ 2
        ≤ ∑ j ∈ Finset.range J, Cb * ((2 ^ j * x₀ : ℕ) : ℝ) * Real.log ((2 ^ j * x₀ : ℕ) : ℝ) ^ 3 :=
          Finset.sum_le_sum fun j _ => hblock _ (by
            refine le_trans (le_trans (le_max_left _ _) hx₀X) ?_
            have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
            exact_mod_cast (show x₀ ≤ 2 ^ j * x₀ by nlinarith))
      _ ≤ ∑ j ∈ Finset.range J, Cb * x₀ * Real.log (2 * x₀ * X) ^ 3 * 2 ^ j := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hl0 : 0 ≤ Real.log ((2 ^ j * x₀ : ℕ) : ℝ) := Real.log_nonneg (by
            have : 1 ≤ 2 ^ j * x₀ := Nat.one_le_iff_ne_zero.2 (by positivity)
            exact_mod_cast this)
          have h3 := pow_le_pow_left₀ hl0 (hL j hj) 3
          push_cast at h3 ⊢
          have h := mul_le_mul_of_nonneg_left h3 (show 0 ≤ Cb * ((2 : ℝ) ^ j * x₀) by positivity)
          linarith
      _ = Cb * x₀ * Real.log (2 * x₀ * X) ^ 3 * ∑ j ∈ Finset.range J, (2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
      _ ≤ Cb * x₀ * Real.log (2 * x₀ * X) ^ 3 * 2 ^ J := by
          have hgeom : ∑ j ∈ Finset.range J, (2 : ℝ) ^ j ≤ 2 ^ J := by
            have := geom_sum_mul_of_one_le (show (1 : ℝ) ≤ 2 by norm_num) J
            norm_num at this; linarith [this, (pow_pos (show (0 : ℝ) < 2 by norm_num) J)]
          exact mul_le_mul_of_nonneg_left hgeom (by positivity)
  -- sizes
  have hpN := nth_prime_le N hN3
  have hlog : Real.log (2 * x₀ * X) ≤ (a + 6) * Real.log N := by
    rw [Real.log_mul (by positivity) hX0.ne', ← ha]
    have hlX : Real.log X ≤ 6 * Real.log N := by
      have hXN : (X : ℝ) ≤ (N : ℝ) ^ 6 := by
        have h1 : 18 * (N : ℝ) * Real.log N ≤ 18 * N * N := by
          have := Real.log_le_sub_one_of_pos hN0
          gcongr; linarith
        have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
        have h2 : 18 * (N : ℝ) * N ≤ N ^ 6 := by
          have : (27 : ℝ) ≤ N ^ 3 := by nlinarith
          nlinarith
        linarith
      calc Real.log X ≤ Real.log ((N : ℝ) ^ 6) := Real.log_le_log hX0 hXN
        _ = 6 * Real.log N := by rw [Real.log_pow]; push_cast; ring
    nlinarith
  have h2J : ((2 : ℝ) ^ J) ≤ 2 * X := by exact_mod_cast hJX
  have hmain : Cb * x₀ * Real.log (2 * x₀ * X) ^ 3 * 2 ^ J ≤ C₁ * (N * Real.log N ^ 4) := by
    have e1 := pow_le_pow_left₀ hlog0 hlog 3
    have : Cb * x₀ * Real.log (2 * x₀ * X) ^ 3 * 2 ^ J
        ≤ Cb * x₀ * ((a + 6) * Real.log N) ^ 3 * (2 * (18 * N * Real.log N)) := by
      have h3 : (2 : ℝ) ^ J ≤ 2 * (18 * N * Real.log N) := by linarith
      gcongr
    rw [hC₁]
    calc _ ≤ Cb * x₀ * ((a + 6) * Real.log N) ^ 3 * (2 * (18 * N * Real.log N)) := this
      _ = 36 * Cb * x₀ * (a + 6) ^ 3 * (N * Real.log N ^ 4) := by ring
  have hg0 : 0 ≤ (N : ℝ) * Real.log N ^ 4 := by positivity
  have hK : K₀ ≤ 1 * ((N : ℝ) * Real.log N ^ 4) := by
    have : (1 : ℝ) ≤ Real.log N ^ 4 := one_le_pow₀ hlN
    nlinarith
  have hS0 : 0 ≤ ∑ n ∈ Finset.range N, (primeGap n : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg0]
  rw [abs_of_nonneg hS0]
  nlinarith

end

/-! ### Assembly -/

lemma abs_le_of_norm_add_le (a : ℝ) (W : ℂ) (h : ‖(a : ℂ) + W‖ ≤ 6) : |a| ≤ 6 + ‖W‖ := by
  have e : (a : ℂ) = ((a : ℂ) + W) - W := by ring
  have h2 : ‖(a : ℂ)‖ ≤ ‖(a : ℂ) + W‖ + ‖W‖ := by
    calc ‖(a : ℂ)‖ = ‖((a : ℂ) + W) - W‖ := by rw [← e]
      _ ≤ ‖(a : ℂ) + W‖ + ‖W‖ := norm_sub_le _ _
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  linarith

theorem main : H1 → H2 → type_of% @Erdos233.erdos_233.variants.upper_bound := by
  intro h1 h2 hRH
  refine upper_bound_of
    (fun t => ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * (t - n))
    (fun t => rfl)
    (fun δ y => ‖∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * ((y : ℂ) ^ ((ρ : ℂ) + 1) *
            ((((1 + 2 * δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 2 * ((1 + δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) + 1)
              / ((ρ : ℂ) * ((ρ : ℂ) + 1))))‖) ?_ (h2 hRH)
  intro δ y hδ hy
  exact abs_le_of_norm_add_le _ _ (h1 δ y hδ hy)

end OMA.R_Erdos233_erdos_233_variants_upper_bound_R1
theorem Complex.digamma_apply_add_nat {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) (n : ℕ) :
    Complex.digamma (s + n) = Complex.digamma s + ∑ k ∈ Finset.range n, (s + k)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsn (m : ℕ) : s + (n : ℂ) ≠ -(m : ℂ) := fun h =>
      hs (m + n) (by push_cast at h ⊢; linear_combination h)
    rw [show s + ((n + 1 : ℕ) : ℂ) = (s + (n : ℂ)) + 1 by push_cast; ring,
      Complex.digamma_apply_add_one _ hsn, ih, Finset.sum_range_succ]
    ring
section
open scoped BigOperators
namespace Real
lemma pow_div_one_sub_le_two_mul {r : ℝ} (hr : 0 ≤ r) (hrhalf : r ≤ 1 / 2) (m : ℕ) :
    r ^ (m + 1) / (1 - r) ≤ 2 * r ^ (m + 1) := by
  have hpow : 0 ≤ r ^ (m + 1) := pow_nonneg hr _
  have hhalf' : (1 / 2 : ℝ) ≤ 1 - r := by linarith
  calc
    r ^ (m + 1) / (1 - r) ≤ r ^ (m + 1) / (1 / 2 : ℝ) := by
      exact div_le_div_of_nonneg_left hpow (by positivity) hhalf'
    _ = 2 * r ^ (m + 1) := by ring
end Real
namespace Complex
open scoped BigOperators in
lemma neg_log_one_sub_eq_tsum {z : ℂ} (hz : ‖z‖ < 1) :
    -log (1 - z) = ∑' n : ℕ, z ^ (n + 1) / (n + 1) := by
  have h := hasSum_taylorSeries_neg_log hz
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]
  simp only [pow_zero, Nat.cast_zero, div_zero, zero_add, Nat.cast_add, Nat.cast_one]
noncomputable
def partialLogSum (m : ℕ) (z : ℂ) : ℂ :=
  -logTaylor (m + 1) (-z)
@[simp]
lemma partialLogSum_zero (z : ℂ) : partialLogSum 0 z = 0 := by
  simp [partialLogSum, logTaylor_succ, logTaylor_zero]
@[simp]
lemma partialLogSum_at_zero (m : ℕ) : partialLogSum m 0 = 0 := by
  simp [partialLogSum, logTaylor_at_zero]
lemma logTaylor_succ_neg (n : ℕ) (z : ℂ) :
    logTaylor (n + 1) (-z) = logTaylor n (-z) - z ^ n / n := by
  rw [logTaylor_succ, Pi.add_apply]
  have hsign : (-1 : ℂ) ^ (n + 1) * (-z) ^ n = -z ^ n := by
    have hzpow : (-z) ^ n = (((-1 : ℂ) * z) ^ n) := by simp
    rw [hzpow, mul_pow, ← mul_assoc, ← pow_add]
    have hpow : (-1 : ℂ) ^ (n + 1 + n) = (-1 : ℂ) := by
      rw [show n + 1 + n = 2 * n + 1 by omega, pow_add, pow_mul]
      norm_num
    rw [hpow]
    ring
  rw [show (-1 : ℂ) ^ (n + 1) * (-z) ^ n / n = -(z ^ n / n) by
    rw [hsign]
    ring]
  abel
lemma logTaylor_neg_eq_neg_sum (m : ℕ) (z : ℂ) :
    logTaylor (m + 1) (-z) = -∑ k ∈ Finset.range m, z ^ (k + 1) / (k + 1) := by
  induction m with
  | zero =>
      simp [logTaylor_succ, logTaylor_zero]
  | succ m hm =>
      rw [logTaylor_succ_neg, hm, Finset.sum_range_succ]
      have hcast : ((m + 1 : ℕ) : ℂ) = (1 + (m : ℂ)) := by
        simp [Nat.cast_add, Nat.cast_one, add_comm]
      rw [hcast]
      ring_nf
lemma partialLogSum_eq_sum (m : ℕ) (z : ℂ) :
    partialLogSum m z = ∑ k ∈ Finset.range m, z ^ (k + 1) / (k + 1) := by
  simpa [partialLogSum] using congrArg Neg.neg (logTaylor_neg_eq_neg_sum m z)
lemma hasDerivAt_partialLogSum (m : ℕ) (z : ℂ) :
    HasDerivAt (partialLogSum m) (∑ j ∈ Finset.range m, z ^ j) z := by
  cases m with
  | zero =>
      have hzero : partialLogSum 0 = fun _ : ℂ ↦ (0 : ℂ) := by
        funext w
        exact partialLogSum_zero w
      simpa [hzero] using (hasDerivAt_const z (c := (0 : ℂ)))
  | succ m =>
      have hsum :
          (∑ j ∈ Finset.range (m + 1), z ^ j) =
            ∑ j ∈ Finset.range (m + 1), (-1) ^ j * (-z) ^ j := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        symm
        calc
          (-1 : ℂ) ^ j * (-z) ^ j = (-1 : ℂ) ^ j * (((-1 : ℂ) * z) ^ j) := by simp
          _ = ((-1 : ℂ) ^ j * (-1 : ℂ) ^ j) * z ^ j := by rw [mul_pow]; ring
          _ = z ^ j := by
                rw [← pow_add, show j + j = 2 * j by omega, pow_mul]
                norm_num
      rw [hsum]
      simpa [partialLogSum] using!
        (((hasDerivAt_logTaylor (m + 1) (-z)).comp z (hasDerivAt_neg z)).neg)
lemma differentiable_partialLogSum (m : ℕ) :
    Differentiable ℂ (fun z : ℂ => partialLogSum m z) := by
  intro z
  exact (hasDerivAt_partialLogSum m z).differentiableAt
noncomputable
def logTail (m : ℕ) (z : ℂ) : ℂ :=
  ∑' k, z ^ (m + 1 + k) / (m + 1 + k)
lemma summable_logTail {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    Summable (fun k => z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)) := by
  have h_geom : Summable (fun k : ℕ => ‖z‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg z) hz
  refine Summable.of_norm_bounded (g := fun k => ‖z‖ ^ k) h_geom ?_
  intro k
  rw [norm_div, norm_pow]
  have h1 : (1 : ℝ) ≤ (m + 1 + k : ℝ) := by
    have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
    nlinarith
  have hnorm : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      (Complex.norm_natCast (m + 1 + k))
  rw [hnorm]
  calc
    ‖z‖ ^ (m + 1 + k) / (m + 1 + k : ℝ) ≤ ‖z‖ ^ (m + 1 + k) := by
      exact div_le_self (pow_nonneg (norm_nonneg z) _) h1
    _ = ‖z‖ ^ (m + 1) * ‖z‖ ^ k := by rw [pow_add]
    _ ≤ 1 * ‖z‖ ^ k := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg z) k)
          exact pow_le_one₀ (norm_nonneg z) (le_of_lt hz)
    _ = ‖z‖ ^ k := one_mul _
lemma norm_logTail_le {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    ‖logTail m z‖ ≤ ‖z‖ ^ (m + 1) / (1 - ‖z‖) := by
  dsimp only [logTail]
  have h_rhs_summable : Summable (fun k => ‖z‖ ^ (m + 1 + k)) := by
    simpa [pow_add] using
      (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (‖z‖ ^ (m + 1))
  have h_norm_summable : Summable (fun k => ‖z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ h_rhs_summable
    intro k
    rw [norm_div, norm_pow]
    have hnorm : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
        (Complex.norm_natCast (m + 1 + k))
    rw [hnorm]
    have hm : 1 ≤ (m + 1 + k : ℝ) := by
      have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
      nlinarith
    exact div_le_self (pow_nonneg (norm_nonneg z) _) hm
  calc
    ‖∑' k, z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖
        ≤ ∑' k, ‖z ^ (m + 1 + k) / ((m + 1 + k) : ℂ)‖ :=
          norm_tsum_le_tsum_norm h_norm_summable
    _ ≤ ∑' k, ‖z‖ ^ (m + 1 + k) := by
          refine h_norm_summable.tsum_le_tsum ?_ h_rhs_summable
          intro k
          rw [norm_div, norm_pow]
          have hm : 1 ≤ (m + 1 + k : ℝ) := by
            have : (0 : ℝ) ≤ (m + k : ℝ) := by positivity
            nlinarith
          have hnorm : ‖(↑m + 1 + ↑k : ℂ)‖ = (m + 1 + k : ℝ) := by
            simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
              (Complex.norm_natCast (m + 1 + k))
          rw [hnorm]
          exact div_le_self (pow_nonneg (norm_nonneg z) _) hm
    _ = ‖z‖ ^ (m + 1) / (1 - ‖z‖) := by
          have h_eq :
              (fun k => ‖z‖ ^ (m + 1 + k)) = fun k => ‖z‖ ^ (m + 1) * ‖z‖ ^ k := by
            ext k
            rw [pow_add]
          rw [h_eq, tsum_mul_left]
          have h_geom := hasSum_geometric_of_lt_one (norm_nonneg z) hz
          rw [h_geom.tsum_eq, div_eq_mul_inv]
lemma norm_logTail_le_two_mul_norm_pow {z : ℂ} (hz : ‖z‖ < 1) (hzhalf : ‖z‖ ≤ 1 / 2) (m : ℕ) :
    ‖logTail m z‖ ≤ 2 * ‖z‖ ^ (m + 1) :=
  (norm_logTail_le hz m).trans (Real.pow_div_one_sub_le_two_mul (norm_nonneg z) hzhalf m)
lemma neg_log_one_sub_eq_partialLogSum_add_logTail {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) :
    -log (1 - z) = partialLogSum m z + logTail m z := by
  let f : ℕ → ℂ := fun k ↦ z ^ (k + 1) / ((k : ℂ) + 1)
  have h_summable : Summable f := by
    simpa [f, Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using
      (summable_logTail hz 0)
  have h_decomp := h_summable.sum_add_tsum_nat_add m
  rw [neg_log_one_sub_eq_tsum hz, partialLogSum_eq_sum, ← h_decomp]
  congr 1
  dsimp only [logTail]
  refine tsum_congr fun k ↦ ?_
  simp only [f, Nat.cast_add]
  ring_nf
end Complex
end
section
noncomputable section
open scoped BigOperators
open Set
namespace Complex
def weierstrassFactor (m : ℕ) (z : ℂ) : ℂ :=
  (1 - z) * exp (partialLogSum m z)
lemma weierstrassFactor_def (m : ℕ) (z : ℂ) :
    weierstrassFactor m z = (1 - z) * exp (partialLogSum m z) := by
  simp [weierstrassFactor]
@[simp]
lemma weierstrassFactor_at_zero (m : ℕ) : weierstrassFactor m 0 = 1 := by
  simp [weierstrassFactor, partialLogSum_at_zero]
lemma weierstrassFactor_eq_zero_iff (m : ℕ) (z : ℂ) :
    weierstrassFactor m z = 0 ↔ z = 1 := by
  constructor
  · intro hz
    rw [weierstrassFactor] at hz
    rcases mul_eq_zero.mp hz with h1 | h2
    · exact (sub_eq_zero.mp h1).symm
    · exact absurd h2 (exp_ne_zero _)
  · rintro rfl
    simp [weierstrassFactor]
lemma weierstrassFactor_ne_zero_iff (m : ℕ) (z : ℂ) :
    weierstrassFactor m z ≠ 0 ↔ z ≠ 1 := by
  simpa [ne_eq] using (not_congr (weierstrassFactor_eq_zero_iff (m := m) (z := z)))
lemma weierstrassFactor_ne_zero_of_ne_one (m : ℕ) {z : ℂ} (hz : z ≠ 1) :
    weierstrassFactor m z ≠ 0 :=
  (weierstrassFactor_ne_zero_iff (m := m) (z := z)).2 hz
lemma differentiable_weierstrassFactor (m : ℕ) :
    Differentiable ℂ (fun z : ℂ => weierstrassFactor m z) := by
  simpa [weierstrassFactor] using!
    ((differentiable_const (c := (1 : ℂ))).sub differentiable_id).mul
      (differentiable_exp.comp (differentiable_partialLogSum m))
theorem analyticOrderAt_weierstrassFactor_div_self (m : ℕ) {a : ℂ} (ha : a ≠ 0) :
    analyticOrderAt (fun z : ℂ => weierstrassFactor m (z / a)) a = (1 : ℕ∞) := by
  set F : ℂ → ℂ := fun z => weierstrassFactor m (z / a)
  have hF : AnalyticAt ℂ F a := by
    have hdiv : Differentiable ℂ (fun z : ℂ => z / a) := by
      simp [div_eq_mul_inv]
    have hdiff : Differentiable ℂ F := (differentiable_weierstrassFactor m).comp hdiv
    exact Differentiable.analyticAt (f := F) hdiff a
  let g : ℂ → ℂ := fun z => (-a⁻¹) * Complex.exp (partialLogSum m (z / a))
  have hg : AnalyticAt ℂ g a := by
    have hdiv : Differentiable ℂ (fun z : ℂ => z / a) := by
      simp [div_eq_mul_inv]
    have hpls : Differentiable ℂ (fun z : ℂ => partialLogSum m (z / a)) :=
      (differentiable_partialLogSum m).comp hdiv
    have hexp : Differentiable ℂ (fun z : ℂ => Complex.exp (partialLogSum m (z / a))) :=
      (Complex.differentiable_exp).comp hpls
    have hdiffg : Differentiable ℂ g := by
      simpa [g] using hexp.const_mul (-a⁻¹ : ℂ)
    exact Differentiable.analyticAt (f := g) hdiffg a
  have hg0 : g a ≠ 0 := by
    have hconst : (-a⁻¹ : ℂ) ≠ 0 := by simp [ha]
    have hexp0 : Complex.exp (partialLogSum m (a / a)) ≠ 0 :=
      Complex.exp_ne_zero (partialLogSum m (a / a))
    simpa [g] using mul_ne_zero hconst hexp0
  refine (hF.analyticOrderAt_eq_natCast (n := 1)).2 ?_
  refine ⟨g, hg, hg0, ?_⟩
  refine Filter.Eventually.of_forall ?_
  intro z
  have hlin : (1 - z / a) = (z - a) * (-a⁻¹) := by
    have h1 : (1 : ℂ) = a * a⁻¹ := by simp [ha]
    simp [div_eq_mul_inv, h1]
    ring
  simp only [F, g, pow_one, smul_eq_mul]
  rw [weierstrassFactor_def]
  simp [hlin, mul_assoc]
lemma weierstrassFactor_eq_exp_neg_tail (m : ℕ) {z : ℂ} (hz : ‖z‖ < 1) (hz1 : z ≠ 1) :
    weierstrassFactor m z = exp (-logTail m z) := by
  unfold weierstrassFactor
  have hz_ne_1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz1.symm
  rw [← exp_log hz_ne_1, ← Complex.exp_add]
  have hsum : log (1 - z) + partialLogSum m z = -logTail m z := by
    have hdecomp := neg_log_one_sub_eq_partialLogSum_add_logTail hz m
    calc
      log (1 - z) + partialLogSum m z
          = log (1 - z) + (partialLogSum m z + logTail m z) - logTail m z := by ring
      _ = log (1 - z) + (-log (1 - z)) - logTail m z := by rw [hdecomp]
      _ = -logTail m z := by ring
  simp [hsum]
theorem weierstrassFactor_sub_one_pow_bound {m : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖weierstrassFactor m z - 1‖ ≤ 4 * ‖z‖ ^ (m + 1) := by
  by_cases hm : m = 0
  · subst hm
    have hmain : ‖(1 - z) - 1‖ ≤ 4 * ‖z‖ ^ 1 := by
      have h : (1 - z) - 1 = -z := by ring
      calc
        ‖(1 - z) - 1‖ = ‖-z‖ := by simp [h]
        _ = ‖z‖ := norm_neg z
        _ = ‖z‖ ^ 1 := by simp
        _ ≤ 4 * ‖z‖ ^ 1 := by nlinarith [pow_nonneg (norm_nonneg z) 1]
    simpa [weierstrassFactor] using hmain
  · have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
    by_cases hz1 : z = 1
    · exfalso; rw [hz1] at hz; norm_num at hz
    have h_eq : weierstrassFactor m z = exp (-logTail m z) :=
      weierstrassFactor_eq_exp_neg_tail m hz_lt hz1
    rw [h_eq]
    have h_tail_bound := norm_logTail_le_two_mul_norm_pow hz_lt hz m
    have hw_le_one : ‖-logTail m z‖ ≤ 1 := by
      simp only [norm_neg]
      have : ‖logTail m z‖ ≤ 1 := by
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
        have h2 : 2 ≤ m + 1 := by
          exact Nat.succ_le_succ (Nat.succ_le_iff.2 hm_pos)
        have hpow : (‖z‖ ^ (m + 1)) ≤ (‖z‖ ^ 2) := by
          have hz1' : ‖z‖ ≤ 1 := by nlinarith [hz]
          have hz0' : 0 ≤ ‖z‖ := norm_nonneg z
          exact pow_le_pow_of_le_one hz0' hz1' h2
        have hmul : 2 * ‖z‖ ^ (m + 1) ≤ 2 * ‖z‖ ^ 2 := by gcongr
        have hsq : 2 * ‖z‖ ^ 2 ≤ 1 := by
          have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
          have hz_sq : ‖z‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hz0 hz 2
          nlinarith
        exact (h_tail_bound.trans hmul).trans hsq
      linarith
    have h_exp_sub_one : ‖exp (-logTail m z) - 1‖ ≤ 2 * ‖-logTail m z‖ :=
      Complex.norm_exp_sub_one_le hw_le_one
    simp only [norm_neg] at h_exp_sub_one
    calc
      ‖exp (-logTail m z) - 1‖ ≤ 2 * ‖logTail m z‖ := h_exp_sub_one
      _ ≤ 2 * (2 * ‖z‖ ^ (m + 1)) := by gcongr
      _ = 4 * ‖z‖ ^ (m + 1) := by ring
end Complex
end
end
section
noncomputable section
open Filter Topology
namespace Complex
theorem logDeriv_weierstrassFactor_one_div {a z : ℂ} (ha : a ≠ 0) (hz : z ≠ a) :
    logDeriv (fun w : ℂ => weierstrassFactor 1 (w / a)) z =
      1 / (z - a) + 1 / a := by
  have hE :
      (fun w : ℂ => weierstrassFactor 1 (w / a)) =
        fun w : ℂ => (1 - w / a) * exp (w / a) := by
    ext w
    simp [weierstrassFactor_def, partialLogSum_eq_sum]
  have hf : (1 - z / a) ≠ 0 := by
    intro hzero
    have hdiv : z / a = 1 := by
      exact (sub_eq_zero.mp hzero).symm
    exact hz ((div_eq_one_iff_eq ha).1 hdiv)
  rw [hE,
    logDeriv_mul z hf (exp_ne_zero (z / a)) (by fun_prop) (by fun_prop)]
  have hleft : logDeriv (fun w : ℂ => 1 - w / a) z = 1 / (z - a) := by
    rw [logDeriv_apply]
    have hderiv : deriv (fun w : ℂ => 1 - w / a) z = -(1 / a) := by
      simp [one_div]
    rw [hderiv]
    have haz : -z + a ≠ 0 := by
      simpa [sub_eq_add_neg, add_comm] using sub_ne_zero.mpr (Ne.symm hz)
    field_simp [ha, sub_ne_zero.mpr hz, haz]
    have haz' : a - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    have hza : z - a = -(a - z) := by ring
    rw [hza]
    field_simp [haz']
  have hright : logDeriv (fun w : ℂ => exp (w / a)) z = 1 / a := by
    rw [logDeriv_apply]
    have hderiv : deriv (fun w : ℂ => exp (w / a)) z =
        exp (z / a) * (1 / a) := by
      simp [one_div]
    rw [hderiv]
    field_simp [exp_ne_zero (z / a)]
  rw [hleft, hright]
end Complex
end
end
section
open Filter Topology Set
namespace MeromorphicOn
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {U K : Set 𝕜} {z : 𝕜}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
lemma divisor_support_inter_compact_finite (f : 𝕜 → E) {U K : Set 𝕜}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    (K ∩ (MeromorphicOn.divisor f U).support).Finite := by
  classical
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hloc :
      ∀ x ∈ K, ∃ V : Set 𝕜, V ∈ 𝓝 x ∧ Set.Finite (V ∩ D.support) := by
    intro x hxK
    rcases D.supportLocallyFiniteWithinDomain x (hKU hxK) with ⟨V, hV, hfin⟩
    exact ⟨V, hV, hfin⟩
  choose V hVnhds hVfin using hloc
  rcases hK.elim_nhds_subcover' (U := fun x hx => V x hx) (hU := fun x hx => hVnhds x hx) with
    ⟨t, ht⟩
  have hsub :
      K ∩ D.support ⊆ ⋃ x ∈ t, (V (x : 𝕜) x.2 ∩ D.support) := by
    intro y hy
    rcases hy with ⟨hyK, hyS⟩
    have hycov : y ∈ ⋃ x ∈ t, V (x : 𝕜) x.2 := ht hyK
    rcases Set.mem_iUnion.1 hycov with ⟨x, hycov'⟩
    rcases Set.mem_iUnion.1 hycov' with ⟨hxT, hyV⟩
    refine Set.mem_iUnion.2 ⟨x, Set.mem_iUnion.2 ?_⟩
    exact ⟨hxT, ⟨hyV, hyS⟩⟩
  have hfinU : Set.Finite (⋃ x ∈ t, (V (x : 𝕜) x.2 ∩ D.support)) := by
    classical
    refine (t.finite_toSet).biUnion ?_
    intro x hx
    simpa using (hVfin (x : 𝕜) x.2)
  exact hfinU.subset hsub
end MeromorphicOn
end
section
open Set
namespace Complex.Hadamard
def divisorZeroIndex (f : ℂ → ℂ) (U : Set ℂ) : Type :=
  Σ z : ℂ, Fin (Int.toNat (MeromorphicOn.divisor f U z))
abbrev divisorZeroIndex₀ (f : ℂ → ℂ) (U : Set ℂ) : Type :=
  {p : divisorZeroIndex f U // p.1 ≠ 0}
abbrev divisorZeroIndex₀_val {f : ℂ → ℂ} {U : Set ℂ} (p : divisorZeroIndex₀ f U) : ℂ :=
  p.1.1
@[simp]
lemma divisorZeroIndex₀_val_ne_zero {f : ℂ → ℂ} {U : Set ℂ} (p : divisorZeroIndex₀ f U) :
    divisorZeroIndex₀_val p ≠ 0 := p.2
@[simp]
lemma divisorZeroIndex₀_val_mem_divisor_support {f : ℂ → ℂ} {U : Set ℂ}
    (p : divisorZeroIndex₀ f U) :
    MeromorphicOn.divisor f U (divisorZeroIndex₀_val p) ≠ 0 := by
  have hn :
      Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p)) ≠ 0 := by
    intro h0
    have q0 : Fin 0 := by
      simpa [divisorZeroIndex₀_val, h0] using p.1.2
    exact Fin.elim0 q0
  intro hdiv
  have : Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p)) = 0 := by
    simp [hdiv]
  exact hn this
noncomputable def divisorCanonicalProduct (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) (z : ℂ) : ℂ :=
  ∏' p : divisorZeroIndex₀ f U, weierstrassFactor m (z / divisorZeroIndex₀_val p)
@[simp]
lemma divisorCanonicalProduct_zero (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) :
    divisorCanonicalProduct m f U 0 = 1 := by
  simp [divisorCanonicalProduct]
end Complex.Hadamard
end
section
namespace Complex
section UniformMul
theorem _root_.TendstoUniformlyOn.mul_left_bounded {ι : Type*} {p : Filter ι} {K : Set ℂ}
    {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {h : ℂ → ℂ}
    (hF : TendstoUniformlyOn F f p K) (hh : ∃ C, ∀ z ∈ K, ‖h z‖ ≤ C) :
    TendstoUniformlyOn (fun n z => h z * F n z) (fun z => h z * f z) p K := by
  intro u hu
  rcases Metric.mem_uniformity_dist.1 hu with ⟨ε, hεpos, hεu⟩
  rcases hh with ⟨C, hC⟩
  set C' : ℝ := max C 1
  have hC'pos : 0 < C' := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hC' : ∀ z ∈ K, ‖h z‖ ≤ C' := fun z hz => le_trans (hC z hz) (le_max_left _ _)
  have hv : {p : ℂ × ℂ | dist p.1 p.2 < ε / C'} ∈ uniformity ℂ :=
    Metric.mem_uniformity_dist.2 ⟨ε / C', div_pos hεpos hC'pos, fun _ _ hab => hab⟩
  have hF' : ∀ᶠ n in p, ∀ z : ℂ, z ∈ K → dist (f z) (F n z) < ε / C' := hF _ hv
  filter_upwards [hF'] with n hn z hzK
  have hn' : ‖f z - F n z‖ < ε / C' := by simpa [dist_eq_norm] using hn z hzK
  have hle : ‖h z‖ * ‖f z - F n z‖ ≤ C' * ‖f z - F n z‖ :=
    mul_le_mul_of_nonneg_right (hC' z hzK) (norm_nonneg _)
  have hlt : C' * ‖f z - F n z‖ < C' * (ε / C') := mul_lt_mul_of_pos_left hn' hC'pos
  have hnorm :
      ‖h z * f z - h z * F n z‖ = ‖h z‖ * ‖f z - F n z‖ := by
    calc
      ‖h z * f z - h z * F n z‖ = ‖h z * (f z - F n z)‖ := by simp [mul_sub]
      _ = ‖h z‖ * ‖f z - F n z‖ := by simp
  have hdist : dist (h z * f z) (h z * F n z) < ε := by
    rw [dist_eq_norm, hnorm]
    have hlt' : ‖h z‖ * ‖f z - F n z‖ < ε := by
      calc
        ‖h z‖ * ‖f z - F n z‖ ≤ C' * ‖f z - F n z‖ := hle
        _ < C' * (ε / C') := hlt
        _ = ε := by field_simp [hC'pos.ne']
    exact hlt'
  exact hεu hdist
end UniformMul
end Complex
end
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
lemma finite_divisorZeroIndex₀_subtype_norm_le {f : ℂ → ℂ} {U : Set ℂ} (B : ℝ)
    (hBU : Metric.closedBall (0 : ℂ) B ⊆ U) :
    Finite {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ B} := by
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hK : IsCompact (Metric.closedBall (0 : ℂ) B) := isCompact_closedBall _ _
  have hpts0 : ((Metric.closedBall (0 : ℂ) B) ∩ D.support).Finite :=
    MeromorphicOn.divisor_support_inter_compact_finite (f := f) (U := U)
      (K := Metric.closedBall (0 : ℂ) B) hK hBU
  set pts : Set ℂ := ((Metric.closedBall (0 : ℂ) B) ∩ D.support) \ {0}
  have hpts : pts.Finite := hpts0.sdiff
  let : Fintype pts := hpts.fintype
  let T : Type := Σ z : pts, Fin (Int.toNat (D z.1))
  have : Finite T := by infer_instance
  let F :
      {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ B} → T := fun p =>
    ⟨⟨divisorZeroIndex₀_val p.1, by
        have hball : divisorZeroIndex₀_val p.1 ∈ Metric.closedBall (0 : ℂ) B := by
          simpa [Metric.mem_closedBall, dist_zero_right] using p.2
        have hsupport : divisorZeroIndex₀_val p.1 ∈ D.support := by
          have hne_toNat :
              Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p.1)) ≠ 0 := by
            intro h0
            have hpfin :
                Fin (Int.toNat (MeromorphicOn.divisor f U (divisorZeroIndex₀_val p.1))) := by
              simpa [D] using p.1.1.2
            have : Fin 0 := by simpa [h0] using hpfin
            exact Fin.elim0 this
          have hne_D : D (divisorZeroIndex₀_val p.1) ≠ 0 := by
            intro hD0
            apply hne_toNat
            simp [D, hD0]
          simp [D, Function.locallyFinsuppWithin.support, Function.support]
        have hne0 : divisorZeroIndex₀_val p.1 ≠ 0 := divisorZeroIndex₀_val_ne_zero p.1
        exact ⟨⟨hball, hsupport⟩, by simp [Set.mem_singleton_iff]⟩⟩,
      p.1.1.2⟩
  refine Finite.of_injective F ?_
  intro p q hpq
  apply Subtype.ext
  apply Subtype.ext
  have h' := (Sigma.mk.inj_iff.1 hpq)
  have hz : divisorZeroIndex₀_val p.1 = divisorZeroIndex₀_val q.1 := congrArg Subtype.val h'.1
  apply (Sigma.mk.inj_iff).2
  refine ⟨hz, ?_⟩
  exact h'.2
lemma divisorZeroIndex₀_norm_le_finite {f : ℂ → ℂ} {U : Set ℂ} (B : ℝ)
    (hBU : Metric.closedBall (0 : ℂ) B ⊆ U) :
    ({p : divisorZeroIndex₀ f U | ‖divisorZeroIndex₀_val p‖ ≤ B} : Set _).Finite := by
  let s : Set (divisorZeroIndex₀ f U) := {p | ‖divisorZeroIndex₀_val p‖ ≤ B}
  have : Finite (↥s) :=
    finite_divisorZeroIndex₀_subtype_norm_le (f := f) (U := U) B hBU
  exact Set.toFinite s
lemma norm_div_le_half_of_norm_le_of_two_mul_lt {z a : ℂ} {R : ℝ}
    (hR : 0 < R) (hz : ‖z‖ ≤ R) (ha : (2 * R : ℝ) < ‖a‖) :
    ‖z / a‖ ≤ (1 / 2 : ℝ) := by
  have h2R_pos : 0 < (2 * R : ℝ) := by nlinarith [hR]
  have hinv : ‖a‖⁻¹ < (2 * R)⁻¹ := by
    simpa [one_div] using one_div_lt_one_div_of_lt h2R_pos ha
  have hmul_le : ‖z‖ * ‖a‖⁻¹ ≤ R * ‖a‖⁻¹ :=
    mul_le_mul_of_nonneg_right hz (inv_nonneg.2 (norm_nonneg a))
  have hmul_lt : R * ‖a‖⁻¹ < R * (2 * R)⁻¹ :=
    mul_lt_mul_of_pos_left hinv hR
  have hRhalf : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by
    have hRne : (R : ℝ) ≠ 0 := hR.ne'
    rw [show R * (2 * R)⁻¹ = R / (2 * R) by simp [div_eq_mul_inv]]
    field_simp [hRne]
  have hnorm : ‖z / a‖ = ‖z‖ * ‖a‖⁻¹ := by
    simp [div_eq_mul_inv]
  exact le_of_lt <| by
    calc
      ‖z / a‖ = ‖z‖ * ‖a‖⁻¹ := hnorm
      _ ≤ R * ‖a‖⁻¹ := hmul_le
      _ < R * (2 * R)⁻¹ := hmul_lt
      _ = (1 / 2 : ℝ) := hRhalf
theorem summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq
    {f : ℂ → ℂ} {z : ℂ}
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := by
  let R : ℝ := max ‖z‖ 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hzle : ‖z‖ ≤ R := le_max_left _ _
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (2 * R) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ))
  have hu : Summable u := h_sum.mul_left (2 * R)
  refine hu.of_norm_bounded_eventually ?_
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin :
        ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤
          2 * R} : Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite
        (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  filter_upwards [h_big] with p hp
  let a : ℂ := divisorZeroIndex₀_val p
  have ha0 : a ≠ 0 := divisorZeroIndex₀_val_ne_zero p
  have hza0 : z - a ≠ 0 := sub_ne_zero.mpr (hz p)
  have hterm : 1 / (z - a) + 1 / a = z / (a * (z - a)) := by
    field_simp [ha0, hza0]
    ring
  have htri : ‖a‖ ≤ ‖z‖ + ‖z - a‖ := by
    have hraw : ‖a‖ ≤ ‖z‖ + ‖a - z‖ := by
      have h := norm_add_le z (a - z)
      simpa [a, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h
    simpa [norm_sub_rev] using hraw
  have hza_lower : ‖a‖ / 2 ≤ ‖z - a‖ := by
    nlinarith [htri, hzle, hp]
  have hnorm : ‖1 / (z - a) + 1 / a‖ ≤ (2 * R) * (‖a‖⁻¹ ^ (2 : ℕ)) := by
    rw [hterm, norm_div, norm_mul]
    have ha_norm_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hza_norm_pos : 0 < ‖z - a‖ := norm_pos_iff.mpr hza0
    rw [div_eq_mul_inv]
    calc
      ‖z‖ * (‖a‖ * ‖z - a‖)⁻¹
          = ‖z‖ * ‖a‖⁻¹ * ‖z - a‖⁻¹ := by
              field_simp [ha_norm_pos.ne', hza_norm_pos.ne']
      _ ≤ R * ‖a‖⁻¹ * ‖z - a‖⁻¹ := by
              gcongr
      _ ≤ R * ‖a‖⁻¹ * (2 * ‖a‖⁻¹) := by
              gcongr
              have hhalf_pos : 0 < ‖a‖ / 2 := by positivity
              have hinv : ‖z - a‖⁻¹ ≤ (‖a‖ / 2)⁻¹ := by
                simpa [one_div] using one_div_le_one_div_of_le hhalf_pos hza_lower
              have hhalf_inv : (‖a‖ / 2)⁻¹ = 2 * ‖a‖⁻¹ := by field_simp [ha_norm_pos.ne']
              simpa [hhalf_inv] using hinv
      _ = (2 * R) * (‖a‖⁻¹ ^ (2 : ℕ)) := by ring
  simpa [u, a] using hnorm
theorem hasProdUniformlyOn_divisorCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) {K : Set ℂ} (hK : IsCompact K)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdUniformlyOn
      (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        weierstrassFactor m (z / divisorZeroIndex₀_val p))
      (divisorCanonicalProduct m f (Set.univ : Set ℂ)) K := by
  rcases (isBounded_iff_forall_norm_le.1 hK.isBounded) with ⟨R0, hR0⟩
  set R : ℝ := max R0 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hnormK : ∀ z ∈ K, ‖z‖ ≤ R := fun z hzK => le_trans (hR0 z hzK) (le_max_left _ _)
  let g : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (4 * R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))
  have hu : Summable u := h_sum.mul_left (4 * R ^ (m + 1))
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin :
        ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ 2 * R} :
            Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  have hBound :
      ∀ᶠ p in Filter.cofinite, ∀ z ∈ K, ‖g p z‖ ≤ u p := by
    filter_upwards [h_big] with p hp z hzK
    have hzle : ‖z‖ ≤ R := hnormK z hzK
    have hz_div : ‖z / divisorZeroIndex₀_val p‖ ≤ (1 / 2 : ℝ) := by
      exact norm_div_le_half_of_norm_le_of_two_mul_lt hRpos hzle hp
    have hE :
        ‖weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1‖ ≤
          4 * ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) :=
      weierstrassFactor_sub_one_pow_bound (m := m) (z := z / divisorZeroIndex₀_val p) hz_div
    have hz_pow :
        ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) ≤
          (R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
      have : ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        simp [div_eq_mul_inv]
      rw [this]
      have : (‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹) ^ (m + 1) =
          ‖z‖ ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
        simp [mul_pow]
      rw [this]
      have hzle_pow : ‖z‖ ^ (m + 1) ≤ R ^ (m + 1) :=
        pow_le_pow_left₀ (norm_nonneg z) hzle (m + 1)
      gcongr
    dsimp [g, u]
    nlinarith [hE, hz_pow]
  have hcts : ∀ p, ContinuousOn (g p) K := by
    intro p
    have hcontE : Continuous (fun z : ℂ => weierstrassFactor m z) :=
      (differentiable_weierstrassFactor m).continuous
    have hdiv : Continuous fun z : ℂ => z / divisorZeroIndex₀_val p := by
      simpa [div_eq_mul_inv] using! (continuous_id.mul continuous_const)
    have hcont : Continuous fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p) :=
      hcontE.comp hdiv
    simpa only [g] using hcont.continuousOn.fun_sub continuous_const.continuousOn
  have hprod :
      HasProdUniformlyOn (fun p z ↦ 1 + g p z) (fun z ↦ ∏' p, (1 + g p z)) K := by
    simpa using
      Summable.hasProdUniformlyOn_one_add (f := g) (u := u) (K := K) hK hu hBound hcts
  simpa [g, divisorCanonicalProduct, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    using! hprod
theorem hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdLocallyUniformlyOn
      (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        weierstrassFactor m (z / divisorZeroIndex₀_val p))
      (divisorCanonicalProduct m f (Set.univ : Set ℂ))
      (Set.univ : Set ℂ) := by
  refine hasProdLocallyUniformlyOn_of_forall_compact
      (f := fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p))
      (g := divisorCanonicalProduct m f (Set.univ : Set ℂ))
      (s := (Set.univ : Set ℂ)) isOpen_univ ?_
  intro K hKU hK
  simpa using
    (hasProdUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) (K := K) hK h_sum)
theorem differentiableOn_divisorCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    DifferentiableOn ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) (Set.univ : Set ℂ) := by
  have hloc :
      TendstoLocallyUniformlyOn
        (fun (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) =>
          ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        Filter.atTop (Set.univ : Set ℂ) := by
    simpa [HasProdLocallyUniformlyOn] using
      (hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum)
  have hF :
      ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in Filter.atTop,
        DifferentiableOn ℂ
          (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
          (Set.univ : Set ℂ) := by
    refine Filter.Eventually.of_forall ?_
    intro s
    have hdiff :
        Differentiable ℂ
          (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p)) := by
      let F : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
        fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p)
      have hF' : ∀ p ∈ s, Differentiable ℂ (F p) := by
        intro p hp
        have hdiv : Differentiable ℂ (fun z : ℂ => z / divisorZeroIndex₀_val p) := by
          have : Differentiable ℂ (fun z : ℂ => z * ((divisorZeroIndex₀_val p)⁻¹)) :=
            (differentiable_id : Differentiable ℂ (fun z : ℂ => z)).mul_const
              ((divisorZeroIndex₀_val p)⁻¹)
          simp [div_eq_mul_inv]
        exact (differentiable_weierstrassFactor m).comp hdiv
      simpa [F] using (Differentiable.fun_finsetProd (𝕜 := ℂ) (f := F) (u := s) hF')
    simpa using hdiff.differentiableOn
  have : (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))).NeBot :=
    Filter.atTop_neBot
  exact hloc.differentiableOn hF isOpen_univ
theorem logDeriv_divisorCanonicalProduct_one_eq_tsum
    {f : ℂ → ℂ} {z : ℂ}
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p)
    (hprod_ne : divisorCanonicalProduct 1 f (Set.univ : Set ℂ) z ≠ 0) :
    logDeriv (divisorCanonicalProduct 1 f (Set.univ : Set ℂ)) z =
      ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        (1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := by
  let Φ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p w => weierstrassFactor 1 (w / divisorZeroIndex₀_val p)
  have hf : ∀ p, Φ p z ≠ 0 := by
    intro p
    have hp0 : divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
    refine weierstrassFactor_ne_zero_of_ne_one 1 ?_
    intro h
    exact hz p ((div_eq_one_iff_eq hp0).1 h)
  have hd : ∀ p, DifferentiableOn ℂ (Φ p) (Set.univ : Set ℂ) := by
    intro p
    have hdiv : Differentiable ℂ (fun w : ℂ => w / divisorZeroIndex₀_val p) := by
      have : Differentiable ℂ (fun w : ℂ => w * ((divisorZeroIndex₀_val p)⁻¹)) :=
        (differentiable_id : Differentiable ℂ (fun w : ℂ => w)).mul_const
          ((divisorZeroIndex₀_val p)⁻¹)
      simp [div_eq_mul_inv]
    exact ((differentiable_weierstrassFactor 1).comp hdiv).differentiableOn
  have hm' : Summable fun p => logDeriv (Φ p) z := by
    have hm :
        Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
          1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) :=
      summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq h_sum hz
    refine hm.congr ?_
    intro p
    have hp0 : divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
    simpa [Φ] using
      (Complex.logDeriv_weierstrassFactor_one_div
        (a := divisorZeroIndex₀_val p) (z := z) hp0 (hz p)).symm
  have htend : MultipliableLocallyUniformlyOn Φ (Set.univ : Set ℂ) := by
    have hprod := hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ
      (m := 1) (f := f) h_sum
    simpa [Φ, divisorCanonicalProduct] using hprod.multipliableLocallyUniformlyOn
  have hnez : (∏' p, Φ p z) ≠ 0 := by
    simpa [Φ, divisorCanonicalProduct] using hprod_ne
  have hlog : logDeriv (∏' p, Φ p ·) z = ∑' p, logDeriv (Φ p) z :=
    logDeriv_tprod_eq_tsum (s := (Set.univ : Set ℂ)) isOpen_univ (by simp)
      hf hd hm' htend hnez
  calc
    logDeriv (divisorCanonicalProduct 1 f (Set.univ : Set ℂ)) z
        = ∑' p, logDeriv (Φ p) z := by
          simpa [Φ, divisorCanonicalProduct] using! hlog
    _ = ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          (1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) := by
          refine tsum_congr fun p => ?_
          have hp0 : divisorZeroIndex₀_val p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
          simpa [Φ] using
            Complex.logDeriv_weierstrassFactor_one_div
              (a := divisorZeroIndex₀_val p) (z := z) hp0 (hz p)
end Complex.Hadamard
end
section
noncomputable section
open Set
open scoped Topology BigOperators
namespace Complex.Hadamard
lemma divisor_univ_eq_analyticOrderNatAt_int {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    MeromorphicOn.divisor f (Set.univ : Set ℂ) z = (analyticOrderNatAt f z : ℤ) := by
  have hmero : MeromorphicOn f (Set.univ : Set ℂ) := by
    intro w hw
    exact (Differentiable.analyticAt (f := f) hf w).meromorphicAt
  simp only
    [MeromorphicOn.divisor_apply hmero (by simp : z ∈ (Set.univ : Set ℂ)), analyticOrderNatAt]
  have han : AnalyticAt ℂ f z := Differentiable.analyticAt (f := f) hf z
  cases h : analyticOrderAt f z with
  | top =>
      simp [han.meromorphicOrderAt_eq, h]
  | coe n =>
      simp [han.meromorphicOrderAt_eq, h]
theorem divisorZeroIndex₀_fiber_finite (f : ℂ → ℂ) (z₀ : ℂ) :
    ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | divisorZeroIndex₀_val p = z₀} :
      Set _).Finite := by
  have hsub :
      ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | divisorZeroIndex₀_val p = z₀} : Set _)
        ⊆ ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ ‖z₀‖} :
          Set _) := by
    intro p hp
    have : divisorZeroIndex₀_val p = z₀ := hp
    simp [this]
  have hfin :
      ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ ‖z₀‖} :
        Set _).Finite := by
    have : Metric.closedBall (0 : ℂ) ‖z₀‖ ⊆ (Set.univ : Set ℂ) := by simp
    simpa using (divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ))
      (B := ‖z₀‖) this)
  exact hfin.subset hsub
def divisorZeroIndex₀_fiberFinset (f : ℂ → ℂ) (z₀ : ℂ) :
    Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
  (divisorZeroIndex₀_fiber_finite (f := f) z₀).toFinset
@[simp]
lemma mem_divisorZeroIndex₀_fiberFinset (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀ ↔ divisorZeroIndex₀_val p = z₀ := by
  simp [divisorZeroIndex₀_fiberFinset]
theorem eventually_atTop_subset_fiberFinset
    (f : ℂ → ℂ) (z₀ : ℂ) :
    ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
      divisorZeroIndex₀_fiberFinset (f := f) z₀ ⊆ s := by
  refine (Filter.eventually_atTop.2 ?_)
  refine ⟨divisorZeroIndex₀_fiberFinset (f := f) z₀, ?_⟩
  intro s hs
  exact hs
lemma divisorZeroIndex₀_fiberFinset_card_eq_toNat_divisor (f : ℂ → ℂ) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (divisorZeroIndex₀_fiberFinset (f := f) z₀).card =
      Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀) := by
  let S : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := {p | divisorZeroIndex₀_val p = z₀}
  have hS : S.Finite := divisorZeroIndex₀_fiber_finite (f := f) z₀
  set n : ℕ := Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀)
  have hcard : Nat.card S = n := by
    classical
    have : Fintype S := hS.fintype
    let e : S ≃ Fin n :=
      { toFun := by
          intro x
          rcases x with ⟨p, hp⟩
          rcases p with ⟨⟨z, q⟩, hz⟩
          have hzEq : z = z₀ := by simpa [divisorZeroIndex₀_val] using! hp
          subst hzEq
          simpa [n] using q
        invFun := by
          intro q
          refine ⟨⟨⟨z₀, ?_⟩, hz₀⟩, ?_⟩
          · simpa [n] using q
          · simp [S, divisorZeroIndex₀_val]
        left_inv := by
          rintro ⟨p, hp⟩
          rcases p with ⟨⟨z, q⟩, hz⟩
          have hzEq : z = z₀ := by simpa [divisorZeroIndex₀_val] using! hp
          subst hzEq
          (ext; rfl)
        right_inv := by
          intro q
          rfl }
    have h := Nat.card_congr (α := S) (β := Fin n) e
    simpa using (h.trans (by simp))
  have hSncard : S.ncard = n := by
    simpa [Nat.card_coe_set_eq] using hcard
  have hto : hS.toFinset = divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
    rfl
  have htoFinset : S.ncard = (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
    have h' : S.ncard = hS.toFinset.card := Set.ncard_eq_toFinset_card S hS
    simpa [hto] using h'
  exact htoFinset.symm.trans hSncard
lemma divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (divisorZeroIndex₀_fiberFinset (f := f) z₀).card = analyticOrderNatAt f z₀ := by
  have hdiv :
      MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀ = (analyticOrderNatAt f z₀ : ℤ) :=
    divisor_univ_eq_analyticOrderNatAt_int (f := f) hf z₀
  have htoNat : Int.toNat (MeromorphicOn.divisor f (Set.univ : Set ℂ) z₀) =
    analyticOrderNatAt f z₀ := by
    simp [hdiv]
  exact (divisorZeroIndex₀_fiberFinset_card_eq_toNat_divisor (f := f) (z₀ := z₀) hz₀).trans htoNat
lemma not_mem_divisorZeroIndex₀_fiberFinset_iff_val_ne
    {f : ℂ → ℂ} (z₀ : ℂ) (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    p ∉ divisorZeroIndex₀_fiberFinset (f := f) z₀ ↔ divisorZeroIndex₀_val p ≠ z₀ := by
  simp [mem_divisorZeroIndex₀_fiberFinset]
end Complex.Hadamard
end
end
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
noncomputable def divisorComplementFactor
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) : ℂ := by
  classical
  exact if p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀ then (1 : ℂ)
    else weierstrassFactor m (z / divisorZeroIndex₀_val p)
@[simp]
theorem divisorComplementFactor_eq_one_of_mem
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ)
    (hp : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀) :
    divisorComplementFactor m f z₀ p z = 1 := by
  classical
  simp [divisorComplementFactor, hp]
@[simp]
theorem divisorComplementFactor_eq_weierstrassFactor_of_not_mem
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ)
    (hp : p ∉ divisorZeroIndex₀_fiberFinset (f := f) z₀) :
    divisorComplementFactor m f z₀ p z =
      weierstrassFactor m (z / divisorZeroIndex₀_val p) := by
  classical
  simp [divisorComplementFactor, hp]
lemma divisorComplementFactor_def
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) :
    divisorComplementFactor m f z₀ p z =
      if divisorZeroIndex₀_val p = z₀ then (1 : ℂ)
      else weierstrassFactor m (z / divisorZeroIndex₀_val p) := by
  classical
  by_cases h : divisorZeroIndex₀_val p = z₀
  · have hp : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
      simpa [mem_divisorZeroIndex₀_fiberFinset] using h
    simp [divisorComplementFactor_eq_one_of_mem, hp, h]
  · have hp : p ∉ divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
      intro hmem
      exact h ((mem_divisorZeroIndex₀_fiberFinset f z₀ p).1 hmem)
    simp [divisorComplementFactor_eq_weierstrassFactor_of_not_mem, hp, h]
noncomputable def divisorPartialProduct (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) : ℂ :=
  ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p)
theorem differentiable_weierstrassFactor_divisorZeroIndex₀ (m : ℕ) {f : ℂ → ℂ}
    (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) :
    Differentiable ℂ (fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)) := by
  have hdiv : Differentiable ℂ (fun z : ℂ => z / divisorZeroIndex₀_val p) := by
    simp [div_eq_mul_inv]
  exact (differentiable_weierstrassFactor m).comp hdiv
theorem differentiable_divisorPartialProduct (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) :
    Differentiable ℂ (divisorPartialProduct m f s) := by
  let Φ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p z => weierstrassFactor m (z / divisorZeroIndex₀_val p)
  have hΦ : ∀ p ∈ s, Differentiable ℂ (Φ p) := by
    intro p _hp
    exact differentiable_weierstrassFactor_divisorZeroIndex₀ m p
  simpa [divisorPartialProduct, Φ] using!
    (Differentiable.fun_finsetProd (𝕜 := ℂ) (f := Φ) (u := s) hΦ)
theorem analyticAt_divisorPartialProduct (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z₀ : ℂ) :
    AnalyticAt ℂ (divisorPartialProduct m f s) z₀ :=
  (differentiable_divisorPartialProduct m f s).analyticAt z₀
noncomputable def divisorComplementPartialProduct
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) : ℂ :=
  ∏ p ∈ s, divisorComplementFactor m f z₀ p z
@[simp]
lemma divisorComplementPartialProduct_def
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) :
    divisorComplementPartialProduct m f z₀ s z =
      ∏ p ∈ s, if divisorZeroIndex₀_val p = z₀ then (1 : ℂ)
        else weierstrassFactor m (z / divisorZeroIndex₀_val p) := by
  simp [divisorComplementPartialProduct, divisorComplementFactor,
    mem_divisorZeroIndex₀_fiberFinset]
theorem differentiable_divisorComplementPartialProduct
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) :
    Differentiable ℂ (divisorComplementPartialProduct m f z₀ s) := by
  let Φ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ :=
    fun p z => divisorComplementFactor m f z₀ p z
  have hΦ : ∀ p ∈ s, Differentiable ℂ (Φ p) := by
    intro p _hp
    by_cases hpF : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀
    · have hΦp : Φ p = fun _ => (1 : ℂ) := by
        ext z
        simp only [Φ, divisorComplementFactor_eq_one_of_mem m f z₀ p z hpF]
      rw [hΦp]
      exact differentiable_const (1 : ℂ)
    · have hΦp : Φ p = fun z => weierstrassFactor m (z / divisorZeroIndex₀_val p) := by
        ext z
        simp only [Φ, divisorComplementFactor_eq_weierstrassFactor_of_not_mem m f z₀ p z hpF]
      rw [hΦp]
      exact differentiable_weierstrassFactor_divisorZeroIndex₀ m p
  have hEq : (fun z : ℂ => ∏ p ∈ s, Φ p z) =
      divisorComplementPartialProduct m f z₀ s := by
    ext z
    simp [Φ, divisorComplementPartialProduct]
  have : Differentiable ℂ (fun z : ℂ => ∏ p ∈ s, Φ p z) := by
    simpa using (Differentiable.fun_finsetProd (𝕜 := ℂ) (f := Φ) (u := s) hΦ)
  simpa [hEq] using this
noncomputable def divisorComplementCanonicalProduct
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) (z : ℂ) : ℂ :=
  ∏' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), divisorComplementFactor m f z₀ p z
theorem hasProdUniformlyOn_divisorComplementCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) {K : Set ℂ} (hK : IsCompact K)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdUniformlyOn (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        divisorComplementFactor m f z₀ p z) (divisorComplementCanonicalProduct m f z₀)
      K := by
  rcases (isBounded_iff_forall_norm_le.1 hK.isBounded) with ⟨R0, hR0⟩
  set R : ℝ := max R0 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hnormK : ∀ z ∈ K, ‖z‖ ≤ R := fun z hzK => le_trans (hR0 z hzK) (le_max_left _ _)
  let term : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ := fun p z =>
    divisorComplementFactor m f z₀ p z
  let g : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ → ℂ := fun p z => term p z - 1
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (4 * R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))
  have hu : Summable u := h_sum.mul_left (4 * R ^ (m + 1))
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin :
        ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤ 2 * R} :
          Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  have hBound :
      ∀ᶠ p in Filter.cofinite, ∀ z ∈ K, ‖g p z‖ ≤ u p := by
    filter_upwards [h_big] with p hp z hzK
    by_cases hpF : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀
    · have hval : divisorZeroIndex₀_val p = z₀ :=
        (mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := z₀) p).1 hpF
      have hu0 : 0 ≤ u p := by
        dsimp [u]
        refine mul_nonneg ?_ ?_
        · nlinarith [pow_nonneg (show 0 ≤ R from le_of_lt hRpos) (m + 1)]
        · exact pow_nonneg (inv_nonneg.2 (norm_nonneg _)) (m + 1)
      simp [g, term, divisorComplementFactor, hval, hu0, sub_eq_add_neg]
    · have hzle : ‖z‖ ≤ R := hnormK z hzK
      have hz_div : ‖z / divisorZeroIndex₀_val p‖ ≤ (1 / 2 : ℝ) := by
        have h2R_pos : 0 < (2 * R : ℝ) := by nlinarith [hRpos]
        have hinv : ‖divisorZeroIndex₀_val p‖⁻¹ < (2 * R)⁻¹ := by
          simpa [one_div] using (one_div_lt_one_div_of_lt h2R_pos hp)
        have hmul_le : ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ ≤ R * ‖divisorZeroIndex₀_val p‖⁻¹ := by
          refine mul_le_mul_of_nonneg_right hzle ?_
          exact inv_nonneg.2 (norm_nonneg _)
        have hmul_lt : R * ‖divisorZeroIndex₀_val p‖⁻¹ < R * (2 * R)⁻¹ :=
          mul_lt_mul_of_pos_left hinv hRpos
        have hlt : ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ < R * (2 * R)⁻¹ :=
          lt_of_le_of_lt hmul_le hmul_lt
        have hRhalf : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by
          have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
          have : R * (2 * R)⁻¹ = R / (2 * R) := by simp [div_eq_mul_inv]
          rw [this]
          field_simp [hRne]
        have hnorm : ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
          simp [div_eq_mul_inv]
        have hzlt : ‖z / divisorZeroIndex₀_val p‖ < (1 / 2 : ℝ) := by
          calc
            ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := hnorm
            _ < R * (2 * R)⁻¹ := hlt
            _ = (1 / 2 : ℝ) := hRhalf
        exact le_of_lt hzlt
      have hE : ‖weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1‖ ≤
            4 * ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) :=
        weierstrassFactor_sub_one_pow_bound (m := m) (z := z / divisorZeroIndex₀_val p) hz_div
      have hz_pow : ‖z / divisorZeroIndex₀_val p‖ ^ (m + 1) ≤
            (R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
        have : ‖z / divisorZeroIndex₀_val p‖ = ‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
          simp [div_eq_mul_inv]
        rw [this]
        have : (‖z‖ * ‖divisorZeroIndex₀_val p‖⁻¹) ^ (m + 1) =
            ‖z‖ ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
          simp [mul_pow]
        rw [this]
        have hzle_pow : ‖z‖ ^ (m + 1) ≤ R ^ (m + 1) :=
          pow_le_pow_left₀ (norm_nonneg z) hzle (m + 1)
        gcongr
      dsimp [g, term, u]
      simp [divisorComplementFactor, hpF] at *
      nlinarith [hE, hz_pow]
  have hcts : ∀ p, ContinuousOn (g p) K := by
    intro p
    by_cases hpF : p ∈ divisorZeroIndex₀_fiberFinset (f := f) z₀
    · have hval : divisorZeroIndex₀_val p = z₀ :=
        (mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := z₀) p).1 hpF
      simpa [g, term, divisorComplementFactor, hval, sub_eq_add_neg, add_assoc, add_left_comm,
        add_comm] using
        (continuousOn_const : ContinuousOn (fun _ : ℂ => (0 : ℂ)) K)
    · have hvalne : divisorZeroIndex₀_val p ≠ z₀ :=
        (not_mem_divisorZeroIndex₀_fiberFinset_iff_val_ne (f := f) z₀ p).1 hpF
      have hcontE : Continuous (fun z : ℂ => weierstrassFactor m z) :=
        (differentiable_weierstrassFactor m).continuous
      have hdiv : Continuous fun z : ℂ => z / divisorZeroIndex₀_val p := by
        simpa [div_eq_mul_inv] using! (continuous_id.mul continuous_const)
      have hcont : Continuous fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p) :=
        hcontE.comp hdiv
      have : ContinuousOn (fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p) - 1) K :=
        (hcont.continuousOn.sub continuous_const.continuousOn)
      simpa [g, term, divisorComplementFactor, mem_divisorZeroIndex₀_fiberFinset, hvalne] using this
  have hprod :
      HasProdUniformlyOn (fun p z ↦ 1 + g p z) (fun z ↦ ∏' p, (1 + g p z)) K := by
    simpa using
      Summable.hasProdUniformlyOn_one_add (f := g) (u := u) (K := K) hK hu hBound hcts
  have hterm :
      HasProdUniformlyOn (fun p z ↦ term p z) (fun z ↦ ∏' p, term p z) K := by
    simpa [g, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hprod
  refine hterm.congr_right ?_
  intro z hz
  simp [term, divisorComplementCanonicalProduct, divisorComplementFactor]
theorem hasProdLocallyUniformlyOn_divisorComplementCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    HasProdLocallyUniformlyOn
      (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
        divisorComplementFactor m f z₀ p z)
      (divisorComplementCanonicalProduct m f z₀)
      (Set.univ : Set ℂ) := by
  refine hasProdLocallyUniformlyOn_of_forall_compact
      (f := fun p z => divisorComplementFactor m f z₀ p z)
      (g := divisorComplementCanonicalProduct m f z₀) (s := (Set.univ : Set ℂ))
      isOpen_univ ?_
  intro K hKU hK
  simpa using
    (hasProdUniformlyOn_divisorComplementCanonicalProduct_univ (m := m) (f := f) (z₀ := z₀)
      (K := K) hK h_sum)
theorem tendstoLocallyUniformlyOn_divisorComplementPartialProduct_univ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    TendstoLocallyUniformlyOn
      (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
        divisorComplementPartialProduct m f z₀ s)
      (divisorComplementCanonicalProduct m f z₀)
      Filter.atTop
      (Set.univ : Set ℂ) := by
  have hprod :
      HasProdLocallyUniformlyOn
        (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
          divisorComplementFactor m f z₀ p z)
        (divisorComplementCanonicalProduct m f z₀)
        (Set.univ : Set ℂ) :=
    hasProdLocallyUniformlyOn_divisorComplementCanonicalProduct_univ (m := m) (f := f)
      (z₀ := z₀) h_sum
  have h :
      TendstoLocallyUniformlyOn
        (fun (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z : ℂ) =>
          ∏ p ∈ s,
            if divisorZeroIndex₀_val p = z₀ then (1 : ℂ)
            else weierstrassFactor m (z / divisorZeroIndex₀_val p))
        (divisorComplementCanonicalProduct m f z₀)
        Filter.atTop
        (Set.univ : Set ℂ) := by
    simpa [HasProdLocallyUniformlyOn, divisorComplementFactor, mem_divisorZeroIndex₀_fiberFinset]
      using hprod
  refine h.congr (G := fun s z => divisorComplementPartialProduct m f z₀ s z) ?_
  intro s z hz
  simp [divisorComplementPartialProduct_def]
theorem differentiableOn_divisorComplementCanonicalProduct_univ
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    DifferentiableOn ℂ (divisorComplementCanonicalProduct m f z₀) (Set.univ : Set ℂ) := by
  have hloc :
      TendstoLocallyUniformlyOn
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          divisorComplementPartialProduct m f z₀ s)
        (divisorComplementCanonicalProduct m f z₀)
        Filter.atTop
        (Set.univ : Set ℂ) :=
    tendstoLocallyUniformlyOn_divisorComplementPartialProduct_univ (m := m) (f := f)
      (z₀ := z₀) h_sum
  have hF :
      ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in Filter.atTop,
        DifferentiableOn ℂ (divisorComplementPartialProduct m f z₀ s) (Set.univ : Set ℂ) := by
    refine Filter.Eventually.of_forall ?_
    intro s
    exact (differentiable_divisorComplementPartialProduct m f z₀ s).differentiableOn
  have : (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))).NeBot :=
    Filter.atTop_neBot
  exact hloc.differentiableOn hF isOpen_univ
lemma divisorPartialProduct_eq_fiber_mul_complement_of_subset
    (m : ℕ) (f : ℂ → ℂ) (z₀ z : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hs : divisorZeroIndex₀_fiberFinset (f := f) z₀ ⊆ s) :
    divisorPartialProduct m f s z =
      divisorPartialProduct m f (divisorZeroIndex₀_fiberFinset (f := f) z₀) z *
        divisorComplementPartialProduct m f z₀ s z := by
  classical
  let fiber : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
    divisorZeroIndex₀_fiberFinset (f := f) z₀
  let P : divisorZeroIndex₀ f (Set.univ : Set ℂ) → Prop := fun p => p ∈ fiber
  let term : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ :=
    fun p => weierstrassFactor m (z / divisorZeroIndex₀_val p)
  have hfilter : s.filter P = fiber := by
    ext p
    constructor
    · intro hp
      exact (Finset.mem_filter.mp hp).2
    · intro hp
      exact Finset.mem_filter.mpr ⟨hs hp, hp⟩
  have hsplit :
      (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) = ∏ p ∈ s, term p := by
    simpa [term] using
      (Finset.prod_filter_mul_prod_filter_not (s := s) (p := P) (f := term))
  have hP : (∏ p ∈ s with P p, term p) = divisorPartialProduct m f fiber z := by
    have hg : ∀ x ∈ s \ fiber, (if x ∈ fiber then term x else (1 : ℂ)) = 1 := by
      intro x hx
      have hxnot : x ∉ fiber := (Finset.mem_sdiff.mp hx).2
      simp [hxnot]
    have hfg :
        ∀ x ∈ fiber, term x = (if x ∈ fiber then term x else (1 : ℂ)) := by
      intro x hx
      simp [hx]
    have hsub := (Finset.prod_subset_one_on_sdiff (s₁ := fiber) (s₂ := s)
        (f := term) (g := fun x => if x ∈ fiber then term x else (1 : ℂ)) hs hg hfg)
    simpa [divisorPartialProduct, term, P, fiber, Finset.prod_filter] using hsub.symm
  have hnotP : (∏ p ∈ s with ¬ P p, term p) = divisorComplementPartialProduct m f z₀ s z := by
    simp [divisorComplementPartialProduct, divisorComplementFactor, term, P, fiber,
      Finset.prod_filter, mem_divisorZeroIndex₀_fiberFinset]
  have hsplit' : ∏ p ∈ s, term p = (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) :=
    hsplit.symm
  calc
    divisorPartialProduct m f s z
        = ∏ p ∈ s, term p := by simp [divisorPartialProduct, term]
    _ = (∏ p ∈ s with P p, term p) * (∏ p ∈ s with ¬ P p, term p) := hsplit'
    _ = divisorPartialProduct m f fiber z * divisorComplementPartialProduct m f z₀ s z := by
      simp [hP, hnotP, fiber]
end Complex.Hadamard
end
section
noncomputable section
open Complex Filter Function Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
theorem analyticOrderAt_finset_prod_weierstrassFactor_divisorZeroIndex₀
    (m : ℕ) (f : ℂ → ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) (z₀ : ℂ) :
    analyticOrderAt (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
        z₀ = ((s.filter (fun p => divisorZeroIndex₀_val p = z₀)).card : ℕ∞) := by
  classical
  refine Finset.induction_on s ?base ?step
  · simp [analyticOrderAt_eq_zero]
  · intro p s hp hs
    by_cases hEq : divisorZeroIndex₀_val p = z₀
    · have hp0 : divisorZeroIndex₀_val p ≠ 0 := p.property
      have han_fac :
          AnalyticAt ℂ (fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)) z₀ := by
        exact (differentiable_weierstrassFactor_divisorZeroIndex₀ m p).analyticAt z₀
      have han_rest : AnalyticAt ℂ (fun z : ℂ => ∏ q ∈ s, weierstrassFactor m
          (z / divisorZeroIndex₀_val q)) z₀ := by
        simpa [divisorPartialProduct] using! analyticAt_divisorPartialProduct m f s z₀
      let fac : ℂ → ℂ := fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)
      let rest : ℂ → ℂ := fun z : ℂ => ∏ q ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val q)
      have hmul :
          analyticOrderAt (fac * rest) z₀ =
            analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := by
        simpa [fac, rest] using (analyticOrderAt_mul (z₀ := z₀) han_fac han_rest)
      have hcard :
          (Finset.filter (fun q => divisorZeroIndex₀_val q = z₀) (insert p s)).card =
            (Finset.filter (fun q => divisorZeroIndex₀_val q = z₀) s).card + 1 := by
        simp [hEq, hp, Finset.filter_insert]
      have hfac : analyticOrderAt fac z₀ = (1 : ℕ∞) := by
        simpa [fac, hEq] using
          (analyticOrderAt_weierstrassFactor_div_self (m := m) (a := divisorZeroIndex₀_val p) hp0)
      have hrest : analyticOrderAt rest z₀ = ((s.filter
          (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
        simpa [rest] using hs
      have hcongr :
          (fun z : ℂ => ∏ q ∈ insert p s, weierstrassFactor m (z / divisorZeroIndex₀_val q))
            =ᶠ[𝓝 z₀] (fac * rest) := by
        refine Filter.Eventually.of_forall ?_
        intro z
        simp [fac, rest, Finset.prod_insert, hp, Pi.mul_apply]
      calc
        analyticOrderAt (fun z : ℂ => ∏ q ∈ insert p s, weierstrassFactor m
            (z / divisorZeroIndex₀_val q)) z₀ = analyticOrderAt (fac * rest) z₀ := by
              simpa using (analyticOrderAt_congr hcongr)
        _ = analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := hmul
        _ = (1 : ℕ∞) + ((s.filter (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
              simp [hfac, hrest]
        _ = (((insert p s).filter (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
              simp [hcard, Nat.add_comm]
    · have han_fac :
          AnalyticAt ℂ (fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)) z₀ := by
        exact (differentiable_weierstrassFactor_divisorZeroIndex₀ m p).analyticAt z₀
      have hfac0 : analyticOrderAt (fun z : ℂ => weierstrassFactor m
          (z / divisorZeroIndex₀_val p)) z₀ = 0 := by
        have hp0 : divisorZeroIndex₀_val p ≠ 0 := p.property
        have hval : weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) ≠ 0 := by
          have : (z₀ / divisorZeroIndex₀_val p) ≠ 1 := by
            intro h1
            have : z₀ = divisorZeroIndex₀_val p := by
              have : z₀ = (z₀ / divisorZeroIndex₀_val p) * (divisorZeroIndex₀_val p) := by
                simp [div_eq_mul_inv]
              simpa [h1, div_eq_mul_inv, hp0] using this
            exact hEq (this.symm)
          exact (weierstrassFactor_ne_zero_iff m (z₀ / divisorZeroIndex₀_val p)).2 this
        simpa using (han_fac.analyticOrderAt_eq_zero).2 (by simpa using hval)
      have hcard :
          (Finset.filter (fun q => divisorZeroIndex₀_val q = z₀) (insert p s)).card =
            (Finset.filter (fun q => divisorZeroIndex₀_val q = z₀) s).card := by
        simp [hEq, Finset.filter_insert]
      have han_rest : AnalyticAt ℂ (fun z : ℂ => ∏ q ∈ s, weierstrassFactor m
          (z / divisorZeroIndex₀_val q)) z₀ := by
        simpa [divisorPartialProduct] using! analyticAt_divisorPartialProduct m f s z₀
      let fac : ℂ → ℂ := fun z : ℂ => weierstrassFactor m (z / divisorZeroIndex₀_val p)
      let rest : ℂ → ℂ := fun z : ℂ => ∏ q ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val q)
      have hmul :
          analyticOrderAt (fac * rest) z₀ =
            analyticOrderAt fac z₀ + analyticOrderAt rest z₀ := by
        simpa [fac, rest] using (analyticOrderAt_mul (z₀ := z₀) han_fac han_rest)
      have hcongr :
          (fun z : ℂ => ∏ q ∈ insert p s, weierstrassFactor m (z / divisorZeroIndex₀_val q))
            =ᶠ[𝓝 z₀] (fac * rest) := by
        refine Filter.Eventually.of_forall ?_
        intro z
        simp [fac, rest, Finset.prod_insert, hp, Pi.mul_apply]
      calc
        analyticOrderAt (fun z : ℂ => ∏ q ∈ insert p s, weierstrassFactor m
        (z / divisorZeroIndex₀_val q)) z₀
            = analyticOrderAt (fac * rest) z₀ := by
              simpa using (analyticOrderAt_congr hcongr)
        _ = analyticOrderAt rest z₀ := by
              calc
                analyticOrderAt (fac * rest) z₀ = analyticOrderAt fac z₀ +
                    analyticOrderAt rest z₀ := hmul
                _ = analyticOrderAt rest z₀ := by
                      have hfac0' : analyticOrderAt fac z₀ = 0 := by
                        simpa [fac] using hfac0
                      simp [hfac0']
        _ = ((s.filter (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
              simpa [rest] using hs
        _ = (((insert p s).filter (fun q => divisorZeroIndex₀_val q = z₀)).card : ℕ∞) := by
              simpa using congrArg (fun n : ℕ => (n : ℕ∞)) hcard.symm
theorem analyticOrderAt_partialProduct_eq_fiberCard_of_subset
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hs : divisorZeroIndex₀_fiberFinset (f := f) z₀ ⊆ s) :
    analyticOrderAt
        (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
        z₀ = ((divisorZeroIndex₀_fiberFinset (f := f) z₀).card : ℕ∞) := by
  have h :=
    analyticOrderAt_finset_prod_weierstrassFactor_divisorZeroIndex₀
      (m := m) (f := f) (s := s) (z₀ := z₀)
  have hfilter :
      s.filter (fun p => divisorZeroIndex₀_val p = z₀) =
        divisorZeroIndex₀_fiberFinset (f := f) z₀ := by
    ext p
    constructor
    · intro hp'
      have hpv : divisorZeroIndex₀_val p = z₀ := (Finset.mem_filter.mp hp').2
      simpa [mem_divisorZeroIndex₀_fiberFinset] using hpv
    · intro hp_fiber
      have hpv : divisorZeroIndex₀_val p = z₀ :=
        (mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := z₀) p).1 hp_fiber
      have hps : p ∈ s := hs (by simpa [mem_divisorZeroIndex₀_fiberFinset] using hpv)
      exact Finset.mem_filter.2 ⟨hps, hpv⟩
  simpa [hfilter] using h
theorem exists_analyticAt_eq_pow_smul_of_partialProduct_contains_fiber
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)))
    (hs : divisorZeroIndex₀_fiberFinset (f := f) z₀ ⊆ s) :
    ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g z₀ ∧ g z₀ ≠ 0 ∧
        (fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p))
          =ᶠ[𝓝 z₀]
          fun z : ℂ => (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card • g z := by
  let F : ℂ → ℂ := fun z : ℂ => ∏ p ∈ s, weierstrassFactor m (z / divisorZeroIndex₀_val p)
  have hF_ana : AnalyticAt ℂ F z₀ := by
    simpa [F, divisorPartialProduct] using! analyticAt_divisorPartialProduct m f s z₀
  have hOrder :
      analyticOrderAt F z₀ =
        ((divisorZeroIndex₀_fiberFinset (f := f) z₀).card : ℕ∞) := by
    simpa [F] using
      (analyticOrderAt_partialProduct_eq_fiberCard_of_subset (m := m)
      (f := f) (z₀ := z₀) (s := s) hs)
  refine (hF_ana.analyticOrderAt_eq_natCast (n := (divisorZeroIndex₀_fiberFinset
    (f := f) z₀).card)).1 ?_
  simp [hOrder]
end Complex.Hadamard
end
end
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
theorem tendstoLocallyUniformlyOn_divisorPartialProduct_univ
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    TendstoLocallyUniformlyOn
      (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) => divisorPartialProduct m f s)
      (divisorCanonicalProduct m f (Set.univ : Set ℂ))
      Filter.atTop
      (Set.univ : Set ℂ) := by
  have hprod :
      HasProdLocallyUniformlyOn
        (fun (p : divisorZeroIndex₀ f (Set.univ : Set ℂ)) (z : ℂ) =>
          weierstrassFactor m (z / divisorZeroIndex₀_val p))
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        (Set.univ : Set ℂ) :=
    hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  simpa [HasProdLocallyUniformlyOn, divisorPartialProduct] using! hprod
theorem tendstoUniformlyOn_divisorPartialProduct_div_pow_sub
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) {K : Set ℂ} (hK : IsCompact K) (hKz : ∀ z ∈ K, z ≠ z₀) :
    TendstoUniformlyOn
      (fun s z => (divisorPartialProduct m f s z) / (z - z₀) ^ k)
      (fun z => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ k)
      (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))))
      K := by
  have hloc :
      TendstoLocallyUniformlyOn
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) => divisorPartialProduct m f s)
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        Filter.atTop
        K :=
    (tendstoLocallyUniformlyOn_divisorPartialProduct_univ (m := m) (f := f) h_sum).mono
      (by intro z hz; simp)
  have hunif :
      TendstoUniformlyOn
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) => divisorPartialProduct m f s)
        (divisorCanonicalProduct m f (Set.univ : Set ℂ))
        Filter.atTop
        K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 hloc
  let h : ℂ → ℂ := fun z => ((z - z₀) ^ k)⁻¹
  have hh : ∃ C, ∀ z ∈ K, ‖h z‖ ≤ C := by
    have hcont : ContinuousOn h K := by
      have hpow : ContinuousOn (fun z : ℂ => (z - z₀) ^ k) K := by
        fun_prop
      refine hpow.inv₀ ?_
      intro z hz
      have hz0 : z - z₀ ≠ 0 := sub_ne_zero.mpr (hKz z hz)
      exact pow_ne_zero k hz0
    have hKimg : IsCompact (h '' K) := hK.image_of_continuousOn hcont
    rcases (isBounded_iff_forall_norm_le.1 hKimg.isBounded) with ⟨C, hC⟩
    refine ⟨C, ?_⟩
    intro z hz
    exact hC (h z) ⟨z, hz, rfl⟩
  have hunif' :=
    (TendstoUniformlyOn.mul_left_bounded (p := (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f
    (Set.univ : Set ℂ)))))
        (K := K)
        (F := fun s z => divisorPartialProduct m f s z)
        (f := fun z => divisorCanonicalProduct m f (Set.univ : Set ℂ) z)
        (h := h)
        hunif hh)
  simpa [h, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hunif'
theorem tendstoLocallyUniformlyOn_divisorPartialProduct_div_pow_sub
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun s z => (divisorPartialProduct m f s z) / (z - z₀) ^ k)
      (fun z => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ k)
      (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))))
      ((Set.univ : Set ℂ) \ {z₀}) := by
  have hopen : IsOpen ((Set.univ : Set ℂ) \ {z₀}) := by
    have hset : ((Set.univ : Set ℂ) \ {z₀}) = ({z₀} : Set ℂ)ᶜ := by
      ext z
      simp
    simp [hset]
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hopen).2 ?_
  intro K hKsub hK
  have hKz : ∀ z ∈ K, z ≠ z₀ := by
    intro z hzK
    have : z ∈ (Set.univ : Set ℂ) \ {z₀} := hKsub hzK
    exact by simpa [Set.mem_sdiff, Set.mem_singleton_iff] using this.2
  exact tendstoUniformlyOn_divisorPartialProduct_div_pow_sub
    (m := m) (f := f) h_sum (z₀ := z₀) (k := k) (hK := hK) hKz
open Filter
theorem exists_ball_eq_divisorCanonicalProduct_div_pow_eq
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    ∃ ε > 0, ∃ u : ℂ → ℂ, AnalyticAt ℂ u z₀ ∧
      u z₀ ≠ 0 ∧
        ∀ z : ℂ, z ∈ Metric.ball z₀ ε → z ≠ z₀ →
          (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card =
            (divisorComplementCanonicalProduct m f z₀ z) * u z := by
  let fiber : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
    divisorZeroIndex₀_fiberFinset (f := f) z₀
  have hfib : ∃ u : ℂ → ℂ, AnalyticAt ℂ u z₀ ∧ u z₀ ≠ 0 ∧
          (fun z : ℂ => divisorPartialProduct m f fiber z) =ᶠ[𝓝 z₀]
            fun z : ℂ => (z - z₀) ^ fiber.card • u z := by
    simpa [fiber, divisorPartialProduct] using
      (exists_analyticAt_eq_pow_smul_of_partialProduct_contains_fiber (m := m) (f := f) (z₀ := z₀)
        (s := fiber) (by rfl : fiber ⊆ fiber))
  rcases hfib with ⟨u, huA, hu0, huEq⟩
  have hmem : {z : ℂ | divisorPartialProduct m f fiber z =
      (z - z₀) ^ fiber.card • u z} ∈ 𝓝 z₀ := huEq
  rcases Metric.mem_nhds_iff.1 hmem with ⟨ε, hε, hball⟩
  refine ⟨ε, hε, u, huA, hu0, ?_⟩
  have hq :
      TendstoLocallyUniformlyOn (fun s z => (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card)
        (fun z => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ fiber.card)
        (Filter.atTop : Filter (Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))))
        ((Set.univ : Set ℂ) \ {z₀}) :=
    tendstoLocallyUniformlyOn_divisorPartialProduct_div_pow_sub
      (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀) (k := fiber.card)
  have hcomp :
      TendstoLocallyUniformlyOn
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          divisorComplementPartialProduct m f z₀ s)
        (divisorComplementCanonicalProduct m f z₀)
        Filter.atTop
        (Set.univ : Set ℂ) :=
    tendstoLocallyUniformlyOn_divisorComplementPartialProduct_univ (m := m) (f := f)
    (z₀ := z₀) h_sum
  intro z hz hzne
  have hz' : z ∈ ((Set.univ : Set ℂ) \ {z₀}) := by
    refine ⟨by simp, ?_⟩
    simpa [Set.mem_singleton_iff] using hzne
  have hF : Tendsto (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card) (Filter.atTop : Filter _)
        (𝓝 ((divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ fiber.card)) :=
    hq.tendsto_at hz'
  have hG0 : Tendsto  (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          divisorComplementPartialProduct m f z₀ s z) (Filter.atTop : Filter _)
        (𝓝 (divisorComplementCanonicalProduct m f z₀ z)) :=
    hcomp.tendsto_at (by simp : z ∈ (Set.univ : Set ℂ))
  have hG : Tendsto (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          (divisorComplementPartialProduct m f z₀ s z) * u z) (Filter.atTop : Filter _)
        (𝓝 ((divisorComplementCanonicalProduct m f z₀ z) * u z)) :=
    (hG0.mul tendsto_const_nhds)
  have hsub : ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
      fiber ⊆ s := eventually_atTop_subset_fiberFinset (f := f) z₀
  have heq_eventually :
      ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
        (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card
          = (divisorComplementPartialProduct m f z₀ s z) * u z := by
    filter_upwards [hsub] with s hs
    have hsplit :
        divisorPartialProduct m f s z =
          divisorPartialProduct m f fiber z * divisorComplementPartialProduct m f z₀ s z := by
      simpa [fiber] using
        (divisorPartialProduct_eq_fiber_mul_complement_of_subset (m := m) (f := f) (z₀ := z₀)
          (z := z) (s := s) hs)
    have hfibz :
        divisorPartialProduct m f fiber z = (z - z₀) ^ fiber.card • u z := by
      exact hball hz
    have hzpow : (z - z₀) ^ fiber.card ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr hzne)
    set a : ℂ := (z - z₀) ^ fiber.card
    have ha : a ≠ 0 := by simpa [a] using hzpow
    set c : ℂ := divisorComplementPartialProduct m f z₀ s z with hc
    rw [hsplit, hfibz, smul_eq_mul]
    calc
      ((a * u z) * c) / a
          = (a * (u z * c)) / a := by simp [mul_assoc]
      _ = u z * c := by
            simpa [mul_assoc] using (mul_div_cancel_left₀ (u z * c) ha)
      _ = c * u z := by ac_rfl
      _ = (divisorComplementPartialProduct m f z₀ s z) * u z := by
            simp [c]
  have hG' :
      Tendsto
        (fun s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) =>
          (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card)
        (Filter.atTop : Filter _)
        (𝓝 ((divisorComplementCanonicalProduct m f z₀ z) * u z)) := by
    have heq' :
        ∀ᶠ s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ)) in (Filter.atTop : Filter _),
          (divisorComplementPartialProduct m f z₀ s z) * u z
            = (divisorPartialProduct m f s z) / (z - z₀) ^ fiber.card := by
      filter_upwards [heq_eventually] with s hs
      exact hs.symm
    exact (hG.congr' heq')
  exact tendsto_nhds_unique hF hG'
theorem bddAbove_norm_divisorCanonicalProduct_div_pow_puncturedBall
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) : ∃ r > 0, BddAbove (norm ∘ (fun z : ℂ =>
      (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
        (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) ''
      ((Metric.ball z₀ r) \ {z₀})) := by
  rcases exists_ball_eq_divisorCanonicalProduct_div_pow_eq (m := m) (f := f) (h_sum := h_sum)
    (z₀ := z₀) with ⟨ε, hε, u, huA, hu0, hEq⟩
  have huC : ContinuousAt u z₀ := huA.continuousAt
  have hpre : {z : ℂ | ‖u z - u z₀‖ < 1} ∈ 𝓝 z₀ := by
    have : u ⁻¹' Metric.ball (u z₀) (1 : ℝ) ∈ 𝓝 z₀ :=
      huC.preimage_mem_nhds (Metric.ball_mem_nhds (u z₀) (by norm_num))
    simpa [Metric.ball, dist_eq_norm, Set.preimage] using this
  rcases Metric.mem_nhds_iff.1 hpre with ⟨r0, hr0pos, hr0sub⟩
  set r : ℝ := min (ε / 2) r0
  have hrpos : 0 < r := lt_min (by nlinarith [hε]) hr0pos
  have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_left _ _) (by nlinarith [hε])
  have huBound : ∀ z ∈ Metric.ball z₀ r, ‖u z‖ ≤ ‖u z₀‖ + 1 := by
    intro z hz
    have hz0 : z ∈ Metric.ball z₀ r0 := by
      have : r ≤ r0 := min_le_right _ _
      exact Metric.ball_subset_ball this hz
    have hdiff : ‖u z - u z₀‖ < 1 := hr0sub hz0
    have htri : ‖u z‖ ≤ ‖u z - u z₀‖ + ‖u z₀‖ := by
      simpa [sub_eq_add_neg, add_assoc] using
        (norm_add_le (u z - u z₀) (u z₀))
    have : ‖u z‖ ≤ 1 + ‖u z₀‖ := le_trans htri (by nlinarith [le_of_lt hdiff])
    nlinarith [this]
  have hdiffC :
      DifferentiableOn ℂ (divisorComplementCanonicalProduct m f z₀) (Set.univ : Set ℂ) :=
    differentiableOn_divisorComplementCanonicalProduct_univ (m := m) (f := f) (z₀ := z₀) h_sum
  have hcontC : ContinuousOn (divisorComplementCanonicalProduct m f z₀) (Metric.closedBall z₀ r) :=
    (hdiffC.continuousOn).mono (by intro z hz; simp)
  have hK : IsCompact (Metric.closedBall z₀ r) := isCompact_closedBall _ _
  rcases (isBounded_iff_forall_norm_le.1 (hK.image_of_continuousOn hcontC).isBounded) with ⟨C, hC⟩
  refine ⟨r, hrpos, ⟨C * (‖u z₀‖ + 1), ?_⟩⟩
  rintro _ ⟨z, hzset, rfl⟩
  rcases hzset with ⟨hzr, hzne⟩
  have hz_in_ε : z ∈ Metric.ball z₀ ε := Metric.ball_subset_ball hr_lt_ε.le hzr
  have hz_ne : z ≠ z₀ := by simpa [Set.mem_singleton_iff] using hzne
  have hq :
      (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card
        = divisorComplementCanonicalProduct m f z₀ z * u z :=
    hEq z hz_in_ε hz_ne
  have hCz : ‖divisorComplementCanonicalProduct m f z₀ z‖ ≤ C := by
    have hzK : z ∈ Metric.closedBall z₀ r := Metric.mem_closedBall.2 (le_of_lt hzr)
    exact hC _ ⟨z, hzK, rfl⟩
  have huZ : ‖u z‖ ≤ ‖u z₀‖ + 1 := huBound z hzr
  have hCnonneg : 0 ≤ C := le_trans (norm_nonneg _) hCz
  have hmul : ‖divisorComplementCanonicalProduct m f z₀ z * u z‖ ≤ C * (‖u z₀‖ + 1) := by
    calc
      ‖divisorComplementCanonicalProduct m f z₀ z * u z‖
          = ‖divisorComplementCanonicalProduct m f z₀ z‖ * ‖u z‖ := by simp
      _ ≤ C * (‖u z₀‖ + 1) := by
            exact mul_le_mul hCz huZ (norm_nonneg _) hCnonneg
  simpa [Function.comp, hq] using hmul
theorem divisorComplementCanonicalProduct_ne_zero_at
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    divisorComplementCanonicalProduct m f z₀ z₀ ≠ 0 := by
  let Φ : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ :=
    fun p => if divisorZeroIndex₀_val p = z₀ then (1 : ℂ)
      else weierstrassFactor m (z₀ / divisorZeroIndex₀_val p)
  let a : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℂ := fun p => Φ p - 1
  have hΦ_ne : ∀ p, Φ p ≠ 0 := by
    intro p
    by_cases hp : divisorZeroIndex₀_val p = z₀
    · simp [Φ, hp]
    · have hval : divisorZeroIndex₀_val p ≠ z₀ := hp
      have hz : z₀ / divisorZeroIndex₀_val p ≠ (1 : ℂ) := by
        intro h
        by_cases hp0 : divisorZeroIndex₀_val p = 0
        · have : z₀ / divisorZeroIndex₀_val p = (0 : ℂ) := by simp [hp0]
          have h01 := h
          rw [this] at h01
          exact (show False from (by simpa using (show (0 : ℂ) ≠ (1 : ℂ) from by simp) h01))
        · have : z₀ = divisorZeroIndex₀_val p := (div_eq_one_iff_eq hp0).1 h
          exact hval this.symm
      have hE : weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) ≠ 0 := by
        intro h0
        have : z₀ / divisorZeroIndex₀_val p = (1 : ℂ) :=
          (weierstrassFactor_eq_zero_iff (m := m) (z := z₀ / divisorZeroIndex₀_val p)).1 h0
        exact hz this
      simp [Φ, hp, hE]
  have hz0_le : ‖z₀‖ ≤ max ‖z₀‖ 1 := le_max_left _ _
  set R : ℝ := max ‖z₀‖ 1
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  let u : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℝ :=
    fun p => (4 * R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))
  have hu : Summable u := h_sum.mul_left (4 * R ^ (m + 1))
  have h_big :
      ∀ᶠ p : divisorZeroIndex₀ f (Set.univ : Set ℂ) in Filter.cofinite,
        (2 * R : ℝ) < ‖divisorZeroIndex₀_val p‖ := by
    have hfin : ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) | ‖divisorZeroIndex₀_val p‖ ≤
        2 * R} : Set _).Finite := by
      have : Metric.closedBall (0 : ℂ) (2 * R) ⊆ (Set.univ : Set ℂ) := by simp
      exact divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ)) (B := 2 * R) this
    have := hfin.eventually_cofinite_notMem
    filter_upwards [this] with p hp
    have : ¬ ‖divisorZeroIndex₀_val p‖ ≤ 2 * R := by simpa using hp
    exact lt_of_not_ge this
  have hBound :
      ∀ᶠ p in Filter.cofinite, ‖a p‖ ≤ u p := by
    filter_upwards [h_big] with p hp
    have ha_pos : 0 < ‖divisorZeroIndex₀_val p‖ := lt_trans (by nlinarith [hRpos]) hp
    have hz_div : ‖z₀ / divisorZeroIndex₀_val p‖ ≤ (1 / 2 : ℝ) := by
      have h2R_pos : 0 < (2 * R : ℝ) := by nlinarith [hRpos]
      have hinv : ‖divisorZeroIndex₀_val p‖⁻¹ < (2 * R)⁻¹ := by
        simpa [one_div] using (one_div_lt_one_div_of_lt h2R_pos hp)
      have hmul_le : ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ ≤ R * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.2 (norm_nonneg _))
        exact hz0_le
      have hmul_lt : R * ‖divisorZeroIndex₀_val p‖⁻¹ < R * (2 * R)⁻¹ :=
        mul_lt_mul_of_pos_left hinv hRpos
      have hlt : ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ < R * (2 * R)⁻¹ :=
        lt_of_le_of_lt hmul_le hmul_lt
      have hRhalf : R * (2 * R)⁻¹ = (1 / 2 : ℝ) := by
        have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
        have : R * (2 * R)⁻¹ = R / (2 * R) := by simp [div_eq_mul_inv]
        rw [this]
        field_simp [hRne]
      have hnorm : ‖z₀ / divisorZeroIndex₀_val p‖ = ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        simp [div_eq_mul_inv]
      have hzlt : ‖z₀ / divisorZeroIndex₀_val p‖ < (1 / 2 : ℝ) := by
        calc
          ‖z₀ / divisorZeroIndex₀_val p‖ = ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := hnorm
          _ < R * (2 * R)⁻¹ := hlt
          _ = (1 / 2 : ℝ) := hRhalf
      exact le_of_lt hzlt
    have hE :
        ‖weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) - 1‖ ≤
          4 * ‖z₀ / divisorZeroIndex₀_val p‖ ^ (m + 1) :=
      weierstrassFactor_sub_one_pow_bound (m := m) (z := z₀ / divisorZeroIndex₀_val p) hz_div
    have hz_pow :
        ‖z₀ / divisorZeroIndex₀_val p‖ ^ (m + 1) ≤
          (R ^ (m + 1)) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
      have : ‖z₀ / divisorZeroIndex₀_val p‖ = ‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹ := by
        simp [div_eq_mul_inv]
      rw [this]
      have : (‖z₀‖ * ‖divisorZeroIndex₀_val p‖⁻¹) ^ (m + 1) =
          ‖z₀‖ ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)) := by
        simp [mul_pow]
      rw [this]
      have hzle_pow : ‖z₀‖ ^ (m + 1) ≤ R ^ (m + 1) :=
        pow_le_pow_left₀ (norm_nonneg z₀) hz0_le (m + 1)
      gcongr
    have hp_ne : divisorZeroIndex₀_val p ≠ z₀ := by
      intro h
      have : ‖divisorZeroIndex₀_val p‖ ≤ R := by
        simp [h, R]
      exact (not_lt_of_ge this) (lt_trans (by nlinarith [hRpos]) hp)
    have ha : ‖a p‖ = ‖weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) - 1‖ := by
      simp [a, Φ, hp_ne, sub_eq_add_neg]
    calc
      ‖a p‖ = ‖weierstrassFactor m (z₀ / divisorZeroIndex₀_val p) - 1‖ := ha
      _ ≤ 4 * ‖z₀ / divisorZeroIndex₀_val p‖ ^ (m + 1) := by
            simpa [sub_eq_add_neg, add_comm] using hE
      _ ≤ 4 * (R ^ (m + 1) * (‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) := by
            gcongr
      _ = u p := by
            simp [u, mul_assoc, mul_comm]
  have hsum_norm : Summable (fun p => ‖a p‖) := by
    refine (Summable.of_norm_bounded_eventually (E := ℝ) (f := fun p => ‖a p‖) (g := u) hu ?_)
    filter_upwards [hBound] with p hp
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (a p))] using hp
  have htprod_ne :
      (∏' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), (1 + a p)) ≠ 0 :=
    tprod_one_add_ne_zero_of_summable (R := ℂ) (f := a) (hf := fun p => by
      simpa [a, Φ, add_sub_cancel] using hΦ_ne p) hsum_norm
  have : (∏' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), (1 + a p)) =
      divisorComplementCanonicalProduct m f z₀ z₀ := by
    simp [a, Φ, divisorComplementCanonicalProduct, divisorComplementFactor_def]
  exact by
    intro h0
    exact htprod_ne (by simpa [this] using h0)
end Complex.Hadamard
end
section
open Filter Function Complex Finset Topology
open scoped Topology BigOperators
open Set
namespace Complex.Hadamard
theorem differentiableOn_divisorPartialProduct_div_pow_sub
    (m : ℕ) (f : ℂ → ℂ) (z₀ : ℂ) (k : ℕ)
    (s : Finset (divisorZeroIndex₀ f (Set.univ : Set ℂ))) :
    DifferentiableOn ℂ (fun z : ℂ => (divisorPartialProduct m f s z) / (z - z₀) ^ k)
      ((Set.univ : Set ℂ) \ {z₀}) := by
  have hdiff_prod : DifferentiableOn ℂ (divisorPartialProduct m f s) (Set.univ : Set ℂ) := by
    exact (differentiable_divisorPartialProduct m f s).differentiableOn
  have hdiff_den : DifferentiableOn ℂ (fun z : ℂ => (z - z₀) ^ k) ((Set.univ : Set ℂ) \ {z₀}) := by
    have : Differentiable ℂ (fun z : ℂ => (z - z₀) ^ k) := by
      fun_prop
    exact this.differentiableOn
  by_cases hk : k = 0
  · subst hk
    simpa [pow_zero] using! (hdiff_prod.mono (by intro z hz; exact hz.1))
  · have hne : ∀ z ∈ ((Set.univ : Set ℂ) \ {z₀}), (fun z : ℂ => (z - z₀) ^ k) z ≠ 0 := by
      intro z hz
      have hz' : z ≠ z₀ := by
        simpa [Set.mem_sdiff, Set.mem_singleton_iff] using hz.2
      exact pow_ne_zero _ (sub_ne_zero.mpr hz')
    have hdiff_inv :
        DifferentiableOn ℂ (fun z : ℂ => ((z - z₀) ^ k)⁻¹) ((Set.univ : Set ℂ) \ {z₀}) :=
      hdiff_den.inv hne
    simpa [div_eq_mul_inv] using! (hdiff_prod.mono (by intro z hz; exact hz.1)).mul hdiff_inv
theorem differentiableOn_divisorCanonicalProduct_div_pow_sub
    (m : ℕ) (f : ℂ → ℂ) (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) (k : ℕ) : DifferentiableOn ℂ
      (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) / (z - z₀) ^ k)
      ((Set.univ : Set ℂ) \ {z₀}) := by
  have hopen : IsOpen ((Set.univ : Set ℂ) \ {z₀}) := by
    have hset : ((Set.univ : Set ℂ) \ {z₀}) = ({z₀} : Set ℂ)ᶜ := by
      ext z; simp
    simp [hset]
  have hconv :=
    tendstoLocallyUniformlyOn_divisorPartialProduct_div_pow_sub
      (m := m) (f := f) h_sum (z₀ := z₀) (k := k)
  refine hconv.differentiableOn ?_ hopen
  refine Filter.Eventually.of_forall ?_
  intro s
  exact differentiableOn_divisorPartialProduct_div_pow_sub (m := m) (f := f) (z₀ := z₀) (k := k) s
theorem differentiableOn_update_limUnder_divisorCanonicalProduct_div_pow
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) : ∃ r > 0, DifferentiableOn ℂ (Function.update
          (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
            (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) z₀
          (limUnder (𝓝[≠] z₀) (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
                (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)))
        (Metric.ball z₀ r) := by
  rcases bddAbove_norm_divisorCanonicalProduct_div_pow_puncturedBall (m := m) (f := f)
      (h_sum := h_sum) (z₀ := z₀) with ⟨r, hrpos, hbdd⟩
  refine ⟨r, hrpos, ?_⟩
  have hnhds : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hrpos
  have hdiff : DifferentiableOn ℂ (fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
      ((Metric.ball z₀ r) \ {z₀}) := by
    have hglob :=
      differentiableOn_divisorCanonicalProduct_div_pow_sub
        (m := m) (f := f) h_sum (z₀ := z₀)
        (k := (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
    refine hglob.mono ?_
    intro z hz
    exact ⟨by simp, hz.2⟩
  have hb : BddAbove (norm ∘ (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
      (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) ''
    ((Metric.ball z₀ r) \ {z₀})) := hbdd
  simpa using
    (Complex.differentiableOn_update_limUnder_of_bddAbove (f := fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
      (s := Metric.ball z₀ r) (c := z₀) hnhds hdiff hb)
theorem analyticAt_update_limUnder_divisorCanonicalProduct_div_pow
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) : AnalyticAt ℂ (Function.update (fun z : ℂ =>
          (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
        (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) z₀
        (limUnder (𝓝[≠] z₀) (fun z : ℂ => (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)))
      z₀ := by
  rcases
      differentiableOn_update_limUnder_divisorCanonicalProduct_div_pow
        (m := m) (f := f) h_sum (z₀ := z₀) with ⟨r, hrpos, hdiff⟩
  let g : ℂ → ℂ :=
    Function.update
      (fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
      z₀
      (limUnder (𝓝[≠] z₀) fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
  have hcont : ContinuousAt g z₀ :=
    (hdiff.differentiableAt (Metric.ball_mem_nhds z₀ hrpos)).continuousAt
  have hd :
      ∀ᶠ z in 𝓝[≠] z₀, DifferentiableAt ℂ g z := by
    have hballWithin : Metric.ball z₀ r ∈ 𝓝[≠] z₀ := by
      refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ?_
      refine ⟨Metric.ball z₀ r, Metric.ball_mem_nhds z₀ hrpos, ?_⟩
      intro z hz
      exact hz.1
    filter_upwards [hballWithin] with z hz
    exact (hdiff z hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  simpa [g] using Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hcont
theorem exists_analyticAt_divisorCanonicalProduct_quotient
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    ∃ q : ℂ → ℂ,
      AnalyticAt ℂ q z₀ ∧
        q z₀ =
          limUnder (𝓝[≠] z₀) (fun z : ℂ =>
            (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card) ∧
        ∀ z : ℂ, z ≠ z₀ →
          q z =
            (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
              (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
  let q : ℂ → ℂ :=
    Function.update
      (fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
      z₀
      (limUnder (𝓝[≠] z₀) fun z : ℂ =>
        (divisorCanonicalProduct m f (Set.univ : Set ℂ) z) /
          (z - z₀) ^ (divisorZeroIndex₀_fiberFinset (f := f) z₀).card)
  refine ⟨q, ?_, ?_, ?_⟩
  · simpa [q] using
      analyticAt_update_limUnder_divisorCanonicalProduct_div_pow
        (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀)
  · simp [q]
  · intro z hz
    simp [q, Function.update_of_ne hz]
theorem analyticOrderNatAt_divisorCanonicalProduct_eq_fiber_card
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z₀ =
      (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
  set k : ℕ := (divisorZeroIndex₀_fiberFinset (f := f) z₀).card
  let F : ℂ → ℂ := divisorCanonicalProduct m f (Set.univ : Set ℂ)
  let q0 : ℂ → ℂ := fun z => F z / (z - z₀) ^ k
  rcases exists_analyticAt_divisorCanonicalProduct_quotient
      (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀) with
    ⟨q, hqA, hq_self, hq_ne⟩
  have hdiff_univ : DifferentiableOn ℂ F (Set.univ : Set ℂ) :=
    differentiableOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  have han : AnalyticAt ℂ F z₀ := by
    refine (Complex.analyticAt_iff_eventually_differentiableAt).2 ?_
    refine Filter.Eventually.of_forall ?_
    intro z
    have : DifferentiableWithinAt ℂ F (Set.univ : Set ℂ) z := hdiff_univ z (by simp)
    exact this.differentiableAt (by simp)
  rcases
      exists_ball_eq_divisorCanonicalProduct_div_pow_eq (m := m) (f := f) (h_sum := h_sum)
      (z₀ := z₀)
    with ⟨ε, hε, u, huA, hu0, hEq⟩
  let g : ℂ → ℂ := fun z => (divisorComplementCanonicalProduct m f z₀ z) * u z
  have hcompDiff : DifferentiableOn ℂ (divisorComplementCanonicalProduct m f z₀)
      (Set.univ : Set ℂ) :=
    differentiableOn_divisorComplementCanonicalProduct_univ (m := m) (f := f) (z₀ := z₀) h_sum
  have hcompCont : ContinuousAt (divisorComplementCanonicalProduct m f z₀) z₀ :=
    (hcompDiff z₀ (by simp)).differentiableAt (by simp) |>.continuousAt
  have hgCont : ContinuousAt g z₀ := (hcompCont.mul huA.continuousAt)
  have hg0 : g z₀ ≠ 0 := by
    have hcomp0 : divisorComplementCanonicalProduct m f z₀ z₀ ≠ 0 :=
      divisorComplementCanonicalProduct_ne_zero_at (m := m) (f := f) (z₀ := z₀) h_sum
    exact mul_ne_zero hcomp0 hu0
  have hne_mem : ∀ᶠ z in 𝓝[≠] z₀, z ∈ (({z₀} : Set ℂ)ᶜ) :=
    Filter.eventually_of_mem
      (self_mem_nhdsWithin : (({z₀} : Set ℂ)ᶜ) ∈ 𝓝[≠] z₀) (fun _ hz => hz)
  have hne : ∀ᶠ z in 𝓝[≠] z₀, z ≠ z₀ := by
    filter_upwards [hne_mem] with z hz
    simpa [Set.mem_compl_singleton_iff] using hz
  have ht_q0 : Tendsto q0 (𝓝[≠] z₀) (𝓝 (g z₀)) := by
    have hball : ∀ᶠ z in 𝓝[≠] z₀, z ∈ Metric.ball z₀ ε :=
      Filter.eventually_of_mem
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z₀ hε)) (fun _ hz => hz)
    have heq : q0 =ᶠ[𝓝[≠] z₀] g := by
      filter_upwards [hball, hne] with z hz hzne
      have hq := hEq z hz hzne
      simpa [q0, F, k, g, smul_eq_mul] using hq
    exact (hgCont.continuousWithinAt.tendsto.congr' heq.symm)
  have hlim : limUnder (𝓝[≠] z₀) q0 = g z₀ := ht_q0.limUnder_eq
  have hq0 : q z₀ ≠ 0 := by
    have hq_self' : q z₀ = limUnder (𝓝[≠] z₀) q0 := by
      simpa [q0, F, k] using hq_self
    have : q z₀ = g z₀ := hq_self'.trans hlim
    exact this.symm ▸ hg0
  have heq_punct : (fun z : ℂ => F z) =ᶠ[𝓝[≠] z₀] fun z : ℂ => (z - z₀) ^ k • q z := by
    filter_upwards [hne] with z hz
    have hzpow : (z - z₀) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz)
    have hq : q z = q0 z := by simpa [q0, F, k] using hq_ne z hz
    have hmul : (z - z₀) ^ k * q0 z = F z := by
      calc
        (z - z₀) ^ k * q0 z
            = (((z - z₀) ^ k) * F z) / ((z - z₀) ^ k) := by
                simp [q0, div_eq_mul_inv, mul_assoc]
        _ = F z := by
              simpa [mul_assoc] using (mul_div_cancel_left₀ (F z) hzpow)
    have : F z = (z - z₀) ^ k * q z := by
      calc
        F z = (z - z₀) ^ k * q0 z := hmul.symm
        _ = (z - z₀) ^ k * q z := by simp [hq]
    simpa [smul_eq_mul] using this
  have hcontF : ContinuousAt F z₀ :=
    (hdiff_univ z₀ (by simp)).differentiableAt (by simp) |>.continuousAt
  have hcontq : ContinuousAt q z₀ := hqA.continuousAt
  have h_at_z0 : F z₀ = (z₀ - z₀) ^ k • q z₀ := by
    have ht1 : Tendsto F (𝓝[≠] z₀) (𝓝 (F z₀)) := hcontF.continuousWithinAt.tendsto
    have hpow :
        Tendsto (fun z : ℂ => (z - z₀) ^ k) (𝓝[≠] z₀) (𝓝 ((z₀ - z₀) ^ k)) :=
      ((continuousAt_id.sub continuousAt_const).pow k).continuousWithinAt.tendsto
    have ht2 :
        Tendsto (fun z : ℂ => (z - z₀) ^ k • q z) (𝓝[≠] z₀)
          (𝓝 ((z₀ - z₀) ^ k • q z₀)) :=
      hpow.mul (hcontq.continuousWithinAt.tendsto)
    have ht2' : Tendsto F (𝓝[≠] z₀) (𝓝 ((z₀ - z₀) ^ k • q z₀)) :=
      ht2.congr' heq_punct.symm
    exact tendsto_nhds_unique ht1 ht2'
  have hfac : ∀ᶠ z in 𝓝 z₀, F z = (z - z₀) ^ k • q z := by
    have hball1 : Metric.ball z₀ 1 ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ (by norm_num)
    have hball1' : ∀ᶠ z in 𝓝 z₀, z ∈ Metric.ball z₀ 1 :=
      Filter.eventually_of_mem hball1 (fun _ hz => hz)
    filter_upwards [hball1'] with z _hz
    by_cases hz0 : z = z₀
    · subst hz0
      simpa using h_at_z0
    · have hzpow : (z - z₀) ^ k ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hz0)
      have hq : q z = q0 z := by simpa [q0, F, k] using hq_ne z hz0
      have hmul : (z - z₀) ^ k * q0 z = F z := by
        calc
          (z - z₀) ^ k * q0 z
              = (((z - z₀) ^ k) * F z) / ((z - z₀) ^ k) := by
                  simp [q0, div_eq_mul_inv, mul_assoc]
          _ = F z := by
                simpa [mul_assoc] using (mul_div_cancel_left₀ (F z) hzpow)
      have : F z = (z - z₀) ^ k * q z := by
        calc
          F z = (z - z₀) ^ k * q0 z := hmul.symm
          _ = (z - z₀) ^ k * q z := by simp [hq]
      simpa [smul_eq_mul] using this
  have hk' : analyticOrderAt F z₀ = k :=
    (han.analyticOrderAt_eq_natCast (n := k)).2 ⟨q, hqA, hq0, hfac⟩
  have hkNat : analyticOrderNatAt F z₀ = k := by
    simp [analyticOrderNatAt, hk']
  simpa [F, k] using hkNat
theorem analyticOrderNatAt_divisorCanonicalProduct_eq_analyticOrderNatAt
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z₀ =
      analyticOrderNatAt f z₀ := by
  have hcp :
      analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z₀ =
        (divisorZeroIndex₀_fiberFinset (f := f) z₀).card :=
    analyticOrderNatAt_divisorCanonicalProduct_eq_fiber_card (m := m) (f := f) (h_sum := h_sum)
      (z₀ := z₀)
  have hfib :
      (divisorZeroIndex₀_fiberFinset (f := f) z₀).card = analyticOrderNatAt f z₀ :=
    divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt (hf := hf) (z₀ := z₀) hz₀
  simpa [hfib] using hcp
end Complex.Hadamard
end
section
namespace Complex.Hadamard
open scoped Topology
open Set
lemma analyticOrderAt_ne_top_of_exists_ne_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0) :
    ∀ z : ℂ, analyticOrderAt f z ≠ ⊤ := by
  rcases hnot with ⟨z1, hz1⟩
  have hf_an : AnalyticOnNhd ℂ f (Set.univ : Set ℂ) := by
    intro z hz
    exact (Differentiable.analyticAt (f := f) hf z)
  have hz1_not_top : analyticOrderAt f z1 ≠ ⊤ := by
    have : analyticOrderAt f z1 = 0 :=
      (hf.analyticAt z1).analyticOrderAt_eq_zero.2 hz1
    simp [this]
  intro z
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (hf := hf_an)
    (U := (Set.univ : Set ℂ)) (x := z1) (y := z) (by simpa using isPreconnected_univ)
    (by simp) (by simp) hz1_not_top
theorem analyticOrderAt_divisorCanonicalProduct_eq_fiber_card
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    (z₀ : ℂ) :
    analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z₀ =
      ((divisorZeroIndex₀_fiberFinset (f := f) z₀).card : ℕ∞) := by
  let F : ℂ → ℂ := divisorCanonicalProduct m f (Set.univ : Set ℂ)
  have hNat :
      analyticOrderNatAt F z₀ = (divisorZeroIndex₀_fiberFinset (f := f) z₀).card := by
    simpa [F] using
      (analyticOrderNatAt_divisorCanonicalProduct_eq_fiber_card
        (m := m) (f := f) (h_sum := h_sum) (z₀ := z₀))
  have hdiffOn : DifferentiableOn ℂ F (Set.univ : Set ℂ) := by
    simpa [F] using differentiableOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  have hdiff : Differentiable ℂ F := by
    intro z
    exact (hdiffOn z (by simp)).differentiableAt (by simp)
  have hnotTop : analyticOrderAt F z₀ ≠ ⊤ :=
    analyticOrderAt_ne_top_of_exists_ne_zero (hf := hdiff)
      ⟨0, by simp [F, divisorCanonicalProduct_zero]⟩ z₀
  have hcast : (analyticOrderNatAt F z₀ : ℕ∞) = analyticOrderAt F z₀ :=
    Nat.cast_analyticOrderNatAt (f := F) (z₀ := z₀) hnotTop
  have hNatCast :
      (analyticOrderNatAt F z₀ : ℕ∞) =
        ((divisorZeroIndex₀_fiberFinset (f := f) z₀).card : ℕ∞) := by
    simp [hNat]
  simpa [F, hcast] using hNatCast
theorem divisorCanonicalProduct_ne_zero_of_forall_ne
    (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1)))
    {z : ℂ} (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p) :
    divisorCanonicalProduct m f (Set.univ : Set ℂ) z ≠ 0 := by
  let F : ℂ → ℂ := divisorCanonicalProduct m f (Set.univ : Set ℂ)
  have hfiber_empty : divisorZeroIndex₀_fiberFinset (f := f) z = ∅ := by
    ext p
    constructor
    · intro hp
      exact False.elim (hz p ((mem_divisorZeroIndex₀_fiberFinset (f := f) (z₀ := z) p).1 hp).symm)
    · intro hp
      simp at hp
  have horder :
      analyticOrderAt F z = (0 : ℕ∞) := by
    have h :=
      analyticOrderAt_divisorCanonicalProduct_eq_fiber_card
        (m := m) (f := f) (h_sum := h_sum) (z₀ := z)
    simpa [F, hfiber_empty] using h
  have han : AnalyticAt ℂ F z := by
    refine (Complex.analyticAt_iff_eventually_differentiableAt).2 ?_
    refine Filter.Eventually.of_forall ?_
    intro w
    exact (((differentiableOn_divisorCanonicalProduct_univ m f h_sum) w
      (by simp)).differentiableAt (by simp))
  exact (han.analyticOrderAt_eq_zero).1 horder
theorem logDeriv_divisorCanonicalProduct_one_eq_tsum_of_forall_ne
    {f : ℂ → ℂ} {z : ℂ}
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), z ≠ divisorZeroIndex₀_val p) :
    logDeriv (divisorCanonicalProduct 1 f (Set.univ : Set ℂ)) z =
      ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
        (1 / (z - divisorZeroIndex₀_val p) + 1 / divisorZeroIndex₀_val p) :=
  logDeriv_divisorCanonicalProduct_one_eq_tsum h_sum hz
    (divisorCanonicalProduct_ne_zero_of_forall_ne 1 f h_sum hz)
end Hadamard
end Complex
end
section
namespace Complex.Hadamard
open Filter Topology Set Complex
open scoped BigOperators Topology
noncomputable def hadamardDenom (m : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  z ^ (analyticOrderNatAt f 0) * divisorCanonicalProduct m f (Set.univ : Set ℂ) z
theorem differentiable_divisorCanonicalProduct_univ (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    Differentiable ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) := by
  intro z
  have hdiffOn :
      DifferentiableOn ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) (Set.univ : Set ℂ) :=
    differentiableOn_divisorCanonicalProduct_univ (m := m) (f := f) h_sum
  exact (hdiffOn z (by simp)).differentiableAt (by simp)
theorem analyticAt_divisorCanonicalProduct_univ (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) (z : ℂ) :
    AnalyticAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z :=
  (differentiable_divisorCanonicalProduct_univ m f h_sum).analyticAt z
theorem differentiable_hadamardDenom (m : ℕ) (f : ℂ → ℂ)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    Differentiable ℂ (hadamardDenom m f) := by
  have hcprod : Differentiable ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) := by
    exact differentiable_divisorCanonicalProduct_univ m f h_sum
  simpa [hadamardDenom] using! (differentiable_id.pow (analyticOrderNatAt f 0)).mul hcprod
theorem hadamardDenom_ne_zero_at {m : ℕ} {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hnot : ∃ z : ℂ, f z ≠ 0) (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) {z : ℂ} (hz : f z ≠ 0) : hadamardDenom m f z ≠ 0 := by
  have hf_not_top : ∀ w : ℂ, analyticOrderAt f w ≠ ⊤ :=
    analyticOrderAt_ne_top_of_exists_ne_zero (hf := hf) hnot
  have han_f : AnalyticAt ℂ f z := hf.analyticAt z
  have horder_f : analyticOrderNatAt f z = 0 := by
    have : analyticOrderAt f z = 0 := (han_f.analyticOrderAt_eq_zero).2 hz
    have hcast : (analyticOrderNatAt f z : ℕ∞) = analyticOrderAt f z :=
      Nat.cast_analyticOrderNatAt (f := f) (z₀ := z) (hf_not_top z)
    have : (analyticOrderNatAt f z : ℕ∞) = 0 := by simp [hcast, this]
    exact_mod_cast this
  have han_cprod : AnalyticAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z := by
    exact analyticAt_divisorCanonicalProduct_univ m f h_sum z
  by_cases hz0 : z = 0
  · subst hz0
    have hord0 : analyticOrderNatAt f 0 = 0 := by simpa using horder_f
    simp [hadamardDenom, hord0, divisorCanonicalProduct_zero]
  · have hp : z ^ (analyticOrderNatAt f 0) ≠ 0 := pow_ne_zero _ hz0
    have hcprod_order :
        analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z = 0 := by
      simpa [horder_f] using
        (analyticOrderNatAt_divisorCanonicalProduct_eq_analyticOrderNatAt (m := m) (hf := hf)
          (h_sum := h_sum) (z₀ := z) hz0)
    have hcprod_ne : divisorCanonicalProduct m f (Set.univ : Set ℂ) z ≠ 0 := by
      have hcprod_entire :
          Differentiable ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) := by
        exact differentiable_divisorCanonicalProduct_univ m f h_sum
      have hcprod_not_top :
          analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z ≠ ⊤ :=
        analyticOrderAt_ne_top_of_exists_ne_zero (hf := hcprod_entire)
          ⟨0, by simp [divisorCanonicalProduct_zero]⟩ z
      have hcprod_cast :
          (analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z : ℕ∞) =
            analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z :=
        Nat.cast_analyticOrderNatAt
          (f := divisorCanonicalProduct m f (Set.univ : Set ℂ)) (z₀ := z) hcprod_not_top
      have : analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z = 0 := by
        have :
            (analyticOrderNatAt
              (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z : ℕ∞) = 0 := by
          exact_mod_cast hcprod_order
        simp [hcprod_cast] at this
        simpa using this
      exact (han_cprod.analyticOrderAt_eq_zero).1 this
    exact mul_ne_zero hp hcprod_ne
lemma analyticOrderNatAt_divisorCanonicalProduct_zero
    (m : ℕ) (f : ℂ → ℂ) (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 = 0 := by
  have hcprod_entire :
      Differentiable ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) := by
    exact differentiable_divisorCanonicalProduct_univ m f h_sum
  have hcprod_not_top :
      analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 ≠ ⊤ :=
    analyticOrderAt_ne_top_of_exists_ne_zero (hf := hcprod_entire)
      ⟨0, by simp [divisorCanonicalProduct_zero]⟩ 0
  have hcprodA : AnalyticAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 :=
    hcprod_entire.analyticAt 0
  have hcprod0 : divisorCanonicalProduct m f (Set.univ : Set ℂ) 0 ≠ 0 := by
    simp [divisorCanonicalProduct_zero]
  have : analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 = 0 :=
    (hcprodA.analyticOrderAt_eq_zero).2 hcprod0
  have hcast :
      (analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 : ℕ∞) =
        analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 :=
    Nat.cast_analyticOrderNatAt
      (f := divisorCanonicalProduct m f (Set.univ : Set ℂ)) (z₀ := (0 : ℂ)) hcprod_not_top
  have :
      (analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 : ℕ∞) =
        0 := by
    simp [hcast, this]
  exact_mod_cast this
theorem analyticOrderNatAt_hadamardDenom_eq
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) (z : ℂ) :
    analyticOrderNatAt (hadamardDenom m f) z = analyticOrderNatAt f z := by
  by_cases hz0 : z = 0
  · subst hz0
    have hpowA : AnalyticAt ℂ (fun z : ℂ => z ^ analyticOrderNatAt f 0) 0 := by
      simpa using! (analyticAt_id.pow (analyticOrderNatAt f 0))
    have hpow_not_top :
        analyticOrderAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) 0 ≠ ⊤ :=
      analyticOrderAt_ne_top_of_exists_ne_zero
        (hf := (differentiable_id.pow (analyticOrderNatAt f 0)))
        ⟨1, by simp⟩ 0
    have hcprodA : AnalyticAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 := by
      exact analyticAt_divisorCanonicalProduct_univ m f h_sum 0
    have hcprod0 :
        analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 = 0 :=
      analyticOrderNatAt_divisorCanonicalProduct_zero (m := m) (f := f) h_sum
    have hid0 : analyticOrderNatAt (fun z : ℂ => z) 0 = 1 := by
      have hid_entire : Differentiable ℂ (fun z : ℂ => z) := differentiable_id
      have hdiv :
          (MeromorphicOn.divisor (fun z : ℂ => z) (Set.univ : Set ℂ)) 0 =
            (analyticOrderNatAt (fun z : ℂ => z) 0 : ℤ) := by
        simpa using
          (divisor_univ_eq_analyticOrderNatAt_int
            (f := fun z : ℂ => z) hid_entire 0)
      have hdiv1 : (MeromorphicOn.divisor (fun z : ℂ => z) (Set.univ : Set ℂ)) 0 = 1 := by
        simpa using
          (MeromorphicOn.divisor_sub_const_self (z₀ := (0 : ℂ))
            (U := (Set.univ : Set ℂ)) (by simp))
      have : (analyticOrderNatAt (fun z : ℂ => z) 0 : ℤ) = 1 := by
        simpa [hdiv] using hdiv1
      exact_mod_cast this
    have hpow0 :
        analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) 0 =
          analyticOrderNatAt f 0 := by
      have hidA : AnalyticAt ℂ (fun z : ℂ => z) 0 := by
        simpa [id] using! (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) 0)
      simpa [hid0] using! (analyticOrderNatAt_pow (hf := hidA) (n := analyticOrderNatAt f 0))
    have hmul :
        analyticOrderNatAt (hadamardDenom m f) 0 =
          analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) 0 +
            analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 := by
      have hcprod_not_top' :
          analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) 0 ≠ ⊤ :=
        analyticOrderAt_ne_top_of_exists_ne_zero
          (hf := differentiable_divisorCanonicalProduct_univ m f h_sum)
          ⟨0, by simp [divisorCanonicalProduct_zero]⟩ 0
      simpa [hadamardDenom] using!
        analyticOrderNatAt_mul (hf := hpowA) (hg := hcprodA)
          (hf' := hpow_not_top) (hg' := hcprod_not_top')
    simp [hmul, hpow0, hcprod0]
  · have hpowA : AnalyticAt ℂ (fun z : ℂ => z ^ analyticOrderNatAt f 0) z := by
      simpa using! (analyticAt_id.pow (analyticOrderNatAt f 0))
    have hpow_not_top :
        analyticOrderAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z ≠ ⊤ :=
      analyticOrderAt_ne_top_of_exists_ne_zero
        (hf := (differentiable_id.pow (analyticOrderNatAt f 0)))
        ⟨1, by simp⟩ z
    have hpow0 : analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z = 0 := by
      have hz' : (fun z : ℂ => z ^ analyticOrderNatAt f 0) z ≠ 0 := by
        simp [hz0]
      have : analyticOrderAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z = 0 :=
        ((hpowA).analyticOrderAt_eq_zero).2 hz'
      have hcast : (analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z : ℕ∞) =
          analyticOrderAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z :=
        Nat.cast_analyticOrderNatAt
          (f := fun z : ℂ => z ^ analyticOrderNatAt f 0) (z₀ := z) hpow_not_top
      have : (analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z : ℕ∞) = 0 := by
        simp [hcast, this]
      exact_mod_cast this
    have hcprod_eq :
        analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z =
          analyticOrderNatAt f z :=
      analyticOrderNatAt_divisorCanonicalProduct_eq_analyticOrderNatAt
        (m := m) (hf := hf) (h_sum := h_sum) (z₀ := z) hz0
    have hcprodA : AnalyticAt ℂ (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z := by
      exact analyticAt_divisorCanonicalProduct_univ m f h_sum z
    have hcprod_not_top :
        analyticOrderAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z ≠ ⊤ :=
      analyticOrderAt_ne_top_of_exists_ne_zero
        (hf := differentiable_divisorCanonicalProduct_univ m f h_sum)
        ⟨0, by simp [divisorCanonicalProduct_zero]⟩ z
    have hmul :
        analyticOrderNatAt (hadamardDenom m f) z =
          analyticOrderNatAt (fun z : ℂ => z ^ analyticOrderNatAt f 0) z +
            analyticOrderNatAt (divisorCanonicalProduct m f (Set.univ : Set ℂ)) z := by
      simpa [hadamardDenom] using!
        analyticOrderNatAt_mul (hf := hpowA) (hg := hcprodA)
          (hf' := hpow_not_top) (hg' := hcprod_not_top)
    simp [hmul, hpow0, hcprod_eq]
theorem divisor_hadamardDenom_eq
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    MeromorphicOn.divisor (hadamardDenom m f) (Set.univ : Set ℂ) =
      MeromorphicOn.divisor f (Set.univ : Set ℂ) := by
  ext z
  have hden_entire : Differentiable ℂ (hadamardDenom m f) :=
    differentiable_hadamardDenom (m := m) f h_sum
  have hf_entire : Differentiable ℂ f := hf
  have hden :
      (MeromorphicOn.divisor (hadamardDenom m f) (Set.univ : Set ℂ)) z =
        (analyticOrderNatAt (hadamardDenom m f) z : ℤ) := by
    simpa using (divisor_univ_eq_analyticOrderNatAt_int (f := hadamardDenom m f) hden_entire z)
  have hfz :
      (MeromorphicOn.divisor f (Set.univ : Set ℂ)) z =
        (analyticOrderNatAt f z : ℤ) := by
    simpa using (divisor_univ_eq_analyticOrderNatAt_int (f := f) hf_entire z)
  simp [hden, hfz, analyticOrderNatAt_hadamardDenom_eq (m := m) (hf := hf) (h_sum := h_sum) z]
theorem divisor_hadamardQuotient_eq_zero
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    MeromorphicOn.divisor (fun z : ℂ => f z / hadamardDenom m f z) (Set.univ : Set ℂ) = 0 := by
  have hf_mero : MeromorphicOn f (Set.univ : Set ℂ) := by
    intro z hz
    exact (hf.analyticAt z).meromorphicAt
  have hden_entire : Differentiable ℂ (hadamardDenom m f) :=
    differentiable_hadamardDenom (m := m) f h_sum
  have hden_mero : MeromorphicOn (hadamardDenom m f) (Set.univ : Set ℂ) := by
    intro z hz
    exact (hden_entire.analyticAt z).meromorphicAt
  rcases hnot with ⟨z1, hz1⟩
  have hden1 : hadamardDenom m f z1 ≠ 0 :=
    hadamardDenom_ne_zero_at (m := m) (f := f) hf ⟨z1, hz1⟩ h_sum hz1
  have hf_order_ne_top : ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt f z ≠ ⊤ := by
    intro z hzU
    have hz1_ne_top : meromorphicOrderAt f z1 ≠ ⊤ := by
      have hfAt : MeromorphicAt f z1 := hf_mero z1 (by simp)
      have hcont : ContinuousAt f z1 := (hf.differentiableAt).continuousAt
      have hne_nhds : ∀ᶠ w in 𝓝 z1, f w ≠ 0 :=
        (hcont.ne_iff_eventually_ne continuousAt_const).1 hz1
      have hne_nhdsNE : ∀ᶠ w in 𝓝[≠] z1, f w ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds hne_nhds
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf := hfAt)).2 hne_nhdsNE
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf := hf_mero)
      (x := z1) (hU := isPreconnected_univ) (h₁x := by simp) (hy := by simp) hz1_ne_top
  have hden_order_ne_top :
      ∀ z ∈ (Set.univ : Set ℂ), meromorphicOrderAt (hadamardDenom m f) z ≠ ⊤ := by
    intro z hzU
    have hz1_ne_top : meromorphicOrderAt (hadamardDenom m f) z1 ≠ ⊤ := by
      have hdenAt : MeromorphicAt (hadamardDenom m f) z1 := hden_mero z1 (by simp)
      have hcont : ContinuousAt (hadamardDenom m f) z1 :=
        (hden_entire.differentiableAt).continuousAt
      have hne_nhds : ∀ᶠ w in 𝓝 z1, hadamardDenom m f w ≠ 0 :=
        (hcont.ne_iff_eventually_ne continuousAt_const).1 hden1
      have hne_nhdsNE : ∀ᶠ w in 𝓝[≠] z1, hadamardDenom m f w ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds hne_nhds
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf := hdenAt)).2 hne_nhdsNE
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf := hden_mero)
      (x := z1) (hU := isPreconnected_univ) (h₁x := by simp) (hy := by simp) hz1_ne_top
  have hinv_order_ne_top :
      ∀ z ∈ (Set.univ : Set ℂ),
        meromorphicOrderAt (fun z : ℂ => (hadamardDenom m f z)⁻¹) z ≠ ⊤ := by
    intro z hzU
    have hinv_mero :
        MeromorphicOn (fun z : ℂ => (hadamardDenom m f z)⁻¹) (Set.univ : Set ℂ) :=
      hden_mero.inv
    have hz1_ne_top :
        meromorphicOrderAt (fun z : ℂ => (hadamardDenom m f z)⁻¹) z1 ≠ ⊤ := by
      have hinvAt : MeromorphicAt (fun z : ℂ => (hadamardDenom m f z)⁻¹) z1 :=
        hinv_mero z1 (by simp)
      have hcont_denom : ContinuousAt (hadamardDenom m f) z1 :=
        (hden_entire.differentiableAt).continuousAt
      have hcont : ContinuousAt (fun z : ℂ => (hadamardDenom m f z)⁻¹) z1 :=
        hcont_denom.inv₀ hden1
      have hinv1 : (fun z : ℂ => (hadamardDenom m f z)⁻¹) z1 ≠ 0 := by
        simpa using inv_ne_zero hden1
      have hne_nhds :
          ∀ᶠ w in 𝓝 z1, (fun z : ℂ => (hadamardDenom m f z)⁻¹) w ≠ 0 :=
        (hcont.ne_iff_eventually_ne continuousAt_const).1 hinv1
      have hne_nhdsNE :
          ∀ᶠ w in 𝓝[≠] z1, (fun z : ℂ => (hadamardDenom m f z)⁻¹) w ≠ 0 :=
        eventually_nhdsWithin_of_eventually_nhds hne_nhds
      exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf := hinvAt)).2 hne_nhdsNE
    exact MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected (hf := hinv_mero)
      (x := z1) (hU := isPreconnected_univ) (h₁x := by simp) (hy := by simp) hz1_ne_top
  have hdiv_denom : MeromorphicOn.divisor (hadamardDenom m f) (Set.univ : Set ℂ) =
      MeromorphicOn.divisor f (Set.univ : Set ℂ) :=
    divisor_hadamardDenom_eq (m := m) (hf := hf) (h_sum := h_sum)
  calc
    MeromorphicOn.divisor (fun z : ℂ => f z / hadamardDenom m f z) (Set.univ : Set ℂ)
        = MeromorphicOn.divisor
            (fun z : ℂ => f z * (hadamardDenom m f z)⁻¹) (Set.univ : Set ℂ) := by
            simp [div_eq_mul_inv]
    _ = MeromorphicOn.divisor f (Set.univ : Set ℂ) +
          MeromorphicOn.divisor (fun z : ℂ => (hadamardDenom m f z)⁻¹) (Set.univ : Set ℂ) := by
          simpa using (MeromorphicOn.divisor_fun_mul (U := (Set.univ : Set ℂ))
            (f₁ := f) (f₂ := fun z => (hadamardDenom m f z)⁻¹) hf_mero (hden_mero.inv)
            hf_order_ne_top hinv_order_ne_top)
    _ = MeromorphicOn.divisor f (Set.univ : Set ℂ) -
          MeromorphicOn.divisor (hadamardDenom m f) (Set.univ : Set ℂ) := by
          simp [sub_eq_add_neg]
    _ = 0 := by
          simp [hdiv_denom]
theorem exists_entire_nonzero_hadamardQuotient
    (m : ℕ) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (m + 1))) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H z ≠ 0) ∧ ∀ z : ℂ, f z =
      H z * z ^ (analyticOrderNatAt f 0) * divisorCanonicalProduct m f (Set.univ : Set ℂ) z := by
  let denom : ℂ → ℂ := hadamardDenom m f
  let q : ℂ → ℂ := fun z => f z / denom z
  have hden_entire : Differentiable ℂ denom :=
    differentiable_hadamardDenom (m := m) f h_sum
  have hq_mero : MeromorphicOn q (Set.univ : Set ℂ) := by
    intro z hzU
    have hf_m : MeromorphicAt f z := (hf.analyticAt z).meromorphicAt
    have hden_m : MeromorphicAt denom z := (hden_entire.analyticAt z).meromorphicAt
    simpa [q, denom, div_eq_mul_inv] using! (hf_m.mul hden_m.inv)
  let H : ℂ → ℂ := toMeromorphicNFOn q (Set.univ : Set ℂ)
  have hNF : MeromorphicNFOn H (Set.univ : Set ℂ) :=
    meromorphicNFOn_toMeromorphicNFOn q (Set.univ : Set ℂ)
  have hdivH : MeromorphicOn.divisor H (Set.univ : Set ℂ) = 0 := by
    have hdivq : MeromorphicOn.divisor q (Set.univ : Set ℂ) = 0 :=
      divisor_hadamardQuotient_eq_zero (m := m) (f := f) (hf := hf)
        (hnot := hnot) (h_sum := h_sum)
    simpa [H, hdivq] using
      (MeromorphicOn.divisor_of_toMeromorphicNFOn
        (f := q) (U := (Set.univ : Set ℂ)) hq_mero)
  have hA : AnalyticOnNhd ℂ H (Set.univ : Set ℂ) := by
    have :
        (0 : Function.locallyFinsuppWithin (Set.univ : Set ℂ) ℤ) ≤
          MeromorphicOn.divisor H (Set.univ : Set ℂ) := by
      simp [hdivH]
    exact (MeromorphicNFOn.divisor_nonneg_iff_analyticOnNhd (h₁f := hNF)).1 (by simp [hdivH])
  have hH_entire : Differentiable ℂ H := by
    intro z
    exact (hA z (by simp)).differentiableAt
  rcases hnot with ⟨z1, hz1⟩
  have hden1 : denom z1 ≠ 0 :=
    hadamardDenom_ne_zero_at (m := m) (f := f) hf ⟨z1, hz1⟩ h_sum hz1
  have hqA1 : AnalyticAt ℂ q z1 := by
    have hdenA1 : AnalyticAt ℂ denom z1 := hden_entire.analyticAt z1
    exact (hf.analyticAt z1).div hdenA1 hden1
  have hqNF1 : MeromorphicNFAt q z1 := hqA1.meromorphicNFAt
  have htoEq : toMeromorphicNFAt q z1 = q := (toMeromorphicNFAt_eq_self (f := q) (x := z1)).2 hqNF1
  have hH1 : H z1 = q z1 := by
    have hx : z1 ∈ (Set.univ : Set ℂ) := by simp
    have : toMeromorphicNFOn q (Set.univ : Set ℂ) z1 = toMeromorphicNFAt q z1 z1 :=
      (toMeromorphicNFOn_eq_toMeromorphicNFAt (f := q) (U := (Set.univ : Set ℂ)) hq_mero hx)
    simpa [H, htoEq] using this
  have hH1_ne : H z1 ≠ 0 := by
    have : q z1 ≠ 0 := div_ne_zero hz1 hden1
    simpa [hH1] using this
  have hH_not_top : ∀ z : ℂ, analyticOrderAt H z ≠ ⊤ := by
    exact analyticOrderAt_ne_top_of_exists_ne_zero (hf := hH_entire) ⟨z1, hH1_ne⟩
  have hH_orderNat_zero : ∀ z : ℂ, analyticOrderNatAt H z = 0 := by
    intro z
    have hzdiv :
        (MeromorphicOn.divisor H (Set.univ : Set ℂ)) z = (analyticOrderNatAt H z : ℤ) := by
      simpa using (divisor_univ_eq_analyticOrderNatAt_int (f := H) hH_entire z)
    have : (MeromorphicOn.divisor H (Set.univ : Set ℂ)) z = 0 := by
      simp [hdivH]
    have : (analyticOrderNatAt H z : ℤ) = 0 := by simpa [hzdiv] using this
    exact_mod_cast this
  have hH_ne : ∀ z : ℂ, H z ≠ 0 := by
    intro z
    have hcast : (analyticOrderNatAt H z : ℕ∞) = analyticOrderAt H z :=
      Nat.cast_analyticOrderNatAt (f := H) (z₀ := z) (hH_not_top z)
    have : analyticOrderAt H z = 0 := by
      have : (analyticOrderNatAt H z : ℕ∞) = 0 := by exact_mod_cast (hH_orderNat_zero z)
      simpa [hcast] using this
    exact ((hA z (by simp)).analyticOrderAt_eq_zero).1 this
  have hfA : AnalyticOnNhd ℂ f (Set.univ : Set ℂ) := fun z hzU => hf.analyticAt z
  have hdenA : AnalyticOnNhd ℂ denom (Set.univ : Set ℂ) := fun z hzU => hden_entire.analyticAt z
  have hprodA : AnalyticOnNhd ℂ (fun z => H z * denom z) (Set.univ : Set ℂ) :=
    (hA.mul hdenA)
  have hlocal : f =ᶠ[𝓝 z1] fun z => H z * denom z := by
    have hden_ne : ∀ᶠ z in 𝓝 z1, denom z ≠ 0 :=
      (hden_entire.differentiableAt.continuousAt.ne_iff_eventually_ne continuousAt_const).1 hden1
    have hH_eq_q : H =ᶠ[𝓝 z1] q := by
      have hx : z1 ∈ (Set.univ : Set ℂ) := by simp
      have hloc :
          toMeromorphicNFOn q (Set.univ : Set ℂ) =ᶠ[𝓝 z1] toMeromorphicNFAt q z1 := by
        simpa [H] using (toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds (f := q)
          (U := (Set.univ : Set ℂ)) hq_mero hx)
      simpa [H, htoEq] using hloc
    filter_upwards [hden_ne, hH_eq_q] with z hzden hHz
    have hcancel : q z * denom z = f z := by
      dsimp [q]
      field_simp [hzden]
    calc
      f z = q z * denom z := hcancel.symm
      _ = H z * denom z := by simp [hHz]
  have hglob : f = fun z => H z * denom z :=
    AnalyticOnNhd.eq_of_eventuallyEq (hf := hfA) (hg := hprodA) hlocal
  refine ⟨H, hH_entire, hH_ne, ?_⟩
  intro z
  have hglobz : f z = H z * denom z := congrArg (fun g => g z) hglob
  simpa [denom, hadamardDenom, mul_assoc, mul_left_comm, mul_comm] using hglobz
end Complex.Hadamard
end
section
open Filter Function MeromorphicOn Metric Real Set
namespace Function.locallyFinsuppWithin
variable {E : Type*} [NormedAddCommGroup E]
lemma norm_le_abs_of_mem_toClosedBall_support {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : z ∈ (toClosedBall r D).support) : ‖z‖ ≤ |r| := by
  have hz_ball : z ∈ closedBall (0 : E) |r| := (toClosedBall r D).supportWithinDomain hz
  simpa [mem_closedBall, dist_zero_right] using hz_ball
lemma toClosedBall_eval_eq_of_norm_le_abs {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : ‖z‖ ≤ |r|) : toClosedBall r D z = D z := by
  have hz_ball : z ∈ closedBall (0 : E) |r| := by
    simpa [mem_closedBall, dist_zero_right] using hz
  simpa using toClosedBall_eval_within (f := D) hz_ball
lemma mem_toClosedBall_support_of_mem_support_of_norm_le_abs
    {D : locallyFinsupp E ℤ} {r : ℝ} {z : E} (hzD : z ∈ D.support) (hzR : ‖z‖ ≤ |r|) :
    z ∈ (toClosedBall r D).support := by
  rw [Function.mem_support]
  rw [toClosedBall_eval_eq_of_norm_le_abs hzR]
  rwa [Function.mem_support] at hzD
lemma mem_support_of_mem_toClosedBall_support {D : locallyFinsupp E ℤ} {r : ℝ} {z : E}
    (hz : z ∈ (toClosedBall r D).support) : z ∈ D.support := by
  have hnorm : ‖z‖ ≤ |r| := norm_le_abs_of_mem_toClosedBall_support hz
  rw [Function.mem_support] at hz ⊢
  rw [toClosedBall_eval_eq_of_norm_le_abs hnorm] at hz
  exact hz
noncomputable def massClosedBall₀ {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    (D : locallyFinsupp E ℤ) (R : ℝ) : ℝ := by
  classical
  exact
    (((finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).toFinset).filter
      (fun z => z ≠ (0 : E))).sum fun z => (D z : ℝ)
end Function.locallyFinsuppWithin
namespace Function.locallyFinsuppWithin
theorem logCounting_divisor_eq_circleAverage_sub_const_of_differentiable
    {R : ℝ} {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hR : R ≠ 0) :
    logCounting (divisor f ⊤) R =
      circleAverage (log ‖f ·‖) 0 R - log ‖meromorphicTrailingCoeffAt f 0‖ := by
  have hmero : Meromorphic f := fun z => (hf.analyticAt z).meromorphicAt
  simpa [top_eq_univ] using
    logCounting_divisor_eq_circleAverage_sub_const (f := f) hmero hR
end Function.locallyFinsuppWithin
end
section
namespace Real
theorem log_one_add_exp_le_add_log_two {x : ℝ} (hx : 0 ≤ x) :
    log (1 + exp x) ≤ x + log 2 := by
  have hexp_one : (1 : ℝ) ≤ exp x := by
    simpa using (one_le_exp_iff.2 hx)
  have hadd : 1 + exp x ≤ 2 * exp x := by linarith
  have hlog : log (1 + exp x) ≤ log (2 * exp x) :=
    log_le_log (by positivity) hadd
  calc
    log (1 + exp x) ≤ log (2 * exp x) := hlog
    _ = log 2 + x := by simp [log_mul, add_comm]
    _ = x + log 2 := by ring
theorem log_one_add_le_add_log_two_of_le_exp {x y : ℝ} (hy : 0 ≤ y) (hx : 0 ≤ x)
    (hxy : y ≤ exp x) :
    log (1 + y) ≤ x + log 2 := by
  have hpos : 0 < (1 : ℝ) + y := by linarith
  have hle : (1 : ℝ) + y ≤ 1 + exp x := by linarith
  exact (log_le_log hpos hle).trans (log_one_add_exp_le_add_log_two hx)
end Real
end
section
namespace Real
variable {α E : Type*} [SeminormedAddCommGroup E]
theorem log_norm_le_log_one_add_norm (w : E) :
    Real.log ‖w‖ ≤ Real.log (1 + ‖w‖) := by
  by_cases h0 : ‖w‖ = 0
  · simp [h0]
  · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm h0)
    exact Real.log_le_log hpos (by linarith [norm_nonneg w])
variable {F : Type*} [NormedAddCommGroup F]
theorem log_nonneg_mul_inv_norm_of_norm_le {z : F} {r : ℝ} (hz : ‖z‖ ≤ r) :
    0 ≤ Real.log (r * ‖z‖⁻¹) := by
  by_cases hz0 : z = 0
  · simp [hz0]
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have : (1 : ℝ) ≤ r * ‖z‖⁻¹ := by
      have : (1 : ℝ) ≤ r / ‖z‖ := (one_le_div hzpos).2 hz
      simpa [div_eq_mul_inv] using this
    exact Real.log_nonneg this
theorem log_two_le_log_two_mul_mul_inv_norm_of_norm_le {z : F} {R : ℝ} (hz0 : z ≠ 0)
    (hz : ‖z‖ ≤ R) :
    Real.log 2 ≤ Real.log ((2 * R) * ‖z‖⁻¹) := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hRdiv : (1 : ℝ) ≤ R / ‖z‖ := (one_le_div hzpos).2 hz
  have hle2 : (2 : ℝ) ≤ (2 * R) * ‖z‖⁻¹ := by
    have : (2 : ℝ) ≤ 2 * (R / ‖z‖) := by nlinarith
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
  exact Real.log_le_log (by norm_num) hle2
theorem log_growth_of_norm_le_exp_mul_rpow
    {f : α → E} {r : α → ℝ} {C τ : ℝ} (hC : 0 < C) (hτ : 0 ≤ τ)
    (hr : ∀ x, 1 ≤ r x) (hbound : ∀ x, ‖f x‖ ≤ Real.exp (C * (r x) ^ τ)) :
    ∃ C' > 0, ∀ x, Real.log (1 + ‖f x‖) ≤ C' * (r x) ^ τ := by
  refine ⟨C + Real.log 2, by
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith, ?_⟩
  intro x
  have hX : (1 : ℝ) ≤ (r x) ^ τ := Real.one_le_rpow (hr x) hτ
  have hB : 0 ≤ C * (r x) ^ τ :=
    mul_nonneg hC.le (Real.rpow_nonneg (le_trans zero_le_one (hr x)) _)
  have hlog :
      Real.log (1 + ‖f x‖) ≤ C * (r x) ^ τ + Real.log 2 :=
    Real.log_one_add_le_add_log_two_of_le_exp (norm_nonneg _) hB (hbound x)
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  nlinarith [hlog, hX, hlog2_nonneg]
theorem exists_between_self_and_floor_add_one_same_floor {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ τ : ℝ, ρ < τ ∧ τ < (Nat.floor ρ + 1 : ℝ) ∧ 0 ≤ τ ∧ Nat.floor τ = Nat.floor ρ := by
  set m : ℕ := Nat.floor ρ
  set τ : ℝ := (ρ + (m + 1 : ℝ)) / 2
  have hm : ρ < (m + 1 : ℝ) := by simpa [m] using Nat.lt_floor_add_one (a := ρ)
  have hτ : ρ < τ := by dsimp [τ]; linarith
  have hτ_lt : τ < (m + 1 : ℝ) := by dsimp [τ]; linarith
  have hτ_nonneg : 0 ≤ τ := le_trans hρ (le_of_lt hτ)
  have hfloorτ : Nat.floor τ = m := by
    have hm_le_τ : (m : ℝ) ≤ τ := le_trans (Nat.floor_le hρ) (le_of_lt hτ)
    have hτ_lt_m1 : τ < (m : ℝ) + 1 := by simpa [add_assoc, add_comm, add_left_comm] using hτ_lt
    exact (Nat.floor_eq_iff hτ_nonneg).2 ⟨hm_le_τ, hτ_lt_m1⟩
  exact ⟨τ, hτ, by simpa [m] using hτ_lt, hτ_nonneg, by simpa [m] using hfloorτ⟩
open Metric Complex
theorem log_norm_le_of_log_one_add_growth_on_sphere {f : ℂ → ℂ} {C ρ R : ℝ}
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) |R|) : log ‖f z‖ ≤ C * (1 + |R|) ^ ρ := by
  have hz_norm : ‖z‖ = |R| := by
    simpa [mem_sphere, dist_zero_right] using hz
  simpa [hz_norm] using le_trans (log_norm_le_log_one_add_norm (f z)) (hC z)
end Real
end
section
open Filter Function MeromorphicOn Metric Real Set
namespace Function.locallyFinsuppWithin
theorem logCounting_divisor_le_of_log_growth {f : ℂ → ℂ} {ρ C : ℝ} (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {R : ℝ} (hR0 : 0 < R) :
    logCounting (divisor f (Set.univ : Set ℂ)) R
      ≤ C * (1 + |R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
  have hR : R ≠ 0 := ne_of_gt hR0
  have hEq :=
    logCounting_divisor_eq_circleAverage_sub_const_of_differentiable (f := f) hf hR
  have hf_sphere : MeromorphicOn f (sphere (0 : ℂ) |R|) := by
    intro z hz
    exact (hf.analyticAt z).meromorphicAt
  have hInt : CircleIntegrable (fun z : ℂ => log ‖f z‖) 0 R :=
    MeromorphicOn.circleIntegrable_log_norm hf_sphere
  have hbound_circle : ∀ z ∈ sphere (0 : ℂ) |R|,
      log ‖f z‖ ≤ C * (1 + |R|) ^ ρ := by
    intro z hz
    exact log_norm_le_of_log_one_add_growth_on_sphere hC hz
  have hCircleAvg_le :
      circleAverage (fun z : ℂ => log ‖f z‖) 0 R ≤ C * (1 + |R|) ^ ρ :=
    circleAverage_mono_on_of_le_circle (c := (0 : ℂ)) (R := R)
      (f := fun z => log ‖f z‖) hInt hbound_circle
  calc
    logCounting (divisor f (Set.univ : Set ℂ)) R
        = circleAverage (fun z : ℂ => log ‖f z‖) 0 R
            - log ‖meromorphicTrailingCoeffAt f 0‖ := by
            simpa [top_eq_univ] using hEq
    _ ≤ circleAverage (fun z : ℂ => log ‖f z‖) 0 R
          + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
          have :
              -log ‖meromorphicTrailingCoeffAt f 0‖
                ≤ |log ‖meromorphicTrailingCoeffAt f 0‖| :=
            neg_le_abs (log ‖meromorphicTrailingCoeffAt f 0‖)
          linarith
    _ ≤ C * (1 + |R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
          nlinarith [hCircleAvg_le]
variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
theorem log_two_mul_massClosedBall₀_le_logCounting {D : locallyFinsupp E ℤ} (hDnonneg : 0 ≤ D)
    {R : ℝ} (hR : 1 ≤ R) :
    (log 2) * massClosedBall₀ D R ≤ logCounting D (2 * R) := by
  classical
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR
  set r : ℝ := 2 * R
  have hrpos : 0 < r := by dsimp [r]; nlinarith
  let Dr := toClosedBall r D
  have hDr_fin : Set.Finite Dr.support := Dr.finiteSupport (isCompact_closedBall (0 : E) |r|)
  let F : Finset E := hDr_fin.toFinset
  let SR : Finset E :=
    (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).toFinset
  let S : Finset E := SR.filter fun z => z ≠ (0 : E)
  have hS_sub : S ⊆ F := by
    intro z hzS
    have hz_mem_SR : z ∈ SR := (Finset.mem_filter.1 hzS).1
    have hzR : z ∈ (toClosedBall R D).support := by
      exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).mem_toFinset.1
        hz_mem_SR
    have hz_norm_le_R : ‖z‖ ≤ R := by
      have := norm_le_abs_of_mem_toClosedBall_support hzR
      simpa [abs_of_pos hR0] using this
    have hz_norm_le_r : ‖z‖ ≤ |r| := by
      have : ‖z‖ ≤ r := le_trans hz_norm_le_R (by dsimp [r]; nlinarith)
      simpa [abs_of_pos hrpos] using this
    have hzD : z ∈ D.support := mem_support_of_mem_toClosedBall_support hzR
    have : z ∈ Dr.support := by
      simpa [Dr] using
        mem_toClosedBall_support_of_mem_support_of_norm_le_abs (D := D) (r := r) hzD hz_norm_le_r
    exact hDr_fin.mem_toFinset.2 this
  have hlogCounting :
      logCounting D r
        = (F.sum fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) + (D 0 : ℝ) * log r := by
    have hsupp : Function.support (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) ⊆ F := by
      intro z hz
      have : Dr z ≠ 0 := by
        by_contra h0
        simp [Function.mem_support, h0] at hz
      have : z ∈ Dr.support := by simpa [Function.mem_support] using this
      exact hDr_fin.mem_toFinset.2 this
    simp [logCounting, Dr, r,
      finsum_eq_sum_of_support_subset (f := fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) (s := F) hsupp]
  have hsum_le :
      (log 2) * (S.sum fun z => (D z : ℝ))
        ≤ F.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) := by
    have hterm_nonneg : ∀ z ∈ F, 0 ≤ (Dr z : ℝ) * log (r * ‖z‖⁻¹) := by
      intro z hzF
      have hz_sup : z ∈ Dr.support := hDr_fin.mem_toFinset.1 hzF
      have hDz : 0 ≤ Dr z := by
        have hDz' : 0 ≤ D z := hDnonneg z
        have hDrz : Dr z = D z :=
          toClosedBall_eval_eq_of_norm_le_abs (norm_le_abs_of_mem_toClosedBall_support hz_sup)
        simpa [hDrz] using hDz'
      have hlog : 0 ≤ log (r * ‖z‖⁻¹) := by
        have hzle : ‖z‖ ≤ r := by
          have hnorm := norm_le_abs_of_mem_toClosedBall_support hz_sup
          simpa [abs_of_pos hrpos] using hnorm
        exact log_nonneg_mul_inv_norm_of_norm_le hzle
      exact mul_nonneg (by exact_mod_cast hDz) hlog
    have hsumSF :
        S.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹))
          ≤ F.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS_sub (by
        intro z hzF _; exact hterm_nonneg z hzF)
    have hterm_ge : ∀ z ∈ S, (log 2) * (D z : ℝ) ≤ (Dr z : ℝ) * log (r * ‖z‖⁻¹) := by
      intro z hzS
      have hz0 : z ≠ (0 : E) := (Finset.mem_filter.1 hzS).2
      have hz_norm_le_R : ‖z‖ ≤ R := by
        have hz_mem_SR : z ∈ SR := (Finset.mem_filter.1 hzS).1
        have hzRsup : z ∈ (toClosedBall R D).support := by
          exact (finiteSupport (toClosedBall R D) (isCompact_closedBall (0 : E) |R|)).mem_toFinset.1
            hz_mem_SR
        have hnorm := norm_le_abs_of_mem_toClosedBall_support hzRsup
        simpa [abs_of_pos hR0] using hnorm
      have hlog_le : log 2 ≤ log (r * ‖z‖⁻¹) := by
        simpa [r] using log_two_le_log_two_mul_mul_inv_norm_of_norm_le hz0 hz_norm_le_R
      have hDz_nonneg : 0 ≤ D z := hDnonneg z
      have hz_in_ballr : z ∈ closedBall (0 : E) |r| := by
        have : ‖z‖ ≤ r := le_trans hz_norm_le_R (by dsimp [r]; nlinarith)
        simpa [mem_closedBall, dist_zero_right, abs_of_pos hrpos] using this
      have hDrz : Dr z = D z := by
        have hz_norm_le : ‖z‖ ≤ |r| := by
          simpa [mem_closedBall, dist_zero_right] using hz_in_ballr
        simpa [Dr] using toClosedBall_eval_eq_of_norm_le_abs (D := D) (r := r) (z := z) hz_norm_le
      have : (log 2) * (D z : ℝ) ≤ (log (r * ‖z‖⁻¹)) * (D z : ℝ) :=
        mul_le_mul_of_nonneg_right hlog_le (by exact_mod_cast hDz_nonneg)
      simpa [hDrz, mul_assoc, mul_left_comm, mul_comm] using this
    calc
      (log 2) * (S.sum fun z => (D z : ℝ))
          = S.sum (fun z => (log 2) * (D z : ℝ)) := by simp [Finset.mul_sum]
      _ ≤ S.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) :=
        Finset.sum_le_sum fun z hz => hterm_ge z hz
      _ ≤ F.sum (fun z => (Dr z : ℝ) * log (r * ‖z‖⁻¹)) := hsumSF
  have hcenter_nonneg : 0 ≤ (D 0 : ℝ) * log r := by
    have hD0 : 0 ≤ D 0 := hDnonneg 0
    have hlogr : 0 ≤ log r := log_nonneg (by nlinarith [hR])
    exact mul_nonneg (by exact_mod_cast hD0) hlogr
  have : (log 2) * (S.sum fun z => (D z : ℝ)) ≤ logCounting D r := by
    rw [hlogCounting]
    nlinarith [hsum_le, hcenter_nonneg]
  simpa [massClosedBall₀, r, S, SR] using this
theorem massClosedBall₀_divisor_le_of_log_growth {f : ℂ → ℂ} {ρ C : ℝ}
    (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) {R : ℝ} (hR : 1 ≤ R) :
    massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R
      ≤ (C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖|) / log 2 := by
  have hR0 : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hR
  have hlog2pos : 0 < log 2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hlow :
      (log 2) * massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R
        ≤ logCounting (divisor f (Set.univ : Set ℂ)) (2 * R) :=
    log_two_mul_massClosedBall₀_le_logCounting
      (D := divisor f (Set.univ : Set ℂ))
      (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        (hf.differentiableOn.analyticOnNhd isOpen_univ)) hR
  have hupp :
      logCounting (divisor f (Set.univ : Set ℂ)) (2 * R)
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
    have h2R0 : 0 < 2 * R := by nlinarith [hR0]
    simpa using logCounting_divisor_le_of_log_growth (f := f) (ρ := ρ) (C := C) hf hC
      (R := 2 * R) h2R0
  have hmul :
      (log 2) * massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| :=
    hlow.trans hupp
  have hmul' :
      massClosedBall₀ (divisor f (Set.univ : Set ℂ)) R * log 2
        ≤ C * (1 + |2 * R|) ^ ρ + |log ‖meromorphicTrailingCoeffAt f 0‖| := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  exact (le_div_iff₀ hlog2pos).2 hmul'
end Function.locallyFinsuppWithin
end
section
open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
theorem Differentiable.divisor_nonneg {f : ℂ → E} (hf : Differentiable ℂ f) :
    0 ≤ MeromorphicOn.divisor f (univ : Set ℂ) :=
  MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf.differentiableOn.analyticOnNhd isOpen_univ)
end
section
noncomputable section
open scoped BigOperators
open Filter
namespace Real
lemma two_pow_floor_logb_le {x : ℝ} (hx : 1 ≤ x) :
    (2 : ℝ) ^ (⌊Real.logb 2 x⌋₊ : ℝ) ≤ x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx
  have hlog_nonneg : 0 ≤ Real.logb 2 x :=
    Real.logb_nonneg (b := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2) hx
  have hfloor_le : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x := by
    simpa using (Nat.floor_le hlog_nonneg)
  exact (Real.le_logb_iff_rpow_le (b := (2 : ℝ))
    (x := (⌊Real.logb 2 x⌋₊ : ℝ)) (y := x)
    (by norm_num : (1 : ℝ) < 2) hx0).1 hfloor_le
lemma lt_two_pow_floor_logb_add_one {x : ℝ} (hx : 1 ≤ x) :
    x < (2 : ℝ) ^ ((⌊Real.logb 2 x⌋₊ : ℝ) + 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx
  have hlt : Real.logb 2 x < (⌊Real.logb 2 x⌋₊ : ℝ) + 1 := by
    simpa using (Nat.lt_floor_add_one (Real.logb 2 x))
  exact (Real.logb_lt_iff_lt_rpow (b := (2 : ℝ)) (x := x)
    (y := (⌊Real.logb 2 x⌋₊ : ℝ) + 1)
    (by norm_num : (1 : ℝ) < 2) hx0).1 hlt
lemma dyadicShell_lower_bound {r0 x : ℝ} {k : ℕ} (hr0 : 0 < r0) (hx : r0 ≤ x)
    (hk : ⌊Real.logb 2 (x / r0)⌋₊ = k) :
    r0 * (2 : ℝ) ^ (k : ℝ) ≤ x := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hx1 : (1 : ℝ) ≤ x / r0 := by
    have : r0 / r0 ≤ x / r0 := div_le_div_of_nonneg_right hx hr0.le
    simpa [hr0ne] using this
  have hle : (2 : ℝ) ^ (k : ℝ) ≤ x / r0 := by
    have := Real.two_pow_floor_logb_le (x := x / r0) hx1
    simpa [hk] using this
  have := mul_le_mul_of_nonneg_left hle hr0.le
  have hxEq : r0 * (x / r0) = x := by
    field_simp [hr0ne]
  simpa [mul_assoc, hxEq] using this
lemma dyadicShell_upper_bound {r0 x : ℝ} {k : ℕ} (hr0 : 0 < r0) (hx : r0 ≤ x)
    (hk : ⌊Real.logb 2 (x / r0)⌋₊ = k) :
    x ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1) := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hx1 : (1 : ℝ) ≤ x / r0 := by
    have : r0 / r0 ≤ x / r0 := div_le_div_of_nonneg_right hx hr0.le
    simpa [hr0ne] using this
  have hlt : x / r0 < (2 : ℝ) ^ ((k : ℝ) + 1) := by
    have := Real.lt_two_pow_floor_logb_add_one (x := x / r0) hx1
    simpa [hk] using this
  have := mul_lt_mul_of_pos_left hlt hr0
  have hxEq : r0 * (x / r0) = x := by
    field_simp [hr0ne]
  exact le_of_lt (by simpa [mul_assoc, hxEq] using this)
lemma exists_nat_le_two_pow (A : ℝ) :
    ∃ k0 : ℕ, ∀ n ≥ k0, A ≤ (2 : ℝ) ^ n := by
  have htend : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
  exact eventually_atTop.1 ((tendsto_atTop.1 htend) A)
lemma one_le_dyadicRadius_succ_of_inv_le_two_pow
    {r0 : ℝ} {k0 kk : ℕ} (hr0 : 0 < r0)
    (hk0 : ∀ n ≥ k0, (1 / r0 : ℝ) ≤ (2 : ℝ) ^ n) (hkk : k0 ≤ kk + 1) :
    (1 : ℝ) ≤ r0 * (2 : ℝ) ^ ((kk : ℝ) + 1) := by
  have hr0ne : r0 ≠ 0 := ne_of_gt hr0
  have hpow_nat : (1 / r0 : ℝ) ≤ (2 : ℝ) ^ (kk + 1) := hk0 (kk + 1) hkk
  have hpow_rpow : (1 / r0 : ℝ) ≤ (2 : ℝ) ^ ((kk : ℝ) + 1) := by
    have hcast : (2 : ℝ) ^ ((kk : ℝ) + 1) = (2 : ℝ) ^ (kk + 1) := by
      calc
        (2 : ℝ) ^ ((kk : ℝ) + 1) = (2 : ℝ) ^ ((kk + 1 : ℕ) : ℝ) := by
          simp [Nat.cast_add, Nat.cast_one]
        _ = (2 : ℝ) ^ (kk + 1) := by
          simpa using (Real.rpow_natCast (2 : ℝ) (kk + 1))
    simpa [hcast] using hpow_nat
  have : (r0 * (1 / r0) : ℝ) ≤ r0 * (2 : ℝ) ^ ((kk : ℝ) + 1) :=
    mul_le_mul_of_nonneg_left hpow_rpow hr0.le
  simpa [one_div, hr0ne, mul_assoc] using this
lemma one_add_abs_two_mul_dyadicRadius_rpow_le {r0 ρ : ℝ} (k : ℕ)
    (hr0 : 0 < r0) (hρ : 0 ≤ ρ) :
    (1 + |2 * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))|) ^ ρ
      ≤ (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
  let Rk : ℝ := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)
  have hRk' : |2 * Rk| = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by
    have hnonneg : 0 ≤ (2 : ℝ) * Rk := by
      have : 0 ≤ Rk := by
        dsimp [Rk]
        exact mul_nonneg hr0.le (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
      nlinarith
    have hmul : (2 : ℝ) * Rk = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by
      dsimp [Rk]
      calc
        (2 : ℝ) * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))
            = (2 * r0) * (2 : ℝ) ^ ((k : ℝ) + 1) := by ring
        _ = (2 * r0) * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (1 : ℝ)) := by
              simp [Real.rpow_add, mul_assoc]
        _ = (2 * r0) * ((2 : ℝ) ^ (k : ℝ) * 2) := by simp [Real.rpow_one]
        _ = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := by ring
    calc
      |2 * Rk| = 2 * Rk := abs_of_nonneg hnonneg
      _ = 4 * r0 * (2 : ℝ) ^ (k : ℝ) := hmul
  have hbase :
      (1 + |2 * Rk|) ≤ (1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (k : ℕ) := by
        simpa using (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ (2 : ℝ)))
      simpa [Real.rpow_natCast] using this
    have habs :
        1 + |2 * Rk| ≤ (2 : ℝ) ^ (k : ℝ) + (4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
      rw [hRk']
      simpa [add_assoc, add_left_comm, add_comm, mul_assoc, mul_left_comm, mul_comm] using
        (add_le_add_right h1 ((4 * r0) * (2 : ℝ) ^ (k : ℝ)))
    have hfac :
        (2 : ℝ) ^ (k : ℝ) + (4 * r0) * (2 : ℝ) ^ (k : ℝ)
          = (1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ) := by
      ring
    exact habs.trans (le_of_eq hfac)
  have hRnonneg : 0 ≤ (1 + |2 * Rk|) := by linarith [abs_nonneg (2 * Rk)]
  have :
      (1 + |2 * Rk|) ^ ρ ≤ ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ :=
    Real.rpow_le_rpow hRnonneg hbase hρ
  have hsplit :
      ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ
        = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ (k : ℝ)) ^ ρ := by
    have h1 : 0 ≤ (1 + 4 * r0) := by nlinarith [hr0.le]
    have h2 : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
      le_of_lt (Real.rpow_pos_of_pos (by norm_num) _)
    simpa using (Real.mul_rpow h1 h2 (z := ρ))
  have hpow : ((2 : ℝ) ^ (k : ℝ)) ^ ρ = ((2 : ℝ) ^ ρ) ^ k := by
    have h2nonneg : (0 : ℝ) ≤ 2 := by norm_num
    calc
      ((2 : ℝ) ^ (k : ℝ)) ^ ρ = (2 : ℝ) ^ ((k : ℝ) * ρ) := by
        simp [Real.rpow_mul]
      _ = ((2 : ℝ) ^ ρ) ^ (k : ℝ) := by
        simpa [mul_comm] using
          (Real.rpow_mul (x := (2 : ℝ)) (y := ρ) (z := (k : ℝ)) h2nonneg)
      _ = ((2 : ℝ) ^ ρ) ^ k := by
        simp [Real.rpow_natCast]
  calc
    (1 + |2 * (r0 * (2 : ℝ) ^ ((k : ℝ) + 1))|) ^ ρ
        = (1 + |2 * Rk|) ^ ρ := by rfl
    _ ≤ ((1 + 4 * r0) * (2 : ℝ) ^ (k : ℝ)) ^ ρ := this
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ (k : ℝ)) ^ ρ := hsplit
    _ = (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
      simpa [mul_assoc] using congrArg (fun t => (1 + 4 * r0) ^ ρ * t) hpow
lemma tsum_inv_rpow_le_card_mul_of_lower_bound {α : Type*} [Fintype α] {a : α → ℝ}
    {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ) (ha_nonneg : ∀ x, 0 ≤ a x)
    (ha_lower : ∀ x, R ≤ a x) :
    (∑' x : α, (a x)⁻¹ ^ τ) ≤ (Fintype.card α : ℝ) * (R⁻¹ ^ τ) := by
  have hsum_le :
      (∑ x : α, (a x)⁻¹ ^ τ) ≤ ∑ _x : α, R⁻¹ ^ τ := by
    refine Finset.sum_le_sum ?_
    intro x _hx
    have hinv : (a x)⁻¹ ≤ R⁻¹ := by
      simpa using (inv_anti₀ hR (ha_lower x))
    exact Real.rpow_le_rpow (inv_nonneg.2 (ha_nonneg x)) hinv hτ.le
  simpa [tsum_fintype, Finset.sum_const, nsmul_eq_mul, mul_comm] using hsum_le
lemma inv_dyadicRadius_rpow_eq (r0 τ : ℝ) (k : ℕ) (hr0 : 0 ≤ r0) :
    (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
      (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
  have h2k_nonneg : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
  calc
    (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
        (r0 * (2 : ℝ) ^ (k : ℝ)) ^ (-τ) := by
      simpa using (Real.rpow_neg_eq_inv_rpow (r0 * (2 : ℝ) ^ (k : ℝ)) τ).symm
    _ = r0 ^ (-τ) * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ)) := by
      simpa using (Real.mul_rpow hr0 h2k_nonneg (z := -τ))
    _ = (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
      have hr0' : r0 ^ (-τ) = (r0⁻¹ : ℝ) ^ τ := by
        simp [Real.rpow_neg_eq_inv_rpow]
      have h2' : ((2 : ℝ) ^ (k : ℝ)) ^ (-τ) = ((2 : ℝ) ^ (-τ)) ^ k := by
        have h2nonneg : (0 : ℝ) ≤ (2 : ℝ) := by norm_num
        calc
          ((2 : ℝ) ^ (k : ℝ)) ^ (-τ) = (2 : ℝ) ^ ((k : ℝ) * (-τ)) := by
            exact (Real.rpow_mul (x := (2 : ℝ)) (y := (k : ℝ)) (z := -τ)
              h2nonneg).symm
          _ = (2 : ℝ) ^ ((-τ) * (k : ℝ)) := by ring_nf
          _ = ((2 : ℝ) ^ (-τ)) ^ (k : ℝ) := by
            exact Real.rpow_mul (x := (2 : ℝ)) (y := -τ) (z := (k : ℝ)) h2nonneg
          _ = ((2 : ℝ) ^ (-τ)) ^ k := by
            simp [Real.rpow_natCast]
      calc
        r0 ^ (-τ) * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ))
            = (r0⁻¹ : ℝ) ^ τ * (((2 : ℝ) ^ (k : ℝ)) ^ (-τ)) := by
              rw [hr0']
        _ = (r0⁻¹ : ℝ) ^ τ * ((2 : ℝ) ^ (-τ)) ^ k := by
              rw [h2']
lemma two_rpow_sub_eq_mul_neg (ρ τ : ℝ) :
    (2 : ℝ) ^ (ρ - τ) = (2 : ℝ) ^ ρ * (2 : ℝ) ^ (-τ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
  calc
    (2 : ℝ) ^ (ρ - τ) = (2 : ℝ) ^ (ρ + (-τ)) := by ring_nf
    _ = (2 : ℝ) ^ ρ * (2 : ℝ) ^ (-τ) := by
      simp [Real.rpow_add h2pos]
lemma two_rpow_sub_pow_eq_mul_pow (ρ τ : ℝ) (k : ℕ) :
    ((2 : ℝ) ^ (ρ - τ)) ^ k =
      ((2 : ℝ) ^ ρ) ^ k * (((2 : ℝ) ^ (-τ)) ^ k) := by
  simp [two_rpow_sub_eq_mul_neg, mul_pow]
lemma dyadic_growth_inv_term_eq (C L M r0 ρ τ : ℝ) (k : ℕ) (hr0 : 0 ≤ r0) :
    ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
        ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
      = (((C / L) * M) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (ρ - τ)) ^ k := by
  have hrk_inv :
      (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ =
        (r0⁻¹ : ℝ) ^ τ * (((2 : ℝ) ^ (-τ)) ^ k) :=
    inv_dyadicRadius_rpow_eq r0 τ k hr0
  rw [hrk_inv, two_rpow_sub_pow_eq_mul_pow]
  ac_rfl
lemma dyadic_trailing_inv_term_le (C L r0 τ : ℝ) (k : ℕ) (hr0 : 0 ≤ r0) :
    (C / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
      ≤ (((C / L) + 1) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (-τ)) ^ k := by
  rw [inv_dyadicRadius_rpow_eq r0 τ k hr0]
  have hcoeff : C / L ≤ C / L + 1 := by linarith
  have hr0Inv_nonneg : 0 ≤ (r0⁻¹ : ℝ) ^ τ :=
    Real.rpow_nonneg (inv_nonneg.2 hr0) _
  have hmul :
      (C / L) * ((r0⁻¹ : ℝ) ^ τ)
        ≤ ((C / L) + 1) * ((r0⁻¹ : ℝ) ^ τ) :=
    mul_le_mul_of_nonneg_right hcoeff hr0Inv_nonneg
  have hqpow_nonneg : 0 ≤ ((2 : ℝ) ^ (-τ)) ^ k :=
    pow_nonneg (le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)) _
  have := mul_le_mul_of_nonneg_right hmul hqpow_nonneg
  simpa [mul_assoc, mul_left_comm, mul_comm] using this
lemma dyadic_growth_mass_mul_inv_le_geometric {C L M X T Ctrail r0 ρ τ : ℝ} {k : ℕ}
    (hL : 0 < L) (hC : 0 ≤ C) (hr0 : 0 ≤ r0)
    (hX : X ≤ M * ((2 : ℝ) ^ ρ) ^ k)
    (hT : T ≤ ((C * X + Ctrail) / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) :
    T ≤ (((C / L) * M) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (ρ - τ)) ^ k
        + (((Ctrail / L) + 1) * (r0⁻¹ : ℝ) ^ τ) * ((2 : ℝ) ^ (-τ)) ^ k := by
  have hmul : C * X ≤ C * (M * ((2 : ℝ) ^ ρ) ^ k) :=
    mul_le_mul_of_nonneg_left hX hC
  have hnum : C * X + Ctrail ≤ C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail :=
    add_le_add hmul le_rfl
  have hdiv :
      (C * X + Ctrail) / L ≤ (C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L :=
    div_le_div_of_nonneg_right hnum hL.le
  have h2k_nonneg : 0 ≤ (2 : ℝ) ^ (k : ℝ) :=
    le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (k : ℝ))
  have hrk_nonneg : 0 ≤ r0 * (2 : ℝ) ^ (k : ℝ) :=
    mul_nonneg hr0 h2k_nonneg
  have hfactor_nonneg : 0 ≤ ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ) :=
    Real.rpow_nonneg (inv_nonneg.2 hrk_nonneg) τ
  have hmul' :=
    mul_le_mul_of_nonneg_right hdiv hfactor_nonneg
  have hdecomp :
      ((C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L) *
          ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
        =
        ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
            ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
          + ((Ctrail / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) := by
    let Y : ℝ := (r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ
    have :
        ((C * (M * ((2 : ℝ) ^ ρ) ^ k) + Ctrail) / L) * Y
          = ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) * Y
            + ((Ctrail / L) * Y) := by
      ring
    simpa [Y]
  have hpre :
      T ≤ ((C / L) * (M * ((2 : ℝ) ^ ρ) ^ k)) *
            ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)
          + ((Ctrail / L) * ((r0 * (2 : ℝ) ^ (k : ℝ))⁻¹ ^ τ)) :=
    hT.trans (hmul'.trans_eq hdecomp)
  have hA := le_of_eq (dyadic_growth_inv_term_eq C L M r0 ρ τ k hr0)
  have hB := dyadic_trailing_inv_term_le Ctrail L r0 τ k hr0
  exact hpre.trans (by
    simpa [mul_assoc, mul_left_comm, mul_comm] using add_le_add hA hB)
lemma two_geometric_shift_add (A B q qσ : ℝ) (k k0 : ℕ) :
    A * q ^ (k + k0) + B * qσ ^ (k + k0)
      = (A * q ^ k0) * q ^ k + (B * qσ ^ k0) * qσ ^ k := by
  rw [pow_add, pow_add]
  ac_rfl
end Real
end
end
section
noncomputable section
open Filter Topology Set Complex
open scoped BigOperators Topology
namespace Complex.Hadamard
open scoped Real
noncomputable def divisorMassClosedBall₀ (f : ℂ → ℂ) (R : ℝ) : ℝ :=
  Function.locallyFinsuppWithin.massClosedBall₀ (MeromorphicOn.divisor f (Set.univ : Set ℂ)) R
lemma divisorMassClosedBall₀_le_of_growth {f : ℂ → ℂ} {ρ C : ℝ}
    (hf : Differentiable ℂ f)
    (hC : ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ)
    {R : ℝ} (hR : 1 ≤ R) :
    divisorMassClosedBall₀ f R
      ≤ (C * (1 + |2 * R|) ^ ρ + |Real.log ‖meromorphicTrailingCoeffAt f 0‖|) /
          Real.log 2 := by
  simpa [divisorMassClosedBall₀] using
    (Function.locallyFinsuppWithin.massClosedBall₀_divisor_le_of_log_growth
      (f := f) (ρ := ρ) (C := C) hf hC hR)
lemma exists_r0_le_norm_divisorZeroIndex₀_val {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0) :
    ∃ r0 : ℝ, 0 < r0 ∧
      ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖ := by
  classical
  set U : Set ℂ := (Set.univ : Set ℂ)
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have hDnonneg : 0 ≤ D := by
    simpa [D, U] using (Differentiable.divisor_nonneg (f := f) hf)
  have hzero : ∀ p : divisorZeroIndex₀ f U, f (divisorZeroIndex₀_val p) = 0 := by
    intro p
    set z : ℂ := divisorZeroIndex₀_val p
    have hneTop : meromorphicOrderAt f z ≠ ⊤ := by
      have hzAnal : AnalyticAt ℂ f z := hf.analyticAt z
      have hzA : analyticOrderAt f z ≠ ⊤ :=
        analyticOrderAt_ne_top_of_exists_ne_zero (f := f) (hf := hf) hnot (z := z)
      intro htop
      have hm : meromorphicOrderAt f z = (analyticOrderAt f z).map (↑) :=
        hzAnal.meromorphicOrderAt_eq (𝕜 := ℂ)
      cases h : analyticOrderAt f z with
      | top =>
          exact hzA (by simp [h])
      | coe n =>
          have : (analyticOrderAt f z).map (↑) ≠ (⊤ : WithTop ℤ) := by
            simp [h]
          exact this (by simpa [hm] using htop)
    have hmon : MeromorphicOn f U := by
      intro w hw; exact (hf.analyticAt w).meromorphicAt
    have hdiv : MeromorphicOn.divisor f U z = (meromorphicOrderAt f z).untop₀ := by
      simpa [U] using (MeromorphicOn.divisor_apply (f := f) (U := U) (z := z) hmon (by aesop))
    have hDz : MeromorphicOn.divisor f U z ≠ 0 := by
      have hzsup : z ∈ (MeromorphicOn.divisor f U).support := by
        simp [z]
      simpa [Function.mem_support] using hzsup
    have hposZ : (0 : ℤ) < (meromorphicOrderAt f z).untop₀ := by
      have hge0 : 0 ≤ (meromorphicOrderAt f z).untop₀ := by
        have : 0 ≤ MeromorphicOn.divisor f U z := by
          simpa [D, U, z] using hDnonneg z
        simpa [hdiv] using this
      have hne0 : (meromorphicOrderAt f z).untop₀ ≠ 0 := by
        simpa [hdiv] using hDz
      exact lt_of_le_of_ne hge0 (by simpa [eq_comm] using hne0)
    have hpos : (0 : WithTop ℤ) < meromorphicOrderAt f z := by
      have : (0 : WithTop ℤ) < ((meromorphicOrderAt f z).untop₀ : WithTop ℤ) :=
        WithTop.coe_lt_coe.2 hposZ
      simpa [WithTop.coe_untop₀_of_ne_top hneTop] using this
    have htend0 : Tendsto f (𝓝[≠] z) (𝓝 (0 : ℂ)) :=
      tendsto_zero_of_meromorphicOrderAt_pos (f := f) (x := z) hpos
    have hcontz : ContinuousAt f z := (hf z).continuousAt
    have htendz : Tendsto f (𝓝[≠] z) (𝓝 (f z)) :=
      (hcontz.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z))
    exact tendsto_nhds_unique htendz htend0
  by_cases h0 : f 0 = 0
  · have hD0 : D 0 ≠ 0 := by
      have hmero0 : MeromorphicAt f (0 : ℂ) := (hf.analyticAt 0).meromorphicAt
      have hneTop0 : meromorphicOrderAt f (0 : ℂ) ≠ ⊤ := by
        have hA0 : analyticOrderAt f (0 : ℂ) ≠ ⊤ :=
          analyticOrderAt_ne_top_of_exists_ne_zero (f := f) (hf := hf) hnot (z := 0)
        intro htop
        have hm : meromorphicOrderAt f (0 : ℂ) = (analyticOrderAt f (0 : ℂ)).map (↑) :=
          (hf.analyticAt 0).meromorphicOrderAt_eq (𝕜 := ℂ)
        cases h : analyticOrderAt f (0 : ℂ) with
        | top => exact absurd h hA0
        | coe n =>
            have : (analyticOrderAt f (0 : ℂ)).map (↑) ≠ (⊤ : WithTop ℤ) := by
              simp [h]
            exact this (by simpa [hm] using htop)
      have htend0 : Tendsto f (𝓝[≠] (0 : ℂ)) (𝓝 (0 : ℂ)) := by
        have hcont0 : ContinuousAt f (0 : ℂ) := (hf 0).continuousAt
        have : Tendsto f (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by simpa [h0] using hcont0.tendsto
        exact this.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℂ) ≤ 𝓝 (0 : ℂ))
      have hpos0 : (0 : WithTop ℤ) < meromorphicOrderAt f (0 : ℂ) :=
        (tendsto_zero_iff_meromorphicOrderAt_pos hmero0).1 htend0
      have hpos0' : (0 : ℤ) < (meromorphicOrderAt f (0 : ℂ)).untop₀ := by
        have : (0 : WithTop ℤ) < ((meromorphicOrderAt f (0 : ℂ)).untop₀ : WithTop ℤ) := by
          simpa [WithTop.coe_untop₀_of_ne_top hneTop0] using hpos0
        simpa using (WithTop.coe_lt_coe.1 this)
      have hdiv0 : D 0 = (meromorphicOrderAt f (0 : ℂ)).untop₀ := by
        have hmon : MeromorphicOn f U := by
          intro w hw; exact (hf.analyticAt w).meromorphicAt
        simpa [D, U] using
          (MeromorphicOn.divisor_apply (f := f) (U := U) (z := (0 : ℂ))
            hmon (by aesop))
      exact by
        have : (meromorphicOrderAt f (0 : ℂ)).untop₀ ≠ 0 := ne_of_gt hpos0'
        simpa [hdiv0] using this
    have hmem0 : (0 : ℂ) ∈ D.support := by
      simp [Function.mem_support, hD0]
    have hdisc : IsDiscrete D.support := by
      simpa [D] using (D.discreteSupport)
    rcases Metric.exists_ball_inter_eq_singleton_of_mem_discrete hdisc hmem0 with ⟨r0, hr0pos, hr0⟩
    refine ⟨r0, hr0pos, ?_⟩
    intro p
    have hp : divisorZeroIndex₀_val p ∈ D.support := by
      simp [D, divisorZeroIndex₀_val_mem_divisor_support (f := f) (U := U) p]
    have hnotBall : divisorZeroIndex₀_val p ∉ Metric.ball (0 : ℂ) r0 := by
      intro hball
      have : divisorZeroIndex₀_val p ∈ Metric.ball (0 : ℂ) r0 ∩ D.support := ⟨hball, hp⟩
      have : divisorZeroIndex₀_val p ∈ ({(0 : ℂ)} : Set ℂ) := by simp [hr0] at this
      have : divisorZeroIndex₀_val p = 0 := by simp [Set.mem_singleton_iff] at this
      exact (divisorZeroIndex₀_val_ne_zero p) this
    have : r0 ≤ ‖divisorZeroIndex₀_val p‖ := by
      have : ¬ ‖divisorZeroIndex₀_val p‖ < r0 := by
        intro hlt
        exact hnotBall (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
      exact le_of_not_gt this
    exact this
  · have hcont0 : ContinuousAt f (0 : ℂ) := (hf 0).continuousAt
    have hne : ∀ᶠ z in 𝓝 (0 : ℂ), f z ≠ 0 := hcont0.eventually_ne h0
    rcases Metric.mem_nhds_iff.1 hne with ⟨r0, hr0pos, hr0⟩
    refine ⟨r0, hr0pos, ?_⟩
    intro p
    have : ¬ ‖divisorZeroIndex₀_val p‖ < r0 := by
      intro hlt
      have hzball : divisorZeroIndex₀_val p ∈ Metric.ball (0 : ℂ) r0 := by
        simpa [Metric.mem_ball, dist_zero_right] using hlt
      have : f (divisorZeroIndex₀_val p) ≠ 0 := hr0 hzball
      exact this (hzero p)
    exact le_of_not_gt this
open scoped BigOperators
lemma card_ball_le_divisorMassClosedBall₀
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R : ℝ} (hR : 0 < R) :
    (Nat.card {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) // ‖divisorZeroIndex₀_val p‖ ≤ R} : ℝ)
      ≤ divisorMassClosedBall₀ f R := by
  set U : Set ℂ := (Set.univ : Set ℂ)
  set D : Function.locallyFinsuppWithin U ℤ := MeromorphicOn.divisor f U
  have :
      Fintype {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} := by
    have : Finite {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} := by
      have : Metric.closedBall (0 : ℂ) R ⊆ U := by simp [U]
      simpa using (finite_divisorZeroIndex₀_subtype_norm_le (f := f) (U := U) (B := R) this)
    exact Fintype.ofFinite _
  have hDnonneg : 0 ≤ D := by
    simpa [D, U] using (Differentiable.divisor_nonneg (f := f) hf)
  let SR : Finset ℂ :=
    (Function.locallyFinsuppWithin.finiteSupport (Function.locallyFinsuppWithin.toClosedBall R D)
          (isCompact_closedBall (0 : ℂ) |R|)).toFinset
  let S : Finset ℂ := SR.filter fun z : ℂ => z ≠ 0
  let T : Type :=
    Σ z : S, Fin (Int.toNat (D z.1))
  let φ :
      {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} → T := fun p =>
    let z0 : ℂ := divisorZeroIndex₀_val p.1
    have hz0_memSR : z0 ∈ SR := by
      have hz0_norm : ‖z0‖ ≤ |R| := by
        have : ‖z0‖ ≤ R := p.2
        simpa [abs_of_pos hR] using this
      have hz0_support : z0 ∈ (Function.locallyFinsuppWithin.toClosedBall R D).support := by
        have hz0_suppD : z0 ∈ D.support := by
          simp [z0, D]
        exact Function.locallyFinsuppWithin.mem_toClosedBall_support_of_mem_support_of_norm_le_abs
          hz0_suppD hz0_norm
      exact (Set.Finite.mem_toFinset
        (Function.locallyFinsuppWithin.finiteSupport
          (Function.locallyFinsuppWithin.toClosedBall R D)
            (isCompact_closedBall (0 : ℂ) |R|))).2 hz0_support
    have hz0_ne0 : z0 ≠ 0 := divisorZeroIndex₀_val_ne_zero p.1
    have hz0_memS : z0 ∈ S := Finset.mem_filter.2 ⟨hz0_memSR, hz0_ne0⟩
    ⟨⟨z0, hz0_memS⟩, by
        simpa [z0, divisorZeroIndex₀_val, D] using p.1.1.2⟩
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have hσ := (Sigma.mk.inj_iff).1 hpq
    have hzS : (φ p).1 = (φ q).1 := hσ.1
    have hz : divisorZeroIndex₀_val p.1 = divisorZeroIndex₀_val q.1 := by
      simpa [φ] using congrArg Subtype.val hzS
    apply Subtype.ext
    apply Subtype.ext
    apply Sigma.ext
    · exact hz
    · simpa [φ] using hσ.2
  have hcard_le :
      Fintype.card {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} ≤ Fintype.card T :=
    Fintype.card_le_of_injective φ hφ_inj
  have hT_card :
      (Fintype.card T : ℝ) =
        (S.sum fun z : ℂ => (Int.toNat (D z) : ℝ)) := by
    have hNat :
        Fintype.card T = ∑ z : S, Int.toNat (D z.1) := by
      have h1 :
          Fintype.card T = ∑ z : S, Fintype.card (Fin (Int.toNat (D z.1))) := by
        change Fintype.card (Sigma (fun z : S => Fin (Int.toNat (D z.1))))
            = ∑ z : S, Fintype.card (Fin (Int.toNat (D z.1)))
        exact (Fintype.card_sigma (ι := S) (α := fun z : S => Fin (Int.toNat (D z.1))))
      simpa using h1
    have hR :
        (Fintype.card T : ℝ) = ∑ z : S, (Int.toNat (D z.1) : ℝ) := by
      exact_mod_cast hNat
    have hR' :
        (Fintype.card T : ℝ) = S.attach.sum (fun z : S => (Int.toNat (D z.1) : ℝ)) := by
      simpa [Finset.univ_eq_attach] using hR
    calc
      (Fintype.card T : ℝ) = S.attach.sum (fun z : S => (Int.toNat (D z.1) : ℝ)) := hR'
      _ = S.sum (fun z : ℂ => (Int.toNat (D z) : ℝ)) := by
            simpa using (Finset.sum_attach (s := S) (f := fun z : ℂ => (Int.toNat (D z) : ℝ)))
  have htoNat_le : ∀ z ∈ S, (Int.toNat (D z) : ℝ) ≤ (D z : ℝ) := by
    intro z hz
    have hDz_nonneg : 0 ≤ D z := by simpa [D] using hDnonneg z
    have hEqZ : ((Int.toNat (D z) : ℕ) : ℤ) = D z := by
      simpa using (Int.toNat_of_nonneg hDz_nonneg)
    have hEqR : (Int.toNat (D z) : ℝ) = (D z : ℝ) := by
      exact_mod_cast hEqZ
    exact le_of_eq hEqR
  calc
    (Nat.card {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} : ℝ)
        = (Fintype.card {p : divisorZeroIndex₀ f U // ‖divisorZeroIndex₀_val p‖ ≤ R} : ℝ) := by
          simp [Nat.card_eq_fintype_card]
    _ ≤ (Fintype.card T : ℝ) := by exact_mod_cast hcard_le
    _ = S.sum (fun z : ℂ => (Int.toNat (D z) : ℝ)) := hT_card
    _ ≤ S.sum (fun z : ℂ => (D z : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro z hz
      exact htoNat_le z hz
    _ = divisorMassClosedBall₀ f R := by
      rfl
lemma card_subtype_le_divisorMassClosedBall₀_of_norm_le
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ))} [Fintype s]
    {R : ℝ} (hR : 0 < R) (hs : ∀ p : s, ‖divisorZeroIndex₀_val p.1‖ ≤ R) :
    (Fintype.card s : ℝ) ≤ divisorMassClosedBall₀ f R := by
  let Aball : Type :=
    {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) // ‖divisorZeroIndex₀_val p‖ ≤ R}
  have : Fintype Aball := by
    have : Finite Aball := by
      have : Metric.closedBall (0 : ℂ) R ⊆ (Set.univ : Set ℂ) := by simp
      simpa [Aball] using
        (finite_divisorZeroIndex₀_subtype_norm_le (f := f) (U := (Set.univ : Set ℂ))
          (B := R) this)
    exact Fintype.ofFinite _
  have hinj : Function.Injective (fun p : s => (⟨p.1, hs p⟩ : Aball)) := by
    intro p q hpq
    apply Subtype.ext
    exact congrArg (fun x : Aball => x.1) hpq
  have hcard_le : Fintype.card s ≤ Fintype.card Aball :=
    Fintype.card_le_of_injective _ hinj
  have hAball : (Nat.card Aball : ℝ) ≤ divisorMassClosedBall₀ f R := by
    simpa [Aball] using card_ball_le_divisorMassClosedBall₀ (f := f) hf hR
  calc
    (Fintype.card s : ℝ) ≤ (Fintype.card Aball : ℝ) := by exact_mod_cast hcard_le
    _ = (Nat.card Aball : ℝ) := by simp [Nat.card_eq_fintype_card]
    _ ≤ divisorMassClosedBall₀ f R := hAball
lemma divisorZeroIndex₀_dyadicShell_upper_bound
    {f : ℂ → ℂ} {r0 : ℝ}
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖)
    {k : ℕ} {p : divisorZeroIndex₀ f (Set.univ : Set ℂ)}
    (hp : ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k) :
    ‖divisorZeroIndex₀_val p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1) := by
  exact Real.dyadicShell_upper_bound (r0 := r0) (x := ‖divisorZeroIndex₀_val p‖)
    hr0pos (hr0 p) hp
lemma divisorZeroIndex₀_dyadicShell_lower_bound
    {f : ℂ → ℂ} {r0 : ℝ}
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖)
    {k : ℕ} {p : divisorZeroIndex₀ f (Set.univ : Set ℂ)}
    (hp : ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k) :
    r0 * (2 : ℝ) ^ (k : ℝ) ≤ ‖divisorZeroIndex₀_val p‖ := by
  exact Real.dyadicShell_lower_bound (r0 := r0) (x := ‖divisorZeroIndex₀_val p‖)
    hr0pos (hr0 p) hp
lemma finite_divisorZeroIndex₀_dyadicShell
    {f : ℂ → ℂ} {r0 : ℝ}
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), r0 ≤ ‖divisorZeroIndex₀_val p‖)
    (k : ℕ) :
    ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
      ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k} : Set _).Finite := by
  have hsub :
      {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
        ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊ = k} ⊆
        {p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
          ‖divisorZeroIndex₀_val p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)} := by
    intro p hp
    exact divisorZeroIndex₀_dyadicShell_upper_bound hr0pos hr0 hp
  have hfin :
      ({p : divisorZeroIndex₀ f (Set.univ : Set ℂ) |
        ‖divisorZeroIndex₀_val p‖ ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)} : Set _).Finite := by
    have :
        Metric.closedBall (0 : ℂ) (r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) ⊆
          (Set.univ : Set ℂ) := by
      simp
    simpa using
      (divisorZeroIndex₀_norm_le_finite (f := f) (U := (Set.univ : Set ℂ))
        (B := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) this)
  exact hfin.subset hsub
lemma tsum_divisorZeroIndex₀_dyadicShell_inv_rpow_le_geometric_of_growth
    {f : ℂ → ℂ} {ρ τ r0 Cgrow : ℝ}
    (hρ : 0 ≤ ρ) (hτpos : 0 < τ) (hf : Differentiable ℂ f)
    (hCgrow_pos : 0 < Cgrow)
    (hCgrow : ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ Cgrow * (1 + ‖z‖) ^ ρ)
    (hr0pos : 0 < r0)
    (hr0 : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
      r0 ≤ ‖divisorZeroIndex₀_val p‖)
    (k : ℕ) (hk_ge_one : 1 ≤ r0 * (2 : ℝ) ^ ((k : ℝ) + 1)) :
    let kfun : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℕ :=
      fun p => ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊
    let S : Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) := {p | kfun p = k}
    let Ctrail : ℝ := |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let A : ℝ := ((Cgrow / Real.log 2) * (1 + 4 * r0) ^ ρ) * (r0⁻¹) ^ τ
    let B : ℝ := ((Ctrail / Real.log 2) + 1) * (r0⁻¹) ^ τ
    let q : ℝ := (2 : ℝ) ^ (ρ - τ)
    let qσ : ℝ := (2 : ℝ) ^ (-τ)
    (∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ) ≤ A * q ^ k + B * qσ ^ k := by
  classical
  intro kfun S Ctrail A B q qσ
  let rk : ℝ := r0 * (2 : ℝ) ^ (k : ℝ)
  let Rk : ℝ := r0 * (2 : ℝ) ^ ((k : ℝ) + 1)
  have hrk_pos : 0 < rk := mul_pos hr0pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hrk0 : 0 ≤ rk := le_of_lt hrk_pos
  have : Finite S := by
    simpa [S, kfun] using (finite_divisorZeroIndex₀_dyadicShell
      (f := f) hr0pos hr0 k).to_subtype
  have : Fintype S := Fintype.ofFinite S
  have hk_upper : ∀ p : S, ‖divisorZeroIndex₀_val p.1‖ ≤ Rk := by
    intro p
    have hk' : kfun p.1 = k := p.2
    simpa [Rk, kfun] using
      divisorZeroIndex₀_dyadicShell_upper_bound (f := f) hr0pos hr0 hk'
  have hk_lower : ∀ p : S, rk ≤ ‖divisorZeroIndex₀_val p.1‖ := by
    intro p
    have hk' : kfun p.1 = k := p.2
    simpa [rk, kfun] using
      divisorZeroIndex₀_dyadicShell_lower_bound (f := f) hr0pos hr0 hk'
  have htsum_le :
      (∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ)
        ≤ (Fintype.card S : ℝ) * (rk⁻¹ ^ τ) := by
    exact Real.tsum_inv_rpow_le_card_mul_of_lower_bound
      (a := fun p : S => ‖divisorZeroIndex₀_val p.1‖)
      hrk_pos hτpos (fun _ => norm_nonneg _) hk_lower
  have hmass_le_growth :
      divisorMassClosedBall₀ f Rk
        ≤ (Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2) := by
    simpa [Ctrail, Rk] using
      (divisorMassClosedBall₀_le_of_growth (f := f) (ρ := ρ) (C := Cgrow) hf hCgrow
        (R := Rk) hk_ge_one)
  have hcard_le_mass :
      (Fintype.card S : ℝ) ≤ divisorMassClosedBall₀ f Rk := by
    have hRk_pos : 0 < Rk := lt_of_lt_of_le (by norm_num) hk_ge_one
    exact card_subtype_le_divisorMassClosedBall₀_of_norm_le (f := f) hf hRk_pos hk_upper
  have htsum' :
      (∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ)
        ≤ ((Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2)) * (rk⁻¹ ^ τ) := by
    have hcard_le_growth :
        (Fintype.card S : ℝ) ≤
          (Cgrow * (1 + |2 * Rk|) ^ ρ + Ctrail) / (Real.log 2) :=
      le_trans hcard_le_mass hmass_le_growth
    exact le_trans htsum_le <|
      mul_le_mul_of_nonneg_right hcard_le_growth (Real.rpow_nonneg (inv_nonneg.2 hrk0) τ)
  have hpow_bound :
      (1 + |2 * Rk|) ^ ρ ≤ (1 + 4 * r0) ^ ρ * ((2 : ℝ) ^ ρ) ^ k := by
    simpa [Rk] using
      Real.one_add_abs_two_mul_dyadicRadius_rpow_le (r0 := r0) (ρ := ρ) k hr0pos hρ
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simpa [A, B, q, qσ, rk, Ctrail, mul_assoc, mul_left_comm, mul_comm] using
    Real.dyadic_growth_mass_mul_inv_le_geometric
      (C := Cgrow) (L := Real.log 2) (M := (1 + 4 * r0) ^ ρ)
      (X := (1 + |2 * Rk|) ^ ρ)
      (T := ∑' p : S, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ)
      (Ctrail := Ctrail) (r0 := r0) (ρ := ρ) (τ := τ) (k := k)
      hlog2pos hCgrow_pos.le hr0pos.le hpow_bound
      (by simpa [rk] using htsum')
theorem summable_norm_inv_rpow_divisorZeroIndex₀_of_growth {f : ℂ → ℂ} {ρ τ : ℝ}
    (hρ : 0 ≤ ρ) (hτ : ρ < τ) (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) := by
  rcases hgrowth with ⟨Cgrow, hCgrow_pos, hCgrow⟩
  have hτpos : 0 < τ := lt_of_le_of_lt hρ hτ
  rcases exists_r0_le_norm_divisorZeroIndex₀_val (f := f) hf hnot with ⟨r0, hr0pos, hr0⟩
  have hr0ne : (r0 : ℝ) ≠ 0 := ne_of_gt hr0pos
  let kfun : divisorZeroIndex₀ f (Set.univ : Set ℂ) → ℕ :=
    fun p => ⌊Real.logb 2 (‖divisorZeroIndex₀_val p‖ / r0)⌋₊
  let S : ℕ → Set (divisorZeroIndex₀ f (Set.univ : Set ℂ)) :=
    fun k => {p | kfun p = k}
  have hS : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ∃! k : ℕ, p ∈ S k := by
    intro p
    refine ⟨kfun p, ?_, ?_⟩
    · simp [S]
    · intro k hk
      simpa [S] using hk.symm
  have hnonneg : 0 ≤ fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by
    intro p
    exact Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
  have hSk_summable : ∀ k : ℕ, Summable fun p : S k => ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
    intro k
    have : Finite (S k) := by
      simpa [S, kfun] using (finite_divisorZeroIndex₀_dyadicShell
        (f := f) hr0pos hr0 k).to_subtype
    exact Summable.of_finite
  have hshell_summable :
      Summable fun k : ℕ => ∑' p : S k, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
    let q : ℝ := (2 : ℝ) ^ (ρ - τ)
    let qσ : ℝ := (2 : ℝ) ^ (-τ)
    have hq_nonneg : 0 ≤ q := le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
    have hq_lt_one : q < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (x := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
        (sub_neg.2 hτ)
    have hqσ_nonneg : 0 ≤ qσ := le_of_lt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)
    have hqσ_lt_one : qσ < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (x := (2 : ℝ)) (by norm_num : (1 : ℝ) < 2)
        (by simpa using (neg_neg_of_pos hτpos))
    have hgeom_q : Summable (fun k : ℕ => q ^ k) :=
      summable_geometric_of_lt_one hq_nonneg hq_lt_one
    have hgeom_qσ : Summable (fun k : ℕ => qσ ^ k) :=
      summable_geometric_of_lt_one hqσ_nonneg hqσ_lt_one
    let Ctrail : ℝ := |Real.log ‖meromorphicTrailingCoeffAt f 0‖|
    let A : ℝ := ((Cgrow / Real.log 2) * (1 + 4 * r0) ^ ρ) * (r0⁻¹) ^ τ
    let B : ℝ := ((Ctrail / Real.log 2) + 1) * (r0⁻¹) ^ τ
    rcases Real.exists_nat_le_two_pow (1 / r0) with ⟨k0, hk0⟩
    let A0 : ℝ := A * q ^ k0
    let B0 : ℝ := B * qσ ^ k0
    have hmajor : Summable (fun k : ℕ => A0 * q ^ k + B0 * qσ ^ k) :=
      (hgeom_q.mul_left A0).add (hgeom_qσ.mul_left B0)
    have hshell_summable_shift :
        Summable fun k : ℕ => ∑' p : S (k + k0), ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
      refine hmajor.of_nonneg_of_le
        (fun k => by
          have : ∀ p : S (k + k0), 0 ≤ ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ := by
            intro p; exact Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
          exact tsum_nonneg this)
        (fun k => by
          let kk : ℕ := k + k0
          let Rk : ℝ := r0 * (2 : ℝ) ^ ((kk : ℝ) + 1)
          have hRk_ge_one : (1 : ℝ) ≤ Rk := by
            have hkk : k0 ≤ kk + 1 := by
              simp [kk, Nat.add_assoc, Nat.add_comm]
            simpa [Rk] using
              Real.one_le_dyadicRadius_succ_of_inv_le_two_pow hr0pos hk0 hkk
          have hmain :
              (∑' p : S kk, ‖divisorZeroIndex₀_val p.1‖⁻¹ ^ τ) ≤ A * q ^ kk + B * qσ ^ kk := by
            simpa [S, kfun, Ctrail, A, B, q, qσ] using
              tsum_divisorZeroIndex₀_dyadicShell_inv_rpow_le_geometric_of_growth
                (f := f) (ρ := ρ) (τ := τ) hρ hτpos hf hCgrow_pos hCgrow hr0pos hr0 kk hRk_ge_one
          have : A * q ^ kk + B * qσ ^ kk = A0 * q ^ k + B0 * qσ ^ k := by
            simpa [A0, B0, kk] using Real.two_geometric_shift_add A B q qσ k k0
          simpa [kk] using (hmain.trans_eq this)
        )
    exact (summable_nat_add_iff k0).1 hshell_summable_shift
  have hpart :=
    (summable_partition (f := fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
        ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) hnonneg (s := S) hS)
  exact (hpart.2 ⟨hSk_summable, hshell_summable⟩)
theorem summable_norm_inv_pow_divisorZeroIndex₀_of_growth {f : ℂ → ℂ} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hf : Differentiable ℂ f) (hnot : ∃ z : ℂ, f z ≠ 0)
    (hgrowth : ∃ C > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C * (1 + ‖z‖) ^ ρ) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (Nat.floor ρ + 1)) := by
  have hτ : ρ < (Nat.floor ρ + 1 : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using (Nat.lt_floor_add_one (a := ρ))
  have hs :=
    summable_norm_inv_rpow_divisorZeroIndex₀_of_growth (f := f) (ρ := ρ)
      (τ := (Nat.floor ρ + 1 : ℝ)) hρ hτ hf hnot hgrowth
  exact hs.congr fun p => by
    have hcast : ((Nat.floor ρ : ℝ) + 1) = ((Nat.floor ρ + 1 : ℕ) : ℝ) := by
      norm_num
    rw [hcast, Real.rpow_natCast]
end Complex.Hadamard
end
end
section
noncomputable section
open scoped BigOperators
open Filter Finset Real Topology
lemma Finset.prod_le_exp_sum {α : Type} (s : Finset α) (a : α → ℝ) (b : α → ℝ)
    (ha : ∀ x ∈ s, 0 ≤ a x) (hab : ∀ x ∈ s, a x ≤ Real.exp (b x)) :
    (∏ x ∈ s, a x) ≤ Real.exp (∑ x ∈ s, b x) := by
  calc
    (∏ x ∈ s, a x) ≤ ∏ x ∈ s, Real.exp (b x) := Finset.prod_le_prod ha hab
    _ = Real.exp (∑ x ∈ s, b x) := by
      simpa using (Real.exp_sum (s := s) (f := b)).symm
lemma hasProd_le_of_prod_le_exp {α : Type} {f : α → ℝ} {a : ℝ}
    (hf : HasProd f a (SummationFilter.unconditional α))
    {B : ℝ} (hB : ∀ s : Finset α, (∏ x ∈ s, f x) ≤ Real.exp B) :
    a ≤ Real.exp B :=
  hasProd_le_of_prod_le (L := (SummationFilter.unconditional α)) hf hB
end
end
section
noncomputable section
open Set Filter Asymptotics
open scoped Topology BigOperators
namespace Complex.Hadamard
def EntireOfOrderAtMost (ρ : ℝ) (f : ℂ → ℂ) : Prop :=
    Differentiable ℂ f ∧ ∀ ε : ℝ, 0 < ε →
  ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε))
namespace EntireOfOrderAtMost
theorem differentiable {ρ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f) :
    Differentiable ℂ f :=
  h.1
theorem exists_bound {ρ ε : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f)
    (hε : 0 < ε) :
    ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (ρ + ε)) :=
  h.2 ε hε
theorem exists_log_growth {ρ τ : ℝ} {f : ℂ → ℂ} (h : EntireOfOrderAtMost ρ f)
    (hτ : ρ < τ) (hτ_nonneg : 0 ≤ τ) :
    ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ := by
  rcases h.exists_bound (sub_pos.2 hτ) with ⟨C, hCpos, hC⟩
  have hnorm : ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ) := by
    intro z
    simpa [sub_add_cancel] using (hC z)
  exact Real.log_growth_of_norm_le_exp_mul_rpow (f := f)
    (r := fun z : ℂ => 1 + ‖z‖) hCpos hτ_nonneg
    (fun z => by linarith [norm_nonneg z]) hnorm
theorem summable_norm_inv_pow_divisorZeroIndex₀ {ρ : ℝ} {f : ℂ → ℂ}
    (h : EntireOfOrderAtMost ρ f) (hρ : 0 ≤ ρ) (hnot : ∃ z : ℂ, f z ≠ 0) :
    Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (Nat.floor ρ + 1)) := by
  rcases Real.exists_between_self_and_floor_add_one_same_floor hρ with
    ⟨τ, hτ, _hτ_lt, hτ_nonneg, hfloorτ⟩
  have hgrowthτ :
      ∃ C' > 0, ∀ z : ℂ, Real.log (1 + ‖f z‖) ≤ C' * (1 + ‖z‖) ^ τ :=
    h.exists_log_growth hτ hτ_nonneg
  have hsummable :=
    summable_norm_inv_pow_divisorZeroIndex₀_of_growth
      (f := f) (ρ := τ) hτ_nonneg h.differentiable hnot hgrowthτ
  simpa [hfloorτ] using hsummable
end EntireOfOrderAtMost
end Complex.Hadamard
end
end
section
namespace Erdos985.Analytic.HadamardAux
open Complex.Hadamard
variable {f : ℂ → ℂ}
lemma val_isZero (hf : Differentiable ℂ f) (p : divisorZeroIndex₀ f Set.univ) :
    f (divisorZeroIndex₀_val p) = 0 := by
  have h := divisorZeroIndex₀_val_mem_divisor_support p
  rw [divisor_univ_eq_analyticOrderNatAt_int hf] at h
  exact apply_eq_zero_of_analyticOrderNatAt_ne_zero (by exact_mod_cast h)
noncomputable def zeroProj (hf : Differentiable ℂ f) (p : divisorZeroIndex₀ f Set.univ) :
    {ρ : ℂ // f ρ = 0} :=
  ⟨divisorZeroIndex₀_val p, val_isZero hf p⟩
lemma hasSum_weighted {E : Type*} [NormedAddCommGroup E]
    (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0) (g : ℂ → E) {a : E}
    (h : HasSum (fun p : divisorZeroIndex₀ f Set.univ => g (divisorZeroIndex₀_val p)) a) :
    HasSum (fun ρ : {ρ : ℂ // f ρ = 0} => analyticOrderNatAt f ρ • g ρ) a := by
  classical
  set π := zeroProj hf
  have h' := (Equiv.sigmaFiberEquiv π).hasSum_iff.mpr h
  refine h'.sigma fun ρ => ?_
  have hiff : ∀ p, π p = ρ ↔ p ∈ divisorZeroIndex₀_fiberFinset f (ρ : ℂ) := by
    intro p
    rw [mem_divisorZeroIndex₀_fiberFinset]
    simp [π, zeroProj, Subtype.ext_iff]
  let _ : Fintype {p // π p = ρ} :=
    Fintype.subtype (divisorZeroIndex₀_fiberFinset f (ρ : ℂ)) (fun p => (hiff p).symm)
  have hρ0 : (ρ : ℂ) ≠ 0 := fun h0 => hf0 (by simpa [h0] using ρ.2)
  have hcard : Fintype.card {p // π p = ρ} = analyticOrderNatAt f ρ := by
    rw [← divisorZeroIndex₀_fiberFinset_card_eq_analyticOrderNatAt hf hρ0]
    exact Fintype.card_of_subtype _ (fun p => (hiff p).symm)
  have hc : ∀ c : {p // π p = ρ},
      g (divisorZeroIndex₀_val ((Equiv.sigmaFiberEquiv π) ⟨ρ, c⟩)) = g ρ := by
    intro c
    have : divisorZeroIndex₀_val c.1 = ρ := congrArg Subtype.val c.2
    simp [Equiv.sigmaFiberEquiv_apply, this]
  simp only [Function.comp_def, hc]
  rw [← hcard]
  convert hasSum_fintype (fun _ : {p // π p = ρ} => g ρ) using 1
  simp
lemma entireOfOrderAtMost_one (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hgrowth : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ * Real.log (‖z‖ + 2))) :
    EntireOfOrderAtMost 1 f := by
  obtain ⟨C, hC⟩ := hgrowth
  have hCpos : 0 < C := by
    have h0 := hC 0
    simp only [norm_zero, mul_zero, zero_mul, Real.exp_zero, mul_one] at h0
    exact lt_of_lt_of_le (norm_pos_iff.2 hf0) h0
  refine ⟨hf, fun ε hε => ?_⟩
  refine ⟨|Real.log C| + C * (1 + 1 / ε) + 1, by positivity, fun z => ?_⟩
  set r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  have h1 : 1 ≤ 1 + r := by linarith
  set Y := (1 + r) ^ ((1 : ℝ) + ε)
  have hA : 1 + r ≤ Y := Real.self_le_rpow_of_one_le h1 (by linarith)
  have hB : 1 ≤ Y := le_trans h1 hA
  have hlog : Real.log (r + 2) ≤ 1 + (1 + r) ^ ε / ε := by
    have h4 : Real.log (r + 2) ≤ Real.log 2 + Real.log (1 + r) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by nlinarith)
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 1 + r) hε
    linarith
  have hmul : (1 + r) * (1 + r) ^ ε = Y := by
    simp only [Y]
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  have e1 : Real.log C ≤ |Real.log C| * Y :=
    le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) hB)
  have e2 : C * r * Real.log (r + 2) ≤ C * (1 + 1 / ε) * Y := by
    calc C * r * Real.log (r + 2) ≤ C * (1 + r) * (1 + (1 + r) ^ ε / ε) := by
          gcongr
          · exact Real.log_nonneg (by linarith)
          · linarith
      _ = C * ((1 + r) + ((1 + r) * (1 + r) ^ ε) / ε) := by ring
      _ = C * ((1 + r) + Y / ε) := by rw [hmul]
      _ ≤ C * (Y + Y / ε) := by gcongr
      _ = C * (1 + 1 / ε) * Y := by ring
  calc ‖f z‖ ≤ C * Real.exp (C * r * Real.log (r + 2)) := hC z
    _ = Real.exp (Real.log C + C * r * Real.log (r + 2)) := by
      rw [Real.exp_add, Real.exp_log hCpos]
    _ ≤ Real.exp ((|Real.log C| + C * (1 + 1 / ε) + 1) * Y) := by
      gcongr
      have : (|Real.log C| + C * (1 + 1 / ε) + 1) * Y
          = |Real.log C| * Y + C * (1 + 1 / ε) * Y + Y := by ring
      rw [this]
      linarith
end Erdos985.Analytic.HadamardAux
end
section
open Complex Metric Real ValueDistribution Filter Topology
namespace Complex.Hadamard

lemma circleAverage_abs_log_norm_le {f G H : ℂ → ℂ} {C τ R : ℝ}
    (hf : Differentiable ℂ f) (hG : Differentiable ℂ G) (hH : Differentiable ℂ H)
    (hH0 : ∀ z, H z ≠ 0) (hfac : ∀ z, f z = H z * G z) (hG0 : G 0 ≠ 0) (hC : 0 ≤ C)
    (hfb : ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ))
    (hGb : ∀ z, ‖G z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ)) (hR : 1 ≤ R) :
    circleAverage (fun z => |Real.log ‖H z‖|) 0 R
      ≤ 4 * C * (1 + R) ^ τ - 2 * Real.log ‖G 0‖ - Real.log ‖H 0‖ := by
  have hR0 : R ≠ 0 := by linarith
  have hRabs : |R| = R := abs_of_pos (by linarith)
  have mer : ∀ g : ℂ → ℂ, Differentiable ℂ g → Meromorphic g :=
    fun g hg z => (hg.analyticAt z).meromorphicAt
  have hu : CircleIntegrable (fun z => Real.log ‖H z‖) 0 R :=
    MeromorphicOn.circleIntegrable_log_norm fun z _ => mer H hH z
  have hp : CircleIntegrable (fun z => log⁺ ‖H z‖) 0 R :=
    MeromorphicOn.circleIntegrable_posLog_norm fun z _ => mer H hH z
  have hB : 0 ≤ C * (1 + R) ^ τ := mul_nonneg hC (Real.rpow_nonneg (by linarith) _)
  have hprox : ∀ g : ℂ → ℂ, Differentiable ℂ g →
      (∀ z, ‖g z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ)) → proximity g ⊤ R ≤ C * (1 + R) ^ τ := by
    intro g hg hgb
    rw [proximity_top]
    refine circleAverage_mono_on_of_le_circle
      (MeromorphicOn.circleIntegrable_posLog_norm fun z _ => mer g hg z) fun z hz => ?_
    have hz' : ‖z‖ = R := by simpa [hRabs] using hz
    rw [posLog_apply]
    refine max_le hB ?_
    rcases eq_or_ne (‖g z‖) 0 with h0 | h0
    · rw [h0, Real.log_zero]; exact hB
    · rw [← hz']
      exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).2 (hgb z)
  have hGne : ∀ z, meromorphicOrderAt G z ≠ ⊤ := by
    have h : MeromorphicOn G Set.univ := fun z _ => mer G hG z
    have h0 : meromorphicOrderAt G 0 ≠ ⊤ := by
      rw [(hG.analyticAt 0).meromorphicOrderAt_eq]
      simp [(hG.analyticAt 0).analyticOrderAt_eq_zero.2 hG0]
    intro z
    exact (h.exists_meromorphicOrderAt_ne_top_iff_forall
      isConnected_univ).1 ⟨⟨0, trivial⟩, h0⟩ ⟨z, trivial⟩
  have hcod : H =ᶠ[codiscrete ℂ] f * G⁻¹ := by
    have h := MeromorphicAt.MeromorphicOn.codiscreteWithin_setOfPred_ne_zero (U := Set.univ)
      (fun z _ => mer G hG z) fun u _ => hGne u
    filter_upwards [h] with z hz
    simp [hfac z, hz]
  have hJ : Real.log ‖G 0‖ ≤ circleAverage (fun z => Real.log ‖G z‖) 0 R := by
    have h1 := Function.locallyFinsuppWithin.logCounting_divisor_eq_circleAverage_sub_const
      (mer G hG) hR0
    have h2 := Function.locallyFinsuppWithin.logCounting_nonneg
      (MeromorphicOn.AnalyticOnNhd.divisor_nonneg
        (hG.differentiableOn.analyticOnNhd isOpen_univ)) hR
    rw [(hG.analyticAt 0).meromorphicTrailingCoeffAt_of_ne_zero hG0] at h1
    linarith
  have hinv : proximity G⁻¹ ⊤ R = proximity G ⊤ R - circleAverage (fun z => Real.log ‖G z‖) 0 R := by
    have := congrFun (proximity_sub_proximity_inv_eq_circleAverage (mer G hG)) R
    simp only [Pi.sub_apply] at this
    linarith
  have hH1 : circleAverage (fun z => log⁺ ‖H z‖) 0 R ≤ 2 * (C * (1 + R) ^ τ) - Real.log ‖G 0‖ := by
    have h1 : circleAverage (fun z => log⁺ ‖H z‖) 0 R = proximity H ⊤ R := by rw [proximity_top]
    rw [h1, proximity_congr_codiscrete hcod hR0]
    have h2 := proximity_mul_top_le (mer f hf) (mer G hG).inv R
    simp only [Pi.add_apply] at h2
    linarith [hprox f hf hfb, hprox G hG hGb]
  have hH2 : circleAverage (fun z => Real.log ‖H z‖) 0 R = Real.log ‖H 0‖ :=
    AnalyticOnNhd.circleAverage_log_norm_of_ne_zero
      (fun z _ => hH.analyticAt z) (fun z _ => hH0 z)
  have habs : (fun z => |Real.log ‖H z‖|)
      = (2 : ℝ) • (fun z => log⁺ ‖H z‖) - fun z => Real.log ‖H z‖ := by
    funext z
    have := half_mul_log_add_log_abs (x := ‖H z‖)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  rw [habs, circleAverage_sub (CircleIntegrable.const_smul hp) hu, circleAverage_smul, hH2, smul_eq_mul]
  linarith

lemma deriv_eq_circleAverage_mul {H : ℂ → ℂ} {R : ℝ} {w : ℂ}
    (hH : Differentiable ℂ H) (hH0 : ∀ z, H z ≠ 0) (hw : w ∈ ball (0 : ℂ) R) :
    deriv H w = circleAverage (fun ζ => (2 * ζ / (ζ - w) ^ 2) • ((Real.log ‖H ζ‖ : ℝ) : ℂ)) 0 R
      * H w := by
  have hRpos : 0 < R := pos_of_mem_ball hw
  set u : ℂ → ℝ := fun z => Real.log ‖H z‖ with hu_def
  have hu : CircleIntegrable u 0 R :=
    MeromorphicOn.circleIntegrable_log_norm fun z _ => (hH.analyticAt z).meromorphicAt
  have huc : CircleIntegrable (fun ζ => (u ζ : ℂ)) 0 R := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hu ⊢
    exact Complex.ofRealCLM.integrable_comp hu
  have hharm : InnerProductSpace.HarmonicOnNhd u (closedBall 0 R) :=
    fun x _ => (hH.analyticAt x).harmonicAt_log_norm (hH0 x)
  set F : ℂ → ℂ := fun w => circleAverage (fun ζ => herglotzRieszKernel 0 w ζ • (u ζ : ℂ)) 0 R
  have hRe : ∀ v ∈ ball (0 : ℂ) R, (F v).re = u v := fun v hv => by
    rw [re_circleAverage_herglotzRieszKernel_smul hu hv]
    exact hharm.circleAverage_re_herglotzRieszKernel_smul hv
  have hFd : ∀ v ∈ ball (0 : ℂ) R, HasDerivAt F
      (circleAverage (fun ζ => (2 * ζ / (ζ - v) ^ 2) • (u ζ : ℂ)) 0 R) v :=
    fun v hv => hasDerivAt_circleAverage_herglotzRieszKernel_smul huc hv
  set q : ℂ → ℂ := fun v => H v * cexp (-F v)
  have hqd : ∀ v ∈ ball (0 : ℂ) R, HasDerivAt q (deriv H v * cexp (-F v) + H v * (cexp (-F v) *
      -circleAverage (fun ζ => (2 * ζ / (ζ - v) ^ 2) • (u ζ : ℂ)) 0 R)) v :=
    fun v hv => (hH v).hasDerivAt.mul (hFd v hv).neg.cexp
  have hqn : ∀ v ∈ ball (0 : ℂ) R, ‖q v‖ = 1 := fun v hv => by
    simp only [q, norm_mul, Complex.norm_exp, neg_re, hRe v hv, hu_def, Real.exp_neg,
      Real.exp_log (norm_pos_iff.2 (hH0 v))]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.2 (hH0 v))
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) R).isPreconnected
    isOpen_ball (fun v hv => (hqd v hv).differentiableAt.differentiableWithinAt) hw
    (fun v hv => by simp [hqn v hv, hqn w hw])
  have hd0 : deriv q w = 0 := by
    rw [(hconst.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)).deriv_eq]
    exact deriv_const w (q w)
  rw [(hqd w hw).deriv] at hd0
  have he := Complex.exp_ne_zero (-F w)
  have : (deriv H w - H w * circleAverage (fun ζ => (2 * ζ / (ζ - w) ^ 2) • (u ζ : ℂ)) 0 R)
      * cexp (-F w) = 0 := by linear_combination hd0
  rcases mul_eq_zero.1 this with h | h
  · linear_combination h
  · exact absurd h he

theorem exists_deriv_eq_const_mul_of_growth {f G H : ℂ → ℂ} {C τ : ℝ}
    (hf : Differentiable ℂ f) (hG : Differentiable ℂ G) (hH : Differentiable ℂ H)
    (hH0 : ∀ z, H z ≠ 0) (hfac : ∀ z, f z = H z * G z) (hG0 : G 0 ≠ 0) (hC : 0 ≤ C)
    (hτ0 : 0 ≤ τ) (hτ : τ < 2)
    (hfb : ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ))
    (hGb : ∀ z, ‖G z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ τ)) :
    ∃ b : ℂ, ∀ z, deriv H z = b * H z := by
  set L : ℂ → ℂ := fun z => deriv H z / H z
  have hL : Differentiable ℂ L := fun z =>
    ((hH.analyticAt z).deriv.differentiableAt).div (hH z) (hH0 z)
  set c0 : ℝ := -2 * Real.log ‖G 0‖ - Real.log ‖H 0‖
  set K : ℝ := 4 * C * 2 ^ τ + |c0|
  have hK : 0 ≤ K := by positivity
  have hLb : ∀ R : ℝ, 1 ≤ R → ∀ z : ℂ, ‖z‖ ≤ R / 2 → ‖L z‖ ≤ 8 / R * (K * R ^ τ) := by
    intro R hR z hz
    have hR0 : 0 < R := by linarith
    have hzb : z ∈ ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
    have hu : CircleIntegrable (fun z => Real.log ‖H z‖) 0 R :=
      MeromorphicOn.circleIntegrable_log_norm fun z _ => (hH.analyticAt z).meromorphicAt
    have hA := circleAverage_abs_log_norm_le hf hG hH hH0 hfac hG0 hC hfb hGb hR
    have hA' : circleAverage (fun z => |Real.log ‖H z‖|) 0 R ≤ K * R ^ τ := by
      have h1 : (1 + R) ^ τ ≤ 2 ^ τ * R ^ τ := by
        rw [← Real.mul_rpow (by norm_num) hR0.le]
        exact Real.rpow_le_rpow (by linarith) (by linarith) hτ0
      have h2 : (1 : ℝ) ≤ R ^ τ := Real.one_le_rpow hR hτ0
      have h3 : c0 ≤ |c0| * R ^ τ := (le_abs_self c0).trans (le_mul_of_one_le_right (abs_nonneg _) h2)
      have h4 : 4 * C * (1 + R) ^ τ ≤ 4 * C * (2 ^ τ * R ^ τ) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      simp only [K, c0] at *
      nlinarith
    have hLz : L z = circleAverage
        (fun ζ => (2 * ζ / (ζ - z) ^ 2) • ((Real.log ‖H ζ‖ : ℝ) : ℂ)) 0 R := by
      simp only [L]
      rw [deriv_eq_circleAverage_mul hH hH0 hzb, mul_div_assoc, div_self (hH0 z), mul_one]
    rw [hLz, circleAverage_def, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hint : IntervalIntegrable (fun θ => 8 / R * |Real.log ‖H (circleMap 0 R θ)‖|)
        MeasureTheory.volume 0 (2 * π) := (hu.abs).const_mul _
    have hbd := intervalIntegral.norm_integral_le_of_norm_le
      (f := fun θ => (2 * circleMap 0 R θ / (circleMap 0 R θ - z) ^ 2) •
        ((Real.log ‖H (circleMap 0 R θ)‖ : ℝ) : ℂ))
      (by positivity) (MeasureTheory.ae_of_all _ (fun θ _ => ?_)) hint
    · rw [intervalIntegral.integral_const_mul] at hbd
      calc (2 * π)⁻¹ * ‖∫ θ in (0:ℝ)..2 * π, (2 * circleMap 0 R θ / (circleMap 0 R θ - z) ^ 2) •
              ((Real.log ‖H (circleMap 0 R θ)‖ : ℝ) : ℂ)‖
          ≤ (2 * π)⁻¹ * (8 / R * ∫ θ in (0:ℝ)..2 * π, |Real.log ‖H (circleMap 0 R θ)‖|) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = 8 / R * circleAverage (fun z => |Real.log ‖H z‖|) 0 R := by
            rw [circleAverage_def, smul_eq_mul]; ring
        _ ≤ 8 / R * (K * R ^ τ) := mul_le_mul_of_nonneg_left hA' (by positivity)
    · have hζ : ‖circleMap 0 R θ‖ = R := by simp [abs_of_pos hR0]
      have hd : R / 2 ≤ ‖circleMap 0 R θ - z‖ := by
        have := norm_sub_norm_le (circleMap 0 R θ) z
        linarith
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_mul, norm_pow, hζ,
        Complex.norm_ofNat]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [div_le_div_iff₀ (pow_pos (lt_of_lt_of_le (by positivity) hd) 2) hR0]
      nlinarith [mul_le_mul hd hd (by positivity) (by positivity)]
  have hd : ∀ w, deriv L w = 0 := by
    intro w
    have hlim : Tendsto (fun R : ℝ => 32 * K * R ^ (-(2 - τ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < 2 - τ)).const_mul (32 * K)
    have hle : ∀ᶠ R : ℝ in atTop, ‖deriv L w‖ ≤ 32 * K * R ^ (-(2 - τ)) := by
      filter_upwards [eventually_ge_atTop (max 1 (4 * ‖w‖))] with R hR
      have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
      have hRw : 4 * ‖w‖ ≤ R := (le_max_right _ _).trans hR
      have hR0 : 0 < R := by linarith
      have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := w) (R := R / 4)
        (by positivity) hL.diffContOnCl fun z hz => hLb R hR1 z (by
          have h1 : ‖z - w‖ = R / 4 := by simpa [dist_eq_norm] using hz
          have h2 := norm_le_norm_add_norm_sub' z w
          linarith)
      have hpow : R ^ τ = R ^ (-(2 - τ)) * R ^ 2 := by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR0]
        congr 1
        push_cast
        ring
      rw [hpow] at h
      refine h.trans (le_of_eq ?_)
      field_simp
      ring
    exact norm_le_zero_iff.1 (ge_of_tendsto hlim hle)
  refine ⟨L 0, fun z => ?_⟩
  have := is_const_of_deriv_eq_zero hL hd z 0
  rw [← this]
  simp only [L]
  rw [div_mul_cancel₀ _ (hH0 z)]

end Complex.Hadamard
end
section
open Complex Real
namespace Complex.Hadamard
lemma norm_weierstrassFactor_one_le {τ : ℝ} (h1 : 1 ≤ τ) (h2 : τ ≤ 2) (w : ℂ) :
    ‖weierstrassFactor 1 w‖ ≤ Real.exp (4 * ‖w‖ ^ τ) := by
  have hx : 0 ≤ ‖w‖ := norm_nonneg w
  rcases le_or_gt ‖w‖ (1 / 2) with h | h
  · have hb : ‖weierstrassFactor 1 w - 1‖ ≤ 4 * ‖w‖ ^ 2 :=
      weierstrassFactor_sub_one_pow_bound (m := 1) h
    have hn : ‖weierstrassFactor 1 w‖ ≤ 1 + 4 * ‖w‖ ^ 2 := by
      have := norm_le_norm_add_norm_sub' (weierstrassFactor 1 w) 1
      simp only [norm_one] at this
      linarith
    have hp : ‖w‖ ^ 2 ≤ ‖w‖ ^ τ := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge' hx (by linarith) (by linarith) h2
    linarith [Real.add_one_le_exp (4 * ‖w‖ ^ τ)]
  · have hE : weierstrassFactor 1 w = (1 - w) * cexp w := by
      simp [weierstrassFactor_def, partialLogSum_eq_sum]
    have hp : ‖w‖ ≤ 2 * ‖w‖ ^ τ := by
      rcases le_or_gt 1 ‖w‖ with h' | h'
      · have := Real.rpow_le_rpow_of_exponent_le h' h1
        rw [Real.rpow_one] at this
        linarith
      · have := Real.rpow_le_rpow_of_exponent_ge' hx h'.le (by linarith) h2
        rw [Real.rpow_two] at this
        nlinarith
    rw [hE, norm_mul, Complex.norm_exp]
    calc ‖1 - w‖ * Real.exp w.re ≤ Real.exp ‖w‖ * Real.exp ‖w‖ := by
          gcongr
          · have := norm_sub_le (1 : ℂ) w
            simp only [norm_one] at this
            linarith [Real.add_one_le_exp ‖w‖]
          · exact re_le_norm w
      _ = Real.exp (2 * ‖w‖) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (4 * ‖w‖ ^ τ) := Real.exp_le_exp.2 (by linarith)
lemma norm_divisorCanonicalProduct_one_le {f : ℂ → ℂ} {τ : ℝ} (h1 : 1 ≤ τ) (h2 : τ ≤ 2)
    (h_sum : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)))
    (hs : Summable (fun p : divisorZeroIndex₀ f (Set.univ : Set ℂ) =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ)) (z : ℂ) :
    ‖divisorCanonicalProduct 1 f Set.univ z‖ ≤ Real.exp
      (4 * (∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ), ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ) *
        (1 + ‖z‖) ^ τ) := by
  have hprod := ((hasProdUniformlyOn_divisorCanonicalProduct_univ 1 f
    (isCompact_singleton (x := z)) h_sum).hasProd (Set.mem_singleton z)).norm
  refine hasProd_le_of_prod_le_exp hprod fun s => ?_
  refine (Finset.prod_le_exp_sum s _ (fun p => 4 * ‖z / divisorZeroIndex₀_val p‖ ^ τ)
    (fun _ _ => norm_nonneg _) (fun p _ => norm_weierstrassFactor_one_le h1 h2 _)).trans
    (Real.exp_le_exp.2 ?_)
  have hterm : ∀ p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
      4 * ‖z / divisorZeroIndex₀_val p‖ ^ τ
        ≤ 4 * (1 + ‖z‖) ^ τ * ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by
    intro p
    rw [norm_div, div_eq_mul_inv, Real.mul_rpow (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))]
    have h3 := Real.rpow_le_rpow (norm_nonneg z) (by linarith [norm_nonneg z] : ‖z‖ ≤ 1 + ‖z‖)
      (by linarith : 0 ≤ τ)
    have h4 := Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg (divisorZeroIndex₀_val p))) τ
    nlinarith
  calc ∑ p ∈ s, 4 * ‖z / divisorZeroIndex₀_val p‖ ^ τ
      ≤ ∑ p ∈ s, 4 * (1 + ‖z‖) ^ τ * ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ :=
        Finset.sum_le_sum fun p _ => hterm p
    _ = 4 * (1 + ‖z‖) ^ τ * ∑ p ∈ s, ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ := by rw [Finset.mul_sum]
    _ ≤ 4 * (1 + ‖z‖) ^ τ * ∑' p : divisorZeroIndex₀ f (Set.univ : Set ℂ),
          ‖divisorZeroIndex₀_val p‖⁻¹ ^ τ :=
        mul_le_mul_of_nonneg_left (hs.sum_le_tsum s fun p _ =>
          Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) τ) (by positivity)
    _ = _ := by ring
end Complex.Hadamard
end
section
namespace Erdos985.Analytic
open Complex.Hadamard HadamardAux
theorem hadamard_logDeriv {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : f 0 ≠ 0)
    (hgrowth : ∃ C : ℝ, ∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (C * ‖z‖ * Real.log (‖z‖ + 2))) :
    (∀ ε : ℝ, 0 < ε → Summable fun ρ : {ρ : ℂ // f ρ = 0} =>
        (analyticOrderNatAt f ρ : ℝ) / ‖(ρ : ℂ)‖ ^ (1 + ε)) ∧
    ∃ b : ℂ, ∀ z : ℂ, f z ≠ 0 →
      Summable (fun ρ : {ρ : ℂ // f ρ = 0} =>
        (analyticOrderNatAt f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ)) ∧
      deriv f z / f z = b + ∑' ρ : {ρ : ℂ // f ρ = 0},
        (analyticOrderNatAt f ρ : ℂ) * (1 / (z - ρ) + 1 / ρ) := by
  have hord := entireOfOrderAtMost_one hf hf0 hgrowth
  have hnot : ∃ z, f z ≠ 0 := ⟨0, hf0⟩
  have hsum2 : Summable (fun p : divisorZeroIndex₀ f Set.univ =>
      ‖divisorZeroIndex₀_val p‖⁻¹ ^ (2 : ℕ)) := by
    simpa [Nat.floor_one] using hord.summable_norm_inv_pow_divisorZeroIndex₀ (by norm_num) hnot
  constructor
  · intro ε hε
    obtain ⟨C', hC', hlog⟩ :=
      hord.exists_log_growth (τ := 1 + ε / 2) (by linarith) (by linarith)
    have hs := summable_norm_inv_rpow_divisorZeroIndex₀_of_growth (τ := 1 + ε)
      (by linarith) (by linarith) hf hnot ⟨C', hC', hlog⟩
    have hW := hasSum_weighted hf hf0 (fun x : ℂ => ‖x‖⁻¹ ^ (1 + ε)) hs.hasSum
    refine hW.summable.congr fun ρ => ?_
    simp [nsmul_eq_mul, Real.inv_rpow (norm_nonneg _), div_eq_mul_inv]
  · obtain ⟨H, hHd, hH0, hfac⟩ := exists_entire_nonzero_hadamardQuotient 1 hf hnot hsum2
    have h0 : analyticOrderNatAt f 0 = 0 := by
      by_contra h
      exact hf0 (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
    set G : ℂ → ℂ := divisorCanonicalProduct 1 f Set.univ with hG
    have hfac' : ∀ w, f w = H w * G w := fun w => by simpa [h0, G] using hfac w
    obtain ⟨C₁, _, hfb⟩ := hord.exists_bound (ε := 1 / 2) (by norm_num)
    obtain ⟨C', hC', hlog⟩ := hord.exists_log_growth (τ := 1 + 1 / 4) (by norm_num) (by norm_num)
    have hs := summable_norm_inv_rpow_divisorZeroIndex₀_of_growth (τ := 1 + 1 / 2)
      (by norm_num) (by norm_num) hf hnot ⟨C', hC', hlog⟩
    have hGd : Differentiable ℂ G := differentiable_divisorCanonicalProduct_univ 1 f hsum2
    set S : ℝ := ∑' p : divisorZeroIndex₀ f Set.univ, ‖divisorZeroIndex₀_val p‖⁻¹ ^ ((1 : ℝ) + 1 / 2)
    have hS : 0 ≤ S := tsum_nonneg fun p => Real.rpow_nonneg (inv_nonneg.2 (norm_nonneg _)) _
    obtain ⟨b, hb⟩ := exists_deriv_eq_const_mul_of_growth (C := max C₁ (4 * S)) (τ := 1 + 1 / 2)
      hf hGd hHd hH0 hfac' (by simp [G]) (le_max_of_le_right (by positivity)) (by norm_num)
      (by norm_num)
      (fun z => (hfb z).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (by positivity) _))))
      (fun z => (norm_divisorCanonicalProduct_one_le (by norm_num) (by norm_num) hsum2 hs z).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (by positivity) _))))
    refine ⟨b, fun z hz => ?_⟩
    have hz' : ∀ p : divisorZeroIndex₀ f Set.univ, z ≠ divisorZeroIndex₀_val p :=
      fun p h => hz (h ▸ val_isZero hf p)
    have hS' := summable_logDerivTerms_divisorZeroIndex₀_of_summable_inv_sq hsum2 hz'
    have hW := hasSum_weighted hf hf0 (fun x : ℂ => 1 / (z - x) + 1 / x) hS'.hasSum
    simp only [nsmul_eq_mul] at hW
    refine ⟨hW.summable, ?_⟩
    rw [hW.tsum_eq]
    have hG0 : G z ≠ 0 := divisorCanonicalProduct_ne_zero_of_forall_ne 1 f hsum2 hz'
    have hL : logDeriv f z = logDeriv (fun w : ℂ => H w * G w) z := by
      conv_lhs => rw [funext hfac']
    rw [← logDeriv_apply, hL, logDeriv_mul z (hH0 z) hG0 (hHd z) (hGd z), logDeriv_apply, hb z,
      mul_div_assoc, div_self (hH0 z), mul_one,
      logDeriv_divisorCanonicalProduct_one_eq_tsum_of_forall_ne hsum2 hz']
end Erdos985.Analytic
end
section
open Complex MeasureTheory Set
namespace Erdos985.Analytic.PerronKernel
noncomputable def cesaro (t : ℝ) : ℂ := ((max 0 (1 - t) : ℝ) : ℂ)
lemma continuous_cesaro : Continuous cesaro := by
  unfold cesaro; fun_prop
lemma cesaro_eq_on_Ioi {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    cesaro t = indicator (Ioc 0 1) (fun _ => 1 : ℝ → ℂ) t
      - indicator (Ioc 0 1) (fun t => (t : ℂ) ^ (1 : ℂ) : ℝ → ℂ) t := by
  simp only [mem_Ioi] at ht
  unfold cesaro
  by_cases h1 : t ≤ 1
  · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
    rw [indicator_of_mem hm, indicator_of_mem hm, cpow_one, max_eq_right (by linarith)]
    push_cast; ring
  · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => h1 h.2
    rw [indicator_of_notMem hm, indicator_of_notMem hm, max_eq_left (by linarith)]
    simp
lemma hasMellin_cesaro {s : ℂ} (hs : 0 < s.re) : HasMellin cesaro s (1 / (s * (s + 1))) := by
  have h1 := hasMellin_one_Ioc hs
  have h2 := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have h := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at h
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hval : 1 / s - 1 / (s + 1) = 1 / (s * (s + 1)) := by field_simp; ring
  rw [hval] at h
  refine ⟨?_, ?_⟩
  · have := h.1
    unfold MellinConvergent at this ⊢
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [cesaro_eq_on_Ioi ht]
  · rw [← h.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [cesaro_eq_on_Ioi ht]
lemma denom_ne_zero (c : ℝ) (hc : 0 < c) (t : ℝ) :
    ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) ≠ 0 := by
  have h0 : ((c : ℂ) + t * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 : ((c : ℂ) + t * I + 1) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  exact mul_ne_zero h0 h1
lemma norm_denom_ge (c : ℝ) (hc : 0 < c) (t : ℝ) :
    min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ := by
  have hs : ‖(c : ℂ) + t * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hs1 : ‖(c : ℂ) + t * I‖ ^ 2 ≤ ‖(c : ℂ) + t * I + 1‖ ^ 2 := by
    rw [hs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; nlinarith
  have hn1 : ‖(c : ℂ) + t * I‖ ≤ ‖(c : ℂ) + t * I + 1‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hs1
  rw [norm_mul]
  calc min (c ^ 2) 1 * (1 + t ^ 2) ≤ c ^ 2 + t ^ 2 := by
        rcases le_total (c ^ 2) 1 with h | h
        · rw [min_eq_left h]; nlinarith [sq_nonneg t]
        · rw [min_eq_right h]; linarith
    _ = ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I‖ := by rw [← hs]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn1 (norm_nonneg _)
lemma continuous_inv_denom (c : ℝ) (hc : 0 < c) :
    Continuous fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) :=
  by
  have h1 : Continuous fun t : ℝ => ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) := by
    have h0 : Continuous fun t : ℝ => (c : ℂ) + t * I :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    exact h0.mul (h0.add continuous_const)
  exact Continuous.div (f := fun _ => (1:ℂ)) continuous_const h1 (denom_ne_zero c hc)
lemma integrable_inv_denom (c : ℝ) (hc : 0 < c) :
    Integrable fun t : ℝ => 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hm : 0 < min (c ^ 2) 1 := lt_min (by positivity) one_pos
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (min (c ^ 2) 1)⁻¹)
    (continuous_inv_denom c hc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_div, norm_one]
  have h := norm_denom_ge c hc t
  have hpos : 0 < min (c ^ 2) 1 * (1 + t ^ 2) := by positivity
  calc 1 / ‖((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)‖ ≤ 1 / (min (c ^ 2) 1 * (1 + t ^ 2)) :=
        one_div_le_one_div_of_le hpos h
    _ = (min (c ^ 2) 1)⁻¹ * (1 + t ^ 2)⁻¹ := by rw [one_div, mul_inv]
theorem perron_cesaro_aux (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (max 0 (1 - 1 / y) : ℝ) := by
  have hmel : ∀ t : ℝ, mellin cesaro ((c : ℂ) + t * I)
      = 1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := fun t =>
    (hasMellin_cesaro (s := (c : ℂ) + t * I) (by simpa using hc)).2
  have hconv : MellinConvergent cesaro (c : ℂ) := (hasMellin_cesaro (by simpa using hc)).1
  have hvert : VerticalIntegrable (mellin cesaro) c := by
    unfold VerticalIntegrable
    simp_rw [hmel]
    exact integrable_inv_denom c hc
  have hinv := mellinInv_mellin_eq (E := ℂ) c cesaro (x := 1 / y) (by positivity) hconv hvert
    continuous_cesaro.continuousAt
  have hint : (∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = ∫ t : ℝ, (((1 / y : ℝ)) : ℂ) ^ (-((c : ℂ) + t * I)) • mellin cesaro ((c : ℂ) + t * I) := by
    congr 1
    funext t
    rw [hmel t, smul_eq_mul, ofReal_div, ofReal_one, one_div (y : ℂ),
      inv_cpow_ofReal_nonneg hy.le, cpow_neg, inv_inv]
    ring
  rw [hint]
  unfold mellinInv at hinv
  rw [Complex.real_smul] at hinv
  have h2 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; ring
  rw [h2] at hinv
  exact hinv
end Erdos985.Analytic.PerronKernel
end
section
open Complex MeasureTheory Set Filter
namespace Erdos985.Analytic.PerronKernel
theorem perron_kernel (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = 2 * Real.pi * (if 1 ≤ y then 1 - 1 / y else 0) := by
  have h := perron_cesaro_aux y c hy hc
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    have := Real.pi_pos; exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 this.ne')
  have h' : (∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = 2 * Real.pi * ((max 0 (1 - 1 / y) : ℝ) : ℂ) := by
    rw [← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
  rw [h']
  congr 1
  split_ifs with h1
  · rw [max_eq_right (by rw [sub_nonneg, div_le_one hy]; exact h1)]
  · rw [max_eq_left (by
      rw [sub_nonpos, le_div_iff₀ hy]; linarith)]
noncomputable def K (c y t : ℝ) : ℂ :=
  (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
lemma norm_K (c y t : ℝ) (hy : 0 < y) :
    ‖K c y t‖ = y ^ c * ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ := by
  unfold K
  rw [div_eq_mul_one_div, norm_mul, norm_cpow_eq_rpow_re_of_pos hy]
  simp
lemma integrable_K (c y : ℝ) (hc : 0 < c) (hy : 0 < y) : Integrable (K c y) := by
  have hcont : Continuous (K c y) := by
    unfold K
    have h0 : Continuous fun t : ℝ => (c : ℂ) + t * I :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    have h1 : Continuous fun t : ℝ => ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) :=
      h0.mul (h0.add continuous_const)
    exact (h0.const_cpow (Or.inl (ofReal_ne_zero.2 hy.ne'))).div h1 (denom_ne_zero c hc)
  refine Integrable.mono' ((integrable_inv_denom c hc).norm.const_mul (y ^ c))
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [norm_K c y t hy]
lemma integral_norm_K (c y : ℝ) (hy : 0 < y) :
    ∫ t : ℝ, ‖K c y t‖ = y ^ c * ∫ t : ℝ, ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ := by
  simp_rw [norm_K c y _ hy]
  rw [integral_const_mul]
end Erdos985.Analytic.PerronKernel
end
section
open Complex MeasureTheory Set Filter Topology
namespace Erdos985.Analytic.PerronKernel
noncomputable def resExpr (w : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (-w) / (w * (w + 1)) - 1 / w + (t : ℂ) / (1 + w)
noncomputable def resFun (w : ℂ) (t : ℝ) : ℂ := if t ≤ 1 then resExpr w t else 0
lemma resExpr_one (w : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ -1) : resExpr w 1 = 0 := by
  have h1 : w + 1 ≠ 0 := fun h => hw1 (eq_neg_of_add_eq_zero_left h)
  have h2 : 1 + w ≠ 0 := by rwa [add_comm]
  unfold resExpr
  simp only [ofReal_one, one_cpow]
  field_simp
  ring
lemma resFun_eq_on_Ioi (w : ℂ) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    resFun w t = (1 / (w * (w + 1))) • indicator (Ioc 0 1) (fun t => (t : ℂ) ^ (-w) : ℝ → ℂ) t
      - (1 / w) • indicator (Ioc 0 1) (fun _ => 1 : ℝ → ℂ) t
      + (1 / (1 + w)) • indicator (Ioc 0 1) (fun t => (t : ℂ) ^ (1 : ℂ) : ℝ → ℂ) t := by
  simp only [mem_Ioi] at ht
  unfold resFun resExpr
  by_cases h1 : t ≤ 1
  · have hm : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, h1⟩
    simp only [h1, ↓reduceIte]
    rw [indicator_of_mem hm, indicator_of_mem hm, indicator_of_mem hm, cpow_one]
    simp only [smul_eq_mul]
    ring
  · have hm : t ∉ Ioc (0 : ℝ) 1 := fun h => h1 h.2
    simp only [h1, ↓reduceIte]
    rw [indicator_of_notMem hm, indicator_of_notMem hm, indicator_of_notMem hm]
    simp
lemma hasMellin_resFun {s w : ℂ} (hs : 0 < s.re) (hsw : w.re < s.re) (hw0 : w ≠ 0)
    (hw1 : w ≠ -1) : HasMellin (resFun w) s (1 / ((s - w) * s * (s + 1))) := by
  have hA := hasMellin_cpow_Ioc (-w) (s := s) (by simp; linarith)
  have hB := hasMellin_one_Ioc hs
  have hC := hasMellin_cpow_Ioc (1 : ℂ) (s := s) (by simp; linarith)
  have hA' := hasMellin_const_smul hA.1 (1 / (w * (w + 1)))
  have hB' := hasMellin_const_smul hB.1 (1 / w)
  have hC' := hasMellin_const_smul hC.1 (1 / (1 + w))
  have hAB := hasMellin_sub hA'.1 hB'.1
  have h := hasMellin_add hAB.1 hC'.1
  rw [hAB.2, hA'.2, hB'.2, hC'.2, hA.2, hB.2, hC.2] at h
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hsw0 : s - w ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hsw0' : s + -w ≠ 0 := by rwa [← sub_eq_add_neg]
  have h1 : w + 1 ≠ 0 := fun h => hw1 (eq_neg_of_add_eq_zero_left h)
  have h2 : 1 + w ≠ 0 := by rwa [add_comm]
  have hval : (1 / (w * (w + 1))) • (1 / (s + -w)) - (1 / w) • (1 / s)
      + (1 / (1 + w)) • (1 / (s + 1)) = 1 / ((s - w) * s * (s + 1)) := by
    simp only [smul_eq_mul, ← sub_eq_add_neg]
    field_simp
    ring
  rw [hval] at h
  refine ⟨?_, ?_⟩
  · have := h.1
    unfold MellinConvergent at this ⊢
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [resFun_eq_on_Ioi w ht]
  · rw [← h.2]
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [resFun_eq_on_Ioi w ht]
lemma continuousAt_resFun (w : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ -1) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ContinuousAt (resFun w) x₀ := by
  set a := min (x₀ / 2) (1 / 2) with ha
  have ha0 : 0 < a := lt_min (by positivity) (by norm_num)
  have ha1 : a ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hax : a < x₀ := (min_le_left _ _).trans_lt (by linarith)
  let g : ℝ → ℂ := fun t => if t ≤ 1 then resExpr w (max t a) else 0
  have hE : Continuous fun t : ℝ => resExpr w (max t a) := by
    have hm : Continuous fun t : ℝ => max t a := continuous_id.max continuous_const
    have hpow : Continuous fun t : ℝ => ((max t a : ℝ) : ℂ) ^ (-w) := by
      refine continuous_iff_continuousAt.2 fun t => ?_
      refine ContinuousAt.cpow (continuous_ofReal.comp hm).continuousAt continuousAt_const ?_
      exact ofReal_mem_slitPlane.2 (lt_of_lt_of_le ha0 (le_max_right _ _))
    unfold resExpr
    exact ((hpow.div_const _).sub continuous_const).add
      ((continuous_ofReal.comp hm).div_const _)
  have hg : Continuous g := by
    refine continuous_if_le continuous_id continuous_const hE.continuousOn
      continuous_const.continuousOn (fun t ht => ?_)
    rw [ht, max_eq_left ha1]
    exact resExpr_one w hw0 hw1
  have hev : g =ᶠ[𝓝 x₀] resFun w := by
    filter_upwards [Ioi_mem_nhds hax] with t ht
    simp only [g, resFun, max_eq_left (le_of_lt (mem_Ioi.1 ht))]
  exact hg.continuousAt.congr hev
lemma integrable_inv_denom_res (c : ℝ) (hc : 0 < c) (w : ℂ) (hw : w.re < c) :
    Integrable fun t : ℝ =>
      1 / (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hδ : 0 < c - w.re := by linarith
  have hne : ∀ t : ℝ, ((c : ℂ) + t * I - w) ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  have hcont : Continuous fun t : ℝ =>
      1 / (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
    have h0 : Continuous fun t : ℝ => (c : ℂ) + t * I :=
      continuous_const.add (continuous_ofReal.mul continuous_const)
    have h1 : Continuous fun t : ℝ =>
        ((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1) :=
      ((h0.sub continuous_const).mul h0).mul (h0.add continuous_const)
    refine Continuous.div (f := fun _ => (1:ℂ)) continuous_const h1 (fun t => ?_)
    rw [mul_assoc]
    exact mul_ne_zero (hne t) (denom_ne_zero c hc t)
  refine Integrable.mono' ((integrable_inv_denom c hc).norm.const_mul (c - w.re)⁻¹)
    hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hge : c - w.re ≤ ‖(c : ℂ) + t * I - w‖ := by
    have := re_le_norm ((c : ℂ) + t * I - w); simpa using this
  rw [mul_assoc, norm_div, norm_div, norm_one, norm_mul]
  rw [← one_div_mul_one_div, ← one_div (c - w.re)]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hδ hge)
    (one_div_nonneg.2 (norm_nonneg _))
theorem perron_residue_aux (x c : ℝ) (hx : 1 ≤ x) (hc : 0 < c) (w : ℂ) (hw : w.re < c)
    (hw0 : w ≠ 0) (hw1 : w ≠ -1) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (x : ℂ) ^ w / (w * (w + 1)) - 1 / w + (x : ℂ) ^ (-1 : ℂ) / (1 + w) := by
  have hx0 : 0 < x := by linarith
  have hmel : ∀ t : ℝ, mellin (resFun w) ((c : ℂ) + t * I)
      = 1 / (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := fun t =>
    (hasMellin_resFun (s := (c : ℂ) + t * I) (by simpa using hc) (by simpa using hw) hw0 hw1).2
  have hconv : MellinConvergent (resFun w) (c : ℂ) :=
    (hasMellin_resFun (by simpa using hc) (by simpa using hw) hw0 hw1).1
  have hvert : VerticalIntegrable (mellin (resFun w)) c := by
    unfold VerticalIntegrable
    simp_rw [hmel]
    exact integrable_inv_denom_res c hc w hw
  have hinv := mellinInv_mellin_eq (E := ℂ) c (resFun w) (x := 1 / x) (by positivity) hconv hvert
    (continuousAt_resFun w hw0 hw1 (by positivity))
  have hint : (∫ t : ℝ, (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = ∫ t : ℝ, (((1 / x : ℝ)) : ℂ) ^ (-((c : ℂ) + t * I)) • mellin (resFun w) ((c : ℂ) + t * I) := by
    congr 1
    funext t
    rw [hmel t, smul_eq_mul, ofReal_div, ofReal_one, one_div (x : ℂ),
      inv_cpow_ofReal_nonneg hx0.le, cpow_neg, inv_inv]
    ring
  rw [hint]
  unfold mellinInv at hinv
  rw [Complex.real_smul] at hinv
  have h2 : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by push_cast; ring
  rw [h2] at hinv
  rw [hinv]
  have hle : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
  unfold resFun resExpr
  simp only [hle, ↓reduceIte]
  rw [ofReal_div, ofReal_one, one_div (x : ℂ), inv_cpow_ofReal_nonneg hx0.le, cpow_neg, inv_inv,
    cpow_neg_one]
end Erdos985.Analytic.PerronKernel
end
section
open Complex MeasureTheory Set Filter Topology
namespace Erdos985.Analytic.PerronAux
lemma inv_ofReal_cpow_neg {y : ℝ} (hy : 0 < y) (s : ℂ) :
    ((y⁻¹ : ℝ) : ℂ) ^ (-s) = (y : ℂ) ^ s := by
  rw [ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hy.le]; exact Real.pi_ne_zero.symm),
    cpow_neg, inv_inv]
theorem perron_of_mellin {f : ℝ → ℂ} {F : ℂ → ℂ} {y c : ℝ} (hy : 0 < y)
    (hf : MellinConvergent f c) (hF : ∀ t : ℝ, mellin f (c + t * I) = F (c + t * I))
    (hFi : Integrable fun t : ℝ => F (c + t * I)) (hfc : ContinuousAt f y⁻¹) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) * F (c + t * I)
      = f y⁻¹ := by
  have hV : VerticalIntegrable (mellin f) c := by
    unfold VerticalIntegrable
    simp_rw [hF]; exact hFi
  have := mellinInv_mellin_eq c f (inv_pos.2 hy) hf hV hfc
  rw [← this, mellinInv]
  simp_rw [hF, inv_ofReal_cpow_neg hy, smul_eq_mul]
  rw [Complex.real_smul]
  push_cast; ring
lemma continuousAt_indicator_Ioc {h : ℝ → ℂ} {t : ℝ} (ht : 0 < t) (hh : ContinuousAt h t)
    (h1 : t = 1 → h 1 = 0) : ContinuousAt (indicator (Ioc 0 1) h) t := by
  rcases lt_trichotomy t 1 with h' | rfl | h'
  · refine hh.congr ?_
    filter_upwards [Ioo_mem_nhds ht h'] with u hu
    rw [indicator_of_mem (show u ∈ Ioc (0:ℝ) 1 from ⟨hu.1, hu.2.le⟩)]
  · rw [continuousAt_iff_continuous_left_right]
    constructor
    · refine (hh.continuousWithinAt).congr_of_eventuallyEq ?_ (by simp)
      filter_upwards [Ioc_mem_nhdsLE (show (0:ℝ) < 1 by norm_num)] with u hu
      rw [indicator_of_mem hu]
    · have : ContinuousWithinAt (fun _ : ℝ => (0 : ℂ)) (Ici 1) 1 := continuousWithinAt_const
      refine this.congr_of_eventuallyEq ?_ (by simp [h1 rfl])
      filter_upwards [self_mem_nhdsWithin] with u hu
      rcases eq_or_lt_of_le (show (1:ℝ) ≤ u from hu) with rfl | hu'
      · simp [h1 rfl]
      · rw [indicator_of_notMem (fun hm : u ∈ Ioc (0:ℝ) 1 => absurd hm.2 (not_le.2 hu'))]
  · refine continuousAt_const.congr (f := fun _ => (0:ℂ)) ?_
    filter_upwards [Ioi_mem_nhds h'] with u hu
    rw [indicator_of_notMem (fun hm : u ∈ Ioc (0:ℝ) 1 => absurd hm.2 (not_le.2 (show 1 < u from hu)))]
noncomputable def P (a : ℂ) : ℝ → ℂ := indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ a)
lemma hasMellin_P (a : ℂ) {s : ℂ} (hs : 0 < s.re + a.re) : HasMellin (P a) s (1 / (s + a)) :=
  hasMellin_cpow_Ioc a hs
lemma hasMellin_three (α β γ a b d : ℂ) {s : ℂ} (ha : 0 < s.re + a.re) (hb : 0 < s.re + b.re)
    (hd : 0 < s.re + d.re) :
    HasMellin (indicator (Ioc 0 1) (fun t : ℝ => α * (t : ℂ) ^ a + β * (t : ℂ) ^ b +
      γ * (t : ℂ) ^ d)) s (α * (1 / (s + a)) + β * (1 / (s + b)) + γ * (1 / (s + d))) := by
  have e : indicator (Ioc 0 1) (fun t : ℝ => α * (t : ℂ) ^ a + β * (t : ℂ) ^ b +
      γ * (t : ℂ) ^ d) = fun t => (α • P a t + β • P b t) + γ • P d t := by
    funext t
    by_cases ht : t ∈ Ioc (0:ℝ) 1 <;> simp [P, ht]
  rw [e]
  have h1 := hasMellin_P a ha
  have h2 := hasMellin_P b hb
  have h3 := hasMellin_P d hd
  have k1 := hasMellin_const_smul h1.1 α
  have k2 := hasMellin_const_smul h2.1 β
  have k3 := hasMellin_const_smul h3.1 γ
  have k12 := hasMellin_add k1.1 k2.1
  have k := hasMellin_add k12.1 k3.1
  refine ⟨k.1, ?_⟩
  rw [k.2, k12.2, k1.2, k2.2, k3.2, h1.2, h2.2, h3.2]
  simp [smul_eq_mul]
lemma integrableOn_P (a : ℂ) (ha : -1 < a.re) : IntegrableOn (P a) (Ioi 0) := by
  have := (hasMellin_P a (s := 1) (by simp; linarith)).1
  unfold MellinConvergent at this
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp
lemma hasMellin_log_P (a : ℂ) {s : ℂ} (ha : -1 < a.re) (hs : 0 < s.re + a.re) :
    HasMellin (fun t : ℝ => (Real.log t : ℂ) * P a t) s (-1 / (s + a) ^ 2) := by
  have hloc : LocallyIntegrableOn (P a) (Ioi 0) := (integrableOn_P a ha).locallyIntegrableOn
  have htop : P a =O[atTop] (· ^ (-(s.re + 1))) := by
    refine EventuallyEq.trans_isBigO ?_ (Asymptotics.isBigO_zero _ _)
    filter_upwards [eventually_gt_atTop 1] with t ht
    simp [P, indicator_of_notMem (fun hm : t ∈ Ioc (0:ℝ) 1 => absurd hm.2 (not_le.2 ht))]
  have hbot : P a =O[𝓝[>] 0] (· ^ (-(-a.re))) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
    rw [P, indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1, ht.2.le⟩),
      norm_cpow_eq_rpow_re_of_pos ht.1, neg_neg, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  obtain ⟨hconv, hder⟩ := mellin_hasDerivAt_of_isBigO_rpow hloc htop (by linarith) hbot
    (by linarith)
  have hne : s + a ≠ 0 := by
    intro h; have := congrArg re h; simp at this; linarith
  have hev : mellin (P a) =ᶠ[𝓝 s] fun z => (z + a)⁻¹ := by
    have hopen : IsOpen {z : ℂ | 0 < z.re + a.re} :=
      isOpen_lt continuous_const (continuous_re.add continuous_const)
    filter_upwards [hopen.mem_nhds hs] with z hz
    rw [(hasMellin_P a hz).2, one_div]
  have h2 : HasDerivAt (fun z => (z + a)⁻¹) (-1 / (s + a) ^ 2) s := by
    have := ((hasDerivAt_id s).add_const a).inv hne
    simp only [id] at this
    convert this using 1
    all_goals try with_reducible_and_instances rfl
  have h3 := (h2.congr_of_eventuallyEq hev).unique hder
  refine ⟨?_, ?_⟩
  · refine (hconv).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp [Complex.real_smul]
  · rw [h3]; unfold mellin; congr 1
noncomputable def prof (κ a₀ α β γ a b d : ℂ) : ℝ → ℂ :=
  indicator (Ioc 0 1) (fun t : ℝ => κ * ((Real.log t : ℂ) * (t : ℂ) ^ a₀) +
    (α * (t : ℂ) ^ a + β * (t : ℂ) ^ b + γ * (t : ℂ) ^ d))
lemma hasMellin_prof (κ a₀ α β γ a b d : ℂ) {s : ℂ} (ha₀ : -1 < a₀.re) (ha₀' : 0 < s.re + a₀.re)
    (ha : 0 < s.re + a.re) (hb : 0 < s.re + b.re) (hd : 0 < s.re + d.re) :
    HasMellin (prof κ a₀ α β γ a b d) s (κ * (-1 / (s + a₀) ^ 2) +
      (α * (1 / (s + a)) + β * (1 / (s + b)) + γ * (1 / (s + d)))) := by
  have e : prof κ a₀ α β γ a b d = fun t => κ • ((Real.log t : ℂ) * P a₀ t) +
      indicator (Ioc 0 1) (fun t : ℝ => α * (t : ℂ) ^ a + β * (t : ℂ) ^ b +
      γ * (t : ℂ) ^ d) t := by
    funext t
    by_cases ht : t ∈ Ioc (0:ℝ) 1 <;> simp [prof, P, ht]
  rw [e]
  have h1 := hasMellin_log_P a₀ ha₀ ha₀'
  have k1 := hasMellin_const_smul h1.1 κ
  have h2 := hasMellin_three α β γ a b d ha hb hd
  have k := hasMellin_add k1.1 h2.1
  refine ⟨k.1, ?_⟩
  rw [k.2, k1.2, h1.2, h2.2, smul_eq_mul]
lemma continuousAt_prof (κ a₀ α β γ a b d : ℂ) {t : ℝ} (ht : 0 < t)
    (h1 : t = 1 → α + β + γ = 0) : ContinuousAt (prof κ a₀ α β γ a b d) t := by
  refine continuousAt_indicator_Ioc ht ?_ (fun h => by simp [h1 h])
  have hc : ∀ e : ℂ, ContinuousAt (fun u : ℝ => (u : ℂ) ^ e) t :=
    fun e => continuousAt_ofReal_cpow_const t e (Or.inr ht.ne')
  have hl : ContinuousAt (fun u : ℝ => (Real.log u : ℂ)) t :=
    continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht.ne')
  exact (continuousAt_const.mul (hl.mul (hc a₀))).add
    (((continuousAt_const.mul (hc a)).add (continuousAt_const.mul (hc b))).add
      (continuousAt_const.mul (hc d)))
theorem perron_prof {y c : ℝ} (hy : 0 < y) (κ a₀ α β γ a b d : ℂ)
    (ha₀ : -1 < a₀.re) (ha₀' : 0 < c + a₀.re) (ha : 0 < c + a.re) (hb : 0 < c + b.re)
    (hd : 0 < c + d.re) (h1 : y⁻¹ = 1 → α + β + γ = 0) {F : ℂ → ℂ}
    (hF : ∀ t : ℝ, κ * (-1 / ((c : ℂ) + t * I + a₀) ^ 2) +
      (α * (1 / ((c : ℂ) + t * I + a)) + β * (1 / ((c : ℂ) + t * I + b)) +
        γ * (1 / ((c : ℂ) + t * I + d))) = F (c + t * I))
    (hFi : Integrable fun t : ℝ => F (c + t * I)) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) * F (c + t * I)
      = prof κ a₀ α β γ a b d y⁻¹ := by
  have hre : ∀ t : ℝ, ((c : ℂ) + t * I).re = c := by intro t; simp
  refine perron_of_mellin hy ?_ ?_ hFi (continuousAt_prof _ _ _ _ _ _ _ _ (inv_pos.2 hy) h1)
  · exact (hasMellin_prof κ a₀ α β γ a b d (s := (c : ℂ)) ha₀ (by simpa using ha₀')
      (by simpa using ha) (by simpa using hb) (by simpa using hd)).1
  · intro t
    rw [(hasMellin_prof κ a₀ α β γ a b d (s := (c : ℂ) + t * I) ha₀ (by rw [hre]; exact ha₀')
      (by rw [hre]; exact ha) (by rw [hre]; exact hb) (by rw [hre]; exact hd)).2, hF]
end Erdos985.Analytic.PerronAux
end
section
open Complex MeasureTheory Set Filter Topology
namespace Erdos985.Analytic.PerronAux
lemma norm_line_sq (c t : ℝ) : ‖(c : ℂ) + t * I‖ ^ 2 = c ^ 2 + t ^ 2 := by
  rw [Complex.sq_norm, normSq_add_mul_I]
lemma line_add_one (c t : ℝ) : (c : ℂ) + t * I + 1 = ((c + 1 : ℝ) : ℂ) + t * I := by
  push_cast; ring
lemma abs_im_le_norm_line (c t : ℝ) : |t| ≤ ‖(c : ℂ) + t * I‖ := by
  simpa using abs_im_le_norm ((c : ℂ) + t * I)
lemma re_le_norm_sub (c t : ℝ) (w : ℂ) : c - w.re ≤ ‖(c : ℂ) + t * I - w‖ := by
  have := re_le_norm ((c : ℂ) + t * I - w)
  simpa using this
lemma abs_sub_im_le_norm_sub (c t : ℝ) (w : ℂ) : |t - w.im| ≤ ‖(c : ℂ) + t * I - w‖ := by
  have := abs_im_le_norm ((c : ℂ) + t * I - w)
  simpa using this
lemma c_le_norm_line {c : ℝ} (_hc : 0 ≤ c) (t : ℝ) : c ≤ ‖(c : ℂ) + t * I‖ := by
  have := re_le_norm ((c : ℂ) + t * I)
  simpa using this
lemma norm_line_le_add_one {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    ‖(c : ℂ) + t * I‖ ≤ ‖(c : ℂ) + t * I + 1‖ := by
  rw [line_add_one]
  have h1 := norm_line_sq c t
  have h2 := norm_line_sq (c + 1) t
  have := norm_nonneg ((c : ℂ) + t * I)
  have := norm_nonneg (((c + 1 : ℝ) : ℂ) + t * I)
  nlinarith
lemma one_le_norm_line_add_one {c : ℝ} (hc : 0 ≤ c) (t : ℝ) : 1 ≤ ‖(c : ℂ) + t * I + 1‖ := by
  rw [line_add_one]; have := c_le_norm_line (c := c + 1) (by linarith) t; linarith
lemma min_mul_le_norm_line_sq (c t : ℝ) :
    min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖(c : ℂ) + t * I‖ ^ 2 := by
  rw [norm_line_sq]
  have h1 : min (c ^ 2) 1 ≤ c ^ 2 := min_le_left _ _
  have h2 : min (c ^ 2) 1 ≤ 1 := min_le_right _ _
  nlinarith [sq_nonneg t]
lemma line_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I ≠ 0 := by
  intro h; have := congrArg re h; simp at this; linarith
lemma line_add_one_ne_zero {c : ℝ} (hc : 0 < c) (t : ℝ) : (c : ℂ) + t * I + 1 ≠ 0 := by
  intro h; have := congrArg re h; simp at this; linarith
lemma line_sub_ne_zero {c : ℝ} (t : ℝ) {w : ℂ} (hw : w.re < c) : (c : ℂ) + t * I - w ≠ 0 := by
  intro h; have := congrArg re h; simp at this; linarith
lemma integrable_div_line_two {c : ℝ} (hc : 0 < c) {G : ℝ → ℂ} (hG : Continuous G) {B : ℝ}
    (hB : ∀ t, ‖G t‖ ≤ B) :
    Integrable fun t : ℝ => G t / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hm : 0 < min (c ^ 2) 1 := lt_min (by positivity) one_pos
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine (integrable_inv_one_add_sq.const_mul (B / min (c ^ 2) 1)).mono' ?_ (ae_of_all _ ?_)
  · refine (hG.div (by fun_prop) fun t => ?_).aestronglyMeasurable
    exact mul_ne_zero (line_ne_zero hc t) (line_add_one_ne_zero hc t)
  · intro t
    rw [norm_div, norm_mul]
    have hs := min_mul_le_norm_line_sq c t
    have h1 := norm_line_le_add_one hc.le t
    have hpos : 0 < ‖(c : ℂ) + t * I‖ := norm_pos_iff.2 (line_ne_zero hc t)
    have hpos1 : 0 < ‖(c : ℂ) + t * I + 1‖ := norm_pos_iff.2 (line_add_one_ne_zero hc t)
    have key : min (c ^ 2) 1 * (1 + t ^ 2) ≤ ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖ := by
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    calc ‖G t‖ ≤ B := hB t
      _ = B / min (c ^ 2) 1 * (1 + t ^ 2)⁻¹ * (min (c ^ 2) 1 * (1 + t ^ 2)) := by
          field_simp
      _ ≤ B / min (c ^ 2) 1 * (1 + t ^ 2)⁻¹ *
          (‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I + 1‖) := by
          gcongr
lemma integrable_div_line_three {c : ℝ} (hc : 0 < c) {G : ℝ → ℂ} (hG : Continuous G) {B : ℝ}
    (hB : ∀ t, ‖G t‖ ≤ B) {w : ℂ} (hw : w.re < c) :
    Integrable fun t : ℝ =>
      G t / (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  have hδ : 0 < c - w.re := by linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hG' : Continuous fun t : ℝ => G t / ((c : ℂ) + t * I - w) :=
    hG.div (by fun_prop) fun t => line_sub_ne_zero t hw
  have := integrable_div_line_two hc hG' (B := B / (c - w.re)) fun t => by
    rw [norm_div]
    exact div_le_div₀ hB0 (hB t) hδ (re_le_norm_sub c t w)
  refine this.congr (ae_of_all _ fun t => ?_)
  simp only
  rw [div_div, mul_assoc]
lemma norm_cpow_line {x : ℝ} (hx : 0 < x) (c t : ℝ) :
    ‖(x : ℂ) ^ ((c : ℂ) + t * I)‖ = x ^ c := by
  rw [norm_cpow_eq_rpow_re_of_pos hx]; simp
lemma continuous_cpow_line {x : ℝ} (hx : 0 < x) (c : ℝ) :
    Continuous fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.2 hx.ne'))
lemma integrable_perron_kernel {x c : ℝ} (hx : 0 < x) (hc : 0 < c) {w : ℂ} (hw : w.re < c) :
    Integrable fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) :=
  integrable_div_line_three hc (continuous_cpow_line hx c) (B := x ^ c)
    (fun t => (norm_cpow_line hx c t).le) hw
lemma integrable_cesaro_kernel {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    Integrable fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) :=
  integrable_div_line_two hc (continuous_cpow_line hx c) (B := x ^ c)
    (fun t => (norm_cpow_line hx c t).le)
lemma one_div_mul_le_rpow {a b D θ : ℝ} (ha : 0 < a) (hb : 0 < b) (hD : 0 < D)
    (hab : D ≤ a + b) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    1 / (a * b) ≤ (D / 2) ^ (-θ) * (a ^ (-(2 - θ)) + b ^ (-(2 - θ))) := by
  have key : ∀ a b : ℝ, 0 < a → 0 < b → a ≤ b → D ≤ a + b →
      1 / (a * b) ≤ (D / 2) ^ (-θ) * a ^ (-(2 - θ)) := by
    intro a b ha hb hle hab
    have hb2 : D / 2 ≤ b := by linarith
    have h1 : b ^ (-θ) ≤ (D / 2) ^ (-θ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hb2 (by linarith)
    have hp : (0 : ℝ) ≤ 1 - θ := by linarith
    have hap : a ^ (1 - θ) ≤ b ^ (1 - θ) := Real.rpow_le_rpow ha.le hle hp
    have hA : a ^ (-(2 - θ)) = (a * a ^ (1 - θ))⁻¹ := by
      rw [Real.rpow_neg ha.le, show 2 - θ = 1 + (1 - θ) by ring, Real.rpow_add ha, Real.rpow_one]
    have hB : b ^ (-θ) = b ^ (1 - θ) / b := by
      rw [Real.rpow_neg hb.le, show θ = 1 - (1 - θ) by ring, Real.rpow_sub hb, Real.rpow_one]
      field_simp
      rw [show 1 - (1 - (1 - θ)) = 1 - θ by ring]
    have hapos : 0 < a ^ (1 - θ) := Real.rpow_pos_of_pos ha _
    have hbpos : 0 < b ^ (1 - θ) := Real.rpow_pos_of_pos hb _
    calc 1 / (a * b) ≤ b ^ (-θ) * a ^ (-(2 - θ)) := by
          rw [hA, hB, div_le_iff₀ (by positivity)]
          field_simp
          exact hap
      _ ≤ (D / 2) ^ (-θ) * a ^ (-(2 - θ)) := by
          gcongr
  have hA0 : 0 ≤ a ^ (-(2 - θ)) := Real.rpow_nonneg ha.le _
  have hB0 : 0 ≤ b ^ (-(2 - θ)) := Real.rpow_nonneg hb.le _
  have hD0 : 0 ≤ (D / 2) ^ (-θ) := Real.rpow_nonneg (by positivity) _
  rcases le_total a b with h | h
  · calc 1 / (a * b) ≤ (D / 2) ^ (-θ) * a ^ (-(2 - θ)) := key a b ha hb h hab
      _ ≤ _ := by gcongr; linarith
  · calc 1 / (a * b) = 1 / (b * a) := by rw [mul_comm]
      _ ≤ (D / 2) ^ (-θ) * b ^ (-(2 - θ)) := key b a hb ha h (by linarith)
      _ ≤ _ := by gcongr; linarith
lemma norm_sub_lb {c δ : ℝ} (t : ℝ) {w : ℂ} (hw : w.re ≤ c - δ) :
    min δ 1 / 2 * (1 + |t - w.im|) ≤ ‖(c : ℂ) + t * I - w‖ := by
  have h1 := re_le_norm_sub c t w
  have h2 := abs_sub_im_le_norm_sub c t w
  have h3 : min δ 1 ≤ δ := min_le_left _ _
  have h4 : min δ 1 ≤ 1 := min_le_right _ _
  have h5 := abs_nonneg (t - w.im)
  nlinarith
lemma norm_add_one_lb {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    1 / 2 * (1 + |t|) ≤ ‖(c : ℂ) + t * I + 1‖ := by
  have h1 := one_le_norm_line_add_one hc t
  have h2 : |t| ≤ ‖(c : ℂ) + t * I + 1‖ := by
    rw [line_add_one]; exact abs_im_le_norm_line _ t
  linarith
lemma integrable_one_add_abs_rpow {r : ℝ} (hr : 1 < r) (v : ℝ) :
    Integrable fun t : ℝ => (1 + |t - v|) ^ (-r) := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)
  simpa [Real.norm_eq_abs] using h.comp_sub_right v
lemma integral_one_add_abs_rpow (r v : ℝ) :
    ∫ t : ℝ, (1 + |t - v|) ^ (-r) = ∫ t : ℝ, (1 + |t|) ^ (-r) :=
  integral_sub_right_eq_self (fun t : ℝ => (1 + |t|) ^ (-r)) v
theorem integral_norm_kernel_two_le {δ θ : ℝ} (hδ : 0 < δ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x c : ℝ, 0 < x → 0 < c → ∀ w : ℂ, w.re ≤ c - δ →
      Integrable (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I + 1))) ∧
      ∫ t : ℝ, ‖(x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I + 1))‖
        ≤ K * x ^ c * (1 + ‖w‖) ^ (-θ) := by
  set r : ℝ := 2 - θ with hr_def
  have hr : 1 < r := by rw [hr_def]; linarith
  set m : ℝ := min δ 1 / 2 with hm_def
  have hm : 0 < m := by rw [hm_def]; exact half_pos (lt_min hδ one_pos)
  set J : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-r) with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun t => Real.rpow_nonneg (by positivity) _
  set A : ℝ := m ^ (-r) + (1 / 2 : ℝ) ^ (-r) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨(6⁻¹ : ℝ) ^ (-θ) * A * J, by positivity, ?_⟩
  intro x c hx hc w hw
  have hwc : w.re < c := by linarith
  set D : ℝ := max 1 ‖w + 1‖ with hD_def
  have hD : 0 < D := lt_of_lt_of_le one_pos (le_max_left _ _)
  set C : ℝ := x ^ c * (D / 2) ^ (-θ) with hC
  have hC0 : 0 ≤ C := by positivity
  set h : ℝ → ℝ := fun t => C * (m ^ (-r) * (1 + |t - w.im|) ^ (-r) +
    (1 / 2 : ℝ) ^ (-r) * (1 + |t - 0|) ^ (-r)) with hh
  have hint : Integrable h :=
    (((integrable_one_add_abs_rpow hr w.im).const_mul _).add
      ((integrable_one_add_abs_rpow hr 0).const_mul _)).const_mul _
  have hpt : ∀ t : ℝ, ‖(x : ℂ) ^ ((c : ℂ) + t * I) /
      (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I + 1))‖ ≤ h t := by
    intro t
    set a := ‖(c : ℂ) + t * I - w‖
    set b := ‖(c : ℂ) + t * I + 1‖
    have ha : 0 < a := norm_pos_iff.2 (line_sub_ne_zero t hwc)
    have hb : 0 < b := norm_pos_iff.2 (line_add_one_ne_zero hc t)
    have hDab : D ≤ a + b := by
      refine max_le (by have := one_le_norm_line_add_one hc.le t; linarith) ?_
      have : w + 1 = ((c : ℂ) + t * I + 1) - ((c : ℂ) + t * I - w) := by ring
      rw [this]
      exact (norm_sub_le _ _).trans (by linarith)
    have hab := one_div_mul_le_rpow ha hb hD hDab hθ0 hθ1.le
    have hal : a ^ (-r) ≤ m ^ (-r) * (1 + |t - w.im|) ^ (-r) := by
      rw [← Real.mul_rpow hm.le (by positivity)]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (norm_sub_lb t hw) (by linarith)
    have hbl : b ^ (-r) ≤ (1 / 2 : ℝ) ^ (-r) * (1 + |t - 0|) ^ (-r) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity), sub_zero]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (norm_add_one_lb hc.le t) (by linarith)
    rw [norm_div, norm_cpow_line hx, norm_mul, div_eq_mul_one_div]
    simp only [hh, hC]
    rw [mul_assoc]
    gcongr
    refine hab.trans ?_
    rw [hr_def] at hal hbl
    gcongr
  refine ⟨?_, ?_⟩
  · refine hint.mono' ?_ (ae_of_all _ hpt)
    exact ((continuous_cpow_line hx c).div (by fun_prop) fun t =>
      mul_ne_zero (line_sub_ne_zero t hwc) (line_add_one_ne_zero hc t)).aestronglyMeasurable
  · calc _ ≤ ∫ t, h t := integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _) hint
          (ae_of_all _ hpt)
      _ = C * A * J := by
          simp only [hh]
          rw [integral_const_mul, integral_add ((integrable_one_add_abs_rpow hr w.im).const_mul _)
            ((integrable_one_add_abs_rpow hr 0).const_mul _), integral_const_mul,
            integral_const_mul, integral_one_add_abs_rpow, integral_one_add_abs_rpow]
          rw [hA]; ring
      _ ≤ _ := by
          rw [hC]
          have hw1 : (1 + ‖w‖) / 6 ≤ D / 2 := by
            have : ‖w‖ ≤ ‖w + 1‖ + 1 := by
              have := norm_sub_le (w + 1) 1; simpa using this
            have h1 : ‖w + 1‖ ≤ D := le_max_right _ _
            have h2 : (1 : ℝ) ≤ D := le_max_left _ _
            linarith
          have hθ' : (D / 2) ^ (-θ) ≤ (6⁻¹ : ℝ) ^ (-θ) * (1 + ‖w‖) ^ (-θ) := by
            rw [← Real.mul_rpow (by norm_num) (by positivity)]
            exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
          calc x ^ c * (D / 2) ^ (-θ) * A * J
              ≤ x ^ c * ((6⁻¹ : ℝ) ^ (-θ) * (1 + ‖w‖) ^ (-θ)) * A * J := by gcongr
            _ = _ := by ring
end Erdos985.Analytic.PerronAux
end
section
open Complex MeasureTheory Set
namespace Erdos985.Analytic
open PerronAux
theorem perron_cesaro (y c : ℝ) (hy : 0 < y) (hc : 0 < c) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (y : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (max 0 (1 - 1 / y) : ℝ) :=
  PerronKernel.perron_cesaro_aux y c hy hc
theorem perron_residue (x c : ℝ) (hx : 1 ≤ x) (hc : 0 < c) (w : ℂ) (hw : w.re < c)
    (hw0 : w ≠ 0) (hw1 : w ≠ -1) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (x : ℂ) ^ w / (w * (w + 1)) - 1 / w + (x : ℂ) ^ (-1 : ℂ) / (1 + w) :=
  PerronKernel.perron_residue_aux x c hx hc w hw hw0 hw1
theorem perron_residue_zero (x c : ℝ) (hx : 1 ≤ x) (hc : 0 < c) (w : ℂ) (hw : w = 0) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = (Real.log x : ℂ) - 1 + (x : ℂ) ^ (-1 : ℂ) := by
  subst hw
  have hx0 : 0 < x := by linarith
  have key := perron_prof (c := c) hx0 (-1) 0 (-1) 0 1 0 0 1
    (by simp) (by simpa using hc) (by simpa using hc)
    (by simpa using hc) (by simpa using (show 0 < c + 1 by linarith))
    (fun _ => by ring) (F := fun s => 1 / ((s - 0) * s * (s + 1)))
    (fun t => by
      have h0 := line_ne_zero hc t
      have h1 := line_add_one_ne_zero hc t
      simp only [add_zero, sub_zero]
      field_simp
      ring)
    (integrable_div_line_three hc (G := fun _ => (1 : ℂ)) continuous_const (B := 1)
      (fun _ => by simp) (w := 0) (by simpa using hc))
  simp only [mul_one_div] at key
  rw [key, prof, indicator_of_mem (show x⁻¹ ∈ Ioc (0 : ℝ) 1 from
    ⟨inv_pos.2 hx0, inv_le_one_of_one_le₀ hx⟩), cpow_neg_one, Real.log_inv]
  push_cast
  simp only [cpow_one, cpow_zero]
  ring
theorem perron_residue_neg_one (x c : ℝ) (hx : 1 ≤ x) (hc : 0 < c) (w : ℂ) (hw : w = -1) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))
      = 1 - (x : ℂ) ^ (-1 : ℂ) - (x : ℂ) ^ (-1 : ℂ) * (Real.log x : ℂ) := by
  subst hw
  have hx0 : 0 < x := by linarith
  have key := perron_prof (c := c) hx0 1 1 1 (-1) 0 0 1 0
    (by simp) (by simpa using (show 0 < c + 1 by linarith)) (by simpa using hc)
    (by simpa using (show 0 < c + 1 by linarith)) (by simpa using hc)
    (fun _ => by ring) (F := fun s => 1 / ((s - -1) * s * (s + 1)))
    (fun t => by
      have h0 := line_ne_zero hc t
      have h1 := line_add_one_ne_zero hc t
      simp only [add_zero, sub_neg_eq_add]
      field_simp
      ring)
    (integrable_div_line_three hc (G := fun _ => (1 : ℂ)) continuous_const (B := 1)
      (fun _ => by simp) (w := -1) (by simp; linarith))
  simp only [mul_one_div] at key
  rw [key, prof, indicator_of_mem (show x⁻¹ ∈ Ioc (0 : ℝ) 1 from
    ⟨inv_pos.2 hx0, inv_le_one_of_one_le₀ hx⟩), cpow_neg_one, Real.log_inv]
  push_cast
  simp only [cpow_one, cpow_zero]
  ring
theorem perron_residue_integrable (x c : ℝ) (hx : 0 < x) (hc : 0 < c) (w : ℂ) (hw : w.re < c) :
    Integrable fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) :=
  integrable_perron_kernel hx hc hw
theorem perron_pair_integral_norm_le {δ θ : ℝ} (hδ : 0 < δ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x c : ℝ, 0 < x → 0 < c → ∀ w : ℂ, w.re ≤ c - δ →
      Integrable (fun t : ℝ => (x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I + 1))) ∧
      ∫ t : ℝ, ‖(x : ℂ) ^ ((c : ℂ) + t * I) /
        (((c : ℂ) + t * I - w) * ((c : ℂ) + t * I + 1))‖
        ≤ K * x ^ c * (1 + ‖w‖) ^ (-θ) :=
  integral_norm_kernel_two_le hδ hθ0 hθ1
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction MeasureTheory
open scoped Classical
variable {N : ℕ} [NeZero N]
noncomputable def parity (χ : DirichletCharacter ℂ N) : ℕ := if χ.Even then 0 else 1
noncomputable def gammaLogDeriv (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  -(1 / 2) * (Real.log Real.pi : ℂ) + (1 / 2) * digamma ((s + parity χ) / 2)
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic.StepAAux
open Complex
theorem hasDerivAt_Gamma_digamma {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt Gamma (Gamma w * digamma w) w := by
  have hd : DifferentiableAt ℂ Gamma w := differentiableAt_Gamma w fun m h => by
    rw [h] at hw; simp at hw; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  convert hd.hasDerivAt using 1
  all_goals try with_reducible_and_instances rfl
  rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Gamma_ne_zero_of_re_pos hw)]
theorem hasDerivAt_Gammaℝ {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt Gammaℝ (Gammaℝ w * (-(1 / 2) * (Real.log Real.pi : ℂ)
      + (1 / 2) * digamma (w / 2))) w := by
  have h1 : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) w := by
    simpa using ((hasDerivAt_id w).neg.div_const 2)
  have h2 := h1.const_cpow (c := (Real.pi : ℂ)) (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h3 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) w := by
    simpa using (hasDerivAt_id w).div_const 2
  have hw2 : 0 < (w / 2).re := by simp; linarith
  have h4 := (hasDerivAt_Gamma_digamma hw2).comp w h3
  have h5 := h2.mul h4
  have hlog : Complex.log (Real.pi : ℂ) = (Real.log Real.pi : ℂ) :=
    (ofReal_log Real.pi_pos.le).symm
  convert h5 using 1
  all_goals try with_reducible_and_instances rfl
  · rfl
  · rw [hlog, Gammaℝ_def]; simp only [Function.comp_apply]; ring
variable {N : ℕ}
end Erdos985.Analytic.StepAAux
end
section
namespace Erdos985.Analytic.XiOrderAux
open Real
def LogGrowth (F : ℂ → ℂ) : Prop :=
  ∃ K a b : ℝ, 0 ≤ a ∧ 3 ≤ b ∧ ∀ s, ‖F s‖ ≤ K * exp (a * ((‖s‖ + b) * log (‖s‖ + b)))
lemma one_le_log_of_three_le {u : ℝ} (hu : 3 ≤ u) : 1 ≤ log u := by
  have h3 : exp 1 < 3 := lt_of_lt_of_le exp_one_lt_d9 (by norm_num)
  rw [le_log_iff_exp_le (by linarith)]
  linarith
lemma ulogu_mono {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) : u * log u ≤ v * log v :=
  mul_le_mul huv (log_le_log (by linarith) huv) (log_nonneg hu) (by linarith)
lemma expo_mono {a a' b b' y y' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hb : 3 ≤ b) (hy : 0 ≤ y)
    (hle : y + b ≤ y' + b') :
    a * ((y + b) * log (y + b)) ≤ a' * ((y' + b') * log (y' + b')) := by
  have h1 : 1 ≤ log (y + b) := one_le_log_of_three_le (by linarith)
  have h2 : (y + b) * log (y + b) ≤ (y' + b') * log (y' + b') :=
    ulogu_mono (by linarith) hle
  have h3 : 0 ≤ (y' + b') * log (y' + b') := by nlinarith
  exact mul_le_mul haa h2 (by nlinarith) (ha.trans haa)
lemma LogGrowth.nonneg_K {F : ℂ → ℂ} {K a b : ℝ}
    (h : ∀ s, ‖F s‖ ≤ K * exp (a * ((‖s‖ + b) * log (‖s‖ + b)))) : 0 ≤ K :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0)) (exp_pos _)
lemma LogGrowth.mono {F : ℂ → ℂ} {K a b : ℝ} (ha : 0 ≤ a) (hb : 3 ≤ b)
    (h : ∀ s, ‖F s‖ ≤ K * exp (a * ((‖s‖ + b) * log (‖s‖ + b)))) {a' b' : ℝ} (haa : a ≤ a')
    (hbb : b ≤ b') : ∀ s, ‖F s‖ ≤ K * exp (a' * ((‖s‖ + b') * log (‖s‖ + b'))) := by
  intro s
  refine (h s).trans (mul_le_mul_of_nonneg_left ?_ (LogGrowth.nonneg_K h))
  exact exp_le_exp.2 (expo_mono ha haa hb (norm_nonneg _) (by linarith))
lemma LogGrowth.congr {F G : ℂ → ℂ} (hF : LogGrowth F) (h : ∀ s, F s = G s) : LogGrowth G := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  exact ⟨K, a, b, ha, hb, fun s => h s ▸ hK s⟩
lemma LogGrowth.const (c : ℂ) : LogGrowth (fun _ => c) :=
  ⟨‖c‖, 0, 3, le_rfl, le_rfl, fun s => by simp⟩
lemma LogGrowth.add {F G : ℂ → ℂ} (hF : LogGrowth F) (hG : LogGrowth G) :
    LogGrowth (fun s => F s + G s) := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  obtain ⟨K', a', b', ha', hb', hK'⟩ := hG
  refine ⟨K + K', max a a', max b b', le_max_of_le_left ha, le_max_of_le_left hb, fun s => ?_⟩
  have h1 := LogGrowth.mono ha hb hK (le_max_left a a') (le_max_left b b') s
  have h2 := LogGrowth.mono ha' hb' hK' (le_max_right a a') (le_max_right b b') s
  calc ‖F s + G s‖ ≤ ‖F s‖ + ‖G s‖ := norm_add_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add h1 h2
lemma LogGrowth.mul {F G : ℂ → ℂ} (hF : LogGrowth F) (hG : LogGrowth G) :
    LogGrowth (fun s => F s * G s) := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  obtain ⟨K', a', b', ha', hb', hK'⟩ := hG
  refine ⟨K * K', a + a', max b b', add_nonneg ha ha', le_max_of_le_left hb, fun s => ?_⟩
  have h1 := LogGrowth.mono ha hb hK le_rfl (le_max_left b b') s
  have h2 := LogGrowth.mono ha' hb' hK' le_rfl (le_max_right b b') s
  rw [norm_mul]
  calc ‖F s‖ * ‖G s‖ ≤ _ := mul_le_mul h1 h2 (norm_nonneg _)
        (mul_nonneg (LogGrowth.nonneg_K hK) (exp_pos _).le)
    _ = _ := by rw [add_mul a a', exp_add]; ring
lemma LogGrowth.comp {F : ℂ → ℂ} (hF : LogGrowth F) {g : ℂ → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hg : ∀ s, ‖g s‖ ≤ ‖s‖ + d) : LogGrowth (fun s => F (g s)) := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  refine ⟨K, a, b + d, ha, by linarith, fun s => (hK (g s)).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (LogGrowth.nonneg_K hK)
  exact expo_mono ha le_rfl hb (norm_nonneg _) (by linarith [hg s])
end Erdos985.Analytic.XiOrderAux
end
section
namespace Erdos985.Analytic.XiOrderAux
open Real Set MeasureTheory
open scoped Nat
lemma exp_neg_le_factorial_mul {y : ℝ} (hy : 0 < y) (m : ℕ) : exp (-y) ≤ m ! * y⁻¹ ^ m := by
  have h := pow_div_factorial_le_exp (x := y) (hx := hy.le) (n := m)
  have hpos : 0 < y ^ m / m ! := by positivity
  rw [exp_neg]
  calc (exp y)⁻¹ ≤ (y ^ m / m !)⁻¹ := inv_anti₀ hpos h
    _ = m ! * y⁻¹ ^ m := by rw [inv_div, inv_pow, div_eq_mul_inv]
noncomputable def domFun : ℝ → ℝ :=
  (Ioc 0 1).indicator (fun _ => (1 : ℝ)) + (Ioi 1).indicator (fun t => t ^ (-2 : ℝ))
lemma integrableOn_domFun : IntegrableOn domFun (Ioi 0) := by
  have h1 : Integrable ((Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  have h2 : Integrable ((Ioi (1 : ℝ)).indicator (fun t : ℝ => t ^ (-2 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).integrable_indicator measurableSet_Ioi
  exact (h1.add h2).integrableOn
lemma integrand_bound (P : WeakFEPair ℂ) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (hg : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t))
    (s : ℂ) (m : ℕ) (hm : ‖s‖ + P.k + 1 ≤ m) (t : ℝ) (ht : 0 < t) :
    ‖(t : ℂ) ^ (s - 1) • P.f_modif t‖ ≤ (C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m) * domFun t := by
  have hsre : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
  have hk := P.hk
  have hA : 0 ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m := by positivity
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
  rcases lt_trichotomy t 1 with h1 | rfl | h1
  ·
    have hdom : domFun t = 1 := by
      simp [domFun, indicator, ht, h1.le, not_lt.2 h1.le]
    rw [hdom, mul_one]
    have hfm : P.f_modif t = (P.ε * ((1 / t) ^ P.k : ℝ)) • (P.g (1 / t) - P.g₀) := by
      have hfe := P.h_feq (1 / t) (by simpa using ht)
      rw [one_div_one_div] at hfe
      simp only [WeakFEPair.f_modif, Pi.add_apply, indicator, mem_Ioi, mem_Ioo, ht, h1,
        and_self, ite_true, not_lt.2 h1.le, ite_false, zero_add, hfe, smul_sub]
      congr 2
      rw [one_div, inv_rpow ht.le, rpow_neg ht.le]
    have h1t : 1 < 1 / t := by rw [lt_one_div one_pos ht, div_one]; exact h1
    rw [hfm, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hgb := hg (1 / t) h1t
    have he := exp_neg_le_factorial_mul (show 0 < p * (1 / t) by positivity) m
    rw [neg_mul] at hgb
    have hcalc : t ^ (s.re - 1) * (1 / t) ^ P.k * ((1 / t) ⁻¹ ^ m) ≤ 1 := by
      rw [one_div, inv_inv, inv_rpow ht.le, ← rpow_neg ht.le, ← rpow_natCast,
        ← rpow_add ht, ← rpow_add ht]
      apply rpow_le_one ht.le h1.le
      have := neg_abs_le s.re
      linarith
    calc t ^ (s.re - 1) * (‖P.ε‖ * (1 / t) ^ P.k * ‖P.g (1 / t) - P.g₀‖)
        ≤ t ^ (s.re - 1) * (‖P.ε‖ * (1 / t) ^ P.k * (C * (m ! * (p * (1 / t))⁻¹ ^ m))) := by
          gcongr
          exact hgb.trans (mul_le_mul_of_nonneg_left he hC)
      _ = C * ‖P.ε‖ * m ! * p⁻¹ ^ m * (t ^ (s.re - 1) * (1 / t) ^ P.k * ((1 / t) ⁻¹ ^ m)) := by
          rw [mul_inv, mul_pow]; ring
      _ ≤ C * ‖P.ε‖ * m ! * p⁻¹ ^ m * 1 := by gcongr
      _ ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m := by
          rw [mul_one]; gcongr; exact le_max_right _ _
  · have h0 : P.f_modif 1 = 0 := by simp [WeakFEPair.f_modif]
    rw [h0, norm_zero, mul_zero]
    exact mul_nonneg hA (by simp [domFun])
  ·
    have hdom : domFun t = t ^ (-2 : ℝ) := by
      simp [domFun, indicator, h1, not_le.2 h1]
    rw [hdom]
    have hfm : P.f_modif t = P.f t - P.f₀ := by
      simp [WeakFEPair.f_modif, indicator, h1, not_lt.2 h1.le]
    rw [hfm]
    have he := exp_neg_le_factorial_mul (show 0 < p * t by positivity) m
    have hfb := hf t h1
    rw [neg_mul] at hfb
    have ht0 : 0 < t := ht
    have hcalc : t ^ (s.re - 1) * t⁻¹ ^ m ≤ t ^ (-2 : ℝ) := by
      rw [inv_pow, ← rpow_natCast, ← rpow_neg ht.le, ← rpow_add ht]
      apply rpow_le_rpow_of_exponent_le h1.le
      have := le_abs_self s.re
      linarith
    calc t ^ (s.re - 1) * ‖P.f t - P.f₀‖
        ≤ t ^ (s.re - 1) * (C * (m ! * (p * t)⁻¹ ^ m)) := by
          gcongr
          exact hfb.trans (mul_le_mul_of_nonneg_left he hC)
      _ = C * 1 * m ! * p⁻¹ ^ m * (t ^ (s.re - 1) * t⁻¹ ^ m) := by
          rw [mul_inv, mul_pow]; ring
      _ ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m * t ^ (-2 : ℝ) := by
          gcongr
          exact le_max_left _ _
lemma Λ₀_bound (P : WeakFEPair ℂ) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (hg : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t))
    (s : ℂ) (m : ℕ) (hm : ‖s‖ + P.k + 1 ≤ m) :
    ‖P.Λ₀ s‖ ≤ (C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m) * ∫ t in Ioi 0, domFun t := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (integrableOn_domFun.const_mul _) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi
    (fun t ht => integrand_bound P hp hC hf hg s m hm t ht)
theorem Λ₀_logGrowth (P : WeakFEPair ℂ) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * exp (-p * t))
    (hg : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * exp (-p * t)) : LogGrowth P.Λ₀ := by
  set I0 := ∫ t in Ioi 0, domFun t
  set Q := max 1 p⁻¹
  have hQ : 1 ≤ Q := le_max_left _ _
  have hk := P.hk
  set b := P.k + 5
  refine ⟨C * max 1 ‖P.ε‖ * I0, 1 + log Q, b, by linarith [log_nonneg hQ], by linarith,
    fun s => ?_⟩
  set m := ⌈‖s‖ + P.k + 1⌉₊
  have hm : ‖s‖ + P.k + 1 ≤ m := Nat.le_ceil _
  have hm' : (m : ℝ) ≤ ‖s‖ + b := by
    have := Nat.ceil_lt_add_one (show 0 ≤ ‖s‖ + P.k + 1 by positivity)
    linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith [norm_nonneg s]
  have hI0 : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioi (fun t _ => by
    simp only [domFun, Pi.add_apply]
    exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (indicator_nonneg (fun t ht => rpow_nonneg (le_of_lt (lt_trans zero_lt_one ht)) _) _))
  refine (Λ₀_bound P hp hC hf hg s m hm).trans ?_
  have hfac : (m ! : ℝ) * p⁻¹ ^ m ≤ exp ((1 + log Q) * ((‖s‖ + b) * log (‖s‖ + b))) := by
    have h1 : (m ! : ℝ) * p⁻¹ ^ m ≤ ((m : ℝ) * Q) ^ m := by
      rw [mul_pow]
      gcongr
      · exact_mod_cast Nat.factorial_le_pow m
      · exact le_max_right _ _
    have h2 : ((m : ℝ) * Q) ^ m = exp (m * log (m * Q)) := by
      rw [← log_pow, exp_log (by positivity)]
    have hL : 1 ≤ log (‖s‖ + b) := one_le_log_of_three_le (by linarith [norm_nonneg s])
    have hlogQ : 0 ≤ log Q := log_nonneg hQ
    have h3 : (m : ℝ) * log (m * Q) ≤ (1 + log Q) * ((‖s‖ + b) * log (‖s‖ + b)) := by
      rw [log_mul (by positivity) (by positivity)]
      have e1 : (m : ℝ) * log m ≤ (‖s‖ + b) * log (‖s‖ + b) := ulogu_mono hm1 hm'
      have e2 : (m : ℝ) * log Q ≤ (‖s‖ + b) * log (‖s‖ + b) * log Q := by
        have : (m : ℝ) ≤ (‖s‖ + b) * log (‖s‖ + b) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hlogQ
      nlinarith
    rw [h2] at h1
    exact h1.trans (exp_le_exp.2 h3)
  have hE : 0 ≤ C * max 1 ‖P.ε‖ := by positivity
  calc C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m * I0 = C * max 1 ‖P.ε‖ * I0 * (m ! * p⁻¹ ^ m) := by ring
    _ ≤ _ := by gcongr
end Erdos985.Analytic.XiOrderAux
end
section
namespace Erdos985.Analytic.XiOrderAux
open Real Set Filter Asymptotics HurwitzZeta
lemma exp_bound_of_isBigO {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0)) {p : ℝ} (hp : 0 ≤ p)
    (h : F =O[atTop] fun x => exp (-p * x)) :
    ∃ C, 0 ≤ C ∧ ∀ t, 1 < t → |F t| ≤ C * exp (-p * t) := by
  obtain ⟨c, hc'⟩ := h.bound
  obtain ⟨T, hT⟩ := eventually_atTop.1 hc'
  set T' := max T 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := T')).exists_bound_of_continuousOn
    (hc.mono (fun x hx => lt_of_lt_of_le zero_lt_one hx.1))
  refine ⟨max (max c 0) (max M 0 * exp (p * T')), by positivity, fun t ht => ?_⟩
  rcases le_total T' t with h1 | h1
  · have := hT t ((le_max_left _ _).trans h1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    exact (le_max_left _ _).trans (le_max_left _ _)
  · have h2 := hM t ⟨ht.le, h1⟩
    rw [Real.norm_eq_abs] at h2
    calc |F t| ≤ max M 0 := h2.trans (le_max_left _ _)
      _ ≤ max M 0 * (exp (p * T') * exp (-p * t)) := by
          refine le_mul_of_one_le_right (le_max_right _ _) ?_
          rw [← exp_add, one_le_exp_iff]
          nlinarith
      _ = (max M 0 * exp (p * T')) * exp (-p * t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le
lemma combine_bounds {f g : ℝ → ℝ} {p₁ p₂ C₁ C₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hf : ∀ t, 1 < t → f t ≤ C₁ * exp (-p₁ * t)) (hg : ∀ t, 1 < t → g t ≤ C₂ * exp (-p₂ * t)) :
    ∃ p C, 0 < p ∧ 0 ≤ C ∧ (∀ t, 1 < t → f t ≤ C * exp (-p * t)) ∧
      (∀ t, 1 < t → g t ≤ C * exp (-p * t)) := by
  refine ⟨min p₁ p₂, max C₁ C₂, lt_min hp₁ hp₂, le_max_of_le_left hC₁, fun t ht => ?_,
    fun t ht => ?_⟩
  · refine (hf t ht).trans (mul_le_mul (le_max_left _ _) (exp_le_exp.2 ?_) (exp_pos _).le
      (le_max_of_le_left hC₁))
    nlinarith [min_le_left p₁ p₂]
  · refine (hg t ht).trans (mul_le_mul (le_max_right _ _) (exp_le_exp.2 ?_) (exp_pos _).le
      (le_max_of_le_left hC₁))
    nlinarith [min_le_right p₁ p₂]
lemma even_logGrowth (a : UnitAddCircle) : LogGrowth (hurwitzEvenFEPair a).Λ₀ := by
  obtain ⟨p₁, hp₁, h₁⟩ := isBigO_atTop_evenKernel_sub a
  obtain ⟨p₂, hp₂, h₂⟩ := isBigO_atTop_cosKernel_sub a
  obtain ⟨C₁, hC₁, hb₁⟩ := exp_bound_of_isBigO
    ((continuousOn_evenKernel a).sub continuousOn_const) hp₁.le h₁
  obtain ⟨C₂, hC₂, hb₂⟩ := exp_bound_of_isBigO
    ((continuousOn_cosKernel a).sub continuousOn_const) hp₂.le h₂
  obtain ⟨p, C, hp, hC, hf, hg⟩ := combine_bounds hp₁ hp₂ hC₁ hC₂ hb₁ hb₂
  refine Λ₀_logGrowth _ hp hC (fun t ht => ?_) (fun t ht => ?_)
  · have : (hurwitzEvenFEPair a).f t - (hurwitzEvenFEPair a).f₀ =
        ((evenKernel a t - if a = 0 then 1 else 0 : ℝ) : ℂ) := by
      simp only [hurwitzEvenFEPair, Function.comp_apply]
      split_ifs <;> simp
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hf t ht
  · have : (hurwitzEvenFEPair a).g t - (hurwitzEvenFEPair a).g₀ =
        ((cosKernel a t - 1 : ℝ) : ℂ) := by
      simp [hurwitzEvenFEPair]
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hg t ht
lemma completedHurwitzZetaEven₀_logGrowth (a : UnitAddCircle) :
    LogGrowth (completedHurwitzZetaEven₀ a) := by
  refine (((even_logGrowth a).comp (g := fun s => s / 2) le_rfl (fun s => ?_)).mul
    (LogGrowth.const (1 / 2))).congr (fun s => ?_)
  · rw [norm_div, Complex.norm_two, add_zero]
    linarith [norm_nonneg s]
  · simp only [completedHurwitzZetaEven₀]; ring
end Erdos985.Analytic.XiOrderAux
end
section
open Complex
namespace Erdos985.Analytic
noncomputable def xiZeta (s : ℂ) : ℂ := s * (s - 1) * completedRiemannZeta₀ s + 1
theorem differentiable_xiZeta : Differentiable ℂ xiZeta := by
  unfold xiZeta
  have := differentiable_completedZeta₀
  fun_prop
theorem xiZeta_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    xiZeta s = s * (s - 1) * completedRiemannZeta s := by
  have h1 : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  have h2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  rw [xiZeta, completedRiemannZeta_eq]
  field_simp
  ring
theorem xiZeta_zero : xiZeta 0 = 1 := by simp [xiZeta]
open XiOrderAux in
theorem growth_of_logGrowth {F : ℂ → ℂ} (hF : LogGrowth F) :
    ∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ * Real.log (‖s‖ + 2)) := by
  obtain ⟨K, a, b, ha, hb, h⟩ := hF
  have hK : 0 ≤ K := LogGrowth.nonneg_K h
  set lb := Real.log b
  have hlb : 0 ≤ lb := Real.log_nonneg (by linarith)
  set C₀ := a * (2 * lb + 1 + 2 * b)
  set D := a * (b * (lb + 1))
  refine ⟨max (K * Real.exp D) C₀, fun s => (h s).trans ?_⟩
  set u := ‖s‖
  have hu : 0 ≤ u := norm_nonneg s
  set ℓ := Real.log (u + 2)
  have hℓ2 : (1 / 2 : ℝ) ≤ ℓ := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hℓu : ℓ ≤ u + 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < u + 2 by linarith); linarith
  have hL : 0 ≤ u * ℓ := by positivity
  have h1 : Real.log (u + b) ≤ lb + ℓ := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have h2 : u ≤ 2 * (u * ℓ) := by nlinarith
  have key : a * ((u + b) * Real.log (u + b)) ≤ C₀ * (u * ℓ) + D := by
    have e : (u + b) * Real.log (u + b) ≤ (2 * lb + 1 + 2 * b) * (u * ℓ) + b * (lb + 1) := by
      calc (u + b) * Real.log (u + b) ≤ (u + b) * (lb + ℓ) :=
            mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = lb * u + u * ℓ + b * lb + b * ℓ := by ring
        _ ≤ lb * (2 * (u * ℓ)) + u * ℓ + b * lb + b * (2 * (u * ℓ) + 1) := by
            gcongr; linarith
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left e ha
    simp only [C₀, D]; nlinarith
  calc K * Real.exp (a * ((u + b) * Real.log (u + b)))
      ≤ K * Real.exp (C₀ * (u * ℓ) + D) := by gcongr
    _ = K * Real.exp D * Real.exp (C₀ * (u * ℓ)) := by
        rw [Real.exp_add]; ring
    _ ≤ max (K * Real.exp D) C₀ * Real.exp (max (K * Real.exp D) C₀ * (u * ℓ)) :=
        mul_le_mul (le_max_left _ _)
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hL))
          (Real.exp_pos _).le (le_max_of_le_left (by positivity))
    _ = _ := by ring_nf
theorem xiZeta_growth :
    ∃ C : ℝ, ∀ s : ℂ, ‖xiZeta s‖ ≤ C * Real.exp (C * ‖s‖ * Real.log (‖s‖ + 2)) := by
  open XiOrderAux in
  have hid : LogGrowth (fun s : ℂ => s) := by
    refine ⟨1, 1, 3, zero_le_one, le_rfl, fun s => ?_⟩
    have h3 : 1 ≤ Real.log (‖s‖ + 3) := one_le_log_of_three_le (by linarith [norm_nonneg s])
    have := Real.add_one_le_exp ‖s‖
    have : ‖s‖ ≤ (‖s‖ + 3) * Real.log (‖s‖ + 3) := by nlinarith [norm_nonneg s]
    have : Real.exp ‖s‖ ≤ Real.exp (1 * ((‖s‖ + 3) * Real.log (‖s‖ + 3))) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  open XiOrderAux in
  have h : LogGrowth xiZeta :=
    (((hid.mul (hid.add (LogGrowth.const (-1)))).mul
      (completedHurwitzZetaEven₀_logGrowth 0)).add (LogGrowth.const 1)).congr fun s => by
        simp only [xiZeta, completedRiemannZeta₀]; ring
  exact growth_of_logGrowth h
end Erdos985.Analytic
end
section
namespace Erdos985.Analytic.IdentityAux
open Complex MeasureTheory
theorem integrable_of_hasSum {ι : Type*} [Countable ι] {F : ι → ℝ → ℂ} {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f) (hF_int : ∀ i, Integrable (F i))
    (hF_sum : Summable fun i => ∫ t, ‖F i t‖) (hsum : ∀ t, HasSum (fun i => F i t) (f t)) :
    Integrable f := by
  refine ⟨hf, ?_⟩
  have h1 : ∀ t, ‖f t‖ₑ ≤ ∑' i, ‖F i t‖ₑ := fun t => by
    rw [← (hsum t).tsum_eq]; exact enorm_tsum_le_tsum_enorm
  unfold HasFiniteIntegral
  calc ∫⁻ t, ‖f t‖ₑ ≤ ∫⁻ t, ∑' i, ‖F i t‖ₑ := lintegral_mono h1
    _ = ∑' i, ∫⁻ t, ‖F i t‖ₑ := lintegral_tsum fun i => (hF_int i).1.enorm
    _ = ∑' i, ENNReal.ofReal (∫ t, ‖F i t‖) := by
        congr 1; funext i; rw [ofReal_integral_norm_eq_lintegral_enorm (hF_int i)]
    _ = ENNReal.ofReal (∑' i, ∫ t, ‖F i t‖) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => integral_nonneg fun _ => norm_nonneg _)
          hF_sum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top
variable {N : ℕ} [NeZero N]
end Erdos985.Analytic.IdentityAux
end
section
namespace Erdos985.Analytic.IdentityAux
open Complex MeasureTheory
noncomputable def kern (x t : ℝ) : ℂ :=
  (x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))
noncomputable def resKern (x : ℝ) (ρ : ℂ) (t : ℝ) : ℂ :=
  (x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - ρ) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))
noncomputable def pairTerm (x : ℝ) (ρ : ℂ) (t : ℝ) : ℂ :=
  (1 / ((2 : ℂ) + t * I - ρ) - 1 / (2 - ρ)) * kern x t
lemma line_ne_zero' (t : ℝ) : (2 : ℂ) + t * I ≠ 0 := fun h => by
  have := congrArg re h; simp at this
lemma line_add_one_ne_zero' (t : ℝ) : (2 : ℂ) + t * I + 1 ≠ 0 := fun h => by
  have := congrArg re h; simp at this; norm_num at this
lemma line_sub_ne_zero' {ρ : ℂ} (hρ : ρ.re < 2) (t : ℝ) : (2 : ℂ) + t * I - ρ ≠ 0 := fun h => by
  have := congrArg re h; simp at this; linarith
lemma two_sub_ne_zero' {ρ : ℂ} (hρ : ρ.re < 2) : (2 : ℂ) - ρ ≠ 0 := fun h => by
  have := congrArg re h; simp at this; linarith
lemma pairTerm_eq (x : ℝ) (ρ : ℂ) (t : ℝ) :
    pairTerm x ρ t = resKern x ρ t - (1 / (2 - ρ)) * kern x t := by
  unfold pairTerm resKern kern
  simp only [div_eq_mul_inv, mul_inv]
  ring
lemma integrable_kern {x : ℝ} (hx : 0 < x) : Integrable (kern x) := by
  have := PerronKernel.integrable_K 2 x two_pos hx
  unfold PerronKernel.K at this
  simp only [ofReal_ofNat] at this
  exact this
lemma integrable_resKern {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ : ρ.re < 2) :
    Integrable (resKern x ρ) := by
  have := perron_residue_integrable x 2 hx two_pos ρ (by simpa using hρ)
  simp only [ofReal_ofNat] at this
  exact this
lemma integrable_pairTerm {x : ℝ} (hx : 0 < x) {ρ : ℂ} (hρ : ρ.re < 2) :
    Integrable (pairTerm x ρ) := by
  have : pairTerm x ρ = fun t => resKern x ρ t - (1 / (2 - ρ)) * kern x t :=
    funext (pairTerm_eq x ρ)
  rw [this]
  exact (integrable_resKern hx hρ).sub ((integrable_kern hx).const_mul _)
lemma integral_kern {x : ℝ} (hx : 1 ≤ x) :
    ∫ t, kern x t = 2 * Real.pi * (1 - 1 / (x : ℂ)) := by
  have h := PerronKernel.perron_kernel x 2 (by linarith) two_pos
  simp only [ofReal_ofNat] at h
  rw [show (∫ t, kern x t) = _ from h, ite_eq_left_iff.2 (fun h => absurd hx h)]
  push_cast
  ring
lemma norm_pairTerm_le {x : ℝ} {ρ : ℂ} (hρ : ρ.re < 2) (t : ℝ) :
    ‖pairTerm x ρ t‖ ≤
      ‖(x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - ρ) * ((2 : ℂ) + t * I + 1))‖
        / ‖(2 : ℂ) - ρ‖ := by
  have h0 := line_ne_zero' t
  have h1 := line_add_one_ne_zero' t
  have h2 := line_sub_ne_zero' hρ t
  have h3 := two_sub_ne_zero' hρ
  have heq : pairTerm x ρ t = ((2 - ((2 : ℂ) + t * I)) / ((2 : ℂ) + t * I)) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - ρ) * ((2 : ℂ) + t * I + 1)))
        / (2 - ρ) := by
    unfold pairTerm kern
    field_simp
    ring
  rw [heq, norm_div, norm_mul]
  gcongr
  calc ‖(2 - ((2 : ℂ) + t * I)) / ((2 : ℂ) + t * I)‖ * _ ≤ 1 * _ := by
        gcongr
        rw [norm_div, div_le_one (norm_pos_iff.2 h0)]
        have e : (2 : ℂ) - ((2 : ℂ) + t * I) = -(t * I) := by ring
        rw [e, norm_neg, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
        have := abs_im_le_norm ((2 : ℂ) + t * I)
        simpa using this
    _ = _ := one_mul _
theorem integral_norm_pairTerm_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 < x → ∀ ρ : ℂ, ρ.re < 1 → ρ ≠ 0 →
      ∫ t, ‖pairTerm x ρ t‖ ≤ C * x ^ (2 : ℝ) / ‖ρ‖ ^ (1 + 1 / 2 : ℝ) := by
  obtain ⟨K, hK0, hK⟩ := perron_pair_integral_norm_le (δ := 1) (θ := 1 / 2) one_pos
    (by norm_num) (by norm_num)
  refine ⟨3 * K, by positivity, fun x hx ρ hρ hρ0 => ?_⟩
  obtain ⟨hint, hbd⟩ := hK x 2 hx two_pos ρ (by norm_num; exact hρ.le)
  simp only [ofReal_ofNat] at hint hbd
  have hρ2 : ρ.re < 2 := by linarith
  have ha : 1 < ‖(2 : ℂ) - ρ‖ := by
    have := re_le_norm ((2 : ℂ) - ρ); simp at this; linarith
  have hr : 0 < ‖ρ‖ := norm_pos_iff.2 hρ0
  calc ∫ t, ‖pairTerm x ρ t‖
      ≤ ∫ t : ℝ, ‖(x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - ρ) * ((2 : ℂ) + t * I + 1))‖
          / ‖(2 : ℂ) - ρ‖ :=
        integral_mono (integrable_pairTerm hx hρ2).norm (hint.norm.div_const _)
          (norm_pairTerm_le hρ2)
    _ = (∫ t : ℝ, ‖(x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - ρ) * ((2 : ℂ) + t * I + 1))‖)
          / ‖(2 : ℂ) - ρ‖ := integral_div _ _
    _ ≤ K * x ^ (2 : ℝ) * (1 + ‖ρ‖) ^ (-(1 / 2 : ℝ)) / ‖(2 : ℂ) - ρ‖ := by gcongr
    _ ≤ 3 * K * x ^ (2 : ℝ) / ‖ρ‖ ^ (1 + 1 / 2 : ℝ) := by
        have hle : ‖ρ‖ ≤ 3 * ‖(2 : ℂ) - ρ‖ := by
          have := norm_sub_le (2 : ℂ) ((2 : ℂ) - ρ)
          simp at this
          linarith
        have hsq : ‖ρ‖ ^ (1 / 2 : ℝ) ≤ (1 + ‖ρ‖) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hr.le (by linarith) (by norm_num)
        rw [Real.rpow_neg (by positivity), Real.rpow_add hr, Real.rpow_one]
        have hp1 : 0 < (1 + ‖ρ‖) ^ (1 / 2 : ℝ) := by positivity
        have hp2 : 0 < ‖ρ‖ ^ (1 / 2 : ℝ) := by positivity
        have hxk : 0 ≤ K * x ^ (2 : ℝ) := by positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc K * x ^ (2 : ℝ) * ((1 + ‖ρ‖) ^ (1 / 2 : ℝ))⁻¹ * (‖ρ‖ * ‖ρ‖ ^ (1 / 2 : ℝ))
            ≤ K * x ^ (2 : ℝ) * ((1 + ‖ρ‖) ^ (1 / 2 : ℝ))⁻¹
                * (3 * ‖(2 : ℂ) - ρ‖ * (1 + ‖ρ‖) ^ (1 / 2 : ℝ)) := by
              gcongr
          _ = 3 * K * x ^ (2 : ℝ) * ‖(2 : ℂ) - ρ‖ := by
              field_simp
end Erdos985.Analytic.IdentityAux
end
section
open Complex Filter Topology Set
namespace Erdos985.Analytic.BoundsAux
noncomputable def rD (x : ℝ) : ℝ := deriv (Real.log ∘ Real.Gamma) x
lemma digamma_ofReal {x : ℝ} (hx : 0 < x) : digamma (x : ℂ) = (rD x : ℂ) := by
  have hne : ∀ m : ℕ, (x : ℂ) ≠ -m := fun m h => by
    have := congrArg Complex.re h
    simp at this
    linarith [m.cast_nonneg (α := ℝ)]
  have hneR : ∀ m : ℕ, x ≠ -m := fun m h => by linarith [m.cast_nonneg (α := ℝ)]
  have h1 := ((Complex.differentiableAt_Gamma _ hne).hasDerivAt).comp_ofReal
  have h2 := ((Real.differentiableAt_Gamma hneR).hasDerivAt).ofReal_comp
  have heq : (fun t : ℝ => Complex.Gamma (t : ℂ)) = fun t => ((Real.Gamma t : ℝ) : ℂ) :=
    funext Complex.Gamma_ofReal
  rw [heq] at h1
  have hd := h1.unique h2
  rw [digamma_def, logDeriv_apply, hd, Complex.Gamma_ofReal, rD, Function.comp_def,
    deriv.log (Real.differentiableAt_Gamma hneR) (Real.Gamma_pos_of_pos hx).ne']
  push_cast
  rfl
lemma rD_bounds {x : ℝ} (hx : 1 < x) : Real.log (x - 1) ≤ rD x ∧ rD x ≤ Real.log x := by
  let f := Real.log ∘ Real.Gamma
  have hc : ConvexOn ℝ (Ioi 0) f := Real.convexOn_log_Gamma
  have h_rec (y : ℝ) (hy : 0 < y) : f (y + 1) = f y + Real.log y := by
    simp only [f, Function.comp_apply, Real.Gamma_add_one hy.ne',
      Real.log_mul hy.ne' (Real.Gamma_pos_of_pos hy).ne', add_comm]
  have hder {y : ℝ} (hy : 0 < y) : DifferentiableAt ℝ f y := by
    refine ((Real.differentiableAt_Gamma ?_).log (Real.Gamma_ne_zero ?_)) <;>
    exact fun m ↦ ne_of_gt (by linarith [m.cast_nonneg (α := ℝ)])
  constructor
  · refine (le_of_eq ?_).trans (hc.slope_le_deriv (mem_Ioi.mpr (by linarith : (0:ℝ) < x - 1))
      (mem_Ioi.mpr (by linarith : (0:ℝ) < x)) (by linarith) (hder (by linarith)))
    rw [slope_def_field, show x - (x - 1) = (1:ℝ) by ring, div_one]
    have := h_rec (x - 1) (by linarith)
    rw [show x - 1 + 1 = x by ring] at this
    linarith
  · refine (hc.deriv_le_slope (mem_Ioi.mpr (by linarith : (0:ℝ) < x))
      (mem_Ioi.mpr (by linarith : (0:ℝ) < x + 1)) (by linarith) (hder (by linarith))).trans
      (le_of_eq ?_)
    rw [slope_def_field, show x + 1 - x = (1:ℝ) by ring, div_one, h_rec x (by linarith)]
    ring
lemma log_sub_log_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Real.log a - Real.log b ≤ a / b - 1 := by
  rw [← Real.log_div ha.ne' hb.ne']
  exact Real.log_le_sub_one_of_pos (by positivity)
lemma tendsto_rD_sub {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ => rD (x + n) - rD (1 + n)) atTop (𝓝 0) := by
  have hC := tendsto_const_div_atTop_nhds_zero_nat (x + 4)
  have hC' := hC.neg
  rw [neg_zero] at hC'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hC' hC ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨l1, -⟩ := rD_bounds (x := x + n) (by linarith)
    obtain ⟨-, u2⟩ := rD_bounds (x := 1 + n) (by linarith)
    have := log_sub_log_le (a := 1 + n) (b := x + n - 1) (by linarith) (by linarith)
    have hq : (1 + n) / (x + n - 1) - 1 ≤ (x + 4) / n := by
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨-, u1⟩ := rD_bounds (x := x + n) (by linarith)
    obtain ⟨l2, -⟩ := rD_bounds (x := 1 + n) (by linarith)
    rw [show 1 + (n : ℝ) - 1 = n by ring] at l2
    have := log_sub_log_le (a := x + n) (b := n) (by linarith) (by linarith)
    have hq : (x + n) / n - 1 ≤ (x + 4) / n := by
      rw [div_sub_one (by linarith)]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith
lemma norm_term_le {w : ℂ} (hw : 1 / 2 < w.re) (k : ℕ) :
    ‖1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)‖ ≤ 2 * (‖w‖ + 1) / ((k : ℝ) + 1) ^ 2 := by
  have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  have hre : ((k : ℝ) + 1) / 2 ≤ ‖(k : ℂ) + w‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp
    linarith [k.cast_nonneg (α := ℝ)]
  have hkw : ((k : ℂ) + w) ≠ 0 := by
    intro h; rw [h, norm_zero] at hre; linarith [k.cast_nonneg (α := ℝ)]
  rw [div_sub_div _ _ hk1 hkw, norm_div, norm_mul]
  have e1 : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (k + 1)
  rw [e1]
  have hnum : ‖1 * ((k : ℂ) + w) - (k + 1) * 1‖ ≤ ‖w‖ + 1 := by
    rw [show 1 * ((k : ℂ) + w) - (k + 1) * 1 = w - 1 by ring]
    exact (norm_sub_le _ _).trans (by simp)
  have hk0 : (0 : ℝ) < k + 1 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ ‖w‖ + 1 := by positivity
  calc ‖1 * ((k : ℂ) + w) - (k + 1) * 1‖ * ((k : ℝ) + 1) ^ 2
      ≤ (‖w‖ + 1) * ((k : ℝ) + 1) ^ 2 := by gcongr
    _ ≤ 2 * (‖w‖ + 1) * (((k : ℝ) + 1) * ‖(k : ℂ) + w‖) := by
      nlinarith [mul_le_mul_of_nonneg_left hre (by positivity : 0 ≤ 2 * (‖w‖ + 1) * ((k : ℝ) + 1))]
lemma summable_inv_sq_succ : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa using this
lemma summable_term {w : ℂ} (hw : 1 / 2 < w.re) :
    Summable fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w) := by
  refine Summable.of_norm_bounded ?_ (norm_term_le hw)
  exact (summable_inv_sq_succ.mul_left (2 * (‖w‖ + 1))).congr (fun k => by ring)
lemma hasSum_digamma_real {x : ℝ} (hx : 1 / 2 < x) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + x)) (digamma x - digamma 1) := by
  have hx0 : 0 < x := by linarith
  have hx' : ∀ m : ℕ, (x : ℂ) ≠ -m := fun m h => by
    have := congrArg Complex.re h
    simp at this
    linarith [m.cast_nonneg (α := ℝ)]
  have h1' : ∀ m : ℕ, (1 : ℂ) ≠ -m := fun m h => by
    have := congrArg Complex.re h
    simp at this
    linarith [m.cast_nonneg (α := ℝ)]
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + x)) =
      (digamma x - digamma 1) - (digamma ((x + n : ℝ) : ℂ) - digamma ((1 + n : ℝ) : ℂ)) := by
    intro n
    push_cast
    rw [digamma_apply_add_nat hx' n, digamma_apply_add_nat h1' n, Finset.sum_sub_distrib]
    simp only [one_div, add_comm (1 : ℂ), add_comm (x : ℂ)]
    ring
  have hs := summable_term (w := (x : ℂ)) (by simpa using hx)
  rw [hs.hasSum_iff_tendsto_nat]
  simp_rw [hpart]
  rw [show nhds (digamma (x : ℂ) - digamma 1) = nhds (digamma (x : ℂ) - digamma 1 - 0) by simp]
  refine tendsto_const_nhds.sub ?_
  have : (fun n : ℕ => digamma ((x + n : ℝ) : ℂ) - digamma ((1 + n : ℝ) : ℂ)) =
      fun n : ℕ => ((rD (x + n) - rD (1 + n) : ℝ) : ℂ) := by
    funext n
    rw [digamma_ofReal (by positivity), digamma_ofReal (by positivity)]
    push_cast; ring
  rw [this, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp]
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_rD_sub hx0)
lemma differentiableOn_digamma :
    DifferentiableOn ℂ digamma {z : ℂ | 0 < z.re} := by
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hne : ∀ z ∈ {z : ℂ | 0 < z.re}, ∀ m : ℕ, z ≠ -m := fun z hz m h => by
    rw [h] at hz; simp at hz; linarith [m.cast_nonneg (α := ℝ)]
  have hG : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} := fun z hz =>
    (Complex.differentiableAt_Gamma z (hne z hz)).differentiableWithinAt
  have : digamma = fun z => deriv Gamma z / Gamma z := by
    funext z; rw [digamma_def, logDeriv_apply]
  rw [this]
  exact (hG.deriv ho).div hG (fun z hz => Complex.Gamma_ne_zero_of_re_pos hz)
lemma differentiableOn_tsum_term (R : ℝ) :
    DifferentiableOn ℂ (fun z => ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)))
      ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 R) := by
  refine differentiableOn_tsum_of_summable_norm (u := fun k : ℕ => 2 * (R + 1) / ((k : ℝ) + 1) ^ 2)
    (F := fun (k : ℕ) (z : ℂ) => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z))
    ?_ (fun k => ?_) ((isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball)
    (fun k z hz => ?_)
  · exact (summable_inv_sq_succ.mul_left (2 * (R + 1))).congr (fun k => by ring)
  · intro z hz
    have hkz : (k : ℂ) + z ≠ 0 := by
      intro h
      have h1 := congrArg Complex.re h
      have h2 : 1 / 2 < z.re := hz.1
      simp only [add_re, natCast_re, zero_re] at h1
      linarith [k.cast_nonneg (α := ℝ)]
    have : DifferentiableAt ℂ (fun z : ℂ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)) z := by
      fun_prop (disch := exact hkz)
    exact this.differentiableWithinAt
  · refine (norm_term_le hz.1 k).trans ?_
    have hz2 : ‖z‖ < R := by simpa using hz.2
    gcongr
lemma frequently_eq_one :
    ∃ᶠ z in 𝓝[≠] (1 : ℂ), (digamma z - digamma 1) =
      ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z)) := by
  let u : ℕ → ℂ := fun n => ((1 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have hu : Tendsto u atTop (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall (fun n => ?_)⟩
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ))
      rw [add_zero] at this
      have := (Complex.continuous_ofReal.tendsto _).comp this
      simpa [u, Function.comp_def] using this
    · simp only [mem_compl_iff, mem_singleton_iff, u]
      intro h
      have h1 := congrArg Complex.re h
      simp only [ofReal_re, one_re] at h1
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  refine hu.frequently (Frequently.of_forall (fun n => ?_))
  have hx : 1 / 2 < (1 + 1 / ((n : ℝ) + 1)) := by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact (hasSum_digamma_real hx).tsum_eq.symm
theorem hasSum_digamma {w : ℂ} (hw : 1 / 2 < w.re) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + w)) (digamma w - digamma 1) := by
  have hUo : IsOpen ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) :=
    (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
  have hUc : IsPreconnected ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) :=
    ((convex_halfSpace_re_gt _).inter (convex_ball _ _)).isPreconnected
  have hF : DifferentiableOn ℂ (fun z => digamma z - digamma 1)
      ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) := by
    refine (differentiableOn_digamma.mono (fun z hz => ?_)).sub_const _
    have h : 1 / 2 < z.re := hz.1
    show 0 < z.re
    linarith
  have h1U : (1 : ℂ) ∈ ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) :=
    ⟨by norm_num, by rw [Metric.mem_ball, dist_zero_right, norm_one]; linarith [norm_nonneg w]⟩
  have heq := (hF.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq
    ((differentiableOn_tsum_term _).analyticOnNhd hUo) hUc h1U frequently_eq_one
  have hwU : w ∈ ({z : ℂ | 1 / 2 < z.re} ∩ Metric.ball 0 (‖w‖ + 2)) := ⟨hw, by simp⟩
  have := heq hwU
  simp only at this
  rw [this]
  exact (summable_term hw).hasSum
end Erdos985.Analytic.BoundsAux
end
section
open Filter Topology
namespace Erdos985.Analytic.BoundsAux
noncomputable def tau (x : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then (1 - 1 / x) / 2 - (Real.log x - 1 + 1 / x)
  else if m = 1 then (1 - 1 / x) / 3 - (1 - 1 / x - 1 / x * Real.log x)
  else (1 - 1 / x) / (2 + m) - ((1 / x) ^ m / (m * (m - 1)) + 1 / m - (1 / x) / (m - 1))
lemma core_ge (y p M K : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ y) (hK : 0 ≤ K) (hM : 2 * (K + 1) ≤ M) :
    -(1 / 2) * (1 / ((K + 1) * (K + 2))) ≤
      (1 - y) / (2 + M) - (p / (M * (M - 1)) + 1 / M - y / (M - 1)) := by
  have h1 : M - 1 ≠ 0 := by intro h; linarith
  have h2 : M ≠ 0 := by intro h; linarith
  have h3 : 2 + M ≠ 0 := by intro h; linarith
  have h4 : K + 1 ≠ 0 := by intro h; linarith
  have h5 : K + 2 ≠ 0 := by intro h; linarith
  have e : (1 - y) / (2 + M) - (p / (M * (M - 1)) + 1 / M - y / (M - 1))
      - -(1 / 2) * (1 / ((K + 1) * (K + 2))) =
      ((M - 1) * (M ^ 2 + 2 * M - 8 - 4 * K ^ 2 - 12 * K) + (K + 1) * (K + 2) * (4 * M - 4) * y
        + 2 * (K + 1) * (K + 2) * (M + 2) * (y - p)) / (2 * M * (K + 1) * (K + 2) * (M - 1) * (2 + M)) := by
    field_simp
    ring
  rw [← sub_nonneg, e]
  have hy : 0 ≤ y := hp0.trans hp
  apply div_nonneg
  · have : 0 ≤ M ^ 2 + 2 * M - 8 - 4 * K ^ 2 - 12 * K := by nlinarith
    have : 0 ≤ (M - 1) * (M ^ 2 + 2 * M - 8 - 4 * K ^ 2 - 12 * K) := mul_nonneg (by linarith) this
    have : 0 ≤ (K + 1) * (K + 2) * (4 * M - 4) * y :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hy
    have : 0 ≤ 2 * (K + 1) * (K + 2) * (M + 2) * (y - p) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    linarith
  · have : 0 ≤ M - 1 := by linarith
    have : 0 ≤ M := by linarith
    positivity
lemma core_even (y p K : ℝ) (hp0 : 0 ≤ p) (hy : 0 ≤ y) (hK : 0 ≤ K) :
    (1 - y) / (2 + 2 * (K + 1)) - (p / (2 * (K + 1) * (2 * (K + 1) - 1)) + 1 / (2 * (K + 1))
      - y / (2 * (K + 1) - 1)) ≤ (3 * y - 1) / 2 * (1 / ((K + 1) * (K + 2))) := by
  have h1 : 2 * K + 1 ≠ 0 := by intro h; linarith
  have h1' : 2 * (K + 1) - 1 ≠ 0 := by intro h; linarith
  have h4 : K + 1 ≠ 0 := by intro h; linarith
  have h5 : K + 2 ≠ 0 := by intro h; linarith
  have e : (3 * y - 1) / 2 * (1 / ((K + 1) * (K + 2))) - ((1 - y) / (2 + 2 * (K + 1)) -
      (p / (2 * (K + 1) * (2 * (K + 1) - 1)) + 1 / (2 * (K + 1)) - y / (2 * (K + 1) - 1))) =
      (K * p + 3 * K * y + 2 * p) / (2 * (K + 1) * (K + 2) * (2 * K + 1)) := by
    field_simp
    ring
  rw [← sub_nonneg, e]
  positivity
lemma core_odd (y p K : ℝ) (hp0 : 0 ≤ p) (hy : 0 ≤ y) (hK : 0 ≤ K) :
    (1 - y) / (2 + (2 * (K + 1) + 1)) - (p / ((2 * (K + 1) + 1) * (2 * (K + 1) + 1 - 1))
      + 1 / (2 * (K + 1) + 1) - y / (2 * (K + 1) + 1 - 1))
      ≤ 3 * y / 4 * (1 / ((K + 1) * (K + 2))) := by
  have h1 : 2 * K + 3 ≠ 0 := by intro h; linarith
  have h2 : 2 * K + 5 ≠ 0 := by intro h; linarith
  have h4 : K + 1 ≠ 0 := by intro h; linarith
  have h5 : K + 2 ≠ 0 := by intro h; linarith
  have e : 3 * y / 4 * (1 / ((K + 1) * (K + 2))) - ((1 - y) / (2 + (2 * (K + 1) + 1)) -
      (p / ((2 * (K + 1) + 1) * (2 * (K + 1) + 1 - 1)) + 1 / (2 * (K + 1) + 1)
        - y / (2 * (K + 1) + 1 - 1))) =
      (4 * K ^ 2 * p + 8 * K ^ 2 + 18 * K * p + 6 * K * y + 24 * K + 20 * p + 9 * y + 16) /
        (4 * (K + 1) * (K + 2) * (2 * K + 3) * (2 * K + 5)) := by
    field_simp
    ring
  rw [← sub_nonneg, e]
  positivity
lemma tau_ge (x : ℝ) (hx : 1 ≤ x) (k : ℕ) (m : ℕ) (hm : 2 * (k + 1) ≤ m) :
    -(1 / 2) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤ tau x m := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  simp only [tau, hm0, hm1, ite_false]
  have hy0 : 0 < 1 / x := by positivity
  have hy1 : 1 / x ≤ 1 := by rw [div_le_one (by linarith)]; exact hx
  exact core_ge _ _ _ _ (by positivity) (pow_le_of_le_one hy0.le hy1 hm0) (Nat.cast_nonneg k)
    (by exact_mod_cast hm)
lemma tau_le_even (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
    tau x (2 * (k + 1)) ≤ (3 * (1 / x) - 1) / 2 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  have hm0 : 2 * (k + 1) ≠ 0 := by omega
  have hm1 : 2 * (k + 1) ≠ 1 := by omega
  simp only [tau, hm0, hm1, ite_false]
  have hy0 : 0 < 1 / x := by positivity
  have := core_even (1 / x) ((1 / x) ^ (2 * (k + 1))) k (by positivity) hy0.le (Nat.cast_nonneg k)
  push_cast
  exact this
lemma tau_le_odd (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
    tau x (2 * (k + 1) + 1) ≤ 3 * (1 / x) / 4 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  have hm0 : 2 * (k + 1) + 1 ≠ 0 := by omega
  have hm1 : 2 * (k + 1) + 1 ≠ 1 := by omega
  simp only [tau, hm0, hm1, ite_false]
  have hy0 : 0 < 1 / x := by positivity
  have := core_odd (1 / x) ((1 / x) ^ (2 * (k + 1) + 1)) k (by positivity) hy0.le
    (Nat.cast_nonneg k)
  push_cast
  exact this
lemma hasSum_u : HasSum (fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have hps : ∀ n : ℕ, ∑ i ∈ Finset.range n, 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) =
      1 - 1 / ((n : ℝ) + 1) := by
    intro n
    have := Finset.sum_range_sub' (fun i : ℕ => 1 / ((i : ℝ) + 1)) n
    simp only [Nat.cast_zero, zero_add, div_one, Nat.cast_add, Nat.cast_one] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    field_simp
    ring
  simp_rw [hps]
  have := tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)
  simpa using this
theorem tsum_tau_bound (x : ℝ) (hx : 1 ≤ x) (a : ℕ) (ha : a ≤ 1) :
    Summable (fun k : ℕ => tau x (2 * k + a)) ∧
      |∑' k : ℕ, tau x (2 * k + a)| ≤ Real.log x + 1 := by
  set y := 1 / x with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by rw [hy, div_le_one (by linarith)]; exact hx
  have hL : 0 ≤ Real.log x := Real.log_nonneg hx
  have hL1 : 1 - y ≤ Real.log x := by
    have := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < x)
    rwa [hy, one_div]
  set u : ℕ → ℝ := fun k => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) with hu
  have hu0 : ∀ k, 0 ≤ u k := fun k => by positivity
  set B : ℝ := if a = 0 then (3 * y - 1) / 2 else 3 * y / 4 with hB
  have hup : ∀ k : ℕ, tau x (2 * (k + 1) + a) ≤ B * u k := by
    intro k
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
    · simp only [hB, ↓reduceIte]; exact tau_le_even x hx k
    · simp only [hB, one_ne_zero, ite_false]; exact tau_le_odd x hx k
  have hlo : ∀ k : ℕ, -(1 / 2) * u k ≤ tau x (2 * (k + 1) + a) :=
    fun k => tau_ge x hx k _ (by omega)
  have hB1 : |B| ≤ 1 := by
    rw [hB]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hg : Summable (fun k : ℕ => tau x (2 * (k + 1) + a)) := by
    refine Summable.of_norm_bounded hasSum_u.summable (fun k => ?_)
    rw [Real.norm_eq_abs, abs_le]
    have h1 := hup k
    have h2 := hlo k
    have h3 : B * u k ≤ u k := by
      have := (abs_le.mp hB1).2
      nlinarith [hu0 k]
    constructor <;> nlinarith [hu0 k]
  have hS : Summable (fun k : ℕ => tau x (2 * k + a)) := by
    exact (summable_nat_add_iff 1).mp hg
  refine ⟨hS, ?_⟩
  rw [hS.tsum_eq_zero_add]
  have e1 : (fun k : ℕ => tau x (2 * (k + 1) + a)) = fun k : ℕ => tau x (2 * (k + 1) + a) := rfl
  have hle : ∑' k : ℕ, tau x (2 * (k + 1) + a) ≤ B := by
    have := Summable.tsum_le_tsum hup hg (hasSum_u.summable.mul_left B)
    rwa [tsum_mul_left, hasSum_u.tsum_eq, mul_one] at this
  have hge : -(1 / 2) ≤ ∑' k : ℕ, tau x (2 * (k + 1) + a) := by
    have := Summable.tsum_le_tsum hlo (hasSum_u.summable.mul_left _) hg
    rwa [tsum_mul_left, hasSum_u.tsum_eq, mul_one] at this
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
  · simp only [hB, ite_true] at hle
    simp only [mul_zero, add_zero, tau, ite_true] at hle hge ⊢
    rw [← hy] at *
    rw [abs_le]; constructor <;> linarith
  · simp only [hB, one_ne_zero, ite_false] at hle
    simp only [mul_zero, zero_add, tau, ite_true, one_ne_zero, ite_false] at hle hge ⊢
    rw [← hy] at *
    have hyL : y * Real.log x ≤ Real.log x := by nlinarith
    rw [abs_le]; constructor <;> nlinarith [mul_nonneg hy0.le hL]
end Erdos985.Analytic.BoundsAux
end
section
open Complex MeasureTheory Filter Topology
namespace Erdos985.Analytic.BoundsAux
lemma hasSum_gammaLogDeriv {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun k : ℕ => 1 / (2 + ((2 * k + parity χ : ℕ) : ℂ))
        - 1 / (s + ((2 * k + parity χ : ℕ) : ℂ)))
      (gammaLogDeriv χ s - gammaLogDeriv χ 2) := by
  have ha0 : (0 : ℝ) ≤ (parity χ : ℝ) := Nat.cast_nonneg _
  have hw : 1 / 2 < ((s + (parity χ : ℂ)) / 2).re := by
    simp only [div_re, add_re, natCast_re, re_ofNat]
    norm_num
    linarith
  have hw2 : 1 / 2 < ((2 + (parity χ : ℂ)) / 2).re := by
    simp only [div_re, add_re, natCast_re, re_ofNat]
    norm_num
    linarith
  have h := ((hasSum_digamma hw).sub (hasSum_digamma hw2)).mul_left (1 / 2)
  unfold gammaLogDeriv
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  · funext k
    have hh (u z : ℂ) : 1 / 2 * (1 / (u + z / 2)) = 1 / (2 * u + z) := by
      rw [one_div_mul_one_div]; congr 1; ring
    rw [show (1 / 2 : ℂ) * (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + (s + (parity χ : ℂ)) / 2)
        - (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + (2 + (parity χ : ℂ)) / 2)))
        = 1 / 2 * (1 / ((k : ℂ) + (2 + (parity χ : ℂ)) / 2))
          - 1 / 2 * (1 / ((k : ℂ) + (s + (parity χ : ℂ)) / 2)) by ring, hh, hh]
    push_cast
    congr 1 <;> congr 1 <;> ring
  · ring
lemma hw_m (m : ℕ) : (-(m : ℂ)).re < 2 := by
  simp only [neg_re, natCast_re]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
lemma rpow_bound (k m : ℕ) (hkm : k ≤ m) :
    (1 + (m : ℝ)) ^ (-(1 / 2 : ℝ)) / (2 + m) ≤ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have e : ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) = ((k : ℝ) + 1) ^ (-(1 / 2 : ℝ)) / ((k : ℝ) + 1) := by
    rw [show (-(3 / 2 : ℝ)) = -(1 / 2) + (-1) by norm_num, Real.rpow_add hk, Real.rpow_neg_one]
    ring
  rw [e]
  apply div_le_div₀ (by positivity) _ hk (by linarith)
  exact Real.rpow_le_rpow_of_nonpos hk (by linarith) (by norm_num)
lemma summable_rpow32 : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1))
  simpa using this
end Erdos985.Analytic.BoundsAux
end
section
namespace Erdos985.Analytic.PrincipalAux
open Complex
theorem completedRiemannZeta_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    completedRiemannZeta s ≠ 0 := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  intro h
  apply riemannZeta_ne_zero_of_one_le_re hs
  rw [riemannZeta_def_of_ne_zero hs0, h, zero_div]
theorem xiZeta_one : xiZeta 1 = 1 := by simp [xiZeta]
theorem xiZeta_zero_re_mem {ρ : ℂ} (hρ : xiZeta ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 := by
  have hρ0 : ρ ≠ 0 := fun h => by rw [h, xiZeta_zero] at hρ; exact one_ne_zero hρ
  have hρ1 : ρ ≠ 1 := fun h => by rw [h, xiZeta_one] at hρ; exact one_ne_zero hρ
  have hΛ : completedRiemannZeta ρ = 0 := by
    rw [xiZeta_eq hρ0 hρ1] at hρ
    rcases mul_eq_zero.mp hρ with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hρ0
      · exact absurd (sub_eq_zero.mp h) hρ1
    · exact h
  constructor
  · by_contra h
    push Not at h
    apply completedRiemannZeta_ne_zero_of_one_le_re (s := 1 - ρ) (by simp; linarith)
    rw [completedRiemannZeta_one_sub, hΛ]
  · by_contra h
    push Not at h
    exact completedRiemannZeta_ne_zero_of_one_le_re h hΛ
theorem xiZeta_order_ne_zero {ρ : ℂ} (hρ : xiZeta ρ = 0) : analyticOrderNatAt xiZeta ρ ≠ 0 := by
  have han : AnalyticOnNhd ℂ xiZeta Set.univ :=
    differentiable_xiZeta.differentiableOn.analyticOnNhd isOpen_univ
  have h0 : analyticOrderAt xiZeta 0 ≠ ⊤ := by
    rw [(analyticOrderAt_eq_zero.2 (Or.inr (by rw [xiZeta_zero]; exact one_ne_zero)))]
    exact ENat.zero_ne_top
  have htop := han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ 0) (Set.mem_univ ρ) h0
  intro hm
  have := Nat.cast_analyticOrderNatAt htop
  rw [hm, Nat.cast_zero, eq_comm, analyticOrderAt_eq_zero] at this
  rcases this with h | h
  · exact h (han ρ (Set.mem_univ _))
  · exact h hρ
theorem countable_xiZeta_zeros : Countable {ρ : ℂ // xiZeta ρ = 0} := by
  have hs := (hadamard_logDeriv differentiable_xiZeta (by rw [xiZeta_zero]; exact one_ne_zero)
    xiZeta_growth).1 1 one_pos
  rw [← Set.countable_univ_iff]
  convert hs.countable_support
  symm
  rw [Function.support_eq_univ]
  intro ρ
  have hm := xiZeta_order_ne_zero ρ.2
  have hρ0 : (ρ : ℂ) ≠ 0 := fun h => (xiZeta_zero_re_mem ρ.2).1.ne' (by simp [h])
  have : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.2 hρ0
  positivity
theorem gammaLogDeriv_one (s : ℂ) :
    gammaLogDeriv (1 : DirichletCharacter ℂ 1) s
      = -(1 / 2) * (Real.log Real.pi : ℂ) + (1 / 2) * digamma (s / 2) := by
  simp [gammaLogDeriv, parity, DirichletCharacter.Even, MulChar.one_apply (isUnit_of_subsingleton _)]
theorem logDeriv_riemannZeta_eq {s : ℂ} (hs : 1 < s.re) :
    deriv riemannZeta s / riemannZeta s
      = deriv xiZeta s / xiZeta s - 1 / s - 1 / (s - 1)
          - gammaLogDeriv (1 : DirichletCharacter ℂ 1) s := by
  have hs0 : 0 < s.re := by linarith
  have hne0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs; linarith
  have hne1 : s ≠ 1 := fun h => by rw [h] at hs; simp at hs
  have hne1' : s - 1 ≠ 0 := sub_ne_zero.mpr hne1
  have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hγ : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hs0
  have hev : xiZeta =ᶠ[nhds s] fun w => w * (w - 1) * (Gammaℝ w * riemannZeta w) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show s ∈ {w : ℂ | 1 < w.re} from hs)] with w hw
    have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw; linarith
    have hw1 : w ≠ 1 := fun h => by rw [h] at hw; simp at hw
    rw [xiZeta_eq hw0 hw1, riemannZeta_def_of_ne_zero hw0,
      mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (by linarith))]
  have hp : HasDerivAt (fun w : ℂ => w * (w - 1)) (1 * (s - 1) + s * 1) s :=
    (hasDerivAt_id s).mul ((hasDerivAt_id s).sub_const 1)
  have hd := hp.fun_mul ((StepAAux.hasDerivAt_Gammaℝ hs0).fun_mul
    (differentiableAt_riemannZeta hne1).hasDerivAt)
  rw [hev.deriv_eq, hd.deriv, hev.eq_of_nhds, gammaLogDeriv_one]
  field_simp
  ring
end Erdos985.Analytic.PrincipalAux
end
section
namespace Erdos985.Analytic
open Complex ArithmeticFunction MeasureTheory IdentityAux
theorem xiZeta_zero_re_mem {ρ : ℂ} (hρ : xiZeta ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 :=
  PrincipalAux.xiZeta_zero_re_mem hρ
end Erdos985.Analytic
end
section
open Complex MeasureTheory Filter Topology ArithmeticFunction
namespace Erdos985.Analytic.PrincipalAux
open BoundsAux
theorem tsum_tau_even_bound (x : ℝ) (hx : 1 ≤ x) :
    Summable (fun k : ℕ => tau x (2 * k)) ∧
      1 - 3 / (2 * x) ≤ ∑' k : ℕ, tau x (2 * k) + Real.log x ∧
      ∑' k : ℕ, tau x (2 * k) + Real.log x ≤ 1 := by
  have hup : ∀ k : ℕ, tau x (2 * (k + 1)) ≤
      (3 * (1 / x) - 1) / 2 * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := fun k =>
    tau_le_even x hx k
  have hlo : ∀ k : ℕ, -(1 / 2) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤ tau x (2 * (k + 1)) :=
    fun k => tau_ge x hx k (2 * (k + 1)) le_rfl
  have hS : Summable (fun k : ℕ => tau x (2 * k)) := by
    simpa using (tsum_tau_bound x hx 0 (by norm_num)).1
  have hg : Summable (fun k : ℕ => tau x (2 * (k + 1))) :=
    (summable_nat_add_iff (f := fun k : ℕ => tau x (2 * k)) 1).mpr hS
  refine ⟨hS, ?_⟩
  rw [hS.tsum_eq_zero_add]
  have hle : ∑' k : ℕ, tau x (2 * (k + 1)) ≤ (3 * (1 / x) - 1) / 2 := by
    have := Summable.tsum_le_tsum hup hg (hasSum_u.summable.mul_left _)
    rwa [tsum_mul_left, hasSum_u.tsum_eq, mul_one] at this
  have hge : -(1 / 2) ≤ ∑' k : ℕ, tau x (2 * (k + 1)) := by
    have := Summable.tsum_le_tsum hlo (hasSum_u.summable.mul_left _) hg
    rwa [tsum_mul_left, hasSum_u.tsum_eq, mul_one] at this
  have h0 : tau x (2 * 0) = (1 - 1 / x) / 2 - (Real.log x - 1 + 1 / x) := by simp [tau]
  rw [h0]
  have e : 3 / (2 * x) = 3 / 2 * (1 / x) := by field_simp
  rw [e]
  constructor <;> linarith
lemma parity_one : parity (1 : DirichletCharacter ℂ 1) = 0 := by
  simp [parity, DirichletCharacter.Even, MulChar.one_apply (isUnit_of_subsingleton _)]
end Erdos985.Analytic.PrincipalAux
end
section
namespace Erdos233
open Complex ArithmeticFunction Erdos985.Analytic
abbrev Zeros : Type := {ρ : ℂ // xiZeta ρ = 0}
noncomputable def mult (ρ : Zeros) : ℕ := analyticOrderNatAt xiZeta ρ
noncomputable def psi1 (y : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊y⌋₊ + 1), (Λ n : ℝ) * (y - n)
noncomputable def D2 (δ y : ℝ) : ℝ :=
  psi1 (y * (1 + 2 * δ)) - 2 * psi1 (y * (1 + δ)) + psi1 y
noncomputable def coef (δ : ℝ) (ρ : ℂ) : ℂ :=
  ((((1 + 2 * δ : ℝ) : ℂ) ^ (ρ + 1) - 2 * ((1 + δ : ℝ) : ℂ) ^ (ρ + 1) + 1)) / (ρ * (ρ + 1))
end Erdos233
end
section
open Complex ArithmeticFunction MeasureTheory Filter
namespace Erdos233.ExplicitAux
open Erdos985.Analytic Erdos985.Analytic.IdentityAux Erdos985.Analytic.BoundsAux
noncomputable def zeroTermR (x : ℝ) (ρ : ℂ) : ℂ :=
  (1 - 1 / (x : ℂ)) / (2 - ρ)
    - ((x : ℂ) ^ ρ / (ρ * (ρ + 1)) - 1 / ρ + (x : ℂ) ^ (-1 : ℂ) / (1 + ρ))
noncomputable def gammaPartR (x : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
    (gammaLogDeriv (1 : DirichletCharacter ℂ 1) (2 + t * I)
        - gammaLogDeriv (1 : DirichletCharacter ℂ 1) 2) * (x : ℂ) ^ ((2 : ℂ) + t * I)
      / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))
lemma term_mul_eqR (a : ℕ → ℂ) (c t : ℝ) (x : ℝ) (hx : 0 < x) (n : ℕ) :
    LSeries.term a ((c : ℂ) + t * I) n * ((x : ℂ) ^ ((c : ℂ) + t * I)
        / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)))
      = if n = 0 then 0 else a n * PerronKernel.K c (x / n) t := by
  rw [LSeries.term_def]
  split_ifs with hn
  · simp
  · unfold PerronKernel.K
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hnc : (n : ℂ) ^ ((c : ℂ) + t * I) ≠ 0 := by
      rw [cpow_ne_zero_iff]; left; exact_mod_cast hn
    rw [ofReal_div, div_eq_mul_inv (x : ℂ), ← ofReal_inv, mul_cpow_ofReal_nonneg
      hx.le (by positivity), ofReal_inv, inv_cpow_ofReal_nonneg hn0.le, ofReal_natCast]
    field_simp
theorem perron_weightedR (a : ℕ → ℂ) (c : ℝ) (hc : 0 < c)
    (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ c) (x : ℝ) (hx : 0 < x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (1 - (n : ℂ) / x)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I)
          / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1)) := by
  set C := ∫ t : ℝ, ‖1 / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))‖ with hC
  have hC0 : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hpos : ∀ n : ℕ, n ≠ 0 → (0 : ℝ) < x / n := fun n hn =>
    div_pos hx (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  let G : ℕ → ℝ → ℂ := fun n t => if n = 0 then 0 else a n * PerronKernel.K c (x / n) t
  have hG_int : ∀ n, Integrable (G n) := by
    intro n
    by_cases hn : n = 0
    · simp only [G, hn, ↓reduceIte]; exact integrable_zero _ _ _
    · simp only [G, hn, ↓reduceIte]
      exact (PerronKernel.integrable_K c _ hc (hpos n hn)).const_mul _
  have hG_norm : ∀ n, ∫ t, ‖G n t‖ = if n = 0 then 0 else ‖a n‖ * ((x / n) ^ c * C) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte, norm_mul]
      rw [integral_const_mul, PerronKernel.integral_norm_K c _ (hpos n hn)]
  have hsum : Summable fun n => ∫ t, ‖G n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (ha.mul_left (x ^ c * C))
    rw [hG_norm]
    split_ifs with hn
    · have : 0 ≤ ‖a n‖ / (n : ℝ) ^ c := div_nonneg (norm_nonneg _) (by positivity)
      positivity
    · rw [Real.div_rpow hx.le (Nat.cast_nonneg n)]
      apply le_of_eq
      ring
  have hfun : (fun t : ℝ => LSeries a ((c : ℂ) + t * I) * (x : ℂ) ^ ((c : ℂ) + t * I)
        / (((c : ℂ) + t * I) * ((c : ℂ) + t * I + 1))) = fun t => ∑' n, G n t := by
    funext t
    rw [mul_div_assoc, LSeries, ← tsum_mul_right]
    congr 1
    funext n
    exact term_mul_eqR a c t x hx n
  have hGint : ∀ n, ∫ t, G n t = if n = 0 then 0 else
      a n * (2 * Real.pi * ((if 1 ≤ x / n then 1 - 1 / (x / n) else 0 : ℝ) : ℂ)) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte]
      rw [integral_const_mul]
      unfold PerronKernel.K
      rw [PerronKernel.perron_kernel _ c (hpos n hn) hc]
  rw [hfun, ← integral_tsum_of_summable_integral_norm hG_int hsum]
  simp_rw [hGint]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hx.le).1 hn.2
    have hle : 1 ≤ x / n := by
      rw [one_le_div (Nat.cast_pos.2 (by omega))]; exact hnx
    simp only [hn0, hle, ↓reduceIte]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
    push_cast
    field_simp
  · intro n hn
    rw [Finset.mem_Icc] at hn
    by_cases hn0 : n = 0
    · simp [hn0]
    · simp only [hn0, ↓reduceIte]
      have hnN : ⌊x⌋₊ < n := by omega
      have hxn : x < n := (Nat.floor_lt hx.le).1 hnN
      have hlt : ¬ 1 ≤ x / n := by
        rw [not_le, div_lt_one (Nat.cast_pos.2 (by omega))]; exact hxn
      simp [hlt]
lemma integral_pairTermR (x : ℝ) (hx : 1 ≤ x) {ρ : ℂ} (hρ : ρ.re < 2) (hρ0 : ρ ≠ 0)
    (hρ1 : ρ ≠ -1) :
    ∫ t, pairTerm x ρ t = -(2 * Real.pi) * zeroTermR x ρ := by
  have hx0 : (0 : ℝ) < x := by linarith
  have h := perron_residue x 2 hx two_pos ρ (by simpa using hρ) hρ0 hρ1
  simp only [ofReal_ofNat] at h
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
  have hR : ∫ t, resKern x ρ t = 2 * Real.pi * ((x : ℂ) ^ ρ / (ρ * (ρ + 1)) - 1 / ρ
      + (x : ℂ) ^ (-1 : ℂ) / (1 + ρ)) := by
    rw [← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
    simp [resKern]
  have hK := integral_kern hx
  simp_rw [pairTerm_eq]
  rw [integral_sub (integrable_resKern hx0 hρ) ((integrable_kern hx0).const_mul _),
    integral_const_mul, hR, hK]
  unfold zeroTermR
  ring
noncomputable def gTermR (x : ℝ) (m : ℕ) (t : ℝ) : ℂ :=
  (1 / (2 + (m : ℂ)) - 1 / (((2 : ℂ) + t * I) + (m : ℂ))) * (x : ℂ) ^ ((2 : ℂ) + t * I)
    / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))
lemma gTermR_eq (x : ℝ) (m : ℕ) (t : ℝ) : gTermR x m t =
    1 / (2 + (m : ℂ)) * ((x : ℂ) ^ ((2 : ℂ) + t * I) /
      (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))
    - (x : ℂ) ^ ((2 : ℂ) + t * I) /
      (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h0 : (2 : ℂ) + t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h1 : (2 : ℂ) + t * I + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (2 : ℂ) + t * I + m ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : (2 : ℂ) + m ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  unfold gTermR
  rw [sub_neg_eq_add]
  field_simp
lemma integrable_gTermR (x : ℝ) (hx : 1 ≤ x) (m : ℕ) : Integrable (gTermR x m) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hK := PerronAux.integrable_cesaro_kernel (x := x) (c := 2) hx0 two_pos
  have hP := PerronAux.integrable_perron_kernel (x := x) (c := 2) hx0 two_pos (hw_m m)
  simp only [ofReal_ofNat] at hK hP
  rw [show gTermR x m = _ from funext (gTermR_eq x m)]
  exact (hK.const_mul _).sub hP
lemma integral_gTermR (x : ℝ) (hx : 1 ≤ x) (m : ℕ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, gTermR x m t = (tau x m : ℂ) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0.ne'
  have hK := PerronAux.integrable_cesaro_kernel (x := x) (c := 2) hx0 two_pos
  have hP := PerronAux.integrable_perron_kernel (x := x) (c := 2) hx0 two_pos (hw_m m)
  have hC := perron_cesaro x 2 hx0 two_pos
  simp only [ofReal_ofNat] at hK hP hC
  rw [show gTermR x m = _ from funext (gTermR_eq x m), integral_sub (hK.const_mul _) hP,
    integral_const_mul, mul_sub, mul_left_comm, hC,
    max_eq_right (show (0 : ℝ) ≤ 1 - 1 / x by
      rw [sub_nonneg, div_le_one hx0]; exact hx)]
  rcases m with _ | _ | m
  · have hR := perron_residue_zero x 2 hx two_pos (-((0 : ℕ) : ℂ)) (by simp)
    simp only [ofReal_ofNat] at hR
    rw [hR]
    simp only [tau, ↓reduceIte]
    push_cast
    rw [cpow_neg_one]
    ring
  · have hR := perron_residue_neg_one x 2 hx two_pos (-((0 + 1 : ℕ) : ℂ)) (by simp)
    simp only [ofReal_ofNat] at hR
    rw [hR]
    simp only [tau, ↓reduceIte, zero_add, one_ne_zero]
    push_cast
    rw [cpow_neg_one]
    ring
  · have hw0 : -((m + 1 + 1 : ℕ) : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hw1 : -((m + 1 + 1 : ℕ) : ℂ) ≠ -1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hR := perron_residue x 2 hx two_pos _ (hw_m (m + 1 + 1)) hw0 hw1
    simp only [ofReal_ofNat] at hR
    rw [hR]
    have h0 : m + 1 + 1 ≠ 0 := by omega
    have h1 : m + 1 + 1 ≠ 1 := by omega
    simp only [tau, h0, h1, ↓reduceIte]
    rw [cpow_neg, cpow_natCast, cpow_neg_one]
    push_cast
    have e1 : (m : ℂ) + 1 + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have e2 : (m : ℂ) + 1 + 1 - 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have e3 : (2 : ℂ) + ((m : ℂ) + 1 + 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have e4 : -((m : ℂ) + 1 + 1) + 1 ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have e5 : 1 + -((m : ℂ) + 1 + 1) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    have e6 : (x : ℂ) ^ (m + 1 + 1) ≠ 0 := pow_ne_zero _ hxC
    simp only [one_div, inv_pow]
    field_simp
    ring
lemma norm_gTermR_le (x : ℝ) (m : ℕ) (t : ℝ) :
    ‖gTermR x m t‖ ≤ 1 / (2 + m) * ‖(x : ℂ) ^ ((2 : ℂ) + t * I) /
      (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖ := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  have h0 : (2 : ℂ) + t * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  have h1 : (2 : ℂ) + t * I + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (2 : ℂ) + t * I + m ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : (2 : ℂ) + m ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have e : gTermR x m t = (((2 : ℂ) + t * I - 2) / ((2 : ℂ) + t * I)) * (1 / (2 + (m : ℂ))) *
      ((x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))) := by
    unfold gTermR
    rw [sub_neg_eq_add]
    field_simp
    ring
  rw [e, norm_mul, norm_mul]
  have hq : ‖((2 : ℂ) + t * I - 2) / ((2 : ℂ) + t * I)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr h0)]
    have : (2 : ℂ) + t * I - 2 = t * I := by ring
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have := Complex.abs_im_le_norm ((2 : ℂ) + t * I)
    simpa using this
  have hn : ‖1 / (2 + (m : ℂ))‖ = 1 / (2 + m) := by
    rw [norm_div, norm_one]
    congr 1
    exact_mod_cast Complex.norm_natCast (2 + m)
  rw [hn]
  have := norm_nonneg ((x : ℂ) ^ ((2 : ℂ) + t * I) /
      (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1)))
  have : 0 ≤ 1 / (2 + (m : ℝ)) := by positivity
  calc _ ≤ 1 * (1 / (2 + (m : ℝ))) * ‖(x : ℂ) ^ ((2 : ℂ) + t * I) /
      (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖ := by gcongr
    _ = _ := by ring
theorem gammaPartR_eq_tsum_tau (x : ℝ) (hx : 1 ≤ x) :
    gammaPartR x = ((∑' k : ℕ, tau x (2 * k) : ℝ) : ℂ) := by
  set χ : DirichletCharacter ℂ 1 := 1
  obtain ⟨C, hC0, hC⟩ := perron_pair_integral_norm_le (δ := 1) (θ := 1 / 2) one_pos
    (by norm_num) (by norm_num)
  have hx0 : (0 : ℝ) < x := by linarith
  have hpar : parity χ = 0 := PrincipalAux.parity_one
  have hsum : ∀ t : ℝ, (gammaLogDeriv χ (2 + t * I) - gammaLogDeriv χ 2) *
      (x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) =
      ∑' k : ℕ, gTermR x (2 * k + parity χ) t := by
    intro t
    have hs : 1 < ((2 : ℂ) + t * I).re := by simp
    exact (((hasSum_gammaLogDeriv χ hs).mul_right _).div_const _).tsum_eq.symm
  have hnorm : ∀ m : ℕ, ∫ t, ‖gTermR x m t‖ ≤
      C * x ^ (2 : ℝ) * ((1 + (m : ℝ)) ^ (-(1 / 2 : ℝ)) / (2 + m)) := by
    intro m
    obtain ⟨hQi, hQb⟩ := hC x 2 hx0 two_pos (-(m : ℂ)) (by
      simp only [neg_re, natCast_re]; norm_num; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
    simp only [ofReal_ofNat, norm_neg, Complex.norm_natCast] at hQi hQb
    calc ∫ t : ℝ, ‖gTermR x m t‖ ≤ ∫ t : ℝ, 1 / (2 + (m : ℝ)) * ‖(x : ℂ) ^ ((2 : ℂ) + t * I) /
          (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖ :=
          integral_mono (integrable_gTermR x hx m).norm (hQi.norm.const_mul _)
            (fun t => norm_gTermR_le x m t)
      _ = 1 / (2 + (m : ℝ)) * ∫ t : ℝ, ‖(x : ℂ) ^ ((2 : ℂ) + t * I) /
          (((2 : ℂ) + t * I - -(m : ℂ)) * ((2 : ℂ) + t * I + 1))‖ := integral_const_mul _ _
      _ ≤ 1 / (2 + (m : ℝ)) * (C * x ^ (2 : ℝ) * (1 + (m : ℝ)) ^ (-(1 / 2 : ℝ))) := by
          gcongr
      _ = _ := by ring
  have hsumm : Summable (fun k : ℕ => ∫ t, ‖gTermR x (2 * k + parity χ) t‖) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg (fun t => norm_nonneg _))
      (fun k => (hnorm _).trans ?_) (summable_rpow32.mul_left (C * x ^ (2 : ℝ)))
    gcongr
    exact rpow_bound k _ (by omega)
  have hgp : gammaPartR x = (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, ∑' k : ℕ, gTermR x (2 * k + parity χ) t := by
    unfold gammaPartR
    congr 1
    congr 1
    funext t
    exact hsum t
  rw [hgp, ← integral_tsum_of_summable_integral_norm (fun k => integrable_gTermR x hx _) hsumm,
    ← tsum_mul_left]
  simp_rw [integral_gTermR x hx]
  rw [← Complex.ofReal_tsum, hpar]
  simp
theorem gammaPartR_bound (x : ℝ) (hx : 1 ≤ x) :
    (gammaPartR x).im = 0 ∧
    1 - 3 / (2 * x) ≤ (gammaPartR x).re + Real.log x ∧
    (gammaPartR x).re + Real.log x ≤ 1 := by
  rw [gammaPartR_eq_tsum_tau x hx]
  simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
  exact (PrincipalAux.tsum_tau_even_bound x hx).2
theorem explicit_formula_real (x : ℝ) (hx : 1 ≤ x) :
    Summable (fun ρ : {ρ : ℂ // xiZeta ρ = 0} =>
        (analyticOrderNatAt xiZeta ρ : ℂ) * zeroTermR x ρ) ∧
    (((∑ n ∈ Finset.range (⌊x⌋₊ + 1), (Λ n : ℝ) * (1 - (n : ℝ) / x) : ℝ)) : ℂ)
      = (∑' ρ : {ρ : ℂ // xiZeta ρ = 0}, (analyticOrderNatAt xiZeta ρ : ℂ) * zeroTermR x ρ)
        + gammaPartR x
        + ((x : ℂ) / 2 + (Real.log x : ℂ) - 7 / 2 + 3 / (x : ℂ))
        - (1 - 1 / (x : ℂ)) * (deriv riemannZeta 2 / riemannZeta 2) := by
  classical
  set G := gammaLogDeriv (1 : DirichletCharacter ℂ 1) with hG
  set D : ℂ → ℂ := fun z => deriv xiZeta z / xiZeta z with hD
  set m : {ρ : ℂ // xiZeta ρ = 0} → ℂ := fun ρ => (analyticOrderNatAt xiZeta ρ : ℂ) with hm
  set c2 : ℂ := deriv riemannZeta 2 / riemannZeta 2 with hc2
  have := PrincipalAux.countable_xiZeta_zeros
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := hx
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
  have hsre : ∀ t : ℝ, ((2 : ℂ) + t * I).re = 2 := fun t => by simp
  have hs_cont : Continuous fun t : ℝ => (2 : ℂ) + t * I :=
    continuous_const.add (continuous_ofReal.mul continuous_const)
  have hΛd : Differentiable ℂ xiZeta := differentiable_xiZeta
  have hΛne : ∀ z : ℂ, 1 ≤ z.re → xiZeta z ≠ 0 := fun z hz h => by
    linarith [(xiZeta_zero_re_mem h).2]
  obtain ⟨hsum_ε, b, hb⟩ := hadamard_logDeriv hΛd (by rw [xiZeta_zero]; exact one_ne_zero)
    xiZeta_growth
  have hzre : ∀ ρ : {ρ : ℂ // xiZeta ρ = 0}, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1 :=
    fun ρ => xiZeta_zero_re_mem ρ.2
  let F : {ρ : ℂ // xiZeta ρ = 0} → ℝ → ℂ := fun ρ t => m ρ * pairTerm x ρ t
  have hF_int : ∀ ρ, Integrable (F ρ) := fun ρ =>
    (integrable_pairTerm hx0 (by linarith [hzre ρ])).const_mul _
  obtain ⟨C, hC0, hC⟩ := integral_norm_pairTerm_le
  have hF_sum : Summable fun ρ => ∫ t, ‖F ρ t‖ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun ρ => ?_) ((hsum_ε (1 / 2) (by norm_num)).mul_left (C * x ^ (2 : ℝ)))
    have hρ0 : (ρ : ℂ) ≠ 0 := fun h => (hzre ρ).1.ne' (by simp [h])
    simp only [F, m, norm_mul, Complex.norm_natCast, integral_const_mul]
    calc (analyticOrderNatAt xiZeta ρ : ℝ) * ∫ t, ‖pairTerm x ρ t‖
        ≤ (analyticOrderNatAt xiZeta ρ : ℝ) *
            (C * x ^ (2 : ℝ) / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hC x hx0 ρ (hzre ρ).2 hρ0) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hF_eval : ∀ ρ : {ρ : ℂ // xiZeta ρ = 0},
      ∫ t, F ρ t = m ρ * (-(2 * Real.pi) * zeroTermR x ρ) := by
    intro ρ
    have hρ0 : (ρ : ℂ) ≠ 0 := fun h => (hzre ρ).1.ne' (by simp [h])
    have hρ1 : (ρ : ℂ) ≠ -1 := fun h => by
      have := (hzre ρ).1; rw [h] at this; norm_num at this
    simp only [F]
    rw [integral_const_mul, integral_pairTermR x hx (by linarith [hzre ρ]) hρ0 hρ1]
  have hZ_sum : Summable fun ρ : {ρ : ℂ // xiZeta ρ = 0} => m ρ * zeroTermR x ρ := by
    refine Summable.of_norm_bounded (hF_sum.mul_left (1 / (2 * Real.pi))) fun ρ => ?_
    have h1 := norm_integral_le_integral_norm (μ := volume) (F ρ)
    rw [hF_eval ρ, show m ρ * (-(2 * Real.pi) * zeroTermR x ρ)
      = -(2 * (Real.pi : ℂ)) * (m ρ * zeroTermR x ρ) by ring, norm_mul, norm_neg, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at h1
    have hp : 0 < 2 * Real.pi := by positivity
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp]
    linarith
  have hF_hasSum : ∀ t : ℝ, HasSum (fun ρ => F ρ t) ((D ((2 : ℂ) + t * I) - D 2) * kern x t) := by
    intro t
    obtain ⟨h1s, h1e⟩ := hb ((2 : ℂ) + t * I) (hΛne _ (by rw [hsre]; norm_num))
    obtain ⟨h2s, h2e⟩ := hb 2 (hΛne _ (by norm_num))
    have := (h1s.hasSum.sub h2s.hasSum).mul_right (kern x t)
    convert this using 1
    all_goals try with_reducible_and_instances rfl
    · funext ρ
      simp only [F, m, pairTerm]
      ring
    · simp only [hD]
      rw [h1e, h2e]
      ring
  have hD_cont : Continuous fun t : ℝ => D ((2 : ℂ) + t * I) := by
    have hcd : Continuous (deriv xiZeta) := (hΛd.contDiff (n := 1)).continuous_deriv le_rfl
    exact (hcd.comp hs_cont).div (hΛd.continuous.comp hs_cont)
      (fun t => hΛne _ (by simp))
  have hF1_int : Integrable fun t : ℝ => (D ((2 : ℂ) + t * I) - D 2) * kern x t :=
    integrable_of_hasSum
      ((hD_cont.sub continuous_const).aestronglyMeasurable.mul (integrable_kern hx0).1)
      hF_int hF_sum hF_hasSum
  have hF1_integral : ∫ t : ℝ, (D ((2 : ℂ) + t * I) - D 2) * kern x t
      = ∑' ρ : {ρ : ℂ // xiZeta ρ = 0}, m ρ * (-(2 * Real.pi) * zeroTermR x ρ) := by
    rw [show (fun t : ℝ => (D ((2 : ℂ) + t * I) - D 2) * kern x t)
        = fun t => ∑' ρ, F ρ t from funext fun t => (hF_hasSum t).tsum_eq.symm,
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    exact tsum_congr hF_eval
  set a : ℕ → ℂ := fun n => ((Λ n : ℝ) : ℂ) with ha
  have ha_sum : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (2 : ℝ) := by
    have hs := (LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm
    refine hs.congr fun n => ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn, a]
  have hP := perron_weightedR a 2 two_pos ha_sum x hx0
  simp only [ofReal_ofNat] at hP
  have hLS : ∀ z : ℂ, 1 < z.re → LSeries a z = -(D z - 1 / z - 1 / (z - 1) - G z) := fun z hz => by
    have h1 := LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz
    change LSeries a z = _ at h1
    rw [h1, neg_div, PrincipalAux.logDeriv_riemannZeta_eq hz]
  have hc2' : c2 = D 2 - 1 / 2 - 1 / (2 - 1) - G 2 :=
    PrincipalAux.logDeriv_riemannZeta_eq (by norm_num)
  set H : ℝ → ℂ := fun t => LSeries a ((2 : ℂ) + t * I) * (x : ℂ) ^ ((2 : ℂ) + t * I)
    / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) with hH
  have hH_eq : ∀ t : ℝ, H t = LSeries a ((2 : ℂ) + t * I) * kern x t := fun t => by
    simp only [hH, kern]
    ring
  have hH_int : Integrable H := by
    have hab : LSeries.abscissaOfAbsConv a < ((2 : ℝ) : EReal) := by
      refine lt_of_le_of_lt (LSeriesSummable.abscissaOfAbsConv_le
        (LSeriesSummable_vonMangoldt (s := (3 / 2 : ℂ)) (by norm_num))) ?_
      have : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
      rw [this]
      exact EReal.coe_lt_coe_iff.2 (by norm_num)
    have hcont : Continuous fun t : ℝ => LSeries a ((2 : ℂ) + t * I) :=
      (LSeries_differentiableOn a).continuousOn.comp_continuous hs_cont
        (fun t => by simp only [Set.mem_ofPred_eq, hsre]; exact_mod_cast hab)
    set B := ∑' n, ‖LSeries.term a 2 n‖
    have hbd : ∀ t : ℝ, ‖LSeries a ((2 : ℂ) + t * I)‖ ≤ B := fun t => by
      have hs2 := (LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm
      have heq : (fun n => ‖LSeries.term a ((2 : ℂ) + t * I) n‖)
          = fun n => ‖LSeries.term a 2 n‖ := by
        funext n; rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hsre]; simp
      calc ‖LSeries a ((2 : ℂ) + t * I)‖ ≤ ∑' n, ‖LSeries.term a ((2 : ℂ) + t * I) n‖ :=
            norm_tsum_le_tsum_norm (by rw [heq]; exact hs2)
        _ = B := by rw [heq]
    have : H = fun t : ℝ => LSeries a ((2 : ℂ) + t * I) * kern x t := funext hH_eq
    rw [this]
    refine Integrable.mono' ((integrable_kern hx0).norm.const_mul B)
      (hcont.aestronglyMeasurable.mul (integrable_kern hx0).1)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbd t) (norm_nonneg _)
  set P0 : ℝ → ℂ := fun t => (x : ℂ) ^ ((2 : ℂ) + t * I) /
    (((2 : ℂ) + t * I - 0) * ((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)) with hP0
  have hP0_int : Integrable P0 := by
    have := perron_residue_integrable x 2 hx0 two_pos 0 (by simp)
    simp only [ofReal_ofNat] at this
    exact this
  have hP0_integral : ∫ t, P0 t = 2 * Real.pi * ((Real.log x : ℂ) - 1 + (x : ℂ) ^ (-1 : ℂ)) := by
    have h := perron_residue_zero x 2 hx1 two_pos 0 rfl
    simp only [ofReal_ofNat] at h
    rw [← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
  have hR1_int : Integrable (resKern x 1) := integrable_resKern hx0 (by norm_num)
  have hR1_integral : ∫ t, resKern x 1 t
      = 2 * Real.pi * ((x : ℂ) ^ (1 : ℂ) / (1 * (1 + 1)) - 1 / 1 + (x : ℂ) ^ (-1 : ℂ) / (1 + 1)) := by
    have h := perron_residue x 2 hx1 two_pos 1 (by norm_num) one_ne_zero (by norm_num)
    simp only [ofReal_ofNat] at h
    rw [← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
    simp [resKern]
  have hF2 : (fun t : ℝ => (G ((2 : ℂ) + t * I) - G 2) * (x : ℂ) ^ ((2 : ℂ) + t * I)
      / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1)))
      = fun t : ℝ => H t + (D ((2 : ℂ) + t * I) - D 2) * kern x t - P0 t - resKern x 1 t
          + (c2 + 3 / 2) * kern x t := by
    funext t
    have hz : 1 < ((2 : ℂ) + t * I).re := by rw [hsre]; norm_num
    have h0 := line_ne_zero' t
    have h1 := line_add_one_ne_zero' t
    have h2 := line_sub_ne_zero' (ρ := 1) (by norm_num) t
    rw [hH_eq, hLS _ hz, hc2']
    simp only [kern, resKern, hP0, sub_zero]
    field_simp
    ring
  have hgamma : gammaPartR x = (1 / (2 * Real.pi) : ℂ) *
      ((∫ t, H t) + (∫ t : ℝ, (D ((2 : ℂ) + t * I) - D 2) * kern x t)
        - (∫ t, P0 t) - (∫ t, resKern x 1 t) + (c2 + 3 / 2) * ∫ t, kern x t) := by
    unfold gammaPartR
    rw [← hG, hF2, integral_add _ ((integrable_kern hx0).const_mul _),
      integral_sub _ hR1_int, integral_sub _ hP0_int, integral_add hH_int hF1_int,
      integral_const_mul]
    · exact hH_int.add hF1_int
    · exact (hH_int.add hF1_int).sub hP0_int
    · exact ((hH_int.add hF1_int).sub hP0_int).sub hR1_int
  have hbach : (((∑ n ∈ Finset.range (⌊x⌋₊ + 1), (Λ n : ℝ) * (1 - (n : ℝ) / x) : ℝ)) : ℂ)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (1 - (n : ℂ) / x) := by
    push_cast
    symm
    refine Finset.sum_subset (fun n hn => ?_) fun n hn hn' => ?_
    · rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
    · have : n = 0 := by rw [Finset.mem_Icc] at hn'; rw [Finset.mem_range] at hn; omega
      subst this
      simp [a]
  have hbach' : (((∑ n ∈ Finset.range (⌊x⌋₊ + 1), (Λ n : ℝ) * (1 - (n : ℝ) / x) : ℝ)) : ℂ)
      = (1 / (2 * Real.pi) : ℂ) * ∫ t, H t := by
    rw [hbach, hP]
  have hK := integral_kern hx1
  have htsum : ∑' ρ : {ρ : ℂ // xiZeta ρ = 0}, m ρ * (-(2 * Real.pi) * zeroTermR x ρ)
      = -(2 * Real.pi) * ∑' ρ : {ρ : ℂ // xiZeta ρ = 0}, m ρ * zeroTermR x ρ := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ρ => by ring
  refine ⟨hZ_sum, ?_⟩
  rw [hgamma, hbach', hF1_integral, htsum, hK, hP0_integral, hR1_integral]
  simp only [cpow_one, cpow_neg_one]
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0.ne'
  field_simp
  ring
end Erdos233.ExplicitAux
end
section
namespace Erdos233
open Complex ArithmeticFunction Erdos985.Analytic ExplicitAux
lemma psi1_eq_mul (t : ℝ) (ht : 0 < t) :
    psi1 t = t * ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (Λ n : ℝ) * (1 - (n : ℝ) / t) := by
  unfold psi1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  field_simp
lemma psi1_formula (t : ℝ) (ht : 1 ≤ t) :
    Summable (fun ρ : Zeros => (mult ρ : ℂ) * ((t : ℂ) * zeroTermR t ρ)) ∧
    ((psi1 t : ℝ) : ℂ) = (∑' ρ : Zeros, (mult ρ : ℂ) * ((t : ℂ) * zeroTermR t ρ))
      + ((t * ((gammaPartR t).re + Real.log t) : ℝ) : ℂ)
      + ((t : ℂ) ^ 2 / 2 - 7 / 2 * t + 3)
      - ((t : ℂ) - 1) * (deriv riemannZeta 2 / riemannZeta 2) := by
  obtain ⟨hs, he⟩ := explicit_formula_real t ht
  have ht0 : (0 : ℝ) < t := by linarith
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht0.ne'
  obtain ⟨him, -, -⟩ := gammaPartR_bound t ht
  set g := (gammaPartR t).re with hgdef
  have hg : gammaPartR t = (g : ℂ) := by apply Complex.ext <;> simp [him, g]
  have hfun : (fun ρ : Zeros => (mult ρ : ℂ) * ((t : ℂ) * zeroTermR t ρ))
      = fun ρ : Zeros => (t : ℂ) * ((analyticOrderNatAt xiZeta ρ : ℂ) * zeroTermR t ρ) := by
    funext ρ
    simp only [mult]
    ring
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact hs.mul_left _
  · rw [hfun, tsum_mul_left, psi1_eq_mul t ht0, ofReal_mul, he, hg]
    push_cast
    field_simp
    ring
lemma t_zeroTermR (t : ℝ) (ht : 0 < t) (ρ : ℂ) :
    (t : ℂ) * zeroTermR t ρ
      = ((t : ℂ) - 1) / (2 - ρ) - (t : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)) + t / ρ - 1 / (1 + ρ) := by
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
  have h1 : (t : ℂ) * (t : ℂ)⁻¹ = 1 := mul_inv_cancel₀ htc
  unfold zeroTermR
  rw [cpow_add _ _ htc, cpow_one, cpow_neg_one]
  linear_combination (-(1 / (2 - ρ) + 1 / (1 + ρ))) * h1
lemma second_diff_zero (y δ : ℝ) (hy : 0 < y) (hδ : 0 < δ) (ρ : ℂ) :
    ((y * (1 + 2 * δ) : ℝ) : ℂ) * zeroTermR (y * (1 + 2 * δ)) ρ
      - 2 * (((y * (1 + δ) : ℝ) : ℂ) * zeroTermR (y * (1 + δ)) ρ)
      + (y : ℂ) * zeroTermR y ρ
      = -((y : ℂ) ^ (ρ + 1) * coef δ ρ) := by
  rw [t_zeroTermR _ (by positivity), t_zeroTermR _ (by positivity), t_zeroTermR _ hy]
  have e1 : (((y * (1 + 2 * δ)) : ℝ) : ℂ) ^ (ρ + 1)
      = (y : ℂ) ^ (ρ + 1) * ((1 + 2 * δ : ℝ) : ℂ) ^ (ρ + 1) := by
    rw [ofReal_mul, mul_cpow_ofReal_nonneg hy.le (by positivity)]
  have e2 : (((y * (1 + δ)) : ℝ) : ℂ) ^ (ρ + 1)
      = (y : ℂ) ^ (ρ + 1) * ((1 + δ : ℝ) : ℂ) ^ (ρ + 1) := by
    rw [ofReal_mul, mul_cpow_ofReal_nonneg hy.le (by positivity)]
  unfold coef
  rw [e1, e2]
  push_cast
  ring
lemma th_bounds (t : ℝ) (ht : 1 ≤ t) :
    t - 3 / 2 ≤ t * ((gammaPartR t).re + Real.log t) ∧
      t * ((gammaPartR t).re + Real.log t) ≤ t := by
  obtain ⟨-, l, u⟩ := gammaPartR_bound t ht
  have ht0 : (0 : ℝ) < t := by linarith
  constructor
  · have h := mul_le_mul_of_nonneg_left l ht0.le
    have e : t * (1 - 3 / (2 * t)) = t - 3 / 2 := by field_simp
    linarith
  · have h := mul_le_mul_of_nonneg_left u ht0.le
    rwa [mul_one] at h
end Erdos233
end
namespace Erdos233
open Complex ArithmeticFunction Erdos985.Analytic ExplicitAux MeasureTheory

theorem xi_zero_iff (ρ : ℂ) :
    xiZeta ρ = 0 ↔ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := by
  constructor
  · intro hρ
    obtain ⟨h0, h1⟩ := xiZeta_zero_re_mem hρ
    have hs0 : ρ ≠ 0 := fun h => by rw [h] at h0; simp at h0
    have hs1 : ρ ≠ 1 := fun h => by rw [h] at h1; simp at h1
    have hξ := hρ
    rw [xiZeta_eq hs0 hs1] at hξ
    have hΛ : completedRiemannZeta ρ = 0 := by
      rcases mul_eq_zero.mp hξ with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact absurd h hs0
        · exact absurd (sub_eq_zero.mp h) hs1
      · exact h
    exact ⟨by rw [riemannZeta_def_of_ne_zero hs0, hΛ, zero_div], h0, h1⟩
  · rintro ⟨hz, h0, h1⟩
    have hs0 : ρ ≠ 0 := fun h => by rw [h] at h0; simp at h0
    have hs1 : ρ ≠ 1 := fun h => by rw [h] at h1; simp at h1
    rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hz
    rcases hz with hz | hz
    · rw [xiZeta_eq hs0 hs1, hz, mul_zero]
    · exact absurd hz (Gammaℝ_ne_zero_of_re_pos h0)

theorem mult_eq_zeta (ρ : ℂ) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderNatAt xiZeta ρ = analyticOrderNatAt riemannZeta ρ := by
  have hs0 : ρ ≠ 0 := fun h => by rw [h] at h0; simp at h0
  have hs1 : ρ ≠ 1 := fun h => by rw [h] at h1; simp at h1
  set U : Set ℂ := {s | s ≠ 0 ∧ s ≠ 1} with hU
  have hUo : IsOpen U := (isOpen_ne.inter isOpen_ne)
  have hρU : U ∈ nhds ρ := hUo.mem_nhds ⟨hs0, hs1⟩
  set h : ℂ → ℂ := fun s => (s * (s - 1))⁻¹ * (Gammaℝ s)⁻¹ with hh
  have heq : riemannZeta =ᶠ[nhds ρ] fun s => h s * xiZeta s := by
    filter_upwards [hρU] with s hs
    rw [riemannZeta_def_of_ne_zero hs.1, xiZeta_eq hs.1 hs.2, hh]
    have : s * (s - 1) ≠ 0 := mul_ne_zero hs.1 (sub_ne_zero.mpr hs.2)
    show _ = (s * (s - 1))⁻¹ * (Gammaℝ s)⁻¹ * (s * (s - 1) * completedRiemannZeta s)
    rw [mul_comm ((s * (s - 1))⁻¹), mul_assoc, ← mul_assoc ((s * (s - 1))⁻¹),
      inv_mul_cancel₀ this, one_mul, div_eq_mul_inv, mul_comm]
  have hdiff : DifferentiableOn ℂ h U := by
    intro s hs
    have : s * (s - 1) ≠ 0 := mul_ne_zero hs.1 (sub_ne_zero.mpr hs.2)
    exact (((differentiableAt_id.mul (differentiableAt_id.sub_const 1)).inv this).mul
      differentiable_Gammaℝ_inv.differentiableAt).differentiableWithinAt
  have ha : AnalyticAt ℂ h ρ := hdiff.analyticAt hρU
  have hxa : AnalyticAt ℂ xiZeta ρ := differentiable_xiZeta.analyticAt ρ
  have hne : h ρ ≠ 0 := by
    simp only [hh]
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)))
      (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos h0))
  have h0o : analyticOrderAt h ρ = 0 := analyticOrderAt_eq_zero.2 (Or.inr hne)
  have : analyticOrderAt riemannZeta ρ = analyticOrderAt xiZeta ρ := by
    rw [analyticOrderAt_congr heq]
    rw [show (fun s => h s * xiZeta s) = h * xiZeta from rfl, analyticOrderAt_mul ha hxa, h0o,
      zero_add]
  unfold analyticOrderNatAt
  rw [this]

noncomputable def zEquiv : Zeros ≃ {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1} :=
  Equiv.subtypeEquivRight xi_zero_iff

theorem tsum_zeta_zeros (f : ℂ → ℂ) :
    ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * f ρ
      = ∑' ρ : Zeros, (mult ρ : ℂ) * f ρ := by
  rw [← zEquiv.tsum_eq]
  refine tsum_congr fun ρ => ?_
  obtain ⟨h0, h1⟩ := xiZeta_zero_re_mem ρ.2
  simp only [mult, zEquiv, Equiv.subtypeEquivRight_apply_coe]
  rw [mult_eq_zeta ρ h0 h1]

theorem D2_formula {δ y : ℝ} (hδ : 0 < δ) (hy : 1 ≤ y) :
    ‖((D2 δ y - δ ^ 2 * y ^ 2 : ℝ) : ℂ)
      + ∑' ρ : Zeros, (mult ρ : ℂ) * ((y : ℂ) ^ ((ρ : ℂ) + 1) * coef δ ρ)‖ ≤ 6 := by
  have hy0 : (0 : ℝ) < y := by linarith
  have h2 : 1 ≤ y * (1 + δ) := by nlinarith
  have h3 : 1 ≤ y * (1 + 2 * δ) := by nlinarith
  obtain ⟨s1, e1⟩ := psi1_formula y hy
  obtain ⟨s2, e2⟩ := psi1_formula _ h2
  obtain ⟨s3, e3⟩ := psi1_formula _ h3
  obtain ⟨l1, u1⟩ := th_bounds y hy
  obtain ⟨l2, u2⟩ := th_bounds _ h2
  obtain ⟨l3, u3⟩ := th_bounds _ h3
  set A1 := y * ((gammaPartR y).re + Real.log y) with hA1
  set A2 := y * (1 + δ) * ((gammaPartR (y * (1 + δ))).re + Real.log (y * (1 + δ))) with hA2
  set A3 := y * (1 + 2 * δ) * ((gammaPartR (y * (1 + 2 * δ))).re
    + Real.log (y * (1 + 2 * δ))) with hA3
  set R := A3 - 2 * A2 + A1 with hRdef
  have hR : |R| ≤ 6 := by
    rw [abs_le]; constructor <;> linarith
  set W := ∑' ρ : Zeros, (mult ρ : ℂ) * ((y : ℂ) ^ ((ρ : ℂ) + 1) * coef δ ρ) with hWdef
  have hZ : (∑' ρ : Zeros, (mult ρ : ℂ) * (((y * (1 + 2 * δ) : ℝ) : ℂ)
        * zeroTermR (y * (1 + 2 * δ)) ρ))
      - 2 * (∑' ρ : Zeros, (mult ρ : ℂ) * (((y * (1 + δ) : ℝ) : ℂ)
        * zeroTermR (y * (1 + δ)) ρ))
      + (∑' ρ : Zeros, (mult ρ : ℂ) * ((y : ℂ) * zeroTermR y ρ)) = -W := by
    rw [← ((s3.hasSum.sub (s2.hasSum.mul_left 2)).add s1.hasSum).tsum_eq, hWdef, ← tsum_neg]
    exact tsum_congr fun ρ => by
      linear_combination (mult ρ : ℂ) * second_diff_zero y δ hy0 hδ ρ
  have hmain : ((D2 δ y - δ ^ 2 * y ^ 2 : ℝ) : ℂ) = (R : ℂ) - W := by
    unfold D2
    rw [hRdef]
    push_cast at e1 e2 e3 hZ ⊢
    linear_combination e3 - 2 * e2 + e1 + hZ
  rw [hmain, sub_add_cancel, Complex.norm_real, Real.norm_eq_abs]
  exact hR

theorem H1_proof : ∀ δ y : ℝ, 0 < δ → 1 ≤ y →
    ‖((((∑ n ∈ Finset.range (⌊y * (1 + 2 * δ)⌋₊ + 1),
            (ArithmeticFunction.vonMangoldt n : ℝ) * (y * (1 + 2 * δ) - n))
        - 2 * (∑ n ∈ Finset.range (⌊y * (1 + δ)⌋₊ + 1),
            (ArithmeticFunction.vonMangoldt n : ℝ) * (y * (1 + δ) - n))
        + (∑ n ∈ Finset.range (⌊y⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) * (y - n)))
        - δ ^ 2 * y ^ 2 : ℝ) : ℂ)
      + ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * ((y : ℂ) ^ ((ρ : ℂ) + 1) *
            ((((1 + 2 * δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 2 * ((1 + δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) + 1)
              / ((ρ : ℂ) * ((ρ : ℂ) + 1))))‖ ≤ 6 := by
  intro δ y hδ hy
  have := D2_formula hδ hy
  rw [tsum_zeta_zeros (fun ρ => (y : ℂ) ^ (ρ + 1) *
    ((((1 + 2 * δ : ℝ) : ℂ) ^ (ρ + 1) - 2 * ((1 + δ : ℝ) : ℂ) ^ (ρ + 1) + 1) / (ρ * (ρ + 1))))]
  exact this

end Erdos233
section
open Filter Topology Set
namespace MeromorphicOn
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {U K : Set 𝕜} {z : 𝕜}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
end MeromorphicOn
end
section
namespace Complex.Hadamard
open scoped Topology
open Set
end Hadamard
end Complex
end
section
open Real Filter Topology
namespace Erdos985.Analytic.DigammaAux
lemma log_one_add_inv_le {a : ℝ} (ha : 0 < a) :
    log (1 + a⁻¹) ≤ 1 / (2 * a) + 1 / (2 * (a + 1)) := by
  set y : ℝ := 1 / (2 * a + 1) with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hy, div_lt_one (by linarith)]; linarith
  have hy2 : y ^ 2 < 1 := by nlinarith
  have hg : HasSum (fun k : ℕ => 2 * y * (y ^ 2) ^ k) (2 * y * (1 - y ^ 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hy2).mul_left (2 * y)
  have hle := hasSum_le (fun k : ℕ => ?_) (hasSum_log_one_add_inv ha) hg
  · refine hle.trans (le_of_eq ?_)
    have h2a : (2 * a + 1) ≠ 0 := by positivity
    have e1 : 1 - y ^ 2 = 4 * a * (a + 1) / (2 * a + 1) ^ 2 := by
      rw [hy]; field_simp; ring
    rw [e1, hy]
    field_simp
    ring
  · rw [← hy, pow_succ, ← pow_mul]
    have h1 : (1 : ℝ) / (2 * k + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]
    have h2 : 0 ≤ y ^ (2 * k) * y := by positivity
    nlinarith
end Erdos985.Analytic.DigammaAux
end
section
open Real ArithmeticFunction
namespace Erdos985.Analytic.ConstantsAux
lemma log_succ_le' (m : ℝ) (hm : 0 < m) :
    Real.log (m + 1) ≤ Real.log m + (1 / (2 * m) + 1 / (2 * (m + 1))) := by
  have h := Erdos985.Analytic.DigammaAux.log_one_add_inv_le hm
  have e : Real.log (m + 1) = Real.log m + Real.log (1 + m⁻¹) := by
    rw [← Real.log_mul hm.ne' (by positivity)]
    congr 1
    field_simp
  linarith
lemma log_primes_le :
    Real.log 2 ≤ 0.6931471808 ∧ Real.log 3 ≤ 1.098749 ∧ Real.log 5 ≤ 1.609512 ∧
    Real.log 7 ≤ 1.945980 ∧ Real.log 11 ≤ 2.398001 ∧ Real.log 13 ≤ 2.565052 ∧
    Real.log 17 ≤ 2.833350 ∧ Real.log 19 ≤ 2.944613 := by
  have p2 := Real.log_two_lt_d9.le
  have p3 : 2 * Real.log 3 ≤ 3 * Real.log 2 + (1 / (2 * 8) + 1 / (2 * (8 + 1))) := by
    have h := log_succ_le' 8 (by norm_num)
    have e1 : Real.log (8 + 1) = 2 * Real.log 3 := by
      rw [show (8 : ℝ) + 1 = 3 ^ 2 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2^3 by norm_num]; simp [Real.log_mul, Real.log_pow]
    rw [e1, e2] at h; exact h
  have p5 : 2 * Real.log 5 ≤ 3 * Real.log 2 + Real.log 3 + (1 / (2 * 24) + 1 / (2 * (24 + 1))) := by
    have h := log_succ_le' 24 (by norm_num)
    have e1 : Real.log (24 + 1) = 2 * Real.log 5 := by
      rw [show (24 : ℝ) + 1 = 5 ^ 2 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 24 = 3 * Real.log 2 + Real.log 3 := by
      rw [show (24 : ℝ) = 2^3 * 3 by norm_num]; simp [Real.log_mul, Real.log_pow]
    rw [e1, e2] at h; exact h
  have p7 : 2 * Real.log 7 ≤ 4 * Real.log 2 + Real.log 3 + (1 / (2 * 48) + 1 / (2 * (48 + 1))) := by
    have h := log_succ_le' 48 (by norm_num)
    have e1 : Real.log (48 + 1) = 2 * Real.log 7 := by
      rw [show (48 : ℝ) + 1 = 7 ^ 2 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 48 = 4 * Real.log 2 + Real.log 3 := by
      rw [show (48 : ℝ) = 2^4 * 3 by norm_num]; simp [Real.log_mul, Real.log_pow]
    rw [e1, e2] at h; exact h
  have p11 : 2 * Real.log 11 ≤ 3 * Real.log 2 + Real.log 3 + Real.log 5 + (1 / (2 * 120) + 1 / (2 * (120 + 1))) := by
    have h := log_succ_le' 120 (by norm_num)
    have e1 : Real.log (120 + 1) = 2 * Real.log 11 := by
      rw [show (120 : ℝ) + 1 = 11 ^ 2 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 120 = 3 * Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (120 : ℝ) = 2^3 * 3 * 5 by norm_num]; simp [Real.log_mul, Real.log_pow]
    rw [e1, e2] at h; exact h
  have p13 : 2 * Real.log 13 ≤ 3 * Real.log 2 + Real.log 3 + Real.log 7 + (1 / (2 * 168) + 1 / (2 * (168 + 1))) := by
    have h := log_succ_le' 168 (by norm_num)
    have e1 : Real.log (168 + 1) = 2 * Real.log 13 := by
      rw [show (168 : ℝ) + 1 = 13 ^ 2 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 168 = 3 * Real.log 2 + Real.log 3 + Real.log 7 := by
      rw [show (168 : ℝ) = 2^3 * 3 * 7 by norm_num]; simp [Real.log_mul, Real.log_pow]
    rw [e1, e2] at h; exact h
  have p17 : 2 * Real.log 17 ≤ 5 * Real.log 2 + 2 * Real.log 3 + (1 / (2 * 288) + 1 / (2 * (288 + 1))) := by
    have h := log_succ_le' 288 (by norm_num)
    have e1 : Real.log (288 + 1) = 2 * Real.log 17 := by
      rw [show (288 : ℝ) + 1 = 17 ^ 2 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 288 = 5 * Real.log 2 + 2 * Real.log 3 := by
      rw [show (288 : ℝ) = 2^5 * 3^2 by norm_num]; simp [Real.log_mul, Real.log_pow]
    rw [e1, e2] at h; exact h
  have p19 : 2 * Real.log 19 ≤ 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 + (1 / (2 * 360) + 1 / (2 * (360 + 1))) := by
    have h := log_succ_le' 360 (by norm_num)
    have e1 : Real.log (360 + 1) = 2 * Real.log 19 := by
      rw [show (360 : ℝ) + 1 = 19 ^ 2 by norm_num, Real.log_pow]; norm_num
    have e2 : Real.log 360 = 3 * Real.log 2 + 2 * Real.log 3 + Real.log 5 := by
      rw [show (360 : ℝ) = 2^3 * 3^2 * 5 by norm_num]; simp [Real.log_mul, Real.log_pow]
    rw [e1, e2] at h; exact h
  norm_num at *
  refine ⟨p2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
end Erdos985.Analytic.ConstantsAux
end
section
open Real ArithmeticFunction
namespace Erdos985.Analytic.BoundsAux
lemma term_eq2 (f : ℕ → ℝ) (n : ℕ) :
    LSeries.term (fun n => (f n : ℂ)) 2 n = ((f n / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn, Complex.cpow_ofNat]
    push_cast
    rfl
lemma lseries_eq2 (f : ℕ → ℝ) :
    LSeries (fun n => (f n : ℂ)) 2 = ((∑' n : ℕ, f n / (n : ℝ) ^ 2 : ℝ) : ℂ) := by
  rw [LSeries, Complex.ofReal_tsum]
  exact tsum_congr (term_eq2 f)
lemma summable_of_lseries2 (f : ℕ → ℝ) (h : LSeriesSummable (fun n => (f n : ℂ)) 2) :
    Summable fun n : ℕ => f n / (n : ℝ) ^ 2 := by
  have : LSeries.term (fun n => (f n : ℂ)) 2 =
      fun n => ((f n / (n : ℝ) ^ 2 : ℝ) : ℂ) := funext (term_eq2 f)
  rw [LSeriesSummable, this] at h
  exact Complex.summable_ofReal.mp h
lemma re2 : 1 < (2 : ℂ).re := by norm_num
lemma summable_Λ2 : Summable fun n : ℕ => (Λ n : ℝ) / (n : ℝ) ^ 2 :=
  summable_of_lseries2 _ (LSeriesSummable_vonMangoldt re2)
lemma summable_log2 : Summable fun n : ℕ => Real.log n / (n : ℝ) ^ 2 := by
  refine summable_of_lseries2 (fun n => Real.log n) ?_
  have := (LSeriesSummable_vonMangoldt re2).convolution (LSeriesSummable_one_iff.mpr re2)
  rw [convolution_vonMangoldt_const_one] at this
  convert this using 2 with n
  simp [Complex.natCast_log]
lemma mul_eq2 :
    (∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2) * (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) =
      ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2 := by
  have h := LSeries_convolution' (LSeriesSummable_vonMangoldt re2)
    (LSeriesSummable_one_iff.mpr re2)
  rw [convolution_vonMangoldt_const_one] at h
  have e1 := lseries_eq2 (fun n => (Λ n : ℝ))
  have e2 := lseries_eq2 (fun _ => (1 : ℝ))
  have e3 := lseries_eq2 (fun n : ℕ => Real.log n)
  have h1 : (1 : ℕ → ℂ) = fun _ => ((1 : ℝ) : ℂ) := by ext; simp
  have h3 : (fun n : ℕ => Complex.log n) = fun n : ℕ => ((Real.log n : ℝ) : ℂ) := by
    ext n; simp [Complex.natCast_log]
  rw [h1, h3, e1, e2, e3] at h
  exact_mod_cast h.symm
lemma g2_anti {c y : ℝ} (hc : 2 ≤ c) (hcy : c ≤ y) :
    Real.log y / y ^ 2 ≤ Real.log c / c ^ 2 := by
  have hc0 : 0 < c := by linarith
  have hy0 : 0 < y := by linarith
  have hL : 2 / 3 ≤ Real.log c := by
    have := Real.log_le_log (by norm_num) hc
    linarith [Real.log_two_gt_d9]
  have hlog : Real.log y - Real.log c ≤ y / c - 1 := by
    rw [← Real.log_div hy0.ne' hc0.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hlog' : (Real.log y - Real.log c) * c ≤ y - c := by
    have : y / c - 1 = (y - c) / c := by field_simp
    rw [this, le_div_iff₀ hc0] at hlog; exact hlog
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ y - c := by linarith
  have : (y - c) * c ≤ Real.log c * (y - c) * (y + c) := by
    have : c ≤ Real.log c * (y + c) := by nlinarith
    nlinarith
  nlinarith
noncomputable def G2 (x : ℝ) : ℝ := (Real.log x + 1) / x
lemma hasDerivAt_G2 {t : ℝ} (ht : 0 < t) :
    HasDerivAt G2 (-(Real.log t / t ^ 2)) t := by
  have h1 : HasDerivAt (fun x => Real.log x + 1) (t⁻¹) t :=
    (Real.hasDerivAt_log ht.ne').add_const 1
  have := h1.div (hasDerivAt_id' t) ht.ne'
  unfold G2
  convert this using 1
  all_goals try with_reducible_and_instances rfl
  field_simp
  ring
lemma d2_step {x : ℝ} (hx : 2 ≤ x) :
    Real.log (x + 1) / (x + 1) ^ 2 ≤ G2 x - G2 (x + 1) := by
  obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope G2 (fun t => -(Real.log t / t ^ 2))
    (by linarith : x < x + 1)
    (fun t ht => (hasDerivAt_G2 (by linarith [ht.1])).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_G2 (by linarith [ht.1]))
  have : G2 x - G2 (x + 1) = Real.log c / c ^ 2 := by
    rw [show x + 1 - x = 1 by ring, div_one] at hcd
    linarith
  rw [this]
  exact g2_anti (by linarith [hc.1]) hc.2.le
lemma G2_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ G2 x := by
  unfold G2
  have := Real.log_nonneg hx
  have : 0 < x := by linarith
  positivity
lemma d2_tail (K : ℕ) (hK : 3 ≤ K) :
    ∑' i : ℕ, Real.log ((i + K : ℕ) : ℝ) / (((i + K : ℕ) : ℝ)) ^ 2 ≤ G2 ((K : ℝ) - 1) := by
  have hK' : (3 : ℝ) ≤ K := by exact_mod_cast hK
  refine Real.tsum_le_of_sum_range_le (fun i => ?_) (fun M => ?_)
  · have : (1 : ℝ) ≤ ((i + K : ℕ) : ℝ) := by push_cast; linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    have := Real.log_nonneg this
    positivity
  · have htel := Finset.sum_range_sub' (fun i : ℕ => G2 ((K : ℝ) - 1 + i)) M
    simp only [Nat.cast_zero, add_zero] at htel
    have hG : 0 ≤ G2 ((K : ℝ) - 1 + M) :=
      G2_nonneg (by linarith [(M.cast_nonneg : (0 : ℝ) ≤ M)])
    refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) (le_of_eq_of_le htel (by linarith))
    have hx : (2 : ℝ) ≤ (K : ℝ) - 1 + i := by linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)]
    have := d2_step hx
    push_cast
    rw [show (K : ℝ) - 1 + ((i : ℝ) + 1) = (K : ℝ) - 1 + i + 1 by ring,
      show (i : ℝ) + K = (K : ℝ) - 1 + i + 1 by ring]
    exact this
lemma D2_le : ∑' n : ℕ, Real.log n / (n : ℝ) ^ 2 ≤ 0.962 := by
  obtain ⟨l2, l3, l5, -, -, -, -, -⟩ := ConstantsAux.log_primes_le
  have hD := (summable_log2.sum_add_tsum_nat_add 7).symm
  have hdt := d2_tail 7 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hD
  norm_num at hD hdt
  unfold G2 at hdt
  have e4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num]; simp [Real.log_mul, Real.log_pow]
  have e6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num]; simp [Real.log_mul, Real.log_pow]
  rw [hD]
  norm_num [e4, e6] at hdt ⊢
  linarith
lemma S2_le : ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2 ≤ 0.6 := by
  have hmul := mul_eq2
  have hZ : ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 = π ^ 2 / 6 := hasSum_zeta_two.tsum_eq
  have hD := D2_le
  have hS : 0 ≤ ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2 :=
    tsum_nonneg fun n => div_nonneg vonMangoldt_nonneg (by positivity)
  rw [hZ] at hmul
  have hpi : (1.643 : ℝ) ≤ π ^ 2 / 6 := by
    nlinarith [Real.pi_gt_d2, mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 3.14) Real.pi_gt_d2.le]
  set S := ∑' n : ℕ, (Λ n : ℝ) / (n : ℝ) ^ 2
  by_contra h
  have h' := (not_le.mp h).le
  nlinarith [mul_le_mul h' hpi (by norm_num) hS]
end Erdos985.Analytic.BoundsAux
end
section
namespace Erdos233
open Complex ArithmeticFunction Erdos985.Analytic
noncomputable def zeroWave (c : Zeros → ℂ) (u : ℝ) : ℂ :=
  ∑' ρ : Zeros, (mult ρ : ℂ) * c ρ * exp ((((ρ : ℂ).im * u : ℝ) : ℂ) * I)
noncomputable def F (δ : ℝ) (u : ℝ) : ℂ := zeroWave (fun ρ => coef δ ρ) u
end Erdos233
end
section
namespace Erdos233
open Complex Erdos985.Analytic
theorem zero_re_of_RH (hRH : RiemannHypothesis) (ρ : Zeros) : (ρ : ℂ).re = 1 / 2 := by
  obtain ⟨h0, h1⟩ := xiZeta_zero_re_mem ρ.2
  have hs0 : (ρ : ℂ) ≠ 0 := fun h => by rw [h] at h0; simp at h0
  have hs1 : (ρ : ℂ) ≠ 1 := fun h => by rw [h] at h1; simp at h1
  have hξ := ρ.2
  rw [xiZeta_eq hs0 hs1] at hξ
  have hΛ : completedRiemannZeta ρ = 0 := by
    rcases mul_eq_zero.mp hξ with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hs0
      · exact absurd (sub_eq_zero.mp h) hs1
    · exact h
  have hζ : riemannZeta ρ = 0 := by rw [riemannZeta_def_of_ne_zero hs0, hΛ, zero_div]
  refine hRH ρ hζ ?_ hs1
  rintro ⟨n, hn⟩
  have := congrArg Complex.re hn
  simp at this
  rw [this] at h0
  linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
end Erdos233
end
section
namespace Erdos233
open Complex ArithmeticFunction Erdos985.Analytic
lemma cpow_succ_of_RH (hRH : RiemannHypothesis) {y : ℝ} (hy : 0 < y) (ρ : Zeros) :
    (y : ℂ) ^ ((ρ : ℂ) + 1)
      = ((y ^ (3 / 2 : ℝ) : ℝ) : ℂ) * exp ((((ρ : ℂ).im * Real.log y : ℝ) : ℂ) * I) := by
  have hre := zero_re_of_RH hRH ρ
  have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  have hs : (ρ : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) + (((ρ : ℂ).im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> norm_num [hre]
  rw [hs, cpow_add _ _ hyc, ← ofReal_cpow hy.le]
  congr 1
  rw [cpow_def_of_ne_zero hyc, ← ofReal_log hy.le]
  congr 1
  push_cast
  ring
end Erdos233
end
section
namespace Erdos233
open Complex Erdos985.Analytic
namespace DensityAux
lemma two_mul_div_le_log_sub {A B : ℝ} (hB : 0 < B) (hBA : B ≤ A) :
    2 * ((A - B) / (A + B)) ≤ Real.log A - Real.log B := by
  have hA : 0 < A := lt_of_lt_of_le hB hBA
  have hAB : 0 < A + B := by linarith
  set y := (A - B) / (A + B) with hy
  have hy0 : 0 ≤ y := div_nonneg (by linarith) hAB.le
  have hy1 : y < 1 := by rw [hy, div_lt_one hAB]; linarith
  have habs : |y| < 1 := by rw [abs_of_nonneg hy0]; exact hy1
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one habs
  have h1 : 1 + y = 2 * A / (A + B) := by rw [hy]; field_simp; ring
  have h2 : 1 - y = 2 * B / (A + B) := by rw [hy]; field_simp; ring
  have hl : Real.log (1 + y) - Real.log (1 - y) = Real.log A - Real.log B := by
    rw [h1, h2, Real.log_div (by positivity) hAB.ne', Real.log_div (by positivity) hAB.ne',
      Real.log_mul (by norm_num) hA.ne', Real.log_mul (by norm_num) hB.ne']
    ring
  rw [← hl]
  have := le_hasSum hs 0 (fun k _ => by positivity)
  simpa using this
lemma re_term (t : ℝ) (k : ℕ) :
    (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + (1 + t * I))).re
      = t ^ 2 / (((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 + t ^ 2)) := by
  have e1 : ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((k : ℂ) + (1 + t * I)) = ⟨(k : ℝ) + 1, t⟩ := by
    apply Complex.ext <;> simp
  rw [e1, e2, sub_re, one_div, one_div, inv_re, inv_re, normSq_ofReal, ofReal_re]
  simp only [normSq_mk]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk2 : (0 : ℝ) < ((k : ℝ) + 1) * ((k : ℝ) + 1) + t * t := by nlinarith [mul_self_nonneg t]
  field_simp
  ring
noncomputable def g (t x : ℝ) : ℝ := (Real.log (x ^ 2 + t ^ 2) - Real.log (x ^ 2)) / 2
lemma g_nonneg (t : ℝ) {x : ℝ} (hx : 0 < x) : 0 ≤ g t x := by
  unfold g
  have : Real.log (x ^ 2) ≤ Real.log (x ^ 2 + t ^ 2) :=
    Real.log_le_log (by positivity) (by nlinarith [sq_nonneg t])
  linarith
lemma term_le_g (t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    t ^ 2 / (((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 + t ^ 2)) ≤ g t k - g t ((k : ℝ) + 1) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set x : ℝ := (k : ℝ) with hx
  set A := (x ^ 2 + t ^ 2) * (x + 1) ^ 2
  set B := ((x + 1) ^ 2 + t ^ 2) * x ^ 2
  have hB : 0 < B := by positivity
  have hBA : B ≤ A := by
    have : A - B = t ^ 2 * (2 * x + 1) := by ring
    nlinarith [sq_nonneg t]
  have hl := two_mul_div_le_log_sub hB hBA
  have hgl : g t x - g t (x + 1) = (Real.log A - Real.log B) / 2 := by
    unfold g
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    ring
  rw [hgl]
  have hAB : A - B = t ^ 2 * (2 * x + 1) := by ring
  rw [hAB] at hl
  have key : t ^ 2 / ((x + 1) * ((x + 1) ^ 2 + t ^ 2)) ≤ t ^ 2 * (2 * x + 1) / (A + B) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpoly : (2 * x + 1) * ((x + 1) * ((x + 1) ^ 2 + t ^ 2)) - (A + B)
        = 3 * (x + 1) ^ 3 - 2 * (x + 1) ^ 2 + t ^ 2 * x := by ring
    have : 0 ≤ 3 * (x + 1) ^ 3 - 2 * (x + 1) ^ 2 + t ^ 2 * x := by
      have h1 : 0 ≤ (x + 1) ^ 2 * (3 * (x + 1) - 2) := by
        apply mul_nonneg (by positivity); linarith
      nlinarith [mul_nonneg (sq_nonneg t) (by linarith : (0:ℝ) ≤ x)]
    nlinarith [sq_nonneg t]
  linarith
theorem re_digamma_le (t : ℝ) :
    (digamma (1 + t * I)).re ≤ 1 + Real.log (1 + t ^ 2) / 2 := by
  have hw : 1 / 2 < (1 + t * I).re := by simp; norm_num
  have hs := Complex.reCLM.hasSum (Erdos985.Analytic.BoundsAux.hasSum_digamma hw)
  simp only [Complex.reCLM_apply, re_term] at hs
  rw [sub_re, digamma_one, neg_re, ofReal_re] at hs
  set r : ℕ → ℝ := fun k => t ^ 2 / (((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 + t ^ 2))
  have hr0 : ∀ k, 0 ≤ r k := fun k => by positivity
  let G : ℕ → ℝ := fun k => if k = 0 then 1 + g t 1 else g t k
  have hG : ∀ k, r k ≤ G k - G (k + 1) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [G, r, ↓reduceIte, Nat.cast_zero, zero_add, one_ne_zero, Nat.cast_one]
      have : t ^ 2 / (1 * (1 ^ 2 + t ^ 2)) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith
      linarith
    · simp only [G, r, hk.ne', Nat.succ_ne_zero k, ↓reduceIte]
      push_cast
      exact term_le_g t hk
  have hGnn : ∀ k, 0 ≤ G k := by
    intro k
    simp only [G]
    split_ifs with h
    · linarith [g_nonneg t one_pos]
    · exact g_nonneg t (by positivity)
  have hpart : ∀ n, ∑ k ∈ Finset.range n, r k ≤ G 0 := by
    intro n
    calc ∑ k ∈ Finset.range n, r k ≤ ∑ k ∈ Finset.range n, (G k - G (k + 1)) :=
          Finset.sum_le_sum fun k _ => hG k
      _ = G 0 - G n := Finset.sum_range_sub' G n
      _ ≤ G 0 := by linarith [hGnn n]
  have hle := Real.tsum_le_of_sum_range_le hr0 hpart
  rw [hs.tsum_eq] at hle
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  have hG0 : G 0 = 1 + Real.log (1 + t ^ 2) / 2 := by
    simp [G, g]
  linarith
lemma re_one_div_le {z : ℂ} (hz : 1 ≤ z.re) : (1 / z).re ≤ 1 := by
  rw [one_div, inv_re, normSq_apply]
  have h0 : 0 < z.re * z.re + z.im * z.im := by nlinarith [mul_self_nonneg z.im]
  rw [div_le_one h0]
  nlinarith [mul_self_nonneg z.im]
lemma norm_logDeriv_zeta_le {s : ℂ} (hs : s.re = 2) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ 0.6 := by
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  have key := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1
  rw [show deriv riemannZeta s / riemannZeta s = -(-deriv riemannZeta s / riemannZeta s) by ring,
    ← key, norm_neg]
  refine le_trans ?_ Erdos985.Analytic.BoundsAux.S2_le
  have hsum := ArithmeticFunction.LSeriesSummable_vonMangoldt hs1
  rw [LSeries]
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  refine Summable.tsum_le_tsum (fun n => ?_) hsum.norm Erdos985.Analytic.BoundsAux.summable_Λ2
  rw [LSeries.norm_term_eq]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  simp only [hn, ↓reduceIte]
  rw [hs, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  norm_cast
lemma re_logDeriv_xi_le (T : ℝ) :
    (deriv xiZeta (2 + T * I) / xiZeta (2 + T * I)).re ≤ 4 + Real.log (|T| + 2) / 2 := by
  set s : ℂ := 2 + T * I with hsdef
  have hsre : s.re = 2 := by simp [hsdef]
  have hsim : s.im = T := by simp [hsdef]
  have he := PrincipalAux.logDeriv_riemannZeta_eq (s := s) (by rw [hsre]; norm_num)
  rw [PrincipalAux.gammaLogDeriv_one] at he
  have hxi : deriv xiZeta s / xiZeta s = deriv riemannZeta s / riemannZeta s + 1 / s
      + 1 / (s - 1) + (-(1 / 2) * (Real.log Real.pi : ℂ) + (1 / 2) * digamma (s / 2)) := by
    rw [he]; ring
  have hs2 : s / 2 = 1 + ((T / 2 : ℝ) : ℂ) * I := by rw [hsdef]; push_cast; ring
  rw [hxi, hs2]
  have hz := norm_logDeriv_zeta_le hsre
  have hzre := (Complex.re_le_norm (deriv riemannZeta s / riemannZeta s)).trans hz
  have h1 := re_one_div_le (z := s) (by rw [hsre]; norm_num)
  have h2 := re_one_div_le (z := s - 1) (by rw [sub_re, hsre]; norm_num)
  have hd := re_digamma_le (T / 2)
  have hpi : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hlog : Real.log (1 + (T / 2) ^ 2) ≤ 2 * Real.log (|T| + 2) := by
    rw [← Real.log_rpow (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [show ((|T| + 2) ^ (2 : ℝ)) = (|T| + 2) ^ 2 by norm_cast]
    nlinarith [abs_nonneg T, sq_abs T]
  have hre : (-(1 / 2) * (Real.log Real.pi : ℂ)).re + ((1 / 2) * digamma (1 + ((T / 2 : ℝ) : ℂ) * I)).re
      = -(1 / 2) * Real.log Real.pi + (1 / 2) * (digamma (1 + ((T / 2 : ℝ) : ℂ) * I)).re := by
    simp
  simp only [add_re]
  rw [hre]
  linarith
lemma term_le_re (T : ℝ) (ρ : Zeros) :
    (mult ρ : ℝ) / (1 + (T - (ρ : ℂ).im) ^ 2) ≤
      4 * ((mult ρ : ℂ) * (1 / ((2 + T * I) - ρ) + 1 / ρ)).re := by
  obtain ⟨hβ0, hβ1⟩ := xiZeta_zero_re_mem ρ.2
  set β := (ρ : ℂ).re
  set γ := (ρ : ℂ).im
  have hm : (0 : ℝ) ≤ mult ρ := Nat.cast_nonneg _
  simp only [mul_re, natCast_re, natCast_im, zero_mul, sub_zero, add_re]
  have hρ : (1 / (ρ : ℂ)).re ≥ 0 := by
    rw [one_div, inv_re]; exact div_nonneg hβ0.le (normSq_nonneg _)
  have hsr : (1 / ((2 + T * I) - (ρ : ℂ))).re = (2 - β) / ((2 - β) ^ 2 + (T - γ) ^ 2) := by
    rw [one_div, inv_re, normSq_apply]
    simp [β, γ]
    ring
  have hd : 1 / (4 * (1 + (T - γ) ^ 2)) ≤ (2 - β) / ((2 - β) ^ 2 + (T - γ) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by nlinarith [sq_nonneg (T - γ)])]
    nlinarith [sq_nonneg (T - γ), mul_nonneg (sq_nonneg (T - γ)) (by linarith : (0:ℝ) ≤ 1 - β)]
  rw [hsr]
  have : (mult ρ : ℝ) / (1 + (T - γ) ^ 2) = 4 * ((mult ρ : ℝ) * (1 / (4 * (1 + (T - γ) ^ 2)))) := by
    field_simp
  rw [this]
  have := mul_le_mul_of_nonneg_left hd hm
  nlinarith [mul_nonneg hm hρ]
end DensityAux
open DensityAux in
theorem zero_density : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ,
    Summable (fun ρ : Zeros => (mult ρ : ℝ) / (1 + (T - (ρ : ℂ).im) ^ 2)) ∧
    ∑' ρ : Zeros, (mult ρ : ℝ) / (1 + (T - (ρ : ℂ).im) ^ 2) ≤ C * Real.log (|T| + 2) := by
  have hx0 : xiZeta 0 ≠ 0 := by rw [xiZeta_zero]; norm_num
  obtain ⟨-, b, H⟩ := hadamard_logDeriv differentiable_xiZeta hx0 xiZeta_growth
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * ((4 + |b.re|) / Real.log 2 + 1), by positivity, fun T => ?_⟩
  have hne : xiZeta (2 + T * I) ≠ 0 := by
    intro h
    have := (xiZeta_zero_re_mem h).2
    norm_num at this
  obtain ⟨hsum, heq⟩ := H _ hne
  have hre := Complex.reCLM.hasSum hsum.hasSum
  simp only [Complex.reCLM_apply] at hre
  have hcmp := term_le_re T
  have hnn : ∀ ρ : Zeros, 0 ≤ (mult ρ : ℝ) / (1 + (T - (ρ : ℂ).im) ^ 2) :=
    fun ρ => div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hre4 := hre.mul_left 4
  have hS := Summable.of_nonneg_of_le hnn hcmp hre4.summable
  refine ⟨hS, ?_⟩
  have hle := (hS.tsum_le_tsum hcmp hre4.summable).trans_eq hre4.tsum_eq
  have hv := congrArg Complex.re heq
  rw [add_re] at hv
  have hb := re_logDeriv_xi_le T
  have hL : Real.log 2 ≤ Real.log (|T| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg T])
  have hL0 : 0 < Real.log (|T| + 2) := lt_of_lt_of_le hl2 hL
  have hab : -b.re ≤ |b.re| := neg_le_abs _
  have hk : (4 + |b.re|) ≤ (4 + |b.re|) / Real.log 2 * Real.log (|T| + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hL (by positivity)
  nlinarith
end Erdos233
end
section
namespace Erdos233
open Complex Erdos985.Analytic MeasureTheory
private instance : Countable Zeros := PrincipalAux.countable_xiZeta_zeros
private lemma norm_wave_term (c : Zeros → ℂ) (ρ : Zeros) (u : ℝ) :
    ‖(mult ρ : ℂ) * c ρ * exp ((((ρ : ℂ).im * u : ℝ) : ℂ) * I)‖ = (mult ρ : ℝ) * ‖c ρ‖ := by
  rw [norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_natCast]
theorem continuous_zeroWave {c : Zeros → ℂ} (hc : Summable fun ρ => (mult ρ : ℝ) * ‖c ρ‖) :
    Continuous (zeroWave c) :=
  continuous_tsum (fun ρ => by fun_prop) hc (fun ρ u => (norm_wave_term c ρ u).le)
private lemma exp_gauss_le (τ : ℝ) :
    Real.exp (1 - τ ^ 2 / 4) ≤ 2 * Real.exp 1 / (1 + τ ^ 2) := by
  have hD : 0 < 1 + τ ^ 2 := by positivity
  have hx : 0 ≤ τ ^ 2 / 4 := by positivity
  have hq := Real.quadratic_le_exp_of_nonneg hx
  have h2 : 1 + τ ^ 2 ≤ 2 * Real.exp (τ ^ 2 / 4) := by nlinarith [sq_nonneg (τ ^ 2 / 4 - 1)]
  rw [le_div_iff₀ hD, Real.exp_sub]
  have hpos := Real.exp_pos (τ ^ 2 / 4)
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  nlinarith [Real.exp_pos 1]
private lemma gauss_bound (s τ : ℝ) :
    ‖∫ u : ℝ, cexp (-1 * (u : ℂ) ^ 2 + (2 * s + τ * I) * u + (1 - s ^ 2))‖ ≤
      2 * Real.exp 1 * Real.pi ^ (1 / 2 : ℝ) / (1 + τ ^ 2) := by
  rw [integral_cexp_quadratic (by simp)]
  have h1 : (Real.pi : ℂ) / -(-1) = ((Real.pi : ℝ) : ℂ) := by simp
  have h2 : ((1 : ℂ) - s ^ 2) - (2 * s + τ * I) ^ 2 / (4 * -1) =
      ((1 - τ ^ 2 / 4 : ℝ) : ℂ) + ((s * τ : ℝ) : ℂ) * I := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [h1, h2, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos, norm_exp]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  have : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  rw [this, mul_comm (2 * Real.exp 1), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_div_assoc] using exp_gauss_le τ)
    (by positivity)
private lemma wave_identity (s γ γ' u : ℝ) :
    ((Real.exp 1 * Real.exp (-(u - s) ^ 2) : ℝ) : ℂ) *
        (exp (((γ * u : ℝ) : ℂ) * I) * (starRingEnd ℂ) (exp (((γ' * u : ℝ) : ℂ) * I))) =
      cexp (-1 * (u : ℂ) ^ 2 + (2 * s + ((γ - γ' : ℝ) : ℂ) * I) * u + (1 - s ^ 2)) := by
  rw [← exp_conj]
  push_cast
  simp only [map_mul, conj_ofReal, conj_I]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring
theorem mean_value : ∃ C : ℝ, 0 < C ∧ ∀ c : Zeros → ℂ,
    Summable (fun ρ => (mult ρ : ℝ) * ‖c ρ‖) →
    Summable (fun ρ => (mult ρ : ℝ) * ‖c ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 2)) →
    ∀ U : ℝ, ∫ u in U..U + 2, ‖zeroWave c u‖ ^ 2 ≤
      C * ∑' ρ, (mult ρ : ℝ) * ‖c ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 2) := by
  obtain ⟨Cd, hCd, hd⟩ := zero_density
  set B : ℝ := 2 * Real.exp 1 * Real.pi ^ (1 / 2 : ℝ) with hBdef
  have hB : 0 < B := by positivity
  refine ⟨B * Cd, by positivity, ?_⟩
  intro c hc hc2 U
  set s : ℝ := U + 1 with hs
  set W : ℝ → ℝ := fun u => Real.exp 1 * Real.exp (-(u - s) ^ 2) with hW
  set f := zeroWave c with hf
  set A : Zeros → ℝ := fun ρ => (mult ρ : ℝ) * ‖c ρ‖ with hA
  have hA0 : ∀ ρ, 0 ≤ A ρ := fun ρ => by positivity
  set S : ℝ := ∑' ρ, A ρ
  have hfb : ∀ u, ‖f u‖ ≤ S := fun u =>
    tsum_of_norm_bounded hc.hasSum (fun ρ => (norm_wave_term c ρ u).le)
  have hfc : Continuous f := continuous_zeroWave hc
  have hWc : Continuous W := by fun_prop
  have hW0 : ∀ u, 0 ≤ W u := fun u => by positivity
  have hWint : Integrable W := by
    have := ((integrable_exp_neg_mul_sq one_pos).comp_sub_right s).const_mul (Real.exp 1)
    simpa [hW] using this
  have hWf : Integrable (fun u => W u * ‖f u‖ ^ 2) := by
    refine (hWint.mul_const (S ^ 2)).mono' (by fun_prop) (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hfb u) 2) (hW0 u)
  have step1 : ∫ u in U..U + 2, ‖f u‖ ^ 2 ≤ ∫ u, W u * ‖f u‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    calc ∫ u in Set.Ioc U (U + 2), ‖f u‖ ^ 2
        ≤ ∫ u in Set.Ioc U (U + 2), W u * ‖f u‖ ^ 2 := by
          refine setIntegral_mono_on ?_ hWf.integrableOn measurableSet_Ioc fun u hu => ?_
          · exact ((hfc.norm.pow 2).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
          · have h1 : 1 ≤ W u := by
              simp only [hW, ← Real.exp_add]
              apply Real.one_le_exp
              nlinarith [hu.1, hu.2]
            nlinarith [sq_nonneg ‖f u‖]
      _ ≤ ∫ u, W u * ‖f u‖ ^ 2 :=
          setIntegral_le_integral hWf (ae_of_all _ fun u => by positivity)
  set G : Zeros × Zeros → ℝ → ℂ := fun p u =>
    ((mult p.1 : ℂ) * c p.1 * (starRingEnd ℂ) ((mult p.2 : ℂ) * c p.2)) *
      (((W u : ℝ) : ℂ) * (exp ((((p.1 : ℂ).im * u : ℝ) : ℂ) * I) *
        (starRingEnd ℂ) (exp ((((p.2 : ℂ).im * u : ℝ) : ℂ) * I)))) with hG
  clear_value G
  have hGq : ∀ p u, G p u = ((mult p.1 : ℂ) * c p.1 * (starRingEnd ℂ) ((mult p.2 : ℂ) * c p.2)) *
      cexp (-1 * (u : ℂ) ^ 2 + (2 * s + (((p.1 : ℂ).im - (p.2 : ℂ).im : ℝ) : ℂ) * I) * u
        + (1 - s ^ 2)) := fun p u => by
    simp only [hG, hW]; rw [wave_identity]
  have hGnorm : ∀ p u, ‖G p u‖ = A p.1 * A p.2 * W u := fun p u => by
    simp only [hG, hA, norm_mul, RCLike.norm_conj, norm_exp_ofReal_mul_I, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg (hW0 u)]
    ring
  have hpt : ∀ u, (((W u * ‖f u‖ ^ 2 : ℝ)) : ℂ) = ∑' p, G p u := fun u => by
    have hn : ∀ u ρ, ‖(mult ρ : ℂ) * c ρ * exp ((((ρ : ℂ).im * u : ℝ) : ℂ) * I)‖ = A ρ :=
      fun u ρ => norm_wave_term c ρ u
    have hn' : ∀ u ρ, ‖(starRingEnd ℂ) ((mult ρ : ℂ) * c ρ * exp ((((ρ : ℂ).im * u : ℝ) : ℂ) * I))‖
        = A ρ := fun u ρ => by rw [RCLike.norm_conj, hn]
    have hsq : (((‖f u‖ ^ 2 : ℝ)) : ℂ) = f u * (starRingEnd ℂ) (f u) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [ofReal_mul, hsq, hf, zeroWave, conj_tsum,
      tsum_mul_tsum_of_summable_norm (by simpa only [hn u] using hc)
        (by simpa only [hn' u] using hc), ← tsum_mul_left]
    congr 1
    funext p
    simp only [hG, map_mul]
    ring
  have hGint : ∀ p, Integrable (G p) := fun p => by
    have := (integrable_cexp_quadratic (b := 1) (by simp)
      (2 * s + (((p.1 : ℂ).im - (p.2 : ℂ).im : ℝ) : ℂ) * I) (1 - s ^ 2)).const_mul
      ((mult p.1 : ℂ) * c p.1 * (starRingEnd ℂ) ((mult p.2 : ℂ) * c p.2))
    refine this.congr (ae_of_all _ fun u => ?_)
    simp only [hGq]
  have hGsum : Summable fun p => ∫ u, ‖G p u‖ := by
    simp only [hGnorm]
    simp only [integral_const_mul]
    exact (hc.mul_of_nonneg hc (fun ρ => hA0 ρ) (fun ρ => hA0 ρ)).mul_right _
  set bnd : Zeros × Zeros → ℝ := fun p =>
    B * (A p.1 * A p.2) / (1 + ((p.1 : ℂ).im - (p.2 : ℂ).im) ^ 2) with hbnd
  clear_value bnd
  have hGbound : ∀ p, ‖∫ u, G p u‖ ≤ bnd p := fun p => by
    simp only [hGq]
    rw [integral_const_mul, norm_mul]
    have hn : ‖(mult p.1 : ℂ) * c p.1 * (starRingEnd ℂ) ((mult p.2 : ℂ) * c p.2)‖ =
        A p.1 * A p.2 := by
      simp only [hA, norm_mul, RCLike.norm_conj, Complex.norm_natCast]
    rw [hn]
    calc A p.1 * A p.2 * ‖_‖ ≤ A p.1 * A p.2 * (B / (1 + ((p.1 : ℂ).im - (p.2 : ℂ).im) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hA0 _) (hA0 _))
          rw [hBdef]; exact gauss_bound s _
      _ = bnd p := by simp only [hbnd]; ring
  set h : Zeros × Zeros → ℝ := fun p =>
    ((mult p.1 : ℝ) * ‖c p.1‖ ^ 2) *
      ((mult p.2 : ℝ) / (1 + ((p.1 : ℂ).im - (p.2 : ℂ).im) ^ 2)) with hh
  clear_value h
  have hh0 : 0 ≤ h := fun p => by simp only [hh]; positivity
  have hinner : ∀ x : Zeros, Summable fun y => h (x, y) := fun x => by
    simp only [hh]
    exact (hd (x : ℂ).im).1.mul_left _
  have houter_le : ∀ x : Zeros, ∑' y, h (x, y) ≤
      Cd * ((mult x : ℝ) * ‖c x‖ ^ 2 * Real.log (|(x : ℂ).im| + 2)) := fun x => by
    simp only [hh]
    rw [tsum_mul_left]
    have := mul_le_mul_of_nonneg_left (hd (x : ℂ).im).2
      (by positivity : (0 : ℝ) ≤ (mult x : ℝ) * ‖c x‖ ^ 2)
    linarith
  have hhs : Summable h := by
    refine (summable_prod_of_nonneg hh0).2 ⟨hinner, ?_⟩
    exact Summable.of_nonneg_of_le (fun x => tsum_nonneg fun y => hh0 _) houter_le
      (hc2.mul_left Cd)
  have hhs' : Summable fun p : Zeros × Zeros => h p.swap := hhs.prod_symm
  have hbnd_le : ∀ p, bnd p ≤ B / 2 * (h p + h p.swap) := fun p => by
    obtain ⟨x, y⟩ := p
    simp only [hbnd, hh, hA, Prod.swap]
    have hD : 0 < 1 + ((x : ℂ).im - (y : ℂ).im) ^ 2 := by positivity
    have hsym : ((y : ℂ).im - (x : ℂ).im) ^ 2 = ((x : ℂ).im - (y : ℂ).im) ^ 2 := by ring
    rw [hsym]
    have hm : 0 ≤ (mult x : ℝ) * (mult y : ℝ) := by positivity
    have key : (mult x : ℝ) * ‖c x‖ * ((mult y : ℝ) * ‖c y‖) ≤
        ((mult x : ℝ) * ‖c x‖ ^ 2 * (mult y : ℝ) + (mult y : ℝ) * ‖c y‖ ^ 2 * (mult x : ℝ)) / 2 := by
      nlinarith [mul_nonneg hm (sq_nonneg (‖c x‖ - ‖c y‖))]
    calc B * ((mult x : ℝ) * ‖c x‖ * ((mult y : ℝ) * ‖c y‖)) / (1 + ((x : ℂ).im - (y : ℂ).im) ^ 2)
        ≤ B * (((mult x : ℝ) * ‖c x‖ ^ 2 * (mult y : ℝ) + (mult y : ℝ) * ‖c y‖ ^ 2 * (mult x : ℝ))
            / 2) / (1 + ((x : ℂ).im - (y : ℂ).im) ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left key hB.le) hD.le
      _ = _ := by field_simp
  have hbnd_s : Summable bnd :=
    Summable.of_nonneg_of_le (fun p => by simp only [hbnd]; have := hA0 p.1; have := hA0 p.2; positivity)
      hbnd_le ((hhs.add hhs').mul_left _)
  have hsum_le : ∑' p, bnd p ≤ B * ∑' p, h p := by
    calc ∑' p, bnd p ≤ ∑' p : Zeros × Zeros, B / 2 * (h p + h p.swap) :=
          hbnd_s.tsum_le_tsum hbnd_le ((hhs.add hhs').mul_left _)
      _ = B / 2 * (∑' p, h p + ∑' p : Zeros × Zeros, h p.swap) := by rw [tsum_mul_left, hhs.tsum_add hhs']
      _ = B * ∑' p, h p := by
          rw [show (∑' p : Zeros × Zeros, h p.swap) = ∑' p, h p from (Equiv.prodComm _ _).tsum_eq h]
          ring
  have hh_le : ∑' p, h p ≤ Cd * ∑' ρ, (mult ρ : ℝ) * ‖c ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 2) := by
    rw [hhs.tsum_prod' hinner, ← tsum_mul_left]
    exact (hhs.prod).tsum_le_tsum houter_le (hc2.mul_left Cd)
  have hint0 : 0 ≤ ∫ u, W u * ‖f u‖ ^ 2 := integral_nonneg fun u => by positivity
  have step4 : ∫ u, W u * ‖f u‖ ^ 2 ≤ ∑' p, bnd p := by
    have e1 : ∫ u, W u * ‖f u‖ ^ 2 = ‖((∫ u, W u * ‖f u‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hint0]
    rw [e1, ← integral_complex_ofReal]
    simp only [hpt]
    rw [← integral_tsum_of_summable_integral_norm hGint hGsum]
    exact tsum_of_norm_bounded hbnd_s.hasSum hGbound
  calc ∫ u in U..U + 2, ‖zeroWave c u‖ ^ 2 ≤ ∫ u, W u * ‖f u‖ ^ 2 := step1
    _ ≤ ∑' p, bnd p := step4
    _ ≤ B * ∑' p, h p := hsum_le
    _ ≤ B * (Cd * ∑' ρ, (mult ρ : ℝ) * ‖c ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 2)) :=
        mul_le_mul_of_nonneg_left hh_le hB.le
    _ = _ := by ring
end Erdos233
end
section
namespace Erdos233.CoeffAux
open Complex
noncomputable def φ (c : ℂ) (t : ℝ) : ℂ := (((1 + t : ℝ)) : ℂ) ^ c
lemma hasDerivAt_φ (c : ℂ) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (φ c) (c * φ (c - 1) t) t := by
  have h1 : HasDerivAt (fun z : ℂ => 1 + z) 1 (t : ℂ) := (hasDerivAt_id _).const_add 1
  have h2 := h1.cpow_const (c := c) (by
    rw [Complex.mem_slitPlane_iff]; left; simp; linarith)
  have h3 := h2.comp_ofReal
  have he : φ c = fun y : ℝ => (1 + (y : ℂ)) ^ c := by
    funext y; simp [φ]
  rw [he]
  convert h3 using 1
  simp [φ]
lemma norm_φ (c : ℂ) {t : ℝ} (ht : -1 < t) : ‖φ c t‖ = (1 + t) ^ c.re :=
  norm_cpow_eq_rpow_re_of_pos (by linarith) c
lemma norm_sub_le_of_deriv {f f' : ℝ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) (hC : ∀ x ∈ Set.Icc a b, ‖f' x‖ ≤ C) :
    ‖f b - f a‖ ≤ C * (b - a) :=
  norm_image_sub_le_of_norm_deriv_le_segment' (fun x hx => (hf x hx).hasDerivWithinAt)
    (fun x hx => hC x (Set.Ico_subset_Icc_self hx)) b ⟨hab, le_rfl⟩
variable {δ : ℝ} {ρ : ℂ}
lemma coef_eq (δ : ℝ) (ρ : ℂ) :
    coef δ ρ = (φ (ρ + 1) (2 * δ) - 2 * φ (ρ + 1) δ + φ (ρ + 1) 0) / (ρ * (ρ + 1)) := by
  simp [coef, φ]
lemma norm_rho_le (hre : ρ.re = 1 / 2) : ‖ρ‖ ≤ ‖ρ + 1‖ := by
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply]
  simp only [add_re, one_re, add_im, one_im, add_zero, hre]
  nlinarith
lemma rho_ne_zero (hre : ρ.re = 1 / 2) : ρ ≠ 0 := by
  intro h; rw [h] at hre; simp at hre
lemma rho_add_one_ne_zero (hre : ρ.re = 1 / 2) : ρ + 1 ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp [hre] at this; norm_num at this
lemma sq_norm_rho (hre : ρ.re = 1 / 2) : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
  rw [Complex.sq_norm, normSq_apply, hre]; ring
lemma coef_norm_eq (_hre : ρ.re = 1 / 2) (δ : ℝ) :
    ‖coef δ ρ‖ = ‖φ (ρ + 1) (2 * δ) - 2 * φ (ρ + 1) δ + φ (ρ + 1) 0‖ / (‖ρ‖ * ‖ρ + 1‖) := by
  rw [coef_eq, norm_div, norm_mul]
lemma deriv_bound1 (hre : ρ.re = 1 / 2) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(ρ + 1) * φ (ρ + 1 - 1) t‖ ≤ 2 * ‖ρ + 1‖ := by
  rw [norm_mul, norm_φ _ (by linarith), add_sub_cancel_right, hre, mul_comm]
  gcongr
  calc (1 + t) ^ (1 / 2 : ℝ) ≤ (1 + t) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ ≤ 2 := by rw [Real.rpow_one]; linarith
lemma coef_le_first (hre : ρ.re = 1 / 2) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ‖coef δ ρ‖ ≤ 4 * δ / ‖ρ‖ := by
  have hρ0 := norm_pos_iff.mpr (rho_ne_zero hre)
  have hs0 := norm_pos_iff.mpr (rho_add_one_ne_zero hre)
  have hd : ∀ a : ℝ, 0 ≤ a → a + δ ≤ 1 →
      ‖φ (ρ + 1) (a + δ) - φ (ρ + 1) a‖ ≤ 2 * ‖ρ + 1‖ * δ := by
    intro a ha0 ha1
    have := norm_sub_le_of_deriv (f := φ (ρ + 1)) (C := 2 * ‖ρ + 1‖) (by linarith : a ≤ a + δ)
      (fun x hx => hasDerivAt_φ _ (by linarith [hx.1]))
      (fun x hx => deriv_bound1 hre (by linarith [hx.1]) (by linarith [hx.2]))
    simpa using this
  have h1 := hd δ hδ0.le (by linarith)
  have h2 := hd 0 le_rfl (by linarith)
  rw [show δ + δ = 2 * δ by ring] at h1
  rw [zero_add] at h2
  rw [coef_norm_eq hre, div_le_div_iff₀ (by positivity) hρ0]
  have : φ (ρ + 1) (2 * δ) - 2 * φ (ρ + 1) δ + φ (ρ + 1) 0
      = (φ (ρ + 1) (2 * δ) - φ (ρ + 1) δ) - (φ (ρ + 1) δ - φ (ρ + 1) 0) := by ring
  rw [this]
  calc _ ≤ (‖φ (ρ + 1) (2 * δ) - φ (ρ + 1) δ‖ + ‖φ (ρ + 1) δ - φ (ρ + 1) 0‖) * ‖ρ‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (2 * ‖ρ + 1‖ * δ + 2 * ‖ρ + 1‖ * δ) * ‖ρ‖ := by gcongr
    _ = 4 * δ * (‖ρ‖ * ‖ρ + 1‖) := by ring
lemma coef_le_second (hre : ρ.re = 1 / 2) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ‖coef δ ρ‖ ≤ δ ^ 2 := by
  have hρ0 := norm_pos_iff.mpr (rho_ne_zero hre)
  have hs0 := norm_pos_iff.mpr (rho_add_one_ne_zero hre)
  have hψ : ∀ a : ℝ, 0 ≤ a → ‖φ ρ (a + δ) - φ ρ a‖ ≤ ‖ρ‖ * δ := by
    intro a ha0
    have := norm_sub_le_of_deriv (f := φ ρ) (C := ‖ρ‖) (by linarith : a ≤ a + δ)
      (fun x hx => hasDerivAt_φ _ (by linarith [hx.1]))
      (fun x hx => by
        rw [norm_mul, norm_φ _ (by linarith [hx.1])]
        have : (1 + x) ^ (ρ - 1).re ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hx.1]) (by simp [hre]; norm_num)
        have := norm_nonneg ρ
        nlinarith)
    simpa using this
  set h : ℝ → ℂ := fun t => φ (ρ + 1) (t + δ) - φ (ρ + 1) t with hh
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) δ, HasDerivAt h
      ((ρ + 1) * φ (ρ + 1 - 1) (x + δ) - (ρ + 1) * φ (ρ + 1 - 1) x) x := by
    intro x hx
    have h1 := hasDerivAt_φ (ρ + 1) (t := x + δ) (by linarith [hx.1])
    have h1' : HasDerivAt (fun t => φ (ρ + 1) (t + δ)) ((ρ + 1) * φ (ρ + 1 - 1) (x + δ)) x := by
      simpa using h1.comp_add_const x δ
    exact h1'.sub (hasDerivAt_φ (ρ + 1) (by linarith [hx.1]))
  have hmain := norm_sub_le_of_deriv (f := h) (C := ‖ρ + 1‖ * (‖ρ‖ * δ)) hδ0.le hderiv
    (fun x hx => by
      rw [add_sub_cancel_right, ← mul_sub, norm_mul]
      gcongr
      exact hψ x hx.1)
  have hnum : φ (ρ + 1) (2 * δ) - 2 * φ (ρ + 1) δ + φ (ρ + 1) 0 = h δ - h 0 := by
    simp only [hh, zero_add]; rw [show δ + δ = 2 * δ by ring]; ring
  rw [coef_norm_eq hre, hnum, div_le_iff₀ (by positivity)]
  calc ‖h δ - h 0‖ ≤ ‖ρ + 1‖ * (‖ρ‖ * δ) * (δ - 0) := hmain
    _ = δ ^ 2 * (‖ρ‖ * ‖ρ + 1‖) := by ring
lemma coef_le_trivial (hre : ρ.re = 1 / 2) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ‖coef δ ρ‖ ≤ 52 / (1 + ρ.im ^ 2) := by
  have hρ0 := norm_pos_iff.mpr (rho_ne_zero hre)
  have hb : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖φ (ρ + 1) t‖ ≤ 4 := by
    intro t h0 h1
    rw [norm_φ _ (by linarith)]
    simp only [add_re, one_re, hre]
    calc (1 + t) ^ (1 / 2 + 1 : ℝ) ≤ (1 + t) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ 4 := by rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; nlinarith
  have hnum : ‖φ (ρ + 1) (2 * δ) - 2 * φ (ρ + 1) δ + φ (ρ + 1) 0‖ ≤ 13 := by
    calc _ ≤ ‖φ (ρ + 1) (2 * δ)‖ + ‖2 * φ (ρ + 1) δ‖ + ‖φ (ρ + 1) 0‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ 4 + 2 * 4 + 1 := by
          rw [norm_mul]
          have : ‖φ (ρ + 1) 0‖ = 1 := by simp [φ]
          rw [this]
          gcongr
          · exact hb _ (by linarith) (by linarith)
          · norm_num
          · exact hb _ hδ0.le (by linarith)
      _ = 13 := by norm_num
  have hden : ‖ρ‖ ^ 2 ≤ ‖ρ‖ * ‖ρ + 1‖ := by
    rw [sq]; exact mul_le_mul_of_nonneg_left (norm_rho_le hre) (norm_nonneg _)
  have hs0 := norm_pos_iff.mpr (rho_add_one_ne_zero hre)
  have hsq := sq_norm_rho hre
  rw [coef_norm_eq hre, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ρ.im]
end Erdos233.CoeffAux
end
section
namespace Erdos233.CoeffAux
noncomputable def T (k : ℝ) : ℝ := (Real.log (k + 5) + 2) ^ 2 / k
lemma one_le_log_add_five {k : ℝ} (hk : 0 ≤ k) : 1 ≤ Real.log (k + 5) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith
lemma step (k : ℝ) (hk : 1 ≤ k) :
    Real.log (k + 5) ^ 2 / (k + 1) ^ 2 ≤ T k - T (k + 1) := by
  have hL := one_le_log_add_five (by linarith : (0:ℝ) ≤ k)
  have hB : Real.log (k + 6) ≤ Real.log (k + 5) + 1 / (k + 5) := by
    have := Real.log_le_sub_one_of_pos (x := (k + 6) / (k + 5)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at this
    have h2 : (k + 6) / (k + 5) - 1 = 1 / (k + 5) := by field_simp; ring
    linarith
  have hB0 : Real.log (k + 5) ≤ Real.log (k + 6) := Real.log_le_log (by linarith) (by linarith)
  unfold T
  rw [show k + 1 + 5 = k + 6 by ring]
  set L := Real.log (k + 5)
  set d := Real.log (k + 6) - L with hd
  have hL' : Real.log (k + 6) = L + d := by rw [hd]; ring
  rw [hL']
  have hd0 : 0 ≤ d := by linarith
  have hd1 : (k + 1) * d ≤ 1 := by
    have : d ≤ 1 / (k + 5) := by linarith
    calc (k + 1) * d ≤ (k + 1) * (1 / (k + 5)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by linarith)]; linarith
  have hdle : d ≤ 1 := by nlinarith
  have hk0 : 0 < k := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have key : L ^ 2 * k + (L + d + 2) ^ 2 * (k * (k + 1)) ≤ (L + 2) ^ 2 * (k + 1) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hk0.le (by linarith : (0:ℝ) ≤ 2 * L + 4 + d))
      (by linarith : (0:ℝ) ≤ 1 - (k + 1) * d), mul_nonneg hk0.le hd0,
      mul_nonneg hk0.le (by linarith : (0:ℝ) ≤ 2 * L - 1 + (1 - d))]
  have hpos : 0 < k * (k + 1) := by positivity
  nlinarith [key, hpos]
lemma telescope (N : ℕ) (hN : 1 ≤ N) (j : ℕ) :
    ∑ i ∈ Finset.range j, Real.log ((N + i : ℕ) + 5 : ℝ) ^ 2 / (((N + i : ℕ) : ℝ) + 1) ^ 2
      ≤ T N - T ((N + j : ℕ) : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have := step ((N + j : ℕ) : ℝ) (by exact_mod_cast le_trans hN (Nat.le_add_right _ _))
    have h2 : ((N + (j + 1) : ℕ) : ℝ) = ((N + j : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [h2]
    linarith
lemma T_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ T k := by unfold T; positivity
noncomputable def w (δ : ℝ) (n : ℕ) : ℝ := min (δ ^ 4) (16 * δ ^ 2 / ((n : ℝ) ^ 2 + 1 / 4))
lemma w_nonneg (δ : ℝ) (n : ℕ) : 0 ≤ w δ n := by
  unfold w; exact le_min (by positivity) (by positivity)
theorem series_bound (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    Summable (fun n : ℕ => w δ n * Real.log (n + 4) ^ 2) ∧
    ∑' n : ℕ, w δ n * Real.log (n + 4) ^ 2 ≤ 300 * δ ^ 3 * Real.log (2 / δ) ^ 2 := by
  set u := 1 / δ with hu
  have hu2 : 2 ≤ u := by rw [hu, le_div_iff₀ hδ0]; linarith
  have hδu : δ = 1 / u := by rw [hu]; field_simp
  set ℓ := Real.log (2 / δ) with hℓ
  have h2δ : 2 / δ = 2 * u := by rw [hu]; ring
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓ, h2δ, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  set N : ℕ := ⌈u⌉₊ with hNdef
  have hNu : u ≤ N := Nat.le_ceil u
  have hNu' : (N : ℝ) < u + 1 := Nat.ceil_lt_add_one (by linarith)
  have hN1 : 1 ≤ N := by exact_mod_cast (by linarith : (1:ℝ) ≤ N)
  have hlogN : Real.log ((N : ℝ) + 5) ≤ 2 * ℓ := by
    rw [hℓ, h2δ, ← Real.log_rpow (by positivity)]
    apply Real.log_le_log (by positivity)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    push_cast
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ u - 2) (by linarith : (0:ℝ) ≤ 4 * u + 7)]
  have hlogN4 : Real.log ((N : ℝ) + 4) ≤ 2 * ℓ :=
    le_trans (Real.log_le_log (by positivity) (by linarith)) hlogN
  have hnn : ∀ n : ℕ, 0 ≤ w δ n * Real.log (n + 4) ^ 2 :=
    fun n => mul_nonneg (w_nonneg _ _) (sq_nonneg _)
  have head : ∑ n ∈ Finset.range (N + 1), w δ n * Real.log (n + 4) ^ 2 ≤ 8 * δ ^ 3 * ℓ ^ 2 := by
    calc ∑ n ∈ Finset.range (N + 1), w δ n * Real.log (n + 4) ^ 2
        ≤ ∑ n ∈ Finset.range (N + 1), δ ^ 4 * (2 * ℓ) ^ 2 := by
          apply Finset.sum_le_sum
          intro n hn
          have hn' : (n : ℝ) ≤ N := by
            exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
          gcongr
          · exact min_le_left _ _
          · exact Real.log_nonneg (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
          · exact le_trans (Real.log_le_log (by positivity) (by linarith)) hlogN4
      _ = ((N : ℝ) + 1) * δ ^ 4 * (4 * ℓ ^ 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ (2 * u) * δ ^ 4 * (4 * ℓ ^ 2) := by gcongr; linarith
      _ = 8 * δ ^ 3 * ℓ ^ 2 := by rw [hδu]; field_simp; ring
  have hTN : T N ≤ 16 * δ * ℓ ^ 2 := by
    unfold T
    rw [div_le_iff₀ (by positivity)]
    have h1 : (Real.log ((N : ℝ) + 5) + 2) ^ 2 ≤ (4 * ℓ) ^ 2 := by
      have := Real.log_nonneg (by linarith : (1:ℝ) ≤ (N : ℝ) + 5)
      gcongr; linarith
    have h2 : 1 ≤ δ * N := by
      rw [hδu, one_div_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
    nlinarith [sq_nonneg ℓ]
  have tail : ∀ j : ℕ, ∑ i ∈ Finset.range j, w δ (N + 1 + i) * Real.log (((N + 1 + i : ℕ) : ℝ) + 4) ^ 2
      ≤ 256 * δ ^ 3 * ℓ ^ 2 := by
    intro j
    calc _ ≤ ∑ i ∈ Finset.range j, 16 * δ ^ 2 *
          (Real.log ((N + i : ℕ) + 5 : ℝ) ^ 2 / (((N + i : ℕ) : ℝ) + 1) ^ 2) := by
          apply Finset.sum_le_sum
          intro i _
          have hc : ((N + 1 + i : ℕ) : ℝ) = ((N + i : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hc, show ((N + i : ℕ) : ℝ) + 1 + 4 = ((N + i : ℕ) : ℝ) + 5 by ring]
          have hw : w δ (N + 1 + i) ≤ 16 * δ ^ 2 / (((N + i : ℕ) : ℝ) + 1) ^ 2 := by
            unfold w
            refine le_trans (min_le_right _ _) ?_
            rw [hc]
            apply div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          calc w δ (N + 1 + i) * Real.log (((N + i : ℕ) : ℝ) + 5) ^ 2
              ≤ 16 * δ ^ 2 / (((N + i : ℕ) : ℝ) + 1) ^ 2 * Real.log (((N + i : ℕ) : ℝ) + 5) ^ 2 := by
                gcongr
            _ = _ := by ring
      _ = 16 * δ ^ 2 * ∑ i ∈ Finset.range j,
          Real.log ((N + i : ℕ) + 5 : ℝ) ^ 2 / (((N + i : ℕ) : ℝ) + 1) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 16 * δ ^ 2 * T N := by
          gcongr
          exact le_trans (telescope N hN1 j) (by linarith [T_nonneg (Nat.cast_nonneg (N + j) : (0:ℝ) ≤ _)])
      _ ≤ 16 * δ ^ 2 * (16 * δ * ℓ ^ 2) := by gcongr
      _ = 256 * δ ^ 3 * ℓ ^ 2 := by ring
  have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range M, w δ n * Real.log (n + 4) ^ 2
      ≤ 300 * δ ^ 3 * ℓ ^ 2 := by
    intro M
    calc ∑ n ∈ Finset.range M, w δ n * Real.log (n + 4) ^ 2
        ≤ ∑ n ∈ Finset.range (N + 1 + M), w δ n * Real.log (n + 4) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
            (fun n _ _ => hnn n)
      _ = ∑ n ∈ Finset.range (N + 1), w δ n * Real.log (n + 4) ^ 2 +
          ∑ i ∈ Finset.range M, w δ (N + 1 + i) * Real.log (((N + 1 + i : ℕ) : ℝ) + 4) ^ 2 :=
          Finset.sum_range_add _ _ _
      _ ≤ 8 * δ ^ 3 * ℓ ^ 2 + 256 * δ ^ 3 * ℓ ^ 2 := add_le_add head (tail M)
      _ ≤ 300 * δ ^ 3 * ℓ ^ 2 := by nlinarith [sq_nonneg ℓ, pow_pos hδ0 3]
  exact ⟨summable_of_sum_range_le hnn hpart, Real.tsum_le_of_sum_range_le hnn hpart⟩
end Erdos233.CoeffAux
end
section
namespace Erdos233
open Complex Erdos985.Analytic Erdos233.CoeffAux
theorem coef_sums (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
    Summable (fun ρ : Zeros => (mult ρ : ℝ) * ‖coef δ ρ‖) ∧
    Summable (fun ρ : Zeros => (mult ρ : ℝ) * ‖coef δ ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 2)) ∧
    ∑' ρ : Zeros, (mult ρ : ℝ) * ‖coef δ ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 2)
      ≤ C * δ ^ 3 * Real.log (2 / δ) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := zero_density
  refine ⟨1200 * C, by positivity, fun δ hδ0 hδ => ?_⟩
  have hre := zero_re_of_RH hRH
  have hS1 : Summable (fun ρ : Zeros => (mult ρ : ℝ) * ‖coef δ ρ‖) := by
    refine Summable.of_nonneg_of_le (fun ρ => by positivity) (fun ρ => ?_) ((hC 0).1.mul_left 52)
    have := coef_le_trivial (hre ρ) hδ0 hδ
    have hm : (0 : ℝ) ≤ mult ρ := Nat.cast_nonneg _
    calc (mult ρ : ℝ) * ‖coef δ ρ‖ ≤ (mult ρ : ℝ) * (52 / (1 + (ρ : ℂ).im ^ 2)) := by gcongr
      _ = 52 * ((mult ρ : ℝ) / (1 + (0 - (ρ : ℂ).im) ^ 2)) := by ring
  set P : ℕ → Zeros → ℝ := fun n ρ => (mult ρ : ℝ) / (1 + ((n : ℝ) - (ρ : ℂ).im) ^ 2) +
    (mult ρ : ℝ) / (1 + (-(n : ℝ) - (ρ : ℂ).im) ^ 2) with hP
  set f : ℕ → Zeros → ℝ := fun n ρ => 2 * w δ n * Real.log (n + 4) * P n ρ with hf
  have hlog0 : ∀ n : ℕ, 0 ≤ Real.log ((n : ℝ) + 4) :=
    fun n => Real.log_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hP0 : ∀ n ρ, 0 ≤ P n ρ := fun n ρ => by simp only [hP]; positivity
  have hf0 : ∀ n ρ, 0 ≤ f n ρ := fun n ρ => by
    simp only [hf]
    have := w_nonneg δ n; have := hlog0 n; have := hP0 n ρ
    positivity
  have hPs : ∀ n : ℕ, Summable (P n) := fun n => (hC n).1.add (hC (-(n : ℝ))).1
  have hPt : ∀ n : ℕ, ∑' ρ, P n ρ ≤ 2 * C * Real.log (n + 4) := by
    intro n
    simp only [hP]
    rw [Summable.tsum_add (hC n).1 (hC (-(n : ℝ))).1]
    have h1 := (hC n).2
    have h2 := (hC (-(n : ℝ))).2
    rw [abs_neg, Nat.abs_cast] at h2
    rw [Nat.abs_cast] at h1
    have : Real.log ((n : ℝ) + 2) ≤ Real.log (n + 4) :=
      Real.log_le_log (by positivity) (by linarith)
    nlinarith
  have hfs : ∀ n, Summable (f n) := fun n => (hPs n).mul_left _
  have hft : ∀ n : ℕ, ∑' ρ, f n ρ ≤ 4 * C * (w δ n * Real.log (n + 4) ^ 2) := by
    intro n
    simp only [hf]
    rw [tsum_mul_left]
    have := w_nonneg δ n
    have := hlog0 n
    calc 2 * w δ n * Real.log (n + 4) * ∑' ρ, P n ρ
        ≤ 2 * w δ n * Real.log (n + 4) * (2 * C * Real.log (n + 4)) := by
          gcongr; exact hPt n
      _ = _ := by ring
  obtain ⟨hbS, hbT⟩ := series_bound δ hδ0 hδ
  have hfsum : Summable (Function.uncurry f) := by
    refine (summable_prod_of_nonneg (f := Function.uncurry f) (fun p => hf0 p.1 p.2)).mpr
      ⟨fun n => hfs n, ?_⟩
    exact Summable.of_nonneg_of_le (fun n => tsum_nonneg (hf0 n)) hft (hbS.mul_left _)
  have hslice : ∀ ρ, Summable (fun n => f n ρ) := fun ρ =>
    hfsum.comp_injective (i := fun n => (n, ρ)) (fun a b h => by simpa using h)
  have hsumρ : Summable (fun ρ => ∑' n, f n ρ) := hfsum.prod_symm.prod
  have hpt : ∀ ρ : Zeros, (mult ρ : ℝ) * ‖coef δ ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 2)
      ≤ f ⌊|(ρ : ℂ).im|⌋₊ ρ := by
    intro ρ
    set γ := (ρ : ℂ).im with hγ
    set n := ⌊|γ|⌋₊ with hn
    have hn1 : (n : ℝ) ≤ |γ| := Nat.floor_le (abs_nonneg _)
    have hn2 : |γ| < n + 1 := Nat.lt_floor_add_one _
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hm : (0 : ℝ) ≤ mult ρ := Nat.cast_nonneg _
    have hw : ‖coef δ ρ‖ ^ 2 ≤ w δ n := by
      unfold w
      refine le_min ?_ ?_
      · have := coef_le_second (hre ρ) hδ0 hδ
        calc ‖coef δ ρ‖ ^ 2 ≤ (δ ^ 2) ^ 2 := by gcongr
          _ = δ ^ 4 := by ring
      · have h := coef_le_first (hre ρ) hδ0 hδ
        have hsq := sq_norm_rho (hre ρ)
        have hρ0 := norm_pos_iff.mpr (rho_ne_zero (hre ρ))
        calc ‖coef δ ρ‖ ^ 2 ≤ (4 * δ / ‖(ρ : ℂ)‖) ^ 2 := by gcongr
          _ = 16 * δ ^ 2 / (1 / 4 + γ ^ 2) := by rw [div_pow, hsq]; ring
          _ ≤ 16 * δ ^ 2 / ((n : ℝ) ^ 2 + 1 / 4) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            have : (n : ℝ) ^ 2 ≤ γ ^ 2 := by rw [← sq_abs γ]; gcongr
            linarith
    have hlog : Real.log (|γ| + 2) ≤ Real.log (n + 4) :=
      Real.log_le_log (by positivity) (by linarith)
    have hlogγ : 0 ≤ Real.log (|γ| + 2) := Real.log_nonneg (by linarith [abs_nonneg γ])
    have hP2 : (mult ρ : ℝ) ≤ 2 * P n ρ := by
      simp only [hP]
      have key : ∀ x : ℝ, x ^ 2 < 1 → (mult ρ : ℝ) ≤ 2 * ((mult ρ : ℝ) / (1 + x ^ 2)) := by
        intro x hx
        have : (mult ρ : ℝ) / 2 ≤ (mult ρ : ℝ) / (1 + x ^ 2) :=
          div_le_div_of_nonneg_left hm (by positivity) (by linarith)
        linarith
      have ha : 0 ≤ (mult ρ : ℝ) / (1 + ((n : ℝ) - γ) ^ 2) := by positivity
      have hb : 0 ≤ (mult ρ : ℝ) / (1 + (-(n : ℝ) - γ) ^ 2) := by positivity
      rcases le_or_gt 0 γ with hg | hg
      · rw [abs_of_nonneg hg] at hn1 hn2
        have := key ((n : ℝ) - γ) (by nlinarith)
        linarith
      · rw [abs_of_neg hg] at hn1 hn2
        have := key (-(n : ℝ) - γ) (by nlinarith)
        linarith
    have hw0 := w_nonneg δ n
    have hl0 := hlog0 n
    calc (mult ρ : ℝ) * ‖coef δ ρ‖ ^ 2 * Real.log (|γ| + 2)
        ≤ (mult ρ : ℝ) * w δ n * Real.log (n + 4) := by gcongr
      _ ≤ (2 * P n ρ) * w δ n * Real.log (n + 4) := by gcongr
      _ = f n ρ := by simp only [hf]; ring
  have hpt' : ∀ ρ : Zeros, (mult ρ : ℝ) * ‖coef δ ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 2)
      ≤ ∑' n, f n ρ := fun ρ =>
    (hpt ρ).trans ((hslice ρ).le_tsum _ (fun j _ => hf0 j ρ))
  have hS2 : Summable (fun ρ : Zeros =>
      (mult ρ : ℝ) * ‖coef δ ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 2)) :=
    Summable.of_nonneg_of_le (fun ρ => mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith [abs_nonneg (ρ : ℂ).im]))) hpt' hsumρ
  refine ⟨hS1, hS2, ?_⟩
  calc ∑' ρ : Zeros, (mult ρ : ℝ) * ‖coef δ ρ‖ ^ 2 * Real.log (|(ρ : ℂ).im| + 2)
      ≤ ∑' ρ, ∑' n, f n ρ := Summable.tsum_le_tsum hpt' hS2 hsumρ
    _ = ∑' n, ∑' ρ, f n ρ := hfsum.tsum_comm' hfs hslice
    _ ≤ ∑' n : ℕ, 4 * C * (w δ n * Real.log (n + 4) ^ 2) :=
        Summable.tsum_le_tsum hft hfsum.prod (hbS.mul_left _)
    _ = 4 * C * ∑' n : ℕ, w δ n * Real.log (n + 4) ^ 2 := tsum_mul_left
    _ ≤ 4 * C * (300 * δ ^ 3 * Real.log (2 / δ) ^ 2) := by gcongr
    _ = 1200 * C * δ ^ 3 * Real.log (2 / δ) ^ 2 := by ring
end Erdos233
end
section
namespace Erdos233
open Complex Erdos985.Analytic MeasureTheory intervalIntegral
theorem mean_square (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
    IntervalIntegrable (fun y => (y ^ (3 / 2 : ℝ) * ‖F δ (Real.log y)‖) ^ 2) volume x (4 * x) ∧
    ∫ y in x..4 * x, (y ^ (3 / 2 : ℝ) * ‖F δ (Real.log y)‖) ^ 2
      ≤ C * x ^ 4 * δ ^ 3 * Real.log (2 / δ) ^ 2 := by
  obtain ⟨Cm, hCm, hM⟩ := mean_value
  obtain ⟨Cc, hCc, hc⟩ := coef_sums hRH
  refine ⟨256 * Cm * Cc, by positivity, fun x hx δ hδ hδ' => ?_⟩
  obtain ⟨hs1, hs2, hsum⟩ := hc δ hδ hδ'
  have hFc : Continuous (F δ) := continuous_zeroWave hs1
  have hx0 : 0 < x := by linarith
  have hx4 : x ≤ 4 * x := by linarith
  have hlogc : ContinuousOn Real.log (Set.Icc x (4 * x)) :=
    Real.continuousOn_log.mono fun y hy => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact (lt_of_lt_of_le hx0 hy.1).ne'
  have hG : ContinuousOn (fun y => ‖F δ (Real.log y)‖ ^ 2) (Set.Icc x (4 * x)) :=
    ((hFc.comp_continuousOn hlogc).norm).pow 2
  have hpow : ContinuousOn (fun y : ℝ => y ^ (3 / 2 : ℝ)) (Set.Icc x (4 * x)) :=
    fun y hy => (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).continuousWithinAt
  have hInt : ContinuousOn (fun y => (y ^ (3 / 2 : ℝ) * ‖F δ (Real.log y)‖) ^ 2)
      (Set.Icc x (4 * x)) :=
    (hpow.mul ((hFc.comp_continuousOn hlogc).norm)).pow 2
  have hII : IntervalIntegrable (fun y => (y ^ (3 / 2 : ℝ) * ‖F δ (Real.log y)‖) ^ 2)
      volume x (4 * x) :=
    (hInt.mono (by rw [Set.uIcc_of_le hx4])).intervalIntegrable
  refine ⟨hII, ?_⟩
  have hGI : IntervalIntegrable (fun y => ‖F δ (Real.log y)‖ ^ 2) volume x (4 * x) :=
    (hG.mono (by rw [Set.uIcc_of_le hx4])).intervalIntegrable
  have h1 : ∫ y in x..4 * x, (y ^ (3 / 2 : ℝ) * ‖F δ (Real.log y)‖) ^ 2
      ≤ ∫ y in x..4 * x, 64 * x ^ 3 * ‖F δ (Real.log y)‖ ^ 2 := by
    refine integral_mono_on hx4 hII (hGI.const_mul _) fun y hy => ?_
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have e : (y ^ (3 / 2 : ℝ)) ^ 2 = y ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]; norm_num
    rw [mul_pow, e]
    have : y ^ 3 ≤ (4 * x) ^ 3 := pow_le_pow_left₀ hy0 hy.2 3
    have h0 : 0 ≤ ‖F δ (Real.log y)‖ ^ 2 := by positivity
    nlinarith
  have h2 : ∫ y in x..4 * x, ‖F δ (Real.log y)‖ ^ 2
      = ∫ u in Real.log x..Real.log (4 * x), ‖F δ u‖ ^ 2 * Real.exp u := by
    have hsub := integral_comp_mul_deriv' (a := Real.log x) (b := Real.log (4 * x))
      (f := Real.exp) (f' := Real.exp) (g := fun y => ‖F δ (Real.log y)‖ ^ 2)
      (fun u _ => Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn (by
        refine ContinuousOn.pow (ContinuousOn.norm (hFc.comp_continuousOn ?_)) 2
        exact Real.continuousOn_log.mono fun y hy => by
          obtain ⟨u, -, rfl⟩ := hy
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          exact (Real.exp_pos u).ne')
    rw [Real.exp_log hx0, Real.exp_log (by linarith)] at hsub
    rw [← hsub]
    refine integral_congr fun u _ => ?_
    simp [Function.comp, Real.log_exp]
  have hlog4 : Real.log (4 * x) = Real.log x + Real.log 4 := by
    rw [Real.log_mul (by norm_num) hx0.ne']; ring
  have hlog4' : Real.log 4 < 2 := by
    have := Real.log_two_lt_d9
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have hl0 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hab : Real.log x ≤ Real.log (4 * x) := by rw [hlog4]; linarith
  have hFI : ∀ a b : ℝ, IntervalIntegrable (fun u => ‖F δ u‖ ^ 2) volume a b := fun a b =>
    ((hFc.norm).pow 2).intervalIntegrable _ _
  have h3 : ∫ u in Real.log x..Real.log (4 * x), ‖F δ u‖ ^ 2 * Real.exp u
      ≤ 4 * x * ∫ u in Real.log x..Real.log x + 2, ‖F δ u‖ ^ 2 := by
    calc ∫ u in Real.log x..Real.log (4 * x), ‖F δ u‖ ^ 2 * Real.exp u
        ≤ ∫ u in Real.log x..Real.log (4 * x), 4 * x * ‖F δ u‖ ^ 2 := by
          refine integral_mono_on hab
            ((((hFc.norm).pow 2).mul Real.continuous_exp).intervalIntegrable _ _)
            ((hFI _ _).const_mul _) fun u hu => ?_
          have : Real.exp u ≤ 4 * x := by
            calc Real.exp u ≤ Real.exp (Real.log (4 * x)) := Real.exp_le_exp.2 hu.2
              _ = 4 * x := Real.exp_log (by linarith)
          have h0 : 0 ≤ ‖F δ u‖ ^ 2 := by positivity
          nlinarith
      _ = 4 * x * ∫ u in Real.log x..Real.log (4 * x), ‖F δ u‖ ^ 2 := integral_const_mul _ _
      _ ≤ 4 * x * ∫ u in Real.log x..Real.log x + 2, ‖F δ u‖ ^ 2 := by
          gcongr
          exact integral_mono_interval le_rfl hab (by rw [hlog4]; linarith)
            (Filter.Eventually.of_forall fun u => by positivity) (hFI _ _)
  have h4 := hM (fun ρ => coef δ ρ) hs1 hs2 (Real.log x)
  have hF_eq : (fun u => ‖F δ u‖ ^ 2) = fun u => ‖zeroWave (fun ρ => coef δ ρ) u‖ ^ 2 := rfl
  have hI0 : 0 ≤ ∫ u in Real.log x..Real.log x + 2, ‖F δ u‖ ^ 2 :=
    integral_nonneg (by linarith) fun u _ => by positivity
  calc ∫ y in x..4 * x, (y ^ (3 / 2 : ℝ) * ‖F δ (Real.log y)‖) ^ 2
      ≤ ∫ y in x..4 * x, 64 * x ^ 3 * ‖F δ (Real.log y)‖ ^ 2 := h1
    _ = 64 * x ^ 3 * ∫ y in x..4 * x, ‖F δ (Real.log y)‖ ^ 2 := integral_const_mul _ _
    _ ≤ 64 * x ^ 3 * (4 * x * ∫ u in Real.log x..Real.log x + 2, ‖F δ u‖ ^ 2) := by
        rw [h2]; gcongr
    _ = 256 * x ^ 4 * ∫ u in Real.log x..Real.log x + 2, ‖F δ u‖ ^ 2 := by ring
    _ ≤ 256 * x ^ 4 * (Cm * (Cc * δ ^ 3 * Real.log (2 / δ) ^ 2)) := by
        gcongr
        exact h4.trans (mul_le_mul_of_nonneg_left hsum hCm.le)
    _ = 256 * Cm * Cc * x ^ 4 * δ ^ 3 * Real.log (2 / δ) ^ 2 := by ring
end Erdos233
end
namespace Erdos233
open Complex ArithmeticFunction Erdos985.Analytic MeasureTheory

theorem H2_proof : RiemannHypothesis → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ∀ δ : ℝ, 0 < δ →
    δ ≤ 1 / 2 →
    IntervalIntegrable (fun y : ℝ =>
      ‖∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * ((y : ℂ) ^ ((ρ : ℂ) + 1) *
            ((((1 + 2 * δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 2 * ((1 + δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) + 1)
              / ((ρ : ℂ) * ((ρ : ℂ) + 1))))‖ ^ 2) MeasureTheory.volume x (4 * x) ∧
    ∫ y in x..4 * x,
      ‖∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * ((y : ℂ) ^ ((ρ : ℂ) + 1) *
            ((((1 + 2 * δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 2 * ((1 + δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) + 1)
              / ((ρ : ℂ) * ((ρ : ℂ) + 1))))‖ ^ 2
      ≤ C * x ^ 4 * δ ^ 3 * Real.log (2 / δ) ^ 2 := by
  intro hRH
  obtain ⟨C, hC, hM⟩ := mean_square hRH
  refine ⟨C, hC, fun x hx δ hδ hδ' => ?_⟩
  have hx0 : 0 < x := by linarith
  have key : ∀ y : ℝ, 0 < y →
      ‖∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * ((y : ℂ) ^ ((ρ : ℂ) + 1) *
            ((((1 + 2 * δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 2 * ((1 + δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) + 1)
              / ((ρ : ℂ) * ((ρ : ℂ) + 1))))‖ ^ 2
        = (y ^ (3 / 2 : ℝ) * ‖F δ (Real.log y)‖) ^ 2 := by
    intro y hy0
    rw [tsum_zeta_zeros (fun ρ => (y : ℂ) ^ (ρ + 1) *
      ((((1 + 2 * δ : ℝ) : ℂ) ^ (ρ + 1) - 2 * ((1 + δ : ℝ) : ℂ) ^ (ρ + 1) + 1) / (ρ * (ρ + 1))))]
    have hW : ∑' ρ : Zeros, (mult ρ : ℂ) * ((y : ℂ) ^ ((ρ : ℂ) + 1) * coef δ ρ)
        = ((y ^ (3 / 2 : ℝ) : ℝ) : ℂ) * F δ (Real.log y) := by
      rw [F, zeroWave, ← tsum_mul_left]
      refine tsum_congr fun ρ => ?_
      rw [cpow_succ_of_RH hRH hy0 ρ]
      ring
    have hW' := congrArg (fun z => ‖z‖ ^ 2) hW
    simp only [coef] at hW'
    rw [hW', norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨hI, hB⟩ := hM x hx δ hδ hδ'
  have hcongr : Set.EqOn (fun y : ℝ => (y ^ (3 / 2 : ℝ) * ‖F δ (Real.log y)‖) ^ 2)
      (fun y : ℝ =>
      ‖∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1},
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℂ) * ((y : ℂ) ^ ((ρ : ℂ) + 1) *
            ((((1 + 2 * δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) - 2 * ((1 + δ : ℝ) : ℂ) ^ ((ρ : ℂ) + 1) + 1)
              / ((ρ : ℂ) * ((ρ : ℂ) + 1))))‖ ^ 2) (Set.uIcc x (4 * x)) := by
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    exact (key y (by linarith [hy.1])).symm
  refine ⟨hI.congr (hcongr.mono Set.uIoc_subset_uIcc), ?_⟩
  rw [← intervalIntegral.integral_congr hcongr]
  exact hB

end Erdos233

theorem OMA.solution : type_of% @Erdos233.erdos_233.variants.upper_bound :=
  OMA.R_Erdos233_erdos_233_variants_upper_bound_R1.main Erdos233.H1_proof Erdos233.H2_proof

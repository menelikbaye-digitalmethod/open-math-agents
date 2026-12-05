import OMAStatements.S_mo_334464
import Mathlib

namespace OMA.Proof_mo_334464

open scoped BigOperators Topology
open Filter OMA.S_mo_334464

/-!
## Disproof of mo-334464

We construct a completely multiplicative unimodular function `f : ℕ → ℂ` with `f p = exp (i * θ p)`
for primes `p`, where `0 ≤ θ p ≤ 1/2`, `∑_p θ p ^ 2 / p < ∞`, and `∑_p θ p / p = ∞`.
If `logAvg f N → L` as `N → ∞`, Abel summation yields `σ * D(1 + σ) → L` as `σ → 0⁺`,
where `D(1 + σ) = ∑' n, f n / n^(1 + σ)`. Comparing Euler products gives
`σ * D(1 + σ) = (σ * ζ(1 + σ)) * exp (G σ)` with `σ * ζ(1 + σ) → 1`, `(G σ).re ≥ -C` uniformly,
and `(G σ).im → +∞` continuously as `σ → 0⁺`. By the intermediate value theorem,
`exp (G σ)` oscillates between `Re ≥ exp (-C)` and `Re ≤ -exp (-C)` arbitrarily close to `0⁺`,
contradicting convergence to `L`.
-/

private noncomputable def primeHarmonic (n : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

private lemma primeHarmonic_zero : primeHarmonic 0 = 0 := by
  have h : (Finset.range 1).filter Nat.Prime = ∅ := by decide
  unfold primeHarmonic
  rw [h]
  simp

private lemma primeHarmonic_nonneg (n : ℕ) : 0 ≤ primeHarmonic n := by
  unfold primeHarmonic
  exact Finset.sum_nonneg fun p _ => by positivity

private lemma primeHarmonic_succ (n : ℕ) :
    primeHarmonic (n + 1) =
      primeHarmonic n + if (n + 1).Prime then (1 : ℝ) / ((n + 1 : ℕ) : ℝ) else 0 := by
  unfold primeHarmonic
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert]
    · ring
    · simp
  · ring

private lemma primeHarmonic_mono : Monotone primeHarmonic := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [primeHarmonic_succ]
  split_ifs
  · linarith [show (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) by positivity]
  · linarith

private lemma primeHarmonic_unbounded (M : ℝ) : ∃ N : ℕ, M ≤ primeHarmonic N := by
  by_contra hnot
  push Not at hnot
  have hsum : Summable (fun p : Nat.Primes => (1 : ℝ) / ((p : ℕ) : ℝ)) := by
    refine summable_of_sum_le (c := M) (fun p => by positivity) fun s => ?_
    let N := s.sup (fun p : Nat.Primes => (p : ℕ))
    have hsub : s.image (fun p : Nat.Primes => (p : ℕ)) ⊆
        (Finset.range (N + 1)).filter Nat.Prime := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, p.prop⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q : Nat.Primes => (q : ℕ)) hp)
    calc ∑ p ∈ s, (1 : ℝ) / ((p : ℕ) : ℝ)
        = ∑ x ∈ s.image (fun p : Nat.Primes => (p : ℕ)), (1 : ℝ) / (x : ℝ) := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact Subtype.ext hab
      _ ≤ ∑ x ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / (x : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = primeHarmonic N := rfl
      _ ≤ M := le_of_lt (hnot N)
  exact Nat.Primes.not_summable_one_div hsum

private noncomputable def theta (p : ℕ) : ℝ :=
  if p.Prime then (1 / 2 : ℝ) / (1 + primeHarmonic p) else 0

private lemma theta_nonneg (p : ℕ) : 0 ≤ theta p := by
  unfold theta
  split_ifs
  · have := primeHarmonic_nonneg p
    positivity
  · rfl

private lemma theta_le_half (p : ℕ) : theta p ≤ 1 / 2 := by
  unfold theta
  split_ifs
  · have hp : 1 ≤ 1 + primeHarmonic p := by linarith [primeHarmonic_nonneg p]
    exact div_le_self (by positivity) hp
  · norm_num

private lemma summable_theta_sq_div :
    Summable (fun p : Nat.Primes => theta (p : ℕ) ^ 2 / ((p : ℕ) : ℝ)) := by
  refine summable_of_sum_le (c := (1 / 4 : ℝ)) (fun p => by positivity) fun s => ?_
  let N := s.sup (fun p : Nat.Primes => (p : ℕ))
  have hsub : s.image (fun p : Nat.Primes => (p : ℕ)) ⊆
      (Finset.range (N + 1)).filter Nat.Prime := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, p.prop⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q : Nat.Primes => (q : ℕ)) hp)
  have hbound : ∀ k : ℕ,
      (if (k + 1).Prime then theta (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ) else 0) ≤
        (1 / 4 : ℝ) * (1 / (1 + primeHarmonic k) - 1 / (1 + primeHarmonic (k + 1))) := by
    intro k
    split_ifs with hp
    · have hx : 0 < 1 + primeHarmonic k := by linarith [primeHarmonic_nonneg k]
      have hy : 0 < 1 + primeHarmonic (k + 1) := by linarith [primeHarmonic_nonneg (k + 1)]
      have hstep : primeHarmonic (k + 1) = primeHarmonic k + 1 / ((k + 1 : ℕ) : ℝ) := by
        rw [primeHarmonic_succ, if_pos hp]
      have hxy : 1 + primeHarmonic k ≤ 1 + primeHarmonic (k + 1) := by
        linarith [show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity]
      have hdiff : 1 / (1 + primeHarmonic k) - 1 / (1 + primeHarmonic (k + 1)) =
          (1 / ((k + 1 : ℕ) : ℝ)) / ((1 + primeHarmonic k) * (1 + primeHarmonic (k + 1))) := by
        have h1 : 1 / (1 + primeHarmonic k) - 1 / (1 + primeHarmonic (k + 1)) =
            ((1 + primeHarmonic (k + 1)) - (1 + primeHarmonic k)) /
              ((1 + primeHarmonic k) * (1 + primeHarmonic (k + 1))) := by
          field_simp [ne_of_gt hx, ne_of_gt hy]
        rw [h1, hstep]
        ring
      rw [hdiff]
      unfold theta
      rw [if_pos hp]
      have hle : (1 + primeHarmonic k) * (1 + primeHarmonic (k + 1)) ≤
          (1 + primeHarmonic (k + 1)) ^ 2 := by
        nlinarith
      have hpos_num : 0 ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      have hdiv : (1 / ((k + 1 : ℕ) : ℝ)) / (1 + primeHarmonic (k + 1)) ^ 2 ≤
          (1 / ((k + 1 : ℕ) : ℝ)) / ((1 + primeHarmonic k) * (1 + primeHarmonic (k + 1))) :=
        div_le_div_of_nonneg_left hpos_num (by positivity) hle
      have heq : ((1 / 2 : ℝ) / (1 + primeHarmonic (k + 1))) ^ 2 / ((k + 1 : ℕ) : ℝ) =
          (1 / 4 : ℝ) * ((1 / ((k + 1 : ℕ) : ℝ)) / (1 + primeHarmonic (k + 1)) ^ 2) := by
        have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hyne : 1 + primeHarmonic (k + 1) ≠ 0 := ne_of_gt hy
        field_simp [hkpos, hyne]
        ring
      rw [heq]
      linarith
    · rw [primeHarmonic_succ, if_neg hp, add_zero, sub_self, mul_zero]
  have htel : ∑ k ∈ Finset.range N,
      (1 / (1 + primeHarmonic k) - 1 / (1 + primeHarmonic (k + 1))) =
      1 / (1 + primeHarmonic 0) - 1 / (1 + primeHarmonic N) := by
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hfilt : ∑ x ∈ (Finset.range (N + 1)).filter Nat.Prime, theta x ^ 2 / (x : ℝ) =
      ∑ k ∈ Finset.range N,
        (if (k + 1).Prime then theta (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ) else 0) := by
    rw [Finset.sum_filter, Finset.sum_range_succ']
    simp [Nat.not_prime_zero]
  calc ∑ p ∈ s, theta (p : ℕ) ^ 2 / ((p : ℕ) : ℝ)
      = ∑ x ∈ s.image (fun p : Nat.Primes => (p : ℕ)), theta x ^ 2 / (x : ℝ) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact Subtype.ext hab
    _ ≤ ∑ x ∈ (Finset.range (N + 1)).filter Nat.Prime, theta x ^ 2 / (x : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ∑ k ∈ Finset.range N,
        (if (k + 1).Prime then theta (k + 1) ^ 2 / ((k + 1 : ℕ) : ℝ) else 0) := hfilt
    _ ≤ ∑ k ∈ Finset.range N,
        (1 / 4 : ℝ) * (1 / (1 + primeHarmonic k) - 1 / (1 + primeHarmonic (k + 1))) :=
        Finset.sum_le_sum fun k _ => hbound k
    _ = (1 / 4 : ℝ) * (1 / (1 + primeHarmonic 0) - 1 / (1 + primeHarmonic N)) := by
        rw [← Finset.mul_sum, htel]
    _ ≤ 1 / 4 := by
        rw [primeHarmonic_zero]
        have hpos : 0 ≤ 1 / (1 + primeHarmonic N) := by
          have := primeHarmonic_nonneg N
          positivity
        linarith

private lemma theta_div_unbounded (M : ℝ) :
    ∃ F : Finset Nat.Primes, M ≤ ∑ p ∈ F, theta (p : ℕ) / ((p : ℕ) : ℝ) := by
  obtain ⟨N, hN⟩ := primeHarmonic_unbounded (Real.exp (4 * max M 0))
  have hstep : ∀ k : ℕ,
      (1 / 4 : ℝ) * (Real.log (1 + primeHarmonic (k + 1)) - Real.log (1 + primeHarmonic k)) ≤
        if (k + 1).Prime then theta (k + 1) / ((k + 1 : ℕ) : ℝ) else 0 := by
    intro k
    split_ifs with hp
    · have hx : 1 ≤ 1 + primeHarmonic k := by linarith [primeHarmonic_nonneg k]
      have hy : 0 < 1 + primeHarmonic (k + 1) := by linarith [primeHarmonic_nonneg (k + 1)]
      have hsucc : primeHarmonic (k + 1) = primeHarmonic k + 1 / ((k + 1 : ℕ) : ℝ) := by
        rw [primeHarmonic_succ, if_pos hp]
      have hk2 : (2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hp.two_le
      have hinv_le : 1 / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hy_le : 1 + primeHarmonic (k + 1) ≤ 2 * (1 + primeHarmonic k) := by
        linarith
      have hlog : Real.log (1 + primeHarmonic (k + 1)) - Real.log (1 + primeHarmonic k) ≤
          (1 / ((k + 1 : ℕ) : ℝ)) / (1 + primeHarmonic k) := by
        rw [← Real.log_div (ne_of_gt hy) (by positivity)]
        have h := Real.log_le_sub_one_of_pos (div_pos hy (by positivity : 0 < 1 + primeHarmonic k))
        have hsub : (1 + primeHarmonic (k + 1)) / (1 + primeHarmonic k) - 1 =
            (1 / ((k + 1 : ℕ) : ℝ)) / (1 + primeHarmonic k) := by
          rw [hsucc]
          have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hxne : 1 + primeHarmonic k ≠ 0 := by linarith
          field_simp [hkpos, hxne]
          ring
        linarith
      have hdiv : (1 / ((k + 1 : ℕ) : ℝ)) / (2 * (1 + primeHarmonic k)) ≤
          (1 / ((k + 1 : ℕ) : ℝ)) / (1 + primeHarmonic (k + 1)) :=
        div_le_div_of_nonneg_left (by positivity) hy hy_le
      unfold theta
      rw [if_pos hp]
      have hrhs : (1 / 2 : ℝ) / (1 + primeHarmonic (k + 1)) / ((k + 1 : ℕ) : ℝ) =
          (1 / 2 : ℝ) * ((1 / ((k + 1 : ℕ) : ℝ)) / (1 + primeHarmonic (k + 1))) := by ring
      rw [hrhs]
      have hlhs : (1 / 4 : ℝ) * ((1 / ((k + 1 : ℕ) : ℝ)) / (1 + primeHarmonic k)) =
          (1 / 2 : ℝ) * ((1 / ((k + 1 : ℕ) : ℝ)) / (2 * (1 + primeHarmonic k))) := by
        have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hxne : 1 + primeHarmonic k ≠ 0 := by linarith
        field_simp [hkpos, hxne]
        ring
      linarith
    · rw [primeHarmonic_succ, if_neg hp, add_zero, sub_self, mul_zero]
  have htel : ∀ K : ℕ, ∑ k ∈ Finset.range K,
      (Real.log (1 + primeHarmonic (k + 1)) - Real.log (1 + primeHarmonic k)) =
      Real.log (1 + primeHarmonic K) - Real.log (1 + primeHarmonic 0) := by
    intro K
    induction K with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  let Pset : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
  let F : Finset Nat.Primes :=
    Pset.attach.image fun x => (⟨x.1, (Finset.mem_filter.mp x.2).2⟩ : Nat.Primes)
  refine ⟨F, ?_⟩
  have hsumF : ∑ p ∈ F, theta (p : ℕ) / ((p : ℕ) : ℝ) =
      ∑ x ∈ Pset, theta x / (x : ℝ) := by
    refine Finset.sum_bij (fun p _ => (p : ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨x, _, rfl⟩
      exact x.2
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro x hx
      refine ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, ?_, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
    · intro _ _; rfl
  rw [hsumF]
  have hfilt : ∑ x ∈ Pset, theta x / (x : ℝ) =
      ∑ k ∈ Finset.range N,
        (if (k + 1).Prime then theta (k + 1) / ((k + 1 : ℕ) : ℝ) else 0) := by
    dsimp [Pset]
    rw [Finset.sum_filter, Finset.sum_range_succ']
    simp [Nat.not_prime_zero]
  rw [hfilt]
  have hge : (1 / 4 : ℝ) * Real.log (1 + primeHarmonic N) ≤
      ∑ k ∈ Finset.range N,
        (if (k + 1).Prime then theta (k + 1) / ((k + 1 : ℕ) : ℝ) else 0) := by
    calc (1 / 4 : ℝ) * Real.log (1 + primeHarmonic N)
        = (1 / 4 : ℝ) * (Real.log (1 + primeHarmonic N) - Real.log (1 + primeHarmonic 0)) := by
          rw [primeHarmonic_zero, add_zero, Real.log_one, sub_zero]
      _ = ∑ k ∈ Finset.range N,
          (1 / 4 : ℝ) * (Real.log (1 + primeHarmonic (k + 1)) - Real.log (1 + primeHarmonic k)) := by
          rw [← Finset.mul_sum, htel N]
      _ ≤ ∑ k ∈ Finset.range N,
          (if (k + 1).Prime then theta (k + 1) / ((k + 1 : ℕ) : ℝ) else 0) :=
          Finset.sum_le_sum fun k _ => hstep k
  have hlogN : 4 * max M 0 ≤ Real.log (1 + primeHarmonic N) := by
    calc 4 * max M 0 = Real.log (Real.exp (4 * max M 0)) := (Real.log_exp _).symm
      _ ≤ Real.log (1 + primeHarmonic N) :=
        Real.log_le_log (Real.exp_pos _) (by linarith)
  have hM : M ≤ max M 0 := le_max_left M 0
  linarith

/-! ### Step 2: The completely multiplicative unimodular function `f` -/

private noncomputable def phase (n : ℕ) : ℝ :=
  n.factorization.sum fun p e => (e : ℝ) * theta p

private lemma phase_one : phase 1 = 0 := by
  simp [phase]

private lemma phase_prime {p : ℕ} (hp : p.Prime) : phase p = theta p := by
  unfold phase
  rw [hp.factorization, Finsupp.sum_single_index (by simp)]
  simp

private lemma phase_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    phase (m * n) = phase m + phase n := by
  unfold phase
  rw [Nat.factorization_mul hm hn, Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; push_cast; ring

private noncomputable def f (n : ℕ) : ℂ :=
  if n = 0 then 0 else Complex.exp ((phase n : ℂ) * Complex.I)

private lemma f_zero : f 0 = 0 := by simp [f]

private lemma f_one : f 1 = 1 := by simp [f, phase_one]

private lemma f_prime {p : ℕ} (hp : p.Prime) :
    f p = Complex.exp ((theta p : ℂ) * Complex.I) := by
  simp [f, hp.ne_zero, phase_prime hp]

private lemma f_mul_all (m n : ℕ) : f (m * n) = f m * f n := by
  by_cases hm : m = 0
  · subst hm; simp [f]
  · by_cases hn : n = 0
    · subst hn; simp [f]
    · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
      simp only [f, hm, hn, hmn, ↓reduceIte]
      rw [phase_mul hm hn]
      push_cast
      rw [add_mul, Complex.exp_add]

private lemma f_norm {n : ℕ} (hn : 1 ≤ n) : ‖f n‖ = 1 := by
  have hn0 : n ≠ 0 := by omega
  simp only [f, hn0, ↓reduceIte]
  exact Complex.norm_exp_ofReal_mul_I (phase n)

private lemma f_norm_le_one (n : ℕ) : ‖f n‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp [f]
  · rw [f_norm (Nat.pos_of_ne_zero hn)]

private noncomputable def fHom : ℕ →*₀ ℂ where
  toFun := f
  map_zero' := f_zero
  map_one' := f_one
  map_mul' := f_mul_all

/-! ### Step 3: Elementary MVT and Dirichlet series / Abel summation bounds -/

private lemma rpow_neg_sub_bounds {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    σ * ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ)) ≤
      (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ∧
    (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤
      σ * (n : ℝ) ^ (-(1 + σ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlt : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcont : ContinuousOn (fun x : ℝ => x ^ (-σ)) (Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ)) :=
    fun x hx => (Real.continuousAt_rpow_const x (-σ) (Or.inl (ne_of_gt (lt_of_lt_of_le hn_pos hx.1)))).continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => t ^ (-σ)) ((-σ) * x ^ (-σ - 1)) x :=
    fun x hx => Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_trans hn_pos hx.1)))
  obtain ⟨c, hc, hEq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-σ))
    (fun x => (-σ) * x ^ (-σ - 1)) hlt hcont hdiff
  have hdenom : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
  rw [hdenom, div_one] at hEq
  have hdiff_eq : (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) = σ * c ^ (-(1 + σ)) := by
    have hexp : -σ - 1 = -(1 + σ) := by ring
    rw [hexp] at hEq
    linarith
  rw [hdiff_eq]
  have hc_pos : 0 < c := lt_trans hn_pos hc.1
  have hneg : -(1 + σ) ≤ 0 := by linarith
  constructor
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hc_pos (le_of_lt hc.2) hneg) (le_of_lt hσ)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hn_pos (le_of_lt hc.1) hneg) (le_of_lt hσ)

private lemma log_step_bounds {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) ∧
    Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  constructor
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hnm1_pos hn_pos)
    rw [Real.log_div (ne_of_gt hnm1_pos) (ne_of_gt hn_pos)] at h1
    have h2 : ((n - 1 : ℕ) : ℝ) / (n : ℝ) - 1 = -(1 / (n : ℝ)) := by
      rw [hcast]; field_simp [ne_of_gt hn_pos]; ring
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos hnm1_pos)
    rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt hnm1_pos)] at h1
    have h2 : (n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 = 1 / ((n - 1 : ℕ) : ℝ) := by
      have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hnm1_pos
      field_simp [hne]; rw [hcast]; ring
    linarith

private lemma harmonic_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep := (log_step_bounds (n := m + 1) (by omega)).1
      simp only [Nat.add_sub_cancel] at hstep
      linarith [ih hm1]

private noncomputable def S (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, f n / (n : ℂ)

private lemma S_zero : S 0 = 0 := by simp [S]

private lemma S_succ (n : ℕ) : S (n + 1) = S n + f (n + 1) / ((n + 1 : ℕ) : ℂ) := by
  unfold S
  have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm]

private lemma norm_S_le (N : ℕ) (hN : 1 ≤ N) : ‖S N‖ ≤ 1 + Real.log (N : ℝ) := by
  calc ‖S N‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖f n / (n : ℂ)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [norm_div, f_norm hn1, Complex.norm_natCast]
    _ ≤ 1 + Real.log (N : ℝ) := harmonic_le_one_add_log N hN

private lemma log_le_rpow_half {n : ℕ} (hn : 1 ≤ n) {σ : ℝ} (hσ : 0 < σ) :
    Real.log (n : ℝ) ≤ (2 / σ) * (n : ℝ) ^ (σ / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (σ / 2))
  rw [Real.log_rpow hn_pos] at h1
  have h2 : (σ / 2) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (σ / 2) := by linarith
  have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / σ by positivity)
  have hcancel : (2 / σ) * ((σ / 2) * Real.log (n : ℝ)) = Real.log (n : ℝ) := by
    field_simp
  linarith

private noncomputable def zetaR (σ : ℝ) : ℝ :=
  ∑' n : ℕ, ((n : ℝ) ^ (1 + σ))⁻¹

private lemma summable_nat_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => ((n : ℝ) ^ s)⁻¹) :=
  Real.summable_nat_rpow_inv.mpr hs

private lemma zetaR_bounds {σ : ℝ} (hσ : 0 < σ) :
    1 ≤ σ * zetaR σ ∧ σ * zetaR σ ≤ 1 + σ := by
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + σ))⁻¹) :=
    summable_nat_rpow_neg (by linarith)
  have hzero : ((0 : ℕ) : ℝ) ^ (1 + σ) = 0 := by
    rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
  have hpart : ∀ N : ℕ, 1 ≤ N →
      1 - (N : ℝ) ^ (-σ) ≤ σ * ∑ n ∈ Finset.Icc 1 (N - 1), ((n : ℝ) ^ (1 + σ))⁻¹ ∧
      σ * ∑ n ∈ Finset.Icc 1 (N - 1), (((n + 1 : ℕ) : ℝ) ^ (1 + σ))⁻¹ ≤ 1 - (N : ℝ) ^ (-σ) := by
    intro N hN
    have htel : ∑ n ∈ Finset.Icc 1 (N - 1), ((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)) =
        1 - (N : ℝ) ^ (-σ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
      simp only [Nat.add_sub_cancel]
      induction m with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
    rw [← htel]
    constructor
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [← Real.rpow_neg (Nat.cast_nonneg n)]
      exact (rpow_neg_sub_bounds hn1 hσ).2
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [← Real.rpow_neg (Nat.cast_nonneg (n + 1))]
      exact (rpow_neg_sub_bounds hn1 hσ).1
  have hten_zero : Tendsto (fun N : ℕ => (N : ℝ) ^ (-σ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hσ).comp tendsto_natCast_atTop_atTop
  constructor
  · have hle_all : ∀ N : ℕ, 1 ≤ N → 1 - (N : ℝ) ^ (-σ) ≤ σ * zetaR σ := by
      intro N hN
      have h1 := (hpart N hN).1
      have h2 : ∑ n ∈ Finset.Icc 1 (N - 1), ((n : ℝ) ^ (1 + σ))⁻¹ ≤ zetaR σ :=
        hs.sum_le_tsum _ (fun k _ => by positivity)
      nlinarith
    have hten : Tendsto (fun N : ℕ => 1 - (N : ℝ) ^ (-σ)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hten_zero
    rw [sub_zero] at hten
    exact le_of_tendsto hten (eventually_atTop.mpr ⟨1, hle_all⟩)
  · have hsum_shift : ∀ m : ℕ,
        ∑ n ∈ Finset.range (m + 2), ((n : ℝ) ^ (1 + σ))⁻¹ =
        1 + ∑ n ∈ Finset.Icc 1 m, (((n + 1 : ℕ) : ℝ) ^ (1 + σ))⁻¹ := by
      intro m
      induction m with
      | zero => simp [Finset.sum_range_succ, Real.zero_rpow (by linarith : (1 + σ : ℝ) ≠ 0)]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        ring
    have hle_all : ∀ N : ℕ, 1 ≤ N →
        σ * ∑ n ∈ Finset.range (N + 1), ((n : ℝ) ^ (1 + σ))⁻¹ ≤ 1 + σ := by
      intro N hN
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
      have hsh := hsum_shift m
      rw [show m + 1 + 1 = m + 2 by omega, hsh, mul_add, mul_one]
      have h1 := (hpart (m + 1) (by omega)).2
      simp only [Nat.add_sub_cancel] at h1
      have hpos : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (-σ) := by positivity
      linarith
    have hten : Tendsto (fun N : ℕ => σ * ∑ n ∈ Finset.range (N + 1), ((n : ℝ) ^ (1 + σ))⁻¹)
        atTop (nhds (σ * zetaR σ)) := by
      have h1 := hs.hasSum.tendsto_sum_nat
      have h2 := h1.comp (tendsto_add_atTop_nat 1)
      exact h2.const_mul σ
    exact le_of_tendsto hten (eventually_atTop.mpr ⟨1, hle_all⟩)

private lemma tendsto_mul_zetaR :
    Tendsto (fun σ : ℝ => σ * zetaR σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun σ : ℝ => 1 + σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + 0)))) ?_ ?_
  · exact eventually_nhdsWithin_of_forall fun σ hσ => (zetaR_bounds hσ).1
  · exact eventually_nhdsWithin_of_forall fun σ hσ => (zetaR_bounds hσ).2

private noncomputable def D (σ : ℝ) : ℂ :=
  ∑' n : ℕ, f n * ((((n : ℝ) ^ (1 + σ))⁻¹ : ℝ) : ℂ)

private lemma summable_D_norm {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ => ‖f n * ((((n : ℝ) ^ (1 + σ))⁻¹ : ℝ) : ℂ)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_nat_rpow_neg (by linarith : 1 < 1 + σ))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc ‖f n‖ * ((n : ℝ) ^ (1 + σ))⁻¹ ≤ 1 * ((n : ℝ) ^ (1 + σ))⁻¹ :=
        mul_le_mul_of_nonneg_right (f_norm_le_one n) (by positivity)
    _ = ((n : ℝ) ^ (1 + σ))⁻¹ := one_mul _

private lemma tendsto_log_mul_rpow_neg {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun N : ℕ => Real.log (N : ℝ) * (N : ℝ) ^ (-σ)) atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun N : ℕ => (2 / σ) * (N : ℝ) ^ (-(σ / 2))) ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    rw [Real.norm_of_nonneg (mul_nonneg (Real.log_natCast_nonneg N) (by positivity))]
    have h1 := log_le_rpow_half hN hσ
    have hpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    calc Real.log (N : ℝ) * (N : ℝ) ^ (-σ)
        ≤ ((2 / σ) * (N : ℝ) ^ (σ / 2)) * (N : ℝ) ^ (-σ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 / σ) * ((N : ℝ) ^ (σ / 2) * (N : ℝ) ^ (-σ)) := by ring
      _ = (2 / σ) * (N : ℝ) ^ (σ / 2 + (-σ)) := by rw [← Real.rpow_add hpos]
      _ = (2 / σ) * (N : ℝ) ^ (-(σ / 2)) := by ring_nf
  · simpa using ((tendsto_rpow_neg_atTop (by positivity : 0 < σ / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul (2 / σ)

private noncomputable def delta (σ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ)

private lemma delta_nonneg {σ : ℝ} (hσ : 0 < σ) (n : ℕ) : 0 ≤ delta σ n := by
  unfold delta
  split_ifs with h
  · rfl
  · have h1 := (rpow_neg_sub_bounds (Nat.pos_of_ne_zero h) hσ).1
    have h2 : 0 ≤ σ * ((n + 1 : ℕ) : ℝ) ^ (-(1 + σ)) := by positivity
    linarith

private lemma delta_le {σ : ℝ} (hσ : 0 < σ) {n : ℕ} (hn : 1 ≤ n) :
    delta σ n ≤ σ * ((n : ℝ) ^ (1 + σ))⁻¹ := by
  unfold delta
  rw [if_neg (by omega), ← Real.rpow_neg (Nat.cast_nonneg n)]
  exact (rpow_neg_sub_bounds hn hσ).2

private lemma summable_log_delta {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ => Real.log (n : ℝ) * delta σ n) := by
  have hdom : Summable (fun n : ℕ => (2 : ℝ) * ((n : ℝ) ^ (1 + σ / 2))⁻¹) :=
    (summable_nat_rpow_neg (by linarith : 1 < 1 + σ / 2)).mul_left 2
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (Real.log_natCast_nonneg n) (delta_nonneg hσ n)) (fun n => ?_) hdom
  by_cases hn : n = 0
  · subst hn; simp [delta]; positivity
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    calc Real.log (n : ℝ) * delta σ n
        ≤ ((2 / σ) * (n : ℝ) ^ (σ / 2)) * (σ * ((n : ℝ) ^ (1 + σ))⁻¹) :=
          mul_le_mul (log_le_rpow_half hn1 hσ) (delta_le hσ hn1) (delta_nonneg hσ n) (by positivity)
      _ = 2 * ((n : ℝ) ^ (σ / 2) * (n : ℝ) ^ (-(1 + σ))) := by
          rw [Real.rpow_neg (le_of_lt hn_pos)]; field_simp
      _ = 2 * (n : ℝ) ^ (σ / 2 + (-(1 + σ))) := by rw [← Real.rpow_add hn_pos]
      _ = 2 * ((n : ℝ) ^ (1 + σ / 2))⁻¹ := by
          rw [← Real.rpow_neg (le_of_lt hn_pos)]; congr 2; ring

private lemma summable_S_delta {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun n : ℕ => S n * (delta σ n : ℂ)) := by
  refine Summable.of_norm_bounded (g := fun n => (1 + Real.log (n : ℝ)) * delta σ n) ?_ ?_
  · have h1 : Summable (fun n : ℕ => delta σ n) := by
      refine Summable.of_nonneg_of_le (delta_nonneg hσ) (fun n => ?_)
        ((summable_nat_rpow_neg (by linarith : 1 < 1 + σ)).mul_left σ)
      by_cases hn : n = 0
      · subst hn; simp [delta]; positivity
      · exact delta_le hσ (Nat.pos_of_ne_zero hn)
    simpa [add_mul] using h1.add (summable_log_delta hσ)
  · intro n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (delta_nonneg hσ n)]
    by_cases hn : n = 0
    · subst hn; simp [S_zero, delta]
    · exact mul_le_mul_of_nonneg_right (norm_S_le n (Nat.pos_of_ne_zero hn)) (delta_nonneg hσ n)

private lemma D_eq_tsum_S_delta {σ : ℝ} (hσ : 0 < σ) :
    D σ = ∑' n : ℕ, S n * (delta σ n : ℂ) := by
  have hD_sum : Summable (fun n : ℕ => f n * ((((n : ℝ) ^ (1 + σ))⁻¹ : ℝ) : ℂ)) :=
    (summable_D_norm hσ).of_norm
  have hS_sum : Summable (fun n : ℕ => S n * (delta σ n : ℂ)) := summable_S_delta hσ
  have hsbp_m : ∀ m : ℕ,
      ∑ n ∈ Finset.range (m + 2), f n * ((((n : ℝ) ^ (1 + σ))⁻¹ : ℝ) : ℂ) =
      S (m + 1) * ((((m + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) +
        ∑ n ∈ Finset.range (m + 1), S n * (delta σ n : ℂ) := by
    intro m
    induction m with
    | zero =>
      simp [Finset.sum_range_succ, S, f, delta, phase_one]
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega, show k + 1 + 1 = k + 2 by omega]
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := k + 1)]
      have hterm : f (k + 2) * (((((k + 2 : ℕ) : ℝ) ^ (1 + σ))⁻¹ : ℝ) : ℂ) =
          (S (k + 2) - S (k + 1)) * ((((k + 2 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ) := by
        rw [S_succ, add_sub_cancel_left]
        have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hrpow : (((k + 2 : ℕ) : ℝ) ^ (1 + σ))⁻¹ =
            (((k + 2 : ℕ) : ℝ))⁻¹ * ((k + 2 : ℕ) : ℝ) ^ (-σ) := by
          rw [← Real.rpow_neg (le_of_lt hpos), ← Real.rpow_neg_one, ← Real.rpow_add hpos]
          congr 1; ring
        rw [div_eq_mul_inv, mul_assoc]
        congr 1
        rw [hrpow, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast]
      have hdel : delta σ (k + 1) =
          ((k + 1 : ℕ) : ℝ) ^ (-σ) - ((k + 2 : ℕ) : ℝ) ^ (-σ) := by
        unfold delta; rw [if_neg (by omega)]
      rw [hterm, hdel, Complex.ofReal_sub]
      ring
  have hsbp : ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ Finset.range (N + 1), f n * ((((n : ℝ) ^ (1 + σ))⁻¹ : ℝ) : ℂ) =
      S N * (((N : ℝ) ^ (-σ) : ℝ) : ℂ) + ∑ n ∈ Finset.range N, S n * (delta σ n : ℂ) := by
    intro N hN
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    exact hsbp_m m
  have hten1 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), f n * ((((n : ℝ) ^ (1 + σ))⁻¹ : ℝ) : ℂ))
      atTop (nhds (D σ)) :=
    hD_sum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hten_rem : Tendsto (fun N : ℕ => S N * (((N : ℝ) ^ (-σ) : ℝ) : ℂ)) atTop (nhds 0) := by
    refine squeeze_zero_norm' (a := fun N : ℕ => (1 + Real.log (N : ℝ)) * (N : ℝ) ^ (-σ)) ?_ ?_
    · refine eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (norm_S_le N hN) (by positivity)
    · have h1 := (tendsto_rpow_neg_atTop hσ).comp tendsto_natCast_atTop_atTop
      have h2 := tendsto_log_mul_rpow_neg hσ
      simpa [add_mul] using h1.add h2
  have hten2 : Tendsto
      (fun N : ℕ => S N * (((N : ℝ) ^ (-σ) : ℝ) : ℂ) + ∑ n ∈ Finset.range N, S n * (delta σ n : ℂ))
      atTop (nhds (0 + ∑' n : ℕ, S n * (delta σ n : ℂ))) :=
    hten_rem.add hS_sum.hasSum.tendsto_sum_nat
  rw [zero_add] at hten2
  have hten1' : Tendsto
      (fun N : ℕ => S N * (((N : ℝ) ^ (-σ) : ℝ) : ℂ) + ∑ n ∈ Finset.range N, S n * (delta σ n : ℂ))
      atTop (nhds (D σ)) :=
    hten1.congr' (eventually_atTop.mpr ⟨1, hsbp⟩)
  exact tendsto_nhds_unique hten1' hten2

private noncomputable def T (σ : ℝ) : ℝ :=
  ∑' n : ℕ, Real.log (n : ℝ) * delta σ n

private lemma T_bounds {σ : ℝ} (hσ : 0 < σ) :
    1 - σ ≤ σ * T σ ∧ σ * T σ ≤ 1 + σ := by
  have hs_log := summable_log_delta hσ
  have hs_z := summable_nat_rpow_neg (by linarith : 1 < 1 + σ)
  have hzero : ((0 : ℕ) : ℝ) ^ (1 + σ) = 0 := by
    rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
  have hsbp : ∀ N : ℕ, 2 ≤ N →
      ∑ n ∈ Finset.range N, Real.log (n : ℝ) * delta σ n =
      -(Real.log (N : ℝ) * (N : ℝ) ^ (-σ)) +
        ∑ n ∈ Finset.Icc 2 N, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * (n : ℝ) ^ (-σ) := by
    intro N hN
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    induction m with
    | zero =>
      simp [Finset.sum_range_succ, delta]
    | succ k ih =>
      have hk2 : 2 ≤ k + 2 := by omega
      rw [Finset.sum_range_succ, ih hk2]
      have hsplit : Finset.Icc 2 (k + 2 + 1) = insert (k + 2 + 1) (Finset.Icc 2 (k + 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hdel : delta σ (k + 2) =
          ((k + 2 : ℕ) : ℝ) ^ (-σ) - ((k + 2 + 1 : ℕ) : ℝ) ^ (-σ) := by
        unfold delta; rw [if_neg (by omega)]
      simp only [Nat.add_sub_cancel, hdel]
      ring
  have hlo : ∀ N : ℕ, 2 ≤ N →
      ∑ n ∈ Finset.Icc 2 N, ((n : ℝ) ^ (1 + σ))⁻¹ ≤
        ∑ n ∈ Finset.Icc 2 N, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * (n : ℝ) ^ (-σ) := by
    intro N _
    refine Finset.sum_le_sum fun n hn => ?_
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hpos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 := (log_step_bounds hn2).1
    have hrpow : ((n : ℝ) ^ (1 + σ))⁻¹ = (1 / (n : ℝ)) * (n : ℝ) ^ (-σ) := by
      rw [one_div, ← Real.rpow_neg (le_of_lt hpos), ← Real.rpow_neg_one, ← Real.rpow_add hpos]
      congr 1; ring
    rw [hrpow]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hhi : ∀ N : ℕ, 2 ≤ N →
      ∑ n ∈ Finset.Icc 2 N, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * (n : ℝ) ^ (-σ) ≤
        ∑ n ∈ Finset.Icc 1 (N - 1), ((n : ℝ) ^ (1 + σ))⁻¹ := by
    intro N hN
    have hbij : ∑ n ∈ Finset.Icc 2 N,
        (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) * (n : ℝ) ^ (-σ) =
        ∑ m ∈ Finset.Icc 1 (N - 1),
          (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (-σ) := by
      refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro m hm; refine ⟨m + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro n hn
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hEq : n - 1 + 1 = n := by omega
        rw [hEq]
    rw [hbij]
    refine Finset.sum_le_sum fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have h1 := (log_step_bounds (n := m + 1) (by omega)).2
    simp only [Nat.add_sub_cancel] at h1
    have h2 : ((m + 1 : ℕ) : ℝ) ^ (-σ) ≤ (m : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos hm_pos (by push_cast; linarith) (by linarith)
    have h3 : (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ)) * ((m + 1 : ℕ) : ℝ) ^ (-σ) ≤
        (1 / (m : ℝ)) * (m : ℝ) ^ (-σ) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hrpow : (1 / (m : ℝ)) * (m : ℝ) ^ (-σ) = ((m : ℝ) ^ (1 + σ))⁻¹ := by
      rw [one_div, ← Real.rpow_neg (le_of_lt hm_pos), ← Real.rpow_neg_one, ← Real.rpow_add hm_pos]
      congr 1; ring
    linarith
  have hsum_z2 : ∀ N : ℕ, 2 ≤ N →
      ∑ n ∈ Finset.Icc 2 N, ((n : ℝ) ^ (1 + σ))⁻¹ =
        (∑ n ∈ Finset.range (N + 1), ((n : ℝ) ^ (1 + σ))⁻¹) - 1 := by
    intro N hN
    have h1 : Finset.range (N + 1) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hzero, inv_zero]
    simp
  have hten_neg : Tendsto (fun N : ℕ => -(Real.log (N : ℝ) * (N : ℝ) ^ (-σ))) atTop (nhds 0) := by
    simpa using (tendsto_log_mul_rpow_neg hσ).neg
  have hten_lo : Tendsto (fun N : ℕ =>
      -(Real.log (N : ℝ) * (N : ℝ) ^ (-σ)) +
        ((∑ n ∈ Finset.range (N + 1), ((n : ℝ) ^ (1 + σ))⁻¹) - 1))
      atTop (nhds (0 + (zetaR σ - 1))) :=
    hten_neg.add ((hs_z.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds)
  rw [zero_add] at hten_lo
  have hT_ge : zetaR σ - 1 ≤ T σ := by
    refine le_of_tendsto_of_tendsto hten_lo hs_log.hasSum.tendsto_sum_nat ?_
    refine eventually_atTop.mpr ⟨2, fun N hN => ?_⟩
    dsimp only
    rw [hsbp N hN, ← hsum_z2 N hN]
    linarith [hlo N hN]
  have hT_le : T σ ≤ zetaR σ := by
    have hten_hi : Tendsto (fun N : ℕ =>
        -(Real.log (N : ℝ) * (N : ℝ) ^ (-σ)) + zetaR σ)
        atTop (nhds (0 + zetaR σ)) :=
      hten_neg.add tendsto_const_nhds
    rw [zero_add] at hten_hi
    refine le_of_tendsto_of_tendsto hs_log.hasSum.tendsto_sum_nat hten_hi ?_
    refine eventually_atTop.mpr ⟨2, fun N hN => ?_⟩
    dsimp only
    rw [hsbp N hN]
    have h1 := hhi N hN
    have h2 : ∑ n ∈ Finset.Icc 1 (N - 1), ((n : ℝ) ^ (1 + σ))⁻¹ ≤ zetaR σ :=
      hs_z.sum_le_tsum _ (fun _ _ => by positivity)
    linarith
  have hz := zetaR_bounds hσ
  constructor <;> nlinarith

private lemma tendsto_mul_T :
    Tendsto (fun σ : ℝ => σ * T σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun σ : ℝ => 1 - σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - 0))))
    (by simpa using (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds) :
      Tendsto (fun σ : ℝ => 1 + σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 + 0)))) ?_ ?_
  · exact eventually_nhdsWithin_of_forall fun σ hσ => (T_bounds hσ).1
  · exact eventually_nhdsWithin_of_forall fun σ hσ => (T_bounds hσ).2

private lemma abel_summation {L : ℂ} (hL : Tendsto (logAvg f) atTop (nhds L)) :
    Tendsto (fun σ : ℝ => (σ : ℂ) * D σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hL (ε / 4) (by positivity)
  let N₀ := max N₁ 2
  have htail_pt : ∀ n : ℕ, N₀ ≤ n →
      ‖S n - L * (Real.log (n : ℝ) : ℂ)‖ ≤ (ε / 4) * Real.log (n : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hSn : S n = (Real.log (n : ℝ) : ℂ) * logAvg f n := by
      unfold logAvg S
      have hne : (Real.log (n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hlog_pos)
      field_simp [hne]
    have hdiff : S n - L * (Real.log (n : ℝ) : ℂ) =
        (Real.log (n : ℝ) : ℂ) * (logAvg f n - L) := by
      rw [hSn]; ring
    rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hlog_pos)]
    have hlt : ‖logAvg f n - L‖ < ε / 4 := by
      simpa [dist_eq_norm] using hN₁ n (le_trans (le_max_left _ _) hn)
    nlinarith
  let C0 : ℝ := ∑ n ∈ Finset.range N₀, ‖S n - L * (Real.log (n : ℝ) : ℂ)‖
  have hC0_nonneg : 0 ≤ C0 := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let δ : ℝ := min (1 / 2) (min (ε / (4 * (C0 + 1))) (ε / (4 * (‖L‖ + 1))))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun σ hσ_mem hσ_dist => ?_⟩
  have hσ : 0 < σ := hσ_mem
  have hσ_lt : σ < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hσ] at hσ_dist
    exact hσ_dist
  have hσ_half : σ < 1 / 2 := lt_of_lt_of_le hσ_lt (min_le_left _ _)
  have hσ_C0 : σ * C0 < ε / 4 := by
    have h1 : σ < ε / (4 * (C0 + 1)) :=
      lt_of_lt_of_le hσ_lt (le_trans (min_le_right _ _) (min_le_left _ _))
    have h2 : σ * (C0 + 1) < ε / 4 := by
      have := (lt_div_iff₀ (by positivity : 0 < 4 * (C0 + 1))).mp h1
      linarith
    nlinarith
  have hσ_L : σ * ‖L‖ < ε / 4 := by
    have h1 : σ < ε / (4 * (‖L‖ + 1)) :=
      lt_of_lt_of_le hσ_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    have h2 : σ * (‖L‖ + 1) < ε / 4 := by
      have := (lt_div_iff₀ (by positivity : 0 < 4 * (‖L‖ + 1))).mp h1
      linarith
    nlinarith
  rw [dist_eq_norm]
  have hsplit : (σ : ℂ) * D σ - L =
      (σ : ℂ) * (D σ - L * (T σ : ℂ)) + L * (((σ * T σ - 1 : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hsplit]
  have h1_sum : D σ - L * (T σ : ℂ) =
      ∑' n : ℕ, (S n - L * (Real.log (n : ℝ) : ℂ)) * (delta σ n : ℂ) := by
    rw [D_eq_tsum_S_delta hσ]
    have hLT : L * (T σ : ℂ) = ∑' n : ℕ, (L * (Real.log (n : ℝ) : ℂ)) * (delta σ n : ℂ) := by
      unfold T
      rw [Complex.ofReal_tsum, ← tsum_mul_left]
      congr 1; ext n; push_cast; ring
    rw [hLT, ← Summable.tsum_sub (summable_S_delta hσ)]
    · congr 1; ext n; ring
    · have h1 : Summable (fun n : ℕ => L * ((Real.log (n : ℝ) * delta σ n : ℝ) : ℂ)) :=
        (Complex.ofRealCLM.summable (summable_log_delta hσ)).mul_left L
      exact h1.congr fun n => by push_cast; ring
  have hnorm_sum : Summable (fun n : ℕ => ‖(S n - L * (Real.log (n : ℝ) : ℂ)) * (delta σ n : ℂ)‖) := by
    have hS' : Summable (fun n : ℕ => ‖S n * (delta σ n : ℂ)‖) := (summable_S_delta hσ).norm
    have hL' : Summable (fun n : ℕ => ‖(L * (Real.log (n : ℝ) : ℂ)) * (delta σ n : ℂ)‖) := by
      have h1 : Summable (fun n : ℕ => L * ((Real.log (n : ℝ) * delta σ n : ℝ) : ℂ)) :=
        (Complex.ofRealCLM.summable (summable_log_delta hσ)).mul_left L
      exact (h1.congr fun n => by push_cast; ring).norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hS'.add hL')
    have : (S n - L * (Real.log (n : ℝ) : ℂ)) * (delta σ n : ℂ) =
        S n * (delta σ n : ℂ) - (L * (Real.log (n : ℝ) : ℂ)) * (delta σ n : ℂ) := by ring
    rw [this]
    exact norm_sub_le _ _
  have hbound_main : ‖D σ - L * (T σ : ℂ)‖ ≤ C0 + (ε / 4) * T σ := by
    rw [h1_sum]
    calc ‖∑' n : ℕ, (S n - L * (Real.log (n : ℝ) : ℂ)) * (delta σ n : ℂ)‖
        ≤ ∑' n : ℕ, ‖(S n - L * (Real.log (n : ℝ) : ℂ)) * (delta σ n : ℂ)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ = (∑ n ∈ Finset.range N₀, ‖(S n - L * (Real.log (n : ℝ) : ℂ)) * (delta σ n : ℂ)‖) +
          ∑' k : ℕ, ‖(S (k + N₀) - L * (Real.log ((k + N₀ : ℕ) : ℝ) : ℂ)) *
            (delta σ (k + N₀) : ℂ)‖ :=
          (hnorm_sum.sum_add_tsum_nat_add N₀).symm
      _ ≤ C0 + (ε / 4) * T σ := by
          refine add_le_add ?_ ?_
          · refine Finset.sum_le_sum fun n _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (delta_nonneg hσ n)]
            have hdel_le1 : delta σ n ≤ 1 := by
              unfold delta
              split_ifs with h0
              · norm_num
              · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
                have h1 : (n : ℝ) ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
                have h2 : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ (-σ) := by positivity
                linarith
            calc ‖S n - L * (Real.log (n : ℝ) : ℂ)‖ * delta σ n
                ≤ ‖S n - L * (Real.log (n : ℝ) : ℂ)‖ * 1 :=
                  mul_le_mul_of_nonneg_left hdel_le1 (norm_nonneg _)
              _ = ‖S n - L * (Real.log (n : ℝ) : ℂ)‖ := mul_one _
          · have htail_sum : Summable (fun k : ℕ =>
                (ε / 4) * (Real.log ((k + N₀ : ℕ) : ℝ) * delta σ (k + N₀))) :=
              ((summable_log_delta hσ).comp_injective (add_left_injective N₀)).mul_left (ε / 4)
            have hle1 : ∑' k : ℕ, ‖(S (k + N₀) - L * (Real.log ((k + N₀ : ℕ) : ℝ) : ℂ)) *
                (delta σ (k + N₀) : ℂ)‖ ≤
                ∑' k : ℕ, (ε / 4) * (Real.log ((k + N₀ : ℕ) : ℝ) * delta σ (k + N₀)) := by
              refine Summable.tsum_le_tsum (fun k => ?_)
                (hnorm_sum.comp_injective (add_left_injective N₀)) htail_sum
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (delta_nonneg hσ _)]
              have hpt := htail_pt (k + N₀) (by omega)
              calc ‖S (k + N₀) - L * (Real.log ((k + N₀ : ℕ) : ℝ) : ℂ)‖ * delta σ (k + N₀)
                  ≤ ((ε / 4) * Real.log ((k + N₀ : ℕ) : ℝ)) * delta σ (k + N₀) :=
                    mul_le_mul_of_nonneg_right hpt (delta_nonneg hσ _)
                _ = (ε / 4) * (Real.log ((k + N₀ : ℕ) : ℝ) * delta σ (k + N₀)) := by ring
            have hle2 : ∑' k : ℕ, Real.log ((k + N₀ : ℕ) : ℝ) * delta σ (k + N₀) ≤ T σ := by
              unfold T
              have hsplitT := (summable_log_delta hσ).sum_add_tsum_nat_add N₀
              have hnonneg : 0 ≤ ∑ n ∈ Finset.range N₀, Real.log (n : ℝ) * delta σ n :=
                Finset.sum_nonneg fun n _ => mul_nonneg (Real.log_natCast_nonneg n) (delta_nonneg hσ n)
              linarith
            rw [tsum_mul_left] at hle1
            nlinarith
  have hT := T_bounds hσ
  have hterm1 : ‖(σ : ℂ) * (D σ - L * (T σ : ℂ))‖ ≤ σ * C0 + (ε / 4) * (1 + σ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hσ)]
    calc σ * ‖D σ - L * (T σ : ℂ)‖ ≤ σ * (C0 + (ε / 4) * T σ) :=
          mul_le_mul_of_nonneg_left hbound_main (le_of_lt hσ)
      _ = σ * C0 + (ε / 4) * (σ * T σ) := by ring
      _ ≤ σ * C0 + (ε / 4) * (1 + σ) := by nlinarith
  have hterm2 : ‖L * (((σ * T σ - 1 : ℝ) : ℂ))‖ ≤ ‖L‖ * σ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |σ * T σ - 1| ≤ σ := abs_le.mpr ⟨by linarith, by linarith⟩
    exact mul_le_mul_of_nonneg_left habs (norm_nonneg L)
  calc ‖(σ : ℂ) * (D σ - L * (T σ : ℂ)) + L * (((σ * T σ - 1 : ℝ) : ℂ))‖
      ≤ ‖(σ : ℂ) * (D σ - L * (T σ : ℂ))‖ + ‖L * (((σ * T σ - 1 : ℝ) : ℂ))‖ := norm_add_le _ _
    _ ≤ (σ * C0 + (ε / 4) * (1 + σ)) + ‖L‖ * σ := add_le_add hterm1 hterm2
    _ < ε := by nlinarith

/-! ### Step 4: Euler product and log-ratio `G(σ)` -/

private noncomputable def pPow (p : Nat.Primes) (σ : ℝ) : ℝ :=
  (((p : ℕ) : ℝ) ^ (1 + σ))⁻¹

private lemma pPow_pos (p : Nat.Primes) (σ : ℝ) : 0 < pPow p σ := by
  unfold pPow
  have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
  positivity

private lemma pPow_le_inv (p : Nat.Primes) {σ : ℝ} (hσ : 0 < σ) :
    pPow p σ ≤ 1 / ((p : ℕ) : ℝ) := by
  unfold pPow
  have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_le
  have hpow : ((p : ℕ) : ℝ) ≤ ((p : ℕ) : ℝ) ^ (1 + σ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp1 (by linarith : (1 : ℝ) ≤ 1 + σ)
  rw [one_div]
  exact inv_anti₀ (by positivity) hpow

private lemma pPow_le_half (p : Nat.Primes) {σ : ℝ} (hσ : 0 < σ) :
    pPow p σ ≤ 1 / 2 := by
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.two_le
  calc pPow p σ ≤ 1 / ((p : ℕ) : ℝ) := pPow_le_inv p hσ
    _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2

private noncomputable def term (p : Nat.Primes) (σ : ℝ) : ℂ :=
  -Complex.log (1 - f (p : ℕ) * (pPow p σ : ℂ)) - (-Complex.log (1 - (pPow p σ : ℂ)))

private lemma norm_fp_pPow_lt_one (p : Nat.Primes) {σ : ℝ} (hσ : 0 < σ) :
    ‖f (p : ℕ) * (pPow p σ : ℂ)‖ ≤ 1 / 2 := by
  rw [norm_mul, f_norm p.prop.one_le, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt (pPow_pos p σ))]
  exact pPow_le_half p hσ

private lemma norm_pPow_le_half (p : Nat.Primes) {σ : ℝ} (hσ : 0 < σ) :
    ‖(pPow p σ : ℂ)‖ ≤ 1 / 2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt (pPow_pos p σ))]
  exact pPow_le_half p hσ

private lemma hasSum_term (p : Nat.Primes) {σ : ℝ} (hσ : 0 < σ) :
    HasSum (fun k : ℕ => ((f (p : ℕ)) ^ k - 1) * ((pPow p σ : ℂ) ^ k) / (k : ℂ)) (term p σ) := by
  have h1 := Complex.hasSum_taylorSeries_neg_log
    (lt_of_le_of_lt (norm_fp_pPow_lt_one p hσ) (by norm_num : (1 / 2 : ℝ) < 1))
  have h2 := Complex.hasSum_taylorSeries_neg_log
    (lt_of_le_of_lt (norm_pPow_le_half p hσ) (by norm_num : (1 / 2 : ℝ) < 1))
  have hsub := h1.sub h2
  exact hsub.congr_fun fun k => by rw [mul_pow]; ring

private lemma norm_term_le (p : Nat.Primes) {σ : ℝ} (hσ : 0 < σ) :
    ‖term p σ‖ ≤ 4 * pPow p σ := by
  have hx_pos := pPow_pos p σ
  have hx_half := pPow_le_half p hσ
  have hgeom : HasSum (fun k : ℕ => 2 * (pPow p σ) ^ (k + 1)) (2 * pPow p σ * (1 - pPow p σ)⁻¹) := by
    have h := (hasSum_geometric_of_lt_one (le_of_lt hx_pos) (by linarith : pPow p σ < 1)).mul_left
      (2 * pPow p σ)
    exact h.congr_fun fun k => by rw [pow_succ']; ring
  have hterm_shift : HasSum
      (fun k : ℕ => ((f (p : ℕ)) ^ (k + 1) - 1) * ((pPow p σ : ℂ) ^ (k + 1)) / ((k + 1 : ℕ) : ℂ))
      (term p σ) := by
    have h := hasSum_term p hσ
    rw [← hasSum_nat_add_iff' 1] at h
    simpa using h
  have hle : ‖term p σ‖ ≤ 2 * pPow p σ * (1 - pPow p σ)⁻¹ := by
    rw [← hterm_shift.tsum_eq, ← hgeom.tsum_eq]
    have hpt : ∀ k : ℕ,
        ‖((f (p : ℕ)) ^ (k + 1) - 1) * ((pPow p σ : ℂ) ^ (k + 1)) / ((k + 1 : ℕ) : ℂ)‖ ≤
          2 * (pPow p σ) ^ (k + 1) := by
      intro k
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx_pos),
        Complex.norm_natCast]
      have hfn : ‖(f (p : ℕ)) ^ (k + 1) - 1‖ ≤ 2 := by
        calc ‖(f (p : ℕ)) ^ (k + 1) - 1‖ ≤ ‖(f (p : ℕ)) ^ (k + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_pow, f_norm p.prop.one_le, one_pow, norm_one]
          _ = 2 := by norm_num
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      calc ‖(f (p : ℕ)) ^ (k + 1) - 1‖ * (pPow p σ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
          ≤ 2 * (pPow p σ) ^ (k + 1) / 1 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hfn (by positivity))
              zero_lt_one hk1
        _ = 2 * (pPow p σ) ^ (k + 1) := div_one _
    have hns : Summable (fun k : ℕ =>
        ‖((f (p : ℕ)) ^ (k + 1) - 1) * ((pPow p σ : ℂ) ^ (k + 1)) / ((k + 1 : ℕ) : ℂ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hgeom.summable
    exact le_trans (norm_tsum_le_tsum_norm hns) (Summable.tsum_le_tsum hpt hns hgeom.summable)
  have hinv : (1 - pPow p σ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  nlinarith

private lemma summable_pPow_primes {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun p : Nat.Primes => pPow p σ) :=
  (summable_nat_rpow_neg (by linarith : 1 < 1 + σ)).comp_injective Subtype.val_injective

private lemma summable_term {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun p : Nat.Primes => term p σ) := by
  refine Summable.of_norm_bounded (g := fun p : Nat.Primes => 4 * pPow p σ)
    ((summable_pPow_primes hσ).mul_left 4) (fun p => norm_term_le p hσ)

private noncomputable def G (σ : ℝ) : ℂ :=
  ∑' p : Nat.Primes, term p σ

private lemma continuousOn_G : ContinuousOn G (Set.Ioi 0) := by
  intro σ₀ hσ₀
  have hε : 0 < σ₀ / 2 := half_pos hσ₀
  have hcont_ge : ContinuousOn G (Set.Ici (σ₀ / 2)) := by
    refine continuousOn_tsum (u := fun p : Nat.Primes => 4 * pPow p (σ₀ / 2))
      (fun p => ?_) ((summable_pPow_primes hε).mul_left 4) (fun p σ hσ => ?_)
    · intro σ hσ
      have hσ_pos : 0 < σ := lt_of_lt_of_le hε hσ
      have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
      have hcont_pPow : ContinuousAt (fun t : ℝ => pPow p t) σ := by
        unfold pPow
        exact ((continuousAt_const.rpow (continuousAt_const.add continuousAt_id)
          (Or.inl (ne_of_gt hp_pos))).inv₀ (ne_of_gt (Real.rpow_pos_of_pos hp_pos _)))
      have hcont_c : ContinuousAt (fun t : ℝ => (pPow p t : ℂ)) σ :=
        Complex.continuous_ofReal.continuousAt.comp hcont_pPow
      have hslit1 : 1 - f (p : ℕ) * (pPow p σ : ℂ) ∈ Complex.slitPlane := by
        left
        have hre : (f (p : ℕ) * (pPow p σ : ℂ)).re ≤ 1 / 2 :=
          le_trans (Complex.re_le_norm _) (norm_fp_pPow_lt_one p hσ_pos)
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      have hslit2 : 1 - (pPow p σ : ℂ) ∈ Complex.slitPlane := by
        left
        have hre : ((pPow p σ : ℂ)).re ≤ 1 / 2 :=
          le_trans (Complex.re_le_norm _) (norm_pPow_le_half p hσ_pos)
        simp only [Complex.sub_re, Complex.one_re]
        linarith
      have hsub1 : ContinuousAt (fun t : ℝ => 1 - f (p : ℕ) * (pPow p t : ℂ)) σ :=
        continuousAt_const.sub (continuousAt_const.mul hcont_c)
      have hsub2 : ContinuousAt (fun t : ℝ => 1 - (pPow p t : ℂ)) σ :=
        continuousAt_const.sub hcont_c
      have hc1 : ContinuousAt (fun t : ℝ => -Complex.log (1 - f (p : ℕ) * (pPow p t : ℂ))) σ :=
        (ContinuousAt.comp (g := Complex.log)
          (f := fun t : ℝ => 1 - f (p : ℕ) * (pPow p t : ℂ))
          (Complex.hasDerivAt_log hslit1).continuousAt hsub1).neg
      have hc2 : ContinuousAt (fun t : ℝ => -Complex.log (1 - (pPow p t : ℂ))) σ :=
        (ContinuousAt.comp (g := Complex.log)
          (f := fun t : ℝ => 1 - (pPow p t : ℂ))
          (Complex.hasDerivAt_log hslit2).continuousAt hsub2).neg
      exact (hc1.sub hc2).continuousWithinAt
    · have hσ_pos : 0 < σ := lt_of_lt_of_le hε hσ
      have hp1 : (1 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.one_le
      have hmono : pPow p σ ≤ pPow p (σ₀ / 2) := by
        unfold pPow
        exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow_of_exponent_le hp1 (by linarith [Set.mem_Ici.mp hσ]))
      exact le_trans (norm_term_le p hσ_pos) (by linarith)
  have hσ₀_pos : 0 < σ₀ := Set.mem_Ioi.mp hσ₀
  have hnhds : Set.Ici (σ₀ / 2) ∈ nhds σ₀ :=
    Filter.mem_of_superset (Icc_mem_nhds (by linarith) (by linarith : σ₀ < σ₀ + 1))
      (fun x hx => hx.1)
  exact (hcont_ge.continuousAt hnhds).continuousWithinAt

private lemma exp_term (p : Nat.Primes) {σ : ℝ} (hσ : 0 < σ) :
    Complex.exp (term p σ) =
      (1 - f (p : ℕ) * (pPow p σ : ℂ))⁻¹ * (1 - (pPow p σ : ℂ)) := by
  unfold term
  rw [Complex.exp_sub, Complex.exp_neg, Complex.exp_neg]
  have h1 : 1 - f (p : ℕ) * (pPow p σ : ℂ) ≠ 0 := by
    intro h0
    have hEq : f (p : ℕ) * (pPow p σ : ℂ) = 1 := sub_eq_zero.mp h0 |>.symm
    have := norm_fp_pPow_lt_one p hσ
    rw [hEq, norm_one] at this
    linarith
  have h2 : 1 - (pPow p σ : ℂ) ≠ 0 := by
    intro h0
    have hEq : (pPow p σ : ℂ) = 1 := sub_eq_zero.mp h0 |>.symm
    have := norm_pPow_le_half p hσ
    rw [hEq, norm_one] at this
    linarith
  rw [Complex.exp_log h1, Complex.exp_log h2, div_inv_eq_mul]

private noncomputable def mulPowHom (σ : ℝ) (_hσ : 0 < σ) : ℕ →*₀ ℂ where
  toFun n := f n * ((((n : ℝ) ^ (1 + σ))⁻¹ : ℝ) : ℂ)
  map_zero' := by simp [f_zero]
  map_one' := by simp [f_one, Real.one_rpow]
  map_mul' m n := by
    rw [f_mul_all, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n),
      mul_inv, Complex.ofReal_mul]
    ring

private noncomputable def zetaPowHom (σ : ℝ) (_hσ : 0 < σ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else ((((n : ℝ) ^ (1 + σ))⁻¹ : ℝ) : ℂ)
  map_zero' := by simp
  map_one' := by simp [Real.one_rpow]
  map_mul' m n := by
    by_cases hm : m = 0
    · subst hm; simp
    · by_cases hn : n = 0
      · subst hn; simp
      · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
        simp only [hm, hn, hmn, ↓reduceIte]
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n),
          mul_inv, Complex.ofReal_mul]

private lemma D_eq_exp_G_mul_zeta {σ : ℝ} (hσ : 0 < σ) :
    D σ = Complex.exp (G σ) * (zetaR σ : ℂ) := by
  have h1 : HasProd (fun p : Nat.Primes => Complex.exp (term p σ)) (Complex.exp (G σ)) :=
    (summable_term hσ).hasSum.cexp
  have hz_norm : Summable (fun n : ℕ => ‖zetaPowHom σ hσ n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_nat_rpow_neg (by linarith : 1 < 1 + σ))
    dsimp [zetaPowHom]
    split_ifs
    · simp; positivity
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hz_sum : ∑' n : ℕ, zetaPowHom σ hσ n = (zetaR σ : ℂ) := by
    unfold zetaR
    rw [Complex.ofReal_tsum]
    congr 1; ext n
    dsimp [zetaPowHom]
    split_ifs with h0
    · subst h0; simp [Real.zero_rpow (by linarith : (1 + σ : ℝ) ≠ 0)]
    · rfl
  have h2 : HasProd (fun p : Nat.Primes => (1 - (pPow p σ : ℂ))⁻¹) (zetaR σ : ℂ) := by
    have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd
      (f := zetaPowHom σ hσ) hz_norm
    rw [hz_sum] at h
    convert h using 1
    ext p; simp [zetaPowHom, p.prop.ne_zero, pPow]
  have h3 : HasProd (fun p : Nat.Primes => (1 - f (p : ℕ) * (pPow p σ : ℂ))⁻¹) (D σ) := by
    have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd
      (f := mulPowHom σ hσ) (summable_D_norm hσ)
    simpa [mulPowHom, pPow, D] using h
  have hmul := h1.mul h2
  have hfun_eq : (fun p : Nat.Primes => Complex.exp (term p σ) * (1 - (pPow p σ : ℂ))⁻¹) =
      (fun p : Nat.Primes => (1 - f (p : ℕ) * (pPow p σ : ℂ))⁻¹) := by
    ext p
    rw [exp_term p hσ, mul_assoc, mul_inv_cancel₀, mul_one]
    intro h0
    have hEq : (pPow p σ : ℂ) = 1 := sub_eq_zero.mp h0 |>.symm
    have := norm_pPow_le_half p hσ
    rw [hEq, norm_one] at this
    linarith
  rw [hfun_eq] at hmul
  exact h3.unique hmul

/-! ### Step 5: Real part bounded below, imaginary part diverging to `+∞` -/

private lemma term_split_bound (p : Nat.Primes) {σ : ℝ} (hσ : 0 < σ) :
    ‖term p σ - (f (p : ℕ) - 1) * (pPow p σ : ℂ)‖ ≤ 2 / ((p : ℕ) : ℝ) ^ 2 := by
  have hx_pos := pPow_pos p σ
  have hx_half := pPow_le_half p hσ
  have hx_inv := pPow_le_inv p hσ
  have hterm := hasSum_term p hσ
  have hshift : HasSum
      (fun k : ℕ => ((f (p : ℕ)) ^ (k + 2) - 1) * ((pPow p σ : ℂ) ^ (k + 2)) / ((k + 2 : ℕ) : ℂ))
      (term p σ - (f (p : ℕ) - 1) * (pPow p σ : ℂ)) := by
    have h := (hasSum_nat_add_iff' 2).mpr hterm
    simpa [Finset.sum_range_succ] using h
  have hgeom : HasSum (fun k : ℕ => (pPow p σ) ^ (k + 2))
      ((pPow p σ) ^ 2 * (1 - pPow p σ)⁻¹) := by
    have h := (hasSum_geometric_of_lt_one (le_of_lt hx_pos) (by linarith : pPow p σ < 1)).mul_left
      ((pPow p σ) ^ 2)
    exact h.congr_fun fun k => by rw [pow_add, mul_comm]
  have hle : ‖term p σ - (f (p : ℕ) - 1) * (pPow p σ : ℂ)‖ ≤
      (pPow p σ) ^ 2 * (1 - pPow p σ)⁻¹ := by
    rw [← hshift.tsum_eq, ← hgeom.tsum_eq]
    have hpt : ∀ k : ℕ,
        ‖((f (p : ℕ)) ^ (k + 2) - 1) * ((pPow p σ : ℂ) ^ (k + 2)) / ((k + 2 : ℕ) : ℂ)‖ ≤
          (pPow p σ) ^ (k + 2) := by
      intro k
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx_pos),
        Complex.norm_natCast]
      have hfn : ‖(f (p : ℕ)) ^ (k + 2) - 1‖ ≤ 2 := by
        calc ‖(f (p : ℕ)) ^ (k + 2) - 1‖ ≤ ‖(f (p : ℕ)) ^ (k + 2)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by rw [norm_pow, f_norm p.prop.one_le, one_pow, norm_one]
          _ = 2 := by norm_num
      have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
      calc ‖(f (p : ℕ)) ^ (k + 2) - 1‖ * (pPow p σ) ^ (k + 2) / ((k + 2 : ℕ) : ℝ)
          ≤ 2 * (pPow p σ) ^ (k + 2) / 2 :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hfn (by positivity))
              (by norm_num) hk2
        _ = (pPow p σ) ^ (k + 2) := by ring
    have hns : Summable (fun k : ℕ =>
        ‖((f (p : ℕ)) ^ (k + 2) - 1) * ((pPow p σ : ℂ) ^ (k + 2)) / ((k + 2 : ℕ) : ℂ)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hgeom.summable
    exact le_trans (norm_tsum_le_tsum_norm hns) (Summable.tsum_le_tsum hpt hns hgeom.summable)
  have hinv : (1 - pPow p σ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hsq : (pPow p σ) ^ 2 ≤ (1 / ((p : ℕ) : ℝ)) ^ 2 :=
    sq_le_sq' (by linarith) hx_inv
  have hsq' : (1 / ((p : ℕ) : ℝ)) ^ 2 = 1 / ((p : ℕ) : ℝ) ^ 2 := by ring
  calc ‖term p σ - (f (p : ℕ) - 1) * (pPow p σ : ℂ)‖
      ≤ (pPow p σ) ^ 2 * (1 - pPow p σ)⁻¹ := hle
    _ ≤ (pPow p σ) ^ 2 * 2 := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
    _ ≤ (1 / ((p : ℕ) : ℝ)) ^ 2 * 2 := mul_le_mul_of_nonneg_right hsq (by norm_num)
    _ = 2 / ((p : ℕ) : ℝ) ^ 2 := by rw [hsq']; ring

private lemma summable_inv_sq_primes :
    Summable (fun p : Nat.Primes => (1 : ℝ) / ((p : ℕ) : ℝ) ^ 2) := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    summable_nat_rpow_neg (by norm_num)
  have h' : Summable (fun p : Nat.Primes => (((p : ℕ) : ℝ) ^ (2 : ℝ))⁻¹) :=
    h.comp_injective Subtype.val_injective
  convert h' using 1
  ext p
  rw [one_div, Real.rpow_two]

private lemma term_re_ge (p : Nat.Primes) {σ : ℝ} (hσ : 0 < σ) :
    -(theta (p : ℕ) ^ 2 / (2 * ((p : ℕ) : ℝ)) + 2 / ((p : ℕ) : ℝ) ^ 2) ≤ (term p σ).re := by
  have h1 := term_split_bound p hσ
  have hre_diff : |(term p σ - (f (p : ℕ) - 1) * (pPow p σ : ℂ)).re| ≤ 2 / ((p : ℕ) : ℝ) ^ 2 :=
    le_trans (Complex.abs_re_le_norm _) h1
  have hlin : ((f (p : ℕ) - 1) * (pPow p σ : ℂ)).re =
      (Real.cos (theta (p : ℕ)) - 1) * pPow p σ := by
    rw [f_prime p.prop, Complex.exp_mul_I]
    simp [Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  have hcos : -(theta (p : ℕ) ^ 2 / 2) ≤ Real.cos (theta (p : ℕ)) - 1 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := theta (p : ℕ))]
  have hmul : -(theta (p : ℕ) ^ 2 / (2 * ((p : ℕ) : ℝ))) ≤
      (Real.cos (theta (p : ℕ)) - 1) * pPow p σ := by
    have h2 : -(theta (p : ℕ) ^ 2 / 2) * (1 / ((p : ℕ) : ℝ)) ≤
        -(theta (p : ℕ) ^ 2 / 2) * pPow p σ := by
      have := pPow_le_inv p hσ
      nlinarith [sq_nonneg (theta (p : ℕ))]
    have h3 : -(theta (p : ℕ) ^ 2 / 2) * pPow p σ ≤
        (Real.cos (theta (p : ℕ)) - 1) * pPow p σ :=
      mul_le_mul_of_nonneg_right hcos (le_of_lt (pPow_pos p σ))
    have h4 : -(theta (p : ℕ) ^ 2 / 2) * (1 / ((p : ℕ) : ℝ)) =
        -(theta (p : ℕ) ^ 2 / (2 * ((p : ℕ) : ℝ))) := by ring
    linarith
  have hsub := (abs_le.mp hre_diff).1
  simp only [Complex.sub_re, hlin] at hsub
  linarith

private lemma G_re_bounded_below :
    ∃ C : ℝ, ∀ σ : ℝ, 0 < σ → -C ≤ (G σ).re := by
  let u : Nat.Primes → ℝ := fun p =>
    theta (p : ℕ) ^ 2 / (2 * ((p : ℕ) : ℝ)) + 2 / ((p : ℕ) : ℝ) ^ 2
  have hu : Summable u := by
    have h1 : Summable (fun p : Nat.Primes => theta (p : ℕ) ^ 2 / (2 * ((p : ℕ) : ℝ))) :=
      (summable_theta_sq_div.mul_left (1 / 2 : ℝ)).congr fun p => by ring
    have h2 : Summable (fun p : Nat.Primes => 2 / ((p : ℕ) : ℝ) ^ 2) :=
      (summable_inv_sq_primes.mul_left 2).congr fun p => by ring
    exact h1.add h2
  refine ⟨∑' p : Nat.Primes, u p, fun σ hσ => ?_⟩
  have hG_re : (G σ).re = ∑' p : Nat.Primes, (term p σ).re := by
    unfold G
    exact (Complex.reCLM.map_tsum (summable_term hσ))
  rw [hG_re, ← tsum_neg]
  have hsum_re : Summable (fun p : Nat.Primes => (term p σ).re) :=
    Complex.reCLM.summable (summable_term hσ)
  exact Summable.tsum_le_tsum (fun p => term_re_ge p hσ) hu.neg hsum_re

private lemma sin_ge_half_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    x / 2 ≤ Real.sin x := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp
  · have h := Real.sin_gt_sub_cube hpos
    have hcube : x ^ 3 / 6 ≤ x / 2 := by nlinarith [sq_nonneg x]
    linarith

private lemma term_im_ge (p : Nat.Primes) {σ : ℝ} (hσ : 0 < σ) :
    (theta (p : ℕ) / 2) * pPow p σ - 2 / ((p : ℕ) : ℝ) ^ 2 ≤ (term p σ).im := by
  have h1 := term_split_bound p hσ
  have him_diff : |(term p σ - (f (p : ℕ) - 1) * (pPow p σ : ℂ)).im| ≤ 2 / ((p : ℕ) : ℝ) ^ 2 :=
    le_trans (Complex.abs_im_le_norm _) h1
  have hlin : ((f (p : ℕ) - 1) * (pPow p σ : ℂ)).im =
      Real.sin (theta (p : ℕ)) * pPow p σ := by
    rw [f_prime p.prop, Complex.exp_mul_I]
    simp [Complex.mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  have hsin : theta (p : ℕ) / 2 ≤ Real.sin (theta (p : ℕ)) :=
    sin_ge_half_of_le_half (theta_nonneg (p : ℕ)) (theta_le_half (p : ℕ))
  have hmul : (theta (p : ℕ) / 2) * pPow p σ ≤ Real.sin (theta (p : ℕ)) * pPow p σ :=
    mul_le_mul_of_nonneg_right hsin (le_of_lt (pPow_pos p σ))
  have hsub := (abs_le.mp him_diff).1
  simp only [Complex.sub_im, hlin] at hsub
  linarith

private lemma G_im_tendsto_atTop :
    Tendsto (fun σ : ℝ => (G σ).im) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  rw [tendsto_atTop]
  intro M
  let B : ℝ := ∑' p : Nat.Primes, (2 : ℝ) / ((p : ℕ) : ℝ) ^ 2
  have hB_sum : Summable (fun p : Nat.Primes => (2 : ℝ) / ((p : ℕ) : ℝ) ^ 2) :=
    (summable_inv_sq_primes.mul_left 2).congr fun p => by ring
  obtain ⟨F, hF⟩ := theta_div_unbounded (2 * (M + B + 1))
  have hfin_ten : Tendsto (fun σ : ℝ => ∑ p ∈ F, (theta (p : ℕ) / 2) * pPow p σ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ p ∈ F, (theta (p : ℕ) / 2) * (1 / ((p : ℕ) : ℝ)))) := by
    refine tendsto_finsetSum F fun p _ => ?_
    have hp_pos : (0 : ℝ) < ((p : ℕ) : ℝ) := by exact_mod_cast p.prop.pos
    have hpow : Tendsto (fun σ : ℝ => pPow p σ) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (1 / ((p : ℕ) : ℝ))) := by
      unfold pPow
      have h1 : Tendsto (fun σ : ℝ => (((p : ℕ) : ℝ) ^ ((1 : ℝ) + σ))⁻¹) (nhds 0)
          (nhds ((((p : ℕ) : ℝ) ^ ((1 : ℝ) + 0))⁻¹)) :=
        ((continuousAt_const.rpow (continuousAt_const.add continuousAt_id)
          (Or.inl (ne_of_gt hp_pos))).inv₀ (ne_of_gt (Real.rpow_pos_of_pos hp_pos _))).tendsto
      have h2 : (((p : ℕ) : ℝ) ^ ((1 : ℝ) + 0))⁻¹ = 1 / ((p : ℕ) : ℝ) := by
        rw [add_zero, Real.rpow_one, one_div]
      rw [h2] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    exact hpow.const_mul (theta (p : ℕ) / 2)
  have hlim_gt : M + B < ∑ p ∈ F, (theta (p : ℕ) / 2) * (1 / ((p : ℕ) : ℝ)) := by
    have hEq : ∑ p ∈ F, (theta (p : ℕ) / 2) * (1 / ((p : ℕ) : ℝ)) =
        (1 / 2 : ℝ) * ∑ p ∈ F, theta (p : ℕ) / ((p : ℕ) : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [hEq]; linarith
  have hev := (tendsto_order.mp hfin_ten).1 (M + B) hlim_gt
  refine (hev.and self_mem_nhdsWithin).mono fun σ ⟨hgt, hσ⟩ => ?_
  have hG_im : (G σ).im = ∑' p : Nat.Primes, (term p σ).im := by
    unfold G
    exact (Complex.imCLM.map_tsum (summable_term hσ))
  have hsum_im : Summable (fun p : Nat.Primes => (term p σ).im) :=
    Complex.imCLM.summable (summable_term hσ)
  have hsum_main : Summable (fun p : Nat.Primes => (theta (p : ℕ) / 2) * pPow p σ) := by
    refine Summable.of_nonneg_of_le (fun p => mul_nonneg (by linarith [theta_nonneg (p : ℕ)])
      (le_of_lt (pPow_pos p σ))) (fun p => ?_) ((summable_pPow_primes hσ).mul_left (1 / 4 : ℝ))
    have := theta_le_half (p : ℕ)
    nlinarith [pPow_pos p σ]
  have hle1 : (∑' p : Nat.Primes, (theta (p : ℕ) / 2) * pPow p σ) - B ≤ (G σ).im := by
    rw [hG_im]
    dsimp [B]
    rw [← Summable.tsum_sub hsum_main hB_sum]
    exact Summable.tsum_le_tsum (fun p => term_im_ge p hσ) (hsum_main.sub hB_sum) hsum_im
  have hle2 : ∑ p ∈ F, (theta (p : ℕ) / 2) * pPow p σ ≤
      ∑' p : Nat.Primes, (theta (p : ℕ) / 2) * pPow p σ :=
    hsum_main.sum_le_tsum F (fun p _ => mul_nonneg (by linarith [theta_nonneg (p : ℕ)])
      (le_of_lt (pPow_pos p σ)))
  linarith

/-! ### Step 6: Main disproof via IVT oscillation -/

lemma main_disproof : ¬ (∀ f : ℕ → ℂ,
    (∀ m n : ℕ, 1 ≤ m → 1 ≤ n → f (m * n) = f m * f n) →
    (∀ n : ℕ, 1 ≤ n → ‖f n‖ = 1) →
    ∃ L : ℂ, Filter.Tendsto (logAvg f) Filter.atTop (nhds L)) := by
  intro hall
  obtain ⟨L, hL⟩ := hall f (fun m n _ _ => f_mul_all m n) (fun n hn => f_norm hn)
  have hD_ten : Tendsto (fun σ : ℝ => (σ : ℂ) * D σ) (nhdsWithin 0 (Set.Ioi 0)) (nhds L) :=
    abel_summation hL
  have hZ_ten : Tendsto (fun σ : ℝ => ((σ * zetaR σ : ℝ) : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h : Tendsto (fun σ : ℝ => ((σ * zetaR σ : ℝ) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ))).tendsto.comp tendsto_mul_zetaR
    simpa only [Complex.ofReal_one] using h
  have hexp_ten : Tendsto (fun σ : ℝ => Complex.exp (G σ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds L) := by
    have hdiv : Tendsto (fun σ : ℝ => ((σ : ℂ) * D σ) / ((σ * zetaR σ : ℝ) : ℂ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (L / 1)) :=
      hD_ten.div hZ_ten one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' (eventually_nhdsWithin_of_forall fun σ hσ => ?_)
    have hpos : 0 < σ * zetaR σ := lt_of_lt_of_le zero_lt_one (zetaR_bounds hσ).1
    have hne : (σ : ℂ) * (zetaR σ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_mul]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)
    rw [D_eq_exp_G_mul_zeta hσ, Complex.ofReal_mul]
    have hEq : (σ : ℂ) * (Complex.exp (G σ) * (zetaR σ : ℂ)) =
        Complex.exp (G σ) * ((σ : ℂ) * (zetaR σ : ℂ)) := by ring
    rw [hEq, mul_div_cancel_right₀ _ hne]
  obtain ⟨C, hC⟩ := G_re_bounded_below
  let r : ℝ := Real.exp (-C)
  have hr_pos : 0 < r := Real.exp_pos (-C)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hexp_ten (r / 2) (half_pos hr_pos)
  let σ₁ : ℝ := δ / 2
  have hσ₁_pos : 0 < σ₁ := half_pos hδ_pos
  have hσ₁_lt : σ₁ < δ := half_lt_self hδ_pos
  obtain ⟨k, hk⟩ := exists_nat_gt ((G σ₁).im / (2 * Real.pi))
  have hk_gt : (G σ₁).im < 2 * Real.pi * (k : ℝ) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    exact (div_lt_iff₀ h2pi).mp hk |>.trans_eq (mul_comm _ _)
  have hev_big := (tendsto_atTop.mp G_im_tendsto_atTop) (2 * Real.pi * (k : ℝ) + Real.pi + 1)
  rcases Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_big) with ⟨η, hη_pos, hη⟩
  let σ₂ : ℝ := min (σ₁ / 2) (η / 2)
  have hσ₂_pos : 0 < σ₂ := by positivity
  have hσ₂_lt_σ₁ : σ₂ < σ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hσ₁_pos)
  have hσ₂_lt_η : σ₂ < η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη_pos)
  have hσ₂_big : 2 * Real.pi * (k : ℝ) + Real.pi + 1 ≤ (G σ₂).im :=
    hη (by rw [Real.dist_eq, sub_zero, abs_of_pos hσ₂_pos]; exact hσ₂_lt_η) hσ₂_pos
  have hcont_im : ContinuousOn (fun σ : ℝ => (G σ).im) (Set.Icc σ₂ σ₁) := by
    have hsub : Set.Icc σ₂ σ₁ ⊆ Set.Ioi 0 := fun x hx => lt_of_lt_of_le hσ₂_pos hx.1
    exact (Complex.continuous_im.comp_continuousOn (continuousOn_G.mono hsub))
  have hivt := intermediate_value_Icc' (le_of_lt hσ₂_lt_σ₁) hcont_im
  have ha_mem : 2 * Real.pi * (k : ℝ) ∈ Set.Icc (G σ₁).im (G σ₂).im :=
    ⟨le_of_lt hk_gt, by linarith [Real.pi_pos]⟩
  have hb_mem : 2 * Real.pi * (k : ℝ) + Real.pi ∈ Set.Icc (G σ₁).im (G σ₂).im :=
    ⟨by linarith [Real.pi_pos], by linarith⟩
  obtain ⟨a, ha_Icc, ha_eq⟩ := hivt ha_mem
  obtain ⟨b, hb_Icc, hb_eq⟩ := hivt hb_mem
  dsimp only at ha_eq hb_eq
  have ha_pos : 0 < a := lt_of_lt_of_le hσ₂_pos ha_Icc.1
  have hb_pos : 0 < b := lt_of_lt_of_le hσ₂_pos hb_Icc.1
  have ha_lt : a < δ := lt_of_le_of_lt ha_Icc.2 hσ₁_lt
  have hb_lt : b < δ := lt_of_le_of_lt hb_Icc.2 hσ₁_lt
  have hdist_a : ‖Complex.exp (G a) - L‖ < r / 2 := by
    have := hδ ha_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]; exact ha_lt)
    rwa [dist_eq_norm] at this
  have hdist_b : ‖Complex.exp (G b) - L‖ < r / 2 := by
    have := hδ hb_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos hb_pos]; exact hb_lt)
    rwa [dist_eq_norm] at this
  have hre_a : r ≤ (Complex.exp (G a)).re := by
    rw [Complex.exp_re, ha_eq]
    have hcos : Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
      rw [show 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_nat_mul_two_pi k
    rw [hcos, mul_one]
    exact Real.exp_le_exp.mpr (hC a ha_pos)
  have hre_b : (Complex.exp (G b)).re ≤ -r := by
    rw [Complex.exp_re, hb_eq, Real.cos_add_pi]
    have hcos : Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
      rw [show 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring]
      exact Real.cos_nat_mul_two_pi k
    rw [hcos]
    have hexp := Real.exp_le_exp.mpr (hC b hb_pos)
    linarith
  have hdiff_re : 2 * r ≤ (Complex.exp (G a) - Complex.exp (G b)).re := by
    rw [Complex.sub_re]; linarith
  have hdiff_norm : 2 * r ≤ ‖Complex.exp (G a) - Complex.exp (G b)‖ :=
    le_trans hdiff_re (Complex.re_le_norm _)
  have htri : ‖Complex.exp (G a) - Complex.exp (G b)‖ < r := by
    have hEq : Complex.exp (G a) - Complex.exp (G b) =
        (Complex.exp (G a) - L) - (Complex.exp (G b) - L) := by ring
    rw [hEq]
    calc ‖(Complex.exp (G a) - L) - (Complex.exp (G b) - L)‖
        ≤ ‖Complex.exp (G a) - L‖ + ‖Complex.exp (G b) - L‖ := norm_sub_le _ _
      _ < r / 2 + r / 2 := add_lt_add hdist_a hdist_b
      _ = r := by ring
  linarith

end OMA.Proof_mo_334464

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334464.main) :=
  OMA.Proof_mo_334464.main_disproof

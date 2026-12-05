import FormalConjectures.ErdosProblems.«413»
import Mathlib.NumberTheory.SmoothNumbers

/-!
# Finite-window candidate estimates for the Omega-barrier problem

At scale `X = 2^(2^t)` the first hypothesis counts candidates passing lags
through `4*t`. The second bounds the proportion eliminated by lags from
`4*t` to `8*t^2`. Together they leave more than `2^(2^t - 4*t^2)` candidates.
This threshold is smaller than `X/(log X)^C` for each fixed `C`, a necessary
allowance because fixed backward shifts impose simultaneous almost-prime tests.

For the remaining lags, each earlier `m` can cause at most
`max (Ω(m) - 8*t^2) 0` failures. Multiplying by `2^(8*t^2)` bounds this number
by `2^Ω(m)`. An elementary summatory bound for these weights follows from
`n = d^2 * a` with `a` squarefree. The divisor count of `a` gives a harmonic
sum. Summing `4^Ω(d)/d^2` gives a product of geometric sums in which the
prime 2 contributes a logarithm and the factors for primes at least 3 are
majorized by the telescoping product of `p^2/(p^2-4)` over all integers `p ≥ 3`.

Credit: @BulletproofXXII. Earlier work by @MBimrose (#22732) sets up a
different logarithmic-window reduction using Sophie Germain primes.
-/

open ArithmeticFunction
open scoped BigOperators Omega

namespace OMA.R_Erdos413_erdos_413_variants_bigOmega_R1

theorem harmonic_dyadic (k : ℕ) :
    (∑ n ∈ Finset.Ico 1 ((2 : ℕ) ^ k), (1 : ℚ) / n) ≤ (k : ℚ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hfirst : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_two_pow
    have hnext : (2 : ℕ) ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hinterval : (∑ n ∈ Finset.Ico ((2 : ℕ) ^ k) (2 ^ (k + 1)), (1 : ℚ) / n) ≤ 1 := by
      calc
        _ ≤ ∑ _ ∈ Finset.Ico ((2 : ℕ) ^ k) (2 ^ (k + 1)), (1 : ℚ) / ((2 : ℕ) ^ k : ℚ) := by
          apply Finset.sum_le_sum
          intro n hn
          have hn' := (Finset.mem_Ico.mp hn).1
          exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < (2 : ℕ) ^ k by positivity))
            (by exact_mod_cast hn')
        _ = 1 := by
          rw [Finset.sum_const, Nat.card_Ico, pow_succ, Nat.mul_two, Nat.add_sub_cancel_right]
          norm_num [nsmul_eq_mul]
    rw [← Finset.sum_Ico_consecutive (fun n : ℕ => (1 : ℚ) / n) hfirst hnext]
    push_cast
    linarith

theorem dyadic_moment_of_log_bound {w : ℕ → ℕ} (C T₀ : ℕ)
    (h : ∀ N ≥ T₀, (∑ m ∈ Finset.range (N + 1), w m) ≤ C * N * (N.log2 + 1) ^ 2) :
    ∃ T : ℕ, ∀ t ≥ T,
      (∑ m ∈ Finset.range (2 * 2 ^ (2 ^ t) + 1), w m) ≤ 2 ^ (2 ^ t + 3 * t) := by
  refine ⟨max T₀ (8 * C + 1), ?_⟩
  intro t ht
  have hCt : 8 * C ≤ t := by exact (by omega : 8 * C ≤ 8 * C + 1).trans ((le_max_right _ _).trans ht)
  have htPos : 0 < t := (Nat.succ_pos (8 * C)).trans_le ((le_max_right _ _).trans ht)
  have hpt : 2 ≤ (2 : ℕ) ^ t := by
    have hlt : t < (2 : ℕ) ^ t := Nat.lt_two_pow_self
    omega
  have hN : T₀ ≤ (2 : ℕ) * 2 ^ (2 ^ t) := by
    have htN : t ≤ (2 : ℕ) ^ (2 ^ t) := Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le
    have hTt : T₀ ≤ t := (le_max_left _ _).trans ht
    omega
  have hlog : (2 * 2 ^ (2 ^ t)).log2 = 2 ^ t + 1 := by
    rw [show 2 * 2 ^ (2 ^ t) = (2 : ℕ) ^ (2 ^ t + 1) by rw [pow_succ, Nat.mul_comm], Nat.log2_two_pow]
  calc
    _ ≤ C * (2 * 2 ^ (2 ^ t)) * ((2 * 2 ^ (2 ^ t)).log2 + 1) ^ 2 := h _ hN
    _ = C * (2 * 2 ^ (2 ^ t)) * (2 ^ t + 2) ^ 2 := by rw [hlog]
    _ ≤ C * (2 * 2 ^ (2 ^ t)) * (2 * 2 ^ t) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (8 * C) * (2 ^ (2 ^ t) * (2 ^ t) ^ 2) := by ring
    _ ≤ 2 ^ t * (2 ^ (2 ^ t) * (2 ^ t) ^ 2) :=
      Nat.mul_le_mul_right _ (hCt.trans Nat.lt_two_pow_self.le)
    _ = 2 ^ (2 ^ t + 3 * t) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega

theorem weighted_interval_union (w : ℕ → ℕ) (L J : ℕ) :
    2 ^ J * ((Finset.range L).biUnion fun m => Finset.Ico (m + J) (m + w m)).card ≤
      ∑ m ∈ Finset.range L, 2 ^ w m := by
  classical
  have hc : ((Finset.range L).biUnion fun m => Finset.Ico (m + J) (m + w m)).card ≤
      ∑ m ∈ Finset.range L, (Finset.Ico (m + J) (m + w m)).card :=
    Finset.card_biUnion_le
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  have hIco : (Finset.Ico (m + J) (m + w m)).card = w m - J := by
    rw [Nat.card_Ico]
    omega
  rw [hIco]
  by_cases hj : J ≤ w m
  · calc
      2 ^ J * (w m - J) ≤ 2 ^ J * 2 ^ (w m - J) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
      _ = 2 ^ w m := by rw [← pow_add, show J + (w m - J) = w m by omega]
  · simp [show w m - J = 0 by omega]

theorem barrier_in_window (w : ℕ → ℕ) {A : Finset ℕ} {L J : ℕ}
    (hwindow : ∀ n ∈ A, n < L)
    (hnear : ∀ n ∈ A, ∀ m < n, n - m ≤ J → m + w m ≤ n)
    (hlarge : (∑ m ∈ Finset.range L, 2 ^ w m) < 2 ^ J * A.card) :
    ∃ n ∈ A, ∀ m < n, m + w m ≤ n := by
  classical
  let bad := (Finset.range L).biUnion fun m => Finset.Ico (m + J) (m + w m)
  have hbad : 2 ^ J * bad.card ≤ ∑ m ∈ Finset.range L, 2 ^ w m :=
    weighted_interval_union w L J
  have hcard : bad.card < A.card := by
    by_contra! hle
    exact (not_lt_of_ge ((Nat.mul_le_mul_left _ hle).trans hbad)) hlarge
  obtain ⟨n, hn, hsafe⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨n, hn, ?_⟩
  intro m hm
  by_contra! hfail
  have hlag : J < n - m := by
    by_contra! hj
    exact (not_lt_of_ge (hnear n hn m hm hj)) hfail
  have hmL : m < L := hm.trans (hwindow n hn)
  apply hsafe
  exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hmL, Finset.mem_Ico.mpr ⟨by omega, hfail⟩⟩

private theorem dyadic_scale (t : ℕ) (ht : 8 ≤ t) : 4 * t ^ 2 ≤ 2 ^ t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = 8 + s := ⟨t - 8, by omega⟩
  clear ht
  induction s with
  | zero => decide
  | succ s ih =>
    have hquad : (8 + (s + 1)) ^ 2 ≤ 2 * (8 + s) ^ 2 := by
      calc
        _ = (8 + s) ^ 2 + (2 * s + 17) := by ring
        _ ≤ (8 + s) ^ 2 + (s ^ 2 + 16 * s + 64) := Nat.add_le_add_left (by omega) _
        _ = _ := by ring
    calc
      _ ≤ 4 * (2 * (8 + s) ^ 2) := Nat.mul_le_mul_left 4 hquad
      _ = 2 * (4 * (8 + s) ^ 2) := by ring
      _ ≤ 2 * 2 ^ (8 + s) := Nat.mul_le_mul_left 2 ih
      _ = _ := by
        rw [show 8 + (s + 1) = (8 + s) + 1 by omega, pow_succ (2 : ℕ) (8 + s), Nat.mul_comm 2]

theorem infinite_of_dyadic_windows (w : ℕ → ℕ)
    (hhead : ∀ T : ℕ, ∃ t : ℕ, T ≤ t ∧
      ∃ A : Finset ℕ, A ⊆ Finset.Icc (2 ^ (2 ^ t)) (2 * 2 ^ (2 ^ t)) ∧
        2 ^ (2 ^ t - 4 * t ^ 2) < A.card ∧
        ∀ n ∈ A, ∀ m < n, n - m ≤ 8 * t ^ 2 → m + w m ≤ n)
    (hmoment : ∃ T : ℕ, ∀ t ≥ T,
      (∑ m ∈ Finset.range (2 * 2 ^ (2 ^ t) + 1), 2 ^ w m) ≤ 2 ^ (2 ^ t + 3 * t)) :
    {n : ℕ | ∀ m < n, m + w m ≤ n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨T, hT⟩ := hmoment
  obtain ⟨t, ht, A, hA, hsize, hnear⟩ := hhead (max T (max 8 (N + 1)))
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have ht8 : 8 ≤ t := (le_max_left 8 (N + 1)).trans ((le_max_right T _).trans ht)
  have hNt : N < t := (Nat.lt_succ_self N).trans_le
    ((le_max_right 8 (N + 1)).trans ((le_max_right T _).trans ht))
  have hweighted : (∑ m ∈ Finset.range (2 * 2 ^ (2 ^ t) + 1), 2 ^ w m) < 2 ^ (8 * t ^ 2) * A.card := by
    calc
      _ ≤ 2 ^ (2 ^ t + 3 * t) := hT t htT
      _ ≤ 2 ^ (2 ^ t + 4 * t ^ 2) := by
        apply Nat.pow_le_pow_right (by decide)
        have hlinear : 3 * t ≤ 4 * t ^ 2 := by nlinarith
        omega
      _ = 2 ^ (8 * t ^ 2) * 2 ^ (2 ^ t - 4 * t ^ 2) := by
        rw [← pow_add]
        have hh := dyadic_scale t ht8
        rw [show 8 * t ^ 2 + (2 ^ t - 4 * t ^ 2) = 2 ^ t + 4 * t ^ 2 by omega]
      _ < _ := Nat.mul_lt_mul_of_pos_left hsize (by positivity)
  have hwin (n : ℕ) (hn : n ∈ A) : n < 2 * 2 ^ (2 ^ t) + 1 :=
    Nat.lt_succ_iff.mpr (Finset.mem_Icc.mp (hA hn)).2
  obtain ⟨n, hn, hgood⟩ := barrier_in_window w hwin hnear hweighted
  have hnt : t ≤ n := Nat.lt_two_pow_self.le.trans
    (Nat.lt_two_pow_self.le.trans (Finset.mem_Icc.mp (hA hn)).1)
  exact ⟨n, hgood, hNt.trans_le hnt⟩

/-- A coarse upper bound on the dyadic exponential moment of `Ω`. -/
private def momentBound : Prop :=
  ∃ T : ℕ, ∀ t ≥ T,
    (∑ m ∈ Finset.range (2 * 2 ^ (2 ^ t) + 1), 2 ^ Ω m) ≤ 2 ^ (2 ^ t + 3 * t)

private def weight (d : ℕ) : ℚ := (4 : ℚ) ^ Ω d / (d : ℚ) ^ 2

private theorem weight_nonneg (d : ℕ) : 0 ≤ weight d := by
  unfold weight
  positivity

private theorem weight_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    weight (a * b) = weight a * weight b := by
  rw [weight, cardFactors_mul ha hb, pow_add, Nat.cast_mul, mul_pow, mul_div_mul_comm]
  rfl

private theorem weight_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    weight (p ^ k) = (4 / (p : ℚ) ^ 2) ^ k := by
  rw [weight, cardFactors_apply_prime_pow hp, Nat.cast_pow, div_pow, ← pow_mul, ← pow_mul]
  congr 2
  omega

private def rectangle (N : ℕ) (s : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n => n ∈ Nat.factoredNumbers s

private theorem weight_sum_rectangle (N : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) :
    (∑ d ∈ rectangle N s, weight d) ≤
      ∏ p ∈ s, ∑ k ∈ Finset.range (N.log2 + 1), (4 / (p : ℚ) ^ 2) ^ k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hsub : rectangle N ∅ ⊆ {1} := by
      intro d hd
      have hf := (Finset.mem_filter.mp hd).2
      have hnil : d.primeFactorsList = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp =>
        Finset.notMem_empty _ (hf.2 p hp)
      apply Finset.mem_singleton.mpr
      rw [← Nat.prod_primeFactorsList hf.1, hnil, List.prod_nil]
    simpa [weight] using Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun d _ _ => weight_nonneg d)
  | @insert p s hp ih =>
    have hP : Nat.Prime p := hs _ (Finset.mem_insert_self ..)
    have hS : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    let B := (Finset.range (N.log2 + 1)) ×ˢ rectangle N s
    let f : ℕ × ℕ → ℕ := fun x => p ^ x.1 * x.2
    have hsub : rectangle N (insert p s) ⊆ B.image f := by
      intro d hd
      have hm := Finset.mem_filter.mp hd
      let x := (Nat.equivProdNatFactoredNumbers hP hp).symm ⟨d, hm.2⟩
      have hdEq : f (x.1, x.2.val) = d :=
        congrArg Subtype.val ((Nat.equivProdNatFactoredNumbers hP hp).apply_symm_apply ⟨d, hm.2⟩)
      have hn : d ≤ N := (Finset.mem_Icc.mp hm.1).2
      have hpos : 0 < x.2.val := Nat.pos_of_ne_zero x.2.2.1
      have hposP : 0 < p ^ x.1 := pow_pos hP.pos _
      have hpN : p ^ x.1 ≤ N := by
        calc
          _ ≤ p ^ x.1 * x.2.val := Nat.le_mul_of_pos_right _ hpos
          _ = d := hdEq
          _ ≤ N := hn
      have hxN : x.2.val ≤ N := by
        calc
          _ ≤ p ^ x.1 * x.2.val := Nat.le_mul_of_pos_left _ hposP
          _ = d := hdEq
          _ ≤ N := hn
      have h2N : 2 ^ x.1 ≤ N := (Nat.pow_le_pow_left hP.two_le _).trans hpN
      have heN : x.1 < N.log2 + 1 := by
        have hNpos : 0 < N := hposP.trans_le hpN
        exact Nat.lt_succ_iff.mpr ((Nat.le_log2 hNpos.ne').2 h2N)
      exact Finset.mem_image.mpr ⟨(x.1, x.2.val), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr heN, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hxN⟩, x.2.2⟩⟩, hdEq⟩
    calc
      _ ≤ ∑ n ∈ B.image f, weight n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => weight_nonneg n
      _ ≤ ∑ x ∈ B, weight (f x) := Finset.sum_image_le_of_nonneg fun n _ => weight_nonneg n
      _ = (∑ k ∈ Finset.range (N.log2 + 1), (4 / (p : ℚ) ^ 2) ^ k) *
          ∑ d ∈ rectangle N s, weight d := by
        dsimp only [B]
        rw [Finset.sum_product, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d hd
        simp only [f]
        rw [weight_mul (pow_ne_zero _ hP.ne_zero) (Finset.mem_filter.mp hd).2.1, weight_prime_pow hP]
      _ ≤ _ := by
        rw [Finset.prod_insert hp]
        exact mul_le_mul_of_nonneg_left (ih hS) (Finset.sum_nonneg fun _ _ => by positivity)

private def squareEuler (p : ℕ) : ℚ := (p : ℚ) ^ 2 / ((p : ℚ) ^ 2 - 4)

private theorem squareEuler_one_le {p : ℕ} (hp : 3 ≤ p) : 1 ≤ squareEuler p := by
  have hq : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hden : 0 < (p : ℚ) ^ 2 - 4 := by nlinarith
  exact (le_div_iff₀ hden).2 (by linarith)

private theorem squareEuler_bound {p : ℕ} (hp : 3 ≤ p) (K : ℕ) :
    (∑ k ∈ Finset.range K, (4 / (p : ℚ) ^ 2) ^ k) ≤ squareEuler p := by
  have hq : (3 : ℚ) ≤ p := by exact_mod_cast hp
  have hden : 0 < (p : ℚ) ^ 2 - 4 := by nlinarith
  have hp2 : (0 : ℚ) < (p : ℚ) ^ 2 := by linarith
  have hR : (0 : ℚ) < 1 - 4 / (p : ℚ) ^ 2 := by
    apply sub_pos.mpr (div_lt_iff₀ hp2 |>.2 ?_)
    linarith
  have hgeom : (∑ k ∈ Finset.range K, (4 / (p : ℚ) ^ 2) ^ k) ≤
      1 / (1 - 4 / (p : ℚ) ^ 2) := by
    apply (le_div_iff₀ hR).2
    rw [geom_sum_mul_neg]
    have : (0 : ℚ) ≤ (4 / (p : ℚ) ^ 2) ^ K := by positivity
    linarith
  apply hgeom.trans_eq
  unfold squareEuler
  field_simp [hp2.ne', hden.ne']

private theorem squareEuler_product (N : ℕ) (hN : 3 ≤ N) :
    (∏ p ∈ Finset.Icc 3 N, squareEuler p) =
      6 * ((N : ℚ) * ((N : ℚ) - 1)) / (((N : ℚ) + 1) * ((N : ℚ) + 2)) := by
  induction N, hN using Nat.le_induction with
  | base => norm_num [squareEuler]
  | succ n hn ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 3 ≤ n + 1), ih]
    have hn' : (3 : ℚ) ≤ n := by exact_mod_cast hn
    have hneg : (n : ℚ) - 1 ≠ 0 := by linarith
    have hpos₁ : (n : ℚ) + 1 ≠ 0 := by linarith
    have hpos₂ : (n : ℚ) + 2 ≠ 0 := by linarith
    have hpos₃ : (n : ℚ) + 3 ≠ 0 := by linarith
    unfold squareEuler
    push_cast
    rw [show ((n : ℚ) + 1)^2 - 4 = ((n : ℚ) - 1) * ((n : ℚ) + 3) by ring]
    rw [show (n : ℚ) + 1 + 1 = (n : ℚ) + 2 by ring,
      show (n : ℚ) + 1 + 2 = (n : ℚ) + 3 by ring]
    field_simp
    ring

theorem square_weight_reciprocal_bound (N : ℕ) (hN : 3 ≤ N) :
    (∑ d ∈ Finset.Icc 1 N, weight d) ≤ 6 * ((N.log2 + 1 : ℕ) : ℚ) := by
  classical
  let P := (Finset.Icc 2 N).filter Nat.Prime
  have hrect : rectangle N P = Finset.Icc 1 N := by
    apply Finset.filter_true_of_mem
    intro d hd
    have hd' := Finset.mem_Icc.mp hd
    refine ⟨by omega, ?_⟩
    intro p hp
    have hP := Nat.prime_of_mem_primeFactorsList hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hP.two_le, (Nat.le_of_mem_primeFactorsList hp).trans hd'.2⟩, hP⟩
  have h2 : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Nat.prime_two⟩
  let K := N.log2 + 1
  have hprod : (∏ p ∈ P.erase 2, squareEuler p) ≤ 6 := by
    have hsub : P.erase 2 ⊆ Finset.Icc 3 N := by
      intro p hp
      have hp₂ := Finset.mem_erase.mp hp
      have hpI := Finset.mem_Icc.mp ((Finset.mem_filter.mp hp₂.2).1)
      exact Finset.mem_Icc.mpr ⟨by omega, hpI.2⟩
    refine (Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p hp => zero_le_one.trans (squareEuler_one_le (Finset.mem_Icc.mp (hsub hp)).1))
      (fun p hp _ => squareEuler_one_le (Finset.mem_Icc.mp hp).1)).trans ?_
    rw [squareEuler_product N hN]
    have hn : (3 : ℚ) ≤ N := by exact_mod_cast hN
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith)
  calc
    _ ≤ ∏ p ∈ P, ∑ k ∈ Finset.range K, (4 / (p : ℚ) ^ 2) ^ k := by
      rw [← hrect]
      exact weight_sum_rectangle N P fun _ hp => (Finset.mem_filter.mp hp).2
    _ = (K : ℚ) * ∏ p ∈ P.erase 2, ∑ k ∈ Finset.range K, (4 / (p : ℚ) ^ 2) ^ k := by
      rw [← Finset.mul_prod_erase P (fun p => ∑ k ∈ Finset.range K, (4 / (p : ℚ) ^ 2) ^ k) h2]
      norm_num
    _ ≤ (K : ℚ) * ∏ p ∈ P.erase 2, squareEuler p := by
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) ?_) (by positivity)
      intro p hp
      have hp' := Finset.mem_erase.mp hp
      have htwo : 2 ≤ p := (Finset.mem_filter.mp hp'.2).2.two_le
      exact squareEuler_bound (by omega) K
    _ ≤ _ := by
      change (K : ℚ) * (∏ p ∈ P.erase 2, squareEuler p) ≤ 6 * (K : ℚ)
      rw [mul_comm (6 : ℚ)]
      exact mul_le_mul_of_nonneg_left hprod (by positivity)

private theorem squarefree_weight {a : ℕ} (ha : Squarefree a) : 2 ^ Ω a = a.divisors.card := by
  rw [Nat.card_divisors ha.ne_zero, cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro p hp
  have hpos : 0 < a.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by
    rwa [Nat.support_factorization]))
  have hle : a.factorization p ≤ 1 := (Nat.squarefree_iff_factorization_le_one ha.ne_zero).1 ha p
  rw [show a.factorization p = 1 by omega]
  decide

private theorem div_card_bound (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, n.divisors.card) ≤ ∑ a ∈ Finset.Icc 1 M, M / a := by
  let A := (Finset.Icc 1 M).sigma (fun n => n.divisors)
  let B := (Finset.Icc 1 M).sigma (fun a => Finset.Icc 1 (M / a))
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun n => ⟨n.2, n.1 / n.2⟩
  have h := Finset.card_le_card_of_injOn (s := A) (t := B) f (by
    rintro ⟨n, a⟩ hna
    have ha := Finset.mem_sigma.mp (show ⟨n, a⟩ ∈ A from hna)
    have hn := Finset.mem_Icc.mp ha.1
    have hap := Nat.pos_of_mem_divisors ha.2
    have hd := (Nat.mem_divisors.mp ha.2).1
    have haq : 0 < n / a := Nat.div_pos (Nat.divisor_le ha.2) hap
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hap, (Nat.divisor_le ha.2).trans hn.2⟩,
      Finset.mem_Icc.mpr ⟨haq, Nat.div_le_div_right hn.2⟩⟩) (by
    rintro ⟨n, a⟩ hx ⟨m, b⟩ hy hEq
    have hx' := Finset.mem_sigma.mp (show ⟨n, a⟩ ∈ A from hx)
    have hy' := Finset.mem_sigma.mp (show ⟨m, b⟩ ∈ A from hy)
    have haEq : a = b := congrArg Sigma.fst hEq
    subst b
    have hdiv : n / a = m / a := heq_iff_eq.mp (Sigma.mk.inj_iff.mp hEq).2
    have hn : n = m := by
      calc
        n = (n / a) * a := (Nat.div_mul_cancel (Nat.mem_divisors.mp hx'.2).1).symm
        _ = (m / a) * a := by rw [hdiv]
        _ = m := Nat.div_mul_cancel (Nat.mem_divisors.mp hy'.2).1
    subst m
    rfl)
  simpa [A, B, Finset.card_sigma, Nat.card_Icc] using h

private theorem summatory_div_card {M N : ℕ} (hMN : M ≤ N) (hN : 0 < N) :
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℚ)) ≤ (M : ℚ) * ((N.log2 + 1 : ℕ) : ℚ) := by
  have hNpow := (Nat.log2_lt hN.ne').1 (Nat.lt_succ_self N.log2)
  calc
    _ ≤ ∑ a ∈ Finset.Icc 1 M, ((M / a : ℕ) : ℚ) := by exact_mod_cast div_card_bound M
    _ ≤ ∑ a ∈ Finset.Icc 1 M, (M : ℚ) * (1 / a) := by
      apply Finset.sum_le_sum
      intro a ha
      have ha' : (0 : ℚ) < a := by exact_mod_cast (Finset.mem_Icc.mp ha).1
      rw [mul_one_div]
      apply (le_div_iff₀ ha').2
      exact_mod_cast Nat.div_mul_le_self M a
    _ = (M : ℚ) * (∑ a ∈ Finset.Icc 1 M, (1 : ℚ) / a) := (Finset.mul_sum ..).symm
    _ ≤ (M : ℚ) * (∑ a ∈ Finset.Ico (1 : ℕ) (2 ^ (N.log2 + 1)), (1 : ℚ) / a) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro a ha
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp ha).1, (Finset.mem_Icc.mp ha).2.trans_lt
        (hMN.trans_lt hNpow)⟩
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_dyadic _) (by positivity)

private theorem split_square_sum (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (2 : ℚ) ^ Ω n) ≤
      ∑ d ∈ Finset.Icc 1 N, (4 : ℚ) ^ Ω d * ∑ a ∈ Finset.Icc 1 (N / d ^ 2), (a.divisors.card : ℚ) := by
  classical
  let B := (Finset.Icc 1 N).sigma fun d => (Finset.Icc 1 (N / d ^ 2)).filter Squarefree
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun da => da.1 ^ 2 * da.2
  have hsub : Finset.Icc 1 N ⊆ B.image f := by
    intro n hn
    have hn' := Finset.mem_Icc.mp hn
    obtain ⟨a, d, ha, hd, hdEq, hsf⟩ := Nat.sq_mul_squarefree_of_pos hn'.1
    have hdn : d ≤ n := by
      rw [← hdEq, pow_two]
      exact (Nat.le_mul_of_pos_right _ hd).trans (Nat.le_mul_of_pos_right _ ha)
    have han : a ≤ N / d ^ 2 := (Nat.le_div_iff_mul_le (pow_pos hd 2)).2 (by
      rw [Nat.mul_comm, hdEq]; exact hn'.2)
    exact Finset.mem_image.mpr ⟨⟨d, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr
      ⟨hd, hdn.trans hn'.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha, han⟩, hsf⟩⟩, hdEq⟩
  calc
    _ ≤ ∑ n ∈ B.image f, (2 : ℚ) ^ Ω n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ da ∈ B, (2 : ℚ) ^ Ω (f da) := Finset.sum_image_le_of_nonneg fun _ _ => by positivity
    _ = ∑ d ∈ Finset.Icc 1 N, (4 : ℚ) ^ Ω d *
        ∑ a ∈ (Finset.Icc 1 (N / d ^ 2)).filter Squarefree, (a.divisors.card : ℚ) := by
      dsimp only [B]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.mp hd).1; omega
      have hsf := (Finset.mem_filter.mp ha).2
      simp only [f]
      rw [cardFactors_mul (pow_ne_zero _ hd0) hsf.ne_zero, cardFactors_pow, pow_add,
        pow_mul, show (2 : ℚ) ^ 2 = 4 by norm_num]
      congr 1
      exact_mod_cast squarefree_weight hsf
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
        (by positivity)

theorem elementary_summatory_moment (N : ℕ) (hN : 3 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (2 : ℕ) ^ Ω n) ≤ 6 * N * (N.log2 + 1)^2 := by
  let L : ℚ := ((N.log2 + 1 : ℕ) : ℚ)
  have h : (∑ n ∈ Finset.Icc 1 N, (2 : ℚ) ^ Ω n) ≤ 6 * N * L ^ 2 := by
    calc
      _ ≤ _ := split_square_sum N
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (4 : ℚ) ^ Ω d * ((N / d ^ 2 : ℕ) : ℚ) * L := by
        apply Finset.sum_le_sum
        intro d _
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (summatory_div_card (Nat.div_le_self ..) (by omega)) (by positivity)
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (N : ℚ) * L * weight d := by
        apply Finset.sum_le_sum
        intro d hd
        have hdp : (0 : ℚ) < d := by exact_mod_cast (Finset.mem_Icc.mp hd).1
        have hdiv : ((N / d ^ 2 : ℕ) : ℚ) ≤ (N : ℚ) / (d : ℚ) ^ 2 := by
          apply (le_div_iff₀ (by positivity)).2
          exact_mod_cast Nat.div_mul_le_self N (d ^ 2)
        calc
          _ ≤ (4 : ℚ) ^ Ω d * ((N : ℚ) / (d : ℚ) ^ 2) * L :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by positivity)) (by positivity)
          _ = _ := by unfold weight; ring
      _ = (N : ℚ) * L * ∑ d ∈ Finset.Icc 1 N, weight d := (Finset.mul_sum ..).symm
      _ ≤ (N : ℚ) * L * (6 * L) :=
        mul_le_mul_of_nonneg_left (square_weight_reciprocal_bound N hN) (by positivity)
      _ = _ := by ring
  dsimp [L] at h
  exact_mod_cast h

theorem elementary_exact_moment : momentBound := by
  apply dyadic_moment_of_log_bound (w := fun m => 2 ^ Ω m) 7 3
  intro N hN
  have hre : (∑ m ∈ Finset.range (N + 1), (2 : ℕ) ^ Ω m) =
      1 + ∑ m ∈ Finset.Icc 1 N, (2 : ℕ) ^ Ω m := by
    rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive (fun m : ℕ => (2 : ℕ) ^ Ω m)
      (by decide : (0 : ℕ) ≤ 1) (by omega : 1 ≤ N + 1), Finset.Ico_add_one_right_eq_Icc]
    simp
  rw [hre]
  have hbase : 1 ≤ N * (N.log2 + 1) ^ 2 :=
    show 0 < N * (N.log2 + 1) ^ 2 from Nat.mul_pos (by omega) (by positivity)
  calc
    _ ≤ 1 + 6 * N * (N.log2 + 1) ^ 2 := Nat.add_le_add_left (elementary_summatory_moment N hN) _
    _ ≤ N * (N.log2 + 1) ^ 2 + 6 * N * (N.log2 + 1) ^ 2 := Nat.add_le_add_right hbase _
    _ = _ := by ring

/-- The candidates in a dyadic window passing all backward lags at most `J`. -/
private def candidates (t J : ℕ) : Finset ℕ :=
  (Finset.Icc (2 ^ (2 ^ t)) (2 * 2 ^ (2 ^ t))).filter fun n =>
    ∀ m ∈ Finset.range n, n - m ≤ J → m + Ω m ≤ n

/-- The count required after the intermediate-lag tests. -/
private def candidateThreshold (t : ℕ) : ℕ := 2 ^ (2 ^ t - 4 * t ^ 2)

private theorem candidates_mono (t : ℕ) {J K : ℕ} (h : J ≤ K) : candidates t K ⊆ candidates t J := by
  intro n hn
  obtain ⟨hwin, hnear⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hwin, fun m hm hlag => hnear m hm (hlag.trans h)⟩

/-- Arbitrarily large windows have enough candidates passing the first `4*t` lags. -/
def H1 : Prop :=
  ∀ T : ℕ, ∃ t ≥ T,
    let L := (Finset.Icc (2 ^ (2 ^ t)) (2 * 2 ^ (2 ^ t))).filter fun n : ℕ =>
      ∀ m ∈ Finset.range n, n - m ≤ 4 * t → m + Ω m ≤ n
    2 * 2 ^ (2 ^ t - 4 * t ^ 2) < L.card

/-- In sufficiently large windows with enough short-lag candidates, at most
half of those candidates fail an intermediate-lag test. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ t ≥ T,
    let C := fun J : ℕ => (Finset.Icc (2 ^ (2 ^ t)) (2 * 2 ^ (2 ^ t))).filter fun n : ℕ =>
      ∀ m ∈ Finset.range n, n - m ≤ J → m + Ω m ≤ n
    2 * 2 ^ (2 ^ t - 4 * t ^ 2) < (C (4 * t)).card →
    2 * (C (4 * t) \ C (8 * t ^ 2)).card ≤ (C (4 * t)).card

theorem main : H1 → H2 → type_of% @Erdos413.erdos_413.variants.bigOmega := by
  intro hhead hmiddle
  have hnear : ∀ S : ℕ, ∃ t : ℕ, S ≤ t ∧
      ∃ A : Finset ℕ, A ⊆ Finset.Icc (2 ^ (2 ^ t)) (2 * 2 ^ (2 ^ t)) ∧
        2 ^ (2 ^ t - 4 * t ^ 2) < A.card ∧
        ∀ n ∈ A, ∀ m < n, n - m ≤ 8 * t ^ 2 → m + Ω m ≤ n := by
    intro S
    obtain ⟨T, hT⟩ := hmiddle
    obtain ⟨t, ht, hsize⟩ := hhead (max S (max T 1))
    change 2 * candidateThreshold t < (candidates t (4 * t)).card at hsize
    have htT : T ≤ t := (le_max_left T 1).trans ((le_max_right S (max T 1)).trans ht)
    have ht1 : 1 ≤ t := (le_max_right T 1).trans ((le_max_right S (max T 1)).trans ht)
    have hcut : 4 * t ≤ 8 * t ^ 2 := by
      have htSq : t ≤ t ^ 2 := by
        rw [pow_two]
        exact Nat.le_mul_of_pos_right _ ht1
      exact (Nat.mul_le_mul_left 4 htSq).trans (Nat.mul_le_mul_right _ (by decide))
    have hloss : 2 * (candidates t (4 * t) \ candidates t (8 * t ^ 2)).card ≤
        (candidates t (4 * t)).card := hT t htT hsize
    have hcard := Finset.card_sdiff_add_card_eq_card (candidates_mono t hcut)
    have hremaining : candidateThreshold t < (candidates t (8 * t ^ 2)).card := by omega
    refine ⟨t, (le_max_left S _).trans ht, candidates t (8 * t ^ 2),
      Finset.filter_subset _ _, hremaining, ?_⟩
    intro n hn m hm hlag
    exact (Finset.mem_filter.mp hn).2 m (Finset.mem_range.mpr hm) hlag
  refine (infinite_of_dyadic_windows (fun m => Ω m) hnear elementary_exact_moment).mono ?_
  intro n hn m hm
  change (m : ℝ) + (Ω m : ℝ) ≤ (n : ℝ)
  exact_mod_cast hn m hm

end OMA.R_Erdos413_erdos_413_variants_bigOmega_R1

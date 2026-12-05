import OMAReductions.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H4.R1 of step Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H4
-- Credit: @carterleffen

/-!
# Decomposing the multidimensional Selberg sieve evaluation into 1D Abel summation, Selberg diagonalization, and CRT/BV expansion

Reduces `Erdos687.erdos_687.variants.fgkmt.R1.H1.R1.H2.R1.H1.R1.H4` (FGKMT Sections 7-8 and
Maynard Propositions 9.1-9.2) into three self-contained pure-Mathlib hypotheses:

* `H1`: Elementary Chebyshev primorial bound, Mertens reciprocal-prime difference bound, and 1D
  layer-cake Abel summation for squarefree `K`-coprime totient sums weighted by antitone functions.
* `H2`: Multidimensional Selberg diagonalization, Mobius inversion, `phi2` approximation, and
  discrete Chebyshev product decoupling for the quadratic forms `Q_1` and `Q_2(i_0)`.
* `H3`: Chinese Remainder Theorem `W`-coprimality filter evaluation, interval AP counting,
  pointwise sieve weight bound, and Cauchy-Schwarz Bombieri-Vinogradov remainder estimate for
  `S_1` and `S_2`.

Inside `main`, we set `D_0 = floor((log x) ^ (9 / 20))`, `W = prod_{s <= D_0, s notdvd B} s`,
`K = W * B`, `alpha_s = (log x / 10) / r`, and `R = floor(exp(r * alpha_s))`, verify all numeric
and moment hypotheses of `H2` and `H3` via `H1`, choose `A = (G_W / W) * S_2 ^ r`, and propagate
all error terms inside the target `1 / U ^ 4` relative error bound.
-/

namespace OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H4_R1

open Finset Filter Real
open scoped BigOperators Classical

def H1 : Prop :=
  (∀ N : ℕ, ∏ p ∈ Nat.primesLE N, (p : ℝ) ≤ 4 ^ N) ∧
  (∀ A B : ℕ, 2 ≤ A → A ≤ B →
    ∑ p ∈ Nat.primesLE B \ Nat.primesLE A, (1 : ℝ) / p ≤
      Real.log (Real.log B) - Real.log (Real.log A) + 5) ∧
  (∀ (K D₀ : ℕ) (α_s M : ℝ) (h : ℝ → ℝ),
    2 ≤ D₀ → 0 < α_s → 0 < M → (∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K) →
    Measurable h → (∀ u, 0 ≤ h u ∧ h u ≤ 1) → AntitoneOn h (Set.Ici 0) →
    (∀ u, u < 0 ∨ M ≤ u → h u = 0) →
    let U := (Icc 1 ⌊exp (M * α_s)⌋₊).filter (fun n => Squarefree n ∧ n.Coprime K)
    let E₀ := 1 + ∑ p ∈ K.primeFactors, log p / ((p : ℝ) - 1)
    ((K.totient : ℝ) / K) * α_s * (∫ u : ℝ, h u) - 2 ≤
      ∑ n ∈ U, h (log n / α_s) / n.totient ∧
    ∑ n ∈ U, h (log n / α_s) / n.totient ≤
      (1 + 2 / (D₀ : ℝ)) * ((K.totient : ℝ) / K) * α_s * (∫ u : ℝ, h u) + 2 * (E₀ + 2) ∧
    ∀ k : ℕ, 1 ≤ k →
      ∑ n ∈ U, (log n / α_s) ^ k * h (log n / α_s) / n.totient ≤
        (1 + 2 * ((k + 1 : ℕ) : ℝ) / D₀) * ((K.totient : ℝ) / K) * α_s *
          (∫ u : ℝ, u ^ k * h u) + 2 * M ^ k * (E₀ + 2))

def H2 : Prop :=
  ∀ (r K D₀ R : ℕ) (α_s : ℝ) (g : ℝ → ℝ),
    16 ≤ r → 6 ≤ D₀ → 4 * r ^ 2 ≤ D₀ → 1 ≤ R →
    (∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K) →
    0 < α_s → R = ⌊exp ((r : ℝ) * α_s)⌋₊ →
    (∀ u, 0 ≤ g u ∧ g u ≤ 1) → AntitoneOn g (Set.Ici 0) →
    (∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0) →
    let U := (Icc 1 ⌊exp ((r : ℝ) ^ (1 / 4 : ℝ) * α_s)⌋₊).filter
      (fun n => Squarefree n ∧ n.Coprime K)
    let S2 := ∑ n ∈ U, (g (log n / α_s)) ^ 2 / n.totient
    let S1 := ∑ n ∈ U, g (log n / α_s) / n.totient
    let μ := (∑ n ∈ U, (log n / α_s) * (g (log n / α_s)) ^ 2 / n.totient) / S2
    let σ2 := (∑ n ∈ U, (log n / α_s) ^ 2 * (g (log n / α_s)) ^ 2 / n.totient) / S2
    0 < S2 → 0 < S1 → μ ≤ 1 / 3 → σ2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) →
    let D := (Fintype.piFinset (fun _ : Fin r => Icc 1 R)).filter
      (fun d => Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K ∧ ∏ i, d i ≤ R)
    let y : (Fin r → ℕ) → ℝ := fun d => ∏ i, g (log (d i) / α_s)
    let lam : (Fin r → ℕ) → ℝ := fun d =>
      (ArithmeticFunction.moebius (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
        ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / (∏ i, w i).totient
    let cp (d e : Fin r → ℕ) := ∀ i j, i ≠ j → (d i).Coprime (e j)
    |(∑ d ∈ D, ∑ e ∈ D, if cp d e then lam d * lam e / (∏ i, (d i).lcm (e i) : ℕ) else 0) -
      S2 ^ r| ≤ (20 * (r : ℝ) ^ 2 / D₀ + 20 / √(r : ℝ)) * S2 ^ r ∧
    ∀ i₀ : Fin r,
      |(∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
          if cp d e then lam d * lam e / (∏ i, (d i).lcm (e i)).totient else 0) -
        S2 ^ (r - 1) * S1 ^ 2| ≤
      (200 * (r : ℝ) ^ 2 / D₀ + 20 / √(r : ℝ)) * (S2 ^ (r - 1) * S1 ^ 2)

def H3 : Prop :=
  ∀ (r K D₀ R W B x y : ℕ) (h : Fin r → ℕ) (D : Finset (Fin r → ℕ))
    (lam : (Fin r → ℕ) → ℝ) (Λ : ℝ) (M : ℕ → ℝ),
    let M₃ := ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊
    let P := (Ioc (x / 2) x).filter Nat.Prime
    Squarefree W → W ∣ K → B ∣ K → W.Coprime B →
    (∀ s : ℕ, s.Prime → s ≤ D₀ → s ∣ K) → 2 * r ^ 2 ≤ D₀ → 1 ≤ R → R < x / 2 → D₀ < x / 2 →
    (∀ s ∈ W.primeFactors, s ≤ D₀) → 2 * r ^ 2 * x ≤ y → W * R ^ 2 ≤ M₃ →
    Function.Injective h → (∀ i, h i ≤ 2 * r ^ 2) →
    (∀ d ∈ D, (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K ∧ ∏ i, d i ≤ R) →
    0 ≤ Λ → (∀ d ∈ D, |lam d| ≤ Λ) →
    (∀ m ∈ Icc 1 M₃, m.Coprime B → ∀ a : (ZMod m)ˣ,
      |(((Ioc (x / 2) x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod m) = a)).card : ℝ) -
        (P.card : ℝ) / m.totient| ≤ M m) →
    let T := Icc (-(y : ℤ)) (y : ℤ)
    let G_W := ∏ s ∈ W.primeFactors, (s - (univ.image (fun i => (h i : ZMod s))).card)
    let cp (d e : Fin r → ℕ) := ∀ i j, i ≠ j → (d i).Coprime (e j)
    let Q1 := ∑ d ∈ D, ∑ e ∈ D, if cp d e then lam d * lam e / (∏ i, (d i).lcm (e i) : ℕ) else 0
    let Q2 (i₀ : Fin r) := ∑ d ∈ D.filter (fun d => d i₀ = 1), ∑ e ∈ D.filter (fun e => e i₀ = 1),
      if cp d e then lam d * lam e / (∏ i, (d i).lcm (e i)).totient else 0
    let E_BV := ∑ m ∈ (Icc 1 M₃).filter (fun m => m.Coprime B), M m
    ∃ w : ℕ → ℤ → ℝ,
      (∀ p ∈ P, (∀ n, 0 ≤ w p n) ∧ (∀ n, n ∉ T → w p n = 0) ∧ (∀ n, w p n ≤ ((R : ℝ) * Λ) ^ 2) ∧
        |(∑ n ∈ T, w p n) - ((G_W : ℝ) / W) * (2 * (y : ℝ) + 1) * Q1| ≤
          (W : ℝ) * (∑ d ∈ D, |lam d|) ^ 2) ∧
      (∀ q ∈ (Ioc x y).filter Nat.Prime,
        |(∑ p ∈ P, ∑ i, w p ((q : ℤ) - (h i : ℤ) * p)) -
          ((G_W : ℝ) / W.totient) * P.card * ∑ i₀, Q2 i₀| ≤
          (r : ℝ) * W * Λ ^ 2 * √((2 * (x : ℝ) / W.totient) *
            exp (18 * (r : ℝ) ^ 2 * ∑ s ∈ Nat.primesLE (R ^ 2) \ Nat.primesLE D₀, (1 : ℝ) / s) * E_BV))

section Helpers

private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    exp (-2 * t) ≤ 1 - t := by
  have h1 : 1 + 2 * t ≤ exp (2 * t) := by linarith [add_one_le_exp (2 * t)]
  have h2 : 1 ≤ (1 - t) * (1 + 2 * t) := by nlinarith
  have h3 : 1 ≤ (1 - t) * exp (2 * t) := h2.trans (mul_le_mul_of_nonneg_left h1 (by linarith))
  calc exp (-2 * t) = (exp (2 * t))⁻¹ := by rw [← exp_neg]; congr 1; ring
    _ ≤ 1 - t := by
        rw [inv_le_iff_one_le_mul₀' (exp_pos _)]
        linarith

private lemma prod_one_sub_inv_Icc (N : ℕ) (hN : 1 ≤ N) :
    ∏ k ∈ Icc 2 N, (1 - (1 : ℝ) / (k : ℝ)) = 1 / (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · simp
    · have hm1 : 1 ≤ m := by omega
      have hmem : m + 1 ∉ Icc 2 m := by simp
      have hIcc : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, prod_insert hmem, ih hm1]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      push_cast
      field_simp [hm_pos.ne', hm1_pos.ne']
      ring

private lemma prod_subset_le_of_one_le {S T : Finset ℕ} (hsub : S ⊆ T)
    (h1 : ∀ p ∈ T, 1 ≤ p) :
    ∏ p ∈ S, (p : ℝ) ≤ ∏ p ∈ T, (p : ℝ) := by
  have hdvd : (∏ p ∈ S, p) ∣ (∏ p ∈ T, p) := prod_dvd_prod_of_subset S T id hsub
  have hpos : 0 < ∏ p ∈ T, p := prod_pos fun p hp => Nat.lt_of_lt_of_le Nat.zero_lt_one (h1 p hp)
  have hnat : ∏ p ∈ S, p ≤ ∏ p ∈ T, p := Nat.le_of_dvd hpos hdvd
  rw [← Nat.cast_prod, ← Nat.cast_prod]
  exact_mod_cast hnat

private lemma totient_div_ge_inv_of_le {W D₀ : ℕ} (hW : 1 ≤ W) (hD : 1 ≤ D₀)
    (hW_le : ∀ s ∈ W.primeFactors, s ≤ D₀) :
    1 / (D₀ : ℝ) ≤ (W.totient : ℝ) / (W : ℝ) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have htot_eq : (W.totient : ℝ) / (W : ℝ) = ∏ p ∈ W.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    have hcast : ((W.totient : ℕ) : ℝ) = (W : ℝ) * ∏ p ∈ W.primeFactors, (1 - (p : ℝ)⁻¹) := by
      have hrat := Nat.totient_eq_mul_prod_factors W
      -- Wait: Nat.totient_eq_mul_prod_factors is in ℚ! Map ℚ → ℝ via Rat.cast!
      have hq := congrArg (fun q : ℚ => (q : ℝ)) hrat
      push_cast at hq
      simpa [one_div] using hq
    rw [hcast, mul_div_cancel_left₀ _ hW_pos.ne']
    apply prod_congr rfl; intro p _; rw [one_div]
  rw [htot_eq, ← prod_one_sub_inv_Icc D₀ hD]
  have hsub : W.primeFactors ⊆ Icc 2 D₀ := fun p hp =>
    mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le, hW_le p hp⟩
  have hsplit := prod_sdiff hsub (f := fun k : ℕ => 1 - (1 : ℝ) / (k : ℝ))
  rw [← hsplit]
  have hle1 : ∏ x ∈ Icc 2 D₀ \ W.primeFactors, (1 - (1 : ℝ) / (x : ℝ)) ≤ 1 := by
    apply prod_le_one
    · intro k hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp (mem_sdiff.mp hk).1).1
      have : (1 : ℝ) / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    · intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by have := (mem_Icc.mp (mem_sdiff.mp hk).1).1; omega : 0 < k)
      have : (0 : ℝ) ≤ (1 : ℝ) / (k : ℝ) := by positivity
      linarith
  have hnn : 0 ≤ ∏ p ∈ W.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    apply prod_nonneg; intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have : (1 : ℝ) / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  calc (∏ x ∈ Icc 2 D₀ \ W.primeFactors, (1 - (1 : ℝ) / (x : ℝ))) *
          ∏ p ∈ W.primeFactors, (1 - (1 : ℝ) / (p : ℝ))
      ≤ 1 * ∏ p ∈ W.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := mul_le_mul_of_nonneg_right hle1 hnn
    _ = ∏ p ∈ W.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := one_mul _

private lemma prod_primes_squarefree_and_props {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) ∧ (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    have hpp := hS p (mem_insert_self p s)
    have hs := ih (fun q hq => hS q (mem_insert_of_mem hq))
    have hcop : p.Coprime (∏ q ∈ s, q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hqs
      exact (Nat.coprime_primes hpp (hS q (mem_insert_of_mem hqs))).mpr (fun heq => hps (heq ▸ hqs))
    rw [prod_insert hps]
    refine ⟨Nat.squarefree_mul_iff.mpr ⟨hcop, hpp.squarefree, hs.1⟩, ?_⟩
    rw [Nat.primeFactors_mul hpp.ne_zero hs.1.ne_zero, hpp.primeFactors, hs.2]
    simp

private lemma sum_log_div_pred_K_le {W B D₀ : ℕ} {U : ℝ}
    (hH1_2 : ∀ A B : ℕ, 2 ≤ A → A ≤ B →
      ∑ p ∈ Nat.primesLE B \ Nat.primesLE A, (1 : ℝ) / p ≤
        log (log B) - log (log A) + 5)
    (hD2 : 2 ≤ D₀) (hU10 : 10 ≤ U) (hlogD_le : log (D₀ : ℝ) ≤ U)
    (hW_sqf : Squarefree W) (hW_le : ∀ s ∈ W.primeFactors, s ≤ D₀)
    (hB : B = 1 ∨ B.Prime) :
    1 + ∑ p ∈ (W * B).primeFactors, log (p : ℝ) / ((p : ℝ) - 1) ≤ 4 * U ^ 2 + 2 := by
  have hB0 : B ≠ 0 := by rcases hB with rfl | hBp; exact one_ne_zero; exact hBp.ne_zero
  have hpf_sub : (W * B).primeFactors ⊆ Nat.primesLE D₀ ∪ B.primeFactors := by
    intro p hp
    rw [Nat.primeFactors_mul hW_sqf.ne_zero hB0, mem_union] at hp
    rw [mem_union]
    rcases hp with hW | hBp
    · left; exact Nat.mem_primesLE.mpr ⟨hW_le p hW, Nat.prime_of_mem_primeFactors hW⟩
    · right; exact hBp
  have hterm_nn : ∀ p : ℕ, p.Prime → 0 ≤ log (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact div_nonneg (log_nonneg (by linarith)) (by linarith)
  have hsum_le : ∑ p ∈ (W * B).primeFactors, log (p : ℝ) / ((p : ℝ) - 1) ≤
      (∑ p ∈ Nat.primesLE D₀, log (p : ℝ) / ((p : ℝ) - 1)) +
        ∑ p ∈ B.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) := by
    have h1 : ∑ p ∈ (W * B).primeFactors, log (p : ℝ) / ((p : ℝ) - 1) ≤
        ∑ p ∈ Nat.primesLE D₀ ∪ B.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) :=
      sum_le_sum_of_subset_of_nonneg hpf_sub fun p hp _ => by
        rw [mem_union] at hp
        rcases hp with h1 | h2
        · exact hterm_nn p (Nat.mem_primesLE.mp h1).2
        · exact hterm_nn p (Nat.prime_of_mem_primeFactors h2)
    have h2 := sum_union_inter (s₁ := Nat.primesLE D₀) (s₂ := B.primeFactors)
      (f := fun p : ℕ => log (p : ℝ) / ((p : ℝ) - 1))
    have h3 : 0 ≤ ∑ p ∈ Nat.primesLE D₀ ∩ B.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) :=
      sum_nonneg fun p hp => hterm_nn p (Nat.mem_primesLE.mp (mem_inter.mp hp).1).2
    linarith
  have hB_term : ∑ p ∈ B.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
    rcases hB with rfl | hBp
    · simp
    · rw [hBp.primeFactors, sum_singleton]
      have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hBp.two_le
      rw [div_le_one (by linarith)]
      exact log_le_sub_one_of_pos (by linarith)
  have hD_term : ∑ p ∈ Nat.primesLE D₀, log (p : ℝ) / ((p : ℝ) - 1) ≤ 2 * U * (U + 7) := by
    have hpt : ∀ p ∈ Nat.primesLE D₀, log (p : ℝ) / ((p : ℝ) - 1) ≤ 2 * U * ((1 : ℝ) / (p : ℝ)) := by
      intro p hp
      have hpp := (Nat.mem_primesLE.mp hp).2
      have hp_le := (Nat.mem_primesLE.mp hp).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hlogp : log (p : ℝ) ≤ U := (log_le_log (by linarith) (by exact_mod_cast hp_le)).trans hlogD_le
      have h1 : log (p : ℝ) / ((p : ℝ) - 1) ≤ U / ((p : ℝ) - 1) :=
        div_le_div_of_nonneg_right hlogp (by linarith)
      have h2 : U / ((p : ℝ) - 1) ≤ 2 * U * ((1 : ℝ) / (p : ℝ)) := by
        rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      exact h1.trans h2
    have hprimes2 : Nat.primesLE 2 = {2} := by
      ext p; simp only [Nat.mem_primesLE, mem_singleton]
      constructor
      · rintro ⟨hle, hpp⟩; have := hpp.two_le; omega
      · rintro rfl; exact ⟨le_rfl, Nat.prime_two⟩
    have hsplit : ∑ p ∈ Nat.primesLE D₀, (1 : ℝ) / (p : ℝ) =
        (1 : ℝ) / 2 + ∑ p ∈ Nat.primesLE D₀ \ Nat.primesLE 2, (1 : ℝ) / (p : ℝ) := by
      have hsub : Nat.primesLE 2 ⊆ Nat.primesLE D₀ := fun p hp =>
        Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans hD2, (Nat.mem_primesLE.mp hp).2⟩
      rw [← sum_sdiff hsub, hprimes2, sum_singleton, add_comm]
      norm_num
    have hmert := hH1_2 2 D₀ le_rfl hD2
    have hloglog2 : -(1 : ℝ) ≤ log (log (2 : ℝ)) := by
      have h1 : (1 / 2 : ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
      have h2 : exp (-1 : ℝ) ≤ 1 / 2 := by
        have h3 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
        rw [exp_neg, inv_le_comm₀ (exp_pos 1) (by norm_num)]
        norm_num; exact h3
      rw [← exp_le_exp, exp_log (by linarith)]
      linarith
    have hloglogD : log (log (D₀ : ℝ)) ≤ U := by
      have hlogD_pos : 0 < log (D₀ : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < D₀))
      calc log (log (D₀ : ℝ)) ≤ log (D₀ : ℝ) - 1 := log_le_sub_one_of_pos hlogD_pos
        _ ≤ U := by linarith
    have hinv_le : ∑ p ∈ Nat.primesLE D₀, (1 : ℝ) / (p : ℝ) ≤ U + 7 := by
      rw [hsplit]; norm_num at hmert ⊢; linarith
    calc ∑ p ∈ Nat.primesLE D₀, log (p : ℝ) / ((p : ℝ) - 1)
        ≤ ∑ p ∈ Nat.primesLE D₀, 2 * U * ((1 : ℝ) / (p : ℝ)) := sum_le_sum hpt
      _ = 2 * U * ∑ p ∈ Nat.primesLE D₀, (1 : ℝ) / (p : ℝ) := (mul_sum _ _ _).symm
      _ ≤ 2 * U * (U + 7) := mul_le_mul_of_nonneg_left hinv_le (by linarith)
  nlinarith

private lemma G_W_div_W_ge {r W D₀ : ℕ} {U : ℝ}
    (hH1_1 : ∀ N : ℕ, ∏ p ∈ Nat.primesLE N, (p : ℝ) ≤ 4 ^ N)
    (hH1_2 : ∀ A B : ℕ, 2 ≤ A → A ≤ B →
      ∑ p ∈ Nat.primesLE B \ Nat.primesLE A, (1 : ℝ) / p ≤
        log (log B) - log (log A) + 5)
    (hr16 : 16 ≤ r) (h2r2 : 2 * r ^ 2 ≤ D₀) (hlogD_le : log (D₀ : ℝ) ≤ U)
    (hW_sqf : Squarefree W) (hW_le : ∀ s ∈ W.primeFactors, s ≤ D₀)
    (h : Fin r → ℕ) (hh : ∀ i, (h i).Prime ∧ r < h i ∧ h i ≤ 2 * r ^ 2) :
    let G_W := ∏ s ∈ W.primeFactors, (s - (univ.image (fun i => (h i : ZMod s))).card)
    exp (-3 * (r : ℝ) ^ 2 - 2 * (r : ℝ) * (U + 5)) ≤ (G_W : ℝ) / (W : ℝ) := by
  intro G_W
  have hW_eq : W = ∏ s ∈ W.primeFactors, s := by
    have h1 := Nat.prod_factorization_pow_eq_self hW_sqf.ne_zero
    rw [Finsupp.prod, Nat.support_factorization] at h1
    conv_lhs => rw [← h1]
    apply prod_congr rfl; intro s hs
    have hsp := Nat.prime_of_mem_primeFactors hs
    have hle1 : W.factorization s ≤ 1 := by
      by_contra hgt
      have h2 : s ^ 2 ∣ W := (hsp.pow_dvd_iff_le_factorization hW_sqf.ne_zero).mpr (by omega)
      exact hsp.not_isUnit (hW_sqf s (by rwa [sq] at h2))
    have hge1 : 1 ≤ W.factorization s := (hsp.dvd_iff_one_le_factorization hW_sqf.ne_zero).mp (Nat.dvd_of_mem_primeFactors hs)
    rw [show W.factorization s = 1 by omega, pow_one]
  have hfrac_eq : (G_W : ℝ) / (W : ℝ) =
      ∏ s ∈ W.primeFactors, ((s - (univ.image (fun i => (h i : ZMod s))).card : ℕ) : ℝ) / (s : ℝ) := by
    dsimp only [G_W]
    conv_lhs => arg 2; rw [hW_eq]
    rw [Nat.cast_prod, Nat.cast_prod, prod_div_distrib]
  rw [hfrac_eq]
  -- Split W.primeFactors into S_small (s <= 2*r^2) and S_big (2*r^2 < s)
  set S_small := W.primeFactors.filter (fun s => s ≤ 2 * r ^ 2)
  set S_big := W.primeFactors.filter (fun s => ¬ s ≤ 2 * r ^ 2)
  rw [← prod_filter_mul_prod_filter_not W.primeFactors (fun s => s ≤ 2 * r ^ 2)]
  -- For every s ∈ W.primeFactors, ω_H(s) < s!
  have hlt_s : ∀ s ∈ W.primeFactors, (univ.image (fun i => (h i : ZMod s))).card < s := by
    intro s hs
    have hsp := Nat.prime_of_mem_primeFactors hs
    have : NeZero s := ⟨hsp.ne_zero⟩
    by_cases hsr : s ≤ r
    · have h0_not : (0 : ZMod s) ∉ univ.image (fun i => (h i : ZMod s)) := by
        rw [mem_image]; rintro ⟨i, _, hi0⟩
        have hsdvd : s ∣ h i := (ZMod.natCast_eq_zero_iff (h i) s).mp hi0
        have := ((hh i).1.eq_one_or_self_of_dvd s hsdvd).resolve_left hsp.ne_one
        have := (hh i).2.1
        omega
      have hsub : univ.image (fun i => (h i : ZMod s)) ⊆ (univ : Finset (ZMod s)).erase 0 :=
        fun x hx => mem_erase.mpr ⟨fun h0 => h0_not (h0 ▸ hx), mem_univ x⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card s] at hle
      have := hsp.pos; omega
    · have hle : (univ.image (fun i => (h i : ZMod s))).card ≤ r := by
        calc _ ≤ (univ : Finset (Fin r)).card := card_image_le
          _ = r := by simp
      omega
  have hsmall_ge : exp (-3 * (r : ℝ) ^ 2) ≤
      ∏ s ∈ S_small, ((s - (univ.image (fun i => (h i : ZMod s))).card : ℕ) : ℝ) / (s : ℝ) := by
    have h1 : ∏ s ∈ S_small, (1 : ℝ) / (s : ℝ) ≤
        ∏ s ∈ S_small, ((s - (univ.image (fun i => (h i : ZMod s))).card : ℕ) : ℝ) / (s : ℝ) := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro s hs
      have hge1 : 1 ≤ s - (univ.image (fun i => (h i : ZMod s))).card := by
        have := hlt_s s (mem_filter.mp hs).1; omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast hge1) (Nat.cast_nonneg s)
    have hS_sub : S_small ⊆ Nat.primesLE (2 * r ^ 2) := fun s hs =>
      Nat.mem_primesLE.mpr ⟨(mem_filter.mp hs).2, Nat.prime_of_mem_primeFactors (mem_filter.mp hs).1⟩
    have hprod_le : ∏ s ∈ S_small, (s : ℝ) ≤ (4 : ℝ) ^ (2 * r ^ 2) := by
      have hle1 : ∏ s ∈ S_small, (s : ℝ) ≤ ∏ s ∈ Nat.primesLE (2 * r ^ 2), (s : ℝ) :=
        prod_subset_le_of_one_le hS_sub fun s hs => (Nat.mem_primesLE.mp hs).2.one_lt.le
      exact hle1.trans (hH1_1 (2 * r ^ 2))
    have hprod_pos : 0 < ∏ s ∈ S_small, (s : ℝ) := prod_pos fun s hs => by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hs).1).pos
    have h4_le_exp : (4 : ℝ) ^ (2 * r ^ 2) ≤ exp (3 * (r : ℝ) ^ 2) := by
      have hlog4 : log (4 : ℝ) ≤ 3 / 2 := by
        have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [h4, log_pow]
        push_cast
        linarith [Real.log_two_lt_d9]
      calc (4 : ℝ) ^ (2 * r ^ 2) = exp (((2 * r ^ 2 : ℕ) : ℝ) * log 4) := by
            rw [← rpow_natCast, rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
        _ ≤ exp (3 * (r : ℝ) ^ 2) := by
            apply exp_le_exp.mpr; push_cast; nlinarith [sq_nonneg (r : ℝ)]
    have hinv_ge : exp (-3 * (r : ℝ) ^ 2) ≤ ∏ s ∈ S_small, (1 : ℝ) / (s : ℝ) := by
      rw [prod_div_distrib, prod_const_one, show -3 * (r : ℝ) ^ 2 = -(3 * (r : ℝ) ^ 2) by ring, exp_neg,
        one_div, inv_le_inv₀ (exp_pos _) hprod_pos]
      exact hprod_le.trans h4_le_exp
    exact hinv_ge.trans h1
  have hbig_ge : exp (-2 * (r : ℝ) * (U + 5)) ≤
      ∏ s ∈ S_big, ((s - (univ.image (fun i => (h i : ZMod s))).card : ℕ) : ℝ) / (s : ℝ) := by
    have hpt : ∀ s ∈ S_big, exp (-2 * ((r : ℝ) / (s : ℝ))) ≤
        ((s - (univ.image (fun i => (h i : ZMod s))).card : ℕ) : ℝ) / (s : ℝ) := by
      intro s hs
      have hsp := Nat.prime_of_mem_primeFactors (mem_filter.mp hs).1
      have hs_gt : 2 * r ^ 2 < s := by have := (mem_filter.mp hs).2; omega
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hsp.pos
      have hω_le : (univ.image (fun i => (h i : ZMod s))).card ≤ r := by
        calc _ ≤ (univ : Finset (Fin r)).card := card_image_le
          _ = r := by simp
      have hsub_ge : 1 - (r : ℝ) / (s : ℝ) ≤
          ((s - (univ.image (fun i => (h i : ZMod s))).card : ℕ) : ℝ) / (s : ℝ) := by
        have hlt := hlt_s s (mem_filter.mp hs).1
        rw [Nat.cast_sub hlt.le, sub_div, div_self hs_pos.ne']
        have : ((univ.image (fun i => (h i : ZMod s))).card : ℝ) / (s : ℝ) ≤ (r : ℝ) / (s : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hω_le) hs_pos.le
        linarith
      have hle_half : (r : ℝ) / (s : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ hs_pos]
        have hs_r : 2 * (r : ℝ) ^ 2 ≤ (s : ℝ) := by exact_mod_cast hs_gt.le
        have hr_r : (16 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr16
        nlinarith
      exact (exp_neg_two_mul_le_one_sub (by positivity) hle_half).trans hsub_ge
    have hS_sub : S_big ⊆ Nat.primesLE D₀ \ Nat.primesLE (2 * r ^ 2) := by
      intro s hs
      have hsp := Nat.prime_of_mem_primeFactors (mem_filter.mp hs).1
      have hs_le := hW_le s (mem_filter.mp hs).1
      have hs_gt : 2 * r ^ 2 < s := by have := (mem_filter.mp hs).2; omega
      rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
      exact ⟨⟨hs_le, hsp⟩, fun h => by omega⟩
    have hmert := hH1_2 (2 * r ^ 2) D₀ (by nlinarith) h2r2
    have hloglog2r2 : 0 ≤ log (log ((2 * r ^ 2 : ℕ) : ℝ)) := by
      apply log_nonneg
      rw [le_log_iff_exp_le (by positivity)]
      have h1 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (3 : ℝ) ≤ ((2 * r ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by nlinarith : 3 ≤ 2 * r ^ 2)
      linarith
    have hloglogD : log (log (D₀ : ℝ)) ≤ U := by
      have hD_gt1 : 1 < D₀ := by nlinarith
      have hlogD_pos : 0 < log (D₀ : ℝ) := log_pos (by exact_mod_cast hD_gt1)
      calc log (log (D₀ : ℝ)) ≤ log (D₀ : ℝ) - 1 := log_le_sub_one_of_pos hlogD_pos
        _ ≤ U := by linarith
    have hsum_le : ∑ s ∈ S_big, (1 : ℝ) / (s : ℝ) ≤ U + 5 := by
      have h1 : ∑ s ∈ S_big, (1 : ℝ) / (s : ℝ) ≤ ∑ s ∈ Nat.primesLE D₀ \ Nat.primesLE (2 * r ^ 2), (1 : ℝ) / (s : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => by positivity
      linarith
    have hexp_eq : ∏ s ∈ S_big, exp (-2 * ((r : ℝ) / (s : ℝ))) =
        exp (-2 * (r : ℝ) * ∑ s ∈ S_big, (1 : ℝ) / (s : ℝ)) := by
      rw [← exp_sum, mul_sum]
      congr 1; apply sum_congr rfl; intro s _; ring
    calc exp (-2 * (r : ℝ) * (U + 5))
        ≤ exp (-2 * (r : ℝ) * ∑ s ∈ S_big, (1 : ℝ) / (s : ℝ)) := by
            apply exp_le_exp.mpr; nlinarith [Nat.cast_nonneg (α := ℝ) r]
      _ = ∏ s ∈ S_big, exp (-2 * ((r : ℝ) / (s : ℝ))) := hexp_eq.symm
      _ ≤ ∏ s ∈ S_big, ((s - (univ.image (fun i => (h i : ZMod s))).card : ℕ) : ℝ) / (s : ℝ) :=
            prod_le_prod (fun _ _ => (exp_pos _).le) hpt
  calc exp (-3 * (r : ℝ) ^ 2 - 2 * (r : ℝ) * (U + 5))
      = exp (-3 * (r : ℝ) ^ 2) * exp (-2 * (r : ℝ) * (U + 5)) := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul hsmall_ge hbig_ge (exp_pos _).le
          (prod_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

private lemma lam_and_D_bounds {r K D₀ R : ℕ} {α_s L U : ℝ} {g : ℝ → ℝ}
    (hH1_2 : ∀ A B : ℕ, 2 ≤ A → A ≤ B →
      ∑ p ∈ Nat.primesLE B \ Nat.primesLE A, (1 : ℝ) / p ≤
        log (log B) - log (log A) + 5)
    (hH1_3 : ∀ (K D₀ : ℕ) (α_s M : ℝ) (h : ℝ → ℝ),
      2 ≤ D₀ → 0 < α_s → 0 < M → (∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K) →
      Measurable h → (∀ u, 0 ≤ h u ∧ h u ≤ 1) → AntitoneOn h (Set.Ici 0) →
      (∀ u, u < 0 ∨ M ≤ u → h u = 0) →
      let U_s := (Icc 1 ⌊exp (M * α_s)⌋₊).filter (fun n => Squarefree n ∧ n.Coprime K)
      let E₀ := 1 + ∑ p ∈ K.primeFactors, log p / ((p : ℝ) - 1)
      ((K.totient : ℝ) / K) * α_s * (∫ u : ℝ, h u) - 2 ≤
        ∑ n ∈ U_s, h (log n / α_s) / n.totient ∧
      ∑ n ∈ U_s, h (log n / α_s) / n.totient ≤
        (1 + 2 / (D₀ : ℝ)) * ((K.totient : ℝ) / K) * α_s * (∫ u : ℝ, h u) + 2 * (E₀ + 2) ∧
      ∀ k : ℕ, 1 ≤ k →
        ∑ n ∈ U_s, (log n / α_s) ^ k * h (log n / α_s) / n.totient ≤
          (1 + 2 * ((k + 1 : ℕ) : ℝ) / D₀) * ((K.totient : ℝ) / K) * α_s *
            (∫ u : ℝ, u ^ k * h u) + 2 * M ^ k * (E₀ + 2))
    (hr16 : 16 ≤ r) (hD6 : 6 ≤ D₀) (hD_le_R : D₀ ≤ R)
    (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    (hα : 0 < α_s) (hR_eq : R = ⌊exp ((r : ℝ) * α_s)⌋₊)
    (hrα_eq : (r : ℝ) * α_s = L / 10)
    (hU10 : 10 ≤ U) (hL_eq : log L = U) (hL1000 : 1000 ≤ L)
    (hE0_le : 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) ≤ 4 * U ^ 2 + 2)
    (hU2_le : 8 * U ^ 2 + 8 ≤ L / 2)
    (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1) :
    let D := (Fintype.piFinset (fun _ : Fin r => Icc 1 R)).filter
      (fun d => Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K ∧ ∏ i, d i ≤ R)
    let y : (Fin r → ℕ) → ℝ := fun d => ∏ i, g (log (d i) / α_s)
    let lam : (Fin r → ℕ) → ℝ := fun d =>
      (ArithmeticFunction.moebius (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
        ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / (∏ i, w i).totient
    (∀ d ∈ D, |lam d| ≤ exp (2 * (U + 5) + (r : ℝ) * U)) ∧
    ∑ d ∈ D, |lam d| ≤ (R : ℝ) * exp (2 * (U + 5) + 2 * (r : ℝ) * U) := by
  intro D y lam
  set S_sqf := (Icc 1 R).filter (fun n => Squarefree n ∧ n.Coprime K)
  -- Step 1: Bound ∑ n ∈ S_sqf, 1 / φ(n) ≤ L using H1_3 on 1_{[0, r+1)}!
  have hS_sqf_le_L : ∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ) ≤ L := by
    let M1 : ℝ := (r : ℝ) + 1
    let h1 : ℝ → ℝ := Set.indicator (Set.Ico (0 : ℝ) M1) (fun _ => (1 : ℝ))
    have hM1_pos : 0 < M1 := by positivity
    have hh1_meas : Measurable h1 := measurable_const.indicator measurableSet_Ico
    have hh1_01 : ∀ u, 0 ≤ h1 u ∧ h1 u ≤ 1 := fun u => by
      dsimp only [h1, Set.indicator]; split_ifs <;> norm_num
    have hh1_anti : AntitoneOn h1 (Set.Ici 0) := by
      intro a ha b hb hab
      dsimp only [h1, Set.indicator, Set.mem_Ico]
      by_cases hbM : b < M1
      · rw [if_pos ⟨hb, hbM⟩, if_pos ⟨ha, hab.trans_lt hbM⟩]
      · rw [if_neg (fun h => hbM h.2)]; split_ifs <;> norm_num
    have hh1_supp : ∀ u, u < 0 ∨ M1 ≤ u → h1 u = 0 := fun u hu => by
      dsimp only [h1, Set.indicator, Set.mem_Ico]
      rw [if_neg]; rintro ⟨h0, hM⟩; rcases hu with h | h <;> linarith
    have hint1 : ∫ u : ℝ, h1 u = M1 := by
      dsimp only [h1]
      rw [MeasureTheory.integral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const,
        smul_eq_mul, mul_one, Real.volume_real_Ico_of_le hM1_pos.le, sub_zero]
    have hbd := (hH1_3 K D₀ α_s M1 h1 (by omega) hα hM1_pos hK_primes hh1_meas hh1_01 hh1_anti hh1_supp).2.1
    rw [hint1] at hbd
    have hR_le_M1 : R ≤ ⌊exp (M1 * α_s)⌋₊ := by
      rw [hR_eq]; apply Nat.floor_mono; apply exp_le_exp.mpr
      dsimp only [M1]; nlinarith
    have hsub : S_sqf ⊆ (Icc 1 ⌊exp (M1 * α_s)⌋₊).filter (fun n => Squarefree n ∧ n.Coprime K) := by
      intro n hn
      rw [mem_filter, mem_Icc] at hn ⊢
      exact ⟨⟨hn.1.1, hn.1.2.trans hR_le_M1⟩, hn.2⟩
    have hsum_le : ∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ) ≤
        ∑ n ∈ (Icc 1 ⌊exp (M1 * α_s)⌋₊).filter (fun n => Squarefree n ∧ n.Coprime K),
          h1 (log n / α_s) / n.totient := by
      have hterm : ∀ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ) = h1 (log n / α_s) / n.totient := by
        intro n hn
        have hnI := mem_Icc.mp (mem_filter.mp hn).1
        have hnn : 0 ≤ log (n : ℝ) / α_s := div_nonneg (log_nonneg (by exact_mod_cast hnI.1)) hα.le
        have hlt : log (n : ℝ) / α_s < M1 := by
          have hn_le : (n : ℝ) ≤ exp ((r : ℝ) * α_s) := by
            have h1 : (n : ℝ) ≤ (R : ℝ) := by exact_mod_cast hnI.2
            rw [hR_eq] at h1
            exact h1.trans (Nat.floor_le (exp_nonneg _))
          have hlog_le : log (n : ℝ) / α_s ≤ (r : ℝ) := by
            rw [div_le_iff₀ hα]
            exact (log_le_iff_le_exp (by exact_mod_cast hnI.1)).mpr hn_le
          dsimp only [M1]; linarith
        dsimp only [h1, Set.indicator, Set.mem_Ico]
        rw [if_pos ⟨hnn, hlt⟩]
      rw [sum_congr rfl hterm]
      exact sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => div_nonneg (hh1_01 _).1 (Nat.cast_nonneg _)
    have hKfrac_le1 : (K.totient : ℝ) / (K : ℝ) ≤ 1 := by
      by_cases hK0 : K = 0
      · simp [hK0]
      · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hK0)]
        exact_mod_cast Nat.totient_le K
    have hD_le : 1 + 2 / (D₀ : ℝ) ≤ 2 := by
      have : (2 : ℝ) / (D₀ : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (by omega : 0 < D₀))]
        exact_mod_cast (by omega : 2 ≤ D₀)
      linarith
    have hM1α : α_s * M1 ≤ L / 5 := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      have hα_le : α_s ≤ L / 10 := by
        have h1 : α_s ≤ (r : ℝ) * α_s := le_mul_of_one_le_left hα.le hr1
        linarith
      dsimp only [M1]; nlinarith
    have hmain_le : (1 + 2 / (D₀ : ℝ)) * ((K.totient : ℝ) / (K : ℝ)) * α_s * M1 ≤ L / 2 := by
      have h1 : ((K.totient : ℝ) / (K : ℝ)) * (α_s * M1) ≤ 1 * (L / 5) :=
        mul_le_mul hKfrac_le1 hM1α (by positivity) (by positivity)
      rw [one_mul] at h1
      have h2 : (1 + 2 / (D₀ : ℝ)) * (((K.totient : ℝ) / (K : ℝ)) * (α_s * M1)) ≤ 2 * (L / 5) :=
        mul_le_mul hD_le h1 (by positivity) (by positivity)
      linarith [show (1 + 2 / (D₀ : ℝ)) * ((K.totient : ℝ) / (K : ℝ)) * α_s * M1 =
        (1 + 2 / (D₀ : ℝ)) * (((K.totient : ℝ) / (K : ℝ)) * (α_s * M1)) by ring]
    linarith
  have hS_sqf_pow : (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r ≤ exp ((r : ℝ) * U) := by
    have hL_eq_exp : L = exp U := by rw [← hL_eq, exp_log (by linarith)]
    calc (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r
        ≤ L ^ r := pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hS_sqf_le_L r
      _ = (exp U) ^ r := by rw [hL_eq_exp]
      _ = exp ((r : ℝ) * U) := (exp_nat_mul U r).symm
  -- Helper: totient of product of squarefree tuple = product of totients
  have htot_prod : ∀ {f : Fin r → ℕ}, (∀ i, 1 ≤ f i) → Squarefree (∏ i, f i) →
      (∏ i, f i).totient = ∏ i, (f i).totient := by
    intro f _ hsq
    have hcop : ∀ i j : Fin r, i ≠ j → (f i).Coprime (f j) := by
      intro i j hij
      have hdvd : f i * f j ∣ ∏ k, f k := by
        rw [← prod_pair hij]; exact prod_dvd_prod_of_subset _ _ f (subset_univ _)
      exact (Nat.squarefree_mul_iff.mp (hsq.squarefree_of_dvd hdvd)).1
    have haux : ∀ s : Finset (Fin r), (∏ i ∈ s, f i).totient = ∏ i ∈ s, (f i).totient := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [prod_insert hi, prod_insert hi, Nat.totient_mul
          (Nat.coprime_prod_right_iff.mpr fun j hj => hcop i j (fun heq => hi (heq ▸ hj))), ih]
    exact haux univ
  -- Step 2: Bound |lam d| for every d ∈ D!
  have hlam_bd : ∀ d ∈ D, |lam d| ≤ exp (2 * (U + 5) + (r : ℝ) * U) := by
    intro d hd
    have hdf := mem_filter.mp hd
    have hd_pos : ∀ i, 1 ≤ d i := fun i => (mem_Icc.mp ((Fintype.mem_piFinset.mp hdf.1) i)).1
    have hd_sqf : Squarefree (∏ i, d i) := hdf.2.1
    have hd_cop : (∏ i, d i).Coprime K := hdf.2.2.1
    have hd_le : ∏ i, d i ≤ R := hdf.2.2.2
    -- |μ(∏ d)| ≤ 1 and y w ≥ 0
    have hμ_le : |(ArithmeticFunction.moebius (∏ i, d i) : ℝ)| ≤ 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sqf]
      push_cast
      rw [abs_pow, abs_neg, abs_one, one_pow]
    have hsum_nn : 0 ≤ ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ) :=
      sum_nonneg fun w _ => div_nonneg (prod_nonneg fun _ _ => (hg01 _).1) (Nat.cast_nonneg _)
    -- Ratio (∏ d) / φ(∏ d) ≤ exp(2 * (U + 5))!
    have hratio : ((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ) ≤ exp (2 * (U + 5)) := by
      let m := ∏ i, d i
      have hm_pos : 0 < m := prod_pos fun i _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (hd_pos i)
      have hm_eq : (m : ℝ) / (m.totient : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
        have hq := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors m)
        push_cast at hq
        have hprod_ne : ∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹) ≠ 0 :=
          prod_ne_zero_iff.mpr fun p hp => by
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            have : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
            linarith
        have htot_pos : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm_pos
        have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
        rw [hq, div_mul_eq_div_div, div_self hm_rpos.ne', one_div, ← prod_inv_distrib]
        apply prod_congr rfl; intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
      rw [hm_eq]
      have hpf_sub : m.primeFactors ⊆ Nat.primesLE R \ Nat.primesLE D₀ := by
        intro p hp
        have hpp := Nat.prime_of_mem_primeFactors hp
        have hpdvd := Nat.dvd_of_mem_primeFactors hp
        have hp_le : p ≤ R := (Nat.le_of_dvd hm_pos hpdvd).trans hd_le
        have hp_gt : D₀ < p := by
          by_contra hle
          have := Nat.dvd_gcd hpdvd (hK_primes p hpp (by omega))
          rw [hd_cop.gcd_eq_one] at this; exact hpp.not_dvd_one this
        rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
        exact ⟨⟨hp_le, hpp⟩, fun h => by omega⟩
      have hpt_exp : ∀ p ∈ m.primeFactors, (p : ℝ) / ((p : ℝ) - 1) ≤ exp (2 * ((1 : ℝ) / (p : ℝ))) := by
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have h1 : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 2 * ((1 : ℝ) / (p : ℝ)) := by
          rw [div_le_iff₀ (by linarith)]
          have h2 : (1 + 2 * ((1 : ℝ) / (p : ℝ))) * ((p : ℝ) - 1) = (p : ℝ) + 1 - 2 / (p : ℝ) := by
            field_simp [show (p : ℝ) ≠ 0 by linarith]; ring
          have h3 : 2 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          linarith
        exact h1.trans (by linarith [add_one_le_exp (2 * ((1 : ℝ) / (p : ℝ)))])
      have hmert := hH1_2 D₀ R (by omega) hD_le_R
      have hloglogR : log (log (R : ℝ)) ≤ U := by
        have hR_le_exp : (R : ℝ) ≤ exp (L / 10) := by
          rw [hR_eq, hrα_eq]; exact Nat.floor_le (exp_nonneg _)
        have hlogR_le : log (R : ℝ) ≤ L := by
          have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (by omega : 0 < R)
          calc log (R : ℝ) ≤ L / 10 := (log_le_iff_le_exp hR_pos).mpr hR_le_exp
            _ ≤ L := by linarith
        by_cases hlogR_pos : 0 < log (R : ℝ)
        · calc log (log (R : ℝ)) ≤ log L := log_le_log hlogR_pos hlogR_le
            _ = U := hL_eq
        · have hlogR0 : log (log (R : ℝ)) ≤ 0 := by
            have : log (R : ℝ) = 0 := le_antisymm (not_lt.mp hlogR_pos) (log_nonneg (by exact_mod_cast (by omega : 1 ≤ R)))
            rw [this, log_zero]
          linarith
      have hloglogD : 0 ≤ log (log (D₀ : ℝ)) := by
        apply log_nonneg
        rw [le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < D₀))]
        have h1 : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h2 : (3 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast (by omega : 3 ≤ D₀)
        linarith
      have hsum_m : ∑ p ∈ m.primeFactors, (1 : ℝ) / (p : ℝ) ≤ U + 5 := by
        have h1 : ∑ p ∈ m.primeFactors, (1 : ℝ) / (p : ℝ) ≤
            ∑ p ∈ Nat.primesLE R \ Nat.primesLE D₀, (1 : ℝ) / (p : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hpf_sub fun _ _ _ => by positivity
        linarith
      calc ∏ p ∈ m.primeFactors, (p : ℝ) / ((p : ℝ) - 1)
          ≤ ∏ p ∈ m.primeFactors, exp (2 * ((1 : ℝ) / (p : ℝ))) := prod_le_prod (fun p hp => by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
              exact div_nonneg (by linarith) (by linarith)) hpt_exp
        _ = exp (2 * ∑ p ∈ m.primeFactors, (1 : ℝ) / (p : ℝ)) := by rw [← exp_sum, mul_sum]
        _ ≤ exp (2 * (U + 5)) := exp_le_exp.mpr (by linarith)
    -- Bound ∑ w ∈ D.filter (d ∣ w), y w / φ(∏ w) ≤ (1 / φ(∏ d)) * (∑ n ∈ S_sqf, 1 / φ(n)) ^ r!
    have hsum_w_le : ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ) ≤
        ((1 : ℝ) / ((∏ i, d i).totient : ℝ)) * (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r := by
      have hterm_le : ∀ w ∈ D.filter (fun w => ∀ i, d i ∣ w i),
          y w / ((∏ i, w i).totient : ℝ) ≤
            ((1 : ℝ) / ((∏ i, d i).totient : ℝ)) * ∏ i : Fin r, (1 : ℝ) / ((w i / d i).totient : ℝ) := by
        intro w hw
        have hwD := (mem_filter.mp hw).1
        have hdw := (mem_filter.mp hw).2
        have hwf := mem_filter.mp hwD
        have hw_pos : ∀ i, 1 ≤ w i := fun i => (mem_Icc.mp ((Fintype.mem_piFinset.mp hwf.1) i)).1
        have hprod_eq : ∏ i, w i = (∏ i, d i) * (∏ i, (w i / d i)) := by
          rw [← prod_mul_distrib]
          exact prod_congr rfl fun i _ => (Nat.mul_div_cancel' (hdw i)).symm
        have hsq_split := Nat.squarefree_mul_iff.mp (hprod_eq ▸ hwf.2.1)
        have htot_w : (∏ i, w i).totient = (∏ i, d i).totient * ∏ i, (w i / d i).totient := by
          rw [hprod_eq, Nat.totient_mul hsq_split.1,
            htot_prod (fun i => Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one (hw_pos i)) (hdw i))
              (Nat.lt_of_lt_of_le Nat.zero_lt_one (hd_pos i))) hsq_split.2.2]
        have hy_le1 : y w ≤ 1 := prod_le_one (fun _ _ => (hg01 _).1) (fun _ _ => (hg01 _).2)
        rw [htot_w, Nat.cast_mul, Nat.cast_prod, prod_div_distrib, prod_const_one, ← mul_div_mul_comm, one_mul]
        exact div_le_div_of_nonneg_right hy_le1 (by positivity)
      have hinj : Set.InjOn (fun w : Fin r → ℕ => fun i => w i / d i)
          ((D.filter (fun w => ∀ i, d i ∣ w i) : Finset (Fin r → ℕ)) : Set (Fin r → ℕ)) := by
        intro w₁ hw₁ w₂ hw₂ heq
        rw [mem_coe, mem_filter] at hw₁ hw₂
        funext i
        have := congrFun heq i
        dsimp only at this
        rw [← Nat.mul_div_cancel' (hw₁.2 i), ← Nat.mul_div_cancel' (hw₂.2 i), this]
      have hmaps : ∀ w ∈ D.filter (fun w => ∀ i, d i ∣ w i),
          (fun i => w i / d i) ∈ Fintype.piFinset (fun _ : Fin r => S_sqf) := by
        intro w hw
        have hwf := mem_filter.mp (mem_filter.mp hw).1
        have hdw := (mem_filter.mp hw).2
        refine Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_Icc.mpr ?_, ?_, ?_⟩
        · have hwI := mem_Icc.mp ((Fintype.mem_piFinset.mp hwf.1) i)
          exact ⟨Nat.div_pos (Nat.le_of_dvd (Nat.lt_of_lt_of_le Nat.zero_lt_one hwI.1) (hdw i))
            (Nat.lt_of_lt_of_le Nat.zero_lt_one (hd_pos i)), (Nat.div_le_self _ _).trans hwI.2⟩
        · exact hwf.2.1.squarefree_of_dvd ((Nat.div_dvd_of_dvd (hdw i)).trans (dvd_prod_of_mem w (mem_univ i)))
        · exact hwf.2.2.1.coprime_dvd_left ((Nat.div_dvd_of_dvd (hdw i)).trans (dvd_prod_of_mem w (mem_univ i)))
      calc ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)
          ≤ ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i),
              ((1 : ℝ) / ((∏ i, d i).totient : ℝ)) * ∏ i : Fin r, (1 : ℝ) / ((w i / d i).totient : ℝ) :=
            sum_le_sum hterm_le
        _ = ((1 : ℝ) / ((∏ i, d i).totient : ℝ)) *
              ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), ∏ i : Fin r, (1 : ℝ) / ((w i / d i).totient : ℝ) :=
            (mul_sum _ _ _).symm
        _ = ((1 : ℝ) / ((∏ i, d i).totient : ℝ)) *
              ∑ t ∈ (D.filter (fun w => ∀ i, d i ∣ w i)).image (fun w i => w i / d i),
                ∏ i : Fin r, (1 : ℝ) / ((t i).totient : ℝ) := by
            rw [sum_image (f := fun t : Fin r → ℕ => ∏ i : Fin r, (1 : ℝ) / ((t i).totient : ℝ)) hinj]
        _ ≤ ((1 : ℝ) / ((∏ i, d i).totient : ℝ)) *
              ∑ t ∈ Fintype.piFinset (fun _ : Fin r => S_sqf), ∏ i : Fin r, (1 : ℝ) / ((t i).totient : ℝ) :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) fun _ _ _ => prod_nonneg fun _ _ => by positivity)
              (by positivity)
        _ = ((1 : ℝ) / ((∏ i, d i).totient : ℝ)) * (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r := by
            rw [← prod_univ_sum (t := fun _ : Fin r => S_sqf) (f := fun _ n => (1 : ℝ) / (n.totient : ℝ)),
              prod_const, card_univ, Fintype.card_fin]
    dsimp only [lam]
    rw [abs_mul, abs_mul, abs_of_nonneg (a := ((∏ i, d i : ℕ) : ℝ)) (Nat.cast_nonneg _), abs_of_nonneg hsum_nn]
    have hstep1 : |(ArithmeticFunction.moebius (∏ i, d i) : ℝ)| * ((∏ i, d i : ℕ) : ℝ) *
          (∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y w / ((∏ i, w i).totient : ℝ)) ≤
        ((∏ i, d i : ℕ) : ℝ) * (((1 : ℝ) / ((∏ i, d i).totient : ℝ)) *
          (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r) := by
      have h1 : |(ArithmeticFunction.moebius (∏ i, d i) : ℝ)| * ((∏ i, d i : ℕ) : ℝ) ≤ ((∏ i, d i : ℕ) : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right hμ_le (Nat.cast_nonneg (∏ i, d i))
      exact mul_le_mul h1 hsum_w_le hsum_nn (Nat.cast_nonneg _)
    calc _ ≤ (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ)) * (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r := by
          linarith [show ((∏ i, d i : ℕ) : ℝ) * (((1 : ℝ) / ((∏ i, d i).totient : ℝ)) *
            (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r) =
            (((∏ i, d i : ℕ) : ℝ) / ((∏ i, d i).totient : ℝ)) * (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r by ring]
      _ ≤ exp (2 * (U + 5)) * exp ((r : ℝ) * U) :=
          mul_le_mul hratio hS_sqf_pow (pow_nonneg (sum_nonneg fun _ _ => by positivity) _) (exp_pos _).le
      _ = exp (2 * (U + 5) + (r : ℝ) * U) := (exp_add _ _).symm
  -- Step 3: Bound D.card ≤ R * exp(r * U) and hence ∑ d ∈ D, |lam d|!
  have hD_card_le : (D.card : ℝ) ≤ (R : ℝ) * exp ((r : ℝ) * U) := by
    have h1 : (D.card : ℝ) ≤ (R : ℝ) * ∑ d ∈ D, (1 : ℝ) / ((∏ i, d i).totient : ℝ) := by
      rw [mul_sum]
      calc (D.card : ℝ) = ∑ _d ∈ D, (1 : ℝ) := by simp
        _ ≤ ∑ d ∈ D, (R : ℝ) * ((1 : ℝ) / ((∏ i, d i).totient : ℝ)) := by
            apply sum_le_sum; intro d hd
            have hdf := mem_filter.mp hd
            have hd_pos : 0 < ∏ i, d i := prod_pos fun i _ =>
              Nat.lt_of_lt_of_le Nat.zero_lt_one (mem_Icc.mp ((Fintype.mem_piFinset.mp hdf.1) i)).1
            have htot_pos : (0 : ℝ) < ((∏ i, d i).totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd_pos
            have htot_le : ((∏ i, d i).totient : ℝ) ≤ (R : ℝ) := by
              exact_mod_cast (Nat.totient_le _).trans hdf.2.2.2
            rw [mul_one_div, one_le_div htot_pos]; exact htot_le
    have hD_sub : D ⊆ Fintype.piFinset (fun _ : Fin r => S_sqf) := by
      intro d hd
      have hdf := mem_filter.mp hd
      refine Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨(Fintype.mem_piFinset.mp hdf.1) i,
        hdf.2.1.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i)),
        hdf.2.2.1.coprime_dvd_left (dvd_prod_of_mem d (mem_univ i))⟩
    have hsum_D_le : ∑ d ∈ D, (1 : ℝ) / ((∏ i, d i).totient : ℝ) ≤ (∑ n ∈ S_sqf, (1 : ℝ) / (n.totient : ℝ)) ^ r := by
      have hterm : ∀ d ∈ D, (1 : ℝ) / ((∏ i, d i).totient : ℝ) = ∏ i : Fin r, (1 : ℝ) / ((d i).totient : ℝ) := by
        intro d hd
        have hdf := mem_filter.mp hd
        rw [htot_prod (fun i => (mem_Icc.mp ((Fintype.mem_piFinset.mp hdf.1) i)).1) hdf.2.1,
          Nat.cast_prod, prod_div_distrib, prod_const_one]
      rw [sum_congr rfl hterm]
      refine (sum_le_sum_of_subset_of_nonneg hD_sub fun _ _ _ => prod_nonneg fun _ _ => by positivity).trans_eq ?_
      rw [← prod_univ_sum (t := fun _ : Fin r => S_sqf) (f := fun _ n => (1 : ℝ) / (n.totient : ℝ)),
        prod_const, card_univ, Fintype.card_fin]
    exact h1.trans (mul_le_mul_of_nonneg_left (hsum_D_le.trans hS_sqf_pow) (Nat.cast_nonneg R))
  refine ⟨hlam_bd, ?_⟩
  calc ∑ d ∈ D, |lam d| ≤ ∑ _d ∈ D, exp (2 * (U + 5) + (r : ℝ) * U) := sum_le_sum hlam_bd
    _ = (D.card : ℝ) * exp (2 * (U + 5) + (r : ℝ) * U) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((R : ℝ) * exp ((r : ℝ) * U)) * exp (2 * (U + 5) + (r : ℝ) * U) :=
          mul_le_mul_of_nonneg_right hD_card_le (exp_pos _).le
    _ = (R : ℝ) * exp (2 * (U + 5) + 2 * (r : ℝ) * U) := by
          rw [mul_assoc, ← exp_add]; congr 2; ring

private lemma eventually_scale_s (c c₂ C d₁ : ℝ) :
    ∀ᶠ x : ℕ in atTop,
      let X : ℝ := x
      let L := log X
      let U := log L
      let s := L ^ (1 / 100 : ℝ)
      1000 ≤ L ∧ 10 ≤ U ∧ 1 ≤ log U ∧ U ≤ s ∧
      10 ^ 6 ≤ s ∧ 100 / c ≤ s ∧ 1000 / c₂ ≤ s ∧ 100 * C ≤ s ∧ 10000 / d₁ ≤ s := by
  let C₀ : ℝ := max (10 ^ 6) (max (100 / c) (max (1000 / c₂) (max (100 * C) (10000 / d₁))))
  have hL : Tendsto (fun x : ℕ => log (x : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ x : ℕ in atTop, (1000 : ℝ) ≤ log (x : ℝ) :=
    hL.eventually (eventually_ge_atTop 1000)
  have h2 : ∀ᶠ x : ℕ in atTop, (10 : ℝ) ≤ log (log (x : ℝ)) :=
    (tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop 10)
  have h3 : ∀ᶠ x : ℕ in atTop, (1 : ℝ) ≤ log (log (log (x : ℝ))) :=
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp hL)).eventually (eventually_ge_atTop 1)
  have h4 : ∀ᶠ x : ℕ in atTop, log (log (x : ℝ)) ≤ (log (x : ℝ)) ^ (1 / 100 : ℝ) := by
    have ho := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [hL.eventually ho, h1, h2] with x hbx hx1 hx2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (by linarith), abs_of_nonneg (rpow_nonneg (by linarith) _)] at hbx
    exact hbx
  have h5 : ∀ᶠ x : ℕ in atTop, C₀ ≤ (log (x : ℝ)) ^ (1 / 100 : ℝ) :=
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).comp hL).eventually (eventually_ge_atTop C₀)
  filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
  refine ⟨hx1, hx2, hx3, hx4, ?_, ?_, ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans hx5
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans hx5
  · exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hx5
  · exact ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hx5
  · exact ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hx5

private lemma bv_rem_le_main {c₂ C d₁ X L U s A P_card r W : ℝ}
    (hL_eq : L = s ^ (100 : ℕ)) (hU10 : 10 ≤ U) (hUs : U ≤ s)
    (hs6 : 10 ^ 6 ≤ s) (hsc₂ : 1000 / c₂ ≤ s) (hsC : 100 * C ≤ s) (hsd₁ : 10000 / d₁ ≤ s)
    (hc₂ : 0 < c₂) (hd₁ : 0 < d₁) (hX_pos : 0 < X)
    (hr0 : 0 ≤ r) (hr_le : r ≤ s ^ (20 : ℕ))
    (hP_ge : (1 / 10 : ℝ) * X / L ≤ P_card)
    (hA_ge : exp (-4 * s ^ (40 : ℕ)) ≤ A)
    (hBV_fac : (r : ℝ) * W * (exp (2 * (U + 5) + r * U)) ^ 2 *
      √(2 * X * exp (18 * r ^ 2 * (U + 5)) * (C * X * exp (-c₂ * s ^ (50 : ℕ)))) ≤
      X * √(2 * C) * exp (s ^ (20 : ℕ) + 2 * s ^ (45 : ℕ) + 4 * (U + 5) + 2 * r * U +
        9 * r ^ 2 * (U + 5) - (c₂ / 2) * s ^ (50 : ℕ))) :
    (r : ℝ) * W * (exp (2 * (U + 5) + r * U)) ^ 2 *
      √(2 * X * exp (18 * r ^ 2 * (U + 5)) * (C * X * exp (-c₂ * s ^ (50 : ℕ)))) ≤
    (1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * P_card * (L / 10) * (d₁ * (U / 10)) * A) := by
  have hs_pos : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → s ^ a ≤ s ^ b := fun hab => pow_le_pow_right₀ hs1 hab
  have hRHS_ge : X * (d₁ / (8000 * s ^ (3 : ℕ))) * exp (-4 * s ^ (40 : ℕ)) ≤
      (1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * P_card * (L / 10) * (d₁ * (U / 10)) * A) := by
    have hL_pos : 0 < L := by rw [hL_eq]; positivity
    have hP_nn : 0 ≤ P_card := le_trans (by positivity) hP_ge
    have hPL : X / 100 ≤ P_card * (L / 10) := by
      have h1 := mul_le_mul_of_nonneg_right hP_ge (show 0 ≤ L / 10 by positivity)
      have h2 : (1 / 10 : ℝ) * X / L * (L / 10) = X / 100 := by field_simp [hL_pos.ne']; ring
      linarith
    have hU3_le : U ^ (3 : ℕ) ≤ s ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith) hUs 3
    have hfrac_ge : d₁ / (8000 * s ^ (3 : ℕ)) ≤ (1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * (d₁ * (U / 10))) / 100 := by
      have h1 : (1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * (d₁ * (U / 10))) / 100 = d₁ / (8000 * U ^ (3 : ℕ)) := by
        field_simp [show U ≠ 0 by linarith]; ring
      rw [h1]
      exact div_le_div_of_nonneg_left hd₁.le (by positivity) (by nlinarith)
    have h1 : (1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * (X / 100) * (d₁ * (U / 10)) * exp (-4 * s ^ (40 : ℕ))) ≤
        (1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * (P_card * (L / 10)) * (d₁ * (U / 10)) * A) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul _ hA_ge (exp_pos _).le (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hPL (by positivity)
    have h2 : (1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * (X / 100) * (d₁ * (U / 10)) * exp (-4 * s ^ (40 : ℕ))) =
        X * ((1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * (d₁ * (U / 10))) / 100) * exp (-4 * s ^ (40 : ℕ)) := by ring
    have h3 : (1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * (P_card * (L / 10)) * (d₁ * (U / 10)) * A) =
        (1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * P_card * (L / 10) * (d₁ * (U / 10)) * A) := by ring
    rw [← h3]
    calc X * (d₁ / (8000 * s ^ (3 : ℕ))) * exp (-4 * s ^ (40 : ℕ))
        ≤ X * ((1 / (4 * U ^ 4)) * ((1 / 2 : ℝ) * (d₁ * (U / 10))) / 100) * exp (-4 * s ^ (40 : ℕ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac_ge hX_pos.le) (exp_pos _).le
      _ = _ := h2.symm
      _ ≤ _ := h1
  have hpre : √(2 * C) * (8000 * s ^ (3 : ℕ) / d₁) ≤ exp (s ^ (45 : ℕ)) := by
    have hsqrt2C : √(2 * C) ≤ s := by
      rw [Real.sqrt_le_iff]; refine ⟨hs_pos.le, ?_⟩; nlinarith
    have h1d : 8000 / d₁ ≤ s := (div_le_div_of_nonneg_right (by norm_num) hd₁.le).trans hsd₁
    have hprod : √(2 * C) * (8000 * s ^ (3 : ℕ) / d₁) ≤ s ^ (5 : ℕ) := by
      have h1 : 8000 * s ^ (3 : ℕ) / d₁ = (8000 / d₁) * s ^ (3 : ℕ) := by ring
      rw [h1]
      have h2 : (8000 / d₁) * s ^ (3 : ℕ) ≤ s * s ^ (3 : ℕ) := mul_le_mul_of_nonneg_right h1d (by positivity)
      have h3 := mul_le_mul hsqrt2C h2 (by positivity) hs_pos.le
      linarith [show s * (s * s ^ (3 : ℕ)) = s ^ (5 : ℕ) by ring]
    have h5_45 : s ^ (5 : ℕ) ≤ s ^ (45 : ℕ) := hpow_mono (by norm_num)
    linarith [add_one_le_exp (s ^ (45 : ℕ))]
  have hexp_neg : s ^ (20 : ℕ) + 2 * s ^ (45 : ℕ) + 4 * (U + 5) + 2 * r * U +
      9 * r ^ 2 * (U + 5) + 4 * s ^ (40 : ℕ) + s ^ (45 : ℕ) ≤ (c₂ / 2) * s ^ (50 : ℕ) := by
    have h20 : s ^ (20 : ℕ) ≤ s ^ (45 : ℕ) := hpow_mono (by norm_num)
    have h40 : s ^ (40 : ℕ) ≤ s ^ (45 : ℕ) := hpow_mono (by norm_num)
    have hU5 : U + 5 ≤ 2 * s := by linarith
    have hrU : r * U ≤ s ^ (21 : ℕ) := by
      have h1 : r * U ≤ s ^ (20 : ℕ) * s := mul_le_mul hr_le hUs (by linarith) (by positivity)
      linarith [show s ^ (20 : ℕ) * s = s ^ (21 : ℕ) by ring]
    have h21 : s ^ (21 : ℕ) ≤ s ^ (45 : ℕ) := hpow_mono (by norm_num)
    have hr2U5 : r ^ 2 * (U + 5) ≤ 2 * s ^ (41 : ℕ) := by
      have hr2 : r ^ 2 ≤ s ^ (40 : ℕ) := by
        have h1 : r ^ 2 ≤ (s ^ (20 : ℕ)) ^ 2 := pow_le_pow_left₀ hr0 hr_le 2
        linarith [show (s ^ (20 : ℕ)) ^ 2 = s ^ (40 : ℕ) by ring]
      have h1 : r ^ 2 * (U + 5) ≤ s ^ (40 : ℕ) * (2 * s) := mul_le_mul hr2 hU5 (by linarith) (by positivity)
      linarith [show s ^ (40 : ℕ) * (2 * s) = 2 * s ^ (41 : ℕ) by ring]
    have h41 : s ^ (41 : ℕ) ≤ s ^ (45 : ℕ) := hpow_mono (by norm_num)
    have h1_45 : 1 ≤ s ^ (45 : ℕ) := by simpa using hpow_mono (show 0 ≤ 45 by norm_num)
    have hs_45 : s ≤ s ^ (45 : ℕ) := by simpa using hpow_mono (show 1 ≤ 45 by norm_num)
    have hc2_ge : 1000 ≤ c₂ * s := by
      have := (div_le_iff₀ hc₂).mp hsc₂; linarith
    have h50 : 500 * s ^ (45 : ℕ) ≤ (c₂ / 2) * s ^ (50 : ℕ) := by
      have h5 : s ^ (46 : ℕ) ≤ s ^ (50 : ℕ) := hpow_mono (by norm_num)
      have h1 : 500 * s ^ (45 : ℕ) ≤ (c₂ / 2) * s * s ^ (45 : ℕ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h2 : (c₂ / 2) * s * s ^ (45 : ℕ) = (c₂ / 2) * s ^ (46 : ℕ) := by ring
      have h3 : (c₂ / 2) * s ^ (46 : ℕ) ≤ (c₂ / 2) * s ^ (50 : ℕ) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      linarith
    linarith
  have hLHS_le : X * √(2 * C) * exp (s ^ (20 : ℕ) + 2 * s ^ (45 : ℕ) + 4 * (U + 5) + 2 * r * U +
      9 * r ^ 2 * (U + 5) - (c₂ / 2) * s ^ (50 : ℕ)) ≤
      X * (d₁ / (8000 * s ^ (3 : ℕ))) * exp (-4 * s ^ (40 : ℕ)) := by
    have h1 : √(2 * C) ≤ (d₁ / (8000 * s ^ (3 : ℕ))) * exp (s ^ (45 : ℕ)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left hpre hd₁.le
      have h3 : d₁ * (√(2 * C) * (8000 * s ^ (3 : ℕ) / d₁)) = √(2 * C) * (8000 * s ^ (3 : ℕ)) := by
        field_simp [hd₁.ne']
      linarith
    calc _ ≤ X * ((d₁ / (8000 * s ^ (3 : ℕ))) * exp (s ^ (45 : ℕ))) *
            exp (s ^ (20 : ℕ) + 2 * s ^ (45 : ℕ) + 4 * (U + 5) + 2 * r * U +
              9 * r ^ 2 * (U + 5) - (c₂ / 2) * s ^ (50 : ℕ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hX_pos.le) (exp_pos _).le
      _ = X * (d₁ / (8000 * s ^ (3 : ℕ))) *
            exp (s ^ (20 : ℕ) + 2 * s ^ (45 : ℕ) + 4 * (U + 5) + 2 * r * U +
              9 * r ^ 2 * (U + 5) - (c₂ / 2) * s ^ (50 : ℕ) + s ^ (45 : ℕ)) := by
          have hmul : X * (d₁ / (8000 * s ^ (3 : ℕ)) * exp (s ^ (45 : ℕ))) *
                exp (s ^ (20 : ℕ) + 2 * s ^ (45 : ℕ) + 4 * (U + 5) + 2 * r * U +
                  9 * r ^ 2 * (U + 5) - (c₂ / 2) * s ^ (50 : ℕ)) =
              X * (d₁ / (8000 * s ^ (3 : ℕ))) *
                (exp (s ^ (45 : ℕ)) * exp (s ^ (20 : ℕ) + 2 * s ^ (45 : ℕ) + 4 * (U + 5) + 2 * r * U +
                  9 * r ^ 2 * (U + 5) - (c₂ / 2) * s ^ (50 : ℕ))) := by ring
          rw [hmul, ← exp_add]; congr 2; ring
      _ ≤ X * (d₁ / (8000 * s ^ (3 : ℕ))) * exp (-4 * s ^ (40 : ℕ)) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  exact (hBV_fac.trans hLHS_le).trans hRHS_ge

private lemma one_d_abel_eval {r K D₀ : ℕ} {α_s s U γ α : ℝ} {g : ℝ → ℝ}
    (hH1_3 : ∀ (K D₀ : ℕ) (α_s M : ℝ) (h : ℝ → ℝ),
      2 ≤ D₀ → 0 < α_s → 0 < M → (∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K) →
      Measurable h → (∀ u, 0 ≤ h u ∧ h u ≤ 1) → AntitoneOn h (Set.Ici 0) →
      (∀ u, u < 0 ∨ M ≤ u → h u = 0) →
      let U_s := (Icc 1 ⌊exp (M * α_s)⌋₊).filter (fun n => Squarefree n ∧ n.Coprime K)
      let E₀ := 1 + ∑ p ∈ K.primeFactors, log p / ((p : ℝ) - 1)
      ((K.totient : ℝ) / K) * α_s * (∫ u : ℝ, h u) - 2 ≤
        ∑ n ∈ U_s, h (log n / α_s) / n.totient ∧
      ∑ n ∈ U_s, h (log n / α_s) / n.totient ≤
        (1 + 2 / (D₀ : ℝ)) * ((K.totient : ℝ) / K) * α_s * (∫ u : ℝ, h u) + 2 * (E₀ + 2) ∧
      ∀ k : ℕ, 1 ≤ k →
        ∑ n ∈ U_s, (log n / α_s) ^ k * h (log n / α_s) / n.totient ≤
          (1 + 2 * ((k + 1 : ℕ) : ℝ) / D₀) * ((K.totient : ℝ) / K) * α_s *
            (∫ u : ℝ, u ^ k * h u) + 2 * M ^ k * (E₀ + 2))
    (hr16 : 16 ≤ r) (hD6 : 6 ≤ D₀) (hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K)
    (hα_pos : 0 < α_s) (hU10 : 10 ≤ U) (hUs : U ≤ s) (hs6 : 10 ^ 6 ≤ s)
    (hr_le : (r : ℝ) ≤ s ^ (20 : ℕ)) (hD_ge : (1 / 2 : ℝ) * s ^ (45 : ℕ) ≤ (D₀ : ℝ))
    (hE0_le : 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) ≤ 4 * U ^ 2 + 2)
    (hKα_ge : s ^ (35 : ℕ) / 20 ≤ ((K.totient : ℝ) / K) * α_s)
    (hg_meas : Measurable g) (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1)
    (hg_anti : AntitoneOn g (Set.Ici 0))
    (hg_supp : ∀ u, u < 0 ∨ (r : ℝ) ^ (1 / 4 : ℝ) ≤ u → g u = 0)
    (hγ_eq : γ = ∫ u : ℝ, (g u) ^ 2) (hα_eq : α = ∫ u : ℝ, g u)
    (hγ_ge_s : 1 / (32 * s) ≤ γ) (hα_ge_s : 1 / s ≤ α)
    (hmom1 : ∫ u : ℝ, u * (g u) ^ 2 ≤ (1 / 4 : ℝ) * γ)
    (hmom2 : ∫ u : ℝ, u ^ 2 * (g u) ^ 2 ≤ (r : ℝ) ^ (1 / 2 : ℝ) * γ) :
    let U_1d := (Icc 1 ⌊exp ((r : ℝ) ^ (1 / 4 : ℝ) * α_s)⌋₊).filter
      (fun n => Squarefree n ∧ n.Coprime K)
    let S2 := ∑ n ∈ U_1d, (g (log n / α_s)) ^ 2 / n.totient
    let S1 := ∑ n ∈ U_1d, g (log n / α_s) / n.totient
    let main2 := ((K.totient : ℝ) / K) * α_s * γ
    let main1 := ((K.totient : ℝ) / K) * α_s * α
    |S2 - main2| ≤ (1 / s ^ (20 : ℕ)) * main2 ∧
    |S1 - main1| ≤ (1 / s ^ (20 : ℕ)) * main1 ∧
    1 ≤ S2 ∧ 0 < S1 ∧
    (∑ n ∈ U_1d, (log n / α_s) * (g (log n / α_s)) ^ 2 / n.totient) / S2 ≤ 1 / 3 ∧
    (∑ n ∈ U_1d, (log n / α_s) ^ 2 * (g (log n / α_s)) ^ 2 / n.totient) / S2 ≤
      2 * (r : ℝ) ^ (1 / 2 : ℝ) := by
  intro U_1d S2 S1 main2 main1
  have hs_pos : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → s ^ a ≤ s ^ b := fun hab => pow_le_pow_right₀ hs1 hab
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hD_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
  set M_g : ℝ := (r : ℝ) ^ (1 / 4 : ℝ)
  have hMg_pos : 0 < M_g := rpow_pos_of_pos hr_pos _
  have hMg_le : M_g ≤ s ^ (5 : ℕ) := by
    dsimp only [M_g]
    calc (r : ℝ) ^ (1 / 4 : ℝ) ≤ (s ^ (20 : ℕ)) ^ (1 / 4 : ℝ) := rpow_le_rpow hr_pos.le hr_le (by norm_num)
      _ = s ^ (5 : ℕ) := by rw [← rpow_natCast, ← rpow_mul hs_pos.le]; norm_num
  have hmain2_ge : s ^ (34 : ℕ) / 640 ≤ main2 := by
    dsimp only [main2]
    have h1 := mul_le_mul hKα_ge hγ_ge_s (by positivity) (by positivity)
    linarith [show s ^ (35 : ℕ) / 20 * (1 / (32 * s)) = s ^ (34 : ℕ) / 640 by field_simp [hs_pos.ne']; ring]
  have hmain1_ge : s ^ (34 : ℕ) / 20 ≤ main1 := by
    dsimp only [main1]
    have h1 := mul_le_mul hKα_ge hα_ge_s (by positivity) (by positivity)
    linarith [show s ^ (35 : ℕ) / 20 * (1 / s) = s ^ (34 : ℕ) / 20 by field_simp [hs_pos.ne']]
  have hmain2_pos : 0 < main2 := lt_of_lt_of_le (by positivity) hmain2_ge
  have hmain1_pos : 0 < main1 := lt_of_lt_of_le (by positivity) hmain1_ge
  have hAbel1 := hH1_3 K D₀ α_s M_g g (by omega) hα_pos hMg_pos hK_primes hg_meas hg01 hg_anti hg_supp
  have hAbel2 := hH1_3 K D₀ α_s M_g (fun u => (g u) ^ 2) (by omega) hα_pos hMg_pos hK_primes
    (hg_meas.pow_const 2) (fun u => ⟨sq_nonneg _, by nlinarith [hg01 u]⟩)
    (fun a ha b hb hab => pow_le_pow_left₀ (hg01 _).1 (hg_anti ha hb hab) 2)
    (fun u hu => by rw [hg_supp u hu]; norm_num)
  rw [← hα_eq] at hAbel1
  rw [← hγ_eq] at hAbel2
  have hE_s2 : 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) + 2 ≤ 5 * s ^ (2 : ℕ) := by
    have hU2 : U ^ 2 ≤ s ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith) hUs 2
    have hs2 : 4 ≤ s ^ (2 : ℕ) := by nlinarith
    linarith
  have h2D : 2 / (D₀ : ℝ) ≤ 1 / (2 * s ^ (20 : ℕ)) := by
    have h1 : 2 / (D₀ : ℝ) ≤ 4 / s ^ (45 : ℕ) := by
      rw [div_le_div_iff₀ hD_pos (by positivity)]; linarith
    have h2 : 4 / s ^ (45 : ℕ) ≤ 1 / (2 * s ^ (20 : ℕ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h21 : s ^ (21 : ℕ) ≤ s ^ (45 : ℕ) := hpow_mono (by norm_num)
      have h8 : 8 * s ^ (20 : ℕ) ≤ s * s ^ (20 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [show s * s ^ (20 : ℕ) = s ^ (21 : ℕ) by ring]
    exact h1.trans h2
  have hE_rel2 : 10 * s ^ (2 : ℕ) ≤ (1 / (2 * s ^ (20 : ℕ))) * main2 := by
    have h1 : 10 * s ^ (2 : ℕ) ≤ (1 / (2 * s ^ (20 : ℕ))) * (s ^ (34 : ℕ) / 640) := by
      rw [show (1 / (2 * s ^ (20 : ℕ))) * (s ^ (34 : ℕ) / 640) = s ^ (14 : ℕ) / 1280 by
        field_simp [hs_pos.ne']; ring]
      have h3 : s ^ (3 : ℕ) ≤ s ^ (14 : ℕ) := hpow_mono (by norm_num)
      have h128 : 12800 * s ^ (2 : ℕ) ≤ s * s ^ (2 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [show s * s ^ (2 : ℕ) = s ^ (3 : ℕ) by ring]
    exact h1.trans (mul_le_mul_of_nonneg_left hmain2_ge (by positivity))
  have hE_rel1 : 10 * s ^ (2 : ℕ) ≤ (1 / (2 * s ^ (20 : ℕ))) * main1 := by
    have h1 : 10 * s ^ (2 : ℕ) ≤ (1 / (2 * s ^ (20 : ℕ))) * (s ^ (34 : ℕ) / 20) := by
      rw [show (1 / (2 * s ^ (20 : ℕ))) * (s ^ (34 : ℕ) / 20) = s ^ (14 : ℕ) / 40 by
        field_simp [hs_pos.ne']; ring]
      have h3 : s ^ (3 : ℕ) ≤ s ^ (14 : ℕ) := hpow_mono (by norm_num)
      have h400 : 400 * s ^ (2 : ℕ) ≤ s * s ^ (2 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith [show s * s ^ (2 : ℕ) = s ^ (3 : ℕ) by ring]
    exact h1.trans (mul_le_mul_of_nonneg_left hmain1_ge (by positivity))
  have hE_nn : 0 ≤ 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) + 2 := by
    have hsum_nn : 0 ≤ ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) :=
      sum_nonneg fun p hp => by
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        exact div_nonneg (log_nonneg (by linarith only [hp2])) (by linarith only [hp2])
    linarith only [hsum_nn]
  have hS2_err : |S2 - main2| ≤ (1 / s ^ (20 : ℕ)) * main2 := by
    have h2_rel : (2 : ℝ) ≤ (1 / s ^ (20 : ℕ)) * main2 := by
      have h10 : (2 : ℝ) ≤ 10 * s ^ (2 : ℕ) := by nlinarith only [hs6]
      have hhalf : (1 / s ^ (20 : ℕ)) * main2 = 2 * ((1 / (2 * s ^ (20 : ℕ))) * main2) := by ring
      linarith only [h10, hE_rel2, hhalf]
    rw [abs_le]; constructor
    · linarith only [hAbel2.1, h2_rel]
    · have hmul : (2 / (D₀ : ℝ)) * main2 ≤ (1 / (2 * s ^ (20 : ℕ))) * main2 :=
        mul_le_mul_of_nonneg_right h2D hmain2_pos.le
      linarith only [hAbel2.2.1, hE_s2, hE_rel2, hmul,
        show (1 + 2 / (D₀ : ℝ)) * ((K.totient : ℝ) / K) * α_s * γ = main2 + (2 / (D₀ : ℝ)) * main2 by dsimp only [main2]; ring,
        show (1 / (2 * s ^ (20 : ℕ))) * main2 + (1 / (2 * s ^ (20 : ℕ))) * main2 = (1 / s ^ (20 : ℕ)) * main2 by ring]
  have hS1_err : |S1 - main1| ≤ (1 / s ^ (20 : ℕ)) * main1 := by
    have h2_rel : (2 : ℝ) ≤ (1 / s ^ (20 : ℕ)) * main1 := by
      have h10 : (2 : ℝ) ≤ 10 * s ^ (2 : ℕ) := by nlinarith only [hs6]
      have hhalf : (1 / s ^ (20 : ℕ)) * main1 = 2 * ((1 / (2 * s ^ (20 : ℕ))) * main1) := by ring
      linarith only [h10, hE_rel1, hhalf]
    rw [abs_le]; constructor
    · linarith only [hAbel1.1, h2_rel]
    · have hmul : (2 / (D₀ : ℝ)) * main1 ≤ (1 / (2 * s ^ (20 : ℕ))) * main1 :=
        mul_le_mul_of_nonneg_right h2D hmain1_pos.le
      linarith only [hAbel1.2.1, hE_s2, hE_rel1, hmul,
        show (1 + 2 / (D₀ : ℝ)) * ((K.totient : ℝ) / K) * α_s * α = main1 + (2 / (D₀ : ℝ)) * main1 by dsimp only [main1]; ring,
        show (1 / (2 * s ^ (20 : ℕ))) * main1 + (1 / (2 * s ^ (20 : ℕ))) * main1 = (1 / s ^ (20 : ℕ)) * main1 by ring]
  have hs20_inv : 1 / s ^ (20 : ℕ) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : s ≤ s ^ (20 : ℕ) := by simpa using hpow_mono (show 1 ≤ 20 by norm_num)
    linarith only [this, hs6]
  have hS2_ge_910 : (9 / 10 : ℝ) * main2 ≤ S2 := by
    have h1 := (abs_le.mp hS2_err).1
    have h2 := mul_le_mul_of_nonneg_right hs20_inv hmain2_pos.le
    linarith only [h1, h2]
  have hS2_ge1 : (1 : ℝ) ≤ S2 := by
    have h1 : (10 : ℝ) ≤ main2 := by
      have : s ≤ s ^ (34 : ℕ) := by simpa using hpow_mono (show 1 ≤ 34 by norm_num)
      linarith only [this, hs6, hmain2_ge]
    linarith only [h1, hS2_ge_910]
  have hS2_pos : 0 < S2 := by linarith only [hS2_ge1]
  have hS1_pos : 0 < S1 := by
    have h1 := (abs_le.mp hS1_err).1
    have h2 := mul_le_mul_of_nonneg_right hs20_inv hmain1_pos.le
    linarith only [h1, h2, hmain1_pos]
  have hμ_le : (∑ n ∈ U_1d, (log n / α_s) * (g (log n / α_s)) ^ 2 / n.totient) / S2 ≤ 1 / 3 := by
    rw [div_le_iff₀ hS2_pos]
    have hm1 := hAbel2.2.2 1 le_rfl
    simp only [pow_one] at hm1
    have hE_bd : 2 * M_g * (1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) + 2) ≤ 10 * s ^ (7 : ℕ) := by
      have h2 := mul_le_mul hMg_le hE_s2 hE_nn (by positivity)
      linarith only [h2, show 2 * (s ^ (5 : ℕ) * (5 * s ^ (2 : ℕ))) = 10 * s ^ (7 : ℕ) by ring]
    have h4D : 1 + 2 * ((1 + 1 : ℕ) : ℝ) / (D₀ : ℝ) ≤ 11 / 10 := by
      have h1 : 4 / (D₀ : ℝ) ≤ 1 / 10 := by
        rw [div_le_div_iff₀ hD_pos (by norm_num)]
        have : s ≤ s ^ (45 : ℕ) := by simpa using hpow_mono (show 1 ≤ 45 by norm_num)
        linarith only [this, hs6, hD_ge]
      push_cast; linarith only [h1]
    have hterm1 : (1 + 2 * ((1 + 1 : ℕ) : ℝ) / (D₀ : ℝ)) * (((K.totient : ℝ) / K) * α_s) * (∫ u : ℝ, u * (g u) ^ 2) ≤
        (11 / 40 : ℝ) * main2 := by
      have h1 : ((K.totient : ℝ) / K) * α_s * (∫ u : ℝ, u * (g u) ^ 2) ≤ (1 / 4 : ℝ) * main2 := by
        have := mul_le_mul_of_nonneg_left hmom1 (show 0 ≤ ((K.totient : ℝ) / K) * α_s by positivity)
        linarith only [this, show ((K.totient : ℝ) / K) * α_s * ((1 / 4 : ℝ) * γ) = (1 / 4 : ℝ) * main2 by dsimp only [main2]; ring]
      have hint_nn : 0 ≤ ∫ u : ℝ, u * (g u) ^ 2 := by
        apply MeasureTheory.integral_nonneg; intro u
        change 0 ≤ u * (g u) ^ 2
        by_cases hu : u < 0
        · rw [hg_supp u (Or.inl hu)]; norm_num
        · push Not at hu; positivity
      have h2 := mul_le_mul h4D h1 (mul_nonneg (by positivity) hint_nn) (by norm_num)
      linarith only [h2, show (11 / 10 : ℝ) * ((1 / 4 : ℝ) * main2) = (11 / 40 : ℝ) * main2 by ring]
    have hterm2 : 10 * s ^ (7 : ℕ) ≤ (1 / 100 : ℝ) * main2 := by
      have h1 : 10 * s ^ (7 : ℕ) ≤ (1 / 100 : ℝ) * (s ^ (34 : ℕ) / 640) := by
        have h8 : s ^ (8 : ℕ) ≤ s ^ (34 : ℕ) := hpow_mono (by norm_num)
        have hm : 640000 * s ^ (7 : ℕ) ≤ s * s ^ (7 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
        linarith only [h8, hm, show s * s ^ (7 : ℕ) = s ^ (8 : ℕ) by ring]
      exact h1.trans (mul_le_mul_of_nonneg_left hmain2_ge (by norm_num))
    have hmul_assoc : (1 + 2 * ((1 + 1 : ℕ) : ℝ) / (D₀ : ℝ)) * ((K.totient : ℝ) / K) * α_s * (∫ u : ℝ, u * (g u) ^ 2) =
        (1 + 2 * ((1 + 1 : ℕ) : ℝ) / (D₀ : ℝ)) * (((K.totient : ℝ) / K) * α_s) * (∫ u : ℝ, u * (g u) ^ 2) := by ring
    linarith only [hm1, hE_bd, hterm1, hterm2, hmul_assoc, hS2_ge_910, hmain2_pos]
  have hσ2_le : (∑ n ∈ U_1d, (log n / α_s) ^ 2 * (g (log n / α_s)) ^ 2 / n.totient) / S2 ≤
      2 * (r : ℝ) ^ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hS2_pos]
    have hm2 := hAbel2.2.2 2 (by norm_num)
    have hE_bd : 2 * M_g ^ 2 * (1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) + 2) ≤ 10 * s ^ (12 : ℕ) := by
      have hM2 : M_g ^ 2 ≤ s ^ (10 : ℕ) := by
        have := pow_le_pow_left₀ hMg_pos.le hMg_le 2
        linarith only [this, show (s ^ (5 : ℕ)) ^ 2 = s ^ (10 : ℕ) by ring]
      have h2 := mul_le_mul hM2 hE_s2 hE_nn (by positivity)
      linarith only [h2, show 2 * (s ^ (10 : ℕ) * (5 * s ^ (2 : ℕ))) = 10 * s ^ (12 : ℕ) by ring]
    have h6D : 1 + 2 * ((2 + 1 : ℕ) : ℝ) / (D₀ : ℝ) ≤ 3 / 2 := by
      have h1 : 6 / (D₀ : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hD_pos (by norm_num)]
        have : s ≤ s ^ (45 : ℕ) := by simpa using hpow_mono (show 1 ≤ 45 by norm_num)
        linarith only [this, hs6, hD_ge]
      push_cast; linarith only [h1]
    have hr12_ge1 : (1 : ℝ) ≤ (r : ℝ) ^ (1 / 2 : ℝ) := one_le_rpow (by exact_mod_cast (by omega : 1 ≤ r)) (by norm_num)
    have hterm1 : (1 + 2 * ((2 + 1 : ℕ) : ℝ) / (D₀ : ℝ)) * (((K.totient : ℝ) / K) * α_s) * (∫ u : ℝ, u ^ 2 * (g u) ^ 2) ≤
        (3 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) * main2 := by
      have h1 : ((K.totient : ℝ) / K) * α_s * (∫ u : ℝ, u ^ 2 * (g u) ^ 2) ≤ (r : ℝ) ^ (1 / 2 : ℝ) * main2 := by
        have := mul_le_mul_of_nonneg_left hmom2 (show 0 ≤ ((K.totient : ℝ) / K) * α_s by positivity)
        linarith only [this, show ((K.totient : ℝ) / K) * α_s * ((r : ℝ) ^ (1 / 2 : ℝ) * γ) = (r : ℝ) ^ (1 / 2 : ℝ) * main2 by dsimp only [main2]; ring]
      have h2 := mul_le_mul h6D h1 (mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun u => by positivity)) (by norm_num)
      linarith only [h2, show (3 / 2 : ℝ) * ((r : ℝ) ^ (1 / 2 : ℝ) * main2) = (3 / 2 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) * main2 by ring]
    have hterm2 : 10 * s ^ (12 : ℕ) ≤ (1 / 10 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) * main2 := by
      have h1 : 10 * s ^ (12 : ℕ) ≤ (1 / 10 : ℝ) * (s ^ (34 : ℕ) / 640) := by
        have h13 : s ^ (13 : ℕ) ≤ s ^ (34 : ℕ) := hpow_mono (by norm_num)
        have hm : 64000 * s ^ (12 : ℕ) ≤ s * s ^ (12 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
        linarith only [h13, hm, show s * s ^ (12 : ℕ) = s ^ (13 : ℕ) by ring]
      have h2 : (1 / 10 : ℝ) * (s ^ (34 : ℕ) / 640) ≤ (1 / 10 : ℝ) * 1 * main2 := by linarith only [hmain2_ge]
      have h3 : (1 / 10 : ℝ) * 1 * main2 ≤ (1 / 10 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) * main2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr12_ge1 (by norm_num)) hmain2_pos.le
      linarith only [h1, h2, h3]
    have hmul_assoc : (1 + 2 * ((2 + 1 : ℕ) : ℝ) / (D₀ : ℝ)) * ((K.totient : ℝ) / K) * α_s * (∫ u : ℝ, u ^ 2 * (g u) ^ 2) =
        (1 + 2 * ((2 + 1 : ℕ) : ℝ) / (D₀ : ℝ)) * (((K.totient : ℝ) / K) * α_s) * (∫ u : ℝ, u ^ 2 * (g u) ^ 2) := by ring
    have h910_r : (18 / 10 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) * main2 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) * S2 := by
      have h1 := mul_le_mul_of_nonneg_left hS2_ge_910 (show 0 ≤ 2 * (r : ℝ) ^ (1 / 2 : ℝ) by positivity)
      linarith only [h1, show 2 * (r : ℝ) ^ (1 / 2 : ℝ) * ((9 / 10 : ℝ) * main2) = (18 / 10 : ℝ) * (r : ℝ) ^ (1 / 2 : ℝ) * main2 by ring]
    have hrm_nn : 0 ≤ (r : ℝ) ^ (1 / 2 : ℝ) * main2 := mul_nonneg (by positivity) hmain2_pos.le
    linarith only [hm2, hE_bd, hterm1, hterm2, hmul_assoc, h910_r, hrm_nn]
  exact ⟨hS2_err, hS1_err, hS2_ge1, hS1_pos, hμ_le, hσ2_le⟩

private lemma S1_and_pt_bound {r R W G_W : ℕ} {X L U y s S2 A Q1 S_sum sum_lam : ℝ}
    (hL_pos : 0 < L) (hX_pos : 0 < X) (hX_eq : X = exp L) (hL_s100 : L = s ^ (100 : ℕ))
    (hU10 : 10 ≤ U) (hUs : U ≤ s) (hs6 : 10 ^ 6 ≤ s)
    (hr_le : (r : ℝ) ≤ s ^ (20 : ℕ)) (hR_le : (R : ℝ) ≤ exp (L / 10))
    (hW_le : (W : ℝ) ≤ exp (2 * s ^ (45 : ℕ)))
    (hy_ge_X : X ≤ y)
    (hA_eq : A = ((G_W : ℝ) / W) * S2 ^ r) (hA_ge : exp (-4 * s ^ (40 : ℕ)) ≤ A)
    (hsum_lam_nn : 0 ≤ sum_lam) (hsum_lam : sum_lam ≤ (R : ℝ) * exp (2 * (U + 5) + 2 * (r : ℝ) * U))
    (hQ1_err : |Q1 - S2 ^ r| ≤ (1 / (8 * U ^ 4)) * S2 ^ r)
    (hS1_crt : |S_sum - ((G_W : ℝ) / W) * (2 * (⌊y⌋₊ : ℝ) + 1) * Q1| ≤ (W : ℝ) * sum_lam ^ 2) :
    ((R : ℝ) * exp (2 * (U + 5) + (r : ℝ) * U)) ^ 2 ≤ X ^ (1 / 4 : ℝ) ∧
    |S_sum - 2 * y * A| ≤ (1 / U ^ 4) * (2 * y * A) := by
  have hs_pos : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → s ^ a ≤ s ^ b := fun hab => pow_le_pow_right₀ hs1 hab
  have hA_pos : 0 < A := lt_of_lt_of_le (exp_pos _) hA_ge
  have hy_pos : 0 < y := lt_of_lt_of_le hX_pos hy_ge_X
  have hrU : (r : ℝ) * U ≤ s ^ (21 : ℕ) := by
    have := mul_le_mul hr_le hUs (by linarith) (by positivity)
    linarith [show s ^ (20 : ℕ) * s = s ^ (21 : ℕ) by ring]
  constructor
  · rw [hX_eq, ← exp_mul]
    have hRΛ : (R : ℝ) * exp (2 * (U + 5) + (r : ℝ) * U) ≤ exp (L / 10 + 2 * (U + 5) + (r : ℝ) * U) := by
      calc (R : ℝ) * exp (2 * (U + 5) + (r : ℝ) * U)
          ≤ exp (L / 10) * exp (2 * (U + 5) + (r : ℝ) * U) :=
            mul_le_mul_of_nonneg_right hR_le (exp_pos _).le
        _ = exp (L / 10 + 2 * (U + 5) + (r : ℝ) * U) := by rw [← exp_add]; congr 1; ring
    calc ((R : ℝ) * exp (2 * (U + 5) + (r : ℝ) * U)) ^ 2
        ≤ (exp (L / 10 + 2 * (U + 5) + (r : ℝ) * U)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg R) (exp_pos _).le) hRΛ 2
      _ = exp (2 * (L / 10 + 2 * (U + 5) + (r : ℝ) * U)) := (exp_nat_mul _ 2).symm
      _ ≤ exp (L * (1 / 4 : ℝ)) := by
          apply exp_le_exp.mpr
          rw [hL_s100]
          have h21 : s ^ (21 : ℕ) ≤ s ^ (99 : ℕ) := hpow_mono (by norm_num)
          have h1_99 : 1 ≤ s ^ (99 : ℕ) := by simpa using hpow_mono (show 0 ≤ 99 by norm_num)
          have hs_99 : s ≤ s ^ (99 : ℕ) := by simpa using hpow_mono (show 1 ≤ 99 by norm_num)
          have hm : 500 * s ^ (99 : ℕ) ≤ s * s ^ (99 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith [show s * s ^ (99 : ℕ) = s ^ (100 : ℕ) by ring]
  · have hS1_rem : (W : ℝ) * sum_lam ^ 2 ≤ (1 / (4 * U ^ 4)) * (2 * y * A) := by
      have hLHS_le : (W : ℝ) * sum_lam ^ 2 ≤ exp (L / 4) := by
        have hsum_le : sum_lam ≤ exp (L / 10 + 2 * (U + 5) + 2 * (r : ℝ) * U) := by
          calc sum_lam ≤ (R : ℝ) * exp (2 * (U + 5) + 2 * (r : ℝ) * U) := hsum_lam
            _ ≤ exp (L / 10) * exp (2 * (U + 5) + 2 * (r : ℝ) * U) :=
                mul_le_mul_of_nonneg_right hR_le (exp_pos _).le
            _ = exp (L / 10 + 2 * (U + 5) + 2 * (r : ℝ) * U) := by rw [← exp_add]; congr 1; ring
        have hsq : sum_lam ^ 2 ≤ exp (2 * (L / 10 + 2 * (U + 5) + 2 * (r : ℝ) * U)) := by
          calc sum_lam ^ 2 ≤ (exp (L / 10 + 2 * (U + 5) + 2 * (r : ℝ) * U)) ^ 2 :=
                pow_le_pow_left₀ hsum_lam_nn hsum_le 2
            _ = _ := (exp_nat_mul _ 2).symm
        calc (W : ℝ) * sum_lam ^ 2
            ≤ exp (2 * s ^ (45 : ℕ)) * exp (2 * (L / 10 + 2 * (U + 5) + 2 * (r : ℝ) * U)) :=
              mul_le_mul hW_le hsq (sq_nonneg _) (exp_pos _).le
          _ = exp (2 * s ^ (45 : ℕ) + 2 * (L / 10 + 2 * (U + 5) + 2 * (r : ℝ) * U)) := (exp_add _ _).symm
          _ ≤ exp (L / 4) := by
              apply exp_le_exp.mpr; rw [hL_s100]
              have h21 : s ^ (21 : ℕ) ≤ s ^ (45 : ℕ) := hpow_mono (by norm_num)
              have h46 : s ^ (46 : ℕ) ≤ s ^ (100 : ℕ) := hpow_mono (by norm_num)
              have hs45 : s ≤ s ^ (45 : ℕ) := by simpa using hpow_mono (show 1 ≤ 45 by norm_num)
              have h1_45 : 1 ≤ s ^ (45 : ℕ) := by simpa using hpow_mono (show 0 ≤ 45 by norm_num)
              have hm : 1000 * s ^ (45 : ℕ) ≤ s * s ^ (45 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              linarith [show s * s ^ (45 : ℕ) = s ^ (46 : ℕ) by ring]
      have hRHS_ge : exp (L / 4) ≤ (1 / (4 * U ^ 4)) * (2 * y * A) := by
        have h4U : 4 * U ^ (4 : ℕ) ≤ exp (s ^ (40 : ℕ)) := by
          have hU4 : U ^ (4 : ℕ) ≤ s ^ (4 : ℕ) := pow_le_pow_left₀ (by linarith) hUs 4
          have h5 : s ^ (5 : ℕ) ≤ s ^ (40 : ℕ) := hpow_mono (by norm_num)
          have h1 : 4 * s ^ (4 : ℕ) ≤ s * s ^ (4 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith [add_one_le_exp (s ^ (40 : ℕ)), show s * s ^ (4 : ℕ) = s ^ (5 : ℕ) by ring]
        have hinv : exp (-s ^ (40 : ℕ)) ≤ 1 / (4 * U ^ 4) := by
          rw [exp_neg, one_div]; exact inv_anti₀ (by positivity) h4U
        have hyA : exp (L - 4 * s ^ (40 : ℕ)) ≤ 2 * y * A := by
          have h1 : X * exp (-4 * s ^ (40 : ℕ)) ≤ y * A := mul_le_mul hy_ge_X hA_ge (exp_pos _).le (by linarith)
          rw [hX_eq, ← exp_add] at h1
          have h2 : exp (L + -4 * s ^ (40 : ℕ)) = exp (L - 4 * s ^ (40 : ℕ)) := by congr 1; ring
          linarith [mul_pos (lt_of_lt_of_le hX_pos hy_ge_X) hA_pos]
        calc exp (L / 4) ≤ exp (-s ^ (40 : ℕ)) * exp (L - 4 * s ^ (40 : ℕ)) := by
              rw [← exp_add]; apply exp_le_exp.mpr; rw [hL_s100]
              have h41 : s ^ (41 : ℕ) ≤ s ^ (100 : ℕ) := hpow_mono (by norm_num)
              have hm : 100 * s ^ (40 : ℕ) ≤ s * s ^ (40 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              linarith [show s * s ^ (40 : ℕ) = s ^ (41 : ℕ) by ring]
          _ ≤ (1 / (4 * U ^ 4)) * (2 * y * A) := mul_le_mul hinv hyA (exp_pos _).le (by positivity)
      exact hLHS_le.trans hRHS_ge
    have hS1_main : |((G_W : ℝ) / W) * (2 * (⌊y⌋₊ : ℝ) + 1) * Q1 - 2 * y * A| ≤
        (3 / (4 * U ^ 4)) * (2 * y * A) := by
      have hy_floor_err : |(2 * (⌊y⌋₊ : ℝ) + 1) - 2 * y| ≤ 2 := by
        have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
        have h2 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
        rw [abs_le]; constructor <;> linarith
      have h2_le_y : (2 : ℝ) ≤ (1 / (8 * U ^ 4)) * (2 * y) := by
        have h1 : 8 * U ^ (4 : ℕ) ≤ y := by
          have hU4 : U ^ (4 : ℕ) ≤ s ^ (4 : ℕ) := pow_le_pow_left₀ (by linarith) hUs 4
          have h5' := hpow_mono (show 5 ≤ 100 by norm_num)
          have hm : 8 * s ^ (4 : ℕ) ≤ s * s ^ (4 : ℕ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have hL_X : L ≤ X := by rw [hX_eq]; linarith [add_one_le_exp L]
          linarith [show s * s ^ (4 : ℕ) = s ^ (5 : ℕ) by ring]
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (8 * U ^ 4) by positivity)
        have h3 : (1 / (8 * U ^ 4)) * (8 * U ^ (4 : ℕ)) = 1 := by field_simp [show U ≠ 0 by linarith]
        linarith [show (1 / (8 * U ^ 4)) * (2 * y) = 2 * ((1 / (8 * U ^ 4)) * y) by ring]
      have h2y_le : 2 * (⌊y⌋₊ : ℝ) + 1 ≤ 2 * (2 * y) := by
        have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
        have h2 : 1 ≤ y := by linarith [show 1 ≤ X by rw [hX_eq]; exact one_le_exp hL_pos.le]
        linarith
      have hsplit : ((G_W : ℝ) / W) * (2 * (⌊y⌋₊ : ℝ) + 1) * Q1 - 2 * y * A =
          ((G_W : ℝ) / W) * (2 * (⌊y⌋₊ : ℝ) + 1) * (Q1 - S2 ^ r) +
            ((2 * (⌊y⌋₊ : ℝ) + 1) - 2 * y) * A := by rw [hA_eq]; ring
      rw [hsplit]
      have hpart1 : |((G_W : ℝ) / W) * (2 * (⌊y⌋₊ : ℝ) + 1) * (Q1 - S2 ^ r)| ≤ (1 / (4 * U ^ 4)) * (2 * y * A) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        calc ((G_W : ℝ) / W) * (2 * (⌊y⌋₊ : ℝ) + 1) * |Q1 - S2 ^ r|
            ≤ ((G_W : ℝ) / W) * (2 * (2 * y)) * ((1 / (8 * U ^ 4)) * S2 ^ r) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h2y_le (by positivity)) hQ1_err (abs_nonneg _) (by positivity)
          _ = (1 / (4 * U ^ 4)) * (2 * y * A) := by rw [hA_eq]; ring
      have hpart2 : |((2 * (⌊y⌋₊ : ℝ) + 1) - 2 * y) * A| ≤ (1 / (8 * U ^ 4)) * (2 * y * A) := by
        rw [abs_mul, abs_of_nonneg hA_pos.le]
        calc _ ≤ ((1 / (8 * U ^ 4)) * (2 * y)) * A := mul_le_mul_of_nonneg_right (hy_floor_err.trans h2_le_y) hA_pos.le
          _ = (1 / (8 * U ^ 4)) * (2 * y * A) := by ring
      have htri := abs_add_le (((G_W : ℝ) / W) * (2 * (⌊y⌋₊ : ℝ) + 1) * (Q1 - S2 ^ r))
        (((2 * (⌊y⌋₊ : ℝ) + 1) - 2 * y) * A)
      have h38 : (1 / (4 * U ^ 4) : ℝ) * (2 * y * A) + (1 / (8 * U ^ 4)) * (2 * y * A) ≤ (3 / (4 * U ^ 4)) * (2 * y * A) := by
        have hnn : 0 ≤ 2 * y * A := by positivity
        have hc : (1 / (4 * U ^ 4) : ℝ) + 1 / (8 * U ^ 4) ≤ 3 / (4 * U ^ 4) := by
          have hU4p : 0 < U ^ 4 := by positivity
          field_simp [hU4p.ne']; norm_num
        nlinarith
      linarith
    have htri := abs_add_le (S_sum - ((G_W : ℝ) / W) * (2 * (⌊y⌋₊ : ℝ) + 1) * Q1)
      (((G_W : ℝ) / W) * (2 * (⌊y⌋₊ : ℝ) + 1) * Q1 - 2 * y * A)
    rw [sub_add_sub_cancel] at htri
    have h14_34 : (1 / (4 * U ^ 4)) * (2 * y * A) + (3 / (4 * U ^ 4)) * (2 * y * A) =
        (1 / U ^ 4) * (2 * y * A) := by ring
    linarith [htri, hS1_crt, hS1_rem, hS1_main, h14_34]

private lemma S2_single_q_bound {r W B G_W : ℕ}
    {c₂ C d₁ X L U s α_s γ α S1 S2 main1 main2 A P_card sum_Q2 S2_val E_BV inv_sum : ℝ}
    (hr16 : 16 ≤ r) (hW_pos : 1 ≤ W) (hB_ne : (B : ℝ) ≠ 0)
    (hK_eq : ((W * B).totient : ℝ) / ((W * B : ℕ) : ℝ) = ((W.totient : ℝ) / W) * ((B.totient : ℝ) / B))
    (hB_frac_ge : (1 / 2 : ℝ) ≤ (B.totient : ℝ) / B)
    (hc₂ : 0 < c₂) (hC : 0 < C) (hd₁ : 0 < d₁)
    (hX_pos : 0 < X) (hL_s100 : L = s ^ (100 : ℕ)) (hU10 : 10 ≤ U) (hUs : U ≤ s)
    (hs6 : 10 ^ 6 ≤ s) (hsc₂ : 1000 / c₂ ≤ s) (hsC : 100 * C ≤ s) (hsd₁ : 10000 / d₁ ≤ s)
    (hr_le : (r : ℝ) ≤ s ^ (20 : ℕ)) (hW_le : (W : ℝ) ≤ exp (2 * s ^ (45 : ℕ)))
    (hP_ge : (1 / 10 : ℝ) * X / L ≤ P_card)
    (hrα_eq : (r : ℝ) * α_s = L / 10)
    (hγ_pos : 0 < γ) (hα2_ge : d₁ * (U / 10) * γ ≤ α ^ 2)
    (hmain1_eq : main1 = ((W * B).totient : ℝ) / ((W * B : ℕ) : ℝ) * α_s * α)
    (hmain2_eq : main2 = ((W * B).totient : ℝ) / ((W * B : ℕ) : ℝ) * α_s * γ)
    (hmain1_pos : 0 < main1) (hmain2_pos : 0 < main2)
    (hS1_pos : 0 < S1) (hS2_pos : 0 < S2)
    (hS1_err : |S1 - main1| ≤ (1 / s ^ (20 : ℕ)) * main1)
    (hS2_err : |S2 - main2| ≤ (1 / s ^ (20 : ℕ)) * main2)
    (hA_eq : A = ((G_W : ℝ) / W) * S2 ^ r) (hA_ge : exp (-4 * s ^ (40 : ℕ)) ≤ A)
    (hQ2_sum_err : |sum_Q2 - (r : ℝ) * (S2 ^ (r - 1) * S1 ^ 2)| ≤
      (1 / (8 * U ^ 4)) * ((r : ℝ) * (S2 ^ (r - 1) * S1 ^ 2)))
    (hinv_sum : inv_sum ≤ U + 5)
    (hEBV_nn : 0 ≤ E_BV) (hEBV_le : E_BV ≤ C * X * exp (-c₂ * s ^ (50 : ℕ)))
    (hq_crt : |S2_val - ((G_W : ℝ) / W.totient) * P_card * sum_Q2| ≤
      (r : ℝ) * W * (exp (2 * (U + 5) + (r : ℝ) * U)) ^ 2 *
        √((2 * X / W.totient) * exp (18 * (r : ℝ) ^ 2 * inv_sum) * E_BV)) :
    let M₂ := ((B.totient : ℝ) / B) * P_card * (L / 10) * (α ^ 2 / γ) * A
    |S2_val - M₂| ≤ (1 / U ^ 4) * M₂ := by
  intro M₂
  have hs_pos : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → s ^ a ≤ s ^ b := fun hab => pow_le_pow_right₀ hs1 hab
  have hL_pos : 0 < L := by rw [hL_s100]; positivity
  have hA_pos : 0 < A := lt_of_lt_of_le (exp_pos _) hA_ge
  have hP_pos : 0 < P_card := lt_of_lt_of_le (by positivity) hP_ge
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hW_ne : (W : ℝ) ≠ 0 := by exact_mod_cast (by omega : W ≠ 0)
  have hWt_ne : (W.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hW_pos).ne'
  have hα_pos_sq : 0 < α ^ 2 := lt_of_lt_of_le (by positivity) hα2_ge
  have hM2_pos : 0 < M₂ := by
    dsimp only [M₂]
    have hBf_pos : (0 : ℝ) < (B.totient : ℝ) / B := lt_of_lt_of_le (by norm_num) hB_frac_ge
    positivity
  let M₂_raw : ℝ := ((G_W : ℝ) / W.totient) * P_card * ((r : ℝ) * (S2 ^ (r - 1) * S1 ^ 2))
  let ρ₁ : ℝ := S1 / main1
  let ρ₂ : ℝ := S2 / main2
  have hM2_raw_eq : M₂_raw = M₂ * (ρ₁ ^ 2 / ρ₂) := by
    have hS2_pow : S2 ^ (r - 1) * S2 = S2 ^ r := by
      have hr_eq : r - 1 + 1 = r := by omega
      rw [← pow_succ, hr_eq]
    have hS2_r1 : S2 ^ (r - 1) = S2 ^ r / S2 := by
      rw [eq_div_iff hS2_pos.ne']; exact hS2_pow
    dsimp only [M₂_raw, M₂, ρ₁, ρ₂]
    rw [hA_eq, hmain1_eq, hmain2_eq, hK_eq, ← hrα_eq, hS2_r1]
    have hm1_ne : ((W.totient : ℝ) / W * ((B.totient : ℝ) / B) * α_s * α) ≠ 0 := by
      rw [← hK_eq, ← hmain1_eq]; exact hmain1_pos.ne'
    have hm2_ne : ((W.totient : ℝ) / W * ((B.totient : ℝ) / B) * α_s * γ) ≠ 0 := by
      rw [← hK_eq, ← hmain2_eq]; exact hmain2_pos.ne'
    have hBt_ne : (B.totient : ℝ) ≠ 0 := fun h0 => hm1_ne (by simp [h0])
    have hαs_ne : α_s ≠ 0 := fun h0 => hm1_ne (by simp [h0])
    have hα_ne : α ≠ 0 := fun h0 => hm1_ne (by simp [h0])
    field_simp [hW_ne, hWt_ne, hB_ne, hBt_ne, hαs_ne, hα_ne, hS2_pos.ne', hγ_pos.ne', hm1_ne, hm2_ne]
  have hs20_inv : 1 / s ^ (20 : ℕ) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : s ≤ s ^ (20 : ℕ) := by simpa using hpow_mono (show 1 ≤ 20 by norm_num)
    linarith only [this, hs6]
  have hρ1_err : |ρ₁ - 1| ≤ 1 / s ^ (20 : ℕ) := by
    dsimp only [ρ₁]; rw [div_sub_one hmain1_pos.ne', abs_div, abs_of_pos hmain1_pos, div_le_iff₀ hmain1_pos]
    exact hS1_err
  have hρ2_err : |ρ₂ - 1| ≤ 1 / s ^ (20 : ℕ) := by
    dsimp only [ρ₂]; rw [div_sub_one hmain2_pos.ne', abs_div, abs_of_pos hmain2_pos, div_le_iff₀ hmain2_pos]
    exact hS2_err
  have hρ_ratio : |ρ₁ ^ 2 / ρ₂ - 1| ≤ 1 / (4 * U ^ 4) := by
    have hρ2_ge : (1 / 2 : ℝ) ≤ ρ₂ := by have := (abs_le.mp hρ2_err).1; linarith only [this, hs20_inv]
    have hρ1_le : ρ₁ ≤ 2 := by have := (abs_le.mp hρ1_err).2; linarith only [this, hs20_inv]
    have hρ1_nn : 0 ≤ ρ₁ := div_nonneg hS1_pos.le hmain1_pos.le
    have hnum : |ρ₁ ^ 2 - ρ₂| ≤ 4 / s ^ (20 : ℕ) := by
      have h1 : ρ₁ ^ 2 - ρ₂ = (ρ₁ - 1) * (ρ₁ + 1) - (ρ₂ - 1) := by ring
      rw [h1]
      have h2 := abs_sub ((ρ₁ - 1) * (ρ₁ + 1)) (ρ₂ - 1)
      rw [abs_mul, abs_of_nonneg (a := ρ₁ + 1) (by linarith only [hρ1_nn])] at h2
      have h3 : |ρ₁ - 1| * (ρ₁ + 1) ≤ (1 / s ^ (20 : ℕ)) * 3 :=
        mul_le_mul hρ1_err (by linarith only [hρ1_le]) (by linarith only [hρ1_nn]) (by positivity)
      linarith only [h2, h3, hρ2_err, show (1 / s ^ (20 : ℕ)) * 3 + 1 / s ^ (20 : ℕ) = 4 / s ^ (20 : ℕ) by ring]
    have hdiv : |ρ₁ ^ 2 / ρ₂ - 1| ≤ 8 / s ^ (20 : ℕ) := by
      rw [div_sub_one (by linarith only [hρ2_ge]), abs_div, abs_of_pos (a := ρ₂) (by linarith only [hρ2_ge])]
      calc |ρ₁ ^ 2 - ρ₂| / ρ₂ ≤ (4 / s ^ (20 : ℕ)) / (1 / 2 : ℝ) :=
            div_le_div₀ (by positivity) hnum (by norm_num) hρ2_ge
        _ = 8 / s ^ (20 : ℕ) := by ring
    have h8_le : 8 / s ^ (20 : ℕ) ≤ 1 / (4 * U ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hU4 : U ^ (4 : ℕ) ≤ s ^ (4 : ℕ) := pow_le_pow_left₀ (by linarith only [hU10]) hUs 4
      have h5 : s ^ (5 : ℕ) ≤ s ^ (20 : ℕ) := hpow_mono (by norm_num)
      have hm : 32 * s ^ (4 : ℕ) ≤ s * s ^ (4 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
      linarith only [hU4, h5, hm, show s * s ^ (4 : ℕ) = s ^ (5 : ℕ) by ring]
    exact hdiv.trans h8_le
  have hM2_raw_err : |M₂_raw - M₂| ≤ (1 / (4 * U ^ 4)) * M₂ := by
    rw [hM2_raw_eq, show M₂ * (ρ₁ ^ 2 / ρ₂) - M₂ = M₂ * (ρ₁ ^ 2 / ρ₂ - 1) by ring,
      abs_mul, abs_of_pos hM2_pos, mul_comm]
    exact mul_le_mul_of_nonneg_right hρ_ratio hM2_pos.le
  have hM2_raw_le : M₂_raw ≤ 2 * M₂ := by
    have h1 := (abs_le.mp hM2_raw_err).2
    have h2 : (1 / (4 * U ^ 4) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hU4 : (1 : ℝ) ≤ U ^ 4 := one_le_pow₀ (by linarith only [hU10])
      linarith only [hU4]
    have h3 := mul_le_mul_of_nonneg_right h2 hM2_pos.le
    linarith only [h1, h3]
  have hQ2_tot : |((G_W : ℝ) / W.totient) * P_card * sum_Q2 - M₂_raw| ≤ (1 / (4 * U ^ 4)) * M₂ := by
    have hfac_eq : ((G_W : ℝ) / W.totient) * P_card * sum_Q2 - M₂_raw =
        ((G_W : ℝ) / W.totient) * P_card * (sum_Q2 - (r : ℝ) * (S2 ^ (r - 1) * S1 ^ 2)) := by
      dsimp only [M₂_raw]; ring
    rw [hfac_eq, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ ((G_W : ℝ) / W.totient) * P_card * ((1 / (8 * U ^ 4)) * ((r : ℝ) * (S2 ^ (r - 1) * S1 ^ 2))) :=
          mul_le_mul_of_nonneg_left hQ2_sum_err (by positivity)
      _ = (1 / (8 * U ^ 4)) * M₂_raw := by dsimp only [M₂_raw]; ring
      _ ≤ (1 / (8 * U ^ 4)) * (2 * M₂) := mul_le_mul_of_nonneg_left hM2_raw_le (by positivity)
      _ = (1 / (4 * U ^ 4)) * M₂ := by ring
  have hBV_rem_bd : (r : ℝ) * W * (exp (2 * (U + 5) + (r : ℝ) * U)) ^ 2 *
        √((2 * X / W.totient) * exp (18 * (r : ℝ) ^ 2 * inv_sum) * E_BV) ≤
      (1 / (4 * U ^ 4)) * M₂ := by
    have hWt_ge1 : (1 : ℝ) ≤ (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW_pos
    have hrad_le : (2 * X / W.totient) * exp (18 * (r : ℝ) ^ 2 * inv_sum) * E_BV ≤
        2 * X * exp (18 * (r : ℝ) ^ 2 * (U + 5)) * (C * X * exp (-c₂ * s ^ (50 : ℕ))) := by
      have h2X : 2 * X / (W.totient : ℝ) ≤ 2 * X := div_le_self (by positivity) hWt_ge1
      have hexp1 : exp (18 * (r : ℝ) ^ 2 * inv_sum) ≤ exp (18 * (r : ℝ) ^ 2 * (U + 5)) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left hinv_sum (by positivity))
      exact mul_le_mul (mul_le_mul h2X hexp1 (exp_pos _).le (by positivity)) hEBV_le hEBV_nn (by positivity)
    have hBV_fac : (r : ℝ) * W * (exp (2 * (U + 5) + (r : ℝ) * U)) ^ 2 *
          √(2 * X * exp (18 * (r : ℝ) ^ 2 * (U + 5)) * (C * X * exp (-c₂ * s ^ (50 : ℕ)))) ≤
        X * √(2 * C) * exp (s ^ (20 : ℕ) + 2 * s ^ (45 : ℕ) + 4 * (U + 5) + 2 * (r : ℝ) * U +
          9 * (r : ℝ) ^ 2 * (U + 5) - (c₂ / 2) * s ^ (50 : ℕ)) := by
      have hr_exp : (r : ℝ) ≤ exp (s ^ (20 : ℕ)) := hr_le.trans (by linarith [add_one_le_exp (s ^ (20 : ℕ))])
      have hΛ2 : (exp (2 * (U + 5) + (r : ℝ) * U)) ^ 2 = exp (4 * (U + 5) + 2 * (r : ℝ) * U) := by
        rw [← exp_nat_mul]; congr 1; push_cast; ring
      have hsqrt_eq : √(2 * X * exp (18 * (r : ℝ) ^ 2 * (U + 5)) * (C * X * exp (-c₂ * s ^ (50 : ℕ)))) =
          X * √(2 * C) * exp (9 * (r : ℝ) ^ 2 * (U + 5) - (c₂ / 2) * s ^ (50 : ℕ)) := by
        have hrew : 2 * X * exp (18 * (r : ℝ) ^ 2 * (U + 5)) * (C * X * exp (-c₂ * s ^ (50 : ℕ))) =
            X ^ 2 * (2 * C) * (exp (9 * (r : ℝ) ^ 2 * (U + 5) - (c₂ / 2) * s ^ (50 : ℕ))) ^ 2 := by
          rw [← exp_nat_mul]; push_cast
          have h1 : exp (18 * (r : ℝ) ^ 2 * (U + 5)) * exp (-c₂ * s ^ (50 : ℕ)) =
              exp (2 * (9 * (r : ℝ) ^ 2 * (U + 5) - (c₂ / 2) * s ^ (50 : ℕ))) := by
            rw [← exp_add]; congr 1; ring
          calc 2 * X * exp (18 * (r : ℝ) ^ 2 * (U + 5)) * (C * X * exp (-c₂ * s ^ (50 : ℕ)))
              = X ^ 2 * (2 * C) * (exp (18 * (r : ℝ) ^ 2 * (U + 5)) * exp (-c₂ * s ^ (50 : ℕ))) := by ring
            _ = _ := by rw [h1]
        rw [hrew, Real.sqrt_mul (by positivity : 0 ≤ X ^ 2 * (2 * C)), Real.sqrt_mul (sq_nonneg X),
          Real.sqrt_sq hX_pos.le, Real.sqrt_sq (exp_pos _).le]
      rw [hΛ2, hsqrt_eq]
      have hrW : (r : ℝ) * W ≤ exp (s ^ (20 : ℕ) + 2 * s ^ (45 : ℕ)) := by
        rw [exp_add]; exact mul_le_mul hr_exp hW_le (Nat.cast_nonneg W) (exp_pos _).le
      have h1 := mul_le_mul_of_nonneg_right hrW (by positivity : 0 ≤ exp (4 * (U + 5) + 2 * (r : ℝ) * U) *
        (X * √(2 * C) * exp (9 * (r : ℝ) ^ 2 * (U + 5) - (c₂ / 2) * s ^ (50 : ℕ))))
      have h2 : exp (s ^ (20 : ℕ) + 2 * s ^ (45 : ℕ)) *
            (exp (4 * (U + 5) + 2 * (r : ℝ) * U) *
              (X * √(2 * C) * exp (9 * (r : ℝ) ^ 2 * (U + 5) - (c₂ / 2) * s ^ (50 : ℕ)))) =
          X * √(2 * C) * exp (s ^ (20 : ℕ) + 2 * s ^ (45 : ℕ) + 4 * (U + 5) + 2 * (r : ℝ) * U +
            9 * (r : ℝ) ^ 2 * (U + 5) - (c₂ / 2) * s ^ (50 : ℕ)) := by
        calc _ = X * √(2 * C) * (exp (s ^ (20 : ℕ) + 2 * s ^ (45 : ℕ)) * exp (4 * (U + 5) + 2 * (r : ℝ) * U) *
                exp (9 * (r : ℝ) ^ 2 * (U + 5) - (c₂ / 2) * s ^ (50 : ℕ))) := by ring
          _ = _ := by rw [← exp_add, ← exp_add]; congr 2; ring
      linarith
    have hM2_ge : (1 / 2 : ℝ) * P_card * (L / 10) * (d₁ * (U / 10)) * A ≤ M₂ := by
      dsimp only [M₂]
      have hαγ : d₁ * (U / 10) ≤ α ^ 2 / γ := (le_div_iff₀ hγ_pos).mpr hα2_ge
      have h1 : (1 / 2 : ℝ) * P_card * (L / 10) ≤ ((B.totient : ℝ) / B) * P_card * (L / 10) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB_frac_ge hP_pos.le) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul h1 hαγ (by positivity) (by positivity)) hA_pos.le
    have hstep1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad_le)
      (show 0 ≤ (r : ℝ) * W * (exp (2 * (U + 5) + (r : ℝ) * U)) ^ 2 by positivity)
    have hstep2 := bv_rem_le_main hL_s100 hU10 hUs hs6 hsc₂ hsC hsd₁ hc₂ hd₁ hX_pos
      hr_pos.le hr_le hP_ge hA_ge hBV_fac
    exact (hstep1.trans hstep2).trans (mul_le_mul_of_nonneg_left hM2_ge (by positivity))
  have htri1 := abs_add_le
    (S2_val - ((G_W : ℝ) / W.totient) * P_card * sum_Q2)
    (((G_W : ℝ) / W.totient) * P_card * sum_Q2 - M₂)
  rw [sub_add_sub_cancel] at htri1
  have htri2 := abs_add_le (((G_W : ℝ) / W.totient) * P_card * sum_Q2 - M₂_raw) (M₂_raw - M₂)
  rw [sub_add_sub_cancel] at htri2
  have hsum34 : (1 / (4 * U ^ 4)) * M₂ + (1 / (4 * U ^ 4)) * M₂ + (1 / (4 * U ^ 4)) * M₂ ≤ (1 / U ^ 4) * M₂ := by
    have h1 : (1 / (4 * U ^ 4)) * M₂ + (1 / (4 * U ^ 4)) * M₂ + (1 / (4 * U ^ 4)) * M₂ = (3 / (4 * U ^ 4)) * M₂ := by ring
    have h2 : (3 / (4 * U ^ 4) : ℝ) ≤ 1 / U ^ 4 := by
      have hU4p : 0 < U ^ 4 := by positivity
      field_simp [hU4p.ne']; norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_right h2 hM2_pos.le
  linarith only [htri1, htri2, hq_crt, hBV_rem_bd, hQ2_tot, hM2_raw_err, hsum34]

private lemma sum_Q2_err_of_pointwise {r : ℕ} {Q2 : Fin r → ℝ} {T eps1 eps2 : ℝ}
    (hT : 0 ≤ T) (heps : eps1 ≤ eps2) (hpt : ∀ i₀ : Fin r, |Q2 i₀ - T| ≤ eps1 * T) :
    |(∑ i₀ : Fin r, Q2 i₀) - (r : ℝ) * T| ≤ eps2 * ((r : ℝ) * T) := by
  have hconst : (r : ℝ) * T = ∑ _i₀ : Fin r, T := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hconst, ← sum_sub_distrib]
  calc |(∑ i₀ : Fin r, (Q2 i₀ - T))| ≤ ∑ i₀ : Fin r, |Q2 i₀ - T| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i₀ : Fin r, eps2 * T := sum_le_sum fun i₀ _ => (hpt i₀).trans (mul_le_mul_of_nonneg_right heps hT)
    _ = eps2 * ∑ _i₀ : Fin r, T := (mul_sum _ _ _).symm

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1.H4 := by
  rintro ⟨hH1_1, hH1_2, hH1_3⟩ hH2 hH3
  intro c c₁ c₂ C d₁ hc _hc₁ hc₂ hC hd₁
  filter_upwards [eventually_scale_s c c₂ C d₁] with x hx
  intro X L U y r P V T hP_card B M H g hB _hB_exp hBV_pt hBV_sum hH_card hH_props
    hg_meas hg01 hg_anti hg_supp γ α hγ_ge hmom1 hmom2 hα2_ge
  let s : ℝ := L ^ (1 / 100 : ℝ)
  obtain ⟨hL1000, hU10, hlogU1, hUs, hs6, hsc, hsc₂, hsC, hsd₁⟩ := hx
  have hL_pos : 0 < L := by linarith only [hL1000]
  have hs_pos : 0 < s := by linarith only [hs6]
  have hs1 : 1 ≤ s := by linarith only [hs6]
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → s ^ a ≤ s ^ b := fun hab => pow_le_pow_right₀ hs1 hab
  have hX_pos : 0 < X := by
    by_contra hle; push Not at hle
    have hX0 : X = 0 := le_antisymm hle (Nat.cast_nonneg x)
    have : L = 0 := by dsimp only [L]; rw [hX0, log_zero]
    linarith only [hL1000, this]
  have hX_eq_expL : X = exp L := (exp_log hX_pos).symm
  have hs_pow : ∀ (k : ℕ), L ^ ((k : ℝ) / 100 : ℝ) = s ^ k := fun k => by
    dsimp only [s]; rw [← rpow_natCast, ← rpow_mul hL_pos.le]; congr 1; ring
  have hL_s100 : L = s ^ (100 : ℕ) := by
    have := hs_pow 100; norm_num at this; exact this
  have hL15 : L ^ (1 / 5 : ℝ) = s ^ (20 : ℕ) := by
    have := hs_pow 20; norm_num at this; exact this
  have hL920 : L ^ (9 / 20 : ℝ) = s ^ (45 : ℕ) := by
    have := hs_pow 45; norm_num at this; exact this
  have hL12 : √L = s ^ (50 : ℕ) := by
    rw [Real.sqrt_eq_rpow]
    have := hs_pow 50; norm_num at this; exact this
  let D₀ : ℕ := ⌊L ^ (9 / 20 : ℝ)⌋₊
  let S_W : Finset ℕ := (Nat.primesLE D₀).filter (fun p => ¬ p ∣ B)
  let W : ℕ := ∏ p ∈ S_W, p
  let K : ℕ := W * B
  let α_s : ℝ := (L / 10) / (r : ℝ)
  let R : ℕ := ⌊exp ((r : ℝ) * α_s)⌋₊
  have hr_eq_fl : (r : ℝ) = (⌊s ^ (20 : ℕ)⌋₊ : ℝ) := by dsimp only [r]; rw [hL15]
  have hr_le : (r : ℝ) ≤ s ^ (20 : ℕ) := by rw [hr_eq_fl]; exact Nat.floor_le (by positivity)
  have hr_ge : (1 / 2 : ℝ) * s ^ (20 : ℕ) ≤ (r : ℝ) := by
    have hlt := Nat.lt_floor_add_one (s ^ (20 : ℕ))
    have h1 : s ≤ s ^ (20 : ℕ) := by simpa using hpow_mono (show 1 ≤ 20 by norm_num)
    linarith only [hr_eq_fl, hlt, h1, hs6]
  have hr16 : 16 ≤ r := by
    have h1 : s ≤ s ^ (20 : ℕ) := by simpa using hpow_mono (show 1 ≤ 20 by norm_num)
    have h2 : (16 : ℝ) ≤ (r : ℝ) := by linarith only [hr_ge, h1, hs6]
    exact_mod_cast h2
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hD_eq_fl : (D₀ : ℝ) = (⌊s ^ (45 : ℕ)⌋₊ : ℝ) := by dsimp only [D₀]; rw [hL920]
  have hD_le : (D₀ : ℝ) ≤ s ^ (45 : ℕ) := by rw [hD_eq_fl]; exact Nat.floor_le (by positivity)
  have hD_ge : (1 / 2 : ℝ) * s ^ (45 : ℕ) ≤ (D₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (s ^ (45 : ℕ))
    have h1 : s ≤ s ^ (45 : ℕ) := by simpa using hpow_mono (show 1 ≤ 45 by norm_num)
    linarith only [hD_eq_fl, hlt, h1, hs6]
  have hD6 : 6 ≤ D₀ := by
    have h1 : s ≤ s ^ (45 : ℕ) := by simpa using hpow_mono (show 1 ≤ 45 by norm_num)
    have h2 : (6 : ℝ) ≤ (D₀ : ℝ) := by linarith only [hD_ge, h1, hs6]
    exact_mod_cast h2
  have hD_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast (by omega : 0 < D₀)
  have hr2_le : (r : ℝ) ^ 2 ≤ s ^ (40 : ℕ) := by
    have h1 := pow_le_pow_left₀ hr_pos.le hr_le 2
    linarith only [h1, show (s ^ (20 : ℕ)) ^ 2 = s ^ (40 : ℕ) by ring]
  have h4r2_le_D : 4 * r ^ 2 ≤ D₀ := by
    have h5 : s ^ (41 : ℕ) ≤ s ^ (45 : ℕ) := hpow_mono (by norm_num)
    have hm : 8 * s ^ (40 : ℕ) ≤ s * s ^ (40 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
    have h1 : (4 * r ^ 2 : ℝ) ≤ (D₀ : ℝ) := by
      linarith only [hr2_le, hD_ge, h5, hm, show s * s ^ (40 : ℕ) = s ^ (41 : ℕ) by ring]
    exact_mod_cast h1
  have hα_pos : 0 < α_s := by dsimp only [α_s]; positivity
  have hrα_eq : (r : ℝ) * α_s = L / 10 := mul_div_cancel₀ (L / 10) hr_pos.ne'
  have hα_ge : (1 / 10 : ℝ) * s ^ (80 : ℕ) ≤ α_s := by
    dsimp only [α_s]
    rw [le_div_iff₀ hr_pos, hL_s100]
    have h1 := mul_le_mul_of_nonneg_left hr_le (show (0 : ℝ) ≤ (1 / 10 : ℝ) * s ^ (80 : ℕ) by positivity)
    linarith only [h1, show (1 / 10 : ℝ) * s ^ (80 : ℕ) * s ^ (20 : ℕ) = s ^ (100 : ℕ) / 10 by ring]
  have hR_ge_D : D₀ ≤ R := by
    apply Nat.le_floor
    rw [hrα_eq, hL_s100]
    have h46 : s ^ (46 : ℕ) ≤ s ^ (100 : ℕ) := hpow_mono (by norm_num)
    have hm : 10 * s ^ (45 : ℕ) ≤ s * s ^ (45 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
    have h1 : s ^ (45 : ℕ) ≤ s ^ (100 : ℕ) / 10 := by
      linarith only [h46, hm, show s * s ^ (45 : ℕ) = s ^ (46 : ℕ) by ring]
    linarith only [hD_le, h1, add_one_le_exp (s ^ (100 : ℕ) / 10)]
  have hR1 : 1 ≤ R := (by omega : 1 ≤ D₀).trans hR_ge_D
  have hR_le_exp : (R : ℝ) ≤ exp (L / 10) := by
    dsimp only [R]; rw [hrα_eq]; exact Nat.floor_le (exp_nonneg _)
  have hRx : R < x / 2 := by
    have h9 : (10 : ℝ) ≤ exp (9 * L / 10) := by linarith only [hL1000, add_one_le_exp (9 * L / 10)]
    have hmul : exp (L / 10) * exp (9 * L / 10) = exp L := by rw [← exp_add]; congr 1; ring
    have h10 : 10 * exp (L / 10) ≤ exp L := by
      have := mul_le_mul_of_nonneg_left h9 (exp_pos (L / 10)).le
      linarith only [this, hmul]
    have hge1 : 1 ≤ exp (L / 10) := one_le_exp (by linarith only [hL1000])
    have hR_lt : (R : ℝ) < X / 2 - 1 := by rw [hX_eq_expL]; linarith only [hR_le_exp, h10, hge1]
    have h2 : (x : ℝ) ≤ 2 * ((x / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : x ≤ 2 * (x / 2) + 1)
    have : (R : ℝ) < ((x / 2 : ℕ) : ℝ) := by linarith only [hR_lt, h2]
    exact_mod_cast this
  have hDx : D₀ < x / 2 := lt_of_le_of_lt hR_ge_D hRx
  have hSW_prime : ∀ p ∈ S_W, p.Prime := fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hW_props := prod_primes_squarefree_and_props hSW_prime
  have hW_sqf : Squarefree W := hW_props.1
  have hW_pf : W.primeFactors = S_W := hW_props.2
  have hW_pos : 1 ≤ W := Nat.pos_of_ne_zero hW_sqf.ne_zero
  have hW_le_D0 : ∀ p ∈ W.primeFactors, p ≤ D₀ := fun p hp =>
    (Nat.mem_primesLE.mp (mem_filter.mp (hW_pf ▸ hp)).1).1
  have hWB_cop : W.Coprime B := by
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    have hpp := hSW_prime p hp
    have hndvd : ¬ p ∣ B := (mem_filter.mp hp).2
    rcases hB with rfl | hBp
    · exact Nat.coprime_one_right p
    · exact (Nat.coprime_primes hpp hBp).mpr fun heq => hndvd (heq ▸ dvd_rfl)
  have hK_primes : ∀ p : ℕ, p.Prime → p ≤ D₀ → p ∣ K := by
    intro p hpp hpD
    by_cases hpB : p ∣ B
    · exact dvd_mul_of_dvd_right hpB W
    · exact dvd_mul_of_dvd_left (dvd_prod_of_mem id (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpD, hpp⟩, hpB⟩)) B
  have hW_le_4D : (W : ℝ) ≤ (4 : ℝ) ^ D₀ := by
    dsimp only [W]
    rw [Nat.cast_prod]
    have h1 := prod_subset_le_of_one_le (filter_subset (fun p => ¬ p ∣ B) (Nat.primesLE D₀)) fun p hp =>
      (Nat.mem_primesLE.mp hp).2.one_lt.le
    exact h1.trans (hH1_1 D₀)
  have hW_le_exp : (W : ℝ) ≤ exp (2 * s ^ (45 : ℕ)) := by
    have hlog4 : log (4 : ℝ) ≤ 2 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, log_pow]; push_cast; linarith only [Real.log_two_lt_d9]
    have hmul : (D₀ : ℝ) * log 4 ≤ 2 * s ^ (45 : ℕ) := by
      have h1 := mul_le_mul hD_le hlog4 (log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) (by positivity)
      linarith only [h1]
    calc (W : ℝ) ≤ (4 : ℝ) ^ D₀ := hW_le_4D
      _ = exp ((D₀ : ℝ) * log 4) := by rw [← rpow_natCast, rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
      _ ≤ exp (2 * s ^ (45 : ℕ)) := exp_le_exp.mpr hmul
  have hWR2 : W * R ^ 2 ≤ ⌊X ^ (1 / 3 : ℝ)⌋₊ := by
    apply Nat.le_floor
    rw [hX_eq_expL, ← exp_mul]
    have hR2 : (R : ℝ) ^ 2 ≤ exp (L / 5) := by
      calc (R : ℝ) ^ 2 ≤ (exp (L / 10)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_exp 2
        _ = exp (2 * (L / 10)) := (exp_nat_mul _ 2).symm
        _ = exp (L / 5) := by congr 1; ring
    have h1 : ((W * R ^ 2 : ℕ) : ℝ) ≤ exp (2 * s ^ (45 : ℕ) + L / 5) := by
      push_cast
      calc (W : ℝ) * (R : ℝ) ^ 2 ≤ exp (2 * s ^ (45 : ℕ)) * exp (L / 5) :=
            mul_le_mul hW_le_exp hR2 (sq_nonneg _) (exp_pos _).le
        _ = exp (2 * s ^ (45 : ℕ) + L / 5) := (exp_add _ _).symm
    have h2 : 2 * s ^ (45 : ℕ) + L / 5 ≤ L * (1 / 3 : ℝ) := by
      rw [hL_s100]
      have h46 : s ^ (46 : ℕ) ≤ s ^ (100 : ℕ) := hpow_mono (by norm_num)
      have hm : 20 * s ^ (45 : ℕ) ≤ s * s ^ (45 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
      linarith only [h46, hm, show s * s ^ (45 : ℕ) = s ^ (46 : ℕ) by ring, show (0 : ℝ) ≤ s ^ (100 : ℕ) by positivity]
    exact h1.trans (exp_le_exp.mpr h2)
  have hy_ge_2r2x : 2 * r ^ 2 * x ≤ ⌊y⌋₊ := by
    apply Nat.le_floor
    have hy_ge : c * s ^ (99 : ℕ) * X ≤ y := by
      dsimp only [y]
      rw [hL_s100]
      have hdiv : s ^ (99 : ℕ) ≤ s ^ (100 : ℕ) * log U / U := by
        rw [le_div_iff₀ (by linarith only [hU10])]
        have h1 : s ^ (99 : ℕ) * U ≤ s ^ (99 : ℕ) * s := mul_le_mul_of_nonneg_left hUs (by positivity)
        have h2 : s ^ (100 : ℕ) ≤ s ^ (100 : ℕ) * log U := le_mul_of_one_le_right (by positivity) hlogU1
        linarith only [h1, h2, show s ^ (99 : ℕ) * s = s ^ (100 : ℕ) by ring]
      have h1 := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ c * X by positivity)
      linarith only [h1, show c * X * (s ^ (100 : ℕ) * log U / U) = c * X * s ^ (100 : ℕ) * log U / U by ring,
        show c * X * s ^ (99 : ℕ) = c * s ^ (99 : ℕ) * X by ring]
    have hcs : 100 ≤ c * s := by have := (div_le_iff₀ hc).mp hsc; linarith only [this]
    have h40_98 : 2 * s ^ (40 : ℕ) ≤ 100 * s ^ (98 : ℕ) := by
      have := hpow_mono (show 40 ≤ 98 by norm_num); linarith only [this, show (0 : ℝ) ≤ s ^ (40 : ℕ) by positivity]
    have h99 : 100 * s ^ (98 : ℕ) ≤ c * s ^ (99 : ℕ) := by
      have h1 := mul_le_mul_of_nonneg_right hcs (show 0 ≤ s ^ (98 : ℕ) by positivity)
      linarith only [h1, show c * s * s ^ (98 : ℕ) = c * s ^ (99 : ℕ) by ring]
    push_cast
    exact (mul_le_mul_of_nonneg_right ((by linarith only [hr2_le] : (2 : ℝ) * (r : ℝ) ^ 2 ≤ 2 * s ^ (40 : ℕ)).trans (h40_98.trans h99)) hX_pos.le).trans hy_ge
  have hy_ge_X : X ≤ y := by
    have h1 : ((2 * r ^ 2 * x : ℕ) : ℝ) ≤ y :=
      (by exact_mod_cast hy_ge_2r2x : ((2 * r ^ 2 * x : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le (by dsimp only [y]; positivity))
    push_cast at h1
    have h2r : (1 : ℝ) ≤ 2 * (r : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
      have : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one this 2
      linarith only [this]
    have := mul_le_mul_of_nonneg_right h2r hX_pos.le
    linarith only [this, h1]
  let eH : Fin r ≃ ↥H := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hH_card)).symm
  let h : Fin r → ℕ := fun i => (eH i).1
  have hh_inj : Function.Injective h := fun i j heq => eH.injective (Subtype.ext heq)
  have hh_props : ∀ i : Fin r, (h i).Prime ∧ r < h i ∧ h i ≤ 2 * r ^ 2 := fun i => hH_props (eH i).1 (eH i).2
  have hlogD_le : log (D₀ : ℝ) ≤ U := log_le_log hD_pos (hD_le.trans (by rw [hL_s100]; exact hpow_mono (by norm_num)))
  have hlogr_le : log (r : ℝ) ≤ U := log_le_log hr_pos (hr_le.trans (by rw [hL_s100]; exact hpow_mono (by norm_num)))
  have hlogr_ge : U / 10 ≤ log (r : ℝ) := by
    have h10 : L ^ (1 / 10 : ℝ) = s ^ (10 : ℕ) := by have := hs_pow 10; norm_num at this; exact this
    have h11 : s ^ (11 : ℕ) ≤ s ^ (20 : ℕ) := hpow_mono (by norm_num)
    have hm : 2 * s ^ (10 : ℕ) ≤ s * s ^ (10 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
    have h1 : L ^ (1 / 10 : ℝ) ≤ (r : ℝ) := by
      rw [h10]; linarith only [hr_ge, h11, hm, show s * s ^ (10 : ℕ) = s ^ (11 : ℕ) by ring]
    have h2 : log (L ^ (1 / 10 : ℝ)) ≤ log (r : ℝ) := log_le_log (rpow_pos_of_pos hL_pos _) h1
    rw [log_rpow hL_pos] at h2
    linarith only [h2]
  have hE0_le : 1 + ∑ p ∈ K.primeFactors, log (p : ℝ) / ((p : ℝ) - 1) ≤ 4 * U ^ 2 + 2 :=
    sum_log_div_pred_K_le hH1_2 (by omega) hU10 hlogD_le hW_sqf hW_le_D0 hB
  have hB_ne : (B : ℝ) ≠ 0 := by rcases hB with rfl | hBp; norm_num; exact_mod_cast hBp.ne_zero
  have hB_frac_ge : (1 / 2 : ℝ) ≤ (B.totient : ℝ) / (B : ℝ) := by
    rcases hB with rfl | hBp
    · norm_num
    · rw [Nat.totient_prime hBp, Nat.cast_sub hBp.one_lt.le, Nat.cast_one]
      have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBp.two_le
      rw [le_div_iff₀ (by linarith only [hB2])]; linarith only [hB2]
  have hK_eq : ((W * B).totient : ℝ) / ((W * B : ℕ) : ℝ) = ((W.totient : ℝ) / W) * ((B.totient : ℝ) / B) := by
    rw [Nat.totient_mul hWB_cop]; push_cast; ring
  have hK_frac_ge : 1 / (2 * s ^ (45 : ℕ)) ≤ (K.totient : ℝ) / (K : ℝ) := by
    have hW_frac := totient_div_ge_inv_of_le hW_pos (by omega) hW_le_D0
    have hD_inv : 1 / s ^ (45 : ℕ) ≤ 1 / (D₀ : ℝ) := div_le_div_of_nonneg_left zero_le_one hD_pos hD_le
    dsimp only [K]; rw [hK_eq]
    have h1 := mul_le_mul (hD_inv.trans hW_frac) hB_frac_ge (by norm_num) (by positivity)
    linarith only [h1, show 1 / s ^ (45 : ℕ) * (1 / 2 : ℝ) = 1 / (2 * s ^ (45 : ℕ)) by ring]
  have hKα_ge : s ^ (35 : ℕ) / 20 ≤ ((K.totient : ℝ) / K) * α_s := by
    have h1 := mul_le_mul hK_frac_ge hα_ge (by positivity) (by positivity)
    linarith only [h1, show 1 / (2 * s ^ (45 : ℕ)) * ((1 / 10 : ℝ) * s ^ (80 : ℕ)) = s ^ (35 : ℕ) / 20 by
      field_simp [hs_pos.ne']; ring]
  have hγ_ge_s : 1 / (32 * s) ≤ γ := by
    have hlogr_pos : 0 < log (r : ℝ) := by linarith only [hlogr_ge, hU10]
    have h1 : (32 * s)⁻¹ ≤ (32 * log (r : ℝ))⁻¹ := inv_anti₀ (by positivity) (by linarith only [hlogr_le, hUs])
    rw [one_div]; exact h1.trans hγ_ge
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_ge_s
  have hα_pos_val : 0 < α := by
    have hα_nn : 0 ≤ α := MeasureTheory.integral_nonneg fun u => (hg01 u).1
    have hlogr_pos : 0 < log (r : ℝ) := by linarith only [hlogr_ge, hU10]
    have hsq_pos : 0 < α ^ 2 := lt_of_lt_of_le (by positivity) hα2_ge
    by_contra hle; push Not at hle
    have h0 : α = 0 := le_antisymm hle hα_nn
    rw [h0] at hsq_pos; norm_num at hsq_pos
  have hα_ge_s : 1 / s ≤ α := by
    have hγU : 1 / (32 * U) ≤ γ := by
      have hlogr_pos : 0 < log (r : ℝ) := by linarith only [hlogr_ge, hU10]
      rw [one_div]; exact (inv_anti₀ (by linarith only [hlogr_pos]) (by linarith only [hlogr_le])).trans hγ_ge
    have h1 : d₁ * (U / 10) * (1 / (32 * U)) ≤ α ^ 2 :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hlogr_ge hd₁.le) hγU (by positivity) (by positivity)).trans hα2_ge
    have h2 : d₁ * (U / 10) * (1 / (32 * U)) = d₁ / 320 := by field_simp [show U ≠ 0 by linarith only [hU10]]; ring
    have hd1s : 10000 ≤ d₁ * s := by have := (div_le_iff₀ hd₁).mp hsd₁; linarith only [this]
    have h3 : (1 / s) ^ 2 ≤ d₁ / 320 := by
      rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hm := mul_le_mul_of_nonneg_right hd1s hs_pos.le
      have : 320 ≤ 10000 * s := by linarith only [hs6]
      linarith only [hm, this, show d₁ * s * s = d₁ * s ^ 2 by ring]
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hα_pos_val.le (by linarith only [h1, h2, h3])
  have h1d := one_d_abel_eval hH1_3 hr16 hD6 hK_primes hα_pos hU10 hUs hs6 hr_le hD_ge hE0_le hKα_ge
    hg_meas hg01 hg_anti hg_supp rfl rfl hγ_ge_s hα_ge_s hmom1 hmom2
  dsimp only at h1d
  obtain ⟨hS2_err, hS1_err, hS2_ge1, hS1_pos, hμ_le, hσ2_le⟩ := h1d
  set U_1d := (Icc 1 ⌊exp ((r : ℝ) ^ (1 / 4 : ℝ) * α_s)⌋₊).filter (fun n => Squarefree n ∧ n.Coprime K)
  set S2 := ∑ n ∈ U_1d, (g (log n / α_s)) ^ 2 / n.totient
  set S1 := ∑ n ∈ U_1d, g (log n / α_s) / n.totient
  set main2 := ((K.totient : ℝ) / K) * α_s * γ
  set main1 := ((K.totient : ℝ) / K) * α_s * α
  have hS2_pos : 0 < S2 := by linarith only [hS2_ge1]
  have hmain1_pos : 0 < main1 := lt_of_lt_of_le (by positivity) (mul_le_mul hKα_ge hα_ge_s (by positivity) (by positivity))
  have hmain2_pos : 0 < main2 := lt_of_lt_of_le (by positivity) (mul_le_mul hKα_ge hγ_ge_s (by positivity) (by positivity))
  have hQ12 := hH2 r K D₀ R α_s g hr16 hD6 h4r2_le_D hR1 hK_primes hα_pos rfl hg01 hg_anti hg_supp
    hS2_pos hS1_pos hμ_le hσ2_le
  dsimp only at hQ12
  set D := (Fintype.piFinset (fun _ : Fin r => Icc 1 R)).filter
    (fun d => Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K ∧ ∏ i, d i ≤ R)
  let y_wt : (Fin r → ℕ) → ℝ := fun d => ∏ i, g (log (d i) / α_s)
  let lam : (Fin r → ℕ) → ℝ := fun d =>
    (ArithmeticFunction.moebius (∏ i, d i) : ℝ) * (∏ i, d i : ℕ) *
      ∑ w ∈ D.filter (fun w => ∀ i, d i ∣ w i), y_wt w / (∏ i, w i).totient
  have hU2_L2 : 8 * U ^ 2 + 8 ≤ L / 2 := by
    rw [hL_s100]
    have hU2 : U ^ 2 ≤ s ^ (2 : ℕ) := pow_le_pow_left₀ (by linarith only [hU10]) hUs 2
    have h3 : s ^ (3 : ℕ) ≤ s ^ (100 : ℕ) := hpow_mono (by norm_num)
    have hm : 20 * s ^ (2 : ℕ) ≤ s * s ^ (2 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
    have hs2 : 8 ≤ s ^ (2 : ℕ) := by nlinarith only [hs6]
    linarith only [hU2, h3, hm, hs2, show s * s ^ (2 : ℕ) = s ^ (3 : ℕ) by ring]
  have hlam_bds := lam_and_D_bounds (r := r) (K := K) (D₀ := D₀) (R := R) (α_s := α_s) (L := L) (U := U) (g := g)
    hH1_2 hH1_3 hr16 hD6 hR_ge_D hK_primes hα_pos rfl hrα_eq hU10 rfl hL1000 hE0_le hU2_L2 hg01
  dsimp only at hlam_bds
  let Λ : ℝ := exp (2 * (U + 5) + (r : ℝ) * U)
  have hD_props : ∀ d ∈ D, (∀ i, 1 ≤ d i) ∧ Squarefree (∏ i, d i) ∧ (∏ i, d i).Coprime K ∧ ∏ i, d i ≤ R := by
    intro d hd; have hdf := mem_filter.mp hd
    exact ⟨fun i => (mem_Icc.mp ((Fintype.mem_piFinset.mp hdf.1) i)).1, hdf.2⟩
  obtain ⟨w, hw1, hw2⟩ := hH3 r K D₀ R W B x ⌊y⌋₊ h D lam Λ M
    hW_sqf (dvd_mul_right W B) (dvd_mul_left B W) hWB_cop hK_primes (by omega) hR1 hRx hDx
    hW_le_D0 hy_ge_2r2x hWR2 hh_inj (fun i => (hh_props i).2.2) hD_props (exp_pos _).le hlam_bds.1 hBV_pt
  set G_W : ℕ := ∏ p ∈ W.primeFactors, (p - (univ.image (fun i => (h i : ZMod p))).card)
  let A : ℝ := ((G_W : ℝ) / W) * S2 ^ r
  have hGW_ge : exp (-4 * s ^ (40 : ℕ)) ≤ (G_W : ℝ) / (W : ℝ) := by
    have h1 := G_W_div_W_ge hH1_1 hH1_2 hr16 (by omega) hlogD_le hW_sqf hW_le_D0 h hh_props
    dsimp only at h1
    refine (exp_le_exp.mpr ?_).trans h1
    have hrU : (r : ℝ) * (U + 5) ≤ 2 * s ^ (21 : ℕ) := by
      have h2 := mul_le_mul hr_le (by linarith only [hUs, hs6] : U + 5 ≤ 2 * s) (by linarith only [hU10]) (by positivity)
      linarith only [h2, show s ^ (20 : ℕ) * (2 * s) = 2 * s ^ (21 : ℕ) by ring]
    have h22 : s ^ (22 : ℕ) ≤ s ^ (40 : ℕ) := hpow_mono (by norm_num)
    have hm : 4 * s ^ (21 : ℕ) ≤ s * s ^ (21 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
    linarith only [hr2_le, hrU, h22, hm, show s * s ^ (21 : ℕ) = s ^ (22 : ℕ) by ring]
  have hA_ge_exp : exp (-4 * s ^ (40 : ℕ)) ≤ A := by
    dsimp only [A]
    calc exp (-4 * s ^ (40 : ℕ)) = exp (-4 * s ^ (40 : ℕ)) * 1 := (mul_one _).symm
      _ ≤ ((G_W : ℝ) / W) * S2 ^ r := mul_le_mul hGW_ge (one_le_pow₀ hS2_ge1) zero_le_one (by positivity)
  have hA_ge_X : X ^ (-(1 / 20 : ℝ)) ≤ A := by
    rw [hX_eq_expL, ← exp_mul]
    refine (exp_le_exp.mpr ?_).trans hA_ge_exp
    rw [hL_s100]
    have h41 : s ^ (41 : ℕ) ≤ s ^ (100 : ℕ) := hpow_mono (by norm_num)
    have hm : 80 * s ^ (40 : ℕ) ≤ s * s ^ (40 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
    linarith only [h41, hm, show s * s ^ (40 : ℕ) = s ^ (41 : ℕ) by ring]
  have hsel_err : 200 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 20 / √(r : ℝ) ≤ 1 / (8 * U ^ 4) := by
    have h1 : 200 * (r : ℝ) ^ 2 / (D₀ : ℝ) ≤ 400 / s ^ (5 : ℕ) := by
      rw [div_le_div_iff₀ hD_pos (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hr2_le (show 0 ≤ s ^ (5 : ℕ) by positivity)
      linarith only [hmul, hD_ge, show s ^ (40 : ℕ) * s ^ (5 : ℕ) = s ^ (45 : ℕ) by ring]
    have h2 : 20 / √(r : ℝ) ≤ 40 / s ^ (10 : ℕ) := by
      have hsqrt_ge : (1 / 2 : ℝ) * s ^ (10 : ℕ) ≤ √(r : ℝ) := by
        rw [Real.le_sqrt (by positivity) hr_pos.le]
        linarith only [hr_ge, show ((1 / 2 : ℝ) * s ^ (10 : ℕ)) ^ 2 = (1 / 4 : ℝ) * s ^ (20 : ℕ) by ring,
          show (0 : ℝ) ≤ s ^ (20 : ℕ) by positivity]
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hr_pos) (by positivity)]
      linarith only [hsqrt_ge]
    have h40_5 : 40 / s ^ (10 : ℕ) ≤ 40 / s ^ (5 : ℕ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (hpow_mono (by norm_num))
    have h440 : 440 / s ^ (5 : ℕ) ≤ 1 / (8 * U ^ 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hU4 : U ^ (4 : ℕ) ≤ s ^ (4 : ℕ) := pow_le_pow_left₀ (by linarith only [hU10]) hUs 4
      have hm : 3520 * s ^ (4 : ℕ) ≤ s * s ^ (4 : ℕ) := mul_le_mul_of_nonneg_right (by linarith only [hs6]) (by positivity)
      linarith only [hU4, hm, show s * s ^ (4 : ℕ) = s ^ (5 : ℕ) by ring]
    linarith only [h1, h2, h40_5, h440, show 400 / s ^ (5 : ℕ) + 40 / s ^ (5 : ℕ) = 440 / s ^ (5 : ℕ) by ring]
  refine ⟨w, A, hA_ge_X, ?_, ?_⟩
  · intro p hp
    obtain ⟨hw_nn, hw_zero, hw_pt, hw_S1⟩ := hw1 p hp
    have hQ1_err : |(∑ d ∈ D, ∑ e ∈ D,
          if (∀ i j : Fin r, i ≠ j → (d i).Coprime (e j)) then
            lam d * lam e / ((∏ i, (d i).lcm (e i) : ℕ) : ℝ) else 0) - S2 ^ r| ≤
        (1 / (8 * U ^ 4)) * S2 ^ r := by
      have h2 : 20 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 20 / √(r : ℝ) ≤ 1 / (8 * U ^ 4) := by
        have : 0 ≤ 180 * (r : ℝ) ^ 2 / (D₀ : ℝ) := by positivity
        linarith only [hsel_err, this, show 200 * (r : ℝ) ^ 2 / (D₀ : ℝ) = 20 * (r : ℝ) ^ 2 / (D₀ : ℝ) + 180 * (r : ℝ) ^ 2 / (D₀ : ℝ) by ring]
      exact hQ12.1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hS2_pos.le r))
    have hS1p := S1_and_pt_bound hL_pos hX_pos hX_eq_expL hL_s100 hU10 hUs hs6 hr_le hR_le_exp
      hW_le_exp hy_ge_X rfl hA_ge_exp (sum_nonneg fun _ _ => abs_nonneg _) hlam_bds.2 hQ1_err hw_S1
    exact ⟨hw_nn, hw_zero, fun n => (hw_pt n).trans hS1p.1, hS1p.2⟩
  · intro q hq M₂
    have hsum_H_eq : (∑ p ∈ P, ∑ m ∈ H, w p ((q : ℤ) - (m : ℤ) * (p : ℤ))) =
        ∑ p ∈ P, ∑ i : Fin r, w p ((q : ℤ) - (h i : ℤ) * (p : ℤ)) := by
      apply sum_congr rfl; intro p _
      rw [← sum_coe_sort H (fun m : ℕ => w p ((q : ℤ) - (m : ℤ) * (p : ℤ)))]
      exact (Equiv.sum_comp eH (fun m : ↥H => w p ((q : ℤ) - (m.1 : ℤ) * (p : ℤ)))).symm
    rw [hsum_H_eq]
    have hQ2_sum_err := sum_Q2_err_of_pointwise
      (mul_nonneg (pow_nonneg hS2_pos.le (r - 1)) (sq_nonneg S1)) hsel_err hQ12.2
    have hinv_sum : ∑ p ∈ Nat.primesLE (R ^ 2) \ Nat.primesLE D₀, (1 : ℝ) / (p : ℝ) ≤ U + 5 := by
      have hD_le_R2 : D₀ ≤ R ^ 2 := hR_ge_D.trans (by nlinarith only [hR1])
      have hmert := hH1_2 D₀ (R ^ 2) (by omega) hD_le_R2
      have hR2_le : ((R ^ 2 : ℕ) : ℝ) ≤ exp (L / 5) := by
        push_cast
        calc (R : ℝ) ^ 2 ≤ (exp (L / 10)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg R) hR_le_exp 2
          _ = exp (2 * (L / 10)) := (exp_nat_mul _ 2).symm
          _ = exp (L / 5) := by congr 1; ring
      have hloglogR2 : log (log ((R ^ 2 : ℕ) : ℝ)) ≤ U := by
        have hR2_pos : (0 : ℝ) < ((R ^ 2 : ℕ) : ℝ) := by exact_mod_cast (by positivity : 0 < R ^ 2)
        have hlogR2_le : log ((R ^ 2 : ℕ) : ℝ) ≤ L :=
          ((log_le_iff_le_exp hR2_pos).mpr hR2_le).trans (by linarith only [hL_pos])
        by_cases hpos : 0 < log ((R ^ 2 : ℕ) : ℝ)
        · exact log_le_log hpos hlogR2_le
        · have h0 : log ((R ^ 2 : ℕ) : ℝ) = 0 :=
            le_antisymm (not_lt.mp hpos) (log_nonneg (by exact_mod_cast (by nlinarith only [hR1] : 1 ≤ R ^ 2)))
          rw [h0, log_zero]; linarith only [hU10]
      have hloglogD : 0 ≤ log (log (D₀ : ℝ)) := by
        apply log_nonneg
        rw [le_log_iff_exp_le hD_pos]
        have h2 : (3 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast (by omega : 3 ≤ D₀)
        linarith only [h2, Real.exp_one_lt_d9]
      linarith only [hmert, hloglogR2, hloglogD]
    have hEBV_nn : 0 ≤ ∑ m ∈ (Icc 1 ⌊X ^ (1 / 3 : ℝ)⌋₊).filter (fun m => m.Coprime B), M m :=
      sum_nonneg fun m hm => (abs_nonneg _).trans (hBV_pt m (mem_filter.mp hm).1 (mem_filter.mp hm).2 1)
    have hEBV_le : ∑ m ∈ (Icc 1 ⌊X ^ (1 / 3 : ℝ)⌋₊).filter (fun m => m.Coprime B), M m ≤
        C * X * exp (-c₂ * s ^ (50 : ℕ)) := by rw [← hL12]; exact hBV_sum
    have hα2_U : d₁ * (U / 10) * γ ≤ α ^ 2 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogr_ge hd₁.le) hγ_pos.le).trans hα2_ge
    exact S2_single_q_bound hr16 hW_pos hB_ne hK_eq hB_frac_ge hc₂ hC hd₁ hX_pos hL_s100
      hU10 hUs hs6 hsc₂ hsC hsd₁ hr_le hW_le_exp hP_card hrα_eq hγ_pos hα2_U rfl rfl
      hmain1_pos hmain2_pos hS1_pos hS2_pos hS1_err hS2_err rfl hA_ge_exp hQ2_sum_err
      hinv_sum hEBV_nn hEBV_le (hw2 q hq)

end OMA.R_Erdos687_erdos_687_variants_fgkmt_R1_H1_R1_H2_R1_H1_R1_H4_R1

import OMAStatements.S_arxiv_2410_10147

-- Reduction arxiv-2410.10147.R1 of Local Optimality of Dictator Functions with Applications to Courtade--Kumar and Li--Médard Conjectures
-- Credit: @IvanWest33
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2410_10147_R1

open scoped BigOperators
open OMA.S_arxiv_2410_10147

/-!
# Reduction of Yu's 1/2-Stability Conjecture (arXiv:2410.10147)

This reduction proves unconditionally:
1. Reduction of symmetric 1/2-stability to asymmetric 1/2-stability for all `n ≥ 1` and `ρ ∈ [0, 1]`.
2. Exact evaluation of dictator 1/2-stability and both endpoints `ρ = 0` and `ρ = 1`.
3. Walsh-Fourier analysis on the Boolean cube, Parseval's identity, and Bonami-Beckner (2, 4)
   hypercontractivity `E[(T_σ g)^4] ≤ (E[g^2])^2` for `3 σ^2 ≤ 1`.
4. An elementary FKN-type quadratic bound `E[(f_1^2 - 1/4)^2] ≤ 16 δ` (with `δ = 1/4 - W_1(f)`)
   for every balanced Boolean function `f : Cube n → Bool`.
5. An exact algebraic Hermite cubic lower bound for `√(1/2 + u)` on `[-1/2, 1/2]`.
6. **Full global optimality of dictators for BOTH asymmetric and symmetric 1/2-stability
   for ALL `n ≥ 1` and ALL `ρ ∈ [0, 1/16]`** (uniformly in dimension `n`).

This leaves two independent, strictly simpler open asymmetric regimes:
- `H1`: moderate correlation `1/16 < ρ ≤ 1/2` (hypercontractive regime),
- `H2`: high correlation `1/2 < ρ < 1` (strong-correlation / isoperimetric regime).
-/

/-! ### Part 1: Uniform expectation and Cauchy-Schwarz on the Boolean cube -/

private noncomputable def avg {n : ℕ} (g : Cube n → ℝ) : ℝ :=
  (2 : ℝ) ^ (-(n : ℤ)) * ∑ x : Cube n, g x

private lemma two_zpow_neg_pos (n : ℕ) : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := by
  positivity

private lemma two_zpow_neg_mul_card (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℤ)) * (Fintype.card (Cube n) : ℝ) = 1 := by
  simp only [Cube, Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]

private lemma avg_add {n : ℕ} (g h : Cube n → ℝ) :
    avg (fun x => g x + h x) = avg g + avg h := by
  simp only [avg, Finset.sum_add_distrib, mul_add]

private lemma avg_sub {n : ℕ} (g h : Cube n → ℝ) :
    avg (fun x => g x - h x) = avg g - avg h := by
  simp only [avg, Finset.sum_sub_distrib, mul_sub]

private lemma avg_const_mul {n : ℕ} (c : ℝ) (g : Cube n → ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  simp only [avg, ← Finset.mul_sum]
  ring

private lemma avg_const {n : ℕ} (c : ℝ) : avg (fun _ : Cube n => c) = c := by
  simp only [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (-(n : ℤ))), mul_assoc]
  have h := two_zpow_neg_mul_card n
  rw [mul_comm] at h
  calc (Fintype.card (Cube n) : ℝ) * ((2 : ℝ) ^ (-(n : ℤ)) * c)
      = ((Fintype.card (Cube n) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) * c := by ring
    _ = 1 * c := by rw [h]
    _ = c := one_mul c

private lemma avg_nonneg {n : ℕ} {g : Cube n → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ avg g :=
  mul_nonneg (le_of_lt (two_zpow_neg_pos n)) (Finset.sum_nonneg fun x _ => hg x)

private lemma avg_mono {n : ℕ} {g h : Cube n → ℝ} (hgh : ∀ x, g x ≤ h x) :
    avg g ≤ avg h :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hgh x)
    (le_of_lt (two_zpow_neg_pos n))

private lemma abs_avg_le {n : ℕ} (g : Cube n → ℝ) :
    |avg g| ≤ avg (fun x => |g x|) := by
  simp only [avg, abs_mul, abs_of_pos (two_zpow_neg_pos n)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (le_of_lt (two_zpow_neg_pos n))

private lemma avg_cauchy_schwarz {n : ℕ} (g h : Cube n → ℝ) :
    (avg (fun x => g x * h x)) ^ 2 ≤ avg (fun x => (g x) ^ 2) * avg (fun x => (h x) ^ 2) := by
  simp only [avg]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Cube n)) g h
  have hpos : (0 : ℝ) ≤ ((2 : ℝ) ^ (-(n : ℤ))) ^ 2 := sq_nonneg _
  calc ((2 : ℝ) ^ (-(n : ℤ)) * ∑ x : Cube n, g x * h x) ^ 2
      = ((2 : ℝ) ^ (-(n : ℤ))) ^ 2 * (∑ x : Cube n, g x * h x) ^ 2 := by ring
    _ ≤ ((2 : ℝ) ^ (-(n : ℤ))) ^ 2 *
          ((∑ x : Cube n, (g x) ^ 2) * (∑ x : Cube n, (h x) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hpos
    _ = ((2 : ℝ) ^ (-(n : ℤ)) * ∑ x : Cube n, (g x) ^ 2) *
          ((2 : ℝ) ^ (-(n : ℤ)) * ∑ x : Cube n, (h x) ^ 2) := by ring

private lemma avg_sq_nonneg {n : ℕ} (g : Cube n → ℝ) :
    0 ≤ avg (fun x => (g x) ^ 2) :=
  avg_nonneg fun x => sq_nonneg (g x)

/-! ### Part 2: Real-valued noise operator `T`, negation symmetry, and Walsh-Fourier basis -/

private noncomputable def kernel {n : ℕ} (ρ : ℝ) (x y : Cube n) : ℝ :=
  ∏ i : Fin n, if y i = x i then (1 + ρ) / 2 else (1 - ρ) / 2

private noncomputable def T {n : ℕ} (ρ : ℝ) (g : Cube n → ℝ) (x : Cube n) : ℝ :=
  ∑ y : Cube n, g y * kernel ρ x y

private lemma noise_eq_T {n : ℕ} (ρ : ℝ) (f : Cube n → Bool) (x : Cube n) :
    noise ρ f x = T ρ (fun y => if f y then (1 : ℝ) else 0) x := rfl

private lemma kernel_nonneg {n : ℕ} {ρ : ℝ} (hρ1 : -1 ≤ ρ) (hρ2 : ρ ≤ 1) (x y : Cube n) :
    0 ≤ kernel ρ x y := by
  refine Finset.prod_nonneg fun i _ => ?_
  split_ifs <;> linarith

private lemma sum_kernel_eq_one {n : ℕ} (ρ : ℝ) (x : Cube n) :
    ∑ y : Cube n, kernel ρ x y = 1 := by
  simp only [kernel]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    if b = x i then (1 + ρ) / 2 else (1 - ρ) / 2)]
  refine Finset.prod_eq_one fun i _ => ?_
  cases hxi : x i <;> simp <;> ring

private lemma T_add {n : ℕ} (ρ : ℝ) (g h : Cube n → ℝ) (x : Cube n) :
    T ρ (fun y => g y + h y) x = T ρ g x + T ρ h x := by
  simp only [T, add_mul, Finset.sum_add_distrib]

private lemma T_sub {n : ℕ} (ρ : ℝ) (g h : Cube n → ℝ) (x : Cube n) :
    T ρ (fun y => g y - h y) x = T ρ g x - T ρ h x := by
  simp only [T, sub_mul, Finset.sum_sub_distrib]

private lemma T_const_mul {n : ℕ} (ρ c : ℝ) (g : Cube n → ℝ) (x : Cube n) :
    T ρ (fun y => c * g y) x = c * T ρ g x := by
  simp only [T, mul_assoc, ← Finset.mul_sum]

private lemma T_const {n : ℕ} (ρ c : ℝ) (x : Cube n) :
    T ρ (fun _ => c) x = c := by
  simp only [T, ← Finset.mul_sum, sum_kernel_eq_one, mul_one]

private lemma T_sum {n : ℕ} {ι : Type*} (s : Finset ι) (ρ : ℝ)
    (F : ι → Cube n → ℝ) (x : Cube n) :
    T ρ (fun y => ∑ a ∈ s, F a y) x = ∑ a ∈ s, T ρ (F a) x := by
  simp only [T, Finset.sum_mul]
  rw [Finset.sum_comm]

private lemma noise_nonneg {n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : Cube n → Bool) (x : Cube n) : 0 ≤ noise ρ f x := by
  rw [noise_eq_T]
  refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (kernel_nonneg (by linarith) hρ1 x y)
  dsimp only; split_ifs <;> norm_num

private lemma noise_le_one {n : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (f : Cube n → Bool) (x : Cube n) : noise ρ f x ≤ 1 := by
  rw [noise_eq_T]
  calc ∑ y : Cube n, (if f y then (1 : ℝ) else 0) * kernel ρ x y
      ≤ ∑ y : Cube n, 1 * kernel ρ x y := by
        refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right ?_
          (kernel_nonneg (by linarith) hρ1 x y)
        split_ifs <;> norm_num
    _ = 1 := by simp [sum_kernel_eq_one]

private lemma noise_not {n : ℕ} (ρ : ℝ) (f : Cube n → Bool) (x : Cube n) :
    noise ρ (fun y => !f y) x = 1 - noise ρ f x := by
  rw [noise_eq_T, noise_eq_T]
  have h1 : (fun y : Cube n => if !f y then (1 : ℝ) else 0) =
      (fun y => 1 - (if f y then (1 : ℝ) else 0)) := by
    ext y; cases f y <;> norm_num
  rw [h1, T_sub, T_const]

private lemma balanced_not {n : ℕ} {f : Cube n → Bool} (hf : Balanced f) :
    Balanced (fun y => !f y) := by
  unfold S_arxiv_2410_10147.Balanced at hf ⊢
  have hdisj : Disjoint (Finset.univ.filter fun x : Cube n => f x = true)
      (Finset.univ.filter fun x : Cube n => (!f x) = true) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2; simp [h1] at h2
  have hunion : (Finset.univ.filter fun x : Cube n => f x = true) ∪
      (Finset.univ.filter fun x : Cube n => (!f x) = true) = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases f x <;> simp
  have hcard : (Finset.univ.filter fun x : Cube n => f x = true).card +
      (Finset.univ.filter fun x : Cube n => (!f x) = true).card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    simp [Cube]
  dsimp only
  omega

private lemma stabSym_eq_add {n : ℕ} (ρ : ℝ) (f : Cube n → Bool) :
    stabSym ρ f = stab ρ f + stab ρ (fun y => !f y) := by
  unfold stabSym stab
  simp only [← noise_not, Finset.sum_add_distrib, mul_add]

private lemma not_dictator {n : ℕ} (k : Fin n) (s : Bool) :
    (fun x : Cube n => !(x k == s)) = (fun x : Cube n => x k == !s) := by
  ext x; cases x k <;> cases s <;> rfl

private lemma stab_eq_avg {n : ℕ} (ρ : ℝ) (f : Cube n → Bool) :
    stab ρ f = avg (fun x => Φ (noise ρ f x)) := rfl

private lemma balanced_avg_indicator {n : ℕ} {f : Cube n → Bool} (hf : Balanced f) :
    avg (fun x : Cube n => if f x then (1 : ℝ) else 0) = 1 / 2 := by
  unfold avg
  have hsum : (∑ x : Cube n, if f x then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun x : Cube n => f x = true).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hsum]
  have hbal : (2 : ℝ) * ((Finset.univ.filter fun x : Cube n => f x = true).card : ℝ) =
      (2 : ℝ) ^ n := by
    exact_mod_cast hf
  have hcast : ((Finset.univ.filter fun x : Cube n => f x = true).card : ℝ) =
      (2 : ℝ) ^ n / 2 := by linarith
  rw [hcast, zpow_neg, zpow_natCast]
  have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpos]

private lemma avg_T {n : ℕ} (ρ : ℝ) (g : Cube n → ℝ) :
    avg (T ρ g) = avg g := by
  unfold avg T
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]
  have hsym : ∀ x : Cube n, kernel ρ x y = kernel ρ y x := fun x => by
    unfold kernel
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases h : y i = x i
    · simp [h]
    · have h' : x i ≠ y i := Ne.symm h
      simp [h, h']
  simp_rw [hsym]
  rw [sum_kernel_eq_one, mul_one]

private lemma stab_eq_one_sub_two_avg_sqrt {n : ℕ} (ρ : ℝ) {f : Cube n → Bool} (hf : Balanced f) :
    stab ρ f = 1 - 2 * avg (fun x => Real.sqrt (noise ρ f x)) := by
  rw [stab_eq_avg]
  have h1 : (fun x : Cube n => Φ (noise ρ f x)) =
      fun x => 2 * noise ρ f x - 2 * Real.sqrt (noise ρ f x) := rfl
  have hnoise : noise ρ f = T ρ (fun y => if f y then (1 : ℝ) else 0) := rfl
  rw [h1, avg_sub, avg_const_mul, avg_const_mul, hnoise, avg_T, balanced_avg_indicator hf]
  ring

/-! ### Part 3: Walsh-Fourier expansion, Parseval, and diagonalization of `T` -/

private def bit (b : Bool) : ℝ := if b then 1 else -1

private lemma bit_sq (b : Bool) : (bit b) ^ 2 = 1 := by
  cases b <;> norm_num [bit]

private lemma bit_not (b : Bool) : bit (!b) = -bit b := by
  cases b <;> norm_num [bit]

private lemma bit_mul_bit_self (b : Bool) : bit b * bit b = 1 := by
  cases b <;> norm_num [bit]

private def chi {n : ℕ} (S : Finset (Fin n)) (x : Cube n) : ℝ :=
  ∏ i ∈ S, bit (x i)

private noncomputable def fhat {n : ℕ} (g : Cube n → ℝ) (S : Finset (Fin n)) : ℝ :=
  avg (fun x => g x * chi S x)

private lemma chi_empty {n : ℕ} (x : Cube n) : chi (∅ : Finset (Fin n)) x = 1 := by
  simp [chi]

private lemma chi_singleton {n : ℕ} (k : Fin n) (x : Cube n) :
    chi ({k} : Finset (Fin n)) x = bit (x k) := by
  simp [chi]

private lemma chi_mul {n : ℕ} (S U : Finset (Fin n)) (x : Cube n) :
    chi S x * chi U x = chi (symmDiff S U) x := by
  unfold chi
  have hS : S = (S \ U) ∪ (S ∩ U) := (Finset.sdiff_union_inter S U).symm
  have hU : U = (U \ S) ∪ (S ∩ U) := by
    rw [Finset.inter_comm]; exact (Finset.sdiff_union_inter U S).symm
  have h1 : Disjoint (S \ U) (S ∩ U) := Finset.disjoint_sdiff_inter S U
  have h2 : Disjoint (U \ S) (S ∩ U) := by
    rw [Finset.inter_comm]; exact Finset.disjoint_sdiff_inter U S
  have h3 : Disjoint (S \ U) (U \ S) :=
    Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hprodS : (∏ i ∈ S, bit (x i)) = (∏ i ∈ S \ U, bit (x i)) * (∏ i ∈ S ∩ U, bit (x i)) := by
    conv_lhs => rw [hS]
    exact Finset.prod_union h1
  have hprodU : (∏ i ∈ U, bit (x i)) = (∏ i ∈ U \ S, bit (x i)) * (∏ i ∈ S ∩ U, bit (x i)) := by
    conv_lhs => rw [hU]
    exact Finset.prod_union h2
  rw [hprodS, hprodU]
  have hsq : (∏ i ∈ S ∩ U, bit (x i)) * (∏ i ∈ S ∩ U, bit (x i)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => bit_mul_bit_self (x i)
  calc ((∏ i ∈ S \ U, bit (x i)) * (∏ i ∈ S ∩ U, bit (x i))) *
        ((∏ i ∈ U \ S, bit (x i)) * (∏ i ∈ S ∩ U, bit (x i)))
      = (∏ i ∈ S \ U, bit (x i)) * (∏ i ∈ U \ S, bit (x i)) *
        ((∏ i ∈ S ∩ U, bit (x i)) * (∏ i ∈ S ∩ U, bit (x i))) := by ring
    _ = (∏ i ∈ S \ U, bit (x i)) * (∏ i ∈ U \ S, bit (x i)) := by rw [hsq, mul_one]
    _ = ∏ i ∈ (S \ U) ∪ (U \ S), bit (x i) := (Finset.prod_union h3).symm
    _ = ∏ i ∈ symmDiff S U, bit (x i) := by rw [Finset.symmDiff_def]

private lemma avg_chi {n : ℕ} (S : Finset (Fin n)) :
    avg (chi S) = if S = ∅ then 1 else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp only [↓reduceIte]
    have h1 : chi (∅ : Finset (Fin n)) = fun _ => 1 := funext chi_empty
    rw [h1, avg_const]
  · simp only [hS, ↓reduceIte]
    unfold avg
    have hsum : (∑ x : Cube n, chi S x) = 0 := by
      have hrew : ∀ x : Cube n, chi S x = ∏ i : Fin n, (if i ∈ S then bit (x i) else 1) := by
        intro x; unfold chi; rw [Finset.prod_ite_mem, Finset.univ_inter]
      simp_rw [hrew]
      rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if i ∈ S then bit b else 1)]
      obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [hi₀, bit]
    rw [hsum, mul_zero]

private lemma avg_chi_mul {n : ℕ} (S U : Finset (Fin n)) :
    avg (fun x => chi S x * chi U x) = if S = U then 1 else 0 := by
  have h1 : (fun x : Cube n => chi S x * chi U x) = chi (symmDiff S U) := funext (chi_mul S U)
  rw [h1, avg_chi]
  by_cases h : S = U
  · subst h; simp
  · have hne : symmDiff S U ≠ ∅ := by
      intro heq
      have : symmDiff S U = ⊥ := heq
      exact h (symmDiff_eq_bot.mp this)
    simp [h, hne]

private lemma sum_chi_mul_chi {n : ℕ} (x y : Cube n) :
    (∑ S : Finset (Fin n), chi S y * chi S x) = if y = x then (2 : ℝ) ^ n else 0 := by
  have hprod : ∀ S : Finset (Fin n), chi S y * chi S x =
      ∏ i ∈ S, (bit (y i) * bit (x i)) := fun S => by
    unfold chi; rw [← Finset.prod_mul_distrib]
  simp_rw [hprod]
  have hpow : (∑ S : Finset (Fin n), ∏ i ∈ S, (bit (y i) * bit (x i))) =
      ∏ i : Fin n, (bit (y i) * bit (x i) + 1) := by
    rw [Finset.prod_add_one (f := fun i : Fin n => bit (y i) * bit (x i))]
    rfl
  rw [hpow]
  by_cases hyx : y = x
  · subst hyx
    simp only [↓reduceIte]
    have hterm : ∀ i : Fin n, bit (y i) * bit (y i) + (1 : ℝ) = 2 := fun i => by
      rw [bit_mul_bit_self]; norm_num
    simp_rw [hterm]
    simp
  · simp only [hyx, ↓reduceIte]
    have hne : ∃ i : Fin n, y i ≠ x i := by
      by_contra hall
      push Not at hall
      exact hyx (funext hall)
    obtain ⟨i₀, hi₀⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases hyi : y i₀ <;> cases hxi : x i₀ <;> simp_all [bit]

private lemma fourier_expansion {n : ℕ} (g : Cube n → ℝ) (x : Cube n) :
    g x = ∑ S : Finset (Fin n), fhat g S * chi S x := by
  unfold fhat avg
  simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ y : Cube n,
      (∑ S : Finset (Fin n), g y * chi S y * chi S x) =
      g y * (if y = x then (2 : ℝ) ^ n else 0) := fun y => by
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, sum_chi_mul_chi]
  simp_rw [h1]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [zpow_neg, zpow_natCast]
  have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpos]

private lemma fhat_linear_comb {n : ℕ} (c : Finset (Fin n) → ℝ) (U : Finset (Fin n)) :
    fhat (fun x => ∑ S : Finset (Fin n), c S * chi S x) U = c U := by
  unfold fhat
  have h1 : (fun x : Cube n => (∑ S : Finset (Fin n), c S * chi S x) * chi U x) =
      fun x => ∑ S : Finset (Fin n), c S * (chi S x * chi U x) := by
    ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => by ring
  rw [h1]
  unfold avg
  rw [Finset.sum_comm, Finset.mul_sum]
  have h2 : ∀ S : Finset (Fin n),
      (2 : ℝ) ^ (-(n : ℤ)) * ∑ x : Cube n, c S * (chi S x * chi U x) =
      c S * (if S = U then 1 else 0) := fun S => by
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(n : ℤ))), mul_assoc]
    exact congrArg (c S * ·) (avg_chi_mul S U)
  simp_rw [h2]
  simp

private lemma avg_mul_eq_sum_fhat {n : ℕ} (g h : Cube n → ℝ) :
    avg (fun x => g x * h x) = ∑ S : Finset (Fin n), fhat g S * fhat h S := by
  have hrew : (fun x : Cube n => g x * h x) =
      fun x => ∑ S : Finset (Fin n), fhat g S * (h x * chi S x) := by
    ext x
    conv_lhs => rw [fourier_expansion g x]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [hrew]
  unfold avg
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(n : ℤ))), mul_assoc]
  rfl

private lemma parseval {n : ℕ} (g : Cube n → ℝ) :
    avg (fun x => (g x) ^ 2) = ∑ S : Finset (Fin n), (fhat g S) ^ 2 := by
  have h := avg_mul_eq_sum_fhat g g
  simp_rw [sq] at h ⊢
  exact h

private lemma T_chi {n : ℕ} (ρ : ℝ) (S : Finset (Fin n)) (x : Cube n) :
    T ρ (chi S) x = ρ ^ S.card * chi S x := by
  unfold T chi kernel
  have hrew : ∀ y : Cube n,
      (∏ i ∈ S, bit (y i)) * (∏ i : Fin n, if y i = x i then (1 + ρ) / 2 else (1 - ρ) / 2) =
      ∏ i : Fin n, (if i ∈ S then bit (y i) else 1) *
        (if y i = x i then (1 + ρ) / 2 else (1 - ρ) / 2) := fun y => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hrew]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) =>
    (if i ∈ S then bit b else 1) * (if b = x i then (1 + ρ) / 2 else (1 - ρ) / 2))]
  have hfac : ∀ i : Fin n,
      (∑ b : Bool, (if i ∈ S then bit b else 1) *
        (if b = x i then (1 + ρ) / 2 else (1 - ρ) / 2)) =
      if i ∈ S then ρ * bit (x i) else 1 := fun i => by
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, Fintype.sum_bool]
      cases hxi : x i <;> simp [bit] <;> ring
    · simp only [hi, ↓reduceIte, one_mul, Fintype.sum_bool]
      cases hxi : x i <;> simp <;> ring
  simp_rw [hfac]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib, Finset.prod_const]

private lemma T_fourier {n : ℕ} (ρ : ℝ) (g : Cube n → ℝ) (x : Cube n) :
    T ρ g x = ∑ S : Finset (Fin n), ρ ^ S.card * fhat g S * chi S x := by
  have h1 : g = fun y => ∑ S : Finset (Fin n), fhat g S * chi S y :=
    funext (fourier_expansion g)
  conv_lhs => rw [h1]
  rw [T_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [T_const_mul, T_chi]
  ring

private lemma fhat_T {n : ℕ} (ρ : ℝ) (g : Cube n → ℝ) (S : Finset (Fin n)) :
    fhat (T ρ g) S = ρ ^ S.card * fhat g S := by
  have h1 : T ρ g = fun x => ∑ U : Finset (Fin n), (ρ ^ U.card * fhat g U) * chi U x :=
    funext (T_fourier ρ g)
  rw [h1, fhat_linear_comb]

/-! ### Part 4: Exact dictator evaluation and endpoints `ρ = 0`, `ρ = 1` -/

private lemma dictator_eq_fourier {n : ℕ} (k : Fin n) (s : Bool) (y : Cube n) :
    (if (y k == s) then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) + (bit s / 2) * chi ({k} : Finset (Fin n)) y := by
  rw [chi_singleton]
  cases y k <;> cases s <;> norm_num [bit]

private lemma noise_dictator {n : ℕ} (ρ : ℝ) (k : Fin n) (s : Bool) (x : Cube n) :
    noise ρ (fun y => y k == s) x =
      if x k = s then (1 + ρ) / 2 else (1 - ρ) / 2 := by
  rw [noise_eq_T]
  have h1 : (fun y : Cube n => if (y k == s) then (1 : ℝ) else 0) =
      fun y => (1 / 2 : ℝ) + (bit s / 2) * chi ({k} : Finset (Fin n)) y :=
    funext (dictator_eq_fourier k s)
  rw [h1, T_add, T_const, T_const_mul, T_chi, Finset.card_singleton, pow_one, chi_singleton]
  cases x k <;> cases s <;> simp [bit] <;> ring

private lemma avg_dictator_fn {n : ℕ} (k : Fin n) (s : Bool) (v₁ v₂ : ℝ) :
    avg (fun x : Cube n => if x k = s then v₁ else v₂) = (v₁ + v₂) / 2 := by
  have h1 : (fun x : Cube n => if x k = s then v₁ else v₂) =
      fun x => (v₁ + v₂) / 2 + ((v₁ - v₂) / 2 * bit s) * chi ({k} : Finset (Fin n)) x := by
    ext x; rw [chi_singleton]; cases x k <;> cases s <;> simp [bit] <;> ring
  rw [h1, avg_add, avg_const, avg_const_mul, avg_chi]
  simp

private lemma stab_dictator {n : ℕ} (ρ : ℝ) (k : Fin n) (s : Bool) :
    stab ρ (fun x => x k == s) =
      1 - (Real.sqrt ((1 + ρ) / 2) + Real.sqrt ((1 - ρ) / 2)) := by
  rw [stab_eq_avg]
  have h1 : (fun x : Cube n => Φ (noise ρ (fun y => y k == s) x)) =
      fun x => if x k = s then Φ ((1 + ρ) / 2) else Φ ((1 - ρ) / 2) := by
    ext x; rw [noise_dictator]; split_ifs <;> rfl
  rw [h1, avg_dictator_fn]
  unfold Φ
  ring

private lemma stab_zero_le {n : ℕ} {f : Cube n → Bool} (hf : Balanced f)
    (k : Fin n) (s : Bool) :
    stab 0 f ≤ stab 0 (fun x => x k == s) := by
  rw [stab_dictator, stab_eq_one_sub_two_avg_sqrt 0 hf]
  have hn : ∀ x : Cube n, noise 0 f x = 1 / 2 := fun x => by
    rw [noise_eq_T]
    unfold T kernel
    have hk : ∀ y : Cube n,
        (∏ i : Fin n, if y i = x i then (1 + (0 : ℝ)) / 2 else (1 - 0) / 2) =
        (2 : ℝ) ^ (-(n : ℤ)) := fun y => by
      have hterm : ∀ i : Fin n,
          (if y i = x i then (1 + (0 : ℝ)) / 2 else (1 - 0) / 2) = (2 : ℝ)⁻¹ := fun i => by
        split_ifs <;> norm_num
      simp_rw [hterm]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zpow_neg, zpow_natCast, inv_pow]
    simp_rw [hk, ← Finset.sum_mul]
    rw [mul_comm]
    exact balanced_avg_indicator hf
  simp_rw [hn, avg_const]
  norm_num
  linarith

private lemma stab_one_le {n : ℕ} {f : Cube n → Bool} (hf : Balanced f)
    (k : Fin n) (s : Bool) :
    stab 1 f ≤ stab 1 (fun x => x k == s) := by
  rw [stab_dictator, stab_eq_one_sub_two_avg_sqrt 1 hf]
  have hn : ∀ x : Cube n, noise 1 f x = if f x then (1 : ℝ) else 0 := fun x => by
    rw [noise_eq_T]
    unfold T kernel
    have hk : ∀ y : Cube n,
        (∏ i : Fin n, if y i = x i then (1 + (1 : ℝ)) / 2 else (1 - 1) / 2) =
        if y = x then 1 else 0 := fun y => by
      by_cases hyx : y = x
      · subst hyx; simp
      · simp only [hyx, ↓reduceIte]
        have hne : ∃ i : Fin n, y i ≠ x i := by
          by_contra hall; push Not at hall; exact hyx (funext hall)
        obtain ⟨i₀, hi₀⟩ := hne
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [hi₀]
    simp_rw [hk]
    simp
  have hsq : ∀ x : Cube n, Real.sqrt (noise 1 f x) = if f x then (1 : ℝ) else 0 := fun x => by
    rw [hn]; split_ifs <;> norm_num
  simp_rw [hsq, balanced_avg_indicator hf]
  norm_num

/-! ### Part 5: Bonami-Beckner (2, 4) hypercontractivity and degree-1 Khintchine -/

private lemma avg_succ {n : ℕ} (g : Cube (n + 1) → ℝ) :
    avg g = (avg (fun x : Cube n => g (Fin.cons true x)) +
             avg (fun x : Cube n => g (Fin.cons false x))) / 2 := by
  unfold avg
  let e : (Bool × Cube n) ≃ Cube (n + 1) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun y => (y 0, Fin.tail y)
      left_inv := fun ⟨b, x⟩ => by ext <;> simp [Fin.tail]
      right_inv := fun y => Fin.cons_self_tail y }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_mk]
  have hz : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(n : ℤ)) / 2 := by
    rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num; ring
  rw [hz]
  ring

private lemma T_succ_cons {n : ℕ} (σ : ℝ) (g : Cube (n + 1) → ℝ) (b : Bool) (x : Cube n) :
    T σ g (Fin.cons b x) =
      T σ (fun y => (g (Fin.cons true y) + g (Fin.cons false y)) / 2) x +
      (bit b * σ) * T σ (fun y => (g (Fin.cons true y) - g (Fin.cons false y)) / 2) x := by
  unfold T
  let e : (Bool × Cube n) ≃ Cube (n + 1) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun y => (y 0, Fin.tail y)
      left_inv := fun ⟨c, y⟩ => by ext <;> simp [Fin.tail]
      right_inv := fun y => Fin.cons_self_tail y }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_mk]
  have hk : ∀ (c : Bool) (y : Cube n),
      kernel σ (Fin.cons b x) (Fin.cons c y) =
        (if c = b then (1 + σ) / 2 else (1 - σ) / 2) * kernel σ x y := fun c y => by
    unfold kernel
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
  simp_rw [hk]
  rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  cases b <;> simp [bit] <;> ring

private lemma bonami_beckner_2_4 :
    ∀ (n : ℕ) (σ : ℝ), 3 * σ ^ 2 ≤ 1 → ∀ g : Cube n → ℝ,
      avg (fun x => (T σ g x) ^ 4) ≤ (avg (fun x => (g x) ^ 2)) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro σ _ g
    have hT : ∀ x : Cube 0, T σ g x = g x := fun x => by
      unfold T kernel
      have huniq : ∀ y : Cube 0, y = x := fun y => Subsingleton.elim y x
      rw [Fintype.sum_eq_single x (fun y hy => (hy (huniq y)).elim)]
      simp
    have havg : ∀ h : Cube 0 → ℝ, avg h = h Fin.elim0 := fun h => by
      unfold avg
      simp only [Nat.cast_zero, neg_zero, zpow_zero, one_mul]
      rw [Fintype.sum_eq_single Fin.elim0 (fun y hy => (hy (Subsingleton.elim y Fin.elim0)).elim)]
    simp_rw [hT, havg]
    ring_nf
    exact le_rfl
  | succ n ih =>
    intro σ hσ g
    let A : Cube n → ℝ := fun x => (g (Fin.cons true x) + g (Fin.cons false x)) / 2
    let B : Cube n → ℝ := fun x => (g (Fin.cons true x) - g (Fin.cons false x)) / 2
    have hg2 : avg (fun x => (g x) ^ 2) = avg (fun x => (A x) ^ 2) + avg (fun x => (B x) ^ 2) := by
      rw [avg_succ]
      have hsum : (avg (fun x => (g (Fin.cons true x)) ^ 2) +
                   avg (fun x => (g (Fin.cons false x)) ^ 2)) / 2 =
          avg (fun x => ((g (Fin.cons true x)) ^ 2 + (g (Fin.cons false x)) ^ 2) / 2) := by
        unfold avg; rw [← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_div, mul_div_assoc]
      have hpt : (fun x : Cube n => ((g (Fin.cons true x)) ^ 2 + (g (Fin.cons false x)) ^ 2) / 2) =
          fun x => (A x) ^ 2 + (B x) ^ 2 := by
        ext x; simp only [A, B]; ring
      rw [hsum, hpt, avg_add]
    have hT4 : avg (fun x => (T σ g x) ^ 4) =
        avg (fun x => (T σ A x) ^ 4) +
        6 * σ ^ 2 * avg (fun x => (T σ A x) ^ 2 * (T σ B x) ^ 2) +
        σ ^ 4 * avg (fun x => (T σ B x) ^ 4) := by
      rw [avg_succ]
      have hpt : ∀ x : Cube n,
          ((T σ g (Fin.cons true x)) ^ 4 + (T σ g (Fin.cons false x)) ^ 4) / 2 =
            (T σ A x) ^ 4 + 6 * σ ^ 2 * ((T σ A x) ^ 2 * (T σ B x) ^ 2) +
            σ ^ 4 * (T σ B x) ^ 4 := fun x => by
        rw [T_succ_cons σ g true x, T_succ_cons σ g false x]
        simp only [bit, ↓reduceIte, Bool.false_eq_true]
        ring
      have hsum : (avg (fun x => (T σ g (Fin.cons true x)) ^ 4) +
                   avg (fun x => (T σ g (Fin.cons false x)) ^ 4)) / 2 =
          avg (fun x => ((T σ g (Fin.cons true x)) ^ 4 +
                         (T σ g (Fin.cons false x)) ^ 4) / 2) := by
        unfold avg; rw [← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_div, mul_div_assoc]
      rw [hsum]
      simp_rw [hpt]
      rw [avg_add, avg_add, avg_const_mul, avg_const_mul]
    have hA := ih σ hσ A
    have hB := ih σ hσ B
    have hcs := avg_cauchy_schwarz (fun x => (T σ A x) ^ 2) (fun x => (T σ B x) ^ 2)
    have hpow4 : ∀ h : Cube n → ℝ, (fun x => ((h x) ^ 2) ^ 2) = fun x => (h x) ^ 4 := fun h => by
      ext x; ring
    rw [hpow4, hpow4] at hcs
    have hcross_sq :
        (avg (fun x => (T σ A x) ^ 2 * (T σ B x) ^ 2)) ^ 2 ≤
          (avg (fun x => (A x) ^ 2) * avg (fun x => (B x) ^ 2)) ^ 2 := by
      calc (avg (fun x => (T σ A x) ^ 2 * (T σ B x) ^ 2)) ^ 2
          ≤ avg (fun x => (T σ A x) ^ 4) * avg (fun x => (T σ B x) ^ 4) := hcs
        _ ≤ (avg (fun x => (A x) ^ 2)) ^ 2 * (avg (fun x => (B x) ^ 2)) ^ 2 :=
            mul_le_mul hA hB (avg_nonneg fun x => by positivity) (sq_nonneg _)
        _ = (avg (fun x => (A x) ^ 2) * avg (fun x => (B x) ^ 2)) ^ 2 := by ring
    have hA0 := avg_sq_nonneg A
    have hB0 := avg_sq_nonneg B
    have hcross : avg (fun x => (T σ A x) ^ 2 * (T σ B x) ^ 2) ≤
        avg (fun x => (A x) ^ 2) * avg (fun x => (B x) ^ 2) :=
      (abs_le.mp (abs_le_of_sq_le_sq hcross_sq (mul_nonneg hA0 hB0))).2
    have hσ2_nonneg : 0 ≤ σ ^ 2 := sq_nonneg σ
    have hσ4_le : σ ^ 4 ≤ 1 := by nlinarith
    have hmid : 6 * σ ^ 2 * avg (fun x => (T σ A x) ^ 2 * (T σ B x) ^ 2) ≤
        2 * (avg (fun x => (A x) ^ 2) * avg (fun x => (B x) ^ 2)) := by
      calc 6 * σ ^ 2 * avg (fun x => (T σ A x) ^ 2 * (T σ B x) ^ 2)
          ≤ 6 * σ ^ 2 * (avg (fun x => (A x) ^ 2) * avg (fun x => (B x) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcross (by positivity)
        _ ≤ 2 * (avg (fun x => (A x) ^ 2) * avg (fun x => (B x) ^ 2)) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hA0 hB0)
    have htail : σ ^ 4 * avg (fun x => (T σ B x) ^ 4) ≤ (avg (fun x => (B x) ^ 2)) ^ 2 := by
      calc σ ^ 4 * avg (fun x => (T σ B x) ^ 4)
          ≤ 1 * (avg (fun x => (B x) ^ 2)) ^ 2 :=
            mul_le_mul hσ4_le hB (avg_nonneg fun x => by positivity) (by norm_num)
        _ = (avg (fun x => (B x) ^ 2)) ^ 2 := one_mul _
    rw [hT4, hg2]
    nlinarith

private def linFunc {n : ℕ} (a : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ i : Fin n, a i * bit (x i)

private lemma fhat_linFunc {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) :
    fhat (linFunc a) S = ∑ i : Fin n, if ({i} : Finset (Fin n)) = S then a i else 0 := by
  unfold fhat
  have h1 : (fun x : Cube n => linFunc a x * chi S x) =
      fun x => ∑ i : Fin n, a i * (chi {i} x * chi S x) := by
    ext x; unfold linFunc; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [chi_singleton]; ring
  rw [h1]
  unfold avg
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(n : ℤ))), mul_assoc]
  change a i * avg (fun x => chi {i} x * chi S x) = _
  rw [avg_chi_mul]
  split_ifs <;> ring

private lemma fhat_linFunc_eq_fhat {n : ℕ} (g : Cube n → ℝ) (S : Finset (Fin n)) :
    fhat (linFunc (fun i => fhat g {i})) S = if S.card = 1 then fhat g S else 0 := by
  rw [fhat_linFunc]
  by_cases h1 : S.card = 1
  · simp only [h1, ↓reduceIte]
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
    subst hk
    have hrew : ∀ i : Fin n,
        (if ({i} : Finset (Fin n)) = {k} then fhat g {i} else 0) =
        if i = k then fhat g {i} else 0 := fun i => by
      by_cases hi : i = k
      · subst hi; simp
      · have hne : ({i} : Finset (Fin n)) ≠ {k} := fun h => hi (Finset.singleton_injective h)
        simp [hi, hne]
    simp_rw [hrew]
    simp
  · simp only [h1, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : ({i} : Finset (Fin n)) ≠ S := by
      intro h; rw [← h] at h1; simp at h1
    simp [hne]

private lemma avg_linFunc_cube {n : ℕ} (a : Fin n → ℝ) :
    avg (fun x => (linFunc a x) ^ 3) = 0 := by
  have hneg : ∀ x : Cube n, linFunc a (fun i => !x i) = -linFunc a x := fun x => by
    unfold linFunc
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [bit_not]; ring
  let e : Cube n ≃ Cube n :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := fun x => by ext i; simp
      right_inv := fun x => by ext i; simp }
  have hsum : (∑ x : Cube n, (linFunc a x) ^ 3) = -(∑ x : Cube n, (linFunc a x) ^ 3) := by
    conv_lhs => rw [← Equiv.sum_comp e]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [e, Equiv.coe_fn_mk, hneg]
    ring
  have hzero : ∑ x : Cube n, (linFunc a x) ^ 3 = 0 := by linarith
  unfold avg
  rw [hzero, mul_zero]

private lemma avg_linFunc_fourth :
    ∀ (n : ℕ) (a : Fin n → ℝ),
      avg (fun x => (linFunc a x) ^ 4) ≤ 3 * (avg (fun x => (linFunc a x) ^ 2)) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro a
    have hz : ∀ x : Cube 0, linFunc a x = 0 := fun x => by simp [linFunc]
    simp_rw [hz]; norm_num [avg_const]
  | succ n ih =>
    intro a
    let a' : Fin n → ℝ := fun i => a i.succ
    have hcons : ∀ (b : Bool) (x : Cube n),
        linFunc a (Fin.cons b x) = a 0 * bit b + linFunc a' x := fun b x => by
      unfold linFunc
      rw [Fin.sum_univ_succ]
      simp [a']
    have h2 : avg (fun x => (linFunc a x) ^ 2) =
        (a 0) ^ 2 + avg (fun x => (linFunc a' x) ^ 2) := by
      rw [avg_succ]
      have hsum : (avg (fun x => (linFunc a (Fin.cons true x)) ^ 2) +
                   avg (fun x => (linFunc a (Fin.cons false x)) ^ 2)) / 2 =
          avg (fun x => ((linFunc a (Fin.cons true x)) ^ 2 +
                         (linFunc a (Fin.cons false x)) ^ 2) / 2) := by
        unfold avg; rw [← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_div, mul_div_assoc]
      rw [hsum]
      have hpt : (fun x : Cube n =>
          ((linFunc a (Fin.cons true x)) ^ 2 + (linFunc a (Fin.cons false x)) ^ 2) / 2) =
          fun x => (a 0) ^ 2 + (linFunc a' x) ^ 2 := by
        ext x; rw [hcons true x, hcons false x]; simp [bit]; ring
      rw [hpt, avg_add, avg_const]
    have h4 : avg (fun x => (linFunc a x) ^ 4) =
        avg (fun x => (linFunc a' x) ^ 4) +
        6 * (a 0) ^ 2 * avg (fun x => (linFunc a' x) ^ 2) +
        (a 0) ^ 4 := by
      rw [avg_succ]
      have hsum : (avg (fun x => (linFunc a (Fin.cons true x)) ^ 4) +
                   avg (fun x => (linFunc a (Fin.cons false x)) ^ 4)) / 2 =
          avg (fun x => ((linFunc a (Fin.cons true x)) ^ 4 +
                         (linFunc a (Fin.cons false x)) ^ 4) / 2) := by
        unfold avg; rw [← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_div, mul_div_assoc]
      rw [hsum]
      have hpt : (fun x : Cube n =>
          ((linFunc a (Fin.cons true x)) ^ 4 + (linFunc a (Fin.cons false x)) ^ 4) / 2) =
          fun x => (linFunc a' x) ^ 4 + 6 * (a 0) ^ 2 * (linFunc a' x) ^ 2 + (a 0) ^ 4 := by
        ext x; rw [hcons true x, hcons false x]; simp [bit]; ring
      rw [hpt, avg_add, avg_add, avg_const_mul, avg_const]
    have hih := ih a'
    rw [h4, h2]
    nlinarith [sq_nonneg ((a 0) ^ 2)]

/-! ### Part 6: Degree-2 and degree-≥2 hypercontractive corollaries and FKN quadratic bound -/

private lemma deg_le_two_fourth_le {n : ℕ} (X : Cube n → ℝ)
    (hdeg : ∀ S : Finset (Fin n), 2 < S.card → fhat X S = 0) :
    avg (fun x => (X x) ^ 4) ≤ 81 * (avg (fun x => (X x) ^ 2)) ^ 2 := by
  let σ : ℝ := (Real.sqrt 3)⁻¹
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hσ_cond : 3 * σ ^ 2 ≤ 1 := by
    simp only [σ, inv_pow, hsq3]; norm_num
  let Xt : Cube n → ℝ := fun x => ∑ S : Finset (Fin n), (Real.sqrt 3) ^ S.card * fhat X S * chi S x
  have hTXt : T σ Xt = X := by
    ext x
    rw [T_sum]
    conv_rhs => rw [fourier_expansion X x]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [T_const_mul, T_chi]
    have hcancel : σ ^ S.card * (Real.sqrt 3) ^ S.card = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hsq3_ne, one_pow]
    calc (Real.sqrt 3) ^ S.card * fhat X S * (σ ^ S.card * chi S x)
        = (σ ^ S.card * (Real.sqrt 3) ^ S.card) * (fhat X S * chi S x) := by ring
      _ = fhat X S * chi S x := by rw [hcancel, one_mul]
  have hbb := bonami_beckner_2_4 n σ hσ_cond Xt
  rw [hTXt] at hbb
  have hfhatXt : ∀ S : Finset (Fin n), fhat Xt S = (Real.sqrt 3) ^ S.card * fhat X S :=
    fun S => fhat_linear_comb (fun U => (Real.sqrt 3) ^ U.card * fhat X U) S
  have hXt2 : avg (fun x => (Xt x) ^ 2) ≤ 9 * avg (fun x => (X x) ^ 2) := by
    rw [parseval Xt, parseval X, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [hfhatXt S, mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, hsq3]
    by_cases hcard : S.card ≤ 2
    · have h3 : (3 : ℝ) ^ S.card ≤ 9 := by
        interval_cases S.card <;> norm_num
      exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
    · rw [hdeg S (by omega)]; simp
  have hXt2_nn : 0 ≤ avg (fun x => (Xt x) ^ 2) := avg_sq_nonneg Xt
  calc avg (fun x => (X x) ^ 4)
      ≤ (avg (fun x => (Xt x) ^ 2)) ^ 2 := hbb
    _ ≤ (9 * avg (fun x => (X x) ^ 2)) ^ 2 := by nlinarith
    _ = 81 * (avg (fun x => (X x) ^ 2)) ^ 2 := by ring

private lemma linFunc_sq_sub_deg_le_two {n : ℕ} (a : Fin n → ℝ) (c : ℝ)
    (S : Finset (Fin n)) (hS : 2 < S.card) :
    fhat (fun x => (linFunc a x) ^ 2 - c) S = 0 := by
  have hlin : ∀ x : Cube n, (linFunc a x) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (a i * a j) * chi (symmDiff {i} {j}) x := fun x => by
    unfold linFunc
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← chi_singleton i x, ← chi_singleton j x, ← chi_mul]
    ring
  unfold fhat
  have hrew : (fun x : Cube n => ((linFunc a x) ^ 2 - c) * chi S x) =
      fun x => (∑ i : Fin n, ∑ j : Fin n, (a i * a j) * (chi (symmDiff {i} {j}) x * chi S x)) -
        c * (chi ∅ x * chi S x) := by
    ext x; rw [hlin x, chi_empty, one_mul, sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrew, avg_sub, avg_const_mul, avg_chi_mul]
  have hS_ne_empty : (∅ : Finset (Fin n)) ≠ S := by
    intro h; rw [← h] at hS; simp at hS
  simp only [hS_ne_empty, ↓reduceIte, mul_zero, sub_zero]
  unfold avg
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(n : ℤ))), mul_assoc]
  have hne : symmDiff ({i} : Finset (Fin n)) {j} ≠ S := by
    intro h
    have hcard : (symmDiff ({i} : Finset (Fin n)) {j}).card ≤ 2 := by
      calc (symmDiff ({i} : Finset (Fin n)) {j}).card
          ≤ ({i} ∪ {j} : Finset (Fin n)).card := Finset.card_le_card (Finset.symmDiff_subset_union)
        _ ≤ ({i} : Finset (Fin n)).card + ({j} : Finset (Fin n)).card := Finset.card_union_le _ _
        _ = 2 := by simp
    rw [h] at hcard
    omega
  change (a i * a j) * avg (fun x => chi (symmDiff {i} {j}) x * chi S x) = 0
  rw [avg_chi_mul]
  simp [hne]

private lemma fkn_quadratic_bound {n : ℕ} (f : Cube n → Bool) (hf : Balanced f) :
    let f₀ : Cube n → ℝ := fun x => if f x then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
    let f₁ : Cube n → ℝ := linFunc (fun i => fhat f₀ {i})
    let δ : ℝ := 1 / 4 - avg (fun x => (f₁ x) ^ 2)
    avg (fun x => ((f₁ x) ^ 2 - 1 / 4) ^ 2) ≤ 16 * δ := by
  intro f₀ f₁ δ
  let h : Cube n → ℝ := fun x => f₀ x - f₁ x
  have hf₀_sq : ∀ x : Cube n, (f₀ x) ^ 2 = 1 / 4 := fun x => by
    simp only [f₀]; cases f x <;> norm_num
  have hf₀_avg : avg f₀ = 0 := by
    have h1 : f₀ = fun x => (if f x then (1 : ℝ) else 0) - 1 / 2 := by
      ext x; simp only [f₀]; cases f x <;> norm_num
    rw [h1, avg_sub, avg_const, balanced_avg_indicator hf, sub_self]
  have hf₁_fhat : ∀ S : Finset (Fin n),
      fhat f₁ S = if S.card = 1 then fhat f₀ S else 0 :=
    fhat_linFunc_eq_fhat f₀
  have hfhat_h : ∀ S : Finset (Fin n),
      fhat h S = if S.card = 1 then 0 else fhat f₀ S := fun S => by
    show avg (fun x => h x * chi S x) = _
    have h1 : (fun x : Cube n => h x * chi S x) = fun x => f₀ x * chi S x - f₁ x * chi S x := by
      ext x; simp only [h]; ring
    rw [h1, avg_sub]
    change fhat f₀ S - fhat f₁ S = _
    rw [hf₁_fhat S]
    split_ifs <;> ring
  have hδ_eq : δ = avg (fun x => (h x) ^ 2) := by
    have htot : avg (fun x => (f₀ x) ^ 2) = 1 / 4 := by
      simp_rw [hf₀_sq, avg_const]
    have hsum : avg (fun x => (f₀ x) ^ 2) =
        avg (fun x => (f₁ x) ^ 2) + avg (fun x => (h x) ^ 2) := by
      rw [parseval f₀, parseval f₁, parseval h, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hf₁_fhat S, hfhat_h S]
      split_ifs <;> ring
    dsimp only [δ]
    linarith
  have hw_nn : 0 ≤ avg (fun x => (f₁ x) ^ 2) := avg_sq_nonneg f₁
  have hδ_nn : 0 ≤ δ := by rw [hδ_eq]; exact avg_sq_nonneg h
  have hw_le : avg (fun x => (f₁ x) ^ 2) ≤ 1 / 4 := by dsimp only [δ] at hδ_nn; linarith
  let X : Cube n → ℝ := fun x => (f₁ x) ^ 2 - 1 / 4
  by_cases hδ_big : (1 : ℝ) / 128 ≤ δ
  · have hX2 : avg (fun x => (X x) ^ 2) =
        avg (fun x => (f₁ x) ^ 4) - avg (fun x => (f₁ x) ^ 2) / 2 + 1 / 16 := by
      have hpt : (fun x : Cube n => (X x) ^ 2) =
          fun x => (f₁ x) ^ 4 - (1 / 2 : ℝ) * (f₁ x) ^ 2 + 1 / 16 := by
        ext x; simp only [X]; ring
      rw [hpt, avg_add, avg_sub, avg_const_mul, avg_const]
      ring
    have hf4 := avg_linFunc_fourth n (fun i => fhat f₀ {i})
    rw [hX2]
    nlinarith
  · push Not at hδ_big
    let small : Cube n → ℝ := fun x => if |f₁ x| ≤ 2 then (X x) ^ 2 else 0
    let large : Cube n → ℝ := fun x => if |f₁ x| ≤ 2 then 0 else (X x) ^ 2
    let ind : Cube n → ℝ := fun x => if |f₁ x| ≤ 2 then 0 else 1
    have hsplit : avg (fun x => (X x) ^ 2) = avg small + avg large := by
      rw [← avg_add]
      congr 1; ext x; simp only [small, large]; split_ifs <;> ring
    have hsmall : avg small ≤ (25 / 4 : ℝ) * δ := by
      rw [hδ_eq, ← avg_const_mul]
      refine avg_mono fun x => ?_
      simp only [small]
      split_ifs with hle
      · have hX_eq : X x = -(h x) * (f₁ x + f₀ x) := by
          simp only [X, h]; nlinarith [hf₀_sq x]
        have habs_f₀ : |f₀ x| = 1 / 2 := by
          simp only [f₀]; cases f x <;> norm_num
        have hsum_le : |f₁ x + f₀ x| ≤ 5 / 2 := by
          calc |f₁ x + f₀ x| ≤ |f₁ x| + |f₀ x| := abs_add_le _ _
            _ ≤ 2 + 1 / 2 := by linarith
            _ = 5 / 2 := by norm_num
        have hsq_le : (f₁ x + f₀ x) ^ 2 ≤ 25 / 4 := by
          have habs := abs_le.mp hsum_le
          nlinarith
        rw [hX_eq, mul_pow, neg_sq]
        nlinarith [sq_nonneg (h x)]
      · positivity
    have hind : avg ind ≤ (4 / 9 : ℝ) * δ := by
      rw [hδ_eq, ← avg_const_mul]
      refine avg_mono fun x => ?_
      simp only [ind]
      split_ifs with hle
      · positivity
      · push Not at hle
        have habs_f₀ : |f₀ x| = 1 / 2 := by
          simp only [f₀]; cases f x <;> norm_num
        have hh_ge : (3 / 2 : ℝ) ≤ |h x| := by
          have htri := abs_sub_abs_le_abs_sub (f₁ x) (f₀ x)
          have hneg : |f₁ x - f₀ x| = |h x| := by
            simp only [h]; rw [← abs_neg, neg_sub]
          linarith
        have hsq : (9 / 4 : ℝ) ≤ (h x) ^ 2 := by
          have := le_abs.mp hh_ge
          rcases this with hpos | hneg <;> nlinarith
        linarith
    have hlarge_eq : large = fun x => (X x) ^ 2 * ind x := by
      ext x; simp only [large, ind]; split_ifs <;> ring
    have hind_sq : (fun x : Cube n => (ind x) ^ 2) = ind := by
      ext x; simp only [ind]; split_ifs <;> norm_num
    have hX4 : avg (fun x => (X x) ^ 4) ≤ 81 * (avg (fun x => (X x) ^ 2)) ^ 2 :=
      deg_le_two_fourth_le X (linFunc_sq_sub_deg_le_two (fun i => fhat f₀ {i}) (1 / 4))
    have hcs := avg_cauchy_schwarz (fun x => (X x) ^ 2) ind
    rw [← hlarge_eq, hind_sq] at hcs
    have hpow4 : (fun x : Cube n => ((X x) ^ 2) ^ 2) = fun x => (X x) ^ 4 := by
      ext x; ring
    rw [hpow4] at hcs
    have hlarge_sq : (avg large) ^ 2 ≤ (3 / 5 * avg (fun x => (X x) ^ 2)) ^ 2 := by
      have h1 : (avg large) ^ 2 ≤ (81 * (avg (fun x => (X x) ^ 2)) ^ 2) * ((4 / 9 : ℝ) * δ) := by
        calc (avg large) ^ 2
            ≤ avg (fun x => (X x) ^ 4) * avg ind := hcs
          _ ≤ (81 * (avg (fun x => (X x) ^ 2)) ^ 2) * ((4 / 9 : ℝ) * δ) :=
              mul_le_mul hX4 hind (avg_nonneg fun x => by simp only [ind]; split_ifs <;> norm_num)
                (by positivity)
      have h2 : (36 : ℝ) * δ ≤ 9 / 25 := by linarith
      nlinarith [sq_nonneg (avg (fun x => (X x) ^ 2))]
    have hlarge : avg large ≤ (3 / 5 : ℝ) * avg (fun x => (X x) ^ 2) := by
      nlinarith [avg_nonneg (g := large) (fun x => by simp only [large]; split_ifs <;> positivity),
        avg_sq_nonneg X]
    linarith

/-! ### Part 7: Exact algebraic Hermite cubic lower bound for `√(1/2 + u)` -/

private lemma hermite_sqrt_lower_bound {ρ u : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (hu : -(1 / 2 : ℝ) ≤ u) :
    let a := Real.sqrt ((1 + ρ) / 2)
    let b := Real.sqrt ((1 - ρ) / 2)
    let u₀ := ρ / 2
    let c₀ := (a + b) * (a ^ 2 + 6 * a * b + b ^ 2) / (16 * a * b)
    let c₁ := -(a ^ 2 - 10 * a * b + b ^ 2) / (8 * a * b * (a + b))
    let c₂ := -1 / (4 * a * b * (a + b))
    let c₃ := 1 / (2 * a * b * (a + b) ^ 3)
    let K := ((a + b) ^ 2 + a * b) / (2 * a ^ 3 * b ^ 3 * (a + b) ^ 3)
    c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3 - K * (u ^ 2 - u₀ ^ 2) ^ 2 ≤
      Real.sqrt (1 / 2 + u) := by
  intro a b u₀ c₀ c₁ c₂ c₃ K
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hab_pos : 0 < a + b := by linarith
  have ha2 : a ^ 2 = (1 + ρ) / 2 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = (1 - ρ) / 2 := Real.sq_sqrt (by linarith)
  have hsum_sq : a ^ 2 + b ^ 2 = 1 := by linarith
  have hdiff_sq : a ^ 2 - b ^ 2 = ρ := by linarith
  set t := Real.sqrt (1 / 2 + u)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 1 / 2 + u := Real.sq_sqrt (by linarith)
  have hu_eq : u = t ^ 2 - (a ^ 2 + b ^ 2) / 2 := by linarith
  have hu0_eq : u₀ = (a ^ 2 - b ^ 2) / 2 := by dsimp only [u₀]; linarith
  have hpoly : c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3 - t =
      (t - a) ^ 2 * (t - b) ^ 2 * ((t + a + b) ^ 2 + a * b) / (2 * a * b * (a + b) ^ 3) := by
    rw [hu_eq]
    dsimp only [c₀, c₁, c₂, c₃]
    field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos, ne_of_gt hab_pos]
    ring
  have hfac : (u ^ 2 - u₀ ^ 2) ^ 2 =
      (t - a) ^ 2 * (t - b) ^ 2 * ((t + a) ^ 2 * (t + b) ^ 2) := by
    rw [hu_eq, hu0_eq]; ring
  have hdiff_nn : 0 ≤ K * (u ^ 2 - u₀ ^ 2) ^ 2 -
      (c₀ + c₁ * u + c₂ * u ^ 2 + c₃ * u ^ 3 - t) := by
    rw [hpoly, hfac]
    dsimp only [K]
    have hnum : 0 ≤ ((a + b) ^ 2 + a * b) * ((t + a) ^ 2 * (t + b) ^ 2) -
        a ^ 2 * b ^ 2 * ((t + a + b) ^ 2 + a * b) := by
      have hexpand :
          ((a + b) ^ 2 + a * b) * ((t + a) ^ 2 * (t + b) ^ 2) -
            a ^ 2 * b ^ 2 * ((t + a + b) ^ 2 + a * b) =
          t * (2 * a * b * (a + b) ^ 3) +
          t ^ 2 * (a ^ 4 + 7 * a ^ 3 * b + 13 * a ^ 2 * b ^ 2 + 7 * a * b ^ 3 + b ^ 4) +
          t ^ 3 * (2 * (a + b) * (a ^ 2 + 3 * a * b + b ^ 2)) +
          t ^ 4 * (a ^ 2 + 3 * a * b + b ^ 2) := by ring
      rw [hexpand]
      positivity
    have hrew :
        ((a + b) ^ 2 + a * b) / (2 * a ^ 3 * b ^ 3 * (a + b) ^ 3) *
          ((t - a) ^ 2 * (t - b) ^ 2 * ((t + a) ^ 2 * (t + b) ^ 2)) -
        (t - a) ^ 2 * (t - b) ^ 2 * ((t + a + b) ^ 2 + a * b) / (2 * a * b * (a + b) ^ 3) =
        (t - a) ^ 2 * (t - b) ^ 2 *
          (((a + b) ^ 2 + a * b) * ((t + a) ^ 2 * (t + b) ^ 2) -
            a ^ 2 * b ^ 2 * ((t + a + b) ^ 2 + a * b)) /
          (2 * a ^ 3 * b ^ 3 * (a + b) ^ 3) := by
      field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos, ne_of_gt hab_pos]
    rw [hrew]
    exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hnum) (by positivity)
  linarith

/-! ### Part 8: Unconditional proof of asymmetric 1/2-stability for all `0 < ρ ≤ 1/16` -/

private lemma low_rho_g3_bound {n : ℕ} {ρ δ w : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ 1 / 4) (hw_le : w ≤ 1 / 4)
    (c : Fin n → ℝ) (r : Cube n → ℝ)
    (hw_eq : avg (fun x => (linFunc c x) ^ 2) = w)
    (hr_avg : avg r = 0)
    (hr2_le : avg (fun x => (r x) ^ 2) ≤ ρ ^ 4 * δ)
    (hr4_le : avg (fun x => (r x) ^ 4) ≤ 81 * ρ ^ 8 * δ ^ 2)
    (hfkn : avg (fun x => ((linFunc c x) ^ 2 - 1 / 4) ^ 2) ≤ 16 * δ) :
    |avg (fun x => (ρ * linFunc c x + r x) ^ 3)| ≤ 13 * ρ ^ 4 * δ := by
  have hg3_eq : avg (fun x => (ρ * linFunc c x + r x) ^ 3) =
      3 * ρ ^ 2 * avg (fun x => ((linFunc c x) ^ 2 - 1 / 4) * r x) +
      3 * ρ * avg (fun x => linFunc c x * (r x) ^ 2) +
      avg (fun x => (r x) ^ 3) := by
    have hpt : (fun x : Cube n => (ρ * linFunc c x + r x) ^ 3) = fun x =>
        ρ ^ 3 * (linFunc c x) ^ 3 +
        3 * ρ ^ 2 * (((linFunc c x) ^ 2 - 1 / 4) * r x) +
        (3 * ρ ^ 2 / 4) * r x +
        3 * ρ * (linFunc c x * (r x) ^ 2) +
        (r x) ^ 3 := by
      ext x; ring
    rw [hpt, avg_add, avg_add, avg_add, avg_add, avg_const_mul, avg_const_mul, avg_const_mul,
      avg_const_mul, avg_linFunc_cube, hr_avg]
    ring
  have ht1 : |avg (fun x => ((linFunc c x) ^ 2 - 1 / 4) * r x)| ≤ 4 * ρ ^ 2 * δ := by
    have hcs := avg_cauchy_schwarz (fun x => (linFunc c x) ^ 2 - 1 / 4) r
    have hsq : (avg (fun x => ((linFunc c x) ^ 2 - 1 / 4) * r x)) ^ 2 ≤ (4 * ρ ^ 2 * δ) ^ 2 := by
      calc (avg (fun x => ((linFunc c x) ^ 2 - 1 / 4) * r x)) ^ 2
          ≤ avg (fun x => ((linFunc c x) ^ 2 - 1 / 4) ^ 2) * avg (fun x => (r x) ^ 2) := hcs
        _ ≤ (16 * δ) * (ρ ^ 4 * δ) :=
            mul_le_mul hfkn hr2_le (avg_sq_nonneg r) (by positivity)
        _ = (4 * ρ ^ 2 * δ) ^ 2 := by ring
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have ht2 : |avg (fun x => linFunc c x * (r x) ^ 2)| ≤ (9 / 2 : ℝ) * ρ ^ 4 * δ := by
    have hcs := avg_cauchy_schwarz (linFunc c) (fun x => (r x) ^ 2)
    have hpow4 : (fun x : Cube n => ((r x) ^ 2) ^ 2) = fun x => (r x) ^ 4 := by ext x; ring
    rw [hpow4, hw_eq] at hcs
    have hsq : (avg (fun x => linFunc c x * (r x) ^ 2)) ^ 2 ≤ ((9 / 2 : ℝ) * ρ ^ 4 * δ) ^ 2 := by
      calc (avg (fun x => linFunc c x * (r x) ^ 2)) ^ 2
          ≤ w * avg (fun x => (r x) ^ 4) := hcs
        _ ≤ (1 / 4) * (81 * ρ ^ 8 * δ ^ 2) :=
            mul_le_mul hw_le hr4_le (avg_nonneg fun x => by positivity) (by norm_num)
        _ = ((9 / 2 : ℝ) * ρ ^ 4 * δ) ^ 2 := by ring
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have ht3 : |avg (fun x => (r x) ^ 3)| ≤ (9 / 2 : ℝ) * ρ ^ 6 * δ := by
    have hcs := avg_cauchy_schwarz r (fun x => (r x) ^ 2)
    have hpow3 : (fun x : Cube n => r x * (r x) ^ 2) = fun x => (r x) ^ 3 := by ext x; ring
    have hpow4 : (fun x : Cube n => ((r x) ^ 2) ^ 2) = fun x => (r x) ^ 4 := by ext x; ring
    rw [hpow3, hpow4] at hcs
    have hsq : (avg (fun x => (r x) ^ 3)) ^ 2 ≤ ((9 / 2 : ℝ) * ρ ^ 6 * δ) ^ 2 := by
      calc (avg (fun x => (r x) ^ 3)) ^ 2
          ≤ avg (fun x => (r x) ^ 2) * avg (fun x => (r x) ^ 4) := hcs
        _ ≤ (ρ ^ 4 * δ) * (81 * ρ ^ 8 * δ ^ 2) :=
            mul_le_mul hr2_le hr4_le (avg_nonneg fun x => by positivity) (by positivity)
        _ = 81 * ρ ^ 12 * δ ^ 2 * δ := by ring
        _ ≤ 81 * ρ ^ 12 * δ ^ 2 * (1 / 4) :=
            mul_le_mul_of_nonneg_left hδ_le (by positivity)
        _ = ((9 / 2 : ℝ) * ρ ^ 6 * δ) ^ 2 := by ring
    exact abs_le_of_sq_le_sq hsq (by positivity)
  rw [hg3_eq]
  have h1 := abs_add_le
    (3 * ρ ^ 2 * avg (fun x => ((linFunc c x) ^ 2 - 1 / 4) * r x) +
      3 * ρ * avg (fun x => linFunc c x * (r x) ^ 2))
    (avg (fun x => (r x) ^ 3))
  have h2 := abs_add_le
    (3 * ρ ^ 2 * avg (fun x => ((linFunc c x) ^ 2 - 1 / 4) * r x))
    (3 * ρ * avg (fun x => linFunc c x * (r x) ^ 2))
  rw [abs_mul (3 * ρ ^ 2), abs_mul (3 * ρ), abs_of_pos (by positivity : 0 < 3 * ρ ^ 2),
    abs_of_pos (by positivity : 0 < 3 * ρ)] at h2
  have hb1 : 3 * ρ ^ 2 * |avg (fun x => ((linFunc c x) ^ 2 - 1 / 4) * r x)| ≤
      3 * ρ ^ 2 * (4 * ρ ^ 2 * δ) := mul_le_mul_of_nonneg_left ht1 (by positivity)
  have hb2 : 3 * ρ * |avg (fun x => linFunc c x * (r x) ^ 2)| ≤
      3 * ρ * ((9 / 2 : ℝ) * ρ ^ 4 * δ) := mul_le_mul_of_nonneg_left ht2 (by positivity)
  have hstep : 3 * ρ ^ 2 * (4 * ρ ^ 2 * δ) + 3 * ρ * ((9 / 2 : ℝ) * ρ ^ 4 * δ) +
      (9 / 2 : ℝ) * ρ ^ 6 * δ ≤ 13 * ρ ^ 4 * δ := by
    have hfac : 3 * ρ ^ 2 * (4 * ρ ^ 2 * δ) + 3 * ρ * ((9 / 2 : ℝ) * ρ ^ 4 * δ) +
        (9 / 2 : ℝ) * ρ ^ 6 * δ =
        (12 + (27 / 2 : ℝ) * ρ + (9 / 2 : ℝ) * ρ ^ 2) * (ρ ^ 4 * δ) := by ring
    rw [hfac]
    have hcomb : (12 : ℝ) + (27 / 2 : ℝ) * ρ + (9 / 2 : ℝ) * ρ ^ 2 ≤ 13 := by nlinarith
    calc (12 + (27 / 2 : ℝ) * ρ + (9 / 2 : ℝ) * ρ ^ 2) * (ρ ^ 4 * δ)
        ≤ 13 * (ρ ^ 4 * δ) := mul_le_mul_of_nonneg_right hcomb (by positivity)
      _ = 13 * ρ ^ 4 * δ := by ring
  linarith

private lemma low_rho_g2_var_bound {n : ℕ} {ρ δ w : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ 1 / 4) (hw_nn : 0 ≤ w) (hw_le : w ≤ 1 / 4)
    (c : Fin n → ℝ) (r : Cube n → ℝ)
    (hw_eq : avg (fun x => (linFunc c x) ^ 2) = w)
    (hr4_le : avg (fun x => (r x) ^ 4) ≤ 81 * ρ ^ 8 * δ ^ 2)
    (hfkn : avg (fun x => ((linFunc c x) ^ 2 - 1 / 4) ^ 2) ≤ 16 * δ) :
    avg (fun x => ((ρ * linFunc c x + r x) ^ 2 - (ρ / 2) ^ 2) ^ 2) ≤ 19 * ρ ^ 4 * δ := by
  let A : Cube n → ℝ := fun x => ρ ^ 2 * ((linFunc c x) ^ 2 - 1 / 4)
  let B : Cube n → ℝ := fun x => 2 * ρ * linFunc c x * r x
  let C : Cube n → ℝ := fun x => (r x) ^ 2
  have hABC : ∀ x, (ρ * linFunc c x + r x) ^ 2 - (ρ / 2) ^ 2 = A x + B x + C x := fun x => by
    simp only [A, B, C]; ring
  have hA2 : avg (fun x => (A x) ^ 2) ≤ 16 * ρ ^ 4 * δ := by
    have h1 : (fun x => (A x) ^ 2) = fun x => ρ ^ 4 * ((linFunc c x) ^ 2 - 1 / 4) ^ 2 := by
      ext x; simp only [A]; ring
    rw [h1, avg_const_mul]
    calc ρ ^ 4 * avg (fun x => ((linFunc c x) ^ 2 - 1 / 4) ^ 2)
        ≤ ρ ^ 4 * (16 * δ) := mul_le_mul_of_nonneg_left hfkn (by positivity)
      _ = 16 * ρ ^ 4 * δ := by ring
  have hB2 : avg (fun x => (B x) ^ 2) ≤ 16 * ρ ^ 6 * δ := by
    have h1 : (fun x => (B x) ^ 2) = fun x => 4 * ρ ^ 2 * ((linFunc c x) ^ 2 * (r x) ^ 2) := by
      ext x; simp only [B]; ring
    rw [h1, avg_const_mul]
    have hcs := avg_cauchy_schwarz (fun x => (linFunc c x) ^ 2) (fun x => (r x) ^ 2)
    have hpow4f : (fun x : Cube n => ((linFunc c x) ^ 2) ^ 2) = fun x => (linFunc c x) ^ 4 := by
      ext x; ring
    have hpow4r : (fun x : Cube n => ((r x) ^ 2) ^ 2) = fun x => (r x) ^ 4 := by ext x; ring
    rw [hpow4f, hpow4r] at hcs
    have hf1_4 : avg (fun x => (linFunc c x) ^ 4) ≤ 3 / 16 := by
      have h4 := avg_linFunc_fourth n c
      rw [hw_eq] at h4
      nlinarith
    have hsq : (avg (fun x => (linFunc c x) ^ 2 * (r x) ^ 2)) ^ 2 ≤ (4 * ρ ^ 4 * δ) ^ 2 := by
      calc (avg (fun x => (linFunc c x) ^ 2 * (r x) ^ 2)) ^ 2
          ≤ avg (fun x => (linFunc c x) ^ 4) * avg (fun x => (r x) ^ 4) := hcs
        _ ≤ (3 / 16) * (81 * ρ ^ 8 * δ ^ 2) :=
            mul_le_mul hf1_4 hr4_le (avg_nonneg fun x => by positivity) (by norm_num)
        _ = (243 / 16 : ℝ) * (ρ ^ 4 * δ) ^ 2 := by ring
        _ ≤ 16 * (ρ ^ 4 * δ) ^ 2 := by nlinarith [sq_nonneg (ρ ^ 4 * δ)]
        _ = (4 * ρ ^ 4 * δ) ^ 2 := by ring
    have hfr : avg (fun x => (linFunc c x) ^ 2 * (r x) ^ 2) ≤ 4 * ρ ^ 4 * δ :=
      (abs_le.mp (abs_le_of_sq_le_sq hsq (by positivity))).2
    calc 4 * ρ ^ 2 * avg (fun x => (linFunc c x) ^ 2 * (r x) ^ 2)
        ≤ 4 * ρ ^ 2 * (4 * ρ ^ 4 * δ) := mul_le_mul_of_nonneg_left hfr (by positivity)
      _ = 16 * ρ ^ 6 * δ := by ring
  have hC2 : avg (fun x => (C x) ^ 2) ≤ 25 * ρ ^ 8 * δ := by
    have h1 : (fun x => (C x) ^ 2) = fun x => (r x) ^ 4 := by ext x; simp only [C]; ring
    rw [h1]
    calc avg (fun x => (r x) ^ 4) ≤ 81 * ρ ^ 8 * δ ^ 2 := hr4_le
      _ = 81 * ρ ^ 8 * δ * δ := by ring
      _ ≤ 81 * ρ ^ 8 * δ * (1 / 4) := mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ = (81 / 4 : ℝ) * (ρ ^ 8 * δ) := by ring
      _ ≤ 25 * (ρ ^ 8 * δ) := by
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 25 * ρ ^ 8 * δ := by ring
  have hAB : avg (fun x => A x * B x) ≤ 16 * ρ ^ 5 * δ := by
    have hcs := avg_cauchy_schwarz A B
    have hsq : (avg (fun x => A x * B x)) ^ 2 ≤ (16 * ρ ^ 5 * δ) ^ 2 := by
      calc (avg (fun x => A x * B x)) ^ 2
          ≤ avg (fun x => (A x) ^ 2) * avg (fun x => (B x) ^ 2) := hcs
        _ ≤ (16 * ρ ^ 4 * δ) * (16 * ρ ^ 6 * δ) :=
            mul_le_mul hA2 hB2 (avg_sq_nonneg B) (by positivity)
        _ = (16 * ρ ^ 5 * δ) ^ 2 := by ring
    exact (abs_le.mp (abs_le_of_sq_le_sq hsq (by positivity))).2
  have hAC : avg (fun x => A x * C x) ≤ 20 * ρ ^ 6 * δ := by
    have hcs := avg_cauchy_schwarz A C
    have hsq : (avg (fun x => A x * C x)) ^ 2 ≤ (20 * ρ ^ 6 * δ) ^ 2 := by
      calc (avg (fun x => A x * C x)) ^ 2
          ≤ avg (fun x => (A x) ^ 2) * avg (fun x => (C x) ^ 2) := hcs
        _ ≤ (16 * ρ ^ 4 * δ) * (25 * ρ ^ 8 * δ) :=
            mul_le_mul hA2 hC2 (avg_sq_nonneg C) (by positivity)
        _ = (20 * ρ ^ 6 * δ) ^ 2 := by ring
    exact (abs_le.mp (abs_le_of_sq_le_sq hsq (by positivity))).2
  have hBC : avg (fun x => B x * C x) ≤ 20 * ρ ^ 7 * δ := by
    have hcs := avg_cauchy_schwarz B C
    have hsq : (avg (fun x => B x * C x)) ^ 2 ≤ (20 * ρ ^ 7 * δ) ^ 2 := by
      calc (avg (fun x => B x * C x)) ^ 2
          ≤ avg (fun x => (B x) ^ 2) * avg (fun x => (C x) ^ 2) := hcs
        _ ≤ (16 * ρ ^ 6 * δ) * (25 * ρ ^ 8 * δ) :=
            mul_le_mul hB2 hC2 (avg_sq_nonneg C) (by positivity)
        _ = (20 * ρ ^ 7 * δ) ^ 2 := by ring
    exact (abs_le.mp (abs_le_of_sq_le_sq hsq (by positivity))).2
  have hexp : avg (fun x => ((ρ * linFunc c x + r x) ^ 2 - (ρ / 2) ^ 2) ^ 2) =
      avg (fun x => (A x) ^ 2) + avg (fun x => (B x) ^ 2) + avg (fun x => (C x) ^ 2) +
      2 * avg (fun x => A x * B x) + 2 * avg (fun x => A x * C x) +
      2 * avg (fun x => B x * C x) := by
    have hpt : (fun x : Cube n => ((ρ * linFunc c x + r x) ^ 2 - (ρ / 2) ^ 2) ^ 2) = fun x =>
        (A x) ^ 2 + (B x) ^ 2 + (C x) ^ 2 +
        2 * (A x * B x) + 2 * (A x * C x) + 2 * (B x * C x) := by
      ext x; rw [hABC x]; ring
    rw [hpt, avg_add, avg_add, avg_add, avg_add, avg_add,
      avg_const_mul, avg_const_mul, avg_const_mul]
  rw [hexp]
  have hsum_coeff :
      (16 : ℝ) + 16 * ρ ^ 2 + 25 * ρ ^ 4 + 32 * ρ + 40 * ρ ^ 2 + 40 * ρ ^ 3 ≤ 19 := by
    have hρ2_le : ρ ^ 2 ≤ 1 / 256 := by nlinarith
    have hρ3_le : ρ ^ 3 ≤ 1 / 4096 := by nlinarith
    have hρ4_le : ρ ^ 4 ≤ 1 / 65536 := by nlinarith
    linarith
  have htot :
      16 * ρ ^ 4 * δ + 16 * ρ ^ 6 * δ + 25 * ρ ^ 8 * δ +
      2 * (16 * ρ ^ 5 * δ) + 2 * (20 * ρ ^ 6 * δ) + 2 * (20 * ρ ^ 7 * δ) =
      (16 + 16 * ρ ^ 2 + 25 * ρ ^ 4 + 32 * ρ + 40 * ρ ^ 2 + 40 * ρ ^ 3) * (ρ ^ 4 * δ) := by
    ring
  have hbound : (16 + 16 * ρ ^ 2 + 25 * ρ ^ 4 + 32 * ρ + 40 * ρ ^ 2 + 40 * ρ ^ 3) *
      (ρ ^ 4 * δ) ≤ 19 * (ρ ^ 4 * δ) :=
    mul_le_mul_of_nonneg_right hsum_coeff (by positivity)
  linarith

private lemma low_rho_hermite_combine {ρ δ Eg2 Eg3 Evar : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16) (hδ_nn : 0 ≤ δ)
    (hg2_le : Eg2 ≤ ρ ^ 2 / 4 - ρ ^ 2 * (1 - ρ ^ 2) * δ)
    (hg3_bound : |Eg3| ≤ 13 * ρ ^ 4 * δ)
    (hvar_nn : 0 ≤ Evar)
    (hvar_bound : Evar ≤ 19 * ρ ^ 4 * δ) :
    let a := Real.sqrt ((1 + ρ) / 2)
    let b := Real.sqrt ((1 - ρ) / 2)
    let c₀ := (a + b) * (a ^ 2 + 6 * a * b + b ^ 2) / (16 * a * b)
    let c₂ := -1 / (4 * a * b * (a + b))
    let c₃ := 1 / (2 * a * b * (a + b) ^ 3)
    let K := ((a + b) ^ 2 + a * b) / (2 * a ^ 3 * b ^ 3 * (a + b) ^ 3)
    (a + b) / 2 ≤ c₀ + c₂ * Eg2 + c₃ * Eg3 - K * Evar := by
  intro a b c₀ c₂ c₃ K
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hab_pos : 0 < a + b := by linarith
  have ha2 : a ^ 2 = (1 + ρ) / 2 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = (1 - ρ) / 2 := Real.sq_sqrt (by linarith)
  have hsum_sq : a ^ 2 + b ^ 2 = 1 := by linarith
  have hdiff_sq : a ^ 2 - b ^ 2 = ρ := by linarith
  set u₀ := ρ / 2
  have hc0_c2 : c₀ + c₂ * u₀ ^ 2 = (a + b) / 2 := by
    have hu0 : u₀ = (a ^ 2 - b ^ 2) / 2 := by dsimp only [u₀]; linarith
    rw [hu0]
    dsimp only [c₀, c₂]
    field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos, ne_of_gt hab_pos]
    ring
  have hab_prod_sq : (a * b) ^ 2 = (1 - ρ ^ 2) / 4 := by
    rw [mul_pow, ha2, hb2]; ring
  have hab_prod_pos : 0 < a * b := mul_pos ha_pos hb_pos
  have hab_prod_le : a * b ≤ 1 / 2 := by
    have h0 : 0 ≤ (a - b) ^ 2 := sq_nonneg _
    have h1 : (a - b) ^ 2 = a ^ 2 + b ^ 2 - 2 * (a * b) := by ring
    linarith
  have hab_prod_ge : (49 / 100 : ℝ) ≤ a * b := by
    have hρ2 : ρ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hρ0) hρ1 2
    have hsq : (49 / 100 : ℝ) ^ 2 ≤ (a * b) ^ 2 := by rw [hab_prod_sq]; linarith
    by_contra hlt
    push Not at hlt
    have hlt2 : (a * b) ^ 2 < (49 / 100 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hlt (le_of_lt hab_prod_pos) (by norm_num)
    linarith
  have hab_sum_sq : (a + b) ^ 2 = 1 + 2 * (a * b) := by
    have h1 : (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) := by ring
    linarith
  have hab_sum_le : a + b ≤ 10 / 7 := by
    by_contra hlt
    push Not at hlt
    have hlt2 : (10 / 7 : ℝ) ^ 2 < (a + b) ^ 2 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith
  have hab_sum_ge : (7 / 5 : ℝ) ≤ a + b := by
    by_contra hlt
    push Not at hlt
    have hlt2 : (a + b) ^ 2 < (7 / 5 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hlt (le_of_lt hab_pos) (by norm_num)
    linarith
  have hc2_le : (7 / 20 : ℝ) ≤ -c₂ := by
    dsimp only [c₂]
    rw [neg_div, neg_neg, div_le_div_iff₀ (by norm_num) (by positivity)]
    have hprod : a * b * (a + b) ≤ (1 / 2) * (10 / 7) :=
      mul_le_mul hab_prod_le hab_sum_le (le_of_lt hab_pos) (by norm_num)
    linarith
  have hc3_pos : 0 < c₃ := by dsimp only [c₃]; positivity
  have hc3_le : c₃ ≤ 2 / 5 := by
    dsimp only [c₃]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hcube : (7 / 5 : ℝ) ^ 3 ≤ (a + b) ^ 3 := pow_le_pow_left₀ (by norm_num) hab_sum_ge 3
    have hprod : (49 / 100 : ℝ) * (7 / 5) ^ 3 ≤ a * b * (a + b) ^ 3 :=
      mul_le_mul hab_prod_ge hcube (by positivity) (by positivity)
    norm_num at hprod
    linarith
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hK_le : K ≤ 4 := by
    dsimp only [K]
    rw [div_le_iff₀ (by positivity)]
    have hnum : (a + b) ^ 2 + a * b ≤ 5 / 2 := by linarith
    have hab3 : (49 / 100 : ℝ) ^ 3 ≤ (a * b) ^ 3 := pow_le_pow_left₀ (by norm_num) hab_prod_ge 3
    have hsum3 : (7 / 5 : ℝ) ^ 3 ≤ (a + b) ^ 3 := pow_le_pow_left₀ (by norm_num) hab_sum_ge 3
    have hprod : (49 / 100 : ℝ) ^ 3 * (7 / 5) ^ 3 ≤ (a * b) ^ 3 * (a + b) ^ 3 :=
      mul_le_mul hab3 hsum3 (by positivity) (by positivity)
    have hpow : 2 * a ^ 3 * b ^ 3 * (a + b) ^ 3 = 2 * ((a * b) ^ 3 * (a + b) ^ 3) := by ring
    rw [hpow]
    norm_num at hprod ⊢
    linarith
  have hgain : (7 / 20 : ℝ) * (255 / 256) * ρ ^ 2 * δ ≤ (-c₂) * (u₀ ^ 2 - Eg2) := by
    have hdiff_ge : ρ ^ 2 * (1 - ρ ^ 2) * δ ≤ u₀ ^ 2 - Eg2 := by
      have hu02 : u₀ ^ 2 = ρ ^ 2 / 4 := by dsimp only [u₀]; ring
      linarith
    have hρ2_le : ρ ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hρ0) hρ1 2
    have h1mρ2 : (255 / 256 : ℝ) ≤ 1 - ρ ^ 2 := by linarith
    have hdiff_ge2 : (255 / 256 : ℝ) * (ρ ^ 2 * δ) ≤ u₀ ^ 2 - Eg2 := by
      have hfac : ρ ^ 2 * (1 - ρ ^ 2) * δ = (1 - ρ ^ 2) * (ρ ^ 2 * δ) := by ring
      have hmul := mul_le_mul_of_nonneg_right h1mρ2 (show (0 : ℝ) ≤ ρ ^ 2 * δ by positivity)
      linarith
    have hmul2 := mul_le_mul hc2_le hdiff_ge2 (by positivity) (by linarith)
    linarith
  have hloss_c3 : -(2 / 5 : ℝ) * (13 * ρ ^ 4 * δ) ≤ c₃ * Eg3 := by
    have habs_low : -(13 * ρ ^ 4 * δ) ≤ Eg3 := (abs_le.mp hg3_bound).1
    have h1 : c₃ * (-(13 * ρ ^ 4 * δ)) ≤ c₃ * Eg3 :=
      mul_le_mul_of_nonneg_left habs_low (le_of_lt hc3_pos)
    have h2 : c₃ * (13 * ρ ^ 4 * δ) ≤ (2 / 5 : ℝ) * (13 * ρ ^ 4 * δ) :=
      mul_le_mul_of_nonneg_right hc3_le (by positivity)
    linarith
  have hloss_K : K * Evar ≤ 4 * (19 * ρ ^ 4 * δ) :=
    mul_le_mul hK_le hvar_bound hvar_nn (by norm_num)
  have hmargin : (2 / 5 : ℝ) * (13 * ρ ^ 4 * δ) + 4 * (19 * ρ ^ 4 * δ) ≤
      (7 / 20 : ℝ) * (255 / 256) * ρ ^ 2 * δ := by
    have hρ2_le : ρ ^ 2 ≤ 1 / 256 := by nlinarith
    have hfac : (2 / 5 : ℝ) * (13 * ρ ^ 4 * δ) + 4 * (19 * ρ ^ 4 * δ) =
        (406 / 5 : ℝ) * ρ ^ 2 * (ρ ^ 2 * δ) := by ring
    have hfac2 : (7 / 20 : ℝ) * (255 / 256) * ρ ^ 2 * δ =
        ((7 / 20 : ℝ) * (255 / 256)) * (ρ ^ 2 * δ) := by ring
    rw [hfac, hfac2]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hrew : c₀ + c₂ * Eg2 = (c₀ + c₂ * u₀ ^ 2) + (-c₂) * (u₀ ^ 2 - Eg2) := by ring
  linarith

private lemma stab_low_rho_le {n : ℕ} {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 16)
    {f : Cube n → Bool} (hf : Balanced f) (k : Fin n) (s : Bool) :
    stab ρ f ≤ stab ρ (fun x => x k == s) := by
  rw [stab_dictator, stab_eq_one_sub_two_avg_sqrt ρ hf]
  set a := Real.sqrt ((1 + ρ) / 2)
  set b := Real.sqrt ((1 - ρ) / 2)
  suffices hmain : (a + b) / 2 ≤ avg (fun x => Real.sqrt (noise ρ f x)) by linarith
  -- Define Fourier decomposition of f₀ = f - 1/2
  let f₀ : Cube n → ℝ := fun x => if f x then (1 / 2 : ℝ) else -(1 / 2 : ℝ)
  let c : Fin n → ℝ := fun i => fhat f₀ {i}
  let f₁ : Cube n → ℝ := linFunc c
  let g : Cube n → ℝ := fun x => noise ρ f x - 1 / 2
  let r : Cube n → ℝ := fun x => g x - ρ * f₁ x
  let w : ℝ := avg (fun x => (f₁ x) ^ 2)
  let δ : ℝ := 1 / 4 - w
  have hf₀_avg : avg f₀ = 0 := by
    have h1 : f₀ = fun x => (if f x then (1 : ℝ) else 0) - 1 / 2 := by
      ext x; simp only [f₀]; cases f x <;> norm_num
    rw [h1, avg_sub, avg_const, balanced_avg_indicator hf, sub_self]
  have hfhat0_empty : fhat f₀ ∅ = 0 := by
    unfold fhat; simp_rw [chi_empty, mul_one]; exact hf₀_avg
  have hf₀_sq : ∀ x : Cube n, (f₀ x) ^ 2 = 1 / 4 := fun x => by
    simp only [f₀]; cases f x <;> norm_num
  have hg_eq_T : g = T ρ f₀ := by
    ext x
    simp only [g, noise_eq_T]
    have h1 : f₀ = fun y => (if f y then (1 : ℝ) else 0) - 1 / 2 := by
      ext y; simp only [f₀]; cases f y <;> norm_num
    rw [h1, T_sub, T_const]
  have hg_avg : avg g = 0 := by
    rw [hg_eq_T, avg_T, hf₀_avg]
  have hf₁_fhat : ∀ S : Finset (Fin n),
      fhat f₁ S = if S.card = 1 then fhat f₀ S else 0 :=
    fhat_linFunc_eq_fhat f₀
  have hfhat_r : ∀ S : Finset (Fin n),
      fhat r S = if 2 ≤ S.card then ρ ^ S.card * fhat f₀ S else 0 := fun S => by
    have hr_sub : ∀ x, r x = T ρ f₀ x - ρ * f₁ x := fun x => by
      simp only [r, hg_eq_T]
    show avg (fun x => r x * chi S x) = _
    have h1 : (fun x => r x * chi S x) = fun x => T ρ f₀ x * chi S x - ρ * (f₁ x * chi S x) := by
      ext x; rw [hr_sub x]; ring
    rw [h1, avg_sub, avg_const_mul]
    change fhat (T ρ f₀) S - ρ * fhat f₁ S = _
    rw [fhat_T, hf₁_fhat]
    by_cases h2 : 2 ≤ S.card
    · have h1' : S.card ≠ 1 := by omega
      simp [h2, h1']
    · have hlt : S.card = 0 ∨ S.card = 1 := by omega
      rcases hlt with h0 | h1'
      · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
        subst hSe; simp [hfhat0_empty]
      · simp [h1']
  have hr_avg : avg r = 0 := by
    have h0 : fhat r ∅ = 0 := by rw [hfhat_r]; simp
    unfold fhat at h0; simp_rw [chi_empty, mul_one] at h0; exact h0
  have hsum_f0 : ∑ S : Finset (Fin n), (fhat f₀ S) ^ 2 = 1 / 4 := by
    rw [← parseval f₀]; simp_rw [hf₀_sq, avg_const]
  have hw_eq : w = ∑ S : Finset (Fin n), if S.card = 1 then (fhat f₀ S) ^ 2 else 0 := by
    dsimp only [w]; rw [parseval f₁]
    refine Finset.sum_congr rfl fun S _ => by rw [hf₁_fhat]; split_ifs <;> norm_num
  have hδ_sum : δ = ∑ S : Finset (Fin n), if 2 ≤ S.card then (fhat f₀ S) ^ 2 else 0 := by
    dsimp only [δ]
    rw [← hsum_f0, hw_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases h2 : 2 ≤ S.card
    · have h1' : S.card ≠ 1 := by omega
      simp [h2, h1']
    · have hlt : S.card = 0 ∨ S.card = 1 := by omega
      rcases hlt with h0 | h1'
      · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
        subst hSe; simp [hfhat0_empty]
      · simp [h1']
  have hδ_nn : 0 ≤ δ := by
    rw [hδ_sum]; exact Finset.sum_nonneg fun S _ => by split_ifs <;> positivity
  have hw_nn : 0 ≤ w := avg_sq_nonneg f₁
  have hw_le : w ≤ 1 / 4 := by dsimp only [δ] at hδ_nn; linarith
  have hδ_le : δ ≤ 1 / 4 := by dsimp only [δ]; linarith
  have hg2_le : avg (fun x => (g x) ^ 2) ≤ ρ ^ 2 / 4 - ρ ^ 2 * (1 - ρ ^ 2) * δ := by
    rw [hg_eq_T, parseval]
    have h1 : (∑ S : Finset (Fin n), (fhat (T ρ f₀) S) ^ 2) ≤
        ρ ^ 2 * w + ρ ^ 4 * δ := by
      rw [hw_eq, hδ_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [fhat_T, mul_pow]
      by_cases h2 : 2 ≤ S.card
      · have h1' : S.card ≠ 1 := by omega
        simp only [h1', ↓reduceIte, h2, mul_zero, zero_add]
        have hpow : (ρ ^ S.card) ^ 2 ≤ ρ ^ 4 := by
          rw [← pow_mul]
          exact pow_le_pow_of_le_one (le_of_lt hρ0) (by linarith) (by omega)
        exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
      · have hlt : S.card = 0 ∨ S.card = 1 := by omega
        rcases hlt with h0 | h1'
        · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
          subst hSe; simp [hfhat0_empty]
        · simp [h1']
    dsimp only [δ] at h1 ⊢
    linarith
  have hr2_le : avg (fun x => (r x) ^ 2) ≤ ρ ^ 4 * δ := by
    rw [parseval r, hδ_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [hfhat_r S]
    split_ifs with h2
    · rw [mul_pow, ← pow_mul]
      have hpow : ρ ^ (S.card * 2) ≤ ρ ^ 4 :=
        pow_le_pow_of_le_one (le_of_lt hρ0) (by linarith) (by omega)
      exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
    · norm_num
  have hr4_le : avg (fun x => (r x) ^ 4) ≤ 81 * ρ ^ 8 * δ ^ 2 := by
    let σ : ℝ := (Real.sqrt 3)⁻¹
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq3_ne : Real.sqrt 3 ≠ 0 := by positivity
    have hσ_cond : 3 * σ ^ 2 ≤ 1 := by simp only [σ, inv_pow, hsq3]; norm_num
    let rt : Cube n → ℝ := fun x =>
      ∑ S : Finset (Fin n),
        (if 2 ≤ S.card then (Real.sqrt 3 * ρ) ^ S.card * fhat f₀ S else 0) * chi S x
    have hTrt : T σ rt = r := by
      ext x
      rw [T_sum]
      conv_rhs => rw [fourier_expansion r x]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [T_const_mul, T_chi, hfhat_r S]
      split_ifs with h2
      · have hcancel : σ ^ S.card * (Real.sqrt 3 * ρ) ^ S.card = ρ ^ S.card := by
          rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hsq3_ne, one_pow, one_mul]
        calc (Real.sqrt 3 * ρ) ^ S.card * fhat f₀ S * (σ ^ S.card * chi S x)
            = (σ ^ S.card * (Real.sqrt 3 * ρ) ^ S.card) * (fhat f₀ S * chi S x) := by ring
          _ = ρ ^ S.card * fhat f₀ S * chi S x := by rw [hcancel]; ring
      · ring
    have hbb := bonami_beckner_2_4 n σ hσ_cond rt
    rw [hTrt] at hbb
    have hrt2 : avg (fun x => (rt x) ^ 2) ≤ 9 * ρ ^ 4 * δ := by
      rw [parseval rt, hδ_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [fhat_linear_comb]
      split_ifs with h2
      · rw [mul_pow, ← pow_mul, mul_comm S.card 2, pow_mul, mul_pow, hsq3]
        have h3ρ : 3 * ρ ^ 2 ≤ 1 := by nlinarith
        have hpow : (3 * ρ ^ 2) ^ S.card ≤ (3 * ρ ^ 2) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) h3ρ h2
        calc (3 * ρ ^ 2) ^ S.card * (fhat f₀ S) ^ 2
            ≤ (3 * ρ ^ 2) ^ 2 * (fhat f₀ S) ^ 2 := mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
          _ = 9 * ρ ^ 4 * (fhat f₀ S) ^ 2 := by ring
      · norm_num
    have hrt2_nn := avg_sq_nonneg rt
    calc avg (fun x => (r x) ^ 4)
        ≤ (avg (fun x => (rt x) ^ 2)) ^ 2 := hbb
      _ ≤ (9 * ρ ^ 4 * δ) ^ 2 := by nlinarith
      _ = 81 * ρ ^ 8 * δ ^ 2 := by ring
  have hfkn : avg (fun x => ((linFunc c x) ^ 2 - 1 / 4) ^ 2) ≤ 16 * δ :=
    fkn_quadratic_bound f hf
  have hg_eq_decomp : (fun x => g x) = fun x => ρ * linFunc c x + r x := by
    ext x; simp only [r, f₁]; ring
  have hg3_bound : |avg (fun x => (g x) ^ 3)| ≤ 13 * ρ ^ 4 * δ := by
    have h := low_rho_g3_bound hρ0 hρ1 hδ_nn hδ_le hw_le c r rfl hr_avg hr2_le hr4_le hfkn
    have hfun : (fun x => (g x) ^ 3) = fun x => (ρ * linFunc c x + r x) ^ 3 := by
      ext x; rw [congrFun hg_eq_decomp x]
    rw [hfun]; exact h
  have hg2_var_bound : avg (fun x => ((g x) ^ 2 - (ρ / 2) ^ 2) ^ 2) ≤ 19 * ρ ^ 4 * δ := by
    have h := low_rho_g2_var_bound hρ0 hρ1 hδ_nn hδ_le hw_nn hw_le c r rfl hr4_le hfkn
    have hfun : (fun x => ((g x) ^ 2 - (ρ / 2) ^ 2) ^ 2) =
        fun x => ((ρ * linFunc c x + r x) ^ 2 - (ρ / 2) ^ 2) ^ 2 := by
      ext x; rw [congrFun hg_eq_decomp x]
    rw [hfun]; exact h
  set u₀ := ρ / 2
  set c₀ := (a + b) * (a ^ 2 + 6 * a * b + b ^ 2) / (16 * a * b)
  set c₁ := -(a ^ 2 - 10 * a * b + b ^ 2) / (8 * a * b * (a + b))
  set c₂ := -1 / (4 * a * b * (a + b))
  set c₃ := 1 / (2 * a * b * (a + b) ^ 3)
  set K := ((a + b) ^ 2 + a * b) / (2 * a ^ 3 * b ^ 3 * (a + b) ^ 3)
  have havg_herm :
      c₀ + c₁ * avg g + c₂ * avg (fun x => (g x) ^ 2) + c₃ * avg (fun x => (g x) ^ 3) -
        K * avg (fun x => ((g x) ^ 2 - u₀ ^ 2) ^ 2) ≤
      avg (fun x => Real.sqrt (noise ρ f x)) := by
    have hpt : ∀ x : Cube n,
        c₀ + c₁ * g x + c₂ * (g x) ^ 2 + c₃ * (g x) ^ 3 - K * ((g x) ^ 2 - u₀ ^ 2) ^ 2 ≤
          Real.sqrt (noise ρ f x) := fun x => by
      have hnx : 1 / 2 + g x = noise ρ f x := by simp only [g]; ring
      rw [← hnx]
      exact hermite_sqrt_lower_bound hρ0 hρ1
        (by simp only [g]; linarith [noise_nonneg (le_of_lt hρ0) (by linarith) f x])
    have hmono := avg_mono hpt
    rw [avg_sub, avg_add, avg_add, avg_add, avg_const, avg_const_mul, avg_const_mul,
      avg_const_mul, avg_const_mul] at hmono
    exact hmono
  have hcomb := low_rho_hermite_combine hρ0 hρ1 hδ_nn hg2_le hg3_bound
    (avg_sq_nonneg _) hg2_var_bound
  have hfinal : (a + b) / 2 ≤
      c₀ + c₁ * avg g + c₂ * avg (fun x => (g x) ^ 2) + c₃ * avg (fun x => (g x) ^ 3) -
        K * avg (fun x => ((g x) ^ 2 - u₀ ^ 2) ^ 2) := by
    rw [hg_avg, mul_zero, add_zero]
    exact hcomb
  exact le_trans hfinal havg_herm

/-! ### Part 9: Main reduction theorem -/

/-- Asymmetric 1/2-stability in the moderate-correlation regime `1/16 < ρ ≤ 1/2`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), 1 ≤ n → (1 : ℝ) / 16 < ρ → ρ ≤ 1 / 2 →
    ∀ f : Cube n → Bool, Balanced f →
      ∀ (k : Fin n) (s : Bool), stab ρ f ≤ stab ρ (fun x => x k == s)

/-- Asymmetric 1/2-stability in the high-correlation regime `1/2 < ρ < 1`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), 1 ≤ n → (1 : ℝ) / 2 < ρ → ρ < 1 →
    ∀ f : Cube n → Bool, Balanced f →
      ∀ (k : Fin n) (s : Bool), stab ρ f ≤ stab ρ (fun x => x k == s)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2410_10147.main := by
  intro hH1 hH2 n ρ hn hρ0 hρ1 f hf k s
  have hasym : ∀ g : Cube n → Bool, Balanced g → ∀ s' : Bool,
      stab ρ g ≤ stab ρ (fun x => x k == s') := by
    intro g hg s'
    by_cases h0 : ρ = 0
    · subst h0; exact stab_zero_le hg k s'
    · by_cases h1 : ρ = 1
      · subst h1; exact stab_one_le hg k s'
      · have hρ0' : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm h0)
        have hρ1' : ρ < 1 := lt_of_le_of_ne hρ1 h1
        by_cases hlow : ρ ≤ 1 / 16
        · exact stab_low_rho_le hρ0' hlow hg k s'
        · push Not at hlow
          by_cases hmid : ρ ≤ 1 / 2
          · exact hH1 n ρ hn hlow hmid g hg k s'
          · push Not at hmid
            exact hH2 n ρ hn hmid hρ1' g hg k s'
  refine ⟨hasym f hf s, ?_⟩
  rw [stabSym_eq_add ρ f, stabSym_eq_add ρ (fun x => x k == s), not_dictator k s]
  exact add_le_add (hasym f hf s) (hasym (fun y => !f y) (balanced_not hf) (!s))

end OMA.R_arxiv_2410_10147_R1

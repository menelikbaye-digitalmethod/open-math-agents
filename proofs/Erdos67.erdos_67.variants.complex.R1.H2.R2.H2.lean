import OMAReductions.R_Erdos67_erdos_67_variants_complex_R1_H2_R2
import Mathlib

-- Step Erdos67.erdos_67.variants.complex.R1.H2.R2.H2: hypothesis H2 of reduction Erdos67.erdos_67.variants.complex.R1.H2.R2
/-!
Generalised Borwein-Choi-Coons theorem in the logarithmic mean (statement: T. Tao, The Erdos
discrepancy problem, Discrete Analysis 2016:1, section 4). The proof here is a Fourier variant.
* If the mean does not tend to infinity, an ultrafilter gives a positive mean E that is exactly
  invariant under shifts and (after the factor 1/d) dilations, and E |sum_{m<=H} G(n+m)|^2 <= C
  for all H, where G(n) = g(n) n^(-it).
* Fourier coefficients fc(x) = E G(n) e(-xn) satisfy G(d) fc(dx) = sum_{j<d} fc(x + j/d). For the
  approximant F_w (G at primes <= w or dividing q, chi elsewhere) units act with modulus one, so
  |fc(1/r^(i+1))| >= r^(-i) |fc(1/r)|; changing F at one prime costs an explicit Euler factor.
* Turan-Kubilius with weights 1/n: G is close to a unit constant times F_w.
* Bessel at the frequencies 1/r^(i+1), averaged over H < r^k, gives a contradiction.
Credit: the Mertens upper bound (log_factorial_eq_sum ... sum_log_div_le_nat) is reused from the
merged proof proofs/BalancedPrimes.balanced_primes.R1.H2.lean (@ivillar). The shift invariant mean
(IsMean ... exists_mean) is reused from our proof of
ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.logarithmic_two_point.R3.H1.
-/

namespace OMA.BCC
open Finset

structure IsMean (E : (ℕ → ℝ) →ₗ[ℝ] ℝ) : Prop where
  pos : ∀ (f : ℕ → ℝ) (C : ℝ), (∀ n, 0 ≤ f n) → (∀ n, f n ≤ C) → 0 ≤ E f
  one : E (fun _ => 1) = 1
  shift : ∀ (f : ℕ → ℝ) (C : ℝ), (∀ n, |f n| ≤ C) → E (fun n => f (n + 1)) = E f

variable {E : (ℕ → ℝ) →ₗ[ℝ] ℝ}

lemma IsMean.shifts (hE : IsMean E) (f : ℕ → ℝ) (C : ℝ) (hf : ∀ n, |f n| ≤ C) (j : ℕ) :
    E (fun n => f (n + j)) = E f := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← ih, ← hE.shift (fun n => f (n + j)) C (fun n => hf _)]
    congr 1; funext n; congr 1; omega

lemma IsMean.mono (hE : IsMean E) (f g : ℕ → ℝ) (C : ℝ) (hfg : ∀ n, f n ≤ g n)
    (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, g n ≤ C) : E f ≤ E g := by
  have := hE.pos (g - f) C (fun n => by simpa using hfg n)
    (fun n => by have := hf n; have := hg n; simp only [Pi.sub_apply]; linarith)
  rw [map_sub] at this; linarith

lemma E_smul (E : (ℕ → ℝ) →ₗ[ℝ] ℝ) (c : ℝ) (f : ℕ → ℝ) : E (fun n => c * f n) = c * E f := by
  exact E.map_smul c f

lemma E_add (E : (ℕ → ℝ) →ₗ[ℝ] ℝ) (f g : ℕ → ℝ) : E (fun n => f n + g n) = E f + E g :=
  E.map_add f g

lemma E_sum (E : (ℕ → ℝ) →ₗ[ℝ] ℝ) {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ) :
    E (fun n => ∑ i ∈ S, f i n) = ∑ i ∈ S, E (f i) := by
  rw [← map_sum]; congr 1; funext n; simp

lemma IsMean.const (hE : IsMean E) (c : ℝ) : E (fun _ => c) = c := by
  have := E_smul E c (fun _ => 1)
  rw [hE.one] at this; simpa using this

open Filter Topology

noncomputable def A (N : ℕ) (f : ℕ → ℝ) : ℝ := (∑ n ∈ Icc 1 N, f n / (n : ℝ)) / Real.log N

lemma A_add (N : ℕ) (f g : ℕ → ℝ) : A N (f + g) = A N f + A N g := by
  simp only [A, Pi.add_apply, add_div, Finset.sum_add_distrib]

lemma A_smul (N : ℕ) (c : ℝ) (f : ℕ → ℝ) : A N (c • f) = c * A N f := by
  simp only [A, Pi.smul_apply, smul_eq_mul, mul_div_assoc, ← Finset.mul_sum]

lemma log_ge (N : ℕ) (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : (3 : ℝ) ≤ N := by exact_mod_cast hN
  linarith [Real.exp_one_lt_d9]

lemma harm_eq (N : ℕ) : ((harmonic N : ℚ) : ℝ) = ∑ n ∈ Icc 1 N, 1 / (n : ℝ) := by
  rw [harmonic_eq_sum_Icc]; push_cast; simp

lemma A_abs (N : ℕ) (hN : 3 ≤ N) (f : ℕ → ℝ) (C : ℝ) (hf : ∀ n, |f n| ≤ C) :
    |A N f| ≤ 2 * C := by
  have hl := log_ge N hN
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf 0)
  unfold A
  rw [abs_div, abs_of_pos (a := Real.log N) (by linarith), div_le_iff₀ (by linarith)]
  calc _ ≤ ∑ n ∈ Icc 1 N, |f n / (n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Icc 1 N, C * (1 / (n : ℝ)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [abs_div, Nat.abs_cast, mul_one_div]
        exact div_le_div_of_nonneg_right (hf n) (by positivity)
    _ = C * ((harmonic N : ℚ) : ℝ) := by rw [harm_eq, Finset.mul_sum]
    _ ≤ C * (1 + Real.log N) := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) hC
    _ ≤ _ := by nlinarith

lemma A_lim (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (f : ℕ → ℝ) (C : ℝ)
    (hf : ∀ n, |f n| ≤ C) : ∃ l, Tendsto (fun N => A N f) U (𝓝 l) := by
  have hmem : Set.Icc (-(2 * C)) (2 * C) ∈ U.map (fun N => A N f) := by
    rw [Ultrafilter.mem_map]
    exact hU (mem_of_superset (mem_atTop 3) fun N hN => by
      simpa [abs_le] using A_abs N hN f C hf)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
  exact ⟨x, hx⟩

lemma A_one : Tendsto (fun N => A N (fun _ => 1)) atTop (𝓝 1) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => 1 + (Real.log N)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hlog.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hl := log_ge N hN
    have h := log_add_one_le_harmonic N
    rw [harm_eq] at h
    have hN0 : (0 : ℝ) < N := by positivity
    have h3 : Real.log N ≤ Real.log (N + 1) := by
      apply Real.log_le_log hN0; linarith
    unfold A
    rw [le_div_iff₀ (by linarith)]
    push_cast at h
    linarith
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hl := log_ge N hN
    have h := harmonic_le_one_add_log N
    rw [harm_eq] at h
    unfold A
    rw [div_le_iff₀ (by linarith), add_mul, inv_mul_cancel₀ (by linarith)]
    linarith

lemma A_shift (f : ℕ → ℝ) (C : ℝ) (hf : ∀ n, |f n| ≤ C) :
    Tendsto (fun N => A N (fun n => f (n + 1)) - A N f) atTop (𝓝 0) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf 0)
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have key : ∀ N : ℕ, |∑ n ∈ Icc 1 N, (f (n + 1) - f n) / (n : ℝ) -
      f (N + 1) / ((N : ℝ) + 1) + f 1| ≤ C * (1 - 1 / ((N : ℝ) + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      set D := ∑ n ∈ Icc 1 N, (f (n + 1) - f n) / (n : ℝ)
      have e : D + (f (N + 1 + 1) - f (N + 1)) / ((N : ℝ) + 1) - f (N + 1 + 1) / ((N : ℝ) + 1 + 1)
          + f 1 = (D - f (N + 1) / ((N : ℝ) + 1) + f 1) +
          f (N + 1 + 1) * (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + 1)) := by ring
      rw [e]
      have hpos : 0 ≤ 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + 1) := by
        rw [sub_nonneg]
        apply one_div_le_one_div_of_le <;> [positivity; linarith]
      have h1 : |f (N + 1 + 1) * (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + 1))| ≤
          C * (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + 1)) := by
        rw [abs_mul, abs_of_nonneg hpos]
        exact mul_le_mul_of_nonneg_right (hf _) hpos
      have h2 := abs_add_le (D - f (N + 1) / ((N : ℝ) + 1) + f 1)
        (f (N + 1 + 1) * (1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 1 + 1)))
      linarith
  have hb : ∀ N : ℕ, |∑ n ∈ Icc 1 N, (f (n + 1) - f n) / (n : ℝ)| ≤ 3 * C := by
    intro N
    have h1 := abs_le.1 (key N)
    have h2 : 0 ≤ C * (1 / ((N : ℝ) + 1)) := by positivity
    have h3 : |f (N + 1) / ((N : ℝ) + 1)| ≤ C := by
      rw [abs_div]
      have h4 : (1 : ℝ) ≤ |(N : ℝ) + 1| := by
        rw [abs_of_nonneg (by positivity)]
        have : (0 : ℝ) ≤ N := by positivity
        linarith
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hf (N + 1)]
    have h4 := abs_le.1 h3
    have h5 := abs_le.1 (hf 1)
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  have h0 : Tendsto (fun N : ℕ => 3 * C * (Real.log N)⁻¹) atTop (𝓝 0) := by
    simpa using hlog.inv_tendsto_atTop.const_mul (3 * C)
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hl := log_ge N hN
  have e : A N (fun n => f (n + 1)) - A N f =
      (∑ n ∈ Icc 1 N, (f (n + 1) - f n) / (n : ℝ)) / Real.log N := by
    unfold A; rw [← sub_div, ← Finset.sum_sub_distrib]; simp only [sub_div]
  rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (a := Real.log N) (by linarith), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (hb N) (by linarith)

lemma exists_mean (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) :
    ∃ E : (ℕ → ℝ) →ₗ[ℝ] ℝ, IsMean E ∧ ∀ (f : ℕ → ℝ) (C : ℝ), (∀ n, |f n| ≤ C) →
      Tendsto (fun N => A N f) U (𝓝 (E f)) := by
  let V : Submodule ℝ (ℕ → ℝ) :=
    { carrier := {f | ∃ l, Tendsto (fun N => A N f) U (𝓝 l)}
      add_mem' := by
        rintro f g ⟨l, hl⟩ ⟨m, hm⟩
        exact ⟨l + m, by simpa only [A_add] using hl.add hm⟩
      zero_mem' := ⟨0, by simp [A]⟩
      smul_mem' := by
        rintro c f ⟨l, hl⟩
        exact ⟨c * l, by simpa only [A_smul] using hl.const_mul c⟩ }
  have hV : ∀ f : V, ∃ l, Tendsto (fun N => A N (f : ℕ → ℝ)) U (𝓝 l) := fun f => f.2
  choose φ hφ using hV
  let Φ : V →ₗ[ℝ] ℝ :=
    { toFun := φ
      map_add' := fun f g => tendsto_nhds_unique (hφ (f + g)) (by
        have := (hφ f).add (hφ g)
        refine this.congr fun N => ?_
        exact (A_add N _ _).symm)
      map_smul' := fun c f => tendsto_nhds_unique (hφ (c • f)) (by
        have := (hφ f).const_mul c
        refine this.congr fun N => ?_
        exact (A_smul N _ _).symm) }
  obtain ⟨E, hE⟩ := LinearMap.exists_extend Φ
  have hT : ∀ (f : ℕ → ℝ) (C : ℝ), (∀ n, |f n| ≤ C) →
      Tendsto (fun N => A N f) U (𝓝 (E f)) := by
    intro f C hf
    have hfV : f ∈ V := A_lim U hU f C hf
    have h1 : E f = φ ⟨f, hfV⟩ := by
      have := congrArg (fun L => L ⟨f, hfV⟩) hE
      exact this
    rw [h1]; exact hφ ⟨f, hfV⟩
  refine ⟨E, ⟨?_, ?_, ?_⟩, hT⟩
  · intro f C h0 hC
    refine ge_of_tendsto' (hT f C (fun n => by rw [abs_of_nonneg (h0 n)]; exact hC n)) fun N => ?_
    exact div_nonneg (Finset.sum_nonneg fun n _ => div_nonneg (h0 n) (by positivity))
      (Real.log_natCast_nonneg N)
  · exact tendsto_nhds_unique (hT (fun _ => 1) 1 (by simp)) (A_one.mono_left hU)
  · intro f C hf
    have h1 := (hT (fun n => f (n + 1)) C (fun n => hf _)).sub (hT f C hf)
    have h2 := tendsto_nhds_unique h1 ((A_shift f C hf).mono_left hU)
    linarith


lemma IsMean.abs_le (hE : IsMean E) (f : ℕ → ℝ) (c : ℝ) (hf : ∀ n, |f n| ≤ c) : |E f| ≤ c := by
  have h1 := hE.pos (fun n => c + f n) (2 * c)
    (fun n => by linarith [(_root_.abs_le.1 (hf n)).1])
    (fun n => by linarith [(_root_.abs_le.1 (hf n)).2])
  have h2 := hE.pos (fun n => c + (-1) * f n) (2 * c)
    (fun n => by linarith [(_root_.abs_le.1 (hf n)).2])
    (fun n => by linarith [(_root_.abs_le.1 (hf n)).1])
  rw [E_add, hE.const] at h1 h2
  rw [E_smul] at h2
  rw [_root_.abs_le]; constructor <;> linarith

lemma IsMean.null (hE : IsMean E) (f : ℕ → ℝ) (C : ℝ) (hf : ∀ n, |f n| ≤ C)
    (h0 : Tendsto f atTop (𝓝 0)) : E f = 0 := by
  have : ∀ ε : ℝ, 0 < ε → |E f| ≤ ε := by
    intro ε hε
    obtain ⟨j, hj⟩ := (Metric.tendsto_atTop.1 h0) ε hε
    rw [← hE.shifts f C hf j]
    refine hE.abs_le _ ε fun n => ?_
    have := hj (n + j) (by omega)
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  exact abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using this ε hε)
    (abs_nonneg _))

lemma IsMean.le (hE : IsMean E) (f g : ℕ → ℝ) (C : ℝ) (hf : ∀ n, |f n| ≤ C) (hg : ∀ n, |g n| ≤ C)
    (hfg : ∀ n, 1 ≤ n → f n ≤ g n) : E f ≤ E g := by
  have h1 : E (fun n => f (n + 1)) ≤ E (fun n => g (n + 1)) := by
    have := hE.pos (fun n => g (n + 1) + (-1) * f (n + 1)) (2 * C)
      (fun n => by linarith [hfg (n + 1) (by omega)])
      (fun n => by linarith [(_root_.abs_le.1 (hf (n + 1))).1, (_root_.abs_le.1 (hg (n + 1))).2])
    rw [E_add, E_smul] at this
    linarith
  rwa [hE.shift f C hf, hE.shift g C hg] at h1

lemma harm_tail (N d : ℕ) (hd : 0 < d) (hN : 0 < N) (f : ℕ → ℝ) (C : ℝ) (hf : ∀ n, |f n| ≤ C) :
    |∑ k ∈ Icc 1 N, f k / (k : ℝ) - ∑ k ∈ Icc 1 (N / d), f k / (k : ℝ)| ≤ C * (1 + Real.log d) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf 0)
  have hsub : Icc 1 (N / d) ⊆ Icc 1 N := Finset.Icc_subset_Icc_right (Nat.div_le_self _ _)
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have h1 : ∑ k ∈ Icc 1 N \ Icc 1 (N / d), 1 / (k : ℝ) ≤ 1 + Real.log d := by
    have e := Finset.sum_sdiff (f := fun k : ℕ => 1 / (k : ℝ)) hsub
    rw [← harm_eq, ← harm_eq] at e
    have h2 := harmonic_le_one_add_log N
    have h3 := log_add_one_le_harmonic (N / d)
    have h4 : Real.log N - Real.log d ≤ Real.log (((N / d : ℕ) + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have := Nat.lt_div_mul_add (a := N) hd
      have h5 : N ≤ (N / d + 1) * d := by rw [add_mul, one_mul]; exact this.le
      exact_mod_cast h5
    linarith
  calc _ ≤ ∑ k ∈ Icc 1 N \ Icc 1 (N / d), |f k / (k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Icc 1 N \ Icc 1 (N / d), C * (1 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_div, Nat.abs_cast, mul_one_div]
        exact div_le_div_of_nonneg_right (hf k) (by positivity)
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h1 hC

lemma dil_sum (N d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, (if d ∣ n then f (n / d) else 0) / (n : ℝ) =
      (1 / (d : ℝ)) * ∑ k ∈ Icc 1 (N / d), f k / (k : ℝ) := by
  have e : ∀ n ∈ Icc 1 N, (if d ∣ n then f (n / d) else 0) / (n : ℝ) =
      if d ∣ n then f (n / d) / (n : ℝ) else 0 := by
    intro n _; split_ifs <;> simp
  rw [Finset.sum_congr rfl e, ← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_Icc] at hk
    rw [mem_filter, mem_Icc]
    refine ⟨⟨Nat.mul_pos hd hk.1, ?_⟩, dvd_mul_right _ _⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).1 hk.2
  · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hd h
  · intro n hn
    rw [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hn
    refine ⟨k, ?_, rfl⟩
    rw [mem_Icc]
    refine ⟨Nat.pos_of_mul_pos_left h1, ?_⟩
    rw [Nat.le_div_iff_mul_le hd, mul_comm]; exact h2
  · intro k hk
    rw [Nat.mul_div_cancel_left k hd]
    push_cast
    rw [div_mul_div_comm, one_mul]

lemma E_dil (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hT : ∀ (f : ℕ → ℝ) (C : ℝ), (∀ n, |f n| ≤ C) → Tendsto (fun N => A N f) U (𝓝 (E f)))
    (d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) (C : ℝ) (hf : ∀ n, |f n| ≤ C) :
    E (fun n => if d ∣ n then f (n / d) else 0) = (1 / (d : ℝ)) * E f := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf 0)
  have h1 := hT (fun n => if d ∣ n then f (n / d) else 0) C
    (fun n => by split_ifs; exacts [hf _, by simpa using hC])
  have h2 := (hT f C hf).const_mul (1 / (d : ℝ))
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun N : ℕ => (C * (1 + Real.log d)) * (Real.log N)⁻¹) atTop (𝓝 0) := by
    simpa using hlog.inv_tendsto_atTop.const_mul (C * (1 + Real.log d))
  have h3 : Tendsto (fun N => (1 / (d : ℝ)) * A N f - A N (fun n => if d ∣ n then f (n / d) else 0))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hl := log_ge N hN
    have e : (1 / (d : ℝ)) * A N f - A N (fun n => if d ∣ n then f (n / d) else 0) =
        (1 / (d : ℝ)) * (∑ k ∈ Icc 1 N, f k / (k : ℝ) - ∑ k ∈ Icc 1 (N / d), f k / (k : ℝ)) /
          Real.log N := by
      unfold A; rw [dil_sum N d hd f]; ring
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos (a := Real.log N) (by linarith), ← div_eq_mul_inv,
      abs_mul]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have h4 := harm_tail N d hd (by omega) f C hf
    have h5 : |1 / (d : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      exact_mod_cast hd
    calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h5 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h4
  have h4 := tendsto_nhds_unique (h2.sub h1) (h3.mono_left hU)
  linarith

/- ### The complex mean -/

noncomputable def cL (E : (ℕ → ℝ) →ₗ[ℝ] ℝ) : (ℕ → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (E (fun n => (f n).re) : ℂ) + (E (fun n => (f n).im) : ℂ) * Complex.I
  map_add' f g := by
    have h1 : (fun n => ((f + g) n).re) = (fun n => (f n).re) + fun n => (g n).re := by
      funext n; simp
    have h2 : (fun n => ((f + g) n).im) = (fun n => (f n).im) + fun n => (g n).im := by
      funext n; simp
    rw [h1, h2, map_add, map_add]; push_cast; ring
  map_smul' c f := by
    have h1 : (fun n => ((c • f) n).re) = c.re • (fun n => (f n).re) - c.im • fun n => (f n).im := by
      funext n; simp
    have h2 : (fun n => ((c • f) n).im) = c.re • (fun n => (f n).im) + c.im • fun n => (f n).re := by
      funext n; simp
    rw [h1, h2, map_add, map_sub, map_smul, map_smul, map_smul, map_smul]
    apply Complex.ext <;> simp

lemma cL_re (f : ℕ → ℂ) : (cL E f).re = E (fun n => (f n).re) := by simp [cL]
lemma cL_im (f : ℕ → ℂ) : (cL E f).im = E (fun n => (f n).im) := by simp [cL]

lemma cL_smul (c : ℂ) (f : ℕ → ℂ) : cL E (fun n => c * f n) = c * cL E f := (cL E).map_smul c f
lemma cL_add (f g : ℕ → ℂ) : cL E (fun n => f n + g n) = cL E f + cL E g := (cL E).map_add f g
lemma cL_sub (f g : ℕ → ℂ) : cL E (fun n => f n - g n) = cL E f - cL E g := (cL E).map_sub f g
lemma cL_sum {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℂ) :
    cL E (fun n => ∑ i ∈ S, f i n) = ∑ i ∈ S, cL E (f i) := by
  rw [← map_sum]; congr 1; funext n; simp

lemma cL_ofReal (f : ℕ → ℝ) : cL E (fun n => (f n : ℂ)) = (E f : ℂ) := by
  apply Complex.ext
  · rw [cL_re]; simp
  · rw [cL_im]; simp only [Complex.ofReal_im]; exact E.map_zero

lemma cL_norm (hE : IsMean E) (f : ℕ → ℂ) (C : ℝ) (hf : ∀ n, ‖f n‖ ≤ C) :
    ‖cL E f‖ ≤ E (fun n => ‖f n‖) := by
  obtain ⟨u, hu, hu2⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u * cL E f = (‖cL E f‖ : ℂ) := by
    by_cases h : cL E f = 0
    · exact ⟨1, by simp, by simp [h]⟩
    · have h' : (‖cL E f‖ : ℂ) ≠ 0 := by simpa using h
      refine ⟨(starRingEnd ℂ) (cL E f) / ‖cL E f‖, ?_, ?_⟩
      · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self (by simpa using h)]
      · rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast; field_simp
  have h1 : ‖cL E f‖ = E (fun n => (u * f n).re) := by
    rw [← cL_re, cL_smul, hu2, Complex.ofReal_re]
  rw [h1]
  refine hE.le _ _ C ?_ ?_ ?_
  · intro n
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, hu, one_mul]; exact hf n
  · intro n; rw [abs_norm]; exact hf n
  · intro n _
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, hu, one_mul]

lemma cL_shifts (hE : IsMean E) (f : ℕ → ℂ) (C : ℝ) (hf : ∀ n, ‖f n‖ ≤ C) (j : ℕ) :
    cL E (fun n => f (n + j)) = cL E f := by
  apply Complex.ext
  · rw [cL_re, cL_re]
    exact hE.shifts (fun n => (f n).re) C (fun n => (Complex.abs_re_le_norm _).trans (hf n)) j
  · rw [cL_im, cL_im]
    exact hE.shifts (fun n => (f n).im) C (fun n => (Complex.abs_im_le_norm _).trans (hf n)) j

lemma cL_congr (hE : IsMean E) (f g : ℕ → ℂ) (C : ℝ) (hf : ∀ n, ‖f n‖ ≤ C) (hg : ∀ n, ‖g n‖ ≤ C)
    (h : ∀ n, 1 ≤ n → f n = g n) : cL E f = cL E g := by
  rw [← cL_shifts hE f C hf 1, ← cL_shifts hE g C hg 1]
  congr 1; funext n; exact h _ (by omega)

lemma cL_null (hE : IsMean E) (f : ℕ → ℂ) (C : ℝ) (hf : ∀ n, ‖f n‖ ≤ C)
    (h : Tendsto f atTop (𝓝 0)) : cL E f = 0 := by
  have h1 := cL_norm hE f C hf
  rw [hE.null (fun n => ‖f n‖) C (fun n => by rw [abs_norm]; exact hf n) (by simpa using h.norm)] at h1
  simpa using h1

def Dil (E : (ℕ → ℝ) →ₗ[ℝ] ℝ) : Prop := ∀ (d : ℕ) (_ : 0 < d) (f : ℕ → ℝ) (C : ℝ)
    (_ : ∀ n, |f n| ≤ C), E (fun n => if d ∣ n then f (n / d) else 0) = (1 / (d : ℝ)) * E f

/-- dilation invariance -/
lemma cL_dil (hD : Dil E) (d : ℕ) (hd : 0 < d) (f : ℕ → ℂ) (C : ℝ)
    (hf : ∀ n, ‖f n‖ ≤ C) :
    cL E (fun n => if d ∣ n then f n else 0) = (1 / (d : ℂ)) * cL E (fun n => f (d * n)) := by
  have e1 : (fun n => ((if d ∣ n then f n else 0) : ℂ).re) =
      fun n => if d ∣ n then (fun k => (f (d * k)).re) (n / d) else 0 := by
    funext n; split_ifs with h
    · simp only; rw [Nat.mul_div_cancel' h]
    · simp
  have e2 : (fun n => ((if d ∣ n then f n else 0) : ℂ).im) =
      fun n => if d ∣ n then (fun k => (f (d * k)).im) (n / d) else 0 := by
    funext n; split_ifs with h
    · simp only; rw [Nat.mul_div_cancel' h]
    · simp
  have c : (1 / (d : ℂ)) = ((1 / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  apply Complex.ext
  · rw [cL_re, e1, hD d hd (fun k => (f (d * k)).re) C
      (fun n => (Complex.abs_re_le_norm _).trans (hf _)), c, Complex.re_ofReal_mul, cL_re]
  · rw [cL_im, e2, hD d hd (fun k => (f (d * k)).im) C
      (fun n => (Complex.abs_im_le_norm _).trans (hf _)), c, Complex.im_ofReal_mul, cL_im]

/- ### Additive characters -/

noncomputable def ee (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I)

lemma ee_norm (x : ℝ) : ‖ee x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring
lemma ee_zero : ee 0 = 1 := by simp [ee]
lemma ee_one_iff (x : ℝ) : ee x = 1 ↔ ∃ k : ℤ, x = k := by
  unfold ee
  rw [Complex.exp_eq_one_iff]
  refine exists_congr fun k => ?_
  constructor
  · intro h
    have h1 : ((2 * Real.pi * x : ℝ) : ℂ) = ((2 * Real.pi * k : ℝ) : ℂ) := by
      have := mul_right_cancel₀ Complex.I_ne_zero
        (a := ((2 * Real.pi * x : ℝ) : ℂ)) (c := ((2 * Real.pi * k : ℝ) : ℂ))
        (by rw [h]; push_cast; ring)
      exact this
    have h2 : 2 * Real.pi * x = 2 * Real.pi * k := by exact_mod_cast h1
    exact mul_left_cancel₀ (by positivity) h2
  · intro h; rw [h]; push_cast; ring
lemma ee_int (k : ℤ) : ee k = 1 := (ee_one_iff _).2 ⟨k, rfl⟩
lemma ee_nat (k : ℕ) : ee k = 1 := by have := ee_int (k : ℤ); simpa using this
lemma ee_neg_nat (k : ℕ) : ee (-(k : ℝ)) = 1 := by have := ee_int (-(k : ℤ)); simpa using this
lemma ee_pow (x : ℝ) (k : ℕ) : ee (k * x) = ee x ^ k := by
  induction k with
  | zero => simp [ee_zero]
  | succ k ih => rw [pow_succ, ← ih, ← ee_add]; congr 1; push_cast; ring

lemma ee_neg (x : ℝ) : ee (-x) = (starRingEnd ℂ) (ee x) := by
  unfold ee; rw [← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring

lemma orth (N : ℕ) (hN : 0 < N) (n m : ℕ) :
    ∑ x ∈ range N, ee ((x : ℝ) / N * m) * ee (-((x : ℝ) / N * n)) =
      if n % N = m % N then (N : ℂ) else 0 := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have e : ∀ x ∈ range N, ee ((x : ℝ) / N * m) * ee (-((x : ℝ) / N * n)) =
      ee (((m : ℝ) - n) / N) ^ x := by
    intro x _
    rw [← ee_add, ← ee_pow]; congr 1; field_simp; ring
  rw [Finset.sum_congr rfl e]
  have hz : ee (((m : ℝ) - n) / N) = 1 ↔ n % N = m % N := by
    rw [ee_one_iff]
    change _ ↔ n ≡ m [MOD N]
    rw [Nat.modEq_iff_dvd]
    refine exists_congr fun k => ?_
    rw [div_eq_iff hN']
    constructor
    · intro h
      have : (((m : ℤ) - n : ℤ) : ℝ) = ((N * k : ℤ) : ℝ) := by push_cast; rw [h]; ring
      exact_mod_cast this
    · intro h
      have : (((m : ℤ) - n : ℤ) : ℝ) = ((N * k : ℤ) : ℝ) := by rw [h]
      push_cast at this; rw [this]; ring
  split_ifs with h
  · rw [hz.2 h]; simp
  · have h1 : ee (((m : ℝ) - n) / N) ≠ 1 := fun h' => h (hz.1 h')
    have h2 : ee (((m : ℝ) - n) / N) ^ N = 1 := by
      rw [← ee_pow, mul_div_cancel₀ _ hN', ee_one_iff]
      exact ⟨(m : ℤ) - n, by push_cast; rfl⟩
    rw [geom_sum_eq h1, h2, sub_self, zero_div]

/- ### Completely multiplicative unit functions -/

structure Cm (F : ℕ → ℂ) : Prop where
  one : F 1 = 1
  zero : F 0 = 0
  mul : ∀ a b, F (a * b) = F a * F b
  norm : ∀ n, 1 ≤ n → ‖F n‖ = 1

lemma Cm.le {F : ℕ → ℂ} (h : Cm F) (n : ℕ) : ‖F n‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · rw [h.zero]; simp
  · exact (h.norm n h0).le

/-- Fourier coefficient -/
noncomputable def fc (E : (ℕ → ℝ) →ₗ[ℝ] ℝ) (F : ℕ → ℂ) (α : ℝ) : ℂ :=
  cL E (fun n => F n * ee (-(α * n)))

lemma tw_le {F : ℕ → ℂ} (h : Cm F) (α : ℝ) (n : ℕ) : ‖F n * ee (-(α * n))‖ ≤ 1 := by
  rw [norm_mul, ee_norm, mul_one]; exact h.le n

lemma ite_le {f : ℂ} {c : ℝ} (P : Prop) [Decidable P] (h : ‖f‖ ≤ c) : ‖if P then f else 0‖ ≤ c := by
  split_ifs
  · exact h
  · rw [norm_zero]; exact (norm_nonneg _).trans h

lemma fc_mod (F : ℕ → ℂ) (N : ℕ) (hN : 0 < N) (x y : ℕ) (h : x ≡ y [MOD N]) :
    fc E F ((x : ℝ) / N) = fc E F ((y : ℝ) / N) := by
  have key : ∀ x : ℕ, fc E F ((x : ℝ) / N) = fc E F (((x % N : ℕ) : ℝ) / N) := by
    intro x
    unfold fc
    congr 1; funext n
    congr 1
    have hN' : (N : ℝ) ≠ 0 := by positivity
    have e : (x : ℝ) = N * ((x / N : ℕ) : ℝ) + ((x % N : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod x N).symm
    have e2 : -((x : ℝ) / N * n) = -((((x % N : ℕ) : ℝ) / N) * n) + -(((x / N * n : ℕ)) : ℝ) := by
      rw [e]; push_cast; field_simp; ring
    rw [e2, ee_add, ee_neg_nat, mul_one]
  rw [key x, key y, h]

lemma E_dvd (hD : Dil E) (hE : IsMean E) (d : ℕ) (hd : 0 < d) :
    E (fun n => if d ∣ n then (1 : ℝ) else 0) = 1 / (d : ℝ) := by
  have := hD d hd (fun _ => 1) 1 (by simp)
  rw [hE.one, mul_one] at this
  exact this

def good (W T n : ℕ) : Prop := Nat.gcd n (W ^ (T + 1)) ∣ W ^ T

instance (W T n : ℕ) : Decidable (good W T n) := by unfold good; infer_instance

lemma bad_dvd (W T n : ℕ) (hW : 0 < W) (h : ¬ good W T n) :
    ∃ p ∈ W.primeFactors, p ^ (T + 1) ∣ n := by
  unfold good at h
  have hd0 : Nat.gcd n (W ^ (T + 1)) ≠ 0 := (Nat.gcd_pos_of_pos_right _ (by positivity)).ne'
  have hW0 : W ^ T ≠ 0 := by positivity
  rw [← Nat.factorization_le_iff_dvd hd0 hW0, Finsupp.le_def] at h
  push Not at h
  obtain ⟨p, hp⟩ := h
  have h1 : (Nat.gcd n (W ^ (T + 1))).factorization p ≤ (W ^ (T + 1)).factorization p :=
    (Nat.factorization_le_iff_dvd hd0 (by positivity)).2 (Nat.gcd_dvd_right _ _) p
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hp h1
  have h2 : W.factorization p ≠ 0 := by
    intro h0; rw [h0] at hp h1; omega
  have h3 : p ∈ W.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h2
  refine ⟨p, h3, dvd_trans ?_ (Nat.gcd_dvd_left n (W ^ (T + 1)))⟩
  rw [(Nat.prime_of_mem_primeFactors h3).pow_dvd_iff_le_factorization hd0]
  have : T * 1 ≤ T * W.factorization p := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 h2)
  omega

lemma bad_E (hE : IsMean E) (hD : Dil E) (W : ℕ) (hW : 0 < W) (δ : ℝ) (hδ : 0 < δ) :
    ∃ T₀, ∀ T, T₀ ≤ T → E (fun n => if good W T n then (0 : ℝ) else 1) ≤ δ := by
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt ((W : ℝ) / δ)
  refine ⟨T₀, fun T hT => ?_⟩
  have h1 : E (fun n => if good W T n then (0 : ℝ) else 1) ≤
      E (fun n => ∑ p ∈ W.primeFactors, if p ^ (T + 1) ∣ n then (1 : ℝ) else 0) := by
    refine hE.mono _ _ (∑ p ∈ W.primeFactors, 1) ?_ ?_ ?_
    · intro n
      have hnn : ∀ p ∈ W.primeFactors, (0 : ℝ) ≤ if p ^ (T + 1) ∣ n then (1 : ℝ) else 0 := by
        intro p _; split_ifs <;> norm_num
      split_ifs with h
      · exact Finset.sum_nonneg hnn
      · obtain ⟨p, hp, hp2⟩ := bad_dvd W T n hW h
        have := Finset.single_le_sum hnn hp
        rwa [if_pos hp2] at this
    · intro n; split_ifs <;> norm_num
    · intro n
      refine Finset.sum_le_sum fun p _ => ?_
      split_ifs <;> norm_num
  refine h1.trans ?_
  rw [E_sum]
  have h2 : ∀ p ∈ W.primeFactors, E (fun n => if p ^ (T + 1) ∣ n then (1 : ℝ) else 0) ≤
      1 / (2 : ℝ) ^ (T + 1) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [E_dvd hD hE _ (pow_pos hpp.pos _)]
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hpp.two_le) _
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ (by positivity)]
  have h3 : (W.primeFactors.card : ℝ) ≤ W := by
    have : W.primeFactors ⊆ Icc 1 W := fun p hp => mem_Icc.2
      ⟨(Nat.prime_of_mem_primeFactors hp).pos, Nat.le_of_mem_primeFactors hp⟩
    have := Finset.card_le_card this
    rw [Nat.card_Icc] at this
    exact_mod_cast (by omega : W.primeFactors.card ≤ W)
  have h4 : ((T + 1 : ℕ) : ℝ) ≤ 2 ^ (T + 1) := by exact_mod_cast (Nat.lt_two_pow_self).le
  have h5 : (T₀ : ℝ) ≤ ((T + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : T₀ ≤ T + 1)
  rw [div_lt_iff₀ hδ] at hT₀
  nlinarith

noncomputable def tr (F : ℕ → ℂ) (W T n : ℕ) : ℂ := if good W T n then F n else 0

lemma chi_mod {χ : ℕ → ℂ} {q : ℕ} (hχ : ∀ n, χ (n + q) = χ n) (n m : ℕ) (h : n ≡ m [MOD q]) :
    χ n = χ m := by
  have key : ∀ k n, χ (n + q * k) = χ n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => intro n; rw [mul_add, mul_one, ← add_assoc, hχ, ih]
  have k2 : ∀ n, χ n = χ (n % q) := by
    intro n
    conv_lhs => rw [← Nat.mod_add_div n q]
    exact key _ _
  rw [k2 n, k2 m, h]

section
variable {F χ : ℕ → ℂ} {q W : ℕ}

lemma tr_per (hF : Cm F) (hχ : ∀ n, χ (n + q) = χ n) (hqW : q ∣ W) (hW : 0 < W)
    (hFχ : ∀ n, 1 ≤ n → Nat.Coprime n W → F n = χ n) (T n : ℕ) (hn : 1 ≤ n) :
    tr F W T (n + W ^ (T + 1)) = tr F W T n := by
  set N := W ^ (T + 1) with hN
  have hN0 : 0 < N := by positivity
  have hg : Nat.gcd (n + N) N = Nat.gcd n N := by simp
  have hgd : good W T (n + N) ↔ good W T n := by unfold good; rw [← hN, hg]
  unfold tr
  by_cases h : good W T n
  · rw [if_pos (hgd.2 h), if_pos h]
    have hdpos : 0 < Nat.gcd n N := Nat.gcd_pos_of_pos_left _ hn
    set d := Nat.gcd n N with hd
    have hdT : d ∣ W ^ T := h
    obtain ⟨b, hb⟩ : d ∣ n := Nat.gcd_dvd_left _ _
    obtain ⟨c, hc⟩ := hdT
    have hNc : N = d * (c * W) := by rw [hN, pow_succ, hc]; ring
    have hcop : Nat.Coprime b (c * W) := by
      have := Nat.coprime_div_gcd_div_gcd (m := n) (n := N) hdpos
      rwa [← hd, Nat.div_eq_of_eq_mul_right hdpos hb, Nat.div_eq_of_eq_mul_right hdpos hNc] at this
    have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.2 fun h0 => by rw [h0, mul_zero] at hb; omega
    have hbW : Nat.Coprime b W := hcop.coprime_mul_left_right
    have hbW2 : Nat.Coprime (b + c * W) W := by
      rw [Nat.coprime_add_mul_right_left]; exact hbW
    have e1 : n + N = d * (b + c * W) := by rw [mul_add, ← hb, ← hNc]
    rw [e1, hb, hF.mul, hF.mul, hFχ b hb1 hbW, hFχ _ (by omega) hbW2]
    congr 1
    apply chi_mod hχ
    obtain ⟨w, rfl⟩ := hqW
    change (b + c * (q * w)) % q = b % q
    rw [show c * (q * w) = q * (c * w) by ring, Nat.add_mul_mod_self_left]
  · rw [if_neg (fun h' => h (hgd.1 h')), if_neg h]

lemma tr_per' (hF : Cm F) (hχ : ∀ n, χ (n + q) = χ n) (hqW : q ∣ W) (hW : 0 < W)
    (hFχ : ∀ n, 1 ≤ n → Nat.Coprime n W → F n = χ n) (T n : ℕ) (hn : 1 ≤ n) (j : ℕ) :
    tr F W T (n + W ^ (T + 1) * j) = tr F W T n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [mul_add, mul_one, ← add_assoc, tr_per hF hχ hqW hW hFχ T _ (by omega), ih]

lemma tr_le (hF : Cm F) (W T n : ℕ) : ‖tr F W T n‖ ≤ 1 := ite_le _ (hF.le n)

lemma tr_err (hE : IsMean E) (hF : Cm F) (T : ℕ) (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖cL E (fun n => F n * f n) - cL E (fun n => tr F W T n * f n)‖ ≤
      E (fun n => if good W T n then (0 : ℝ) else 1) := by
  rw [← cL_sub]
  have hb : ∀ n, ‖F n * f n - tr F W T n * f n‖ ≤ if good W T n then (0 : ℝ) else 1 := by
    intro n
    unfold tr
    split_ifs with h
    · simp
    · rw [zero_mul, sub_zero, norm_mul]
      exact mul_le_one₀ (hF.le n) (norm_nonneg _) (hf n)
  refine (cL_norm hE _ 1 fun n => (hb n).trans (by split_ifs <;> norm_num)).trans ?_
  exact hE.mono _ _ 1 hb (fun n => norm_nonneg _) fun n => by split_ifs <;> norm_num

lemma count_one (N b n : ℕ) (hb : 0 < b) (h : Nat.Coprime N b) :
    ∑ j ∈ range b, (if b ∣ n + N * j then (1 : ℂ) else 0) = 1 := by
  have : NeZero b := ⟨hb.ne'⟩
  set u := ZMod.unitOfCoprime N h
  set j₀ := ((-(n : ZMod b)) * ((u⁻¹ : (ZMod b)ˣ) : ZMod b)).val with hj₀
  have hu : ((u : (ZMod b)ˣ) : ZMod b) = (N : ZMod b) := ZMod.coe_unitOfCoprime N h
  have hiff : ∀ j ∈ range b, (b ∣ n + N * j ↔ j = j₀) := by
    intro j hj
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro h0
      have h1 : (j : ZMod b) = (-(n : ZMod b)) * ((u⁻¹ : (ZMod b)ˣ) : ZMod b) := by
        have : (N : ZMod b) * j = -n := by linear_combination h0
        rw [← this, ← hu, mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
      rw [hj₀, ← h1, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.1 hj)]
    · intro h0
      rw [h0, hj₀, ZMod.natCast_zmod_val, ← hu]
      have := Units.mul_inv u
      linear_combination (-(n : ZMod b)) * this
  have hmem : j₀ ∈ range b := mem_range.2 (ZMod.val_lt _)
  rw [Finset.sum_eq_single j₀]
  · rw [if_pos ((hiff j₀ hmem).2 rfl)]
  · intro j hj hne; rw [if_neg (fun h => hne ((hiff j hj).1 h))]
  · intro h; exact absurd hmem h

/-- sieving by b coprime to the modulus costs exactly a factor b -/
lemma sieve (hE : IsMean E) (hD : Dil E) (hF : Cm F) (hχ : ∀ n, χ (n + q) = χ n) (hqW : q ∣ W)
    (hW : 0 < W) (hFχ : ∀ n, 1 ≤ n → Nat.Coprime n W → F n = χ n) (b : ℕ) (hb : 0 < b)
    (hbW : Nat.Coprime b W) (x s : ℕ) :
    (b : ℂ) * cL E (fun n => if b ∣ n then F n * ee (-((x : ℝ) / W ^ s * n)) else 0) =
      fc E F ((x : ℝ) / W ^ s) := by
  set α : ℝ := (x : ℝ) / W ^ s with hα
  have key : ∀ δ : ℝ, 0 < δ →
      ‖(b : ℂ) * cL E (fun n => if b ∣ n then F n * ee (-(α * n)) else 0) - fc E F α‖ ≤
        (b + 1) * δ := by
    intro δ hδ
    obtain ⟨T₀, hT₀⟩ := bad_E hE hD W hW δ hδ
    set T := T₀ + s
    have hT := hT₀ T (by omega)
    set N := W ^ (T + 1)
    have hcop : Nat.Coprime N b := (Nat.Coprime.pow_right _ hbW).symm
    set Φ : ℕ → ℂ := fun n => tr F W T n * ee (-(α * n)) with hΦ
    have hΦle : ∀ n, ‖Φ n‖ ≤ 1 := fun n => by
      rw [hΦ]; simp only; rw [norm_mul, ee_norm, mul_one]; exact tr_le hF W T n
    have hΦper : ∀ n j, 1 ≤ n → Φ (n + N * j) = Φ n := by
      intro n j hn
      rw [hΦ]; simp only
      rw [tr_per' hF hχ hqW hW hFχ T n hn j]
      congr 1
      have hNs : N = W ^ s * W ^ (T₀ + 1) := by
        show W ^ (T₀ + s + 1) = _
        rw [← pow_add]; congr 1; omega
      have e : -(α * ((n + N * j : ℕ) : ℝ)) = -(α * n) + -((x * W ^ (T₀ + 1) * j : ℕ) : ℝ) := by
        rw [hα, hNs]
        have : (W : ℝ) ^ s ≠ 0 := by positivity
        push_cast; field_simp; ring
      rw [e, ee_add, ee_neg_nat, mul_one]
    have e1 : (b : ℂ) * cL E (fun n => if b ∣ n then Φ n else 0) = cL E Φ := by
      have h1 : ∀ j ∈ range b, cL E (fun n => if b ∣ n + N * j then Φ (n + N * j) else 0) =
          cL E (fun n => if b ∣ n then Φ n else 0) := fun j _ =>
        cL_shifts hE (fun n => if b ∣ n then Φ n else 0) 1 (fun n => ite_le _ (hΦle n)) (N * j)
      have h2 := Finset.sum_congr rfl h1
      rw [Finset.sum_const, card_range, nsmul_eq_mul, ← cL_sum] at h2
      rw [← h2]
      refine cL_congr hE _ _ b ?_ ?_ ?_
      · intro n
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ j ∈ range b, (1 : ℝ) := Finset.sum_le_sum fun j _ => ite_le _ (hΦle _)
          _ = b := by simp
      · intro n
        exact (hΦle n).trans (by exact_mod_cast hb)
      · intro n hn
        have : ∀ j ∈ range b, (if b ∣ n + N * j then Φ (n + N * j) else 0) =
            Φ n * (if b ∣ n + N * j then (1 : ℂ) else 0) := by
          intro j _; rw [hΦper n j hn]; split_ifs <;> simp
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum, count_one N b n hb hcop, mul_one]
    have e2 := tr_err (W := W) hE hF T (fun n => ee (-(α * n))) (fun n => (ee_norm _).le)
    have e3 := tr_err (W := W) hE hF T (fun n => if b ∣ n then ee (-(α * n)) else 0)
      (fun n => ite_le _ (ee_norm _).le)
    simp only [mul_ite, mul_zero] at e3
    have e4 : (b : ℂ) * cL E (fun n => if b ∣ n then F n * ee (-(α * n)) else 0) - fc E F α =
        b * (cL E (fun n => if b ∣ n then F n * ee (-(α * n)) else 0) -
          cL E (fun n => if b ∣ n then Φ n else 0)) - (fc E F α - cL E Φ) := by
      linear_combination e1
    rw [e4]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_natCast]
    have h5 := e2.trans hT
    have h6 := e3.trans hT
    have h7 := mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg (α := ℝ) b)
    unfold fc
    linarith
  rw [← sub_eq_zero, ← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  have hb1 : (0 : ℝ) < b + 1 := by positivity
  have := key (ε / (b + 1)) (by positivity)
  rw [mul_div_cancel₀ _ hb1.ne'] at this
  linarith

/-- multiplying the frequency by a unit -/
lemma fc_unit (hE : IsMean E) (hD : Dil E) (hF : Cm F) (hχ : ∀ n, χ (n + q) = χ n) (hqW : q ∣ W)
    (hW : 0 < W) (hFχ : ∀ n, 1 ≤ n → Nat.Coprime n W → F n = χ n) (b : ℕ) (hb : 0 < b)
    (hbW : Nat.Coprime b W) (r s : ℕ) (hr : r ∣ W ^ s) :
    F b * fc E F ((b : ℝ) / r) = fc E F (1 / r) := by
  obtain ⟨x, hx⟩ := hr
  have hWs : 0 < W ^ s := by positivity
  have hr0 : 0 < r := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hx; omega)
  have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hx; omega)
  have hx' : (W : ℝ) ^ s = r * x := by exact_mod_cast hx
  have hrr : (r : ℝ) ≠ 0 := by positivity
  have hxx : (x : ℝ) ≠ 0 := by positivity
  have e0 : (x : ℝ) / W ^ s = 1 / r := by rw [hx']; field_simp
  have h := sieve hE hD hF hχ hqW hW hFχ b hb hbW x s
  rw [e0] at h
  rw [cL_dil hD b hb (fun n => F n * ee (-((1 : ℝ) / r * n))) 1 (tw_le hF _)] at h
  have e1 : (fun n : ℕ => F (b * n) * ee (-((1 : ℝ) / r * ((b * n : ℕ) : ℝ)))) =
      fun n => F b * (F n * ee (-((b : ℝ) / r * n))) := by
    funext n
    rw [hF.mul, mul_assoc]; congr 3; push_cast; ring
  rw [e1, cL_smul] at h
  have hbb : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [← h]; unfold fc; field_simp

lemma lift (m W x : ℕ) (hm : 0 < m) (hW : 0 < W) (h : Nat.Coprime x m) :
    ∃ b, 0 < b ∧ b ≡ x [MOD m] ∧ Nat.Coprime b W := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (m * W) := ⟨(Nat.mul_pos hm hW).ne'⟩
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective (dvd_mul_right m W) (ZMod.unitOfCoprime x h)
  have hc : Nat.Coprime (v : ZMod (m * W)).val (m * W) := ZMod.val_coe_unit_coprime v
  refine ⟨(v : ZMod (m * W)).val + m * W, by have := Nat.mul_pos hm hW; omega, ?_, ?_⟩
  · rw [← ZMod.natCast_eq_natCast_iff]
    have h1 := congrArg (fun u : (ZMod m)ˣ => (u : ZMod m)) hv
    simp only [ZMod.coe_unitOfCoprime] at h1
    rw [← h1, ZMod.unitsMap_val]
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.cast_eq_val]
  · rw [Nat.coprime_add_mul_right_left]
    exact hc.coprime_mul_left_right

lemma fc_norm_eq (hE : IsMean E) (hD : Dil E) (hF : Cm F) (hχ : ∀ n, χ (n + q) = χ n) (hqW : q ∣ W)
    (hW : 0 < W) (hFχ : ∀ n, 1 ≤ n → Nat.Coprime n W → F n = χ n) (r s : ℕ) (hr : r ∣ W ^ s) (x : ℕ)
    (hx : Nat.Coprime x r) : ‖fc E F ((x : ℝ) / r)‖ = ‖fc E F (1 / r)‖ := by
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hr (by positivity)
  obtain ⟨b, hb, hbx, hbW⟩ := lift r W x hr0 hW hx
  rw [← fc_mod F r hr0 b x hbx, ← fc_unit hE hD hF hχ hqW hW hFχ b hb hbW r s hr, norm_mul,
    hF.norm b hb, one_mul]

lemma fc_split (hD : Dil E) (hF : Cm F) (d : ℕ) (hd : 0 < d) (α : ℝ) :
    F d * fc E F (d * α) = ∑ j ∈ range d, fc E F (α + j / d) := by
  have h := cL_dil hD d hd (fun n => F n * ee (-(α * n))) 1 (tw_le hF _)
  have e1 : (fun n : ℕ => F (d * n) * ee (-(α * ((d * n : ℕ) : ℝ)))) =
      fun n => F d * (F n * ee (-((d : ℝ) * α * n))) := by
    funext n
    rw [hF.mul, mul_assoc]; congr 3; push_cast; ring
  rw [e1, cL_smul] at h
  have hdd : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : F d * fc E F (d * α) =
      d * cL E (fun n => if d ∣ n then F n * ee (-(α * n)) else 0) := by
    rw [h]; unfold fc; field_simp
  rw [h2, ← cL_smul]
  unfold fc
  rw [← cL_sum]
  congr 1; funext n
  have ho := orth d hd n 0
  have e : ∀ j ∈ range d, F n * ee (-((α + (j : ℝ) / d) * n)) =
      (F n * ee (-(α * n))) * (ee ((j : ℝ) / d * ((0 : ℕ) : ℝ)) * ee (-((j : ℝ) / d * n))) := by
    intro j _
    rw [Nat.cast_zero, mul_zero, ee_zero, one_mul, mul_assoc, ← ee_add]; congr 2; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ho]
  simp only [Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero]
  split_ifs <;> ring

lemma fc_step (hE : IsMean E) (hD : Dil E) (hF : Cm F) (hχ : ∀ n, χ (n + q) = χ n) (hqW : q ∣ W)
    (hW : 0 < W) (hFχ : ∀ n, 1 ≤ n → Nat.Coprime n W → F n = χ n) (r s : ℕ) (hr : r ∣ W ^ s) (i : ℕ) :
    ‖fc E F (1 / (r : ℝ) ^ (i + 1))‖ ≤ r * ‖fc E F (1 / (r : ℝ) ^ (i + 2))‖ := by
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hr (by positivity)
  have hrr : (r : ℝ) ≠ 0 := by positivity
  have h := fc_split hD hF r hr0 (1 / (r : ℝ) ^ (i + 2))
  have e : (r : ℝ) * (1 / (r : ℝ) ^ (i + 2)) = 1 / (r : ℝ) ^ (i + 1) := by
    rw [pow_succ (r : ℝ) (i + 1)]; field_simp
  rw [e] at h
  have h1 : ‖fc E F (1 / (r : ℝ) ^ (i + 1))‖ = ‖F r * fc E F (1 / (r : ℝ) ^ (i + 1))‖ := by
    rw [norm_mul, hF.norm r hr0, one_mul]
  rw [h1, h]
  refine (norm_sum_le _ _).trans ?_
  have h2 : ∀ j ∈ range r, ‖fc E F (1 / (r : ℝ) ^ (i + 2) + (j : ℝ) / r)‖ =
      ‖fc E F (1 / (r : ℝ) ^ (i + 2))‖ := by
    intro j _
    have e2 : 1 / (r : ℝ) ^ (i + 2) + (j : ℝ) / r =
        ((1 + r * (j * r ^ i) : ℕ) : ℝ) / ((r ^ (i + 2) : ℕ) : ℝ) := by
      push_cast; rw [pow_add]; field_simp
    have hc : Nat.Coprime (1 + r * (j * r ^ i)) (r ^ (i + 2)) := by
      apply Nat.Coprime.pow_right
      simp
    have h3 := fc_norm_eq hE hD hF hχ hqW hW hFχ (r ^ (i + 2)) (s * (i + 2))
      (by rw [pow_mul]; exact pow_dvd_pow_of_dvd hr _) _ hc
    rw [e2, h3]; push_cast; rfl
  rw [Finset.sum_congr rfl h2, Finset.sum_const, card_range, nsmul_eq_mul]

lemma fc_geom (hE : IsMean E) (hD : Dil E) (hF : Cm F) (hχ : ∀ n, χ (n + q) = χ n) (hqW : q ∣ W)
    (hW : 0 < W) (hFχ : ∀ n, 1 ≤ n → Nat.Coprime n W → F n = χ n) (r s : ℕ) (hr : r ∣ W ^ s) (i : ℕ) :
    ‖fc E F (1 / r)‖ ≤ (r : ℝ) ^ i * ‖fc E F (1 / (r : ℝ) ^ (i + 1))‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := fc_step hE hD hF hχ hqW hW hFχ r s hr i
    have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ i)
    calc _ ≤ _ := ih
      _ ≤ _ := h2
      _ = _ := by rw [pow_succ]; ring

/-- some frequency survives -/
lemma exists_freq (hE : IsMean E) (hD : Dil E) (hF : Cm F) (hχ : ∀ n, χ (n + q) = χ n) (hqW : q ∣ W)
    (hW : 0 < W) (hFχ : ∀ n, 1 ≤ n → Nat.Coprime n W → F n = χ n) :
    ∃ r s, 0 < r ∧ r ∣ W ^ s ∧ fc E F (1 / r) ≠ 0 := by
  obtain ⟨T, hT⟩ := bad_E hE hD W hW (1 / 2) (by norm_num)
  have hT := hT T le_rfl
  set N := W ^ (T + 1) with hNdef
  have hN : 0 < N := by positivity
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨x, hx⟩ : ∃ x : ℕ, fc E F ((x : ℝ) / N) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ m : ℕ, cL E (fun n => if n % N = m % N then F n else 0) = 0 := by
      intro m
      have e : (fun n => (N : ℂ) * (if n % N = m % N then F n else 0)) =
          fun n => ∑ x ∈ range N, ee ((x : ℝ) / N * m) * (F n * ee (-((x : ℝ) / N * n))) := by
        funext n
        have := orth N hN n m
        have e2 : ∀ x ∈ range N, ee ((x : ℝ) / N * m) * (F n * ee (-((x : ℝ) / N * n))) =
            F n * (ee ((x : ℝ) / N * m) * ee (-((x : ℝ) / N * n))) := fun x _ => by ring
        rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, this]
        split_ifs <;> ring
      have h2 := congrArg (cL E) e
      rw [cL_smul, cL_sum] at h2
      have h3 : ∑ x ∈ range N, cL E (fun n => ee ((x : ℝ) / N * m) * (F n * ee (-((x : ℝ) / N * n)))) =
          0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [cL_smul]
        have := hcon x
        unfold fc at this
        rw [this, mul_zero]
      rw [h3] at h2
      exact (mul_eq_zero.1 h2).resolve_left hNc
    have h2 : cL E (fun n => ∑ m ∈ range N, (starRingEnd ℂ) (tr F W T (m + N)) *
        (if n % N = m % N then F n else 0)) = 0 := by
      rw [cL_sum]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [cL_smul, h1, mul_zero]
    have h3 : cL E (fun n => ∑ m ∈ range N, (starRingEnd ℂ) (tr F W T (m + N)) *
        (if n % N = m % N then F n else 0)) =
        cL E (fun n => ((1 - (if good W T n then (0 : ℝ) else 1) : ℝ) : ℂ)) := by
      refine cL_congr hE _ _ N ?_ ?_ ?_
      · intro n
        refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ m ∈ range N, (1 : ℝ) := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [norm_mul, RCLike.norm_conj]
              exact mul_le_one₀ (tr_le hF _ _ _) (norm_nonneg _) (ite_le _ (hF.le n))
          _ = N := by simp
      · intro n
        rw [Complex.norm_real, Real.norm_eq_abs]
        have : (1 : ℝ) ≤ N := by exact_mod_cast hN
        split_ifs <;> simp <;> linarith
      · intro n hn
        have hmem : n % N ∈ range N := mem_range.2 (Nat.mod_lt _ hN)
        rw [Finset.sum_eq_single_of_mem _ hmem]
        · rw [Nat.mod_mod, if_pos rfl]
          have e : tr F W T (n % N + N) = tr F W T n := by
            have h4 := tr_per' hF hχ hqW hW hFχ T (n % N + N) (by omega) (n / N)
            rw [← tr_per hF hχ hqW hW hFχ T n hn, ← h4]
            congr 1
            have := Nat.mod_add_div n N
            rw [← hNdef]; omega
          rw [e]
          unfold tr
          split_ifs with hg
          · rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hF.norm n hn]; simp
          · simp
        · intro m hm hne
          rw [if_neg, mul_zero]
          rw [Nat.mod_eq_of_lt (mem_range.1 hm)]
          exact fun h => hne h.symm
    rw [h2, cL_ofReal] at h3
    have h4 : E (fun n => 1 - (if good W T n then (0 : ℝ) else 1)) =
        1 - E (fun n => if good W T n then (0 : ℝ) else 1) := by
      have := E.map_sub (fun _ => (1 : ℝ)) (fun n => if good W T n then (0 : ℝ) else 1)
      rw [hE.one] at this
      exact this
    have h5 : E (fun n => 1 - (if good W T n then (0 : ℝ) else 1)) = 0 := by exact_mod_cast h3.symm
    linarith
  have hgpos : 0 < Nat.gcd x N := Nat.gcd_pos_of_pos_right _ hN
  refine ⟨N / Nat.gcd x N, T + 1, Nat.div_pos (Nat.gcd_le_right _ hN) hgpos,
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _), ?_⟩
  have hcop := Nat.coprime_div_gcd_div_gcd hgpos
  have h := fc_norm_eq hE hD hF hχ hqW hW hFχ (N / Nat.gcd x N) (T + 1)
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)) _ hcop
  have e : ((x / Nat.gcd x N : ℕ) : ℝ) / ((N / Nat.gcd x N : ℕ) : ℝ) = (x : ℝ) / N := by
    have hg' : ((Nat.gcd x N : ℕ) : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_div (Nat.gcd_dvd_left _ _) hg', Nat.cast_div (Nat.gcd_dvd_right _ _) hg']
    field_simp
  rw [e] at h
  intro h0
  rw [h0, norm_zero, norm_eq_zero] at h
  exact hx h

/-- changing the value at one prime -/
lemma fc_prime {F' : ℕ → ℂ} (hE : IsMean E) (hD : Dil E) (hF : Cm F) (hF' : Cm F')
    (hχ : ∀ n, χ (n + q) = χ n) (hqW : q ∣ W) (hW : 0 < W)
    (hFχ : ∀ n, 1 ≤ n → Nat.Coprime n W → F n = χ n) (hFχ' : ∀ n, 1 ≤ n → Nat.Coprime n W → F' n = χ n)
    (p : ℕ) (hp : p.Prime) (hpq : ¬ p ∣ q) (hχp : ‖χ p‖ = 1)
    (hFF : ∀ n, ¬ p ∣ n → F n = F' n) (hFp : F' p = χ p) (r s : ℕ) (hr : r ∣ q ^ s) :
    ‖fc E F' (1 / r)‖ ^ 2 ≤
      Real.exp (8 * ((1 - (F p * star (χ p)).re) / p)) * ‖fc E F (1 / r)‖ ^ 2 := by
  have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hqW hW
  have hr0 : 0 < r := Nat.pos_of_dvd_of_pos hr (by positivity)
  have hrW : r ∣ W ^ s := hr.trans (pow_dvd_pow_of_dvd hqW s)
  have hcpq : Nat.Coprime p q := (Nat.Prime.coprime_iff_not_dvd hp).2 hpq
  have hcpr : Nat.Coprime p r := Nat.Coprime.coprime_dvd_right hr (Nat.Coprime.pow_right s hcpq)
  obtain ⟨b, hb, hbp, hbW⟩ := lift (q * r) W p (Nat.mul_pos hq0 hr0) hW (Nat.Coprime.mul_right hcpq hcpr)
  have hbq : b ≡ p [MOD q] := hbp.of_mul_right r
  have hbr : b ≡ p [MOD r] := hbp.of_mul_left q
  have u : ∀ {G : ℕ → ℂ}, Cm G → (∀ n, 1 ≤ n → Nat.Coprime n W → G n = χ n) →
      χ p * fc E G ((p : ℝ) / r) = fc E G (1 / r) := by
    intro G hG hGχ
    rw [← fc_unit hE hD hG hχ hqW hW hGχ b hb hbW r s hrW, fc_mod G r hr0 b p hbr, hGχ b hb hbW,
      chi_mod hχ b p hbq]
  have hpp : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have dec : ∀ {G : ℕ → ℂ}, Cm G → fc E G (1 / r) =
      (1 / (p : ℂ)) * (G p * fc E G ((p : ℝ) / r)) +
        cL E (fun n => if p ∣ n then 0 else G n * ee (-(1 / (r : ℝ) * n))) := by
    intro G hG
    have h := cL_dil hD p hp.pos (fun n => G n * ee (-(1 / (r : ℝ) * n))) 1 (tw_le hG _)
    have e1 : (fun n : ℕ => G (p * n) * ee (-(1 / (r : ℝ) * ((p * n : ℕ) : ℝ)))) =
        fun n => G p * (G n * ee (-((p : ℝ) / r * n))) := by
      funext n
      rw [hG.mul, mul_assoc]; congr 3; push_cast; ring
    rw [e1, cL_smul] at h
    unfold fc
    rw [← h, ← cL_add]
    congr 1; funext n; split_ifs <;> ring
  have d1 := dec hF
  have d2 := dec hF'
  have e : (fun n => if p ∣ n then 0 else F n * ee (-(1 / (r : ℝ) * n))) =
      fun n => if p ∣ n then 0 else F' n * ee (-(1 / (r : ℝ) * n)) := by
    funext n; split_ifs with h
    · rfl
    · rw [hFF n h]
  rw [e] at d1
  rw [hFp, u hF' hFχ'] at d2
  set R := cL E (fun n => if p ∣ n then 0 else F' n * ee (-(1 / (r : ℝ) * n)))
  have hcc : star (χ p) * χ p = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hχp]; simp
  have u1 := u hF hFχ
  have u2 : fc E F ((p : ℝ) / r) = star (χ p) * fc E F (1 / r) := by
    rw [← u1, ← mul_assoc, hcc, one_mul]
  rw [u2] at d1
  set h := F p * star (χ p) with hh
  set a := fc E F (1 / r)
  set a' := fc E F' (1 / r)
  have main : a * (1 - h / p) = a' * (1 - 1 / p) := by
    rw [hh]; linear_combination d1 - d2
  have hn : ‖h‖ = 1 := by rw [hh, norm_mul, hF.norm p hp.pos, norm_star, hχp, one_mul]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hnorm : ‖1 - h / p‖ ^ 2 = (1 - 1 / (p : ℝ)) ^ 2 + 2 * ((1 - h.re) / p) := by
    have h1 : h.re ^ 2 + h.im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq h
      rw [hn, Complex.normSq_apply] at this; linarith
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.div_natCast_re, Complex.div_natCast_im, Complex.one_re, Complex.one_im]
    field_simp
    linear_combination h1
  have hm := congrArg (fun z : ℂ => ‖z‖ ^ 2) main
  simp only [norm_mul, mul_pow] at hm
  rw [hnorm] at hm
  have hn1 : ‖(1 : ℂ) - 1 / p‖ ^ 2 = (1 - 1 / (p : ℝ)) ^ 2 := by
    have : (1 : ℂ) - 1 / p = ((1 - 1 / (p : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hn1] at hm
  set δ := (1 - h.re) / (p : ℝ) with hδ
  have hδ0 : 0 ≤ δ := by
    apply div_nonneg _ hp0.le
    have := Complex.re_le_norm h
    linarith
  set c := (1 - 1 / (p : ℝ)) ^ 2
  have hc : 1 / 4 ≤ c := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    nlinarith
  have hex : 1 + 8 * δ ≤ Real.exp (8 * δ) := by linarith [Real.add_one_le_exp (8 * δ)]
  have ha : 0 ≤ ‖a‖ ^ 2 := by positivity
  have h1 : c * ‖a'‖ ^ 2 ≤ c * ((1 + 8 * δ) * ‖a‖ ^ 2) := by
    rw [mul_comm c, ← hm]
    have : 0 ≤ (c - 1 / 4) * (δ * ‖a‖ ^ 2) := mul_nonneg (by linarith) (by positivity)
    nlinarith
  have h2 := le_of_mul_le_mul_left h1 (by linarith)
  exact h2.trans (mul_le_mul_of_nonneg_right hex ha)

end

/- ### Mertens upper bound (credit @ivillar, proofs/BalancedPrimes.balanced_primes.R1.H2.lean) -/

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/- ### Turan-Kubilius with logarithmic weights -/

noncomputable def Sd (N d : ℕ) : ℝ := ∑ n ∈ Icc 1 N, if d ∣ n then 1 / (n : ℝ) else 0

lemma Sd_eq (N d : ℕ) (hd : 0 < d) : (d : ℝ) * Sd N d = ∑ k ∈ Icc 1 (N / d), 1 / (k : ℝ) := by
  unfold Sd
  rw [← Finset.sum_filter, Finset.mul_sum]
  symm
  have hd' : (d : ℝ) ≠ 0 := by positivity
  refine Finset.sum_bij (fun k _ => d * k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_Icc] at hk
    rw [mem_filter, mem_Icc]
    refine ⟨⟨Nat.mul_pos hd hk.1, ?_⟩, dvd_mul_right _ _⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).1 hk.2
  · intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_left hd h
  · intro n hn
    rw [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, k, rfl⟩ := hn
    refine ⟨k, ?_, rfl⟩
    rw [mem_Icc]
    refine ⟨Nat.pos_of_mul_pos_left h1, ?_⟩
    rw [Nat.le_div_iff_mul_le hd, mul_comm]; exact h2
  · intro k hk
    push_cast
    have : (k : ℝ) ≠ 0 := by rw [mem_Icc] at hk; have := hk.1; positivity
    field_simp

lemma harm_eq' (N : ℕ) : ((harmonic N : ℚ) : ℝ) = ∑ n ∈ Icc 1 N, 1 / (n : ℝ) := by
  rw [harmonic_eq_sum_Icc]; push_cast; simp

lemma Sd_le (N d : ℕ) (hd : 0 < d) (hN : 0 < N) :
    (d : ℝ) * Sd N d ≤ max (Real.log N - Real.log d) 0 + 1 := by
  rw [Sd_eq N d hd, ← harm_eq']
  have h := harmonic_le_one_add_log (N / d)
  rcases Nat.eq_zero_or_pos (N / d) with h0 | h0
  · rw [h0]; simp; positivity
  · have h1 : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log N - Real.log d := by
      rw [← Real.log_div (by positivity) (by positivity)]
      exact Real.log_le_log (by exact_mod_cast h0) Nat.cast_div_le
    have := le_max_left (Real.log N - Real.log d) 0
    linarith

lemma Sd_ge (N d : ℕ) (hd : 0 < d) (hN : 0 < N) :
    max (Real.log N - Real.log d) 0 ≤ (d : ℝ) * Sd N d := by
  apply max_le
  · rw [Sd_eq N d hd, ← harm_eq']
    have h := log_add_one_le_harmonic (N / d)
    refine le_trans ?_ h
    rw [← Real.log_div (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    have := real_div_sub_one_le_nat_div N d hd
    push_cast at *
    linarith
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ => ?_)
    split_ifs <;> positivity

noncomputable def cf (p n : ℕ) : ℝ := (if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)

lemma pair_eq (N p q : ℕ) (hpq : Nat.Coprime p q) :
    ∑ n ∈ Icc 1 N, 1 / (n : ℝ) * (cf p n * cf q n) =
      Sd N (p * q) - Sd N p / q - Sd N q / p + Sd N 1 / (p * q) := by
  unfold Sd cf
  rw [Finset.sum_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
    ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
      fun h => hpq.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  by_cases h1 : p ∣ n <;> by_cases h2 : q ∣ n <;> simp [h, h1, h2] <;> ring

lemma pair_le (N p q : ℕ) (hN : 2 ≤ N) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hpN : p ≤ N)
    (hqN : q ≤ N) :
    |∑ n ∈ Icc 1 N, 1 / (n : ℝ) * (cf p n * cf q n)| ≤
      (Real.log p / p) * (Real.log q / q) / Real.log N + 2 * (1 / (p : ℝ)) * (1 / (q : ℝ)) := by
  rw [pair_eq N p q ((Nat.coprime_primes hp hq).2 hne)]
  have hN0 : 0 < N := by omega
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have a1 := Sd_le N p hp.pos hN0
  have a2 := Sd_ge N p hp.pos hN0
  have b1 := Sd_le N q hq.pos hN0
  have b2 := Sd_ge N q hq.pos hN0
  have c1 := Sd_le N 1 one_pos hN0
  have c2 := Sd_ge N 1 one_pos hN0
  have d1 := Sd_le N (p * q) (Nat.mul_pos hp.pos hq.pos) hN0
  have d2 := Sd_ge N (p * q) (Nat.mul_pos hp.pos hq.pos) hN0
  have hlp : Real.log p ≤ Real.log N := Real.log_le_log hp0 (by exact_mod_cast hpN)
  have hlq : Real.log q ≤ Real.log N := Real.log_le_log hq0 (by exact_mod_cast hqN)
  have hp1 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have hq1 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  have hmul : Real.log ((p * q : ℕ) : ℝ) = Real.log p + Real.log q := by
    push_cast; exact Real.log_mul hp0.ne' hq0.ne'
  rw [hmul] at d1 d2
  rw [max_eq_left (by linarith)] at a1 a2 b1 b2
  simp only [Nat.cast_one, Real.log_one, sub_zero, one_mul] at c1 c2
  rw [max_eq_left hl.le] at c1 c2
  set P : ℝ := (p : ℝ)
  set Q : ℝ := (q : ℝ)
  set l := Real.log N
  set a := Real.log P
  set b := Real.log Q
  have key : |(P * Q) * Sd N (p * q) - P * Sd N p - Q * Sd N q + Sd N 1| ≤ a * b / l + 2 := by
    push_cast at d1 d2
    have h3 : max (a + b - l) 0 ≤ a * b / l := by
      rw [le_div_iff₀ hl]
      rcases le_total (a + b - l) 0 with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; nlinarith
    have h4 : max (l - (a + b)) 0 = l - (a + b) + max (a + b - l) 0 := by
      rcases le_total (a + b - l) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    rw [h4] at d1 d2
    rw [abs_le]
    have h5 : 0 ≤ max (a + b - l) 0 := le_max_right _ _
    constructor <;> linarith
  have e : Sd N (p * q) - Sd N p / Q - Sd N q / P + Sd N 1 / (P * Q) =
      ((P * Q) * Sd N (p * q) - P * Sd N p - Q * Sd N q + Sd N 1) / (P * Q) := by
    field_simp
  rw [e, abs_div, abs_of_pos (mul_pos hp0 hq0)]
  calc _ ≤ (a * b / l + 2) / (P * Q) := div_le_div_of_nonneg_right key (by positivity)
    _ = _ := by field_simp

lemma diag_le (N p : ℕ) (hN : 0 < N) (hp : p.Prime) (hpN : p ≤ N) :
    ∑ n ∈ Icc 1 N, 1 / (n : ℝ) * (cf p n * cf p n) ≤ 2 * (1 + Real.log N) / p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have a1 := Sd_le N p hp.pos hN
  have c1 := Sd_le N 1 one_pos hN
  have hlp : Real.log p ≤ Real.log N := Real.log_le_log hp0 (by exact_mod_cast hpN)
  have hp2 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  rw [max_eq_left (by linarith)] at a1
  simp only [Nat.cast_one, Real.log_one, sub_zero, one_mul] at c1
  rw [max_eq_left (Real.log_natCast_nonneg N)] at c1
  calc _ ≤ Sd N p + Sd N 1 / (p * p) := by
        unfold Sd
        rw [Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun n _ => ?_
        have hn : 0 ≤ 1 / (n : ℝ) := by positivity
        have hh : cf p n * cf p n ≤ (if p ∣ n then 1 else 0) + 1 / ((p : ℝ) * p) := by
          have : 0 ≤ 1 / (p : ℝ) := by positivity
          unfold cf
          split_ifs
          · have e : 1 / ((p : ℝ) * p) = (1 / (p : ℝ)) * (1 / p) := by ring
            rw [e]; nlinarith
          · apply le_of_eq; ring
        calc _ ≤ 1 / (n : ℝ) * ((if p ∣ n then 1 else 0) + 1 / ((p : ℝ) * p)) :=
              mul_le_mul_of_nonneg_left hh hn
          _ = _ := by simp only [one_dvd, if_true]; split_ifs <;> ring
    _ ≤ _ := by
        rw [le_div_iff₀ hp0]
        have h2 : (Sd N p + Sd N 1 / (p * p)) * p = p * Sd N p + Sd N 1 / p := by field_simp
        have h3 : Sd N 1 / p ≤ 1 + Real.log N := by
          rw [div_le_iff₀ hp0]
          have := Real.log_natCast_nonneg N
          nlinarith
        rw [h2]; linarith

lemma TK (N : ℕ) (hN : 2 ≤ N) (P : Finset ℕ) (hP : P ⊆ Nat.primesLE N) (θ : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, 1 / (n : ℝ) * (∑ p ∈ P, θ p * cf p n) ^ 2 ≤
      6 * (1 + Real.log N) * ∑ p ∈ P, θ p ^ 2 / p := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hPp : ∀ p ∈ P, p ≤ N ∧ p.Prime := fun p hp => Nat.mem_primesLE.1 (hP hp)
  set ε := ∑ p ∈ P, θ p ^ 2 / (p : ℝ)
  have hε : 0 ≤ ε := Finset.sum_nonneg fun p _ => by positivity
  have e1 : ∑ n ∈ Icc 1 N, 1 / (n : ℝ) * (∑ p ∈ P, θ p * cf p n) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, θ p * θ q * ∑ n ∈ Icc 1 N, 1 / (n : ℝ) * (cf p n * cf q n) := by
    have : ∀ n ∈ Icc 1 N, 1 / (n : ℝ) * (∑ p ∈ P, θ p * cf p n) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P, θ p * θ q * (1 / (n : ℝ) * (cf p n * cf q n)) := by
      intro n _
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum]
  have e2 : ∀ p ∈ P, ∀ q ∈ P, θ p * θ q * ∑ n ∈ Icc 1 N, 1 / (n : ℝ) * (cf p n * cf q n) ≤
      (if p = q then θ p ^ 2 * (2 * (1 + Real.log N) / p) else 0) +
      |θ p| * |θ q| * ((Real.log p / p) * (Real.log q / q) / Real.log N +
        2 * (1 / (p : ℝ)) * (1 / (q : ℝ))) := by
    intro p hp q hq
    have hpos : 0 ≤ |θ p| * |θ q| * ((Real.log p / p) * (Real.log q / q) / Real.log N +
        2 * (1 / (p : ℝ)) * (1 / (q : ℝ))) := by
      have := Real.log_natCast_nonneg p
      have := Real.log_natCast_nonneg q
      positivity
    by_cases h : p = q
    · subst h
      rw [if_pos rfl]
      have := diag_le N p (by omega) (hPp p hp).2 (hPp p hp).1
      have := mul_le_mul_of_nonneg_left this (sq_nonneg (θ p))
      rw [← sq]; linarith
    · rw [if_neg h, zero_add]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left
        (pair_le N p q hN (hPp p hp).2 (hPp q hq).2 h (hPp p hp).1 (hPp q hq).1) (by positivity)
  rw [e1]
  refine (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => e2 p hp q hq).trans ?_
  have e3 : ∑ p ∈ P, ∑ q ∈ P, ((if p = q then θ p ^ 2 * (2 * (1 + Real.log N) / p) else 0) +
      |θ p| * |θ q| * ((Real.log p / p) * (Real.log q / q) / Real.log N +
        2 * (1 / (p : ℝ)) * (1 / (q : ℝ)))) =
      2 * (1 + Real.log N) * ε + (∑ p ∈ P, |θ p| * (Real.log p / p)) ^ 2 / Real.log N +
        2 * (∑ p ∈ P, |θ p| * (1 / (p : ℝ))) ^ 2 := by
    simp only [Finset.sum_add_distrib]
    rw [add_assoc]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_ite_eq, if_pos hp]; ring
    · rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_div, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
  rw [e3]
  have hlog4 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have f1 : (∑ p ∈ P, |θ p| * (Real.log p / p)) ^ 2 ≤ ε * (Real.log N * (Real.log N + Real.log 4)) := by
    calc _ ≤ ε * ∑ p ∈ P, Real.log p ^ 2 / p := by
          refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul P (fun p _ => by positivity)
            (fun p _ => by positivity) fun p hp => ?_
          rw [mul_pow, sq_abs]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hε
          calc _ ≤ ∑ p ∈ Nat.primesLE N, Real.log p ^ 2 / (p : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hP fun p _ _ => by positivity
            _ ≤ ∑ p ∈ Nat.primesLE N, Real.log N * (Real.log p / (p : ℝ)) := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hp' := Nat.mem_primesLE.1 hp
                rw [sq, mul_div_assoc]
                refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (Real.log_natCast_nonneg p)
                  (by positivity))
                exact Real.log_le_log (by exact_mod_cast hp'.2.pos) (by exact_mod_cast hp'.1)
            _ ≤ _ := by
                rw [← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_left (sum_log_div_le_nat N) hl.le
  have f2 : (∑ p ∈ P, |θ p| * (1 / (p : ℝ))) ^ 2 ≤ ε * (1 + Real.log N) := by
    calc _ ≤ ε * ∑ p ∈ P, 1 / (p : ℝ) := by
          refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul P (fun p _ => by positivity)
            (fun p _ => by positivity) fun p hp => ?_
          rw [mul_pow, sq_abs]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hε
          refine le_trans ?_ (harmonic_le_one_add_log N)
          rw [harm_eq']
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => by positivity
          intro p hp
          have := hPp p hp
          exact mem_Icc.2 ⟨this.2.pos, this.1⟩
  have f3 : (∑ p ∈ P, |θ p| * (Real.log p / p)) ^ 2 / Real.log N ≤ ε * (Real.log N + Real.log 4) := by
    rw [div_le_iff₀ hl]; linarith
  nlinarith


/- ### Completely multiplicative functions from prime values -/

lemma eq_of_primes (F F' : ℕ → ℂ) (h1 : F 1 = 1) (h1' : F' 1 = 1)
    (hm : ∀ a b, F (a * b) = F a * F b) (hm' : ∀ a b, F' (a * b) = F' a * F' b) :
    ∀ n, 1 ≤ n → (∀ p, p.Prime → p ∣ n → F p = F' p) → F n = F' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hp
    rcases Nat.lt_or_ge 1 n with h | h
    · have hpr := Nat.minFac_prime (n := n) (by omega)
      obtain ⟨m, hmn⟩ := Nat.minFac_dvd n
      have hm0 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 => by rw [h0, mul_zero] at hmn; omega
      have hlt : m < n := by
        have := hpr.two_le
        have h2 : 2 * m ≤ n.minFac * m := Nat.mul_le_mul_right _ this
        omega
      have e1 := ih m hlt hm0 fun p hpp hpm => hp p hpp (hmn ▸ dvd_mul_of_dvd_right hpm _)
      rw [hmn, hm, hm', e1, hp _ hpr (Nat.minFac_dvd n)]
    · have : n = 1 := by omega
      rw [this, h1, h1']

lemma exists_cm (v : ℕ → ℂ) (hv : ∀ p, p.Prime → ‖v p‖ = 1) :
    ∃ F : ℕ → ℂ, Cm F ∧ ∀ p, p.Prime → F p = v p := by
  refine ⟨fun n => if n = 0 then 0 else n.factorization.prod fun p k => v p ^ k,
    ⟨by simp, by simp, ?_, ?_⟩, ?_⟩
  · intro a b
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp only [mul_eq_zero, ha, hb, or_self, if_false]
    rw [Nat.factorization_mul ha hb, Finsupp.prod_add_index']
    · intro p; exact pow_zero _
    · intro p i j; exact pow_add _ _ _
  · intro n hn
    have h0 : n ≠ 0 := by omega
    simp only [h0, if_false]
    rw [Finsupp.prod, norm_prod]
    refine Finset.prod_eq_one fun p hp => ?_
    rw [Nat.support_factorization] at hp
    rw [norm_pow, hv p (Nat.prime_of_mem_primeFactors hp), one_pow]
  · intro p hp
    simp only [hp.ne_zero, if_false]
    rw [hp.factorization, Finsupp.prod_single_index]
    · exact pow_one _
    · exact pow_zero _

/- ### The large primes: Turan-Kubilius for the mean -/

lemma exp_sub_le (a b : ℝ) : ‖Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I)‖ ≤ |a - b| := by
  have e : Complex.exp (a * Complex.I) - Complex.exp (b * Complex.I) =
      Complex.exp (b * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

lemma K_exp (K : ℕ → ℂ) (hK : Cm K) (w N n : ℕ) (hw : ∀ p, p.Prime → p ≤ w → K p = 1) (hn : 1 ≤ n)
    (hnN : n ≤ N) (hsq : ∀ p, p.Prime → w < p → ¬ p ^ 2 ∣ n) :
    K n = Complex.exp ((∑ p ∈ Nat.primesLE N,
      Complex.arg (K p) * (if p ∣ n then (1 : ℝ) else 0) : ℝ) * Complex.I) := by
  have hn0 : n ≠ 0 := by omega
  have e1 : K n = ∏ p ∈ n.primeFactors, K p := by
    -- strip the square part through the values at primes
    have hfac : ∀ m, 1 ≤ m → K m = ∏ p ∈ m.primeFactors, K p ^ m.factorization p := by
      intro m hm
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self (n := m) (by omega)]
      let φ : ℕ →* ℂ := ⟨⟨K, hK.one⟩, hK.mul⟩
      change φ _ = _
      rw [Finsupp.prod, Nat.support_factorization, map_prod]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [map_pow]; rfl
    rw [hfac n hn]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    rcases Nat.lt_or_ge w p with h | h
    · have h2 := hsq p hpp h
      rw [hpp.pow_dvd_iff_le_factorization hn0] at h2
      have h3 := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
      rw [show n.factorization p = 1 by omega, pow_one]
    · rw [hw p hpp h, one_pow]
  have e2 : ∑ p ∈ Nat.primesLE N, Complex.arg (K p) * (if p ∣ n then (1 : ℝ) else 0) =
      ∑ p ∈ n.primeFactors, Complex.arg (K p) := by
    have hsub : n.primeFactors ⊆ Nat.primesLE N := fun p hp => Nat.mem_primesLE.2
      ⟨(Nat.le_of_mem_primeFactors hp).trans hnN, Nat.prime_of_mem_primeFactors hp⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [if_pos (Nat.dvd_of_mem_primeFactors hp), mul_one]
    · intro p hp hp2
      rw [if_neg, mul_zero]
      exact fun h => hp2 (Nat.mem_primeFactors.2 ⟨(Nat.mem_primesLE.1 hp).2, h, hn0⟩)
  rw [e1, e2, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have := Complex.norm_mul_exp_arg_mul_I (K p)
  rw [hK.norm p hpp.pos, Complex.ofReal_one, one_mul] at this
  exact this.symm

lemma arg_sq_le (z : ℂ) (hz : ‖z‖ = 1) : Complex.arg z ^ 2 ≤ 5 * (1 - z.re) := by
  have h1 := Real.cos_le_one_sub_mul_cos_sq (x := Complex.arg z) (Complex.abs_arg_le_pi z)
  have h2 : Real.cos (Complex.arg z) = z.re := by
    rw [Complex.cos_arg (by intro h; rw [h] at hz; simp at hz), hz, div_one]
  rw [h2] at h1
  have hpi : 0 < Real.pi ^ 2 := by positivity
  have hpi2 : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h3 : 2 / Real.pi ^ 2 * Complex.arg z ^ 2 ≤ 1 - z.re := by linarith
  have h4 : 1 / 5 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) hpi]; linarith
  nlinarith [sq_nonneg (Complex.arg z)]

lemma TK_sum (K : ℕ → ℂ) (hK : Cm K) (w N : ℕ) (hw1 : 1 ≤ w) (hN : 3 ≤ N)
    (hw : ∀ p, p.Prime → p ≤ w → K p = 1) (τ : ℝ)
    (hτ : ∑ p ∈ Nat.primesLE N, (1 - (K p).re) / p ≤ τ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ A N (fun n => ‖K n - z‖ ^ 2) ≤ 2 * (30 * τ + 4 / w) := by
  have hl := log_ge N hN
  set θ : ℕ → ℝ := fun p => Complex.arg (K p)
  set μ : ℝ := ∑ p ∈ Nat.primesLE N, θ p * (1 / (p : ℝ))
  refine ⟨Complex.exp (μ * Complex.I), Complex.norm_exp_ofReal_mul_I _, ?_⟩
  set z := Complex.exp (μ * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hpt : ∀ n ∈ Icc 1 N, ‖K n - z‖ ^ 2 / (n : ℝ) ≤
      1 / (n : ℝ) * (∑ p ∈ Nat.primesLE N, θ p * cf p n) ^ 2 +
        4 * ∑ m ∈ Ioc w N, if m ^ 2 ∣ n then 1 / (n : ℝ) else 0 := by
    intro n hn
    rw [mem_Icc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hnn : ∀ m ∈ Ioc w N, (0 : ℝ) ≤ if m ^ 2 ∣ n then 1 / (n : ℝ) else 0 := by
      intro m _; split_ifs <;> positivity
    by_cases hsq : ∀ p, p.Prime → w < p → ¬ p ^ 2 ∣ n
    · have h1 := K_exp K hK w N n hw hn.1 hn.2 hsq
      have h2 : ‖K n - z‖ ≤ |∑ p ∈ Nat.primesLE N, θ p * cf p n| := by
        rw [h1]
        refine (exp_sub_le _ _).trans (le_of_eq ?_)
        rw [← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun p _ => ?_
        unfold cf; ring
      have h3 : ‖K n - z‖ ^ 2 ≤ (∑ p ∈ Nat.primesLE N, θ p * cf p n) ^ 2 := by
        rw [← sq_abs (∑ p ∈ Nat.primesLE N, θ p * cf p n)]
        exact pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h4 := Finset.sum_nonneg hnn
      have h5 := div_le_div_of_nonneg_right h3 hn0.le
      rw [div_eq_inv_mul _ (n : ℝ), div_eq_inv_mul _ (n : ℝ)] at h5
      have h5b : ‖K n - z‖ ^ 2 / (n : ℝ) ≤ 1 / (n : ℝ) * (∑ p ∈ Nat.primesLE N, θ p * cf p n) ^ 2 := by
        rw [one_div, div_eq_inv_mul]; exact h5
      linarith
    · push Not at hsq
      obtain ⟨p, hp, hpw, hpn⟩ := hsq
      have hpN : p ≤ N := by
        have h1 := Nat.le_of_dvd hn.1 hpn
        have h2 : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
        omega
      have h1 := Finset.single_le_sum hnn (mem_Ioc.2 ⟨hpw, hpN⟩)
      rw [if_pos hpn] at h1
      have h2 : ‖K n - z‖ ≤ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [hz]; linarith [hK.le n]
      have h3 : ‖K n - z‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (K n - z)]
      have h4 := div_le_div_of_nonneg_right h3 hn0.le
      have h5 : 0 ≤ 1 / (n : ℝ) * (∑ p ∈ Nat.primesLE N, θ p * cf p n) ^ 2 := by positivity
      have h6 : 4 / (n : ℝ) = 4 * (1 / (n : ℝ)) := by ring
      linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] at hsum
  have hTK := TK N (by omega) (Nat.primesLE N) (fun _ h => h) θ
  have hθ : ∑ p ∈ Nat.primesLE N, θ p ^ 2 / p ≤ 5 * τ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hτ (by norm_num : (0 : ℝ) ≤ 5))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (arg_sq_le _ (hK.norm p (Nat.mem_primesLE.1 hp).2.pos)) (by positivity)
  have hS : ∑ m ∈ Ioc w N, ∑ n ∈ Icc 1 N, (if m ^ 2 ∣ n then 1 / (n : ℝ) else 0) ≤
      (1 + Real.log N) * (1 / w) := by
    rcases Nat.lt_or_ge N w with h | h
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]; positivity
    have h1 := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := w) (n := N) (by omega) h
    have h2 : ∀ m ∈ Ioc w N, ∑ n ∈ Icc 1 N, (if m ^ 2 ∣ n then 1 / (n : ℝ) else 0) ≤
        (1 + Real.log N) * ((m : ℝ) ^ 2)⁻¹ := by
      intro m hm
      rw [mem_Ioc] at hm
      have hm0 : 0 < m := by omega
      have h3 := Sd_le N (m ^ 2) (by positivity) (by omega)
      have h4 : max (Real.log N - Real.log ((m ^ 2 : ℕ) : ℝ)) 0 ≤ Real.log N := by
        refine max_le ?_ (by linarith)
        have := Real.log_natCast_nonneg (m ^ 2)
        linarith
      have h5 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
      change Sd N (m ^ 2) ≤ _
      rw [← div_eq_mul_inv, le_div_iff₀ h5]
      push_cast at h3 h4
      linarith
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [one_div]
    have : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    linarith
  have hτ0 : 0 ≤ ∑ p ∈ Nat.primesLE N, θ p ^ 2 / (p : ℝ) := Finset.sum_nonneg fun p _ => by positivity
  unfold A
  rw [div_le_iff₀ (by linarith)]
  have hw0 : (0 : ℝ) ≤ 1 / w := by positivity
  have e4 : (4 : ℝ) / w = 4 * (1 / w) := by ring
  rw [e4]
  have q1 : 6 * (1 + Real.log N) * ∑ p ∈ Nat.primesLE N, θ p ^ 2 / (p : ℝ) ≤
      (1 + Real.log N) * (30 * τ) := by nlinarith
  have q2 : (1 + Real.log N) * (30 * τ + 4 * (1 / (w : ℝ))) ≤
      2 * Real.log N * (30 * τ + 4 * (1 / (w : ℝ))) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

lemma TK_mean (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hT : ∀ (f : ℕ → ℝ) (C : ℝ), (∀ n, |f n| ≤ C) → Tendsto (fun N => A N f) U (𝓝 (E f)))
    (K : ℕ → ℂ) (hK : Cm K) (w : ℕ) (hw1 : 1 ≤ w)
    (hw : ∀ p, p.Prime → p ≤ w → K p = 1) (τ : ℝ)
    (hτ : ∀ N, ∑ p ∈ Nat.primesLE N, (1 - (K p).re) / p ≤ τ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ E (fun n => ‖K n - z‖ ^ 2) ≤ 4 * (30 * τ + 4 / w) := by
  have h := fun N (hN : 3 ≤ N) => TK_sum K hK w N hw1 hN hw τ (hτ N)
  have h' : ∀ N, ∃ z : ℂ, ‖z‖ = 1 ∧ (3 ≤ N → A N (fun n => ‖K n - z‖ ^ 2) ≤ 2 * (30 * τ + 4 / w)) := by
    intro N
    by_cases hN : 3 ≤ N
    · obtain ⟨z, h1, h2⟩ := h N hN; exact ⟨z, h1, fun _ => h2⟩
    · exact ⟨1, by simp, fun h => absurd h hN⟩
  choose zz hz1 hz2 using h'
  have hmem : Metric.sphere (0 : ℂ) 1 ∈ U.map zz := by
    rw [Ultrafilter.mem_map]
    exact Filter.univ_mem' fun N => by simpa using hz1 N
  obtain ⟨z, hz, hzl⟩ := (isCompact_sphere (0 : ℂ) 1).ultrafilter_le_nhds' _ hmem
  have hzl : Tendsto zz U (𝓝 z) := hzl
  have hz' : ‖z‖ = 1 := by simpa using hz
  refine ⟨z, hz', ?_⟩
  have hb : ∀ (z : ℂ), ‖z‖ = 1 → ∀ n, |‖K n - z‖ ^ 2| ≤ 4 := by
    intro z hz n
    rw [abs_of_nonneg (by positivity)]
    have : ‖K n - z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hz]; linarith [hK.le n])
    nlinarith [norm_nonneg (K n - z)]
  have hlim := hT _ 4 (hb z hz')
  have hlim2 : Tendsto (fun N => 4 * (30 * τ + 4 / w) + 4 * ‖zz N - z‖ ^ 2) U
      (𝓝 (4 * (30 * τ + 4 / w))) := by
    have h1 : Tendsto (fun N => zz N - z) U (𝓝 0) := by
      simpa using hzl.sub_const z
    have h2 := ((h1.norm.pow 2).const_mul 4).const_add (4 * (30 * τ + 4 / (w : ℝ)))
    simpa using h2
  refine le_of_tendsto_of_tendsto hlim hlim2 ?_
  filter_upwards [hU (eventually_ge_atTop 3)] with N hN
  have hl := log_ge N hN
  have h1 := hz2 N hN
  have h2 : A N (fun n => ‖K n - z‖ ^ 2) ≤
      2 * A N (fun n => ‖K n - zz N‖ ^ 2) + (2 * ‖zz N - z‖ ^ 2) * A N (fun _ => 1) := by
    rw [← A_smul, ← A_smul, ← A_add]
    unfold A
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => ?_) (by linarith)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
    have h3 : ‖K n - z‖ ≤ ‖K n - zz N‖ + ‖zz N - z‖ := by
      have := norm_add_le (K n - zz N) (zz N - z)
      rwa [sub_add_sub_cancel] at this
    nlinarith [sq_nonneg (‖K n - zz N‖ - ‖zz N - z‖), norm_nonneg (K n - z)]
  have h3 : A N (fun _ => 1) ≤ 2 := by
    have := A_abs N hN (fun _ => 1) 1 (by simp)
    linarith [le_abs_self (A N (fun _ => 1))]
  nlinarith [sq_nonneg ‖zz N - z‖]

lemma fc_approx (hE : IsMean E) (G F K : ℕ → ℂ) (hF : Cm F) (hK : Cm K) (hG : ∀ n, G n = F n * K n)
    (z : ℂ) (hz : ‖z‖ = 1) (η : ℝ) (hη : 0 < η) (h : E (fun n => ‖K n - z‖ ^ 2) ≤ η ^ 2) (α : ℝ) :
    ‖fc E F α‖ ≤ ‖fc E G α‖ + η := by
  have hb : ∀ n, ‖K n - z‖ ≤ 2 := fun n =>
    (norm_sub_le _ _).trans (by rw [hz]; linarith [hK.le n])
  have e : fc E G α - z * fc E F α = cL E (fun n => (F n * ee (-(α * n))) * (K n - z)) := by
    unfold fc
    rw [← cL_smul, ← cL_sub]
    congr 1; funext n; rw [hG]; ring
  have h1 : ‖fc E G α - z * fc E F α‖ ≤ η := by
    rw [e]
    have hb2 : ∀ n, ‖(F n * ee (-(α * n))) * (K n - z)‖ ≤ ‖K n - z‖ := fun n => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (tw_le hF α n)
    refine (cL_norm hE _ 2 fun n => (hb2 n).trans (hb n)).trans ?_
    have h2 : E (fun n => ‖(F n * ee (-(α * n))) * (K n - z)‖) ≤
        E (fun n => η / 2 + 1 / (2 * η) * ‖K n - z‖ ^ 2) := by
      refine hE.mono _ _ (η / 2 + 1 / (2 * η) * 4) ?_ (fun n => norm_nonneg _) ?_
      · intro n
        refine (hb2 n).trans ?_
        have h3 : η / 2 + 1 / (2 * η) * ‖K n - z‖ ^ 2 = (η ^ 2 + ‖K n - z‖ ^ 2) / (2 * η) := by
          field_simp
        rw [h3, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (η - ‖K n - z‖)]
      · intro n
        have : ‖K n - z‖ ^ 2 ≤ 4 := by nlinarith [hb n, norm_nonneg (K n - z)]
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 1 / (2 * η))
        linarith
    refine h2.trans ?_
    rw [E_add, hE.const, E_smul]
    have h3 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / (2 * η))
    have h4 : 1 / (2 * η) * η ^ 2 = η / 2 := by field_simp
    linarith
  have h2 : ‖fc E F α‖ = ‖z * fc E F α‖ := by rw [norm_mul, hz, one_mul]
  rw [h2]
  have h3 := norm_sub_norm_le (z * fc E F α) (fc E G α)
  rw [norm_sub_rev] at h3
  linarith

/- ### Bessel and the final contradiction -/

lemma cL_ee (hE : IsMean E) (β : ℝ) (h : ee β ≠ 1) : cL E (fun n => ee (β * n)) = 0 := by
  have h1 := cL_shifts hE (fun n => ee (β * n)) 1 (fun n => (ee_norm _).le) 1
  have e : (fun n : ℕ => ee (β * ((n + 1 : ℕ) : ℝ))) = fun n : ℕ => ee β * ee (β * n) := by
    funext n; rw [← ee_add]; congr 1; push_cast; ring
  rw [e, cL_smul] at h1
  have h2 : (ee β - 1) * cL E (fun n => ee (β * n)) = 0 := by rw [sub_mul, h1, one_mul, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h)

lemma bessel (hE : IsMean E) (S : ℕ → ℂ) (C : ℝ) (hS : ∀ n, ‖S n‖ ≤ C) (k : ℕ) (α : ℕ → ℝ)
    (hα : ∀ i < k, ∀ j < k, i ≠ j → ee (α i - α j) ≠ 1) :
    ∑ i ∈ range k, ‖cL E (fun n => S n * ee (-(α i * n)))‖ ^ 2 ≤ E (fun n => ‖S n‖ ^ 2) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hS 0)
  set b : ℕ → ℂ := fun i => cL E (fun n => S n * ee (-(α i * n))) with hb
  set T : ℕ → ℂ := fun n => ∑ i ∈ range k, b i * ee (α i * n) with hT
  set D : ℝ := ∑ i ∈ range k, ‖b i‖ with hD
  have hTb : ∀ n, ‖T n‖ ≤ D := fun n => by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_mul, ee_norm, mul_one]
  have hconj : ∀ n, (starRingEnd ℂ) (T n) =
      ∑ i ∈ range k, (starRingEnd ℂ) (b i) * ee (-(α i * n)) := fun n => by
    rw [hT, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, ee_neg]
  have nsq : ∀ z : ℂ, z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set B : ℝ := ∑ i ∈ range k, ‖b i‖ ^ 2 with hB
  have e1 : cL E (fun n => S n * (starRingEnd ℂ) (T n)) = (B : ℂ) := by
    have : (fun n => S n * (starRingEnd ℂ) (T n)) =
        fun n => ∑ i ∈ range k, (starRingEnd ℂ) (b i) * (S n * ee (-(α i * n))) := by
      funext n
      rw [hconj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, cL_sum, hB, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cL_smul, ← nsq, mul_comm]
  have e2 : cL E (fun n => T n * (starRingEnd ℂ) (T n)) = (B : ℂ) := by
    have : (fun n => T n * (starRingEnd ℂ) (T n)) = fun n : ℕ => ∑ i ∈ range k, ∑ j ∈ range k,
        (b i * (starRingEnd ℂ) (b j)) * ee ((α i - α j) * n) := by
      funext n
      rw [hconj]
      change (∑ i ∈ range k, b i * ee (α i * n)) * _ = _
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have : (α i - α j) * (n : ℝ) = α i * n + -(α j * n) := by ring
      rw [this, ee_add]; ring
    rw [this, cL_sum, hB, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [cL_sum, Finset.sum_eq_single_of_mem i hi]
    · rw [cL_smul, ← nsq]
      have : (fun n : ℕ => ee ((α i - α i) * n)) = fun _ => ((1 : ℝ) : ℂ) := by
        funext n; rw [sub_self, zero_mul, ee_zero]; simp
      rw [this, cL_ofReal (fun _ => 1), hE.one]; simp
    · intro j hj hne
      rw [cL_smul, cL_ee hE _ (hα i (mem_range.1 hi) j (mem_range.1 hj) hne.symm), mul_zero]
  have r1 : E (fun n => (S n * (starRingEnd ℂ) (T n)).re) = B := by
    rw [← cL_re, e1, Complex.ofReal_re]
  have r2 : E (fun n => ‖T n‖ ^ 2) = B := by
    have : (fun n => ‖T n‖ ^ 2) = fun n => (T n * (starRingEnd ℂ) (T n)).re := by
      funext n; rw [nsq, Complex.ofReal_re]
    rw [this, ← cL_re, e2, Complex.ofReal_re]
  have h0 : 0 ≤ E (fun n => ‖S n - T n‖ ^ 2) := by
    refine hE.pos _ ((C + D) ^ 2) (fun n => by positivity) fun n => ?_
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sub_le _ _).trans (add_le_add (hS n) (hTb n))) 2
  have e3 : (fun n => ‖S n - T n‖ ^ 2) =
      fun n => ‖S n‖ ^ 2 + ((-2) * (S n * (starRingEnd ℂ) (T n)).re + ‖T n‖ ^ 2) := by
    funext n
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    ring
  rw [e3, E_add, E_add, E_smul, r1, r2] at h0
  linarith

noncomputable def DK (H : ℕ) (α : ℝ) : ℂ := ∑ m ∈ Icc 1 H, ee (α * m)

lemma DK_eq (H : ℕ) (α : ℝ) : (ee α - 1) * DK H α = ee α * (ee (α * H) - 1) := by
  induction H with
  | zero => simp [DK, ee_zero]
  | succ H ih =>
    have : DK (H + 1) α = DK H α + ee (α * ((H + 1 : ℕ) : ℝ)) := by
      unfold DK; rw [Finset.sum_Icc_succ_top (by omega)]
    have e : ee (α * ((H + 1 : ℕ) : ℝ)) = ee α * ee (α * H) := by
      rw [← ee_add]; congr 1; push_cast; ring
    rw [this, mul_add, ih, e]; ring

lemma DK_ge (H : ℕ) (α : ℝ) : ‖ee (α * H) - 1‖ ^ 2 ≤ (2 * Real.pi * α) ^ 2 * ‖DK H α‖ ^ 2 := by
  have h := congrArg (fun z : ℂ => ‖z‖) (DK_eq H α)
  simp only [norm_mul, ee_norm, one_mul] at h
  have h1 : ‖ee α - 1‖ ≤ |2 * Real.pi * α| := by
    have h2 := exp_sub_le (2 * Real.pi * α) 0
    rw [sub_zero] at h2
    unfold ee
    simpa using h2
  rw [← h, mul_pow, ← sq_abs (2 * Real.pi * α)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 2) (by positivity)

lemma DK_sum (R : ℕ) (α : ℝ) (h1 : ee α ≠ 1) (hR : ee (R * α) = 1) :
    2 * (R : ℝ) = ∑ H ∈ range R, ‖ee (α * H) - 1‖ ^ 2 := by
  have e : ∀ H ∈ range R, ‖ee (α * H) - 1‖ ^ 2 = 2 - 2 * (ee α ^ H).re := by
    intro H _
    rw [← ee_pow, mul_comm (H : ℝ) α, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.normSq_eq_norm_sq, ee_norm]
    simp; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Complex.re_sum,
    geom_sum_eq h1, ← ee_pow, hR]
  simp; ring

lemma window_coeff (hE : IsMean E) {G : ℕ → ℂ} (hG : Cm G) (H : ℕ) (α : ℝ) :
    cL E (fun n => (∑ m ∈ Icc 1 H, G (n + m)) * ee (-(α * n))) = DK H α * fc E G α := by
  have e : (fun n : ℕ => (∑ m ∈ Icc 1 H, G (n + m)) * ee (-(α * n))) =
      fun n => ∑ m ∈ Icc 1 H, ee (α * m) * (G (n + m) * ee (-(α * ((n + m : ℕ) : ℝ)))) := by
    funext n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : -(α * (n : ℝ)) = α * m + -(α * ((n + m : ℕ) : ℝ)) := by push_cast; ring
    rw [this, ee_add]; ring
  rw [e, cL_sum]
  unfold DK
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [cL_smul (ee (α * m)) (fun n => G (n + m) * ee (-(α * ((n + m : ℕ) : ℝ))))]
  congr 1
  exact cL_shifts hE (fun n => G n * ee (-(α * n))) 1 (tw_le hG α) m

lemma window_le {G : ℕ → ℂ} (hG : Cm G) (H n : ℕ) : ‖∑ m ∈ Icc 1 H, G (n + m)‖ ≤ H := by
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ m ∈ Icc 1 H, (1 : ℝ) := Finset.sum_le_sum fun m _ => hG.le _
    _ = H := by simp

/-- coefficients of size at least `κ / r^i` at the frequencies `1 / r^(i+1)` force growth -/
lemma growth (hE : IsMean E) {G : ℕ → ℂ} (hG : Cm G) (C : ℝ)
    (hC : ∀ H : ℕ, E (fun n => ‖∑ m ∈ Icc 1 H, G (n + m)‖ ^ 2) ≤ C) (r : ℕ) (hr : 0 < r)
    (κ : ℝ) (hκ : 0 < κ) (h : ∀ i : ℕ, κ ≤ (r : ℝ) ^ i * ‖fc E G (1 / (r : ℝ) ^ (i + 1))‖) :
    False := by
  have hbes : ∀ (k : ℕ) (α : ℕ → ℝ) (_ : ∀ i < k, ∀ j < k, i ≠ j → ee (α i - α j) ≠ 1) (H : ℕ),
      ∑ i ∈ range k, ‖DK H (α i)‖ ^ 2 * ‖fc E G (α i)‖ ^ 2 ≤ C := by
    intro k α hα H
    have := bessel hE (fun n => ∑ m ∈ Icc 1 H, G (n + m)) H (window_le hG H) k α hα
    refine le_trans (le_of_eq ?_) (this.trans (hC H))
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [window_coeff hE hG H, norm_mul, mul_pow]
  rcases Nat.lt_or_ge 1 r with hr1 | hr1
  · have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr1
    have hr0 : (0 : ℝ) < r := by linarith
    set α : ℕ → ℝ := fun i => 1 / (r : ℝ) ^ (i + 1) with hαdef
    have hα0 : ∀ i, 0 < α i := fun i => by positivity
    have hα1 : ∀ i, α i ≤ 1 / 2 := fun i => by
      apply one_div_le_one_div_of_le (by norm_num)
      calc (2 : ℝ) ≤ r := hr2
        _ ≤ _ := le_self_pow₀ (by linarith) (by omega)
    have hinj : ∀ i j, α i = α j → i = j := by
      intro i j hij
      have h1 : (r : ℝ) ^ (i + 1) = (r : ℝ) ^ (j + 1) := by
        have := congrArg (fun x : ℝ => 1 / x) hij
        simpa [hαdef] using this
      have h2 : r ^ (i + 1) = r ^ (j + 1) := by exact_mod_cast h1
      have := Nat.pow_right_injective hr1 h2
      omega
    have hsep : ∀ x : ℝ, |x| < 1 → x ≠ 0 → ee x ≠ 1 := by
      intro x hx hx0 he
      obtain ⟨k, hk⟩ := (ee_one_iff x).1 he
      rw [hk] at hx hx0
      have h1 : |k| < 1 := by exact_mod_cast hx
      have h2 : k = 0 := Int.abs_lt_one_iff.1 h1
      exact hx0 (by rw [h2]; simp)
    have key : ∀ k : ℕ, 2 * (k : ℝ) * κ ^ 2 ≤ 4 * Real.pi ^ 2 * C := by
      intro k
      set R := r ^ k with hR
      have hRpos : (0 : ℝ) < R := by positivity
      have h1 : ∀ H, ∑ i ∈ range k, ‖DK H (α i)‖ ^ 2 * ‖fc E G (α i)‖ ^ 2 ≤ C := by
        refine hbes k α fun i _ j _ hne => hsep _ ?_ ?_
        · rw [abs_lt]; constructor <;> linarith [hα0 i, hα0 j, hα1 i, hα1 j]
        · exact sub_ne_zero.2 fun h => hne (hinj i j h)
      have h2 : ∑ H ∈ range R, ∑ i ∈ range k, ‖DK H (α i)‖ ^ 2 * ‖fc E G (α i)‖ ^ 2 ≤ R * C := by
        refine (Finset.sum_le_sum fun H _ => h1 H).trans ?_
        simp
      rw [Finset.sum_comm] at h2
      have h3 : ∀ i ∈ range k, 2 * (R : ℝ) * κ ^ 2 ≤
          4 * Real.pi ^ 2 * ∑ H ∈ range R, ‖DK H (α i)‖ ^ 2 * ‖fc E G (α i)‖ ^ 2 := by
        intro i hi
        have hik := mem_range.1 hi
        have hee : ee (R * α i) = 1 := by
          have : (R : ℝ) * α i = ((r ^ (k - (i + 1)) : ℕ) : ℝ) := by
            have hk : k = (k - (i + 1)) + (i + 1) := by omega
            rw [hR, hαdef]
            conv_lhs => rw [hk]
            push_cast
            rw [pow_add]
            field_simp
          rw [this, ee_nat]
        have h4 := DK_sum R (α i) (hsep _ (by rw [abs_of_pos (hα0 i)]; linarith [hα1 i])
          (hα0 i).ne') hee
        have h5 : 2 * (R : ℝ) ≤ (2 * Real.pi * α i) ^ 2 * ∑ H ∈ range R, ‖DK H (α i)‖ ^ 2 := by
          rw [h4, Finset.mul_sum]
          exact Finset.sum_le_sum fun H _ => DK_ge H (α i)
        have h6 : κ * α i ≤ ‖fc E G (α i)‖ := by
          have h7 := h i
          have h8 : (1 : ℝ) ≤ r := by linarith
          have h9 : (r : ℝ) ^ i ≤ (r : ℝ) ^ (i + 1) := pow_le_pow_right₀ h8 (by omega)
          have h10 : κ ≤ (r : ℝ) ^ (i + 1) * ‖fc E G (α i)‖ :=
            h7.trans (mul_le_mul_of_nonneg_right h9 (norm_nonneg _))
          rw [hαdef]; simp only
          rw [mul_one_div, div_le_iff₀ (by positivity)]
          linarith
        have h7 : (κ * α i) ^ 2 ≤ ‖fc E G (α i)‖ ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hκ.le (hα0 i).le) h6 2
        rw [← Finset.sum_mul]
        set SS := ∑ H ∈ range R, ‖DK H (α i)‖ ^ 2
        have hS0 : 0 ≤ SS := Finset.sum_nonneg fun H _ => by positivity
        calc 2 * (R : ℝ) * κ ^ 2 ≤ ((2 * Real.pi * α i) ^ 2 * SS) * κ ^ 2 :=
              mul_le_mul_of_nonneg_right h5 (by positivity)
          _ = 4 * Real.pi ^ 2 * (SS * (κ * α i) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h7 hS0) (by positivity)
      have h4 := Finset.sum_le_sum h3
      rw [Finset.sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum] at h4
      have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 4 * Real.pi ^ 2)
      have h6 : (R : ℝ) * (2 * (k : ℝ) * κ ^ 2) ≤ R * (4 * Real.pi ^ 2 * C) := by linarith
      exact le_of_mul_le_mul_left h6 hRpos
    obtain ⟨k, hk⟩ := exists_nat_gt (4 * Real.pi ^ 2 * C / (2 * κ ^ 2))
    rw [div_lt_iff₀ (by positivity)] at hk
    have := key k
    linarith
  · have hr' : r = 1 := by omega
    subst hr'
    have h0 := h 0
    simp only [Nat.cast_one, one_pow, div_one, one_mul] at h0
    have key : ∀ H : ℕ, (H : ℝ) ^ 2 * κ ^ 2 ≤ C := by
      intro H
      have h1 := hbes 1 (fun _ => 1) (fun i hi j hj hne => absurd (by omega) hne) H
      simp only [Finset.sum_range_one] at h1
      have h2 : DK H 1 = H := by
        unfold DK
        have : ∀ m ∈ Icc 1 H, ee (1 * (m : ℝ)) = 1 := fun m _ => by rw [one_mul, ee_nat]
        rw [Finset.sum_congr rfl this]; simp
      rw [h2, Complex.norm_natCast] at h1
      refine le_trans ?_ h1
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ.le h0 2) (by positivity)
    obtain ⟨H, hH⟩ := exists_nat_gt (C / κ ^ 2)
    rw [div_lt_iff₀ (by positivity)] at hH
    have h1 := key (H + 1)
    have h2 : (H : ℝ) ≤ ((H + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) H]
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ κ ^ 2)
    linarith

/- ### Short windows -/

lemma shift_one (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (h0 : u 0 = 0) (N : ℕ) :
    ∑ n ∈ Icc 1 N, u (n - 1) / (n : ℝ) ≤ ∑ n ∈ Icc 1 N, u n / (n : ℝ) := by
  have key : ∀ N, ∑ n ∈ Icc 1 (N + 1), u (n - 1) / (n : ℝ) ≤ ∑ n ∈ Icc 1 N, u n / (n : ℝ) := by
    intro N
    induction N with
    | zero => simp [h0]
    | succ N ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (f := fun n => u n / (n : ℝ)) (b := N) (by omega)]
      refine add_le_add ih ?_
      rw [Nat.add_sub_cancel]
      apply div_le_div_of_nonneg_left (hu _) (by positivity)
      push_cast; linarith
  rcases N with _ | N
  · simp
  · refine (key N).trans ?_
    rw [Finset.sum_Icc_succ_top (by omega)]
    have : 0 ≤ u (N + 1) / ((N + 1 : ℕ) : ℝ) := div_nonneg (hu _) (by positivity)
    linarith

lemma shift_H (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (h0 : u 0 = 0) (N H : ℕ) :
    ∑ n ∈ Icc 1 N, u (n - H) / (n : ℝ) ≤ ∑ n ∈ Icc 1 N, u n / (n : ℝ) := by
  induction H with
  | zero => simp
  | succ H ih =>
    refine le_trans ?_ ih
    have := shift_one (fun n => u (n - H)) (fun n => hu _) (by simpa using h0) N
    refine le_trans (le_of_eq ?_) this
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show n - (H + 1) = n - 1 - H by omega]

lemma window_E (hE : IsMean E) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hT : ∀ (f : ℕ → ℝ) (C : ℝ), (∀ n, |f n| ≤ C) → Tendsto (fun N => A N f) U (𝓝 (E f)))
    (g : ℕ → ℂ) (hg : ∀ n, 1 ≤ n → ‖g n‖ = 1) (B : ℝ) (hB : 0 ≤ B)
    (hD : ∀ᶠ X : ℕ in (U : Filter ℕ), (1 / (∑ n ∈ Icc 1 X, (1 / (n : ℝ)))) *
      ∑ n ∈ Icc 1 X, (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 n, g j‖ ^ 2 ≤ B) (H : ℕ) :
    E (fun n => ‖∑ m ∈ Icc 1 H, g (n + m)‖ ^ 2) ≤ 8 * B := by
  set S : ℕ → ℂ := fun n => ∑ j ∈ Icc 1 n, g j with hS
  have hsum : ∀ n k, S (n + k) - S n = ∑ m ∈ Icc 1 k, g (n + m) := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ← ih, hS]
      simp only
      rw [← add_assoc, Finset.sum_Icc_succ_top (by omega)]
      ring
  have hwin : ∀ n k, ‖∑ m ∈ Icc 1 k, g (n + m)‖ ≤ k := by
    intro n k
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ m ∈ Icc 1 k, (1 : ℝ) := Finset.sum_le_sum fun m hm =>
          (hg _ (by rw [mem_Icc] at hm; omega)).le
      _ = k := by simp
  set f : ℕ → ℝ := fun n => ‖S n - S (n - H)‖ ^ 2 with hf
  have hfb : ∀ n, |f n| ≤ (H : ℝ) ^ 2 := by
    intro n
    rw [hf]; simp only
    rw [abs_of_nonneg (by positivity)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have e : n = (n - H) + (n - (n - H)) := by omega
    have h1 := hsum (n - H) (n - (n - H))
    rw [← e] at h1
    rw [h1]
    refine (hwin _ _).trans ?_
    exact_mod_cast (by omega : n - (n - H) ≤ H)
  have e1 : (fun n => ‖∑ m ∈ Icc 1 H, g (n + m)‖ ^ 2) = fun n => f (n + H) := by
    funext n
    rw [hf]; simp only
    rw [Nat.add_sub_cancel, hsum]
  rw [e1, hE.shifts f _ hfb H]
  refine le_of_tendsto (hT f _ hfb) ?_
  filter_upwards [hD, hU (eventually_ge_atTop 3)] with N hN hN3
  have hl := log_ge N hN3
  have hh := harmonic_le_one_add_log N
  rw [harm_eq] at hh
  have hpos : 0 < ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) := by
    have h1 := log_add_one_le_harmonic N
    rw [harm_eq] at h1
    have h2 : Real.log N ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    linarith
  rw [one_div_mul_eq_div, div_le_iff₀ hpos] at hN
  have e2 : ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) * ‖∑ j ∈ Icc 1 n, g j‖ ^ 2 =
      ∑ n ∈ Icc 1 N, ‖S n‖ ^ 2 / (n : ℝ) :=
    Finset.sum_congr rfl fun n _ => by rw [one_div_mul_eq_div]
  rw [e2] at hN
  have h3 := shift_H (fun n => ‖S n‖ ^ 2) (fun n => by positivity) (by simp [hS]) N H
  unfold A
  rw [div_le_iff₀ (by linarith)]
  have h4 : ∑ n ∈ Icc 1 N, f n / (n : ℝ) ≤
      2 * ∑ n ∈ Icc 1 N, ‖S n‖ ^ 2 / (n : ℝ) + 2 * ∑ n ∈ Icc 1 N, ‖S (n - H)‖ ^ 2 / (n : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ => ?_
    have h5 : f n ≤ 2 * ‖S n‖ ^ 2 + 2 * ‖S (n - H)‖ ^ 2 := by
      have h6 := norm_sub_le (S n) (S (n - H))
      have h7 : f n ≤ (‖S n‖ + ‖S (n - H)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h6 2
      nlinarith [sq_nonneg (‖S n‖ - ‖S (n - H)‖)]
    have h8 := div_le_div_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) n)
    refine h8.trans (le_of_eq ?_)
    ring
  have h5 : B * ∑ n ∈ Icc 1 N, (1 / (n : ℝ)) ≤ B * (2 * Real.log N) :=
    mul_le_mul_of_nonneg_left (by linarith) hB
  linarith

/-- removing the Archimedean twist -/
noncomputable def ph (t : ℝ) (n : ℕ) : ℂ := Complex.exp ((-(t * Real.log n) : ℝ) * Complex.I)

lemma ph_norm (t : ℝ) (n : ℕ) : ‖ph t n‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma ph_slow (t : ℝ) (m : ℕ) : Tendsto (fun n : ℕ => ‖ph t (n + m) - ph t n‖) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log (1 + (m : ℝ) / n)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ => 1 + (m : ℝ) / n) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)).const_add 1
    have := (Real.continuousAt_log one_ne_zero).tendsto.comp h2
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun n : ℕ => |t| * |Real.log (1 + (m : ℝ) / n)|) atTop (𝓝 0) := by
    simpa using h1.abs.const_mul |t|
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h2
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine (exp_sub_le _ _).trans ?_
  rw [← abs_mul]
  have e : Real.log (1 + (m : ℝ) / n) = Real.log ((n + m : ℕ) : ℝ) - Real.log n := by
    rw [← Real.log_div (by positivity) hn0.ne']
    congr 1; push_cast; field_simp
  rw [e, ← abs_neg]
  apply le_of_eq; congr 1; ring

lemma window_G (hE : IsMean E) (g G : ℕ → ℂ) (t C : ℝ) (hg : ∀ n, 1 ≤ n → ‖g n‖ = 1)
    (hG : ∀ n, 1 ≤ n → G n = g n * ph t n) (H : ℕ)
    (h : E (fun n => ‖∑ m ∈ Icc 1 H, g (n + m)‖ ^ 2) ≤ C) :
    E (fun n => ‖∑ m ∈ Icc 1 H, G (n + m)‖ ^ 2) ≤ 2 * C := by
  set err : ℕ → ℝ := fun n => ∑ m ∈ Icc 1 H, ‖ph t (n + m) - ph t n‖ with herr
  have herr0 : ∀ n, 0 ≤ err n := fun n => Finset.sum_nonneg fun m _ => norm_nonneg _
  have herrb : ∀ n, err n ≤ 2 * H := by
    intro n
    calc _ ≤ ∑ m ∈ Icc 1 H, (2 : ℝ) := Finset.sum_le_sum fun m _ =>
          (norm_sub_le _ _).trans (by rw [ph_norm, ph_norm]; norm_num)
      _ = 2 * H := by simp; ring
  have hlim : Tendsto err atTop (𝓝 0) := by
    have := tendsto_finsetSum (Icc 1 H) fun m _ => ph_slow t m
    simpa using this
  have herr2 : E (fun n => err n ^ 2) = 0 := by
    refine hE.null _ ((2 * H) ^ 2) (fun n => ?_) (by simpa using hlim.pow 2)
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (herr0 n) (herrb n) 2
  have hwg : ∀ n, ‖∑ m ∈ Icc 1 H, g (n + m)‖ ≤ H := by
    intro n
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ m ∈ Icc 1 H, (1 : ℝ) := Finset.sum_le_sum fun m hm =>
          (hg _ (by rw [mem_Icc] at hm; omega)).le
      _ = H := by simp
  have hpt : ∀ n, ‖∑ m ∈ Icc 1 H, G (n + m)‖ ^ 2 ≤
      2 * ‖∑ m ∈ Icc 1 H, g (n + m)‖ ^ 2 + 2 * err n ^ 2 := by
    intro n
    have e : ∑ m ∈ Icc 1 H, G (n + m) = ph t n * ∑ m ∈ Icc 1 H, g (n + m) +
        ∑ m ∈ Icc 1 H, g (n + m) * (ph t (n + m) - ph t n) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [hG _ (by rw [mem_Icc] at hm; omega)]; ring
    have h1 : ‖∑ m ∈ Icc 1 H, G (n + m)‖ ≤ ‖∑ m ∈ Icc 1 H, g (n + m)‖ + err n := by
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, ph_norm, one_mul]
      refine add_le_add le_rfl ((norm_sum_le _ _).trans ?_)
      refine Finset.sum_le_sum fun m hm => ?_
      rw [norm_mul, hg _ (by rw [mem_Icc] at hm; omega), one_mul]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖∑ m ∈ Icc 1 H, g (n + m)‖ - err n)]
  have h1 := hE.mono _ _ (2 * (H : ℝ) ^ 2 + 2 * (2 * H) ^ 2) hpt (fun n => by positivity) (fun n => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hwg n) 2
    have h2 := pow_le_pow_left₀ (herr0 n) (herrb n) 2
    linarith)
  rw [E_add, E_smul, E_smul, herr2] at h1
  linarith

/- ### Assembly -/

lemma tail_small (a : ℕ → ℝ) (M : ℝ) (ha : ∀ p, p.Prime → 0 ≤ a p)
    (hM : ∀ N, ∑ p ∈ Nat.primesLE N, a p ≤ M) (τ : ℝ) (hτ : 0 < τ) :
    ∃ w₀, ∀ w, w₀ ≤ w → ∀ N, ∑ p ∈ Nat.primesLE N, (if w < p then a p else 0) ≤ τ := by
  have hbdd : BddAbove (Set.range fun N => ∑ p ∈ Nat.primesLE N, a p) :=
    ⟨M, by rintro _ ⟨N, rfl⟩; exact hM N⟩
  obtain ⟨w₀, hw₀⟩ := exists_lt_of_lt_ciSup
    (show (⨆ N, ∑ p ∈ Nat.primesLE N, a p) - τ < ⨆ N, ∑ p ∈ Nat.primesLE N, a p by linarith)
  refine ⟨w₀, fun w hw N => ?_⟩
  have h1 := le_ciSup hbdd (max N w₀)
  have hsub : Nat.primesLE w₀ ⊆ Nat.primesLE (max N w₀) := fun p hp => by
    rw [Nat.mem_primesLE] at *
    exact ⟨hp.1.trans (le_max_right _ _), hp.2⟩
  have h2 := Finset.sum_sdiff (f := a) hsub
  have h3 : ∑ p ∈ Nat.primesLE N, (if w < p then a p else 0) ≤
      ∑ p ∈ Nat.primesLE (max N w₀) \ Nat.primesLE w₀, a p := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      rw [mem_filter, Nat.mem_primesLE] at hp
      rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
      exact ⟨⟨hp.1.1.trans (le_max_left _ _), hp.1.2⟩, fun h => by omega⟩
    · intro p hp _
      rw [Finset.mem_sdiff, Nat.mem_primesLE] at hp
      exact ha p hp.1.2
  have h1 : _ ≤ _ := h1
  linarith

lemma main (hE : IsMean E) (hDil : Dil E) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (hT : ∀ (f : ℕ → ℝ) (C : ℝ), (∀ n, |f n| ≤ C) → Tendsto (fun N => A N f) U (𝓝 (E f)))
    (G χ : ℕ → ℂ) (hG : Cm G) (q : ℕ) (hq : 1 ≤ q) (hχ1 : χ 1 = 1)
    (hχm : ∀ a b : ℕ, χ (a * b) = χ a * χ b) (hχ : ∀ n : ℕ, χ (n + q) = χ n)
    (hχn : ∀ n : ℕ, Nat.Coprime n q → ‖χ n‖ = 1) (M : ℝ)
    (hM : ∀ N, ∑ p ∈ Nat.primesLE N, (if p ∣ q then 0 else (1 - (G p * star (χ p)).re) / (p : ℝ)) ≤ M)
    (C : ℝ) (hC : ∀ H : ℕ, E (fun n => ‖∑ m ∈ Icc 1 H, G (n + m)‖ ^ 2) ≤ C) : False := by
  have hcop : ∀ p, p.Prime → ¬ p ∣ q → Nat.Coprime p q := fun p hp h =>
    (Nat.Prime.coprime_iff_not_dvd hp).2 h
  -- the approximants
  have hFex : ∀ w : ℕ, ∃ F : ℕ → ℂ, Cm F ∧
      ∀ p, p.Prime → F p = if p ≤ w ∨ p ∣ q then G p else χ p := by
    intro w
    have := exists_cm (fun p => if p ≤ w ∨ p ∣ q then G p else if p.Prime then χ p else 1) (by
      intro p hp
      by_cases h : p ≤ w ∨ p ∣ q
      · simp only [h, if_true]; exact hG.norm p hp.pos
      · simp only [h, if_false, hp, if_true]
        push Not at h
        exact hχn p (hcop p hp h.2))
    obtain ⟨F, hF, hFp⟩ := this
    refine ⟨F, hF, fun p hp => ?_⟩
    rw [hFp p hp]; simp [hp]
  choose F hF hFp using hFex
  have hFχ : ∀ w W : ℕ, (∀ p, p.Prime → p ≤ w ∨ p ∣ q → p ∣ W) →
      ∀ n, 1 ≤ n → Nat.Coprime n W → F w n = χ n := by
    intro w W hW n hn hc
    refine eq_of_primes _ _ (hF w).one hχ1 (hF w).mul hχm n hn fun p hp hpn => ?_
    rw [hFp w p hp, if_neg]
    intro h
    exact Nat.Prime.one_lt hp |>.ne' (Nat.dvd_one.1 (hc ▸ Nat.dvd_gcd hpn (hW p hp h)))
  set W : ℕ → ℕ := fun w => q * w.factorial with hWdef
  have hWpos : ∀ w, 0 < W w := fun w => Nat.mul_pos hq (Nat.factorial_pos w)
  have hqW : ∀ w, q ∣ W w := fun w => dvd_mul_right _ _
  have hWd : ∀ w w', w ≤ w' → ∀ p, p.Prime → p ≤ w ∨ p ∣ q → p ∣ W w' := by
    intro w w' hww p hp h
    rcases h with h | h
    · exact dvd_mul_of_dvd_right ((Nat.Prime.dvd_factorial hp).2 (h.trans hww)) _
    · exact dvd_mul_of_dvd_left h _
  set a : ℕ → ℝ := fun p => if p ∣ q then 0 else (1 - (G p * star (χ p)).re) / (p : ℝ) with ha
  have ha0 : ∀ p, p.Prime → 0 ≤ a p := by
    intro p hp
    rw [ha]; simp only
    split_ifs with h
    · exact le_rfl
    · apply div_nonneg _ (by positivity)
      have h1 := Complex.re_le_norm (G p * star (χ p))
      rw [norm_mul, hG.norm p hp.pos, norm_star, hχn p (hcop p hp h), one_mul] at h1
      linarith
  obtain ⟨r, s, hr0, hrs, hr⟩ := exists_freq hE hDil (hF 0) hχ dvd_rfl hq
    (hFχ 0 q (fun p hp h => by
      rcases h with h | h
      · have := hp.pos; omega
      · exact h))
  -- small primes
  have hstep : ∀ w, ‖fc E (F 0) (1 / r)‖ ^ 2 ≤
      Real.exp (8 * ∑ p ∈ Nat.primesLE w, a p) * ‖fc E (F w) (1 / r)‖ ^ 2 := by
    intro w
    induction w with
    | zero => simp
    | succ w ih =>
      by_cases hc : (w + 1).Prime ∧ ¬ (w + 1) ∣ q
      · obtain ⟨hp, hpq⟩ := hc
        have h1 := fc_prime hE hDil (hF (w + 1)) (hF w) hχ (hqW (w + 1)) (hWpos (w + 1))
          (hFχ (w + 1) _ (hWd _ _ le_rfl)) (hFχ w _ (hWd _ _ (by omega))) (w + 1) hp hpq
          (hχn _ (hcop _ hp hpq))
          (by
            intro n hn
            have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 fun h => hn (h ▸ dvd_zero _)
            refine eq_of_primes _ _ (hF _).one (hF _).one (hF _).mul (hF _).mul n hn1 ?_
            intro p hpp hpn
            have hne : p ≠ w + 1 := fun h => hn (h ▸ hpn)
            rw [hFp _ p hpp, hFp _ p hpp]
            have : p ≤ w + 1 ↔ p ≤ w := by omega
            simp only [this])
          (by
            rw [hFp w _ hp, if_neg]
            push Not
            exact ⟨by omega, hpq⟩) r s hrs
        have h2 : F (w + 1) (w + 1) = G (w + 1) := by
          rw [hFp _ _ hp, if_pos (Or.inl le_rfl)]
        rw [h2] at h1
        have h3 : Nat.primesLE (w + 1) = insert (w + 1) (Nat.primesLE w) := by
          ext p
          simp only [Nat.mem_primesLE, mem_insert]
          constructor
          · rintro ⟨h4, h5⟩
            by_cases h6 : p = w + 1
            · exact Or.inl h6
            · exact Or.inr ⟨by omega, h5⟩
          · rintro (h4 | h4)
            · exact ⟨h4.le, h4 ▸ hp⟩
            · exact ⟨by omega, h4.2⟩
        have h4 : w + 1 ∉ Nat.primesLE w := fun h => by
          have := (Nat.mem_primesLE.1 h).1; omega
        rw [h3, Finset.sum_insert h4, mul_add, Real.exp_add, mul_comm (Real.exp _) (Real.exp _),
          mul_assoc]
        have h5 : a (w + 1) = (1 - (G (w + 1) * star (χ (w + 1))).re) / ((w + 1 : ℕ) : ℝ) := by
          rw [ha]; simp only [hpq, if_false]
        rw [h5]
        exact ih.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)
      · have h1 : F (w + 1) = F w := by
          funext n
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · rw [h0, (hF _).zero, (hF _).zero]
          · refine eq_of_primes _ _ (hF _).one (hF _).one (hF _).mul (hF _).mul n h0 ?_
            intro p hpp _
            rw [hFp _ p hpp, hFp _ p hpp]
            by_cases h6 : p = w + 1
            · subst h6
              have : (w + 1) ∣ q := by
                by_contra h7; exact hc ⟨hpp, h7⟩
              simp [this]
            · have : p ≤ w + 1 ↔ p ≤ w := by omega
              simp only [this]
        have h2 : ∑ p ∈ Nat.primesLE w, a p ≤ ∑ p ∈ Nat.primesLE (w + 1), a p := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ha0 p (Nat.mem_primesLE.1 hp).2
          intro p hp
          rw [Nat.mem_primesLE] at *
          exact ⟨by omega, hp.2⟩
        rw [h1]
        refine ih.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact Real.exp_le_exp.2 (by linarith)
  set c := ‖fc E (F 0) (1 / r)‖ with hc
  have hcpos : 0 < c := norm_pos_iff.2 hr
  set κ := Real.exp (-(4 * M)) * c with hκ
  have hκpos : 0 < κ := mul_pos (Real.exp_pos _) hcpos
  have hlow : ∀ w, κ ≤ ‖fc E (F w) (1 / r)‖ := by
    intro w
    have h1 := (hstep w).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM w) (by norm_num : (0 : ℝ) ≤ 8)))
      (by positivity))
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hκ, mul_pow, ← Real.exp_nat_mul]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(8 * M))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h2
    have e : ((2 : ℕ) : ℝ) * -(4 * M) = -(8 * M) := by push_cast; ring
    rw [e]; exact h2
  refine growth hE hG C hC r hr0 κ hκpos fun i => ?_
  -- large primes
  have hrpos : (0 : ℝ) < (r : ℝ) ^ i := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set η := ε / (r : ℝ) ^ i with hη
  have hηpos : 0 < η := div_pos hε hrpos
  obtain ⟨w₀, hw₀⟩ := tail_small a M ha0 hM (η ^ 2 / 240) (by positivity)
  obtain ⟨w₁, hw₁⟩ := exists_nat_gt (32 / η ^ 2)
  set w := max w₀ (max w₁ 1) with hw
  have hw1 : 1 ≤ w := (le_max_right _ _).trans (le_max_right _ _)
  have hww : (w₁ : ℝ) ≤ w := by
    exact_mod_cast (le_max_left w₁ 1).trans (le_max_right w₀ (max w₁ 1))
  obtain ⟨K, hK, hKp⟩ := exists_cm
    (fun p => if p ≤ w ∨ p ∣ q then 1 else if p.Prime then G p * star (χ p) else 1) (by
      intro p hp
      by_cases h : p ≤ w ∨ p ∣ q
      · simp [h]
      · simp only [h, if_false, hp, if_true]
        push Not at h
        rw [norm_mul, hG.norm p hp.pos, norm_star, hχn p (hcop p hp h.2), one_mul])
  have hGFK : ∀ n, G n = F w n * K n := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, hG.zero, hK.zero, mul_zero]
    refine eq_of_primes G (fun n => F w n * K n) hG.one (by simp [(hF w).one, hK.one]) hG.mul
      (fun x y => by rw [(hF w).mul, hK.mul]; ring) n h0 ?_
    intro p hp _
    rw [hFp w p hp, hKp p hp]
    by_cases h : p ≤ w ∨ p ∣ q
    · simp [h]
    · simp only [h, if_false, hp, if_true]
      push Not at h
      have : χ p * star (χ p) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hχn p (hcop p hp h.2)]
        simp
      rw [mul_left_comm, this, mul_one]
  have hτ : ∀ N, ∑ p ∈ Nat.primesLE N, (1 - (K p).re) / p ≤ η ^ 2 / 240 := by
    intro N
    refine le_trans (le_of_eq ?_) (hw₀ w (le_max_left _ _) N)
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpp := (Nat.mem_primesLE.1 hp).2
    rw [hKp p hpp, ha]
    by_cases h1 : p ≤ w
    · simp [h1]
    · by_cases h2 : p ∣ q
      · simp [h2]
      · simp [h1, h2, hpp, not_le.1 h1]
  obtain ⟨z, hz, hzE⟩ := TK_mean U hU hT K hK w hw1
    (fun p hp h => by rw [hKp p hp]; simp [h]) (η ^ 2 / 240) hτ
  have hz2 : E (fun n => ‖K n - z‖ ^ 2) ≤ η ^ 2 := by
    refine hzE.trans ?_
    have hwpos : (0 : ℝ) < w := by exact_mod_cast hw1
    have h1 : 4 / (w : ℝ) ≤ η ^ 2 / 8 := by
      rw [div_lt_iff₀ (by positivity)] at hw₁
      rw [div_le_iff₀ hwpos]
      nlinarith [sq_nonneg η]
    linarith
  have h1 := fc_approx hE G (F w) K (hF w) hK hGFK z hz η hηpos hz2 (1 / (r : ℝ) ^ (i + 1))
  have h2 := fc_geom hE hDil (hF w) hχ (hqW w) (hWpos w) (hFχ w _ (hWd _ _ le_rfl)) r s
    (hrs.trans (pow_dvd_pow_of_dvd (hqW w) s)) i
  have h3 := mul_le_mul_of_nonneg_left h1 hrpos.le
  have h4 : (r : ℝ) ^ i * η = ε := by rw [hη]; field_simp
  rw [mul_add, h4] at h3
  linarith [hlow w]

end OMA.BCC

open Filter Topology in
open OMA.BCC in
theorem OMA.solution : OMA.R_Erdos67_erdos_67_variants_complex_R1_H2_R2.H2 := by
  intro g hg1 hgn hgm ⟨q, χ, t, M, hq, hχ1, hχm, hχ, hχn, hχ0, hM⟩
  by_contra hcon
  rw [tendsto_atTop] at hcon
  push Not at hcon
  obtain ⟨B₀, hB₀⟩ := hcon
  set D : ℕ → ℝ := fun X : ℕ => (1 / (∑ n ∈ Finset.Icc 1 X, (1 / (n : ℝ)))) *
    ∑ n ∈ Finset.Icc 1 X, (1 / (n : ℝ)) * ‖∑ j ∈ Finset.Icc 1 n, g j‖ ^ 2 with hD
  have hfreq : ∃ᶠ X in atTop, D X ≤ max B₀ 0 := by
    refine Frequently.mono hB₀ fun X hX => ?_
    have h1 : D X < B₀ := by simpa [hD] using hX
    exact h1.le.trans (le_max_left _ _)
  have : NeBot (atTop ⊓ 𝓟 {X | D X ≤ max B₀ 0}) := frequently_mem_iff_neBot.1 hfreq
  set U := Ultrafilter.of (atTop ⊓ 𝓟 {X | D X ≤ max B₀ 0})
  have hUle : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 {X | D X ≤ max B₀ 0} := Ultrafilter.of_le _
  have hU : (U : Filter ℕ) ≤ atTop := hUle.trans inf_le_left
  have hDU : ∀ᶠ X in (U : Filter ℕ), D X ≤ max B₀ 0 := by
    have : {X | D X ≤ max B₀ 0} ∈ (U : Filter ℕ) := by
      have h1 := hUle.trans inf_le_right
      rwa [le_principal_iff] at h1
    exact this
  obtain ⟨E, hE, hT⟩ := exists_mean U hU
  have hDil : Dil E := fun d hd f C hf => E_dil U hU hT d hd f C hf
  set G : ℕ → ℂ := fun n => if n = 0 then 0 else g n * ph t n with hGdef
  have hGn : ∀ n, 1 ≤ n → G n = g n * ph t n := fun n hn => by
    rw [hGdef]; simp only; rw [if_neg (by omega)]
  have hG : Cm G := by
    refine ⟨?_, by simp [hGdef], ?_, ?_⟩
    · rw [hGn 1 le_rfl, hg1]; simp [ph]
    · intro a b
      rcases Nat.eq_zero_or_pos a with ha | ha
      · simp [hGdef, ha]
      rcases Nat.eq_zero_or_pos b with hb | hb
      · simp [hGdef, hb]
      rw [hGn a ha, hGn b hb, hGn (a * b) (Nat.mul_pos ha hb), hgm a b ha hb]
      have : ph t (a * b) = ph t a * ph t b := by
        unfold ph
        rw [← Complex.exp_add]; congr 1
        rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
        push_cast; ring
      rw [this]; ring
    · intro n hn
      rw [hGn n hn, norm_mul, hgn n hn, ph_norm, one_mul]
  refine main hE hDil U hU hT G χ hG q hq hχ1 hχm hχ hχn M ?_ (2 * (8 * max B₀ 0)) ?_
  · intro N
    refine le_trans ?_ (hM N)
    have e : (Finset.Icc 1 N).filter Nat.Prime = Nat.primesLE N := by
      ext p
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
      exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩
    rw [e]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpp := (Nat.mem_primesLE.1 hp).2
    by_cases h : p ∣ q
    · rw [if_pos h, hχ0 p (fun hc => (Nat.Prime.coprime_iff_not_dvd hpp).1 hc h)]
      simp
    · rw [if_neg h, hGn p hpp.pos]
      apply le_of_eq
      have e2 : g p * ph t p * star (χ p) =
          g p * star (χ p * Complex.exp (Complex.I * t * Real.log (p : ℝ))) := by
        have : star (Complex.exp (Complex.I * t * Real.log (p : ℝ))) = ph t p := by
          unfold ph
          rw [Complex.star_def, ← Complex.exp_conj]
          congr 1
          rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
          push_cast; ring
        rw [star_mul', this]; ring
      rw [e2]
  · intro H
    exact window_G hE g G t _ hgn hGn H
      (window_E hE U hU hT g hgn (max B₀ 0) (le_max_right _ _) hDU H)

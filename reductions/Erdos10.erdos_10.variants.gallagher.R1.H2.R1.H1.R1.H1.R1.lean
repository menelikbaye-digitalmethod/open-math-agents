import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos10.erdos_10.variants.gallagher.R1.H2.R1.H1.R1.H1.R1 of step Erdos10.erdos_10.variants.gallagher.R1.H2.R1.H1.R1.H1
-- Credit: @eoin-or

/-! Reduce Gallagher's averaged prime-pair correlation step to two purely analytic
inputs, eliminating the truncated singular series `G_R` unconditionally:

1. We prove unconditionally (via Chinese remainder theorem and `ZMod` Fourier
   inversion, dualizing the upper-bound argument of step `H2`) that for every
   `R` and `δ > 0`, once `k` and `B` are large the off-diagonal sum of
   `G_R(Nat.dist (s t) (s u))` over distinct `t, u ∈ Q(k, B)` is at least
   `(1 - δ) * |Q|²`.
2. Using `s t < 2^(k*B)` for `t ∈ Q(k, B)`, we embed the interval correlation
   into a non-wraparound cyclic convolution square on `ZMod L` with
   `L = N + 3*2^(k*B) + 1` and Prime-weight cutoff `N + 2^(k*B)`.
3. We prove discrete Plancherel on `ZMod L`, isolate the `m = 0` mode, and
   factor the `Q(k, B)` character sum on every nonzero mode into `k` block sums.

The remaining hypotheses are:
* `H1`: the odd-prime Chebyshev upper bound `∑_{j < N} v(j) ≤ (1 + δ) * N`,
  which bounds the `m = 0` mode since `(N + 2^(k*B))² ≤ L * N` for `k ≥ 1`.
* `H2`: the nonzero-frequency cyclic spectral variance bound on `ZMod L`
  weighted by the factored `k`-block binary exponential sums. -/

open Finset Filter Real
open scoped Classical

namespace OMA.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R1_H1_R1_H1_R1

/-- Odd-prime Chebyshev upper bound: the prime-logarithm weight on `2*j + 1`
over `j < N` has sum at most `(1 + δ) * N` for all sufficiently large `N`. -/
def H1 : Prop :=
  let v := fun j : ℕ => if (2*j+1).Prime then Real.log (2*j+1 : ℕ)/2 else 0
  ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in Filter.atTop,
    ∑ j ∈ Finset.range N, v j ≤ (1 + δ) * (N : ℝ)

/-- Nonzero-frequency cyclic spectral variance bound for the odd-prime weight
against factored `k`-block binary exponential sums on `ZMod (N + 3*2^(k*B) + 1)`. -/
def H2 : Prop :=
  let v := fun j : ℕ => if (2*j+1).Prime then Real.log (2*j+1 : ℕ)/2 else 0
  ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
    ∀ᶠ N : ℕ in Filter.atTop, ∀ B : ℕ, k*2^(k*B) ≤ N → N ≤ 4^(k*B) →
      (∑ m ∈ Finset.univ.erase (0 : ZMod (N + 3 * 2^(k*B) + 1)),
        ‖∑ x : ZMod (N + 3 * 2^(k*B) + 1),
            ((if x.val < N + 2^(k*B) then v x.val else 0 : ℝ) : ℂ) *
              ZMod.stdAddChar (-(m * x))‖ ^ 2 *
          ∏ j : Fin k, ‖∑ r ∈ Finset.range B,
            ZMod.stdAddChar (m * ((2 ^ ((j : ℕ) * B + r) : ℕ) : ZMod (N + 3 * 2^(k*B) + 1)))‖ ^ 2) ≤
        ε * ((N + 3 * 2^(k*B) + 1 : ℕ) : ℝ) * (N : ℝ) * (((B ^ k : ℕ) : ℝ)) ^ 2

/- ### Part 1: Binary block shift bounds and cyclic embedding -/

lemma sum_two_pow_lt (m : ℕ) : ∑ i ∈ range m, 2 ^ i < 2 ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    omega

lemma shift_lt_two_pow {k B : ℕ} {t : Multiset ℕ}
    (ht : t ∈ (Fintype.piFinset (fun _ : Fin k => range B)).image
      (fun f => Finset.univ.val.map (fun j : Fin k => (j : ℕ) * B + f j))) :
    (t.map (fun i : ℕ => 2 ^ i)).sum < 2 ^ (k * B) := by
  obtain ⟨f, hf, rfl⟩ := mem_image.1 ht
  have hf' := OMA.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R1_H1_R1.mem_pi hf
  have hinj := OMA.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R1_H1_R1.block_inj hf'
  set S : Finset ℕ := Finset.univ.map ⟨fun j : Fin k => (j : ℕ) * B + f j, hinj⟩
  have hsum : ((Finset.univ.val.map (fun j : Fin k => (j : ℕ) * B + f j)).map
      (fun i : ℕ => 2 ^ i)).sum = ∑ i ∈ S, 2 ^ i := rfl
  rw [hsum]
  have hsub : S ⊆ range (k * B) := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := mem_map.1 hx
    have hj1 : (j : ℕ) + 1 ≤ k := j.isLt
    have hj2 := hf' j
    exact mem_range.2 (by dsimp; nlinarith)
  exact lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _))
    (sum_two_pow_lt (k * B))

lemma nat_dist_lt {a b M : ℕ} (ha : a < M) (hb : b < M) : Nat.dist a b < M := by
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h]; omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h]; omega

lemma corr_le_cyclic_of_le {N M L : ℕ} [NeZero L] (hML : M < L) (v : ℕ → ℝ)
    (hv : ∀ j, 0 ≤ v j) {a b : ℕ} (hab : a ≤ b) (hdM : N + (b - a) ≤ M) :
    ∑ j ∈ range N, v j * v (j + (b - a)) ≤
      ∑ x : ZMod L,
        (if (x + (a : ZMod L)).val < M then v (x + (a : ZMod L)).val else 0) *
          (if (x + (b : ZMod L)).val < M then v (x + (b : ZMod L)).val else 0) := by
  set w : ZMod L → ℝ := fun z => if z.val < M then v z.val else 0
  have hw0 : ∀ z, 0 ≤ w z := by
    intro z
    dsimp [w]
    split_ifs
    · exact hv _
    · exact le_rfl
  set φ : ℕ → ZMod L := fun j => (j : ZMod L) - (a : ZMod L)
  have hinj : Set.InjOn φ ↑(range N) := by
    intro i hi j hj hij
    have hiL : i < L := lt_of_lt_of_le (mem_range.1 (mem_coe.1 hi)) (by omega)
    have hjL : j < L := lt_of_lt_of_le (mem_range.1 (mem_coe.1 hj)) (by omega)
    have hcast : (i : ZMod L) = (j : ZMod L) := sub_left_inj.1 hij
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_cast_of_lt hiL, ZMod.val_cast_of_lt hjL] at hval
  have hterm : ∀ j ∈ range N,
      v j * v (j + (b - a)) = w (φ j + (a : ZMod L)) * w (φ j + (b : ZMod L)) := by
    intro j hj
    have hjN : j < N := mem_range.1 hj
    have hjM : j < M := by omega
    have hjL : j < L := by omega
    have hjdM : j + (b - a) < M := by omega
    have hjdL : j + (b - a) < L := by omega
    have e1 : φ j + (a : ZMod L) = (j : ZMod L) := sub_add_cancel _ _
    have hb_eq : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
    have e2 : φ j + (b : ZMod L) = ((j + (b - a) : ℕ) : ZMod L) := by
      dsimp [φ]
      conv_lhs => rw [hb_eq]
      push_cast
      ring
    rw [e1, e2]
    dsimp [w]
    rw [ZMod.val_cast_of_lt hjL, ZMod.val_cast_of_lt hjdL, if_pos hjM, if_pos hjdM]
  calc ∑ j ∈ range N, v j * v (j + (b - a))
      = ∑ j ∈ range N, w (φ j + (a : ZMod L)) * w (φ j + (b : ZMod L)) :=
        sum_congr rfl hterm
    _ = ∑ x ∈ (range N).image φ, w (x + (a : ZMod L)) * w (x + (b : ZMod L)) :=
        (sum_image (f := fun x => w (x + (a : ZMod L)) * w (x + (b : ZMod L))) hinj).symm
    _ ≤ ∑ x : ZMod L, w (x + (a : ZMod L)) * w (x + (b : ZMod L)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => mul_nonneg (hw0 _) (hw0 _))

lemma corr_le_cyclic_pair {N M L : ℕ} [NeZero L] (hML : M < L) (v : ℕ → ℝ)
    (hv : ∀ j, 0 ≤ v j) {a b : ℕ} (hdM : N + Nat.dist a b ≤ M) :
    ∑ j ∈ range N, v j * v (j + Nat.dist a b) ≤
      ∑ x : ZMod L,
        (if (x + (a : ZMod L)).val < M then v (x + (a : ZMod L)).val else 0) *
          (if (x + (b : ZMod L)).val < M then v (x + (b : ZMod L)).val else 0) := by
  rcases le_total a b with hab | hba
  · rw [Nat.dist_eq_sub_of_le hab] at hdM ⊢
    exact corr_le_cyclic_of_le hML v hv hab hdM
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hba] at hdM ⊢
    calc ∑ j ∈ range N, v j * v (j + (a - b))
        ≤ ∑ x : ZMod L,
            (if (x + (b : ZMod L)).val < M then v (x + (b : ZMod L)).val else 0) *
              (if (x + (a : ZMod L)).val < M then v (x + (a : ZMod L)).val else 0) :=
          corr_le_cyclic_of_le hML v hv hba hdM
      _ = ∑ x : ZMod L,
            (if (x + (a : ZMod L)).val < M then v (x + (a : ZMod L)).val else 0) *
              (if (x + (b : ZMod L)).val < M then v (x + (b : ZMod L)).val else 0) := by
          apply sum_congr rfl; intro x _; ring

lemma corr_le_cyclic_sq {N M L : ℕ} [NeZero L] (hML : M < L) (v : ℕ → ℝ)
    (hv : ∀ j, 0 ≤ v j) {ι : Type*} [DecidableEq ι] (Q : Finset ι) (s : ι → ℕ)
    (hdM : ∀ t ∈ Q, ∀ u ∈ Q, N + Nat.dist (s t) (s u) ≤ M) :
    (∑ t ∈ Q, ∑ u ∈ Q.erase t, ∑ j ∈ range N, v j * v (j + Nat.dist (s t) (s u))) ≤
      ∑ x : ZMod L,
        (∑ t ∈ Q, if (x + (s t : ZMod L)).val < M then v (x + (s t : ZMod L)).val else 0) ^ 2 := by
  set w : ZMod L → ℝ := fun z => if z.val < M then v z.val else 0
  calc ∑ t ∈ Q, ∑ u ∈ Q.erase t, ∑ j ∈ range N, v j * v (j + Nat.dist (s t) (s u))
      ≤ ∑ t ∈ Q, ∑ u ∈ Q, ∑ j ∈ range N, v j * v (j + Nat.dist (s t) (s u)) := by
        apply sum_le_sum; intro t _
        exact sum_le_sum_of_subset_of_nonneg (erase_subset t Q)
          (fun u _ _ => sum_nonneg fun j _ => mul_nonneg (hv _) (hv _))
    _ ≤ ∑ t ∈ Q, ∑ u ∈ Q, ∑ x : ZMod L, w (x + (s t : ZMod L)) * w (x + (s u : ZMod L)) := by
        apply sum_le_sum; intro t ht
        apply sum_le_sum; intro u hu
        exact corr_le_cyclic_pair hML v hv (hdM t ht u hu)
    _ = ∑ x : ZMod L, ∑ t ∈ Q, ∑ u ∈ Q, w (x + (s t : ZMod L)) * w (x + (s u : ZMod L)) := by
        have h1 : ∀ t ∈ Q,
            (∑ u ∈ Q, ∑ x : ZMod L, w (x + (s t : ZMod L)) * w (x + (s u : ZMod L))) =
              ∑ x : ZMod L, ∑ u ∈ Q, w (x + (s t : ZMod L)) * w (x + (s u : ZMod L)) := by
          intro t _; exact sum_comm
        rw [sum_congr rfl h1, sum_comm]
    _ = ∑ x : ZMod L, (∑ t ∈ Q, w (x + (s t : ZMod L))) ^ 2 := by
        apply sum_congr rfl; intro x _
        rw [sq, sum_mul_sum]

/- ### Part 2: Discrete Plancherel and character factorization on `ZMod L` -/

lemma norm_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

lemma char_sum {N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι) (f : ι → ZMod N) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma norm_sq_eq_mul_star_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re]

lemma mul_star_self_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  have hn : z.re * z.re + z.im * z.im = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    linarith
  apply Complex.ext
  · simp [hn]
  · simp; ring

lemma star_stdAddChar {N : ℕ} [NeZero N] (z : ZMod N) :
    star (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := by
  have h1 := mul_star_self_of_norm_one (norm_stdAddChar z)
  have h2 : ZMod.stdAddChar z * ZMod.stdAddChar (-z) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hz : ZMod.stdAddChar z ≠ 0 := by
    intro h0; have := norm_stdAddChar z; rw [h0, norm_zero] at this; norm_num at this
  exact mul_left_cancel₀ hz (h1.trans h2.symm)

lemma plancherel_zmod {L : ℕ} [NeZero L] (f : ZMod L → ℝ) :
    ∑ m : ZMod L, ‖∑ x : ZMod L, (f x : ℂ) * ZMod.stdAddChar (-(m * x))‖ ^ 2 =
      (L : ℝ) * ∑ x : ZMod L, (f x) ^ 2 := by
  set fh : ZMod L → ℂ := fun m => ∑ x : ZMod L, (f x : ℂ) * ZMod.stdAddChar (-(m * x))
  have hstar : ∀ m, star (fh m) = ∑ y : ZMod L, (f y : ℂ) * ZMod.stdAddChar (m * y) := by
    intro m
    simp only [fh, star_sum, star_mul]
    apply sum_congr rfl; intro y _
    rw [star_stdAddChar, neg_neg, Complex.star_def, Complex.conj_ofReal, mul_comm]
  have hsumC : ∑ m : ZMod L, fh m * star (fh m) =
      (((L : ℝ) * ∑ x : ZMod L, (f x) ^ 2 : ℝ) : ℂ) := by
    have e1 : ∀ m, fh m * star (fh m) =
        ∑ x : ZMod L, ∑ y : ZMod L,
          ((f x : ℂ) * (f y : ℂ)) * ZMod.stdAddChar (m * (y - x)) := by
      intro m
      rw [hstar]
      simp only [fh, sum_mul_sum]
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro y _
      rw [show ((f x : ℂ) * ZMod.stdAddChar (-(m * x))) * ((f y : ℂ) * ZMod.stdAddChar (m * y)) =
          ((f x : ℂ) * (f y : ℂ)) * (ZMod.stdAddChar (-(m * x)) * ZMod.stdAddChar (m * y)) by ring]
      rw [← AddChar.map_add_eq_mul]
      congr 2; ring
    simp_rw [e1]
    rw [sum_comm]
    have e2 : ∀ x : ZMod L,
        (∑ m : ZMod L, ∑ y : ZMod L, ((f x : ℂ) * (f y : ℂ)) * ZMod.stdAddChar (m * (y - x))) =
          ∑ y : ZMod L, ((f x : ℂ) * (f y : ℂ)) * ∑ m : ZMod L, ZMod.stdAddChar (m * (y - x)) := by
      intro x
      rw [sum_comm]
      apply sum_congr rfl; intro y _
      rw [← mul_sum]
    simp_rw [e2, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar L), ZMod.card, sub_eq_zero]
    have hy : ∀ x y : ZMod L,
        ((f x : ℂ) * (f y : ℂ)) * ((if y = x then L else 0 : ℕ) : ℂ) =
          if y = x then (f x : ℂ) * (f y : ℂ) * (L : ℂ) else 0 := by
      intro x y; split_ifs <;> simp
    simp_rw [hy, Finset.sum_ite_eq', mem_univ, if_true]
    push_cast
    rw [mul_sum]
    apply sum_congr rfl; intro x _
    ring
  calc ∑ m : ZMod L, ‖fh m‖ ^ 2
      = ∑ m : ZMod L, (fh m * star (fh m)).re := by
        apply sum_congr rfl; intro m _; exact norm_sq_eq_mul_star_re _
    _ = (∑ m : ZMod L, fh m * star (fh m)).re := (Complex.re_sum _ _).symm
    _ = (L : ℝ) * ∑ x : ZMod L, (f x) ^ 2 := by
        rw [hsumC, Complex.ofReal_re]

lemma dft_shift_sum {L : ℕ} [NeZero L] (w : ZMod L → ℝ) {ι : Type*}
    (Q : Finset ι) (a : ι → ZMod L) (m : ZMod L) :
    (∑ x : ZMod L, ((∑ t ∈ Q, w (x + a t) : ℝ) : ℂ) * ZMod.stdAddChar (-(m * x))) =
      (∑ y : ZMod L, (w y : ℂ) * ZMod.stdAddChar (-(m * y))) *
        (∑ t ∈ Q, ZMod.stdAddChar (m * a t)) := by
  have ht : ∀ t : ι,
      (∑ x : ZMod L, (w (x + a t) : ℂ) * ZMod.stdAddChar (-(m * x))) =
        (∑ y : ZMod L, (w y : ℂ) * ZMod.stdAddChar (-(m * y))) *
          ZMod.stdAddChar (m * a t) := by
    intro t
    have hbij : (∑ x : ZMod L, (w (x + a t) : ℂ) * ZMod.stdAddChar (-(m * x))) =
        ∑ y : ZMod L, (w y : ℂ) * ZMod.stdAddChar (-(m * (y - a t))) := by
      apply Finset.sum_nbij' (fun x => x + a t) (fun y => y - a t)
      · intro _ _; exact mem_univ _
      · intro _ _; exact mem_univ _
      · intro x _; exact add_sub_cancel_right x (a t)
      · intro y _; exact sub_add_cancel y (a t)
      · intro x _; rw [add_sub_cancel_right]
    rw [hbij, sum_mul]
    apply sum_congr rfl; intro y _
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2; ring
  push_cast
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [ht, ← mul_sum]
  rw [sum_mul]

lemma cyclic_sq_parseval_split {L : ℕ} [NeZero L] (w : ZMod L → ℝ) {ι : Type*}
    (Q : Finset ι) (a : ι → ZMod L) :
    (L : ℝ) * (∑ x : ZMod L, (∑ t ∈ Q, w (x + a t)) ^ 2) =
      (∑ y : ZMod L, w y) ^ 2 * (Q.card : ℝ) ^ 2 +
        ∑ m ∈ univ.erase (0 : ZMod L),
          ‖∑ y : ZMod L, (w y : ℂ) * ZMod.stdAddChar (-(m * y))‖ ^ 2 *
            ‖∑ t ∈ Q, ZMod.stdAddChar (m * a t)‖ ^ 2 := by
  rw [← plancherel_zmod (fun x => ∑ t ∈ Q, w (x + a t))]
  have hterm : ∀ m : ZMod L,
      ‖∑ x : ZMod L, ((∑ t ∈ Q, w (x + a t) : ℝ) : ℂ) * ZMod.stdAddChar (-(m * x))‖ ^ 2 =
        ‖∑ y : ZMod L, (w y : ℂ) * ZMod.stdAddChar (-(m * y))‖ ^ 2 *
          ‖∑ t ∈ Q, ZMod.stdAddChar (m * a t)‖ ^ 2 := by
    intro m
    rw [dft_shift_sum, norm_mul, mul_pow]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod L))]
  congr 1
  simp only [zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one, sum_const, nsmul_eq_mul]
  have hw : ‖(∑ y : ZMod L, (w y : ℂ))‖ ^ 2 = (∑ y : ZMod L, w y) ^ 2 := by
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hq : ‖(Q.card : ℂ)‖ ^ 2 = (Q.card : ℝ) ^ 2 := by
    rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hw, hq]

lemma family_injOn (k B : ℕ) :
    Set.InjOn (fun f : Fin k → ℕ => Finset.univ.val.map (fun j : Fin k => (j : ℕ) * B + f j))
      ↑(Fintype.piFinset (fun _ : Fin k => range B)) := by
  apply Finset.injOn_of_card_image_eq
  rw [OMA.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R1_H1_R1.card_family,
    Fintype.card_piFinset]
  simp

lemma S_factor {N : ℕ} [NeZero N] (k B : ℕ) (m : ZMod N) :
    ∑ t ∈ (Fintype.piFinset (fun _ : Fin k => range B)).image
        (fun f => Finset.univ.val.map (fun j : Fin k => (j : ℕ) * B + f j)),
      ZMod.stdAddChar (m * (((t.map (fun i : ℕ => 2 ^ i)).sum : ℕ) : ZMod N)) =
    ∏ j : Fin k, ∑ r ∈ range B,
      ZMod.stdAddChar (m * ((2 ^ ((j : ℕ) * B + r) : ℕ) : ZMod N)) := by
  rw [sum_image (fun x hx y hy h => family_injOn k B hx hy h), prod_univ_sum]
  apply sum_congr rfl
  intro f _
  have hs : ((Finset.univ.val.map (fun j : Fin k => (j : ℕ) * B + f j)).map
      (fun i : ℕ => 2 ^ i)).sum = ∑ j : Fin k, 2 ^ ((j : ℕ) * B + f j) := by
    rw [Multiset.map_map]; rfl
  rw [hs]
  push_cast
  rw [mul_sum, char_sum]

lemma S_norm_sq_factor {N : ℕ} [NeZero N] (k B : ℕ) (m : ZMod N) :
    ‖∑ t ∈ (Fintype.piFinset (fun _ : Fin k => range B)).image
        (fun f => Finset.univ.val.map (fun j : Fin k => (j : ℕ) * B + f j)),
      ZMod.stdAddChar (m * (((t.map (fun i : ℕ => 2 ^ i)).sum : ℕ) : ZMod N))‖ ^ 2 =
    ∏ j : Fin k, ‖∑ r ∈ range B,
      ZMod.stdAddChar (m * ((2 ^ ((j : ℕ) * B + r) : ℕ) : ZMod N))‖ ^ 2 := by
  rw [S_factor, norm_prod, ← Finset.prod_pow]

lemma sum_zmod_val {N : ℕ} [NeZero N] (F : ℕ → ℝ) :
    ∑ x : ZMod N, F x.val = ∑ n ∈ range N, F n := by
  apply Finset.sum_nbij' (fun x : ZMod N => x.val) (fun n => (n : ZMod N))
  · intro x _; exact mem_range.2 (ZMod.val_lt x)
  · intro n _; exact mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro n hn; exact ZMod.val_cast_of_lt (mem_range.1 hn)
  · intro x _; rfl

lemma sum_zmod_cutoff {M L : ℕ} [NeZero L] (hML : M ≤ L) (v : ℕ → ℝ) :
    (∑ x : ZMod L, if x.val < M then v x.val else 0) = ∑ j ∈ range M, v j := by
  rw [sum_zmod_val (fun n => if n < M then v n else 0)]
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_le hML
  rw [sum_range_add]
  have h1 : ∑ x ∈ range M, (if x < M then v x else 0) = ∑ x ∈ range M, v x :=
    sum_congr rfl (fun x hx => if_pos (mem_range.1 hx))
  have h2 : ∑ x ∈ range D, (if M + x < M then v (M + x) else 0) = 0 :=
    sum_eq_zero (fun x _ => if_neg (by omega))
  rw [h1, h2, add_zero]

/- ### Part 3: Unconditional lower bound on the off-diagonal `G_R` average -/

lemma crt_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a.Coprime b) (F H : ℕ → ℝ)
    (hF : ∀ x, F x = F (x % a)) (hH : ∀ x, H x = H (x % b)) :
    ∑ x ∈ range (a * b), F x * H x = (∑ x ∈ range a, F x) * ∑ y ∈ range b, H y := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  apply Finset.sum_nbij' (fun xy => (Nat.chineseRemainder h xy.1 xy.2 : ℕ))
    (fun x => (x % a, x % b))
  · intro xy _
    exact mem_range.2 (Nat.chineseRemainder_lt_mul h _ _ ha.ne' hb.ne')
  · intro x _
    exact mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ ha), mem_range.2 (Nat.mod_lt _ hb)⟩
  · intro xy hxy
    obtain ⟨h1, h2⟩ := mem_product.1 hxy
    have c := (Nat.chineseRemainder h xy.1 xy.2).2
    have e1 : (Nat.chineseRemainder h xy.1 xy.2 : ℕ) % a = xy.1 := by
      rw [c.1]; exact Nat.mod_eq_of_lt (mem_range.1 h1)
    have e2 : (Nat.chineseRemainder h xy.1 xy.2 : ℕ) % b = xy.2 := by
      rw [c.2]; exact Nat.mod_eq_of_lt (mem_range.1 h2)
    simp only [e1, e2]
  · intro x hx
    have c := (Nat.chineseRemainder h (x % a) (x % b)).2
    have m1 : (Nat.chineseRemainder h (x % a) (x % b) : ℕ) ≡ x [MOD a] :=
      c.1.trans (Nat.mod_modEq x a)
    have m2 : (Nat.chineseRemainder h (x % a) (x % b) : ℕ) ≡ x [MOD b] :=
      c.2.trans (Nat.mod_modEq x b)
    have m := (Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨m1, m2⟩
    exact Nat.ModEq.eq_of_lt_of_lt m (Nat.chineseRemainder_lt_mul h _ _ ha.ne' hb.ne')
      (mem_range.1 hx)
  · intro xy hxy
    obtain ⟨h1, h2⟩ := mem_product.1 hxy
    have c := (Nat.chineseRemainder h xy.1 xy.2).2
    have e1 : (Nat.chineseRemainder h xy.1 xy.2 : ℕ) % a = xy.1 := by
      rw [c.1]; exact Nat.mod_eq_of_lt (mem_range.1 h1)
    have e2 : (Nat.chineseRemainder h xy.1 xy.2 : ℕ) % b = xy.2 := by
      rw [c.2]; exact Nat.mod_eq_of_lt (mem_range.1 h2)
    rw [hF (Nat.chineseRemainder h xy.1 xy.2 : ℕ), hH (Nat.chineseRemainder h xy.1 xy.2 : ℕ),
      e1, e2]

lemma fp_nonneg {p : ℕ} (hp : 2 < p) (n : ℕ) :
    0 ≤ (if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2) := by
  have h : (2 : ℝ) < p := by exact_mod_cast hp
  split_ifs
  · apply div_nonneg <;> linarith
  · apply div_nonneg
    · apply mul_nonneg <;> linarith
    · positivity

lemma fp_sum {p : ℕ} (hp : 2 < p) :
    (∑ x ∈ range p,
      if p ∣ x then (p : ℝ) / ((p : ℝ) - 1) else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2) = p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have hrest : ∀ i ∈ range q,
      (if q + 1 ∣ i + 1 then ((q + 1 : ℕ) : ℝ) / (((q + 1 : ℕ) : ℝ) - 1)
       else ((q + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) - 2) / (((q + 1 : ℕ) : ℝ) - 1) ^ 2) =
      ((q + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) - 2) / (((q + 1 : ℕ) : ℝ) - 1) ^ 2 := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [if_neg]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  rw [Finset.sum_congr rfl hrest, sum_const, card_range, if_pos (dvd_zero _)]
  have hq : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  push_cast
  rw [nsmul_eq_mul]
  have e1 : (q : ℝ) + 1 - 1 = q := by ring
  have e2 : (q : ℝ) + 1 - 2 = q - 1 := by ring
  rw [e1, e2]
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma mean_prod (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ 2 < p) :
    (∑ x ∈ range (∏ p ∈ T, p),
      ∏ p ∈ T, (if p ∣ x then (p : ℝ) / ((p : ℝ) - 1)
                else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2)) =
    ∏ p ∈ T, (p : ℝ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert q T hq ih =>
    have hqT := hT q (mem_insert_self q T)
    have hT' : ∀ p ∈ T, p.Prime ∧ 2 < p := fun p hp => hT p (mem_insert_of_mem hp)
    rw [prod_insert hq, prod_insert hq]
    simp_rw [prod_insert hq]
    have hpos : 0 < ∏ p ∈ T, p := prod_pos fun p hp => (hT' p hp).1.pos
    have hcop : q.Coprime (∏ p ∈ T, p) := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes hqT.1 (hT' p hp).1).2 (fun h => hq (h ▸ hp))
    rw [crt_sum hqT.1.pos hpos hcop
      (fun x => if q ∣ x then (q : ℝ) / ((q : ℝ) - 1) else (q : ℝ) * ((q : ℝ) - 2) / ((q : ℝ) - 1) ^ 2)
      (fun x => ∏ p ∈ T, (if p ∣ x then (p : ℝ) / ((p : ℝ) - 1) else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2))]
    · rw [fp_sum hqT.2, ih hT']
    · intro x
      simp only [Nat.dvd_mod_iff (dvd_refl q)]
    · intro x
      apply prod_congr rfl
      intro p hp
      simp only [Nat.dvd_mod_iff (dvd_prod_of_mem (fun p : ℕ => p) hp)]

lemma dvd_dist_iff {p N : ℕ} [NeZero N] (hp : p ∣ N) (a b : ℕ) :
    p ∣ Nat.dist a b ↔ p ∣ (((a : ZMod N) - (b : ZMod N)).val) := by
  have e1 : p ∣ (((a : ZMod N) - (b : ZMod N)).val) ↔
      ((((a : ZMod N) - (b : ZMod N)).val : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).symm
  have e2 : ((((a : ZMod N) - (b : ZMod N)).val : ℕ) : ZMod p) =
      ZMod.castHom hp (ZMod p) ((a : ZMod N) - (b : ZMod N)) := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [e1, e2, map_sub, map_natCast, map_natCast, sub_eq_zero, ZMod.natCast_eq_natCast_iff]
  rcases le_total a b with h | h
  · rw [Nat.dist_eq_sub_of_le h, Nat.modEq_iff_dvd' h]
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le h, ← Nat.modEq_iff_dvd' h]
    exact ⟨fun h' => h'.symm, fun h' => h'.symm⟩

lemma fourier_lower_bound {N : ℕ} [NeZero N] (g : ZMod N → ℝ) (hg : ∀ x, 0 ≤ g x)
    {ι : Type*} (S : Finset ι) (a : ι → ZMod N) (Mx : ℝ)
    (hM : ∀ m : ZMod N, m ≠ 0 → ‖∑ t ∈ S, ZMod.stdAddChar (m * a t)‖ ≤ Mx) :
    (∑ x, g x) / N * (S.card : ℝ) ^ 2 - (∑ x, g x) * Mx ^ 2 ≤
      ∑ t ∈ S, ∑ u ∈ S, g (a t - a u) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set gh : ZMod N → ℂ := fun m => ∑ x, (g x : ℂ) * ZMod.stdAddChar (-(m * x))
  set Sm : ZMod N → ℂ := fun m => ∑ t ∈ S, ZMod.stdAddChar (m * a t)
  have inv : ∀ y, (N : ℂ) * (g y : ℂ) = ∑ m, gh m * ZMod.stdAddChar (m * y) := by
    intro y
    have : ∑ m, gh m * ZMod.stdAddChar (m * y) =
        ∑ x, (g x : ℂ) * ∑ m, ZMod.stdAddChar (m * (y - x)) := by
      simp only [gh, sum_mul, mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro x _
      apply sum_congr rfl; intro m _
      rw [mul_assoc, ← AddChar.map_add_eq_mul]
      congr 2; ring
    rw [this]
    simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), sub_eq_zero]
    simp only [ZMod.card]
    have hx : ∀ x, (g x : ℂ) * ((if y = x then N else 0 : ℕ) : ℂ) =
        if y = x then (g x : ℂ) * N else 0 := by
      intro x; split_ifs <;> simp
    rw [sum_congr rfl (fun x _ => hx x), Finset.sum_ite_eq]
    simp only [mem_univ, if_true]
    ring
  have key : (N : ℂ) * ((∑ t ∈ S, ∑ u ∈ S, g (a t - a u) : ℝ) : ℂ) =
      ∑ m, gh m * (Sm m * Sm (-m)) := by
    calc (N : ℂ) * ((∑ t ∈ S, ∑ u ∈ S, g (a t - a u) : ℝ) : ℂ)
        = ∑ t ∈ S, ∑ u ∈ S, (N : ℂ) * (g (a t - a u) : ℂ) := by
          push_cast; rw [mul_sum]; simp_rw [mul_sum]
      _ = ∑ t ∈ S, ∑ u ∈ S, ∑ m, gh m *
            (ZMod.stdAddChar (m * a t) * ZMod.stdAddChar (-m * a u)) := by
          apply sum_congr rfl; intro t _
          apply sum_congr rfl; intro u _
          rw [inv]
          apply sum_congr rfl; intro m _
          rw [← AddChar.map_add_eq_mul]
          congr 2; ring
      _ = ∑ t ∈ S, ∑ m, ∑ u ∈ S, gh m *
            (ZMod.stdAddChar (m * a t) * ZMod.stdAddChar (-m * a u)) := by
          apply sum_congr rfl; intro t _
          exact Finset.sum_comm
      _ = ∑ m, ∑ t ∈ S, ∑ u ∈ S, gh m *
            (ZMod.stdAddChar (m * a t) * ZMod.stdAddChar (-m * a u)) := Finset.sum_comm
      _ = ∑ m, gh m * (Sm m * Sm (-m)) := by
          apply sum_congr rfl; intro m _
          simp only [Sm]
          rw [sum_mul_sum, mul_sum]
          simp_rw [mul_sum]
  have h0 : gh 0 * (Sm 0 * Sm (-0)) = (((∑ x, g x) * (S.card : ℝ) ^ 2 : ℝ) : ℂ) := by
    simp only [gh, Sm, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one, sum_const,
      nsmul_eq_mul]
    push_cast; ring
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod N)), h0] at key
  set E := ∑ m ∈ univ.erase (0 : ZMod N), gh m * (Sm m * Sm (-m))
  have hgh : ∀ m, ‖gh m‖ ≤ ∑ x, g x := by
    intro m
    calc ‖gh m‖ ≤ ∑ x, ‖(g x : ℂ) * ZMod.stdAddChar (-(m * x))‖ := norm_sum_le _ _
      _ = ∑ x, g x := by
        apply sum_congr rfl; intro x _
        rw [norm_mul, norm_stdAddChar, mul_one, Complex.norm_real, Real.norm_of_nonneg (hg x)]
  have hE : ‖E‖ ≤ N * ((∑ x, g x) * Mx ^ 2) := by
    calc ‖E‖ ≤ ∑ m ∈ univ.erase (0 : ZMod N), ‖gh m * (Sm m * Sm (-m))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ univ.erase (0 : ZMod N), (∑ x, g x) * Mx ^ 2 := by
        apply sum_le_sum; intro m hm
        have hm0 : m ≠ 0 := ne_of_mem_erase hm
        have h1 := hM m hm0
        have h2 := hM (-m) (neg_ne_zero.2 hm0)
        have hMx : 0 ≤ Mx := le_trans (norm_nonneg _) h1
        rw [norm_mul, norm_mul]
        have hs0 : 0 ≤ ∑ x, g x := sum_nonneg fun x _ => hg x
        calc ‖gh m‖ * (‖Sm m‖ * ‖Sm (-m)‖) ≤ (∑ x, g x) * (Mx * Mx) :=
              mul_le_mul (hgh m) (mul_le_mul h1 h2 (norm_nonneg _) hMx)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hs0
          _ = (∑ x, g x) * Mx ^ 2 := by ring
      _ = ((univ.erase (0 : ZMod N)).card : ℝ) * ((∑ x, g x) * Mx ^ 2) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ N * ((∑ x, g x) * Mx ^ 2) := by
        apply mul_le_mul_of_nonneg_right _
          (mul_nonneg (sum_nonneg fun x _ => hg x) (sq_nonneg _))
        have : (univ.erase (0 : ZMod N)).card ≤ N := by
          rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]; omega
        exact_mod_cast this
  set Lsum := ∑ t ∈ S, ∑ u ∈ S, g (a t - a u)
  have hre : (N : ℝ) * Lsum = (∑ x, g x) * (S.card : ℝ) ^ 2 + E.re := by
    have hk := congrArg Complex.re key
    have e1 : ((N : ℂ) * ((Lsum : ℝ) : ℂ)).re = (N : ℝ) * Lsum := by simp
    have e2 : ((((∑ x, g x) * (S.card : ℝ) ^ 2 : ℝ) : ℂ) + E).re =
        (∑ x, g x) * (S.card : ℝ) ^ 2 + E.re := by rw [Complex.add_re, Complex.ofReal_re]
    rw [e1, e2] at hk
    exact hk
  have hEre : -‖E‖ ≤ E.re := by
    have := Complex.re_le_norm (-E)
    simp only [Complex.neg_re, norm_neg] at this
    linarith
  have : (N : ℝ) * ((∑ x, g x) / N * (S.card : ℝ) ^ 2 - (∑ x, g x) * Mx ^ 2) ≤ (N : ℝ) * Lsum := by
    rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hN.ne']
    linarith
  exact le_of_mul_le_mul_left this hN

lemma norm_one_add_lt {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) : ‖1 + z‖ < 2 := by
  have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  have hn2 : ‖1 + z‖ ^ 2 = 2 + 2 * z.re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; nlinarith
  by_contra hc
  push Not at hc
  have h4 : (4 : ℝ) ≤ ‖1 + z‖ ^ 2 := by nlinarith [norm_nonneg (1 + z)]
  have hre : z.re = 1 := by
    have : z.re ≤ 1 := by nlinarith [sq_nonneg z.im]
    linarith
  have him : z.im = 0 := by nlinarith
  exact h1 (Complex.ext (by simp [hre]) (by simp [him]))

lemma pair_strict {N : ℕ} [NeZero N] {y : ZMod N} (hy : y ≠ 0) :
    ‖ZMod.stdAddChar y + ZMod.stdAddChar (2 * y)‖ < 2 := by
  have e : ZMod.stdAddChar (2 * y) = ZMod.stdAddChar y * ZMod.stdAddChar y := by
    rw [two_mul, AddChar.map_add_eq_mul]
  rw [e, show ZMod.stdAddChar y + ZMod.stdAddChar y * ZMod.stdAddChar y =
    ZMod.stdAddChar y * (1 + ZMod.stdAddChar y) by ring, norm_mul, norm_stdAddChar, one_mul]
  apply norm_one_add_lt (norm_stdAddChar y)
  intro h
  apply hy
  apply ZMod.injective_stdAddChar
  rw [h, AddChar.map_zero_eq_one]

lemma pair_bound (N : ℕ) [NeZero N] : ∃ l : ℝ, 0 ≤ l ∧ l < 1 ∧
    ∀ y : ZMod N, y ≠ 0 → ‖ZMod.stdAddChar y + ZMod.stdAddChar (2 * y)‖ ≤ 2 * l := by
  by_cases hne : (univ.filter (fun y : ZMod N => y ≠ 0)).Nonempty
  · obtain ⟨y₀, hy₀, hmax⟩ := exists_max_image _
      (fun y : ZMod N => ‖ZMod.stdAddChar y + ZMod.stdAddChar (2 * y)‖) hne
    have hy₀' : y₀ ≠ 0 := (mem_filter.1 hy₀).2
    refine ⟨‖ZMod.stdAddChar y₀ + ZMod.stdAddChar (2 * y₀)‖ / 2, by positivity, ?_, ?_⟩
    · have := pair_strict hy₀'; linarith
    · intro y hy
      have := hmax y (mem_filter.2 ⟨mem_univ _, hy⟩)
      linarith
  · refine ⟨0, le_rfl, one_pos, ?_⟩
    intro y hy
    exact absurd ⟨y, mem_filter.2 ⟨mem_univ _, hy⟩⟩ hne

lemma block_bound {N : ℕ} [NeZero N] {l : ℝ} (hl0 : 0 ≤ l)
    (hl : ∀ y : ZMod N, y ≠ 0 → ‖ZMod.stdAddChar y + ZMod.stdAddChar (2 * y)‖ ≤ 2 * l)
    (hu : IsUnit (2 : ZMod N)) :
    ∀ B : ℕ, ∀ y : ZMod N, y ≠ 0 → ‖∑ i ∈ range B, ZMod.stdAddChar (y * 2 ^ i)‖ ≤ l * B + 2 := by
  intro B
  induction B using Nat.strong_induction_on with
  | _ B ih =>
    intro y hy
    match B, ih with
    | 0, _ => simp
    | 1, _ =>
      simp only [range_one, sum_singleton, pow_zero, mul_one, norm_stdAddChar]
      push_cast; linarith
    | n + 2, ih =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hy4 : y * 4 ≠ 0 := by
        have h4 : IsUnit (4 : ZMod N) := by
          rw [show (4 : ZMod N) = 2 * 2 by norm_num]; exact hu.mul hu
        intro h; exact hy (h4.mul_left_eq_zero.1 h)
      have hrec := ih n (by omega) (y * 4) hy4
      have e : ∀ i ∈ range n, ZMod.stdAddChar (y * 2 ^ (i + 1 + 1)) =
          ZMod.stdAddChar (y * 4 * 2 ^ i) := by
        intro i _; congr 1; rw [pow_succ, pow_succ]; ring
      rw [Finset.sum_congr rfl e]
      have hp := hl y hy
      have e2 : ZMod.stdAddChar (y * 2 ^ (0 + 1)) + ZMod.stdAddChar (y * 2 ^ 0) =
          ZMod.stdAddChar y + ZMod.stdAddChar (2 * y) := by
        simp only [zero_add, pow_one, pow_zero, mul_one]; rw [mul_comm y 2]; ring
      calc ‖∑ i ∈ range n, ZMod.stdAddChar (y * 4 * 2 ^ i) + ZMod.stdAddChar (y * 2 ^ (0 + 1)) +
            ZMod.stdAddChar (y * 2 ^ 0)‖
          ≤ ‖∑ i ∈ range n, ZMod.stdAddChar (y * 4 * 2 ^ i)‖ +
            ‖ZMod.stdAddChar (y * 2 ^ (0 + 1)) + ZMod.stdAddChar (y * 2 ^ 0)‖ := by
            rw [add_assoc]; exact norm_add_le _ _
        _ ≤ (l * n + 2) + 2 * l := by rw [e2]; exact add_le_add hrec hp
        _ = l * ((n + 2 : ℕ) : ℝ) + 2 := by push_cast; ring

/-- Unconditional lower bound on the off-diagonal average of `G_R` over `Q(k, B)`:
for every `R` and `δ > 0`, for all `k ≥ k₁` and all `B ≥ B₀(k)`, the off-diagonal
sum is at least `(1 - δ) * |Q|²`. -/
lemma singular_series_lower (R : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k → ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ B : ℕ, B₀ ≤ B →
      let Q : Finset (Multiset ℕ) := (Fintype.piFinset (fun _ : Fin k => range B)).image
        (fun f => Finset.univ.val.map (fun j : Fin k => (j : ℕ) * B + f j))
      let s : Multiset ℕ → ℕ := fun t => (t.map (fun i : ℕ => 2 ^ i)).sum
      let G : ℕ → ℝ := fun d =>
        ∏ p ∈ (range (R + 1)).filter (fun p => p.Prime ∧ 2 < p),
          (if p ∣ d then (p : ℝ) / ((p : ℝ) - 1) else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2)
      (1 - δ) * (Q.card : ℝ) ^ 2 ≤ ∑ t ∈ Q, ∑ u ∈ Q.erase t, G (Nat.dist (s t) (s u)) := by
  set T : Finset ℕ := (range (R + 1)).filter (fun p => p.Prime ∧ 2 < p)
  have hT : ∀ p ∈ T, p.Prime ∧ 2 < p := fun p hp => (mem_filter.1 hp).2
  set P : ℕ := ∏ p ∈ T, p
  have hPpos : 0 < P := prod_pos fun p hp => (hT p hp).1.pos
  have : NeZero P := ⟨hPpos.ne'⟩
  have hPposR : (0 : ℝ) < P := by exact_mod_cast hPpos
  set G : ℕ → ℝ := fun d =>
    ∏ p ∈ T, (if p ∣ d then (p : ℝ) / ((p : ℝ) - 1)
              else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2)
  have hG0_nonneg : ∀ d, 0 ≤ G d := fun d =>
    prod_nonneg fun p hp => fp_nonneg (hT p hp).2 d
  have hmean : ∑ x : ZMod P, G x.val = (P : ℝ) := by
    rw [sum_zmod_val G]
    dsimp [G, P]
    rw [mean_prod T hT]
    push_cast; rfl
  have hdist : ∀ a b : ℕ, G (Nat.dist a b) = G (((a : ZMod P) - (b : ZMod P)).val) := by
    intro a b
    dsimp [G]
    apply prod_congr rfl; intro p hp
    simp only [dvd_dist_iff (N := P) (dvd_prod_of_mem (fun p : ℕ => p) hp) a b]
  have hu : IsUnit (2 : ZMod P) := by
    have hcop : Nat.Coprime 2 P := by
      apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes Nat.prime_two (hT p hp).1).2 (by have := (hT p hp).2; omega)
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 P).2 hcop
  obtain ⟨l, hl0, hl1, hl⟩ := pair_bound P
  have hμ0 : 0 ≤ (1 + l) / 2 := by linarith
  have hμ1 : (1 + l) / 2 < 1 := by linarith
  have hμ2 : ((1 + l) / 2) ^ 2 < 1 := by nlinarith
  obtain ⟨k', hk'⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hδ) hPposR) hμ2
  refine ⟨max k' 1, ?_⟩
  intro k hk
  have hk_k' : k' ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hμk : (((1 + l) / 2) ^ 2) ^ k ≤ (δ / 2) / P :=
    le_trans (pow_le_pow_of_le_one (sq_nonneg _) hμ2.le hk_k') hk'.le
  set B₀ : ℕ := max (⌈4 / (1 - l)⌉₊ + 1) (⌈2 * G 0 / δ⌉₊ + 1)
  refine ⟨B₀, le_trans (Nat.le_add_left 1 _) (le_max_left _ _), ?_⟩
  intro B hB
  dsimp only
  have hB1 : ⌈4 / (1 - l)⌉₊ + 1 ≤ B := le_trans (le_max_left _ _) hB
  have hB2 : ⌈2 * G 0 / δ⌉₊ + 1 ≤ B := le_trans (le_max_right _ _) hB
  have hB_pos : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hBl : l * B + 2 ≤ (1 + l) / 2 * B := by
    have c1 : 4 / (1 - l) ≤ (⌈4 / (1 - l)⌉₊ : ℝ) := Nat.le_ceil _
    have c2 : ((⌈4 / (1 - l)⌉₊ : ℕ) : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr (by omega)
    rw [div_le_iff₀ (by linarith)] at c1
    nlinarith
  set Q : Finset (Multiset ℕ) := (Fintype.piFinset (fun _ : Fin k => range B)).image
    (fun f => Finset.univ.val.map (fun j : Fin k => (j : ℕ) * B + f j)) with hQdef
  set s : Multiset ℕ → ℕ := fun t => (t.map (fun i : ℕ => 2 ^ i)).sum
  have hcard : (Q.card : ℝ) = (B : ℝ) ^ k := by
    rw [hQdef, OMA.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R1_H1_R1.card_family]
    push_cast; rfl
  have hM : ∀ m : ZMod P, m ≠ 0 →
      ‖∑ t ∈ Q, ZMod.stdAddChar (m * ((s t : ℕ) : ZMod P))‖ ≤ (l * B + 2) ^ k := by
    intro m hm
    rw [hQdef, S_factor, norm_prod]
    calc ∏ j : Fin k, ‖∑ r ∈ range B, ZMod.stdAddChar (m * ((2 ^ ((j : ℕ) * B + r) : ℕ) : ZMod P))‖
        ≤ ∏ _j : Fin k, (l * B + 2) := by
          apply prod_le_prod (fun j _ => norm_nonneg _)
          intro j _
          have heq : ∀ r ∈ range B,
              ZMod.stdAddChar (m * ((2 ^ ((j : ℕ) * B + r) : ℕ) : ZMod P)) =
                ZMod.stdAddChar ((m * 2 ^ ((j : ℕ) * B)) * 2 ^ r) := by
            intro r _; congr 1; push_cast; rw [pow_add]; ring
          rw [sum_congr rfl heq]
          apply block_bound hl0 hl hu B
          intro h0
          exact hm ((hu.pow _).mul_left_eq_zero.1 h0)
      _ = (l * B + 2) ^ k := by simp
  have hF := fourier_lower_bound (fun x : ZMod P => G x.val) (fun x => hG0_nonneg _) Q
    (fun t => ((s t : ℕ) : ZMod P)) ((l * B + 2) ^ k) hM
  rw [hmean, hcard, div_self hPposR.ne', one_mul] at hF
  have hfull : ∑ t ∈ Q, ∑ u ∈ Q, G (Nat.dist (s t) (s u)) =
      ∑ t ∈ Q, ∑ u ∈ Q, (fun x : ZMod P => G x.val) (((s t : ℕ) : ZMod P) - ((s u : ℕ) : ZMod P)) := by
    apply sum_congr rfl; intro t _
    apply sum_congr rfl; intro u _
    exact hdist _ _
  have hsplit : ∑ t ∈ Q, ∑ u ∈ Q, G (Nat.dist (s t) (s u)) =
      (Q.card : ℝ) * G 0 + ∑ t ∈ Q, ∑ u ∈ Q.erase t, G (Nat.dist (s t) (s u)) := by
    have h1 : ∀ t ∈ Q, ∑ u ∈ Q, G (Nat.dist (s t) (s u)) =
        G 0 + ∑ u ∈ Q.erase t, G (Nat.dist (s t) (s u)) := by
      intro t ht
      rw [← Finset.add_sum_erase _ _ ht, Nat.dist_self]
    rw [sum_congr rfl h1, sum_add_distrib, sum_const, nsmul_eq_mul]
  have hpowle : (l * B + 2) ^ k ≤ ((1 + l) / 2 * B) ^ k :=
    pow_le_pow_left₀ (by positivity) hBl k
  have hsq : ((l * B + 2) ^ k) ^ 2 ≤ (((1 + l) / 2) ^ 2) ^ k * ((B : ℝ) ^ k) ^ 2 := by
    calc ((l * B + 2) ^ k) ^ 2 ≤ (((1 + l) / 2 * B) ^ k) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hpowle 2
      _ = (((1 + l) / 2) ^ 2) ^ k * ((B : ℝ) ^ k) ^ 2 := by
          rw [mul_pow, mul_pow, pow_right_comm ((1 + l) / 2) k 2]
  have herr : (P : ℝ) * ((l * B + 2) ^ k) ^ 2 ≤ (δ / 2) * ((B : ℝ) ^ k) ^ 2 := by
    calc (P : ℝ) * ((l * B + 2) ^ k) ^ 2
        ≤ (P : ℝ) * ((((1 + l) / 2) ^ 2) ^ k * ((B : ℝ) ^ k) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hPposR.le
      _ = ((P : ℝ) * (((1 + l) / 2) ^ 2) ^ k) * ((B : ℝ) ^ k) ^ 2 := by ring
      _ ≤ (δ / 2) * ((B : ℝ) ^ k) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          rw [le_div_iff₀ hPposR] at hμk
          linarith
  have hdiag : (B : ℝ) ^ k * G 0 ≤ (δ / 2) * ((B : ℝ) ^ k) ^ 2 := by
    have c1 : 2 * G 0 / δ ≤ (⌈2 * G 0 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have c2 : ((⌈2 * G 0 / δ⌉₊ : ℕ) : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr (by omega)
    rw [div_le_iff₀ hδ] at c1
    have hGB : G 0 ≤ (δ / 2) * (B : ℝ) := by nlinarith
    have hBBk : (B : ℝ) ≤ (B : ℝ) ^ k := by
      simpa using pow_le_pow_right₀ hB_pos hk1
    have hGBk : G 0 ≤ (δ / 2) * (B : ℝ) ^ k := by
      calc G 0 ≤ (δ / 2) * (B : ℝ) := hGB
        _ ≤ (δ / 2) * (B : ℝ) ^ k := mul_le_mul_of_nonneg_left hBBk (by positivity)
    calc (B : ℝ) ^ k * G 0 ≤ (B : ℝ) ^ k * ((δ / 2) * (B : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hGBk (pow_nonneg (by positivity) k)
      _ = (δ / 2) * ((B : ℝ) ^ k) ^ 2 := by ring
  rw [← hfull, hsplit, hcard] at hF
  rw [hcard]
  linarith

/- ### Part 4: Combining `H1`, `H2`, and the unconditional `G_R` lower bound -/

/-- Abstract combination step parameterized over `[NeZero L]` so `ZMod L` never
triggers reducible unfolding of `Fin (_ + 1)` during elaboration. -/
lemma combine_analytic_cyclic {N k B M L : ℕ} [NeZero L]
    (hML : M < L) (hL_pos : 0 < L)
    (v : ℕ → ℝ) (hv0 : ∀ j, 0 ≤ v j)
    {δ₁ ε₂ : ℝ}
    (hv_sum : ∑ j ∈ range M, v j ≤ (1 + δ₁) * (M : ℝ))
    (hM2_le : (M : ℝ) ^ 2 ≤ (L : ℝ) * (N : ℝ))
    (hspec :
      (∑ m ∈ univ.erase (0 : ZMod L),
        ‖∑ x : ZMod L,
            ((if x.val < M then v x.val else 0 : ℝ) : ℂ) *
              ZMod.stdAddChar (-(m * x))‖ ^ 2 *
          ∏ j : Fin k, ‖∑ r ∈ range B,
            ZMod.stdAddChar (m * ((2 ^ ((j : ℕ) * B + r) : ℕ) : ZMod L))‖ ^ 2) ≤
        ε₂ * (L : ℝ) * (N : ℝ) * (((B ^ k : ℕ) : ℝ)) ^ 2)
    (hdM : ∀ t ∈ (Fintype.piFinset (fun _ : Fin k => range B)).image
        (fun f => Finset.univ.val.map (fun j : Fin k => (j : ℕ) * B + f j)),
      ∀ u ∈ (Fintype.piFinset (fun _ : Fin k => range B)).image
        (fun f => Finset.univ.val.map (fun j : Fin k => (j : ℕ) * B + f j)),
      N + Nat.dist ((t.map (fun i : ℕ => 2 ^ i)).sum) ((u.map (fun i : ℕ => 2 ^ i)).sum) ≤ M) :
    let Q : Finset (Multiset ℕ) := (Fintype.piFinset (fun _ : Fin k => range B)).image
      (fun f => Finset.univ.val.map (fun j : Fin k => (j : ℕ) * B + f j))
    let s : Multiset ℕ → ℕ := fun t => (t.map (fun i : ℕ => 2 ^ i)).sum
    (∑ t ∈ Q, ∑ u ∈ Q.erase t, ∑ j ∈ range N, v j * v (j + Nat.dist (s t) (s u))) ≤
      ((1 + δ₁) ^ 2 + ε₂) * (N : ℝ) * (Q.card : ℝ) ^ 2 := by
  dsimp only
  set Q : Finset (Multiset ℕ) := (Fintype.piFinset (fun _ : Fin k => range B)).image
    (fun f => Finset.univ.val.map (fun j : Fin k => (j : ℕ) * B + f j)) with hQdef
  set s : Multiset ℕ → ℕ := fun t => (t.map (fun i : ℕ => 2 ^ i)).sum
  have hcyc := corr_le_cyclic_sq (L := L) hML v hv0 Q s hdM
  have hpars := cyclic_sq_parseval_split
    (fun z : ZMod L => if z.val < M then v z.val else 0) Q (fun t => (s t : ZMod L))
  have hfact :
      (∑ m ∈ univ.erase (0 : ZMod L),
        ‖∑ y : ZMod L,
            ((if y.val < M then v y.val else 0 : ℝ) : ℂ) * ZMod.stdAddChar (-(m * y))‖ ^ 2 *
          ‖∑ t ∈ Q, ZMod.stdAddChar (m * (s t : ZMod L))‖ ^ 2) =
      ∑ m ∈ univ.erase (0 : ZMod L),
        ‖∑ x : ZMod L,
            ((if x.val < M then v x.val else 0 : ℝ) : ℂ) * ZMod.stdAddChar (-(m * x))‖ ^ 2 *
          ∏ j : Fin k, ‖∑ r ∈ range B,
            ZMod.stdAddChar (m * ((2 ^ ((j : ℕ) * B + r) : ℕ) : ZMod L))‖ ^ 2 := by
    apply sum_congr rfl; intro m _
    rw [hQdef, S_norm_sq_factor]
  rw [hfact] at hpars
  have hcard : (Q.card : ℝ) = ((B ^ k : ℕ) : ℝ) := by
    rw [hQdef, OMA.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R1_H1_R1.card_family]
  rw [← hcard] at hspec
  have hwy_eq : (∑ y : ZMod L, if y.val < M then v y.val else 0) = ∑ j ∈ range M, v j :=
    sum_zmod_cutoff hML.le v
  have hwy_nonneg : 0 ≤ ∑ y : ZMod L, if y.val < M then v y.val else 0 := by
    rw [hwy_eq]; exact sum_nonneg fun j _ => hv0 j
  have hwy_le : (∑ y : ZMod L, if y.val < M then v y.val else 0) ≤ (1 + δ₁) * (M : ℝ) := by
    rw [hwy_eq]; exact hv_sum
  have h0_mode : (∑ y : ZMod L, if y.val < M then v y.val else 0) ^ 2 * (Q.card : ℝ) ^ 2 ≤
      (1 + δ₁) ^ 2 * (L : ℝ) * (N : ℝ) * (Q.card : ℝ) ^ 2 := by
    have hsq1 : (∑ y : ZMod L, if y.val < M then v y.val else 0) ^ 2 ≤ ((1 + δ₁) * (M : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hwy_nonneg hwy_le 2
    have hsq2 : ((1 + δ₁) * (M : ℝ)) ^ 2 ≤ (1 + δ₁) ^ 2 * ((L : ℝ) * (N : ℝ)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hM2_le (sq_nonneg _)
    calc (∑ y : ZMod L, if y.val < M then v y.val else 0) ^ 2 * (Q.card : ℝ) ^ 2
        ≤ ((1 + δ₁) ^ 2 * ((L : ℝ) * (N : ℝ))) * (Q.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_trans hsq1 hsq2) (sq_nonneg _)
      _ = (1 + δ₁) ^ 2 * (L : ℝ) * (N : ℝ) * (Q.card : ℝ) ^ 2 := by ring
  have hL_posR : (0 : ℝ) < L := by exact_mod_cast hL_pos
  have hL_cyc :
      (L : ℝ) * (∑ x : ZMod L,
          (∑ t ∈ Q, if (x + (s t : ZMod L)).val < M then v (x + (s t : ZMod L)).val else 0) ^ 2) ≤
        (L : ℝ) * (((1 + δ₁) ^ 2 + ε₂) * (N : ℝ) * (Q.card : ℝ) ^ 2) := by
    have hsum_le := add_le_add h0_mode hspec
    linarith [hpars]
  exact le_trans hcyc (le_of_mul_le_mul_left hL_cyc hL_posR)

theorem main : H1 → H2 → OMA.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R1_H1_R1.H1 := by
  intro hPNT hSpec
  unfold OMA.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R1_H1_R1.H1
  unfold H1 at hPNT
  unfold H2 at hSpec
  dsimp only at hPNT hSpec ⊢
  intro η hη
  set η₀ : ℝ := min η (1 / 2)
  have hη₀ : 0 < η₀ := lt_min hη (by norm_num)
  have hη₀_le : η₀ ≤ η := min_le_left _ _
  have hη₀_half : η₀ ≤ 1 / 2 := min_le_right _ _
  set δ₁ : ℝ := η₀ / 8
  set ε₂ : ℝ := η₀ / 8
  set δG : ℝ := η / (2 * (1 + η))
  have hδ₁ : 0 < δ₁ := by positivity
  have hε₂ : 0 < ε₂ := by positivity
  have hδG : 0 < δG := by positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hPNT δ₁ hδ₁)
  obtain ⟨k₂, hk₂⟩ := hSpec ε₂ hε₂
  refine ⟨0, ?_⟩
  intro R _
  obtain ⟨k₁, hk₁⟩ := singular_series_lower R hδG
  refine ⟨max (max k₁ k₂) 1, ?_⟩
  intro k hk
  have hk_1 : k₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk_2 : k₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk_pos : 1 ≤ k := le_trans (le_max_right _ _) hk
  obtain ⟨B₀, _, hB₀⟩ := hk₁ k hk_1
  filter_upwards [hk₂ k hk_2, eventually_ge_atTop N₁, eventually_ge_atTop (4 ^ (k * B₀) + 1)]
    with N hN_spec hNN₁ hNB₀
  intro B hkB_le hN_le4
  have hB₀_le : B₀ ≤ B := by
    by_contra hlt
    push Not at hlt
    have hkB_le' : k * B ≤ k * B₀ := Nat.mul_le_mul_left k hlt.le
    have h4le : 4 ^ (k * B) ≤ 4 ^ (k * B₀) := Nat.pow_le_pow_right (by norm_num) hkB_le'
    omega
  have hG_low := hB₀ B hB₀_le
  dsimp only at hG_low ⊢
  have hv0 : ∀ j : ℕ, 0 ≤ (if (2 * j + 1).Prime then Real.log (2 * j + 1 : ℕ) / 2 else 0) := by
    intro j; split_ifs <;> positivity
  have hML : N + 2 ^ (k * B) < N + 3 * 2 ^ (k * B) + 1 := by omega
  have hL_pos : 0 < N + 3 * 2 ^ (k * B) + 1 := by omega
  have hv_sum :
      (∑ j ∈ range (N + 2 ^ (k * B)),
        if (2 * j + 1).Prime then Real.log (2 * j + 1 : ℕ) / 2 else 0) ≤
      (1 + δ₁) * ((N + 2 ^ (k * B) : ℕ) : ℝ) :=
    hN₁ (N + 2 ^ (k * B)) (by omega)
  have h2kB_le_N : 2 ^ (k * B) ≤ N :=
    le_trans (Nat.le_mul_of_pos_left _ hk_pos) hkB_le
  have hM2_le_LN :
      ((N + 2 ^ (k * B) : ℕ) : ℝ) ^ 2 ≤ ((N + 3 * 2 ^ (k * B) + 1 : ℕ) : ℝ) * (N : ℝ) := by
    have h2N : (2 : ℝ) ^ (k * B) ≤ (N : ℝ) := by exact_mod_cast h2kB_le_N
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h20 : (0 : ℝ) ≤ (2 : ℝ) ^ (k * B) := by positivity
    push_cast
    nlinarith
  have hdM :
      ∀ t ∈ (Fintype.piFinset (fun _ : Fin k => range B)).image
          (fun f => Finset.univ.val.map (fun j : Fin k => (j : ℕ) * B + f j)),
        ∀ u ∈ (Fintype.piFinset (fun _ : Fin k => range B)).image
          (fun f => Finset.univ.val.map (fun j : Fin k => (j : ℕ) * B + f j)),
        N + Nat.dist ((t.map (fun i : ℕ => 2 ^ i)).sum) ((u.map (fun i : ℕ => 2 ^ i)).sum) ≤
          N + 2 ^ (k * B) := by
    intro t ht u hu
    have hdist : Nat.dist ((t.map (fun i : ℕ => 2 ^ i)).sum)
        ((u.map (fun i : ℕ => 2 ^ i)).sum) < 2 ^ (k * B) :=
      nat_dist_lt (shift_lt_two_pow ht) (shift_lt_two_pow hu)
    omega
  have hcomb := combine_analytic_cyclic
    (N := N) (k := k) (B := B) (M := N + 2 ^ (k * B)) (L := N + 3 * 2 ^ (k * B) + 1)
    hML hL_pos
    (fun j => if (2 * j + 1).Prime then Real.log (2 * j + 1 : ℕ) / 2 else 0)
    hv0 hv_sum hM2_le_LN (hN_spec B hkB_le hN_le4) hdM
  dsimp only at hcomb
  set Q : Finset (Multiset ℕ) := (Fintype.piFinset (fun _ : Fin k => range B)).image
    (fun f => Finset.univ.val.map (fun j : Fin k => (j : ℕ) * B + f j))
  have hconst1 : (1 + δ₁) ^ 2 + ε₂ ≤ 1 + η / 2 := by
    have hδ₁_16 : δ₁ ≤ 1 / 16 := by dsimp [δ₁]; linarith
    have : (1 + δ₁) ^ 2 + ε₂ ≤ 1 + η₀ / 2 := by
      dsimp [δ₁, ε₂]; nlinarith
    linarith
  have hconst2 : (1 + η) * (1 - δG) + η = 1 + 3 * η / 2 := by
    have h1η : (1 : ℝ) + η ≠ 0 := by linarith
    dsimp [δG]
    field_simp
    ring
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hQ2 : (0 : ℝ) ≤ (Q.card : ℝ) ^ 2 := sq_nonneg _
  have hstep1 :
      ((1 + δ₁) ^ 2 + ε₂) * (N : ℝ) * (Q.card : ℝ) ^ 2 ≤
        ((1 + η) * (1 - δG) + η) * (N : ℝ) * (Q.card : ℝ) ^ 2 := by
    have hle : (1 + δ₁) ^ 2 + ε₂ ≤ (1 + η) * (1 - δG) + η := by linarith [hconst1, hconst2]
    calc ((1 + δ₁) ^ 2 + ε₂) * (N : ℝ) * (Q.card : ℝ) ^ 2
        = ((1 + δ₁) ^ 2 + ε₂) * ((N : ℝ) * (Q.card : ℝ) ^ 2) := by ring
      _ ≤ ((1 + η) * (1 - δG) + η) * ((N : ℝ) * (Q.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hle (mul_nonneg hN0 hQ2)
      _ = ((1 + η) * (1 - δG) + η) * (N : ℝ) * (Q.card : ℝ) ^ 2 := by ring
  have hstep2 : (1 + η) * (N : ℝ) * ((1 - δG) * (Q.card : ℝ) ^ 2) ≤
      (1 + η) * (N : ℝ) *
        (∑ t ∈ Q, ∑ u ∈ Q.erase t,
          (∏ p ∈ (range (R + 1)).filter (fun p => p.Prime ∧ 2 < p),
            if p ∣ Nat.dist ((t.map (fun i : ℕ => 2 ^ i)).sum) ((u.map (fun i : ℕ => 2 ^ i)).sum)
            then (p : ℝ) / ((p : ℝ) - 1)
            else (p : ℝ) * ((p : ℝ) - 2) / ((p : ℝ) - 1) ^ 2)) :=
    mul_le_mul_of_nonneg_left hG_low (by positivity)
  linarith

end OMA.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R1_H1_R1_H1_R1

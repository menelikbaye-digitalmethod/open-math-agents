import OMAStatements.S_oeis_a346949
import Mathlib

/-!
# OEIS A346949: the derangement sum of prod (1 - zeta^(j - f(j)))^(-1) over a primitive 2n-th root of unity equals ((2n-1)!!/2^n)^2

Credit: @Squee451. The proof was found with Claude (claude-fable-5-2) and Codex; the Lean text was
written by Codex.

Outline. Put m = 2n, x_j = zeta^j, and let B be the matrix with B_jk = 1/(x_j - x_k) off the diagonal and 0
on it, A_jk = 1/(1 - x_j/x_k) = -x_k B_jk; the sum is per(A). (1) For distinct numbers forming a set
U with at least three elements, the sum over cyclic permutations t of U of prod_u 1/(u - t(u)) is 0:
insert a point z into each edge u -> v of a cycle on U minus z; the weight is multiplied by 1/(u-z)
- 1/(v-z), and these telescope around the cycle. (2) Grouping permutations by their cycle supports,
only the products of n disjoint transpositions survive in per(B) and in det(B), and they all have
sign (-1)^n, so det B = (-1)^n per B and likewise for A (columns are scaled by -x_k). (3) A is a
circulant: v^(r)_j = zeta^(rj) is an eigenvector with eigenvalue lambda_r = sum_{d=1..m-1}
zeta^(-rd)/(1 - zeta^d); from 1/(1-t) + 1/(1-1/t) = 1, lambda_0 = (m-1)/2, and lambda_(r+1) -
lambda_r = sum_{d=1..m-1} zeta^(-(r+1)d) = -1, so lambda_r = (m-1)/2 - r. (4) det A = prod_r
((2n-1)/2 - r) = (-1)^n ((2n-1)!!/2^n)^2, hence per A = ((2n-1)!!/2^n)^2.
-/

open OMA.S_oeis_a346949

namespace OMA.A346949Proof

lemma derangementSum_eq_permanent (n : ℕ) (ζ : ℂ) :
    derangementSum n ζ = Matrix.permanent
      (Matrix.of fun j k : Fin (2 * n) => (1 - ζ ^ ((k.val : ℤ) - (j.val : ℤ)))⁻¹) := by
  classical
  unfold derangementSum Matrix.permanent
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f hf
  split_ifs with h
  · rfl
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have hj' : f j = j := not_not.mp hj
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hj']

lemma entry_eq_div {ζ : ℂ} (hζ : ζ ≠ 0) (j k : ℕ) :
    (1 - ζ ^ ((j : ℤ) - (k : ℤ)))⁻¹ = ζ ^ k / (ζ ^ k - ζ ^ j) := by
  rw [zpow_sub₀ hζ, zpow_natCast, zpow_natCast]
  rw [one_sub_div (pow_ne_zero _ hζ), inv_div]

lemma derangementSum_eq_cauchy_permanent (n : ℕ) (ζ : ℂ) (hζ : ζ ≠ 0) :
    derangementSum n ζ = Matrix.permanent
      (Matrix.of fun j k : Fin (2 * n) => ζ ^ k.val / (ζ ^ k.val - ζ ^ j.val)) := by
  rw [derangementSum_eq_permanent, ← Matrix.permanent_transpose]
  congr 1
  ext j k
  exact entry_eq_div hζ j.val k.val

lemma root_coordinates_injective {m : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    Function.Injective (fun j : Fin m => ζ ^ j.val) := by
  intro j k hjk
  apply Fin.ext
  exact hζ.pow_inj j.isLt k.isLt hjk

lemma insertion_ratio (u v z : ℂ) (hu : u ≠ z) (hv : v ≠ z) :
    (u - v) / ((u - z) * (z - v)) = (u - z)⁻¹ - (v - z)⁻¹ := by
  have huv : u - z ≠ 0 := sub_ne_zero.mpr hu
  have hvz : v - z ≠ 0 := sub_ne_zero.mpr hv
  have hzv : z - v ≠ 0 := sub_ne_zero.mpr hv.symm
  field_simp
  ring

lemma insertion_sum_zero {α : Type*} [Fintype α] (x : α → ℂ)
    (σ : Equiv.Perm α) (z : ℂ) :
    ∑ i, ((x i - z)⁻¹ - (x (σ i) - z)⁻¹) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i => (x i - z)⁻¹)]
  exact sub_self _

lemma odd_product (n : ℕ) :
    (2 * n - 1).doubleFactorial = ∏ k ∈ Finset.range n, (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
      Nat.doubleFactorial_add_one, Finset.prod_range_succ, ih]
    exact mul_comm _ _

lemma half_odd_product (n : ℕ) :
    (∏ k ∈ Finset.range n, ((k : ℂ) + 1 / 2)) =
      ((2 * n - 1).doubleFactorial : ℂ) / 2 ^ n := by
  rw [odd_product, Nat.cast_prod]
  have h : ∀ k : ℕ, (k : ℂ) + 1 / 2 = (↑(2 * k + 1) : ℂ) / 2 := by
    intro k
    push_cast
    ring
  simp_rw [h]
  rw [Finset.prod_div_distrib]
  simp

lemma eigenvalue_product (n : ℕ) :
    (∏ r : Fin (2 * n), ((((2 * n : ℕ) : ℂ) - 1) / 2 - (r.val : ℂ))) =
      (-1 : ℂ) ^ n * (((2 * n - 1).doubleFactorial : ℂ) / 2 ^ n) ^ 2 := by
  rw [← Finset.prod_range (fun r : ℕ => (((2 * n : ℕ) : ℂ) - 1) / 2 - (r : ℂ))]
  rw [show 2 * n = n + n by omega, Finset.prod_range_add]
  have hp : (∏ r ∈ Finset.range n, ((((n + n : ℕ) : ℂ) - 1) / 2 - (r : ℂ))) =
      ∏ r ∈ Finset.range n, ((r : ℂ) + 1 / 2) := by
    rw [← Finset.prod_range_reflect (fun r => (r : ℂ) + 1 / 2) n]
    apply Finset.prod_congr rfl
    intro r hr
    have hrn : r < n := Finset.mem_range.mp hr
    rw [Nat.cast_sub (by omega : r ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  rw [hp]
  have hn : (∏ r ∈ Finset.range n, ((((n + n : ℕ) : ℂ) - 1) / 2 - ((n + r : ℕ) : ℂ))) =
      (-1 : ℂ) ^ n * ∏ r ∈ Finset.range n, ((r : ℂ) + 1 / 2) := by
    have he : ∀ r : ℕ, (((n + n : ℕ) : ℂ) - 1) / 2 - ((n + r : ℕ) : ℂ) =
        (-1 : ℂ) * ((r : ℂ) + 1 / 2) := by
      intro r
      push_cast
      ring
    simp_rw [he]
    rw [Finset.prod_mul_distrib]
    simp
  rw [hn, half_odd_product]
  ring

lemma root_pow_sum {m r : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (hr : 0 < r) (hrm : r < m) : ∑ k : Fin m, (ζ ^ k.val) ^ r = 0 := by
  have hne : ζ ^ r ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) hrm
  have hp : (ζ ^ r) ^ m = 1 := by
    rw [← pow_mul, Nat.mul_comm r m, pow_mul, hζ.pow_eq_one, one_pow]
  have hgeom : ∑ k ∈ Finset.range m, (ζ ^ r) ^ k = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr hne)
    rw [geom_sum_mul, hp, sub_self]
  change (∑ k : Fin m, (fun j : ℕ => (ζ ^ j) ^ r) k.val) = 0
  rw [← Finset.sum_range (fun j : ℕ => (ζ ^ j) ^ r)]
  convert hgeom using 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [← pow_mul, ← pow_mul, Nat.mul_comm]

lemma root_add {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (i j : Fin m) : ζ ^ (i + j).val = ζ ^ i.val * ζ ^ j.val := by
  rw [Fin.val_add, ← pow_add]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hζ.pow_eq_one

lemma row_sum_constant {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (i : Fin m) :
    (∑ k : Fin m, ζ ^ k.val / (ζ ^ k.val - ζ ^ i.val)) =
      ∑ k : Fin m, ζ ^ k.val / (ζ ^ k.val - 1) := by
  rw [← Equiv.sum_comp (Equiv.addRight i)
    (fun k : Fin m => ζ ^ k.val / (ζ ^ k.val - ζ ^ i.val))]
  apply Finset.sum_congr rfl
  intro k hk
  change ζ ^ (k + i).val / (ζ ^ (k + i).val - ζ ^ i.val) = _
  rw [root_add hζ]
  have hi : ζ ^ i.val ≠ 0 := pow_ne_zero _ (hζ.ne_zero (NeZero.ne m))
  rw [show ζ ^ k.val * ζ ^ i.val - ζ ^ i.val = (ζ ^ k.val - 1) * ζ ^ i.val by ring,
    mul_div_mul_right _ _ hi]

lemma cauchy_pair {α : Type*} [DecidableEq α] (x : α → ℂ)
    (hx : Function.Injective x) (i j : α) :
    x j / (x j - x i) + x i / (x i - x j) = if i = j then 0 else 1 := by
  by_cases hij : i = j
  · simp [hij]
  · rw [if_neg hij]
    have hji : x j - x i ≠ 0 := sub_ne_zero.mpr (hx.ne (Ne.symm hij))
    have hij' : x i - x j ≠ 0 := sub_ne_zero.mpr (hx.ne hij)
    field_simp
    ring

lemma root_row_sum {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (i : Fin m) :
    (∑ k : Fin m, ζ ^ k.val / (ζ ^ k.val - ζ ^ i.val)) = ((m : ℂ) - 1) / 2 := by
  let s : ℂ := ∑ k : Fin m, ζ ^ k.val / (ζ ^ k.val - 1)
  have hrow (j : Fin m) :
      (∑ k : Fin m, ζ ^ k.val / (ζ ^ k.val - ζ ^ j.val)) = s :=
    row_sum_constant hζ j
  have htotal :
      2 * ((m : ℂ) * s) = (m : ℂ) * ((m : ℂ) - 1) := by
    calc
      2 * ((m : ℂ) * s) =
          (∑ j : Fin m, ∑ k : Fin m, ζ ^ k.val / (ζ ^ k.val - ζ ^ j.val)) +
          (∑ k : Fin m, ∑ j : Fin m, ζ ^ j.val / (ζ ^ j.val - ζ ^ k.val)) := by
        simp_rw [hrow]
        simp
        ring
      _ = ∑ j : Fin m, ∑ k : Fin m,
          (ζ ^ k.val / (ζ ^ k.val - ζ ^ j.val) +
            ζ ^ j.val / (ζ ^ j.val - ζ ^ k.val)) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
      _ = ∑ j : Fin m, ∑ k : Fin m, (if j = k then (0 : ℂ) else 1) := by
        congr 1
        ext j
        apply Finset.sum_congr rfl
        intro k hk
        exact cauchy_pair _ (root_coordinates_injective hζ) j k
      _ = (m : ℂ) * ((m : ℂ) - 1) := by
        have he (j : Fin m) : (∑ k : Fin m, if j = k then (0 : ℂ) else 1) =
            (m : ℂ) - 1 := by
          calc
            _ = ∑ k : Fin m, (1 - if j = k then (1 : ℂ) else 0) := by
              apply Finset.sum_congr rfl
              intro k hk
              split_ifs <;> norm_num
            _ = _ := by simp [Finset.sum_sub_distrib]
        simp_rw [he]
        simp
        ring
  rw [hrow]
  have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  apply (mul_left_cancel₀ hm)
  linear_combination htotal / 2

lemma root_eigenvector {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)
    (i : Fin m) (r : ℕ) (hr : r < m) :
    (∑ k : Fin m, ζ ^ k.val / (ζ ^ k.val - ζ ^ i.val) * (ζ ^ k.val) ^ r) =
      (((m : ℂ) - 1) / 2 - (r : ℂ)) * (ζ ^ i.val) ^ r := by
  induction r with
  | zero => simpa using root_row_sum hζ i
  | succ r ih =>
    have hi := ih (by omega)
    have hp := root_pow_sum hζ (by omega : 0 < r + 1) hr
    have he (k : Fin m) :
        ζ ^ k.val / (ζ ^ k.val - ζ ^ i.val) * (ζ ^ k.val) ^ (r + 1) =
          ζ ^ i.val * (ζ ^ k.val / (ζ ^ k.val - ζ ^ i.val) * (ζ ^ k.val) ^ r) +
          (if k = i then 0 else (ζ ^ k.val) ^ (r + 1)) := by
      by_cases hki : k = i
      · simp [hki]
      · rw [if_neg hki]
        have hk : ζ ^ k.val - ζ ^ i.val ≠ 0 :=
          sub_ne_zero.mpr ((root_coordinates_injective hζ).ne hki)
        rw [pow_succ]
        field_simp
        ring
    have hsum : (∑ k : Fin m, if k = i then 0 else (ζ ^ k.val) ^ (r + 1)) =
        -(ζ ^ i.val) ^ (r + 1) := by
      have hall := Finset.sum_erase_add (Finset.univ : Finset (Fin m))
        (fun k => (ζ ^ k.val) ^ (r + 1)) (Finset.mem_univ i)
      rw [hp] at hall
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [ite_true, add_zero]
      rw [Finset.sum_congr rfl (fun k hk => if_neg (Finset.ne_of_mem_erase hk))]
      exact eq_neg_of_add_eq_zero_left hall
    simp_rw [he]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hi, hsum, pow_succ]
    push_cast
    ring

lemma root_matrix_det {m : ℕ} [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) :
    Matrix.det (Matrix.of fun i k : Fin m => ζ ^ k.val / (ζ ^ k.val - ζ ^ i.val)) =
      ∏ r : Fin m, (((m : ℂ) - 1) / 2 - (r.val : ℂ)) := by
  let M : Matrix (Fin m) (Fin m) ℂ :=
    Matrix.of fun i k => ζ ^ k.val / (ζ ^ k.val - ζ ^ i.val)
  let V := Matrix.vandermonde (fun k : Fin m => ζ ^ k.val)
  let D := Matrix.diagonal (fun r : Fin m => ((m : ℂ) - 1) / 2 - (r.val : ℂ))
  have hV : V.det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (root_coordinates_injective hζ)
  have hmul : M * V = V * D := by
    ext i r
    change (∑ k : Fin m, ζ ^ k.val / (ζ ^ k.val - ζ ^ i.val) * (ζ ^ k.val) ^ r.val) = _
    rw [root_eigenvector hζ i r.val r.isLt]
    rw [Matrix.mul_diagonal]
    exact mul_comm _ _
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, mul_comm V.det] at hdet
  have hMD : M.det = D.det := mul_right_cancel₀ hV hdet
  exact hMD.trans Matrix.det_diagonal

noncomputable def edge {α : Type*} [DecidableEq α]
    (x d : α → ℂ) (c : ℂ) (i j : α) : ℂ :=
  if i = j then d i else c * (x i - x j)⁻¹

noncomputable def weight {α : Type*} [Fintype α] [DecidableEq α]
    (x d : α → ℂ) (c : ℂ) (σ : Equiv.Perm α) : ℂ :=
  ∏ i, edge x d c i (σ i)

noncomputable def total {α : Type*} [Fintype α] [DecidableEq α]
    (x d : α → ℂ) (c : ℂ) (q : ℕ) : ℂ :=
  ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℂ) ^ q * weight x d c σ

lemma insert_product {α : Type*} [Fintype α] [DecidableEq α]
    (w : Option α → Option α → ℂ) (σ : Equiv.Perm α) (i : α) :
    (∏ j : Option α, w j ((σ.optionCongr * Equiv.swap none (some i)) j)) =
      w none (some (σ i)) * w (some i) none *
        ∏ j ∈ (Finset.univ : Finset α).erase i, w (some j) (some (σ j)) := by
  rw [Fintype.prod_option, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.optionCongr_apply, Option.map_some, Option.map_none]
  rw [mul_assoc]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  have hji := Finset.ne_of_mem_erase hj
  simp [Equiv.swap_apply_of_ne_of_ne, hji]

lemma option_swap_commute {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (i : α) :
    Equiv.swap none (some (σ i)) * σ.optionCongr =
      σ.optionCongr * Equiv.swap none (some i) := by
  ext j
  cases j with
  | none => simp
  | some j =>
    by_cases hji : j = i
    · subst j
      simp
    · have hσ : σ j ≠ σ i := σ.injective.ne hji
      simp [Equiv.swap_apply_of_ne_of_ne, hji, hσ]

lemma sum_perm_option {α : Type*} [Fintype α] [DecidableEq α]
    (F : Equiv.Perm (Option α) → ℂ) :
    (∑ τ, F τ) = ∑ σ : Equiv.Perm α,
      (F σ.optionCongr + ∑ i, F (σ.optionCongr * Equiv.swap none (some i))) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeOption.symm F,
    Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [Fintype.sum_option]
  simp only [Equiv.Perm.decomposeOption_symm_apply, Equiv.swap_self]
  congr 1
  rw [← Equiv.sum_comp σ (fun i => F (Equiv.swap none (some i) * σ.optionCongr))]
  simp_rw [option_swap_commute]

lemma weight_update {α : Type*} [Fintype α] [DecidableEq α]
    (x d : α → ℂ) (c t : ℂ) (σ : Equiv.Perm α) (i : α) :
    weight x (Function.update d i t) c σ =
      (if i = σ i then t else edge x d c i (σ i)) *
        ∏ j ∈ (Finset.univ : Finset α).erase i, edge x d c j (σ j) := by
  unfold weight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · by_cases hi : i = σ i
    · simp only [edge, if_pos hi, Function.update_self]
    · simp only [edge, if_neg hi]
  · apply Finset.prod_congr rfl
    intro j hj
    simp [edge, Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma weight_update_difference {α : Type*} [Fintype α] [DecidableEq α]
    (x d : α → ℂ) (c : ℂ) (σ : Equiv.Perm α) (i : α) :
    weight x (Function.update d i 1) c σ - weight x (Function.update d i 0) c σ =
      if i = σ i then ∏ j ∈ (Finset.univ : Finset α).erase i, edge x d c j (σ j)
      else 0 := by
  rw [weight_update, weight_update]
  split_ifs <;> ring

lemma insertion_weight {α : Type*} [Fintype α] [DecidableEq α]
    (x d : Option α → ℂ) (hx : Function.Injective x) (c : ℂ)
    (σ : Equiv.Perm α) (i : α) :
    weight x d c (σ.optionCongr * Equiv.swap none (some i)) =
      c * weight (x ∘ some) (d ∘ some) c σ *
        ((x (some i) - x none)⁻¹ - (x (some (σ i)) - x none)⁻¹) +
      c ^ 2 * ((x none - x (some i))⁻¹ * (x (some i) - x none)⁻¹) *
        (weight (x ∘ some) (Function.update (d ∘ some) i 1) c σ -
          weight (x ∘ some) (Function.update (d ∘ some) i 0) c σ) := by
  rw [weight_update_difference]
  unfold weight
  rw [insert_product, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hprod : (∏ j ∈ (Finset.univ : Finset α).erase i,
      edge x d c (some j) (some (σ j))) =
      ∏ j ∈ (Finset.univ : Finset α).erase i,
        edge (x ∘ some) (d ∘ some) c j (σ j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [edge]
  rw [hprod]
  generalize (∏ j ∈ (Finset.univ : Finset α).erase i,
    edge (x ∘ some) (d ∘ some) c j (σ j)) = p
  have hi0 : x (some i) - x none ≠ 0 := sub_ne_zero.mpr (hx.ne (by simp))
  have h0i : x none - x (some i) ≠ 0 := sub_ne_zero.mpr (hx.ne (by simp))
  have hσ0 : x (some (σ i)) - x none ≠ 0 := sub_ne_zero.mpr (hx.ne (by simp))
  have h0σ : x none - x (some (σ i)) ≠ 0 := sub_ne_zero.mpr (hx.ne (by simp))
  by_cases hi : i = σ i
  · rw [if_pos hi]
    simp only [← hi, sub_self, mul_zero, zero_add, edge, reduceCtorEq,
      if_false, Function.comp_apply]
    ring
  · rw [if_neg hi]
    have hix : x (some i) - x (some (σ i)) ≠ 0 :=
      sub_ne_zero.mpr (hx.ne (by simpa using hi))
    simp only [edge, reduceCtorEq, if_false, if_neg hi,
      Function.comp_apply, mul_zero, add_zero]
    field_simp
    ring

lemma weight_option {α : Type*} [Fintype α] [DecidableEq α]
    (x d : Option α → ℂ) (c : ℂ) (σ : Equiv.Perm α) :
    weight x d c σ.optionCongr = d none * weight (x ∘ some) (d ∘ some) c σ := by
  simp [weight, Fintype.prod_option, edge]

lemma sign_insert {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (i : α) :
    (Equiv.Perm.sign (σ.optionCongr * Equiv.swap none (some i)) : ℂ) =
      -(Equiv.Perm.sign σ : ℂ) := by
  simp [Equiv.Perm.sign_mul]

lemma sign_insert_pow {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (i : α) (q : ℕ) :
    (Equiv.Perm.sign (σ.optionCongr * Equiv.swap none (some i)) : ℂ) ^ q =
      (-1 : ℂ) ^ q * (Equiv.Perm.sign σ : ℂ) ^ q := by
  rw [sign_insert, neg_pow]

lemma insertion_weight_sum {α : Type*} [Fintype α] [DecidableEq α]
    (x d : Option α → ℂ) (hx : Function.Injective x) (c : ℂ)
    (σ : Equiv.Perm α) :
    (∑ i, weight x d c (σ.optionCongr * Equiv.swap none (some i))) =
      c ^ 2 * ∑ i, ((x none - x (some i))⁻¹ * (x (some i) - x none)⁻¹) *
        (weight (x ∘ some) (Function.update (d ∘ some) i 1) c σ -
          weight (x ∘ some) (Function.update (d ∘ some) i 0) c σ) := by
  simp_rw [insertion_weight x d hx]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have htel : (∑ i, ((x (some i) - x none)⁻¹ - (x (some (σ i)) - x none)⁻¹)) = 0 := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp σ (fun i => (x (some i) - x none)⁻¹)]
    exact sub_self _
  rw [htel, mul_zero, zero_add]
  simp only [Finset.mul_sum, mul_assoc]

lemma total_option {α : Type*} [Fintype α] [DecidableEq α]
    (x d : Option α → ℂ) (hx : Function.Injective x) (c : ℂ) (q : ℕ) :
    total x d c q = d none * total (x ∘ some) (d ∘ some) c q +
      ((-1 : ℂ) ^ q * c ^ 2) *
        ∑ i, ((x none - x (some i))⁻¹ * (x (some i) - x none)⁻¹) *
          (total (x ∘ some) (Function.update (d ∘ some) i 1) c q -
            total (x ∘ some) (Function.update (d ∘ some) i 0) c q) := by
  unfold total
  rw [sum_perm_option]
  simp only [Equiv.optionCongr_sign, weight_option, sign_insert_pow]
  simp_rw [← Finset.mul_sum, insertion_weight_sum x d hx]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ hσ
    ring
  · simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    congr 1 <;>
      (rw [Finset.sum_comm]
       apply Finset.sum_congr rfl
       intro i hi
       apply Finset.sum_congr rfl
       intro σ hσ
       ring)

lemma total_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (x d : β → ℂ) (c : ℂ) (q : ℕ) :
    total x d c q = total (x ∘ e) (d ∘ e) c q := by
  unfold total
  rw [← Equiv.sum_comp (Equiv.permCongr e)
    (fun σ => (Equiv.Perm.sign σ : ℂ) ^ q * weight x d c σ)]
  apply Finset.sum_congr rfl
  intro σ hσ
  rw [Equiv.Perm.sign_permCongr]
  congr 1
  unfold weight
  rw [← Equiv.prod_comp e (fun i => edge x d c i ((Equiv.permCongr e σ) i))]
  apply Finset.prod_congr rfl
  intro i hi
  simp [edge, Equiv.permCongr_apply]

universe u

lemma total_normalized {α : Type u} [Fintype α] [hα : DecidableEq α]
    (x d : α → ℂ) (hx : Function.Injective x) (c : ℂ) (q : ℕ)
    (hc : (-1 : ℂ) ^ q * c ^ 2 = 1) : total x d c q = total x d 1 0 := by
  classical
  let P := fun (β : Type u) [Fintype β] =>
    ∀ (x d : β → ℂ), Function.Injective x → ∀ (c : ℂ) (q : ℕ),
      (-1 : ℂ) ^ q * c ^ 2 = 1 → total x d c q = total x d 1 0
  have hP : P α := by
    apply Fintype.induction_empty_option (P := P)
    · intro β γ hγ e ih x d hx c q hc
      let : Fintype β := Fintype.ofEquiv γ e.symm
      rw [total_equiv e x d c q, total_equiv e x d 1 0]
      exact ih (x ∘ e) (d ∘ e) (hx.comp e.injective) c q hc
    · intro x d hx c q hc
      simp [total, weight]
    · intro β hβ ih x d hx c q hc
      change @total (Option β) _ (Classical.decEq (Option β)) x d c q =
        @total (Option β) _ (Classical.decEq (Option β)) x d 1 0
      rw [show Classical.decEq (Option β) = @Option.instDecidableEq β (Classical.decEq β)
        from Subsingleton.elim _ _]
      rw [total_option x d hx c q, total_option x d hx 1 0]
      have hxs : Function.Injective (x ∘ some) := hx.comp (Option.some_injective β)
      simp only [pow_zero, one_pow, mul_one, hc, one_mul]
      rw [ih (x ∘ some) (d ∘ some) hxs c q hc]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih (x ∘ some) (Function.update (d ∘ some) i 1) hxs c q hc,
        ih (x ∘ some) (Function.update (d ∘ some) i 0) hxs c q hc]
  exact Eq.mpr (congrArg (fun D : DecidableEq α =>
    @total α _ D x d c q = @total α _ D x d 1 0)
    (Subsingleton.elim hα (Classical.decEq α))) (hP x d hx c q hc)

lemma total_permanent {α : Type*} [Fintype α] [DecidableEq α]
    (x d : α → ℂ) (c : ℂ) :
    total x d c 0 = (Matrix.of (edge x d c)).permanent := by
  rw [← Matrix.permanent_transpose]
  simp [total, weight, Matrix.permanent, Matrix.transpose_apply]

lemma total_determinant {α : Type*} [Fintype α] [DecidableEq α]
    (x d : α → ℂ) (c : ℂ) :
    total x d c 1 = (Matrix.of (edge x d c)).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  simp [total, weight, Matrix.transpose_apply]

lemma cauchy_permanent_det (n : ℕ) (x : Fin (2 * n) → ℂ)
    (hx : Function.Injective x) :
    (Matrix.of fun i j => (x i - x j)⁻¹).permanent =
      (-1 : ℂ) ^ n * (Matrix.of fun i j => (x i - x j)⁻¹).det := by
  have h := (total_normalized x (fun _ => 0) hx Complex.I 1 (by norm_num)).symm
  rw [total_permanent, total_determinant] at h
  have h1 : Matrix.of (edge x (fun _ => 0) 1) = Matrix.of (fun i j => (x i - x j)⁻¹) := by
    ext i j
    by_cases hij : i = j <;> simp [edge, hij]
  have hI : Matrix.of (edge x (fun _ => 0) Complex.I) =
      Complex.I • Matrix.of (fun i j => (x i - x j)⁻¹) := by
    ext i j
    by_cases hij : i = j <;> simp [edge, hij]
  rw [h1, hI, Matrix.det_smul, Fintype.card_fin, pow_mul, Complex.I_sq] at h
  exact h

lemma permanent_mul_columns {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (v : α → ℂ) :
    (Matrix.of fun i j => v j * M i j).permanent = (∏ j, v j) * M.permanent := by
  simp [Matrix.permanent, Finset.prod_mul_distrib, Finset.mul_sum]

lemma scaled_cauchy_permanent_det (n : ℕ) (x : Fin (2 * n) → ℂ)
    (hx : Function.Injective x) :
    (Matrix.of fun i j => x j / (x j - x i)).permanent =
      (-1 : ℂ) ^ n * (Matrix.of fun i j => x j / (x j - x i)).det := by
  have hM : Matrix.of (fun i j => x j / (x j - x i)) =
      Matrix.of (fun i j => (-x j) * (Matrix.of fun i j => (x i - x j)⁻¹) i j) := by
    ext i j
    change x j / (x j - x i) = -x j * (x i - x j)⁻¹
    rw [div_eq_mul_inv, show x j - x i = -(x i - x j) by ring, inv_neg]
    ring
  rw [hM, permanent_mul_columns, Matrix.det_mul_row, cauchy_permanent_det n x hx]
  ring

end OMA.A346949Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a346949.main := by
  intro n hn ζ hζ
  classical
  letI : NeZero (2 * n) := ⟨by omega⟩
  have hz : ζ ≠ 0 := hζ.ne_zero (by omega)
  rw [OMA.A346949Proof.derangementSum_eq_cauchy_permanent n ζ hz,
    OMA.A346949Proof.scaled_cauchy_permanent_det n _
      (OMA.A346949Proof.root_coordinates_injective hζ),
    OMA.A346949Proof.root_matrix_det hζ,
    OMA.A346949Proof.eigenvalue_product]
  rw [← mul_assoc, ← pow_add]
  have he : (-1 : ℂ) ^ (n + n) = 1 := by
    rw [← two_mul, pow_mul]
    norm_num
  rw [he, one_mul]

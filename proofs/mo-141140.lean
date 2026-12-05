import OMAStatements.S_mo_141140
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators OnePoint
open Filter Topology

namespace VaropoulosCounterexample

/- The order-four sign matrix and a factorization of its scaled tensor powers. -/

private abbrev Word (n : ℕ) := Fin n → Fin 4

private theorem card_word (n : ℕ) : Fintype.card (Word n) = 4 ^ n := by
  change Fintype.card (Fin n → Fin 4) = _
  simp

private def h4Int (i j : Fin 4) : ℤ := if i = j then -1 else 1
private def a4Int (t i : Fin 4) : ℤ := if t = 0 ∨ i = 0 ∨ i = t then 1 else -1
private def b4Int (t i : Fin 4) : ℤ := if t = 0 then a4Int t i else - a4Int t i

private def h4 (i j : Fin 4) : ℂ := h4Int i j
private def a4 (t i : Fin 4) : ℂ := a4Int t i
private def b4 (t i : Fin 4) : ℂ := b4Int t i

private theorem sq_h4 (i j : Fin 4) : h4 i j * h4 i j = 1 := by
  by_cases h : i = j <;> simp [h4, h4Int, h]

private theorem norm_h4 (i j : Fin 4) : ‖h4 i j‖ = 1 := by
  by_cases h : i = j <;> simp [h4, h4Int, h]

private theorem conj_h4 (i j : Fin 4) : star (h4 i j) = h4 i j := by
  by_cases h : i = j <;> simp [h4, h4Int, h]

private theorem norm_a4 (t i : Fin 4) : ‖a4 t i‖ = 1 := by
  unfold a4 a4Int
  split <;> simp

private theorem norm_b4 (t i : Fin 4) : ‖b4 t i‖ = 1 := by
  unfold b4 b4Int
  split
  · exact norm_a4 t i
  · rw [Int.cast_neg, norm_neg]
    exact norm_a4 t i

private theorem sum_h4 (i j : Fin 4) :
    ∑ t : Fin 4, h4 t i * h4 t j = if i = j then 4 else 0 := by
  have h : ∑ t : Fin 4, h4Int t i * h4Int t j = if i = j then 4 else 0 := by
    fin_cases i <;> fin_cases j <;> decide
  simpa only [Int.cast_sum, Int.cast_mul, apply_ite ((↑) : ℤ → ℂ), Int.cast_ofNat,
    Int.cast_zero, h4] using congrArg ((↑) : ℤ → ℂ) h

private theorem sum_ab4 (i j : Fin 4) :
    ∑ t : Fin 4, a4 t i * b4 t j = 2 * h4 i j := by
  have h : ∑ t : Fin 4, a4Int t i * b4Int t j = 2 * h4Int i j := by
    fin_cases i <;> fin_cases j <;> decide
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_ofNat, a4, b4, h4] using
    congrArg ((↑) : ℤ → ℂ) h

private def H {n : ℕ} (i j : Word n) : ℂ := ∏ k, h4 (i k) (j k)
private def A {n : ℕ} (t i : Word n) : ℂ := ∏ k, a4 (t k) (i k)
private def B {n : ℕ} (t i : Word n) : ℂ := ∏ k, b4 (t k) (i k)
private noncomputable def block {n : ℕ} (i j : Word n) : ℂ := H i j / (2 : ℂ) ^ n

private theorem norm_H {n : ℕ} (i j : Word n) : ‖H i j‖ = 1 := by
  simp [H, norm_prod, norm_h4]

private theorem norm_A {n : ℕ} (t i : Word n) : ‖A t i‖ = 1 := by
  simp [A, norm_prod, norm_a4]

private theorem norm_B {n : ℕ} (t i : Word n) : ‖B t i‖ = 1 := by
  simp [B, norm_prod, norm_b4]

private theorem star_H {n : ℕ} (i j : Word n) : star (H i j) = H i j := by
  simp [H, star_prod, conj_h4]

private theorem sq_H {n : ℕ} (i j : Word n) : H i j * H i j = 1 := by
  simp [H, ← Finset.prod_mul_distrib, sq_h4]

private theorem sum_product {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → Type*} [∀ i, Fintype (K i)]
    (g : (i : ι) → K i → ℂ) :
    (∑ t : (i : ι) → K i, ∏ i, g i (t i)) = ∏ i, ∑ t, g i t := by
  classical
  simpa only [Fintype.piFinset_univ] using
    (Finset.prod_univ_sum (fun i => (Finset.univ : Finset (K i))) g).symm

private theorem ortho_H {n : ℕ} (i j : Word n) :
    ∑ t : Word n, H t i * H t j = if i = j then (4 : ℂ)^n else 0 := by
  classical
  simp only [H, ← Finset.prod_mul_distrib]
  change (∑ t : Fin n → Fin 4, ∏ k, h4 (t k) (i k) * h4 (t k) (j k)) = _
  rw [sum_product (fun k t => h4 t (i k) * h4 t (j k))]
  simp only [sum_h4]
  by_cases h : i = j
  · simp [h]
  · have ⟨k, hk⟩ : ∃ k, i k ≠ j k := by
      by_contra! hh
      exact h (funext hh)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

private theorem sum_AB {n : ℕ} (i j : Word n) :
    ∑ t : Word n, A t i * B t j = (2 : ℂ)^n * H i j := by
  simp only [A, B, ← Finset.prod_mul_distrib]
  change (∑ t : Fin n → Fin 4, ∏ k, a4 (t k) (i k) * b4 (t k) (j k)) = _
  rw [sum_product (fun k t => a4 t (i k) * b4 t (j k))]
  simp [sum_ab4, Finset.prod_mul_distrib, H]

private theorem norm_block {n : ℕ} (i j : Word n) :
    ‖block i j‖ = (1 / 2 : ℝ) ^ n := by
  rw [block, norm_div, norm_H, norm_pow]
  norm_num
  rw [one_div_pow, one_div]


/- The normalized pairing takes value one on each block and is bounded on rank-one matrices. -/

private noncomputable def pair {n : ℕ} (f : Word n → Word n → ℂ) : ℂ :=
  (∑ i, ∑ j, H i j * f i j) / (8 : ℂ) ^ n

private theorem pair_block (n : ℕ) : pair (@block n) = 1 := by
  have he : (8 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [pair, block, ← mul_div_assoc, sq_H, Finset.sum_const, Finset.card_univ,
    card_word, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_iff he, one_mul]
  calc
    (4 : ℂ) ^ n * (4 ^ n * 1) / 2 ^ n = (4 * 4 : ℂ) ^ n / 2 ^ n := by
      rw [mul_pow]
      ring
    _ = (8 : ℂ) ^ n := by rw [← div_pow]; norm_num

private theorem energy {n : ℕ} (v : Word n → ℂ) :
    (∑ i, ‖∑ j, H i j * v j‖ ^ 2) = (4 : ℝ)^n * ∑ j, ‖v j‖ ^ 2 := by
  have orth (i : Word n) (j k : Word n) :
      star (H i j * v j) * (H i k * v k) =
        (H i j * H i k) * (star (v j) * v k) := by
    rw [star_mul, star_H]
    ring
  have expand (i : Word n) :
      star (∑ j, H i j * v j) * (∑ k, H i k * v k) =
        ∑ j, ∑ k, (H i j * H i k) * (star (v j) * v k) := by
    rw [star_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, orth]
  have calcC :
      (∑ i, star (∑ j, H i j * v j) * (∑ k, H i k * v k)) =
        (4 : ℂ)^n * ∑ j, star (v j) * v j := by
    calc
      _ = ∑ i, ∑ j, ∑ k, (H i j * H i k) * (star (v j) * v k) :=
        Finset.sum_congr rfl (fun i _ => expand i)
      _ = ∑ j, ∑ k, (∑ i, H i j * H i k) * (star (v j) * v k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul]
      _ = _ := by
        classical
        simp only [ortho_H, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp_rw [ite_mul, zero_mul]
        simp
  simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum] at calcC
  exact_mod_cast calcC

private theorem sqsum_bound {n : ℕ} {v : Word n → ℂ} {R : ℝ}
    (h : ∀ i, ‖v i‖ ≤ R) : ∑ i, ‖v i‖ ^ 2 ≤ (4 : ℝ)^n * R ^ 2 := by
  calc
    _ ≤ ∑ i : Word n, R ^ 2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    _ = _ := by simp

private theorem sqrt_sqsum_bound {n : ℕ} {v : Word n → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ i, ‖v i‖ ≤ R) :
    Real.sqrt (∑ i, ‖v i‖ ^ 2) ≤ (2 : ℝ)^n * R := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · calc
      _ ≤ (4 : ℝ)^n * R ^ 2 := sqsum_bound h
      _ = ((2 : ℝ)^n * R)^2 := by rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]; norm_num

private theorem pair_rank_one {n : ℕ} (u v : Word n → ℂ) {R S : ℝ}
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hu : ∀ i, ‖u i‖ ≤ R) (hv : ∀ i, ‖v i‖ ≤ S) :
    ‖pair (fun i j => u i * v j)‖ ≤ R * S := by
  let w : Word n → ℂ := fun i => ∑ j, H i j * v j
  have hexp :
      (∑ i, ∑ j, H i j * (u i * v j)) = ∑ i, u i * w i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsw : Real.sqrt (∑ i, ‖w i‖ ^ 2) ≤ (4 : ℝ)^n * S := by
    change Real.sqrt (∑ i, ‖∑ j, H i j * v j‖ ^ 2) ≤ _
    rw [energy, Real.sqrt_mul (by positivity)]
    have hsqrt : Real.sqrt ((4 : ℝ)^n) = (2 : ℝ)^n := by
      have hpow : (4 : ℝ)^n = ((2 : ℝ)^n)^2 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul]
        norm_num
      rw [hpow, Real.sqrt_sq (by positivity)]
    rw [hsqrt]
    calc
      _ ≤ (2 : ℝ)^n * ((2 : ℝ)^n * S) :=
        mul_le_mul_of_nonneg_left (sqrt_sqsum_bound hS hv) (by positivity)
      _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
  rw [pair, hexp, norm_div, norm_pow, show ‖(8 : ℂ)‖ = 8 by norm_num]
  apply (div_le_iff₀ (by positivity)).2
  calc
    ‖∑ i, u i * w i‖ ≤ ∑ i, ‖u i‖ * ‖w i‖ := by simpa only [norm_mul] using
      (norm_sum_le Finset.univ (fun i => u i * w i))
    _ ≤ Real.sqrt (∑ i, ‖u i‖ ^ 2) * Real.sqrt (∑ i, ‖w i‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ ((2 : ℝ)^n * R) * ((4 : ℝ)^n * S) :=
      mul_le_mul (sqrt_sqsum_bound hR hu) hsw (Real.sqrt_nonneg _) (by positivity)
    _ = R * S * (8 : ℝ)^n := by rw [← show (2 : ℝ) * 4 = 8 by norm_num, mul_pow]; ring


/- Place the finite blocks in a discrete space and adjoin its point at infinity. -/

universe u

private def Site := ULift.{u} (Σ n, Word n)

private instance : TopologicalSpace Site.{u} := ⊥
private instance : DiscreteTopology Site.{u} := ⟨rfl⟩

private abbrev Point := OnePoint Site.{u}

private def site (n : ℕ) (i : Word n) : Site.{u} := ⟨⟨n, i⟩⟩
private def pt (n : ℕ) (i : Word n) : Point.{u} := site n i

private theorem pt_eq (n : ℕ) (i j : Word n) : pt n i = pt n j ↔ i = j := by
  constructor
  · intro h
    have h' := congrArg ULift.down (OnePoint.coe_injective h)
    exact eq_of_heq (Sigma.mk.inj h').2
  · rintro rfl
    rfl

private theorem pt_ne {n m : ℕ} (hn : n ≠ m) (i : Word n) (j : Word m) :
    pt n i ≠ pt m j := by
  intro h
  exact hn (congrArg (fun x : Site => x.down.1) (OnePoint.coe_injective h))

private theorem pt_ne_infty (n : ℕ) (i : Word n) : pt n i ≠ (∞ : Point.{u}) :=
  OnePoint.coe_ne_infty _

private noncomputable def atom (n : ℕ) (i : Word n) : Point.{u} → ℂ :=
  Set.indicator {pt n i} (fun _ => 1)

private theorem atom_continuous (n : ℕ) (i : Word n) : Continuous (atom.{u} n i) := by
  have ho : IsOpen ({pt n i} : Set Point.{u}) :=
    (OnePoint.isOpen_iff_of_notMem (by simpa using (pt_ne_infty n i).symm)).2
      (isOpen_discrete _)
  have hc : IsClopen ({pt n i} : Set Point.{u}) := ⟨isClosed_singleton, ho⟩
  exact hc.continuous_indicator continuous_const

open Classical in
private theorem atom_pt (n : ℕ) (i j : Word n) :
    atom.{u} n i (pt n j) = if j = i then 1 else 0 := by
  simp [atom, Set.indicator_apply, pt_eq]

private theorem atom_other {n m : ℕ} (h : m ≠ n) (i : Word n) (j : Word m) :
    atom.{u} n i (pt m j) = 0 := by
  classical
  simp [atom, pt_ne h]

private theorem atom_infty (n : ℕ) (i : Word n) : atom.{u} n i ∞ = 0 := by
  classical
  simp [atom, (pt_ne_infty n i).symm]

private noncomputable def blockTerm (n : ℕ) (x y : Point.{u}) : ℂ :=
  ∑ i : Word n, ∑ j : Word n, block i j * atom n i x * atom n j y

private theorem blockTerm_cont (n : ℕ) : Continuous (fun p : Point.{u} × Point.{u} =>
    blockTerm n p.1 p.2) := by
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact (continuous_const.mul ((atom_continuous n i).comp continuous_fst)).mul
    ((atom_continuous n j).comp continuous_snd)

private theorem term_same (n : ℕ) (i j : Word n) :
    blockTerm.{u} n (pt n i) (pt n j) = block i j := by
  classical
  simp [blockTerm, atom_pt, mul_ite, Finset.sum_ite_eq]

private theorem term_left_other {n m : ℕ} (h : m ≠ n) (i : Word m) (y : Point.{u}) :
    blockTerm n (pt m i) y = 0 := by
  simp [blockTerm, atom_other h]

private theorem term_right_other {n m : ℕ} (h : m ≠ n) (x : Point.{u}) (j : Word m) :
    blockTerm n x (pt m j) = 0 := by
  simp [blockTerm, atom_other h]

private theorem term_left_infty (n : ℕ) (y : Point.{u}) : blockTerm n ∞ y = 0 := by
  simp [blockTerm, atom_infty]

private theorem term_right_infty (n : ℕ) (x : Point.{u}) : blockTerm n x ∞ = 0 := by
  simp [blockTerm, atom_infty]

private theorem point_cases (x : Point.{u}) : x = ∞ ∨ ∃ (n : ℕ) (i : Word n), x = pt n i := by
  cases x with
  | none => exact Or.inl rfl
  | some a =>
    rcases a with ⟨⟨n, i⟩⟩
    exact Or.inr ⟨n, i, rfl⟩

private theorem norm_term (n : ℕ) (x y : Point.{u}) :
    ‖blockTerm n x y‖ ≤ (1 / 2 : ℝ) ^ n := by
  rcases point_cases x with rfl | ⟨m, i, rfl⟩
  · rw [term_left_infty, norm_zero]
    positivity
  rcases point_cases y with rfl | ⟨l, j, rfl⟩
  · rw [term_right_infty, norm_zero]
    positivity
  by_cases hm : m = n
  · subst m
    by_cases hl : l = n
    · subst l
      rw [term_same, norm_block]
    · rw [term_right_other hl, norm_zero]
      positivity
  · rw [term_left_other hm, norm_zero]
    positivity

private noncomputable def kernel (x y : Point.{u}) : ℂ :=
  ∑' n, blockTerm n x y

private theorem kernel_cont : Continuous (fun p : Point.{u} × Point.{u} => kernel p.1 p.2) :=
  continuous_tsum blockTerm_cont
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1))
    (fun n p => norm_term n p.1 p.2)

private theorem kernel_left_infty (y : Point.{u}) : kernel ∞ y = 0 := by
  simp [kernel, term_left_infty]

private theorem kernel_right_infty (x : Point.{u}) : kernel x ∞ = 0 := by
  simp [kernel, term_right_infty]

private theorem kernel_same (n : ℕ) (i j : Word n) : kernel.{u} (pt n i) (pt n j) = block i j := by
  rw [kernel, tsum_eq_single n (fun m hm => term_left_other (Ne.symm hm) _ _), term_same]

private theorem kernel_other {n m : ℕ} (h : n ≠ m) (i : Word n) (j : Word m) :
    kernel.{u} (pt n i) (pt m j) = 0 := by
  rw [kernel, tsum_eq_single n (fun l hl => term_left_other (Ne.symm hl) _ _)]
  exact term_right_other h.symm _ _


/- Average independent signed samples on the finitely many blocks in a restriction. -/

private noncomputable def mean {K : Type*} [Fintype K] (f : K → ℂ) : ℂ :=
  (∑ t, f t) / (Fintype.card K : ℂ)

private theorem mean_const_one {K : Type*} [Fintype K] [Nonempty K] :
    mean (fun _ : K => (1 : ℂ)) = 1 := by
  have h : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [mean, h]

private theorem mean_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → Type*} [∀ i, Fintype (K i)]
    (f : (i : ι) → K i → ℂ) :
    mean (fun t : (i : ι) → K i => ∏ i, f i (t i)) = ∏ i, mean (f i) := by
  simp only [mean, sum_product, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib]

private theorem prod_update_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ι → Type*} (t : (i : ι) → K i) (i : ι) (f : K i → ℂ) :
    (∏ j, (Function.update (fun (_ : ι) _ => (1 : ℂ)) i f) j (t j)) = f (t i) := by
  rw [Finset.prod_eq_single i]
  · rw [Function.update_self]
  · intro j _ hj
    rw [Function.update_of_ne hj]
  · simp

private theorem mean_update_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ι → Type*} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] (i : ι) (f : K i → ℂ) :
    (∏ j, mean ((Function.update (fun (_ : ι) _ => (1 : ℂ)) i f) j)) = mean f := by
  rw [Finset.prod_eq_single i]
  · rw [Function.update_self]
  · intro j _ hj
    rw [Function.update_of_ne hj, mean_const_one]
  · simp

private theorem mean_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ι → Type*} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] (i : ι) (f : K i → ℂ) :
    mean (fun t : (j : ι) → K j => f (t i)) = mean f := by
  conv_lhs => arg 1; ext t; rw [← prod_update_one t i f]
  rw [mean_prod, mean_update_one]

private theorem mean_eval_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : ι → Type*} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)]
    (i j : ι) (hij : i ≠ j) (f : K i → ℂ) (g : K j → ℂ) :
    mean (fun t : (l : ι) → K l => f (t i) * g (t j)) = mean f * mean g := by
  let F : (i : ι) → K i → ℂ := Function.update (fun _ _ => 1) i f
  let G : (i : ι) → K i → ℂ := Function.update (fun _ _ => 1) j g
  have hprod (t : (l : ι) → K l) :
      f (t i) * g (t j) = ∏ l, F l (t l) * G l (t l) := by
    rw [Finset.prod_mul_distrib, prod_update_one t i f, prod_update_one t j g]
  have hmean (l : ι) : mean (fun a => F l a * G l a) = mean (F l) * mean (G l) := by
    by_cases hi : l = i
    · subst l
      simp [G, Function.update_of_ne hij, mean_const_one]
    · simp [F, Function.update_of_ne hi, mean_const_one]
  have hf :
      (fun t : (l : ι) → K l => f (t i) * g (t j)) =
        (fun t => ∏ l, F l (t l) * G l (t l)) := funext hprod
  rw [hf]
  let P : (l : ι) → K l → ℂ := fun l a => F l a * G l a
  change (mean fun t : (l : ι) → K l => ∏ l, P l (t l)) = _
  rw [mean_prod P]
  change (∏ l, mean (fun a => F l a * G l a)) = _
  simp only [hmean, Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·) (mean_update_one i f) (mean_update_one j g)

private abbrev Sample (n : ℕ) := Bool × Word n
private instance (n : ℕ) : Nonempty (Sample n) := ⟨false, fun _ => 0⟩

private def sign (b : Bool) : ℂ := if b then 1 else -1

private def sampleA {n : ℕ} (i : Word n) (t : Sample n) : ℂ := sign t.1 * A t.2 i
private def sampleB {n : ℕ} (i : Word n) (t : Sample n) : ℂ := sign t.1 * B t.2 i

private theorem norm_sign (b : Bool) : ‖sign b‖ = 1 := by cases b <;> simp [sign]

private theorem mean_sampleA {n : ℕ} (i : Word n) : mean (sampleA i) = 0 := by
  simp [mean, Fintype.sum_prod_type, sampleA, sign]

private theorem mean_sampleB {n : ℕ} (i : Word n) : mean (sampleB i) = 0 := by
  simp [mean, Fintype.sum_prod_type, sampleB, sign]

private theorem mean_samples {n : ℕ} (i j : Word n) :
    mean (fun t : Sample n => sampleA i t * sampleB j t) = block i j := by
  have h4 : (4 : ℂ) ^ n = (2 : ℂ) ^ n * (2 : ℂ) ^ n := by
    rw [← mul_pow]
    norm_num
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_bool, card_word,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, sampleA, sampleB]
  have hs (t : Word n) (b : Bool) :
      sign b * A t i * (sign b * B t j) = A t i * B t j := by
    cases b <;> simp [sign]
  simp only [hs, sum_AB, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_ofNat, block, h4]
  field_simp

private def blockIndex (x : Point.{u}) : ℕ := x.elim 0 (fun a => a.down.1)

private noncomputable def sampleOn (S : Finset ℕ) (choose : ∀ n, Word n → Sample n → ℂ)
    (t : (b : S) → Sample b.val) (x : Point.{u}) : ℂ :=
  x.elim 0 (fun a => if h : a.down.1 ∈ S then choose a.down.1 a.down.2 (t ⟨_, h⟩) else 0)

private theorem sampleOn_pt (S : Finset ℕ) (choose : ∀ n, Word n → Sample n → ℂ)
    (t : (b : S) → Sample b.val) (n : ℕ) (i : Word n) (h : n ∈ S) :
    sampleOn S choose t (pt n i : Point.{u}) = choose n i (t ⟨n, h⟩) := by
  change (if h' : n ∈ S then choose n i (t ⟨n, h'⟩) else 0) = _
  rw [dif_pos h]

private theorem norm_sampleOn (S : Finset ℕ) (choose : ∀ n, Word n → Sample n → ℂ)
    (hc : ∀ n i t, ‖choose n i t‖ ≤ 1) (t : (b : S) → Sample b.val) (x : Point.{u}) :
    ‖sampleOn S choose t x‖ ≤ 1 := by
  rcases point_cases x with rfl | ⟨n, i, rfl⟩
  · simp [sampleOn]
  · by_cases h : n ∈ S
    · rw [sampleOn_pt S choose t n i h]
      exact hc n i _
    · change ‖if h' : n ∈ S then choose n i (t ⟨n, h'⟩) else 0‖ ≤ 1
      rw [dif_neg h, norm_zero]
      exact zero_le_one

private theorem kernel_mean (S : Finset ℕ) (x y : Point.{u})
    (hx : blockIndex x ∈ S) (hy : blockIndex y ∈ S) :
    mean (fun t => sampleOn S (@sampleA) t x * sampleOn S (@sampleB) t y) = kernel x y := by
  rcases point_cases x with rfl | ⟨n, i, rfl⟩
  · simp [sampleOn, mean, kernel_left_infty]
  rcases point_cases y with rfl | ⟨m, j, rfl⟩
  · simp [sampleOn, mean, kernel_right_infty]
  change n ∈ S at hx
  change m ∈ S at hy
  simp only [sampleOn_pt S _ _ n i hx, sampleOn_pt S _ _ m j hy]
  by_cases h : n = m
  · subst m
    rw [kernel_same, ← mean_samples]
    exact mean_eval (K := fun b : S => Sample b.val) (⟨n, hx⟩ : S)
      (fun t => sampleA i t * sampleB j t)
  · have hne : (⟨n, hx⟩ : S) ≠ ⟨m, hy⟩ := fun h' => h (congrArg Subtype.val h')
    rw [kernel_other h, mean_eval_mul (K := fun b : S => Sample b.val) ⟨n, hx⟩ ⟨m, hy⟩
      hne (sampleA i) (sampleB j), mean_sampleA, mean_sampleB, zero_mul]

/- Subtracting values at infinity makes the pairing tend to zero on continuous products. -/

private theorem eventually_small (a : C(Point.{u}, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i : Word n, ‖a (pt n i) - a ∞‖ ≤ ε := by
  have ht := (OnePoint.continuous_iff_from_discrete (a : Point → ℂ)).1 a.continuous
  have hfinite := eventually_cofinite.1 (Metric.tendsto_nhds.1 ht ε hε)
  let level : Site.{u} → ℕ := fun x => x.down.1
  obtain ⟨N, hN⟩ := (hfinite.image level).bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn i
  apply le_of_lt
  by_contra h
  have hsite : site n i ∈ {x : Site.{u} | ¬dist (a x) (a ∞) < ε} := by
    simpa [dist_eq_norm, pt] using h
  exact (not_le_of_gt hn) (hN (Set.mem_image_of_mem level hsite))

private theorem diff_bound (a : C(Point.{u}, ℂ)) (x : Point.{u}) :
    ‖a x - a ∞‖ ≤ 2 * ‖a‖ := by
  calc
    _ ≤ ‖a x‖ + ‖a ∞‖ := norm_sub_le _ _
    _ ≤ ‖a‖ + ‖a‖ := add_le_add (a.norm_coe_le_norm _) (a.norm_coe_le_norm _)
    _ = _ := (two_mul _).symm

private noncomputable def probe (a b : C(Point.{u}, ℂ)) (n : ℕ) : ℂ :=
  pair (fun (i j : Word n) => (a (pt n i) - a ∞) * (b (pt n j) - b ∞))

private theorem probe_bound (a b : C(Point.{u}, ℂ)) (n : ℕ) :
    ‖probe a b n‖ ≤ 4 * (‖a‖ * ‖b‖) := by
  calc
    _ ≤ (2 * ‖a‖) * (2 * ‖b‖) :=
      pair_rank_one _ _ (by positivity) (by positivity) (fun _ => diff_bound a _)
        (fun _ => diff_bound b _)
    _ = _ := by ring

private theorem probe_tendsto (a b : C(Point.{u}, ℂ)) :
    Tendsto (probe a b) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hpos : 0 < 2 * ‖b‖ + 1 := by positivity
  filter_upwards [eventually_small a (div_pos hε hpos)] with n hn
  rw [dist_zero_right]
  calc
    ‖probe a b n‖ ≤ (ε / (2 * ‖b‖ + 1)) * (2 * ‖b‖) :=
      pair_rank_one _ _ (by positivity) (by positivity) hn (fun _ => diff_bound b _)
    _ < (ε / (2 * ‖b‖ + 1)) * (2 * ‖b‖ + 1) :=
      mul_lt_mul_of_pos_left (lt_add_one _) (div_pos hε hpos)
    _ = ε := div_mul_cancel₀ _ hpos.ne'

private theorem pair_hasSum {n : ℕ} {g : ℕ → Word n → Word n → ℂ} {f : Word n → Word n → ℂ}
    (h : ∀ i j, HasSum (fun k => g k i j) (f i j)) :
    HasSum (fun k => pair (g k)) (pair f) := by
  unfold pair
  have hi (i : Word n) : HasSum (fun k => ∑ j, H i j * g k i j) (∑ j, H i j * f i j) :=
    hasSum_sum (fun j _ => (h i j).mul_left (H i j))
  exact (hasSum_sum (s := Finset.univ) (fun i _ => hi i)).div_const _

private theorem no_expansion (a b : ℕ → C(Point.{u}, ℂ))
    (ha : Summable (fun k => ‖a k‖ * ‖b k‖))
    (h : ∀ x y, HasSum (fun k => a k x * b k y) (kernel x y)) : False := by
  have hsum (n : ℕ) : HasSum (fun k => probe (a k) (b k) n) 1 := by
    rw [← pair_block n]
    apply pair_hasSum
    intro i j
    have h₁ := h (pt n i) (pt n j)
    have h₂ := h (pt n i) ∞
    have h₃ := h ∞ (pt n j)
    have h₄ := h ∞ ∞
    rw [kernel_same] at h₁
    rw [kernel_right_infty] at h₂
    rw [kernel_left_infty] at h₃ h₄
    have hexpand (k : ℕ) :
        (a k (pt n i) - a k ∞) * (b k (pt n j) - b k ∞) =
          a k (pt n i) * b k (pt n j) - a k (pt n i) * b k ∞ -
            a k ∞ * b k (pt n j) + a k ∞ * b k ∞ := by ring
    simp_rw [hexpand]
    simpa only [sub_zero, add_zero] using (((h₁.sub h₂).sub h₃).add h₄)
  have ht : Tendsto (fun n => ∑' k, probe (a k) (b k) n) atTop (𝓝 0) := by
    simpa using
      (tendsto_tsum_of_dominated_convergence (g := fun _ => (0 : ℂ)) (ha.mul_left 4)
        (fun k => probe_tendsto (a k) (b k)) (Eventually.of_forall (fun n k => probe_bound _ _ _)))
  have ht' : Tendsto (fun n => ∑' k, probe (a k) (b k) n) atTop (𝓝 1) := by
    have hconst : (fun n => ∑' k, probe (a k) (b k) n) = fun _ : ℕ => (1 : ℂ) :=
      funext (fun n => (hsum n).tsum_eq)
    rw [hconst]
    exact tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique ht ht')

private noncomputable def exampleFunction (x : Fin 2 → Point.{u}) : ℂ := kernel (x 0) (x 1)

private theorem example_cont : Continuous (exampleFunction.{u}) := by
  have h₀ : Continuous (fun x : Fin 2 → Point.{u} => x 0) := continuous_apply 0
  have h₁ : Continuous (fun x : Fin 2 → Point.{u} => x 1) := continuous_apply 1
  have hp : Continuous (fun x : Fin 2 → Point.{u} => (x 0, x 1)) := h₀.prodMk h₁
  unfold exampleFunction
  exact Continuous.comp (f := fun x : Fin 2 → Point.{u} => (x 0, x 1))
    (g := fun p : Point.{u} × Point.{u} => kernel p.1 p.2) kernel_cont hp

open OMA.S_mo_141140 in
private theorem example_bounded : BoundedFiniteRestrictions (exampleFunction.{u}) := by
  classical
  refine ⟨1, zero_le_one, ?_⟩
  intro Z ε hε
  let S : Finset ℕ := ((Z 0).image blockIndex) ∪ ((Z 1).image blockIndex)
  let K := (b : S) → Sample b.val
  let m := Fintype.card K
  have hm : 0 < m := Fintype.card_pos
  let e : Fin m ≃ K := (Fintype.equivFin K).symm
  let a (k : Fin m) (x : Z 0) : ℂ := sampleOn S (@sampleA) (e k) x / (m : ℂ)
  let b (k : Fin m) (y : Z 1) : ℂ := sampleOn S (@sampleB) (e k) y
  let factors (k : Fin m) (i : Fin 2) : Z i → ℂ :=
    Fin.cases (motive := fun i => Z i → ℂ) (a k)
      (fun j => Fin.cases (motive := fun j => Z j.succ → ℂ) (b k) (fun l => l.elim0) j) i
  have fa (k : Fin m) : factors k 0 = a k := rfl
  have fb (k : Fin m) : factors k 1 = b k := rfl
  refine ⟨m, factors, ?_, ?_⟩
  · intro z
    have hx : blockIndex (z 0 : Point) ∈ S :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (z 0).property)
    have hy : blockIndex (z 1 : Point) ∈ S :=
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (z 1).property)
    simp only [exampleFunction, Fin.prod_univ_two, fa, fb, a, b]
    rw [← kernel_mean S _ _ hx hy, mean, div_eq_mul_inv, Finset.sum_mul]
    symm
    apply Fintype.sum_equiv e
    intro k
    rw [div_eq_mul_inv, mul_right_comm]
  · have ha (k : Fin m) : ‖a k‖ ≤ 1 / (m : ℝ) := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro x
      change ‖sampleOn S (@sampleA) (e k) x / (m : ℂ)‖ ≤ 1 / (m : ℝ)
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right
        (norm_sampleOn S (@sampleA) (fun n i t => by simp [sampleA, norm_A, norm_sign])
          _ _) (by positivity)
    have hb (k : Fin m) : ‖b k‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).2
      intro y
      exact norm_sampleOn S (@sampleB) (fun n i t => by simp [sampleB, norm_B, norm_sign]) _ _
    simp only [Fin.prod_univ_two, fa, fb]
    calc
      _ ≤ ∑ _k : Fin m, (1 / (m : ℝ)) * 1 :=
        Finset.sum_le_sum (fun k _ => mul_le_mul (ha k) (hb k) (norm_nonneg _) (by positivity))
      _ = 1 := by simp [ne_of_gt hm]
      _ ≤ 1 + ε := le_add_of_nonneg_right hε.le

private theorem refutation (h : type_of% @OMA.S_mo_141140.main.{u}) : False := by
  let _ : ∀ _i : Fin 2, TopologicalSpace Point.{u} := fun _ => inferInstance
  let _ : ∀ _i : Fin 2, CompactSpace Point.{u} := fun _ => inferInstance
  let _ : ∀ _i : Fin 2, T2Space Point.{u} := fun _ => inferInstance
  obtain ⟨a, ha, hf⟩ :=
    (h 2 (by decide) (fun _ => Point.{u}) exampleFunction.{u}).2 ⟨example_cont, example_bounded⟩
  apply no_expansion (fun k => a k 0) (fun k => a k 1)
  · simpa only [Fin.prod_univ_two] using ha
  · intro x y
    simpa [exampleFunction, Fin.prod_univ_two] using
      (hf (fun j => if j = 0 then x else y))

end VaropoulosCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141140.main) :=
  VaropoulosCounterexample.refutation

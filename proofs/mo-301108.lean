import OMAStatements.S_mo_301108

open OMA.S_mo_301108
open Matrix

namespace OMA.S_mo_301108_Proof

/-! ### Section 0: Finite-support expectation, covariance, and variance algebra -/

private lemma expect_const {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : IsProbWeight w) (c : ℝ) :
    expect w (fun _ => c) = c := by
  simp only [expect, ← Finset.sum_mul, hw.2, one_mul]

private lemma expect_add {ι : Type} [Fintype ι] (w X Y : ι → ℝ) :
    expect w (fun ω => X ω + Y ω) = expect w X + expect w Y := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

private lemma expect_sub {ι : Type} [Fintype ι] (w X Y : ι → ℝ) :
    expect w (fun ω => X ω - Y ω) = expect w X - expect w Y := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

private lemma expect_const_mul {ι : Type} [Fintype ι] (w X : ι → ℝ) (c : ℝ) :
    expect w (fun ω => c * X ω) = c * expect w X := by
  simp only [expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

private lemma expect_nonneg {ι : Type} [Fintype ι] {w X : ι → ℝ}
    (hw : IsProbWeight w) (hX : ∀ ω, 0 ≤ X ω) : 0 ≤ expect w X :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (hw.1 ω) (hX ω)

private lemma expect_le_expect {ι : Type} [Fintype ι] {w X Y : ι → ℝ}
    (hw : IsProbWeight w) (h : ∀ ω, X ω ≤ Y ω) : expect w X ≤ expect w Y :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (hw.1 ω)

private lemma expect_finset_sum {ι : Type} [Fintype ι] {k : ℕ}
    (w : ι → ℝ) (F : Fin k → ι → ℝ) :
    expect w (fun ω => ∑ r : Fin k, F r ω) = ∑ r : Fin k, expect w (F r) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma cov_symm {ι : Type} [Fintype ι] (w X Y : ι → ℝ) :
    cov w X Y = cov w Y X := by
  simp only [cov, expect]
  refine Finset.sum_congr rfl fun ω _ => ?_
  ring

private lemma cov_eq_expect_mul_sub {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : IsProbWeight w)
    (X Y : ι → ℝ) :
    cov w X Y = expect w (fun ω => X ω * Y ω) - expect w X * expect w Y := by
  unfold cov
  have hexp :
      expect w (fun ω => (X ω - expect w X) * (Y ω - expect w Y)) =
        expect w (fun ω => X ω * Y ω) - expect w X * expect w Y -
          expect w Y * expect w X + expect w X * expect w Y := by
    have h1 :
        (fun ω => (X ω - expect w X) * (Y ω - expect w Y)) =
          fun ω => (X ω * Y ω - expect w X * Y ω - expect w Y * X ω) +
            expect w X * expect w Y := by
      funext ω; ring
    rw [h1, expect_add, expect_sub, expect_sub, expect_const_mul, expect_const_mul,
      expect_const hw]
  linarith

private lemma var_eq_expect_sq_sub {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : IsProbWeight w)
    (X : ι → ℝ) :
    var w X = expect w (fun ω => (X ω) ^ 2) - (expect w X) ^ 2 := by
  unfold var
  rw [cov_eq_expect_mul_sub hw]
  simp only [sq]

private lemma var_eq_expect_sub_sq {ι : Type} [Fintype ι] (w X : ι → ℝ) :
    var w X = expect w (fun ω => (X ω - expect w X) ^ 2) := by
  simp only [var, cov, sq]

private lemma var_nonneg {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : IsProbWeight w) (X : ι → ℝ) :
    0 ≤ var w X := by
  rw [var_eq_expect_sub_sq]
  exact expect_nonneg hw fun ω => sq_nonneg _

private lemma cov_eq_half_double_sum {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : IsProbWeight w)
    (X Y : ι → ℝ) :
    cov w X Y =
      (1 / 2 : ℝ) * ∑ ω₁ : ι, ∑ ω₂ : ι,
        w ω₁ * w ω₂ * ((X ω₁ - X ω₂) * (Y ω₁ - Y ω₂)) := by
  rw [cov_eq_expect_mul_sub hw]
  have hsplit :
      ∀ ω₁ ω₂ : ι,
        w ω₁ * w ω₂ * ((X ω₁ - X ω₂) * (Y ω₁ - Y ω₂)) =
          (w ω₁ * (X ω₁ * Y ω₁)) * w ω₂ - (w ω₁ * X ω₁) * (w ω₂ * Y ω₂) -
            (w ω₁ * Y ω₁) * (w ω₂ * X ω₂) + w ω₁ * (w ω₂ * (X ω₂ * Y ω₂)) := by
    intro ω₁ ω₂; ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hw.2]
  simp only [expect]
  ring

private lemma var_eq_half_double_sum {ι : Type} [Fintype ι] {w : ι → ℝ} (hw : IsProbWeight w)
    (X : ι → ℝ) :
    var w X =
      (1 / 2 : ℝ) * ∑ ω₁ : ι, ∑ ω₂ : ι, w ω₁ * w ω₂ * (X ω₁ - X ω₂) ^ 2 := by
  unfold var
  rw [cov_eq_half_double_sum hw]
  simp only [sq]

/-! ### Section 1: Softmax, Log-Sum-Exp, and Affine Free Energy -/

private lemma sum_exp_pos {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) :
    0 < ∑ j : Fin m, Real.exp (z j) := by
  have hi : (⟨0, hm⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  exact Finset.sum_pos (fun j _ => Real.exp_pos (z j)) ⟨⟨0, hm⟩, hi⟩

private lemma sum_exp_pos_of_fin {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    0 < ∑ j : Fin m, Real.exp (z j) :=
  sum_exp_pos (Nat.pos_of_ne_zero (Fin.pos i).ne') z

private lemma softmax_pos {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    0 < softmax z i :=
  div_pos (Real.exp_pos (z i)) (sum_exp_pos_of_fin z i)

private lemma softmax_le_one {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    softmax z i ≤ 1 := by
  unfold softmax
  rw [div_le_one (sum_exp_pos_of_fin z i)]
  exact Finset.single_le_sum (fun j _ => (Real.exp_pos (z j)).le) (Finset.mem_univ i)

private lemma softmax_lt_one {m : ℕ} (hm : 2 ≤ m) (z : Fin m → ℝ) (i : Fin m) :
    softmax z i < 1 := by
  unfold softmax
  rw [div_lt_one (sum_exp_pos_of_fin z i)]
  have hj : ∃ j : Fin m, j ≠ i := by
    by_cases h0 : i = ⟨0, by omega⟩
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro heq
      rw [h0] at heq
      have := congr_arg Fin.val heq
      simp at this
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  rcases hj with ⟨j, hji⟩
  have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hpos : 0 < ∑ k ∈ Finset.univ.erase i, Real.exp (z k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos (z k)) ⟨j, hmem⟩
  linarith

private lemma sum_softmax {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) :
    ∑ i : Fin m, softmax z i = 1 := by
  simp only [softmax, ← Finset.sum_div]
  exact div_self (sum_exp_pos hm z).ne'

private lemma sum_exp_update_eq {m : ℕ} (z : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    (∑ j : Fin m, Real.exp (Function.update z i (z i + t) j)) =
      Real.exp (z i + t) + ∑ j ∈ Finset.univ.erase i, Real.exp (z j) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma hasDerivAt_sum_exp_update {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun t => ∑ j : Fin m, Real.exp (Function.update z i (z i + t) j))
      (Real.exp (z i)) 0 := by
  have hfun :
      (fun t => ∑ j : Fin m, Real.exp (Function.update z i (z i + t) j)) =
        fun t => Real.exp (z i + t) + ∑ j ∈ Finset.univ.erase i, Real.exp (z j) :=
    funext (sum_exp_update_eq z i)
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => z i + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add (z i)
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (z i + t)) (Real.exp (z i + 0) * 1) 0 :=
    Real.hasDerivAt_exp (z i + 0) |>.comp 0 h1
  simpa using h2.add_const (∑ j ∈ Finset.univ.erase i, Real.exp (z j))

private lemma hasDerivAt_lse_update {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    HasDerivAt (fun t => lse (Function.update z i (z i + t))) (softmax z i) 0 := by
  have hS := hasDerivAt_sum_exp_update z i
  have hne : (∑ j : Fin m, Real.exp (Function.update z i (z i + 0) j)) ≠ 0 := by
    simpa using (sum_exp_pos_of_fin z i).ne'
  have hlog := hS.log hne
  simpa [lse, softmax] using hlog

private lemma hasDerivAt_softmax_update {m : ℕ} (z : Fin m → ℝ) (i j : Fin m) :
    HasDerivAt (fun t => softmax (Function.update z j (z j + t)) i)
      (softmax z i * ((if i = j then 1 else 0) - softmax z j)) 0 := by
  have hS := hasDerivAt_sum_exp_update z j
  have hS0 : (∑ k : Fin m, Real.exp (Function.update z j (z j + 0) k)) =
      ∑ k : Fin m, Real.exp (z k) := by
    simp
  have hne : (∑ k : Fin m, Real.exp (Function.update z j (z j + 0) k)) ≠ 0 := by
    rw [hS0]
    exact (sum_exp_pos_of_fin z i).ne'
  by_cases hij : i = j
  · subst hij
    have hnum : HasDerivAt (fun t : ℝ => Real.exp (Function.update z i (z i + t) i))
        (Real.exp (z i)) 0 := by
      have hfun : (fun t : ℝ => Real.exp (Function.update z i (z i + t) i)) =
          fun t => Real.exp (z i + t) := by
        funext t; simp
      rw [hfun]
      have h1 : HasDerivAt (fun t : ℝ => z i + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (z i)
      simpa using h1.exp
    refine (hnum.div hS hne).congr_deriv ?_
    rw [hS0]
    simp only [Function.update_self, add_zero, ↓reduceIte, softmax]
    have hpos : (∑ k : Fin m, Real.exp (z k)) ≠ 0 := (sum_exp_pos_of_fin z i).ne'
    field_simp [hpos]
  · have hnum : HasDerivAt (fun t : ℝ => Real.exp (Function.update z j (z j + t) i)) 0 0 := by
      have hfun : (fun t : ℝ => Real.exp (Function.update z j (z j + t) i)) =
          fun _ => Real.exp (z i) := by
        funext t; rw [Function.update_of_ne hij]
      rw [hfun]
      exact hasDerivAt_const 0 _
    refine (hnum.div hS hne).congr_deriv ?_
    rw [hS0]
    simp only [Function.update_of_ne hij, hij, ↓reduceIte, softmax]
    have hpos : (∑ k : Fin m, Real.exp (z k)) ≠ 0 := (sum_exp_pos_of_fin z i).ne'
    field_simp [hpos]
    ring

private lemma affine_update_eq {m : ℕ} (u b : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    (fun k => u k + Function.update b i (b i + t) k) =
      Function.update (fun k => u k + b k) i ((u i + b i) + t) := by
  funext k
  by_cases hki : k = i
  · subst hki; simp [add_assoc]
  · simp [Function.update_of_ne hki]

private lemma hasDerivAt_freeEnergy_at {ι : Type} [Fintype ι] {m : ℕ}
    (w : ι → ℝ) (a : ι → Fin m → ℝ) (b : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun s => freeEnergy w a (Function.update b i (b i + s)))
      (expect w (fun ω => softmax (fun k => a ω k + Function.update b i (b i + t) k) i)) t := by
  unfold freeEnergy expect
  have hterm : ∀ ω ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s => w ω * lse (fun k => a ω k + Function.update b i (b i + s) k))
        (w ω * softmax (fun k => a ω k + Function.update b i (b i + t) k) i) t := by
    intro ω _
    let b' := Function.update b i (b i + t)
    have hfun : (fun s => w ω * lse (fun k => a ω k + Function.update b i (b i + s) k)) =
        fun s => w ω * lse (Function.update (fun k => a ω k + b' k) i
          ((a ω i + b' i) + (s - t))) := by
      funext s
      congr 2
      funext k
      by_cases hki : k = i
      · subst hki
        simp only [b', Function.update_self]
        ring
      · simp [b', Function.update_of_ne hki]
    rw [hfun]
    have hshift : HasDerivAt (fun s : ℝ => s - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have hlse0 : HasDerivAt
        (fun u => lse (Function.update (fun k => a ω k + b' k) i ((a ω i + b' i) + u)))
        (softmax (fun k => a ω k + b' k) i) (t - t) := by
      rw [sub_self]
      exact hasDerivAt_lse_update (fun k => a ω k + b' k) i
    have hlse : HasDerivAt
        (fun s => lse (Function.update (fun k => a ω k + b' k) i ((a ω i + b' i) + (s - t))))
        (softmax (fun k => a ω k + b' k) i) t := by
      simpa [Function.comp_def] using hlse0.comp (h := fun s : ℝ => s - t) t hshift
    simpa [b'] using hlse.const_mul (w ω)
  simpa using HasDerivAt.fun_sum hterm

private lemma hasDerivAt_deriv_freeEnergy {ι : Type} [Fintype ι] {m : ℕ}
    (w : ι → ℝ) (a : ι → Fin m → ℝ) (b : Fin m → ℝ) (i : Fin m) :
    HasDerivAt
      (fun t => deriv (fun s => freeEnergy w a (Function.update b i (b i + s))) t)
      (expect w (fun ω =>
        softmax (fun k => a ω k + b k) i * (1 - softmax (fun k => a ω k + b k) i))) 0 := by
  have heq :
      (fun t => deriv (fun s => freeEnergy w a (Function.update b i (b i + s))) t) =
        fun t => expect w (fun ω => softmax (fun k => a ω k + Function.update b i (b i + t) k) i) :=
    funext fun t => (hasDerivAt_freeEnergy_at w a b i t).deriv
  rw [heq]
  unfold expect
  have hterm : ∀ ω ∈ (Finset.univ : Finset ι),
      HasDerivAt
        (fun t => w ω * softmax (fun k => a ω k + Function.update b i (b i + t) k) i)
        (w ω * (softmax (fun k => a ω k + b k) i * (1 - softmax (fun k => a ω k + b k) i))) 0 := by
    intro ω _
    have hfun : (fun t => w ω * softmax (fun k => a ω k + Function.update b i (b i + t) k) i) =
        fun t => w ω * softmax (Function.update (fun k => a ω k + b k) i ((a ω i + b i) + t)) i :=
      funext fun t => by rw [affine_update_eq]
    rw [hfun]
    have hd := hasDerivAt_softmax_update (fun k => a ω k + b k) i i
    simpa using hd.const_mul (w ω)
  simpa using HasDerivAt.fun_sum hterm

private lemma part1_freeEnergy : FreeEnergyVarianceIdentity := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m z i
    exact ⟨softmax_pos z i, softmax_le_one z i, fun hm => softmax_lt_one hm z i⟩
  · intro m hm z
    exact sum_softmax hm z
  · intro m z i
    exact hasDerivAt_lse_update z i
  · intro m z i j
    exact hasDerivAt_softmax_update z i j
  · intro ι _ w hw m hm a b
    dsimp only
    set p : Fin m → ι → ℝ := fun i ω => softmax (fun k => a ω k + b k) i
    set μ : Fin m → ℝ := fun i => expect w (p i)
    have hderiv1 : ∀ i : Fin m,
        HasDerivAt (fun t => freeEnergy w a (Function.update b i (b i + t))) (μ i) 0 := by
      intro i
      simpa [p, μ] using hasDerivAt_freeEnergy_at w a b i 0
    have hderiv2 : ∀ i : Fin m,
        HasDerivAt
          (fun t => deriv (fun s => freeEnergy w a (Function.update b i (b i + s))) t)
          (expect w (fun ω => p i ω * (1 - p i ω))) 0 := fun i =>
      hasDerivAt_deriv_freeEnergy w a b i
    have hvar : ∀ i : Fin m,
        var w (p i) =
          μ i * (1 - μ i) -
            deriv (deriv (fun s => freeEnergy w a (Function.update b i (b i + s)))) 0 := by
      intro i
      have hd2 :
          deriv (deriv (fun s => freeEnergy w a (Function.update b i (b i + s)))) 0 =
            expect w (fun ω => p i ω * (1 - p i ω)) := (hderiv2 i).deriv
      rw [hd2, var_eq_expect_sq_sub hw]
      have hsub :
          expect w (fun ω => p i ω * (1 - p i ω)) =
            μ i - expect w (fun ω => (p i ω) ^ 2) := by
        have hfun : (fun ω => p i ω * (1 - p i ω)) = fun ω => p i ω - (p i ω) ^ 2 := by
          funext ω; ring
        rw [hfun, expect_sub]
      rw [hsub]
      ring
    have hbounds : ∀ i : Fin m, var w (p i) ≤ μ i * (1 - μ i) ∧ μ i * (1 - μ i) ≤ 1 / 4 := by
      intro i
      have hd2_nonneg :
          0 ≤ deriv (deriv (fun s => freeEnergy w a (Function.update b i (b i + s)))) 0 := by
        rw [(hderiv2 i).deriv]
        exact expect_nonneg hw fun ω =>
          mul_nonneg (softmax_pos _ _).le (sub_nonneg.mpr (softmax_le_one _ _))
      constructor
      · linarith [hvar i]
      · nlinarith [sq_nonneg (μ i - 1 / 2)]
    have htrace :
        ∑ i : Fin m, var w (p i) =
          1 - ∑ i : Fin m, (μ i) ^ 2 -
            ∑ i : Fin m,
              deriv (deriv (fun s => freeEnergy w a (Function.update b i (b i + s)))) 0 := by
      have hsum_μ : ∑ i : Fin m, μ i = 1 := by
        simp only [μ, ← expect_finset_sum]
        have h1 : (fun ω => ∑ i : Fin m, p i ω) = fun _ => (1 : ℝ) :=
          funext fun ω => sum_softmax hm (fun k => a ω k + b k)
        rw [h1, expect_const hw]
      have hsum_var :
          ∑ i : Fin m, var w (p i) =
            ∑ i : Fin m, (μ i - (μ i) ^ 2 -
              deriv (deriv (fun s => freeEnergy w a (Function.update b i (b i + s)))) 0) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hvar i]
        ring
      rw [hsum_var, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_μ]
    exact ⟨hderiv1, hderiv2, hvar, hbounds, htrace⟩

/-! ### Section 2: Rao–Blackwellization and Law of Total Variance -/

private lemma expect_tower {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {w : ι → ℝ} (hw : IsProbWeight w) (T : ι → κ) (g : κ → ℝ) (X : ι → ℝ) :
    expect w (fun ω => g (T ω) * condExpect w T X ω) =
      expect w (fun ω => g (T ω) * X ω) := by
  unfold expect
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image T)
    (g := T) (fun ω _ => Finset.mem_image_of_mem T (Finset.mem_univ ω))]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image T)
    (g := T) (fun ω _ => Finset.mem_image_of_mem T (Finset.mem_univ ω))]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hW : fiberWeight w T y = 0
  · have hzero : ∀ ω ∈ Finset.univ.filter (fun ω => T ω = y), w ω = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => hw.1 ω)).mp hW
      exact this
    have hlhs : ∑ ω ∈ Finset.univ.filter (fun ω => T ω = y), w ω * (g (T ω) * X ω) = 0 :=
      Finset.sum_eq_zero fun ω hω => by rw [hzero ω hω, zero_mul]
    have hrhs : ∑ ω ∈ Finset.univ.filter (fun ω => T ω = y),
        w ω * (g (T ω) * condExpect w T X ω) = 0 :=
      Finset.sum_eq_zero fun ω hω => by rw [hzero ω hω, zero_mul]
    rw [hlhs, hrhs]
  · have hrhs :
        ∑ ω ∈ Finset.univ.filter (fun ω => T ω = y),
          w ω * (g (T ω) * condExpect w T X ω) =
        g y * ((∑ ω' ∈ Finset.univ.filter (fun ω' => T ω' = y), w ω' * X ω') /
          fiberWeight w T y) * fiberWeight w T y := by
      have hconst :
          ∀ ω ∈ Finset.univ.filter (fun ω => T ω = y),
            w ω * (g (T ω) * condExpect w T X ω) =
              w ω * (g y * ((∑ ω' ∈ Finset.univ.filter (fun ω' => T ω' = y), w ω' * X ω') /
                fiberWeight w T y)) := by
        intro ω hω
        have hTy : T ω = y := (Finset.mem_filter.mp hω).2
        simp only [condExpect, hTy]
      rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul, mul_comm]
      rfl
    have hlhs :
        ∑ ω ∈ Finset.univ.filter (fun ω => T ω = y), w ω * (g (T ω) * X ω) =
          g y * ∑ ω ∈ Finset.univ.filter (fun ω => T ω = y), w ω * X ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω hω => ?_
      have hTy : T ω = y := (Finset.mem_filter.mp hω).2
      rw [hTy]; ring
    rw [hlhs, hrhs]
    field_simp [hW]

private lemma part2_raoBlackwell : RaoBlackwellBoltzmann := by
  intro ι κ _ _ w hw T m f i
  dsimp only
  set p := boltzmannProb f i
  set pHat := condExpect w T p
  have hunbiased : expect w pHat = expect w p := by
    simpa [pHat] using expect_tower hw T (fun _ => (1 : ℝ)) p
  have hltv : var w p = var w pHat + expect w (fun ω => (p ω - pHat ω) ^ 2) := by
    rw [var_eq_expect_sub_sq, var_eq_expect_sub_sq, hunbiased]
    have hcross : expect w (fun ω => (pHat ω - expect w p) * (p ω - pHat ω)) = 0 := by
      let g : κ → ℝ := fun y =>
        (∑ ω' with T ω' = y, w ω' * p ω') / fiberWeight w T y - expect w p
      have hg : ∀ ω, pHat ω - expect w p = g (T ω) := fun _ => rfl
      have hsplit :
          (fun ω => (pHat ω - expect w p) * (p ω - pHat ω)) =
            fun ω => g (T ω) * p ω - g (T ω) * pHat ω := by
        funext ω; rw [hg ω]; ring
      rw [hsplit, expect_sub, expect_tower hw T g p, sub_self]
    have hexpand :
        (fun ω => (p ω - expect w p) ^ 2) =
          fun ω => (pHat ω - expect w p) ^ 2 +
            2 * ((pHat ω - expect w p) * (p ω - pHat ω)) + (p ω - pHat ω) ^ 2 := by
      funext ω; ring
    rw [hexpand, expect_add, expect_add, expect_const_mul, hcross]
    ring
  have hle : var w pHat ≤ var w p := by
    have hnn : 0 ≤ expect w (fun ω => (p ω - pHat ω) ^ 2) :=
      expect_nonneg hw fun ω => sq_nonneg _
    linarith
  have hstrict :
      var w pHat < var w p ↔
        ∃ ω₁ ω₂ : ι, 0 < w ω₁ ∧ 0 < w ω₂ ∧ T ω₁ = T ω₂ ∧ p ω₁ ≠ p ω₂ := by
    rw [hltv]
    have hpos_iff : var w pHat < var w pHat + expect w (fun ω => (p ω - pHat ω) ^ 2) ↔
        0 < expect w (fun ω => (p ω - pHat ω) ^ 2) := by
      constructor <;> intro h <;> linarith
    rw [hpos_iff]
    constructor
    · intro hpos
      have hex1 : ∃ ω₁ : ι, 0 < w ω₁ * (p ω₁ - pHat ω₁) ^ 2 := by
        by_contra hall
        push Not at hall
        have hle0 : expect w (fun ω => (p ω - pHat ω) ^ 2) ≤ 0 :=
          Finset.sum_nonpos fun ω _ => hall ω
        linarith
      rcases hex1 with ⟨ω₁, hω₁⟩
      have hw₁ : 0 < w ω₁ := by
        rcases lt_or_eq_of_le (hw.1 ω₁) with h | h
        · exact h
        · rw [← h, zero_mul] at hω₁; exact (lt_irrefl 0 hω₁).elim
      have hne₁ : p ω₁ ≠ pHat ω₁ := by
        intro heq
        rw [heq, sub_self, sq, mul_zero, mul_zero] at hω₁
        exact lt_irrefl 0 hω₁
      by_contra hno
      push Not at hno
      have hfiber_pos : 0 < fiberWeight w T (T ω₁) := by
        unfold fiberWeight
        exact lt_of_lt_of_le hw₁
          (Finset.single_le_sum (fun ω _ => hw.1 ω) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
      have hnum : (∑ ω' with T ω' = T ω₁, w ω' * p ω') = fiberWeight w T (T ω₁) * p ω₁ := by
        unfold fiberWeight
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω' hω' => ?_
        have hT' : T ω' = T ω₁ := (Finset.mem_filter.mp hω').2
        rcases lt_or_eq_of_le (hw.1 ω') with hw' | hw'
        · have heq := hno ω₁ ω' hw₁ hw' hT'.symm
          rw [heq]
        · rw [← hw', zero_mul, zero_mul]
      have hpHat : pHat ω₁ = p ω₁ := by
        show (∑ ω' with T ω' = T ω₁, w ω' * p ω') / fiberWeight w T (T ω₁) = p ω₁
        rw [hnum, mul_div_cancel_left₀ _ hfiber_pos.ne']
      exact hne₁ hpHat.symm
    · rintro ⟨ω₁, ω₂, hw₁, hw₂, hT, hne⟩
      have hpHat_eq : pHat ω₁ = pHat ω₂ := by
        simp only [pHat, condExpect, hT]
      have hne_either : p ω₁ ≠ pHat ω₁ ∨ p ω₂ ≠ pHat ω₂ := by
        by_contra hboth
        push Not at hboth
        exact hne (hboth.1.trans (hpHat_eq.trans hboth.2.symm))
      have hterm_pos : ∃ ω : ι, 0 < w ω * (p ω - pHat ω) ^ 2 := by
        rcases hne_either with h1 | h2
        · exact ⟨ω₁, mul_pos hw₁ (sq_pos_of_ne_zero (sub_ne_zero.mpr h1))⟩
        · exact ⟨ω₂, mul_pos hw₂ (sq_pos_of_ne_zero (sub_ne_zero.mpr h2))⟩
      rcases hterm_pos with ⟨ω, hω⟩
      unfold expect
      exact lt_of_lt_of_le hω
        (Finset.single_le_sum (f := fun ω' => w ω' * (p ω' - pHat ω') ^ 2)
          (fun ω' _ => mul_nonneg (hw.1 ω') (sq_nonneg _)) (Finset.mem_univ ω))
  exact ⟨hunbiased, hltv, hle, hstrict⟩

/-! ### Section 3: Optimal Linear Control Variates -/

private lemma covMatrix_transpose {ι : Type} [Fintype ι] {k : ℕ}
    (w : ι → ℝ) (g : ι → Fin k → ℝ) :
    (covMatrix w g)ᵀ = covMatrix w g := by
  ext r s
  simp only [Matrix.transpose_apply, covMatrix, Matrix.of_apply]
  exact cov_symm w _ _

private lemma part3_controlVariates : OptimalControlVariates := by
  constructor
  · intro ι _ w hw m k f i g hg0
    dsimp only
    set p := boltzmannProb f i
    set c := covVec w p g
    set S := covMatrix w g
    have hunbiased : ∀ β : Fin k → ℝ, expect w (controlVariate p g β) = expect w p := by
      intro β
      unfold controlVariate
      rw [expect_sub, expect_finset_sum]
      have hzero : ∑ r : Fin k, expect w (fun ω => β r * g ω r) = 0 :=
        Finset.sum_eq_zero fun r _ => by rw [expect_const_mul, hg0 r, mul_zero]
      rw [hzero, sub_zero]
    have hquad : ∀ β : Fin k → ℝ,
        var w (controlVariate p g β) =
          var w p - 2 * dotProduct β c + dotProduct β (S.mulVec β) := by
      intro β
      rw [var_eq_expect_sub_sq, hunbiased β]
      have hexp :
          (fun ω => (controlVariate p g β ω - expect w p) ^ 2) =
            fun ω => (p ω - expect w p) ^ 2 -
              2 * ∑ r : Fin k, β r * ((p ω - expect w p) * g ω r) +
              ∑ r : Fin k, ∑ s : Fin k, β r * (β s * (g ω r * g ω s)) := by
        funext ω
        unfold controlVariate
        have hsq :
            (∑ r : Fin k, β r * g ω r) ^ 2 =
              ∑ r : Fin k, ∑ s : Fin k, β r * (β s * (g ω r * g ω s)) := by
          rw [sq, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          ring
        have hlin :
            (p ω - expect w p) * (∑ r : Fin k, β r * g ω r) =
              ∑ r : Fin k, β r * ((p ω - expect w p) * g ω r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          ring
        calc
          (p ω - ∑ r : Fin k, β r * g ω r - expect w p) ^ 2
              = (p ω - expect w p) ^ 2 -
                  2 * ((p ω - expect w p) * (∑ r : Fin k, β r * g ω r)) +
                  (∑ r : Fin k, β r * g ω r) ^ 2 := by ring
          _ = _ := by rw [hlin, hsq]
      rw [hexp, expect_add, expect_sub, expect_const_mul, expect_finset_sum, expect_finset_sum]
      have hterm1 : expect w (fun ω => (p ω - expect w p) ^ 2) = var w p :=
        (var_eq_expect_sub_sq w p).symm
      have hterm2 :
          (∑ r : Fin k, expect w (fun ω => β r * ((p ω - expect w p) * g ω r))) =
            dotProduct β c := by
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [expect_const_mul]
        congr 1
        simp only [c, covVec, cov, hg0 r, sub_zero]
      have hterm3 :
          (∑ r : Fin k, expect w (fun ω => ∑ s : Fin k, β r * (β s * (g ω r * g ω s)))) =
            dotProduct β (S.mulVec β) := by
        simp only [dotProduct, Matrix.mulVec]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [expect_finset_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [expect_const_mul, expect_const_mul]
        have hcov : expect w (fun ω => g ω r * g ω s) = S r s := by
          simp only [S, covMatrix, Matrix.of_apply, cov, hg0 r, hg0 s, sub_zero]
        rw [hcov]
        ring
      rw [hterm1, hterm2, hterm3]
    refine ⟨hunbiased, hquad, ?_⟩
    intro hS
    set βStar := S⁻¹.mulVec c
    have hdet : IsUnit S.det := hS.isUnit.map Matrix.detMonoidHom
    have hS_mul_inv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
    have hS_symm : Sᵀ = S := covMatrix_transpose w g
    have hS_βStar : S.mulVec βStar = c := by
      simp only [βStar, Matrix.mulVec_mulVec, hS_mul_inv, Matrix.one_mulVec]
    have hdot_symm : ∀ u v : Fin k → ℝ, dotProduct u (S.mulVec v) = dotProduct v (S.mulVec u) := by
      intro u v
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      have hsym : S s r = S r s := congr_fun (congr_fun hS_symm r) s
      rw [hsym]
      ring
    have hβStar_c : dotProduct βStar c = dotProduct c (S⁻¹.mulVec c) := by
      calc
        dotProduct βStar c = dotProduct c βStar := dotProduct_comm _ _
        _ = dotProduct c (S⁻¹.mulVec c) := rfl
    have hcomplete : ∀ β : Fin k → ℝ,
        var w (controlVariate p g β) =
          (var w p - dotProduct c (S⁻¹.mulVec c)) +
            dotProduct (β - βStar) (S.mulVec (β - βStar)) := by
      intro β
      rw [hquad β]
      have hdiff :
          dotProduct (β - βStar) (S.mulVec (β - βStar)) =
            dotProduct β (S.mulVec β) - 2 * dotProduct β c + dotProduct c (S⁻¹.mulVec c) := by
        rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hS_βStar,
          hdot_symm βStar β, hS_βStar, hβStar_c]
        ring
      linarith
    have hmin_val :
        var w (controlVariate p g βStar) = var w p - dotProduct c (S⁻¹.mulVec c) := by
      rw [hcomplete βStar]
      simp
    have hquad_pos : ∀ x : Fin k → ℝ, x ≠ 0 → 0 < dotProduct x (S.mulVec x) := by
      intro x hx
      simpa using hS.dotProduct_mulVec_pos hx
    have hquad_nonneg : ∀ x : Fin k → ℝ, 0 ≤ dotProduct x (S.mulVec x) := by
      intro x
      by_cases hx : x = 0
      · subst hx; simp
      · exact (hquad_pos x hx).le
    have hβStar_quad : dotProduct c (S⁻¹.mulVec c) = dotProduct βStar (S.mulVec βStar) := by
      rw [hS_βStar, hβStar_c]
    have hle_p : var w (controlVariate p g βStar) ≤ var w p := by
      rw [hmin_val, hβStar_quad]
      linarith [hquad_nonneg βStar]
    have hle_all : ∀ β : Fin k → ℝ,
        var w (controlVariate p g βStar) ≤ var w (controlVariate p g β) := by
      intro β
      rw [hcomplete β, ← hmin_val]
      linarith [hquad_nonneg (β - βStar)]
    have huniq : ∀ β : Fin k → ℝ,
        var w (controlVariate p g β) = var w (controlVariate p g βStar) ↔ β = βStar := by
      intro β
      rw [hcomplete β, ← hmin_val]
      constructor
      · intro heq
        have hzero : dotProduct (β - βStar) (S.mulVec (β - βStar)) = 0 := by linarith
        by_contra hne
        have hsub_ne : β - βStar ≠ 0 := sub_ne_zero.mpr hne
        have hpos := hquad_pos (β - βStar) hsub_ne
        linarith
      · intro heq; subst heq; simp
    have hstrict : c ≠ 0 → var w (controlVariate p g βStar) < var w p := by
      intro hc
      have hβ_ne : βStar ≠ 0 := by
        intro h0
        apply hc
        rw [← hS_βStar, h0, Matrix.mulVec_zero]
      rw [hmin_val, hβStar_quad]
      linarith [hquad_pos βStar hβ_ne]
    exact ⟨hmin_val, hle_p, hle_all, huniq, hstrict⟩
  · intro ι _ w hw m f i g hg0 hvg
    dsimp only
    set p := boltzmannProb f i
    set βStar := cov w p g / var w g
    have hunbiased : ∀ β : ℝ, expect w (fun ω => p ω - β * g ω) = expect w p := by
      intro β
      rw [expect_sub, expect_const_mul, hg0, mul_zero, sub_zero]
    have hquad : ∀ β : ℝ,
        var w (fun ω => p ω - β * g ω) =
          var w p - (cov w p g) ^ 2 / var w g + var w g * (β - βStar) ^ 2 := by
      intro β
      rw [var_eq_expect_sub_sq, hunbiased β]
      have hexp :
          (fun ω => (p ω - β * g ω - expect w p) ^ 2) =
            fun ω => (p ω - expect w p) ^ 2 -
              2 * β * ((p ω - expect w p) * g ω) + β ^ 2 * (g ω) ^ 2 := by
        funext ω; ring
      rw [hexp, expect_add, expect_sub, expect_const_mul, expect_const_mul]
      have h1 : expect w (fun ω => (p ω - expect w p) ^ 2) = var w p :=
        (var_eq_expect_sub_sq w p).symm
      have h2 : expect w (fun ω => (p ω - expect w p) * g ω) = cov w p g := by
        simp only [cov, hg0, sub_zero]
      have h3 : expect w (fun ω => (g ω) ^ 2) = var w g := by
        rw [var_eq_expect_sq_sub hw, hg0, zero_pow two_ne_zero, sub_zero]
      rw [h1, h2, h3]
      simp only [βStar]
      have hvg_ne : var w g ≠ 0 := hvg.ne'
      field_simp [hvg_ne]
      ring
    have hr2 : 0 < var w p →
        var w (fun ω => p ω - βStar * g ω) =
          (1 - (cov w p g) ^ 2 / (var w p * var w g)) * var w p := by
      intro hvp
      rw [hquad βStar, sub_self, zero_pow two_ne_zero, mul_zero, add_zero]
      have hvp_ne : var w p ≠ 0 := hvp.ne'
      have hvg_ne : var w g ≠ 0 := hvg.ne'
      field_simp [hvp_ne, hvg_ne]
    exact ⟨hunbiased, hquad, hr2⟩

/-! ### Section 4: Antithetic Variates and 2-Class Logistic Model -/

private lemma expect_comp_invol {ι : Type} [Fintype ι] {w : ι → ℝ}
    {τ : ι → ι} (hτ : ∀ ω, τ (τ ω) = ω) (hwτ : ∀ ω, w (τ ω) = w ω) (X : ι → ℝ) :
    expect w (X ∘ τ) = expect w X := by
  unfold expect
  let e : Equiv.Perm ι := Function.Involutive.toPerm τ hτ
  have h1 : ∑ ω : ι, w ω * X (τ ω) = ∑ ω : ι, w (e ω) * X (e ω) :=
    Finset.sum_congr rfl fun ω _ => by
      change w ω * X (τ ω) = w (τ ω) * X (τ ω)
      rw [hwτ ω]
  rw [show (fun ω => w ω * (X ∘ τ) ω) = fun ω => w ω * X (τ ω) from rfl, h1]
  exact Equiv.sum_comp e (fun ω => w ω * X ω)

private lemma var_comp_invol {ι : Type} [Fintype ι] {w : ι → ℝ}
    {τ : ι → ι} (hτ : ∀ ω, τ (τ ω) = ω) (hwτ : ∀ ω, w (τ ω) = w ω) (X : ι → ℝ) :
    var w (X ∘ τ) = var w X := by
  rw [var_eq_expect_sub_sq, var_eq_expect_sub_sq, expect_comp_invol hτ hwτ]
  exact expect_comp_invol hτ hwτ (fun ω => (X ω - expect w X) ^ 2)

private lemma sigmoid_pos (t : ℝ) : 0 < sigmoid t := by
  unfold sigmoid
  exact inv_pos.mpr (by linarith [Real.exp_pos (-t)])

private lemma sigmoid_le_one (t : ℝ) : sigmoid t ≤ 1 := by
  unfold sigmoid
  rw [inv_le_one₀ (by linarith [Real.exp_pos (-t)])]
  linarith [Real.exp_pos (-t)]

private lemma sigmoid_mono {a b : ℝ} (hab : a ≤ b) : sigmoid a ≤ sigmoid b := by
  unfold sigmoid
  have hpos : 0 < 1 + Real.exp (-b) := by linarith [Real.exp_pos (-b)]
  rw [inv_le_inv₀ (by linarith [Real.exp_pos (-a)]) hpos]
  linarith [Real.exp_le_exp.mpr (neg_le_neg hab)]

private lemma sigmoid_add_neg (t : ℝ) : sigmoid t + sigmoid (-t) = 1 := by
  unfold sigmoid
  have h1 : (1 + Real.exp (-t)) ≠ 0 := by linarith [Real.exp_pos (-t)]
  have h2 : (1 + Real.exp (- -t)) ≠ 0 := by linarith [Real.exp_pos (- -t)]
  rw [neg_neg, Real.exp_neg]
  have he : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  field_simp [h1, h2, he]
  ring

private lemma softmax_two_zero (z : Fin 2 → ℝ) :
    softmax z 0 = sigmoid (z 0 - z 1) := by
  unfold softmax sigmoid
  rw [Fin.sum_univ_two]
  have he0 : Real.exp (z 0) ≠ 0 := (Real.exp_pos (z 0)).ne'
  have he1 : Real.exp (-(z 0 - z 1)) = Real.exp (z 1) / Real.exp (z 0) := by
    rw [neg_sub, Real.exp_sub]
  rw [he1]
  have hdenom : 1 + Real.exp (z 1) / Real.exp (z 0) ≠ 0 := by
    have : 0 < Real.exp (z 1) / Real.exp (z 0) := div_pos (Real.exp_pos _) (Real.exp_pos _)
    linarith
  field_simp [he0, hdenom]

private lemma part4_antithetic : AntitheticBoltzmann := by
  have hgen :
      ∀ (ι : Type) [Fintype ι] (w : ι → ℝ), IsProbWeight w →
      ∀ (τ : ι → ι), (∀ ω, τ (τ ω) = ω) → (∀ ω, w (τ ω) = w ω) →
      ∀ (m : ℕ) (f : ι → Fin m → ℝ) (i : Fin m),
        let p := boltzmannProb f i
        let A := antithetic p τ
        expect w A = expect w p ∧
        var w A = (var w p + cov w p (p ∘ τ)) / 2 ∧
        var w A ≤ var w p := by
    intro ι _ w hw τ hτ hwτ m f i
    dsimp only
    set p := boltzmannProb f i
    set A := antithetic p τ
    have hunbiased : expect w A = expect w p := by
      have hfun : A = fun ω => (1 / 2 : ℝ) * (p ω + (p ∘ τ) ω) := by
        funext ω; unfold A antithetic; simp; ring
      rw [hfun, expect_const_mul, expect_add, expect_comp_invol hτ hwτ]
      ring
    have hvar : var w A = (var w p + cov w p (p ∘ τ)) / 2 := by
      rw [var_eq_expect_sub_sq, hunbiased]
      have hexp :
          (fun ω => (A ω - expect w p) ^ 2) =
            fun ω => (1 / 4 : ℝ) * ((p ω - expect w p) ^ 2 +
              2 * ((p ω - expect w p) * ((p ∘ τ) ω - expect w (p ∘ τ))) +
              ((p ∘ τ) ω - expect w (p ∘ τ)) ^ 2) := by
        funext ω
        rw [expect_comp_invol hτ hwτ]
        unfold A antithetic
        simp only [Function.comp_apply]
        ring
      rw [hexp, expect_const_mul, expect_add, expect_add, expect_const_mul]
      have h1 : expect w (fun ω => (p ω - expect w p) ^ 2) = var w p :=
        (var_eq_expect_sub_sq w p).symm
      have h2 : expect w (fun ω => (p ω - expect w p) * ((p ∘ τ) ω - expect w (p ∘ τ))) =
          cov w p (p ∘ τ) := rfl
      have h3 : expect w (fun ω => ((p ∘ τ) ω - expect w (p ∘ τ)) ^ 2) = var w p := by
        rw [← var_eq_expect_sub_sq, var_comp_invol hτ hwτ]
      rw [h1, h2, h3]
      ring
    have hle : var w A ≤ var w p := by
      have hdiff_nn : 0 ≤ expect w (fun ω => ((p ω - expect w p) - ((p ∘ τ) ω - expect w (p ∘ τ))) ^ 2) :=
        expect_nonneg hw fun ω => sq_nonneg _
      have hexp :
          (fun ω => ((p ω - expect w p) - ((p ∘ τ) ω - expect w (p ∘ τ))) ^ 2) =
            fun ω => (p ω - expect w p) ^ 2 -
              2 * ((p ω - expect w p) * ((p ∘ τ) ω - expect w (p ∘ τ))) +
              ((p ∘ τ) ω - expect w (p ∘ τ)) ^ 2 := by
        funext ω; ring
      rw [hexp, expect_add, expect_sub, expect_const_mul] at hdiff_nn
      have h1 : expect w (fun ω => (p ω - expect w p) ^ 2) = var w p :=
        (var_eq_expect_sub_sq w p).symm
      have h2 : expect w (fun ω => (p ω - expect w p) * ((p ∘ τ) ω - expect w (p ∘ τ))) =
          cov w p (p ∘ τ) := rfl
      have h3 : expect w (fun ω => ((p ∘ τ) ω - expect w (p ∘ τ)) ^ 2) = var w p := by
        rw [← var_eq_expect_sub_sq, var_comp_invol hτ hwτ]
      rw [h1, h2, h3] at hdiff_nn
      linarith
    exact ⟨hunbiased, hvar, hle⟩
  refine ⟨hgen, ?_⟩
  intro ι _ w hw τ hτ hwτ f u c hdiff hodd
  dsimp only
  set p := boltzmannProb f 0
  set A := antithetic p τ
  have hp_sig : ∀ ω, p ω = sigmoid (u ω + c) := by
    intro ω
    unfold p boltzmannProb
    rw [softmax_two_zero, hdiff ω]
  have hcov_nonpos : cov w p (p ∘ τ) ≤ 0 := by
    rw [cov_eq_half_double_sum hw]
    have hsum_nonpos :
        ∑ ω₁ : ι, ∑ ω₂ : ι,
          w ω₁ * w ω₂ * ((p ω₁ - p ω₂) * ((p ∘ τ) ω₁ - (p ∘ τ) ω₂)) ≤ 0 := by
      refine Finset.sum_nonpos fun ω₁ _ => Finset.sum_nonpos fun ω₂ _ => ?_
      have hww : 0 ≤ w ω₁ * w ω₂ := mul_nonneg (hw.1 ω₁) (hw.1 ω₂)
      have hprod : (p ω₁ - p ω₂) * ((p ∘ τ) ω₁ - (p ∘ τ) ω₂) ≤ 0 := by
        simp only [Function.comp_apply, hp_sig, hodd]
        rcases le_total (u ω₁) (u ω₂) with hle | hle
        · have h1 : sigmoid (u ω₁ + c) - sigmoid (u ω₂ + c) ≤ 0 :=
            sub_nonpos.mpr (sigmoid_mono (by linarith))
          have h2 : 0 ≤ sigmoid (-u ω₁ + c) - sigmoid (-u ω₂ + c) :=
            sub_nonneg.mpr (sigmoid_mono (by linarith))
          exact mul_nonpos_of_nonpos_of_nonneg h1 h2
        · have h1 : 0 ≤ sigmoid (u ω₁ + c) - sigmoid (u ω₂ + c) :=
            sub_nonneg.mpr (sigmoid_mono (by linarith))
          have h2 : sigmoid (-u ω₁ + c) - sigmoid (-u ω₂ + c) ≤ 0 :=
            sub_nonpos.mpr (sigmoid_mono (by linarith))
          exact mul_nonpos_of_nonneg_of_nonpos h1 h2
      exact mul_nonpos_of_nonneg_of_nonpos hww hprod
    linarith
  have hgen_spec := hgen ι w hw τ hτ hwτ 2 f 0
  have hhalf : var w A ≤ var w p / 2 := by
    linarith [hgen_spec.2.1, hcov_nonpos]
  have hc0 : c = 0 → expect w p = 1 / 2 ∧ var w A = 0 := by
    intro hc
    subst hc
    have hA_const : A = fun _ => (1 / 2 : ℝ) := by
      funext ω
      unfold A antithetic
      rw [hp_sig ω, hp_sig (τ ω), hodd ω, add_zero, add_zero, sigmoid_add_neg]
    have hexp : expect w p = 1 / 2 := by
      have hEA : expect w A = expect w p := hgen_spec.1
      rw [← hEA, hA_const, expect_const hw]
    have hvar0 : var w A = 0 := by
      rw [var_eq_expect_sub_sq, hA_const]
      simp_rw [expect_const hw, sub_self, zero_pow two_ne_zero]
    exact ⟨hexp, hvar0⟩
  exact ⟨hp_sig, hcov_nonpos, hhalf, hc0⟩

/-! ### Section 5: Sharp Softmax Bounds and 1D Gaussian Stein Identity -/

private lemma sum_sq_le_sq_sum {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∑ x ∈ s, (f x) ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hsum_s : 0 ≤ ∑ x ∈ s, f x := Finset.sum_nonneg hf_s
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hih := ih hf_s
    nlinarith [mul_nonneg hf_a hsum_s]

private lemma softmax_grad_l1 {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    (∑ j : Fin m, |softmax z i * ((if i = j then 1 else 0) - softmax z j)|) =
      2 * softmax z i * (1 - softmax z i) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hp_pos : 0 ≤ softmax z i := (softmax_pos z i).le
  have h1p : 0 ≤ 1 - softmax z i := sub_nonneg.mpr (softmax_le_one z i)
  have hterm_i : |softmax z i * ((if i = i then 1 else 0) - softmax z i)| =
      softmax z i * (1 - softmax z i) := by
    simp only [↓reduceIte, abs_of_nonneg (mul_nonneg hp_pos h1p)]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, |softmax z i * ((if i = j then 1 else 0) - softmax z j)| =
        softmax z i * ∑ j ∈ Finset.univ.erase i, softmax z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [hij, ↓reduceIte, zero_sub, mul_neg, abs_neg,
      abs_of_nonneg (mul_nonneg hp_pos (softmax_pos z j).le)]
  have hsum_erase : ∑ j ∈ Finset.univ.erase i, softmax z j = 1 - softmax z i := by
    have htot := sum_softmax (Nat.pos_of_ne_zero (Fin.pos i).ne') z
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at htot
    linarith
  rw [hterm_i, hrest, hsum_erase]
  ring

private lemma softmax_grad_l2_sq {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    (∑ j : Fin m, (softmax z i * ((if i = j then 1 else 0) - softmax z j)) ^ 2) ≤
      2 * (softmax z i) ^ 2 * (1 - softmax z i) ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hterm_i :
      (softmax z i * ((if i = i then 1 else 0) - softmax z i)) ^ 2 =
        (softmax z i) ^ 2 * (1 - softmax z i) ^ 2 := by
    simp only [↓reduceIte, mul_pow]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, (softmax z i * ((if i = j then 1 else 0) - softmax z j)) ^ 2 =
        (softmax z i) ^ 2 * ∑ j ∈ Finset.univ.erase i, (softmax z j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    simp only [hij, ↓reduceIte, zero_sub, mul_neg, neg_sq, mul_pow]
  have hsum_erase : ∑ j ∈ Finset.univ.erase i, softmax z j = 1 - softmax z i := by
    have htot := sum_softmax (Nat.pos_of_ne_zero (Fin.pos i).ne') z
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at htot
    linarith
  have hsq_le : ∑ j ∈ Finset.univ.erase i, (softmax z j) ^ 2 ≤ (1 - softmax z i) ^ 2 := by
    rw [← hsum_erase]
    exact sum_sq_le_sq_sum _ _ fun j _ => (softmax_pos z j).le
  rw [hterm_i, hrest]
  nlinarith [sq_nonneg (softmax z i)]

private lemma hasDerivAt_softmax_line {m : ℕ} (z z' : Fin m → ℝ) (i : Fin m) (t : ℝ) :
    HasDerivAt (fun s => softmax (fun j => z' j + s * (z j - z' j)) i)
      (∑ j : Fin m,
        softmax (fun k => z' k + t * (z k - z' k)) i *
          ((if i = j then 1 else 0) - softmax (fun k => z' k + t * (z k - z' k)) j) *
          (z j - z' j)) t := by
  let γ : ℝ → Fin m → ℝ := fun s j => z' j + s * (z j - z' j)
  have hcoord : ∀ j : Fin m,
      HasDerivAt (fun s => Real.exp (γ s j)) (Real.exp (γ t j) * (z j - z' j)) t := by
    intro j
    have hlin : HasDerivAt (fun s : ℝ => z' j + s * (z j - z' j)) (z j - z' j) t := by
      simpa using ((hasDerivAt_id t).mul_const (z j - z' j)).const_add (z' j)
    exact (Real.hasDerivAt_exp (γ t j)).comp t hlin
  have hden : HasDerivAt (fun s => ∑ j : Fin m, Real.exp (γ s j))
      (∑ j : Fin m, Real.exp (γ t j) * (z j - z' j)) t := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hcoord j
  have hne : (∑ j : Fin m, Real.exp (γ t j)) ≠ 0 := (sum_exp_pos_of_fin (γ t) i).ne'
  have hdiv := (hcoord i).div hden hne
  refine hdiv.congr_deriv ?_
  have hrhs :
      (∑ j : Fin m,
        softmax (γ t) i * ((if i = j then 1 else 0) - softmax (γ t) j) * (z j - z' j)) =
      softmax (γ t) i * (z i - z' i) -
        softmax (γ t) i * ∑ j : Fin m, softmax (γ t) j * (z j - z' j) := by
    have hsplit :
        ∀ j : Fin m,
          softmax (γ t) i * ((if i = j then 1 else 0) - softmax (γ t) j) * (z j - z' j) =
            (if i = j then softmax (γ t) i * (z j - z' j) else 0) -
              softmax (γ t) i * (softmax (γ t) j * (z j - z' j)) := by
      intro j
      by_cases h : i = j <;> simp [h] <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
  rw [hrhs]
  unfold softmax
  have hsum_div :
      (∑ j : Fin m, Real.exp (γ t j) / (∑ k : Fin m, Real.exp (γ t k)) * (z j - z' j)) =
        (∑ j : Fin m, Real.exp (γ t j) * (z j - z' j)) / (∑ k : Fin m, Real.exp (γ t k)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum_div]
  field_simp [hne]

private lemma softmax_lipschitz_inf {m : ℕ} (z z' : Fin m → ℝ) (i : Fin m)
    {M : ℝ} (hM : ∀ j : Fin m, |z j - z' j| ≤ M) :
    |softmax z i - softmax z' i| ≤ M / 2 := by
  let φ : ℝ → ℝ := fun s => softmax (fun j => z' j + s * (z j - z' j)) i
  let φ' : ℝ → ℝ := fun s =>
    ∑ j : Fin m,
      softmax (fun k => z' k + s * (z k - z' k)) i *
        ((if i = j then 1 else 0) - softmax (fun k => z' k + s * (z k - z' k)) j) *
        (z j - z' j)
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s _ =>
    hasDerivAt_softmax_line z z' i s
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    fun s _ => (hasDerivAt_softmax_line z z' i s).continuousAt.continuousWithinAt
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ φ' (by norm_num : (0 : ℝ) < 1) hcont hderiv
  have hφ1 : φ 1 = softmax z i := by
    simp only [φ]; congr 1; funext j; ring
  have hφ0 : φ 0 = softmax z' i := by
    simp only [φ]; congr 1; funext j; ring
  have hsub : softmax z i - softmax z' i = φ' c := by
    rw [← hφ1, ← hφ0]
    linarith
  rw [hsub]
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM i)
  calc
    |φ' c| ≤ ∑ j : Fin m,
        |softmax (fun k => z' k + c * (z k - z' k)) i *
          ((if i = j then 1 else 0) - softmax (fun k => z' k + c * (z k - z' k)) j) *
          (z j - z' j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m,
        |softmax (fun k => z' k + c * (z k - z' k)) i *
          ((if i = j then 1 else 0) - softmax (fun k => z' k + c * (z k - z' k)) j)| *
          |z j - z' j| := by
        refine Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j : Fin m,
        |softmax (fun k => z' k + c * (z k - z' k)) i *
          ((if i = j then 1 else 0) - softmax (fun k => z' k + c * (z k - z' k)) j)| * M :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM j) (abs_nonneg _)
    _ = (∑ j : Fin m,
        |softmax (fun k => z' k + c * (z k - z' k)) i *
          ((if i = j then 1 else 0) - softmax (fun k => z' k + c * (z k - z' k)) j)|) * M := by
        rw [← Finset.sum_mul]
    _ = 2 * softmax (fun k => z' k + c * (z k - z' k)) i *
          (1 - softmax (fun k => z' k + c * (z k - z' k)) i) * M := by
        rw [softmax_grad_l1]
    _ ≤ (1 / 2) * M := by
        have h12 : 2 * softmax (fun k => z' k + c * (z k - z' k)) i *
            (1 - softmax (fun k => z' k + c * (z k - z' k)) i) ≤ 1 / 2 := by
          nlinarith [sq_nonneg (softmax (fun k => z' k + c * (z k - z' k)) i - 1 / 2)]
        nlinarith
    _ = M / 2 := by ring

private lemma softmax_lipschitz_l2_sq {m : ℕ} (z z' : Fin m → ℝ) (i : Fin m) :
    (softmax z i - softmax z' i) ^ 2 ≤ (1 / 8 : ℝ) * ∑ j : Fin m, (z j - z' j) ^ 2 := by
  let φ : ℝ → ℝ := fun s => softmax (fun j => z' j + s * (z j - z' j)) i
  let φ' : ℝ → ℝ := fun s =>
    ∑ j : Fin m,
      softmax (fun k => z' k + s * (z k - z' k)) i *
        ((if i = j then 1 else 0) - softmax (fun k => z' k + s * (z k - z' k)) j) *
        (z j - z' j)
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' s) s := fun s _ =>
    hasDerivAt_softmax_line z z' i s
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    fun s _ => (hasDerivAt_softmax_line z z' i s).continuousAt.continuousWithinAt
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ φ' (by norm_num : (0 : ℝ) < 1) hcont hderiv
  have hφ1 : φ 1 = softmax z i := by
    simp only [φ]; congr 1; funext j; ring
  have hφ0 : φ 0 = softmax z' i := by
    simp only [φ]; congr 1; funext j; ring
  have hsub : softmax z i - softmax z' i = φ' c := by
    rw [← hφ1, ← hφ0]
    linarith
  rw [hsub]
  let zc : Fin m → ℝ := fun k => z' k + c * (z k - z' k)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun j => softmax zc i * ((if i = j then 1 else 0) - softmax zc j))
    (fun j => z j - z' j)
  have hgrad :
      (∑ j : Fin m, (softmax zc i * ((if i = j then 1 else 0) - softmax zc j)) ^ 2) ≤ 1 / 8 := by
    have h1 := softmax_grad_l2_sq zc i
    have h2 : softmax zc i * (1 - softmax zc i) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (softmax zc i - 1 / 2)]
    have h3 : 0 ≤ softmax zc i * (1 - softmax zc i) :=
      mul_nonneg (softmax_pos zc i).le (sub_nonneg.mpr (softmax_le_one zc i))
    have h4 : (softmax zc i) ^ 2 * (1 - softmax zc i) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      have : (softmax zc i) ^ 2 * (1 - softmax zc i) ^ 2 =
          (softmax zc i * (1 - softmax zc i)) ^ 2 := by ring
      rw [this]
      nlinarith
    linarith
  have hsum_nn : 0 ≤ ∑ j : Fin m, (z j - z' j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  calc
    (φ' c) ^ 2 ≤
        (∑ j : Fin m, (softmax zc i * ((if i = j then 1 else 0) - softmax zc j)) ^ 2) *
          ∑ j : Fin m, (z j - z' j) ^ 2 := hcs
    _ ≤ (1 / 8 : ℝ) * ∑ j : Fin m, (z j - z' j) ^ 2 :=
        mul_le_mul_of_nonneg_right hgrad hsum_nn

private lemma hasDerivAt_sigmoid (t : ℝ) :
    HasDerivAt sigmoid (sigmoid t * (1 - sigmoid t)) t := by
  unfold sigmoid
  have h1 : HasDerivAt (fun s : ℝ => 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
    have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := (hasDerivAt_id t).neg
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * -1) t :=
      (Real.hasDerivAt_exp (-t)).comp t hneg
    simpa using hexp.const_add (1 : ℝ)
  have hne : 1 + Real.exp (-t) ≠ 0 := by linarith [Real.exp_pos (-t)]
  refine (h1.inv hne).congr_deriv ?_
  field_simp [hne]
  ring

private lemma sigmoid_lipschitz_sq (x y : ℝ) :
    (sigmoid x - sigmoid y) ^ 2 ≤ (1 / 16 : ℝ) * (x - y) ^ 2 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rcases lt_or_gt_of_ne hxy with hlt | hgt
    · have hcont : ContinuousOn sigmoid (Set.Icc x y) :=
        fun s _ => (hasDerivAt_sigmoid s).continuousAt.continuousWithinAt
      have hderiv : ∀ s ∈ Set.Ioo x y, HasDerivAt sigmoid (sigmoid s * (1 - sigmoid s)) s :=
        fun s _ => hasDerivAt_sigmoid s
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope sigmoid _ hlt hcont hderiv
      have hdiff : sigmoid x - sigmoid y = -(sigmoid c * (1 - sigmoid c)) * (y - x) := by
        have hsub : y - x ≠ 0 := (sub_pos.mpr hlt).ne'
        have := (eq_div_iff hsub).mp hc
        linarith
      rw [hdiff]
      have h1 : 0 ≤ sigmoid c * (1 - sigmoid c) :=
        mul_nonneg (sigmoid_pos c).le (sub_nonneg.mpr (sigmoid_le_one c))
      have h2 : sigmoid c * (1 - sigmoid c) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (sigmoid c - 1 / 2)]
      have hsq : (sigmoid c * (1 - sigmoid c)) ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith [sq_nonneg (x - y)]
    · have hcont : ContinuousOn sigmoid (Set.Icc y x) :=
        fun s _ => (hasDerivAt_sigmoid s).continuousAt.continuousWithinAt
      have hderiv : ∀ s ∈ Set.Ioo y x, HasDerivAt sigmoid (sigmoid s * (1 - sigmoid s)) s :=
        fun s _ => hasDerivAt_sigmoid s
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope sigmoid _ hgt hcont hderiv
      have hdiff : sigmoid x - sigmoid y = sigmoid c * (1 - sigmoid c) * (x - y) := by
        have hsub : x - y ≠ 0 := (sub_pos.mpr hgt).ne'
        have := (eq_div_iff hsub).mp hc
        linarith
      rw [hdiff]
      have h1 : 0 ≤ sigmoid c * (1 - sigmoid c) :=
        mul_nonneg (sigmoid_pos c).le (sub_nonneg.mpr (sigmoid_le_one c))
      have h2 : sigmoid c * (1 - sigmoid c) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (sigmoid c - 1 / 2)]
      have hsq : (sigmoid c * (1 - sigmoid c)) ^ 2 ≤ 1 / 16 := by nlinarith
      nlinarith [sq_nonneg (x - y)]

private lemma integral_stdGaussPdf : (∫ x : ℝ, stdGaussPdf x) = 1 := by
  unfold stdGaussPdf
  rw [MeasureTheory.integral_const_mul]
  have hfun : (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) =
      fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    funext x; congr 1; ring
  rw [hfun, integral_gaussian (1 / 2 : ℝ)]
  have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [hdiv]
  have hpos : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  exact inv_mul_cancel₀ hpos

private lemma hasDerivAt_stdGaussPdf (x : ℝ) :
    HasDerivAt stdGaussPdf (-x * stdGaussPdf x) x := by
  unfold stdGaussPdf
  have h1 : HasDerivAt (fun t : ℝ => -(t ^ 2) / 2) (-x) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    refine ((hsq.neg).div_const (2 : ℝ)).congr_deriv ?_
    ring
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2) / 2))
      (Real.exp (-(x ^ 2) / 2) * (-x)) x := h1.exp
  refine (hexp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv ?_
  ring

private lemma continuous_stdGaussPdf : Continuous stdGaussPdf := by
  unfold stdGaussPdf
  fun_prop

private lemma stdGaussPdf_nonneg (x : ℝ) : 0 ≤ stdGaussPdf x := by
  unfold stdGaussPdf
  positivity

private lemma integrable_stdGaussPdf : MeasureTheory.Integrable stdGaussPdf := by
  unfold stdGaussPdf
  have hfun : (fun x : ℝ => Real.exp (-(x ^ 2) / 2)) =
      fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
    funext x; congr 1; ring
  rw [show (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2)) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * x ^ 2) from
    funext fun x => by rw [congr_fun hfun x]]
  exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

private lemma integrable_mul_stdGaussPdf :
    MeasureTheory.Integrable (fun x : ℝ => x * stdGaussPdf x) := by
  unfold stdGaussPdf
  have hfun : (fun x : ℝ => x * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2))) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
    funext x
    have : -(x ^ 2) / 2 = -(1 / 2 : ℝ) * x ^ 2 := by ring
    rw [this]; ring
  rw [hfun]
  exact (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _

private lemma gaussian_stein_identity (g g' : ℝ → ℝ)
    (hg : ∀ x : ℝ, HasDerivAt g (g' x) x)
    (hg'_cont : Continuous g')
    (hgbdd : ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C)
    (hg'bdd : ∃ D : ℝ, ∀ x : ℝ, |g' x| ≤ D) :
    (∫ x : ℝ, x * stdGaussPdf x * g x) = ∫ x : ℝ, stdGaussPdf x * g' x := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  rcases hgbdd with ⟨C, hC⟩
  rcases hg'bdd with ⟨D, hD⟩
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD 0)
  have huv' : MeasureTheory.Integrable (stdGaussPdf * g') := by
    refine (integrable_stdGaussPdf.const_mul D).mono'
      (continuous_stdGaussPdf.mul hg'_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussPdf_nonneg x)]
    nlinarith [stdGaussPdf_nonneg x, hD x]
  have hu'v : MeasureTheory.Integrable ((fun x => -x * stdGaussPdf x) * g) := by
    have hdom : MeasureTheory.Integrable (fun x : ℝ => C * |x * stdGaussPdf x|) :=
      integrable_mul_stdGaussPdf.norm.const_mul C
    refine hdom.mono'
      (((continuous_neg.mul continuous_stdGaussPdf).mul hg_cont).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, neg_mul, abs_neg]
    have hax : 0 ≤ |x * stdGaussPdf x| := abs_nonneg _
    have hmul_abs : |x| * |stdGaussPdf x| = |x * stdGaussPdf x| := (abs_mul x _).symm
    rw [hmul_abs]
    nlinarith [hC x]
  have huv : MeasureTheory.Integrable (stdGaussPdf * g) := by
    refine (integrable_stdGaussPdf.const_mul C).mono'
      (continuous_stdGaussPdf.mul hg_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (stdGaussPdf_nonneg x)]
    nlinarith [stdGaussPdf_nonneg x, hC x]
  have hibp := MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := stdGaussPdf) (u' := fun x => -x * stdGaussPdf x) (v := g) (v' := g')
    (fun x _ => hasDerivAt_stdGaussPdf x)
    (fun x _ => hg x)
    huv' hu'v huv
  have hneg_pull :
      -∫ x : ℝ, (-x * stdGaussPdf x) * g x = ∫ x : ℝ, x * stdGaussPdf x * g x := by
    rw [← MeasureTheory.integral_neg]
    congr 1
    funext x
    ring
  rw [hneg_pull] at hibp
  exact hibp.symm

private lemma part5_lipschitzAndStein : SoftmaxLipschitzAndGaussianStein := by
  refine ⟨?_, ?_, integral_stdGaussPdf, gaussian_stein_identity, ?_⟩
  · intro m z z' i
    dsimp only
    have hl1 := softmax_grad_l1 z i
    have hl1_le : 2 * softmax z i * (1 - softmax z i) ≤ 1 / 2 := by
      nlinarith [sq_nonneg (softmax z i - 1 / 2)]
    have hl2 := softmax_grad_l2_sq z i
    have hl2_le : 2 * (softmax z i) ^ 2 * (1 - softmax z i) ^ 2 ≤ 1 / 8 := by
      have h1 : 0 ≤ softmax z i * (1 - softmax z i) :=
        mul_nonneg (softmax_pos z i).le (sub_nonneg.mpr (softmax_le_one z i))
      have h2 : softmax z i * (1 - softmax z i) ≤ 1 / 4 := by
        nlinarith [sq_nonneg (softmax z i - 1 / 2)]
      have h3 : 2 * (softmax z i) ^ 2 * (1 - softmax z i) ^ 2 =
          2 * (softmax z i * (1 - softmax z i)) ^ 2 := by ring
      rw [h3]
      nlinarith
    exact ⟨⟨hl1, hl1.le.trans hl1_le⟩,
      ⟨hl2, hl2.trans hl2_le⟩,
      fun M hM => softmax_lipschitz_inf z z' i hM,
      softmax_lipschitz_l2_sq z z' i⟩
  · intro ι _ w hw m f i Y
    constructor
    · rw [var_eq_half_double_sum hw]
      have hsum_le :
          ∑ ω₁ : ι, ∑ ω₂ : ι,
              w ω₁ * w ω₂ * (boltzmannProb f i ω₁ - boltzmannProb f i ω₂) ^ 2 ≤
            ∑ ω₁ : ι, ∑ ω₂ : ι,
              w ω₁ * w ω₂ * ((1 / 8 : ℝ) * ∑ j : Fin m, (f ω₁ j - f ω₂ j) ^ 2) :=
        Finset.sum_le_sum fun ω₁ _ => Finset.sum_le_sum fun ω₂ _ =>
          mul_le_mul_of_nonneg_left
            (softmax_lipschitz_l2_sq (f ω₁) (f ω₂) i)
            (mul_nonneg (hw.1 ω₁) (hw.1 ω₂))
      have hcomm :
          (∑ ω₁ : ι, ∑ ω₂ : ι, ∑ j : Fin m,
              (1 / 8 : ℝ) * ((1 / 2 : ℝ) * (w ω₁ * w ω₂ * (f ω₁ j - f ω₂ j) ^ 2))) =
            ∑ j : Fin m, ∑ ω₁ : ι, ∑ ω₂ : ι,
              (1 / 8 : ℝ) * ((1 / 2 : ℝ) * (w ω₁ * w ω₂ * (f ω₁ j - f ω₂ j) ^ 2)) := by
        calc
          _ = ∑ ω₁ : ι, ∑ j : Fin m, ∑ ω₂ : ι,
                (1 / 8 : ℝ) * ((1 / 2 : ℝ) * (w ω₁ * w ω₂ * (f ω₁ j - f ω₂ j) ^ 2)) :=
              Finset.sum_congr rfl fun ω₁ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      have hrhs' :
          (1 / 2 : ℝ) * ∑ ω₁ : ι, ∑ ω₂ : ι,
              w ω₁ * w ω₂ * ((1 / 8 : ℝ) * ∑ j : Fin m, (f ω₁ j - f ω₂ j) ^ 2) =
            (1 / 8 : ℝ) * ∑ j : Fin m, var w (fun ω => f ω j) := by
        simp_rw [var_eq_half_double_sum hw]
        calc
          (1 / 2 : ℝ) * ∑ ω₁ : ι, ∑ ω₂ : ι,
              w ω₁ * w ω₂ * ((1 / 8 : ℝ) * ∑ j : Fin m, (f ω₁ j - f ω₂ j) ^ 2)
              = ∑ ω₁ : ι, ∑ ω₂ : ι, ∑ j : Fin m,
                  (1 / 8 : ℝ) * ((1 / 2 : ℝ) * (w ω₁ * w ω₂ * (f ω₁ j - f ω₂ j) ^ 2)) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ω₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ω₂ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                ring
          _ = ∑ j : Fin m, ∑ ω₁ : ι, ∑ ω₂ : ι,
                  (1 / 8 : ℝ) * ((1 / 2 : ℝ) * (w ω₁ * w ω₂ * (f ω₁ j - f ω₂ j) ^ 2)) := hcomm
          _ = (1 / 8 : ℝ) * ∑ j : Fin m,
                  (1 / 2 : ℝ) * ∑ ω₁ : ι, ∑ ω₂ : ι, w ω₁ * w ω₂ * (f ω₁ j - f ω₂ j) ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                simp_rw [← Finset.mul_sum]
      linarith
    · rw [var_eq_half_double_sum hw, var_eq_half_double_sum hw]
      have hsum_le :
          ∑ ω₁ : ι, ∑ ω₂ : ι, w ω₁ * w ω₂ * (sigmoid (Y ω₁) - sigmoid (Y ω₂)) ^ 2 ≤
            ∑ ω₁ : ι, ∑ ω₂ : ι, w ω₁ * w ω₂ * ((1 / 16 : ℝ) * (Y ω₁ - Y ω₂) ^ 2) :=
        Finset.sum_le_sum fun ω₁ _ => Finset.sum_le_sum fun ω₂ _ =>
          mul_le_mul_of_nonneg_left (sigmoid_lipschitz_sq (Y ω₁) (Y ω₂))
            (mul_nonneg (hw.1 ω₁) (hw.1 ω₂))
      have hrhs :
          ∑ ω₁ : ι, ∑ ω₂ : ι, w ω₁ * w ω₂ * ((1 / 16 : ℝ) * (Y ω₁ - Y ω₂) ^ 2) =
            (1 / 16 : ℝ) * ∑ ω₁ : ι, ∑ ω₂ : ι, w ω₁ * w ω₂ * (Y ω₁ - Y ω₂) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω₂ _ => ?_
        ring
      linarith
  · intro a b
    let g : ℝ → ℝ := fun x => sigmoid (a * x + b)
    let g' : ℝ → ℝ := fun x => a * (sigmoid (a * x + b) * (1 - sigmoid (a * x + b)))
    have hg : ∀ x : ℝ, HasDerivAt g (g' x) x := by
      intro x
      have hlin : HasDerivAt (fun t : ℝ => a * t + b) a x := by
        simpa using ((hasDerivAt_id x).const_mul a).add_const b
      have hcomp := (hasDerivAt_sigmoid (a * x + b)).comp x hlin
      refine hcomp.congr_deriv ?_
      dsimp only [g']
      ring
    have hsig_cont : Continuous sigmoid :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_sigmoid t).continuousAt
    have hg'_cont : Continuous g' := by
      have hlin : Continuous fun x : ℝ => a * x + b := by fun_prop
      have h1 : Continuous fun x : ℝ => sigmoid (a * x + b) := hsig_cont.comp hlin
      exact continuous_const.mul (h1.mul (continuous_const.sub h1))
    have hgbdd : ∃ C : ℝ, ∀ x : ℝ, |g x| ≤ C := by
      refine ⟨1, fun x => ?_⟩
      rw [abs_of_nonneg (sigmoid_pos _).le]
      exact sigmoid_le_one _
    have hg'bdd : ∃ D : ℝ, ∀ x : ℝ, |g' x| ≤ D := by
      refine ⟨|a|, fun x => ?_⟩
      dsimp only [g']
      rw [abs_mul]
      have h1 : 0 ≤ sigmoid (a * x + b) * (1 - sigmoid (a * x + b)) :=
        mul_nonneg (sigmoid_pos _).le (sub_nonneg.mpr (sigmoid_le_one _))
      have h2 : sigmoid (a * x + b) * (1 - sigmoid (a * x + b)) ≤ 1 := by
        nlinarith [sigmoid_pos (a * x + b), sigmoid_le_one (a * x + b)]
      rw [abs_of_nonneg h1]
      nlinarith [abs_nonneg a]
    have hstein := gaussian_stein_identity g g' hg hg'_cont hgbdd hg'bdd
    rw [hstein]
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext x
    dsimp only [g']
    ring

end OMA.S_mo_301108_Proof

theorem OMA.solution : type_of% @OMA.S_mo_301108.main :=
  ⟨OMA.S_mo_301108_Proof.part1_freeEnergy,
   OMA.S_mo_301108_Proof.part2_raoBlackwell,
   OMA.S_mo_301108_Proof.part3_controlVariates,
   OMA.S_mo_301108_Proof.part4_antithetic,
   OMA.S_mo_301108_Proof.part5_lipschitzAndStein⟩

import OMAStatements.S_mo_288487

open MeasureTheory Filter Topology
open scoped ContDiff

/-!
# Proof of MO 288487: Extension of a generalized function to the plane

Proof outline:
1. Establish calculus of `partialX`, `partialY`, and `iterPartial` on `ContDiff ℝ ∞` functions:
   equality with `fderiv`, smoothness, Schwarz mixed-partial symmetry, linearity, 2D Leibniz rule,
   and support containment.
2. Build 1D and scaled 2D smooth bump functions `bump1D`, `psi ε` via `ContDiffBump`, and prove
   the 2D vanishing-Taylor remainder bound on `[-2, 2]²` via 1D iterated MVT along rays
   `t ↦ (t * x, t * y)`.
3. Show `W = ∂₂ U - ∂₁ V` is a distribution supported at `{0}`: by finite-order continuity of `W`
   on `[-2, 2]²` and Taylor expansion of `f` at `(0, 0)` with `psi ε * R → 0` in `C^N`, prove
   `W f = ∑ c_{a,b} ∂₁^a ∂₂^b f (0, 0)` with `c_{0,0} = W(psi 1) = 0`.
4. Absorb the nonzero point-distribution terms `(a, b) ≠ (0, 0)` into `(U, V)` to obtain
   extensions `(U', V') ∈ D'(ℝ²)²` of `(∂₁ φ, ∂₂ φ)` satisfying `U' (∂₂ f) = V' (∂₁ f)` globally.
5. Prove smoothness and differentiation under the integral sign for parametric interval integrals,
   and build the continuous compact-support Poincaré decomposition `f = c(f) χ + ∂₁ α_f + ∂₂ β_f`
   with `χ ∈ C_c^∞(ℝ² \ {0})`, `∬ χ = 1`.
6. Define `φ_ext f = c(f) φ χ - U' α_f - V' β_f`, prove `IsDist φ_ext`, and show `φ_ext = φ` on
   `C_c^∞(ℝ² \ {0})` by cutting off a local smooth primitive `h` of `(-β_f, α_f)` near `(0, 0)`.
-/

namespace OMA.P_mo_288487

open OMA.S_mo_288487

noncomputable section

/-! ### Section 1: Calculus of `partialX`, `partialY`, and `iterPartial` -/

private lemma contDiff_deriv_1D {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (deriv a) := by
  have heq : deriv a = fun x : ℝ => fderiv ℝ a x 1 := by
    funext x
    exact ((ha.differentiable (by simp)).differentiableAt.hasFDerivAt.hasDerivAt).deriv
  rw [heq]
  exact (ha.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_iteratedDeriv_1D {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k a) := by
  induction k with
  | zero => simpa using ha
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact contDiff_deriv_1D ih

private lemma contDiff_finsetSum {ι : Type*} (s : Finset ι) (F : ι → ℝ × ℝ → ℝ)
    (hF : ∀ k ∈ s, ContDiff ℝ ∞ (F k)) : ContDiff ℝ ∞ (∑ k ∈ s, F k) := by
  have heq : (∑ k ∈ s, F k) = fun p : ℝ × ℝ => ∑ k ∈ s, F k p := by
    funext p; simp [Finset.sum_apply]
  rw [heq]
  exact ContDiff.sum hF

private lemma intervalIntegral_eq_zero_of_forall {F : ℝ → ℝ} {a b : ℝ}
    (h : ∀ x ∈ Set.uIcc a b, F x = 0) : ∫ x in a..b, F x = 0 := by
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_zero]

private lemma partialX_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    partialX f p = fderiv ℝ f p (1, 0) := by
  have h1 : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h2 : HasFDerivAt f (fderiv ℝ f p) p :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact (h2.comp_hasDerivAt p.1 h1).deriv

private lemma partialY_eq_fderiv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    partialY f p = fderiv ℝ f p (0, 1) := by
  have h1 : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have h2 : HasFDerivAt f (fderiv ℝ f p) p :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact (h2.comp_hasDerivAt p.2 h1).deriv

private lemma hasDerivAt_partialX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    HasDerivAt (fun x : ℝ => f (x, p.2)) (partialX f p) p.1 := by
  rw [partialX_eq_fderiv hf p]
  have h1 : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h2 : HasFDerivAt f (fderiv ℝ f p) p :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact h2.comp_hasDerivAt p.1 h1

private lemma hasDerivAt_partialY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (p : ℝ × ℝ) :
    HasDerivAt (fun y : ℝ => f (p.1, y)) (partialY f p) p.2 := by
  rw [partialY_eq_fderiv hf p]
  have h1 : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  have h2 : HasFDerivAt f (fderiv ℝ f p) p :=
    (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact h2.comp_hasDerivAt p.2 h1

private lemma contDiff_partialX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialX f) := by
  have heq : partialX f = fun p : ℝ × ℝ => fderiv ℝ f p (1, 0) := funext (partialX_eq_fderiv hf)
  rw [heq]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_partialY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialY f) := by
  have heq : partialY f = fun p : ℝ × ℝ => fderiv ℝ f p (0, 1) := funext (partialY_eq_fderiv hf)
  rw [heq]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_iterPartialX (i : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialX^[i] f) := by
  induction i with
  | zero => exact hf
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_partialX ih

private lemma contDiff_iterPartialY (j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialY^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_partialY ih

private lemma contDiff_iterPartial (i j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (iterPartial i j f) :=
  contDiff_iterPartialX i (contDiff_iterPartialY j hf)

private lemma partialX_partialY_comm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    partialX (partialY f) = partialY (partialX f) := by
  funext p
  have hsym := (hf.contDiffAt (x := p)).isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  have h1 : partialX (partialY f) p = fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) := by
    rw [partialX_eq_fderiv (contDiff_partialY hf) p]
    have hpy : partialY f = fun q : ℝ × ℝ => fderiv ℝ f q (0, 1) :=
      funext (partialY_eq_fderiv hf)
    rw [hpy]
    have hfd : HasFDerivAt (fun q : ℝ × ℝ => fderiv ℝ f q (0, 1))
        ((fderiv ℝ (fderiv ℝ f) p).flip (0, 1)) p := by
      have hf1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
        ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt.hasFDerivAt
      exact (hf1.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) p)).congr_fderiv (by
        apply ContinuousLinearMap.ext
        intro v
        simp [ContinuousLinearMap.flip_apply])
    rw [hfd.fderiv]
    rfl
  have h2 : partialY (partialX f) p = fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) := by
    rw [partialY_eq_fderiv (contDiff_partialX hf) p]
    have hpx : partialX f = fun q : ℝ × ℝ => fderiv ℝ f q (1, 0) :=
      funext (partialX_eq_fderiv hf)
    rw [hpx]
    have hfd : HasFDerivAt (fun q : ℝ × ℝ => fderiv ℝ f q (1, 0))
        ((fderiv ℝ (fderiv ℝ f) p).flip (1, 0)) p := by
      have hf1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
        ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)).differentiableAt.hasFDerivAt
      exact (hf1.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) p)).congr_fderiv (by
        apply ContinuousLinearMap.ext
        intro v
        simp [ContinuousLinearMap.flip_apply])
    rw [hfd.fderiv]
    rfl
  rw [h1, h2]
  exact hsym.eq (1, 0) (0, 1)

private lemma iterPartial_partialX (i j : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    iterPartial i j (partialX f) = iterPartial (i + 1) j f := by
  have hcomm : ∀ k : ℕ, ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g →
      partialY^[k] (partialX g) = partialX (partialY^[k] g) := by
    intro k
    induction k with
    | zero => intro g _; rfl
    | succ k ih =>
      intro g hg
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih g hg,
        partialX_partialY_comm (contDiff_iterPartialY k hg)]
  unfold iterPartial
  rw [hcomm j f hf, ← Function.iterate_succ_apply partialX i, Function.iterate_succ_apply']

private lemma iterPartial_partialY (i j : ℕ) (f : ℝ × ℝ → ℝ) :
    iterPartial i j (partialY f) = iterPartial i (j + 1) f := by
  unfold iterPartial
  rw [← Function.iterate_succ_apply partialY j]

private lemma partialX_zero : partialX (0 : ℝ × ℝ → ℝ) = 0 := by
  funext p; unfold partialX; simp

private lemma partialY_zero : partialY (0 : ℝ × ℝ → ℝ) = 0 := by
  funext p; unfold partialY; simp

private lemma iterPartial_zero (i j : ℕ) : iterPartial i j (0 : ℝ × ℝ → ℝ) = 0 := by
  unfold iterPartial
  have hy : ∀ k : ℕ, partialY^[k] (0 : ℝ × ℝ → ℝ) = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, partialY_zero]
  have hx : ∀ k : ℕ, partialX^[k] (0 : ℝ × ℝ → ℝ) = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, partialX_zero]
  rw [hy, hx]

private lemma partialX_add {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialX (f + g) = partialX f + partialX g := by
  funext p
  exact ((hasDerivAt_partialX hf p).add (hasDerivAt_partialX hg p)).deriv

private lemma partialY_add {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialY (f + g) = partialY f + partialY g := by
  funext p
  exact ((hasDerivAt_partialY hf p).add (hasDerivAt_partialY hg p)).deriv

private lemma partialX_smul (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    partialX (c • f) = c • partialX f := by
  funext p
  exact ((hasDerivAt_partialX hf p).const_mul c).deriv

private lemma partialY_smul (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    partialY (c • f) = c • partialY f := by
  funext p
  exact ((hasDerivAt_partialY hf p).const_mul c).deriv

private lemma partialX_sub {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialX (f - g) = partialX f - partialX g := by
  funext p
  exact ((hasDerivAt_partialX hf p).sub (hasDerivAt_partialX hg p)).deriv

private lemma partialY_sub {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialY (f - g) = partialY f - partialY g := by
  funext p
  exact ((hasDerivAt_partialY hf p).sub (hasDerivAt_partialY hg p)).deriv

private lemma iterPartial_add (i j : ℕ) {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    iterPartial i j (f + g) = iterPartial i j f + iterPartial i j g := by
  unfold iterPartial
  have hy : ∀ k : ℕ, partialY^[k] (f + g) = partialY^[k] f + partialY^[k] g := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, partialY_add (contDiff_iterPartialY k hf) (contDiff_iterPartialY k hg)]
  rw [hy]
  generalize hF : partialY^[j] f = F
  generalize hG : partialY^[j] g = G
  have hFs : ContDiff ℝ ∞ F := hF ▸ contDiff_iterPartialY j hf
  have hGs : ContDiff ℝ ∞ G := hG ▸ contDiff_iterPartialY j hg
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, partialX_add (contDiff_iterPartialX i hFs) (contDiff_iterPartialX i hGs)]

private lemma iterPartial_smul (i j : ℕ) (c : ℝ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    iterPartial i j (c • f) = c • iterPartial i j f := by
  unfold iterPartial
  have hy : ∀ k : ℕ, partialY^[k] (c • f) = c • partialY^[k] f := by
    intro k; induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        partialY_smul c (contDiff_iterPartialY k hf)]
  rw [hy]
  generalize hF : partialY^[j] f = F
  have hFs : ContDiff ℝ ∞ F := hF ▸ contDiff_iterPartialY j hf
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      partialX_smul c (contDiff_iterPartialX i hFs)]

private lemma iterPartial_sub (i j : ℕ) {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) :
    iterPartial i j (f - g) = iterPartial i j f - iterPartial i j g := by
  have hneg : ContDiff ℝ ∞ ((-1 : ℝ) • g) := by
    change ContDiff ℝ ∞ (fun y => (-1 : ℝ) • g y)
    exact hg.const_smul (-1 : ℝ)
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, iterPartial_add i j hf hneg,
    iterPartial_smul i j (-1) hg, neg_one_smul, ← sub_eq_add_neg]

private lemma iterPartial_finsetSum {ι : Type*} (s : Finset ι) (i j : ℕ)
    (F : ι → ℝ × ℝ → ℝ) (hF : ∀ k ∈ s, ContDiff ℝ ∞ (F k)) :
    iterPartial i j (∑ k ∈ s, F k) = ∑ k ∈ s, iterPartial i j (F k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterPartial_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha' : ContDiff ℝ ∞ (F a) := hF a (Finset.mem_insert_self a s)
    have hs' : ContDiff ℝ ∞ (∑ k ∈ s, F k) :=
      contDiff_finsetSum s F fun k hk => hF k (Finset.mem_insert_of_mem hk)
    rw [iterPartial_add i j ha' hs', ih (fun k hk => hF k (Finset.mem_insert_of_mem hk))]

private lemma partialX_mul {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialX (f * g) = partialX f * g + f * partialX g := by
  funext p
  exact ((hasDerivAt_partialX hf p).mul (hasDerivAt_partialX hg p)).deriv

private lemma partialY_mul {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    partialY (f * g) = partialY f * g + f * partialY g := by
  funext p
  exact ((hasDerivAt_partialY hf p).mul (hasDerivAt_partialY hg p)).deriv

private lemma iterPartialX_mul (i : ℕ) {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (p : ℝ × ℝ) :
    partialX^[i] (f * g) p =
      ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * partialX^[a] f p * partialX^[i - a] g p := by
  induction i generalizing p with
  | zero => simp
  | succ i ih =>
    have hfun : partialX^[i] (f * g) =
        ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) • (partialX^[a] f * partialX^[i - a] g) := by
      funext q
      rw [ih q, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [Pi.smul_apply, Pi.mul_apply, mul_assoc]
    rw [Function.iterate_succ_apply', hfun]
    have hsum_d : partialX (∑ a ∈ Finset.range (i + 1),
        (i.choose a : ℝ) • (partialX^[a] f * partialX^[i - a] g)) =
        ∑ a ∈ Finset.range (i + 1),
          (i.choose a : ℝ) • (partialX^[a + 1] f * partialX^[i - a] g +
            partialX^[a] f * partialX^[i - a + 1] g) := by
      have hlin := iterPartial_finsetSum (Finset.range (i + 1)) 1 0
        (fun a => (i.choose a : ℝ) • (partialX^[a] f * partialX^[i - a] g))
        (fun a _ => by
          have hm : ContDiff ℝ ∞ (partialX^[a] f * partialX^[i - a] g) :=
            (contDiff_iterPartialX a hf).mul (contDiff_iterPartialX (i - a) hg)
          exact hm.const_smul (i.choose a : ℝ))
      change partialX _ = _
      have heq1 : iterPartial 1 0 (∑ a ∈ Finset.range (i + 1),
          (i.choose a : ℝ) • (partialX^[a] f * partialX^[i - a] g)) =
          partialX (∑ a ∈ Finset.range (i + 1),
            (i.choose a : ℝ) • (partialX^[a] f * partialX^[i - a] g)) := rfl
      rw [← heq1, hlin]
      refine Finset.sum_congr rfl fun a _ => ?_
      change partialX ((i.choose a : ℝ) • (partialX^[a] f * partialX^[i - a] g)) = _
      have hm : ContDiff ℝ ∞ (partialX^[a] f * partialX^[i - a] g) :=
        (contDiff_iterPartialX a hf).mul (contDiff_iterPartialX (i - a) hg)
      rw [partialX_smul _ hm,
        partialX_mul (contDiff_iterPartialX a hf) (contDiff_iterPartialX (i - a) hg),
        ← Function.iterate_succ_apply' partialX a f,
        ← Function.iterate_succ_apply' partialX (i - a) g]
    rw [hsum_d, Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib]
    have hshift :
        ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * (partialX^[a + 1] f p * partialX^[i - a] g p) =
        ∑ a ∈ Finset.Icc 1 (i + 1), (i.choose (a - 1) : ℝ) * (partialX^[a] f p * partialX^[i + 1 - a] g p) := by
      refine Finset.sum_bij (fun a _ => a + 1) (fun a ha => by
          rw [Finset.mem_range] at ha; rw [Finset.mem_Icc]; omega)
        (fun a₁ _ a₂ _ h => by omega)
        (fun b hb => by
          rw [Finset.mem_Icc] at hb
          refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun a ha => by
          rw [Finset.mem_range] at ha
          have hsub : i + 1 - (a + 1) = i - a := by omega
          have hsub2 : a + 1 - 1 = a := by omega
          rw [hsub, hsub2])
    rw [hshift]
    rw [Finset.sum_range_succ' _ (i + 1)]
    have hsplit :
        ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * (partialX^[a] f p * partialX^[i - a + 1] g p) =
        (i.choose 0 : ℝ) * (partialX^[0] f p * partialX^[i + 1] g p) +
        ∑ a ∈ Finset.Icc 1 i, (i.choose a : ℝ) * (partialX^[a] f p * partialX^[i + 1 - a] g p) := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_bij (fun a _ => a + 1) (fun a ha => by
          rw [Finset.mem_range] at ha; rw [Finset.mem_Icc]; omega)
        (fun a₁ _ a₂ _ h => by omega)
        (fun b hb => by
          rw [Finset.mem_Icc] at hb
          refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun a ha => by
          rw [Finset.mem_range] at ha
          have hsub : i + 1 - (a + 1) = i - (a + 1) + 1 := by omega
          rw [hsub])
    have hsplit2 :
        ∑ a ∈ Finset.Icc 1 (i + 1), (i.choose (a - 1) : ℝ) * (partialX^[a] f p * partialX^[i + 1 - a] g p) =
        (∑ a ∈ Finset.Icc 1 i, (i.choose (a - 1) : ℝ) * (partialX^[a] f p * partialX^[i + 1 - a] g p)) +
        (i.choose i : ℝ) * (partialX^[i + 1] f p * partialX^[0] g p) := by
      have hunion : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hunion, Finset.sum_insert (by simp), add_comm]
      have h1 : i + 1 - 1 = i := by omega
      have h2 : i + 1 - (i + 1) = 0 := by omega
      rw [h1, h2]
    rw [hsplit, hsplit2]
    have hrhs :
        ∑ k ∈ Finset.range (i + 1), ((i + 1).choose (k + 1) : ℝ) * partialX^[k + 1] f p *
          partialX^[i + 1 - (k + 1)] g p =
        (∑ a ∈ Finset.Icc 1 i, ((i + 1).choose a : ℝ) * (partialX^[a] f p * partialX^[i + 1 - a] g p)) +
        ((i + 1).choose (i + 1) : ℝ) * (partialX^[i + 1] f p * partialX^[0] g p) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => by
            rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
          (fun k₁ _ k₂ _ h => by omega)
          (fun b hb => by
            rw [Finset.mem_Icc] at hb
            refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun k _ => by ring)
      · have h2 : i + 1 - (i + 1) = 0 := by omega
        rw [h2]; ring
    rw [hrhs]
    have hcomb :
        (∑ a ∈ Finset.Icc 1 i, (i.choose (a - 1) : ℝ) * (partialX^[a] f p * partialX^[i + 1 - a] g p)) +
        (∑ a ∈ Finset.Icc 1 i, (i.choose a : ℝ) * (partialX^[a] f p * partialX^[i + 1 - a] g p)) =
        ∑ a ∈ Finset.Icc 1 i, ((i + 1).choose a : ℝ) * (partialX^[a] f p * partialX^[i + 1 - a] g p) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_Icc] at ha
      obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
      have hch : ((i + 1).choose (k + 1) : ℝ) = (i.choose k : ℝ) + (i.choose (k + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ i k
      have hk : k + 1 - 1 = k := by omega
      rw [hk, hch]
      ring
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero] at *
    linarith

private lemma iterPartialY_mul (j : ℕ) {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (p : ℝ × ℝ) :
    partialY^[j] (f * g) p =
      ∑ b ∈ Finset.range (j + 1), (j.choose b : ℝ) * partialY^[b] f p * partialY^[j - b] g p := by
  let swap : ℝ × ℝ → ℝ × ℝ := fun q => (q.2, q.1)
  have hswap_cd : ContDiff ℝ ∞ swap := contDiff_snd.prodMk contDiff_fst
  have hswap_py : ∀ k : ℕ, ∀ h : ℝ × ℝ → ℝ, ∀ q : ℝ × ℝ,
      partialY^[k] h q = partialX^[k] (h ∘ swap) q.swap := by
    intro k
    induction k with
    | zero => intro h q; simp [swap]
    | succ k ih =>
      intro h q
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfun : partialY^[k] h = fun r => partialX^[k] (h ∘ swap) r.swap := funext (ih h)
      rw [hfun]
      unfold partialY partialX
      rfl
  rw [hswap_py j (f * g) p]
  have hcomp : (f * g) ∘ swap = (f ∘ swap) * (g ∘ swap) := rfl
  rw [hcomp, iterPartialX_mul j (hf.comp hswap_cd) (hg.comp hswap_cd) p.swap]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hswap_py b f p, hswap_py (j - b) g p]

private lemma iterPartial_mul (i j : ℕ) {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (p : ℝ × ℝ) :
    iterPartial i j (f * g) p =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        (i.choose a : ℝ) * (j.choose b : ℝ) *
          iterPartial a b f p * iterPartial (i - a) (j - b) g p := by
  unfold iterPartial
  have hy : partialY^[j] (f * g) =
      ∑ b ∈ Finset.range (j + 1), (j.choose b : ℝ) • (partialY^[b] f * partialY^[j - b] g) := by
    funext q
    rw [iterPartialY_mul j hf hg q, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Pi.smul_apply, Pi.mul_apply, mul_assoc]
  rw [hy]
  have hlin := iterPartial_finsetSum (Finset.range (j + 1)) i 0
    (fun b => (j.choose b : ℝ) • (partialY^[b] f * partialY^[j - b] g))
    (fun b _ => by
      have hm : ContDiff ℝ ∞ (partialY^[b] f * partialY^[j - b] g) :=
        (contDiff_iterPartialY b hf).mul (contDiff_iterPartialY (j - b) hg)
      exact hm.const_smul (j.choose b : ℝ))
  have h1 : partialX^[i] (∑ b ∈ Finset.range (j + 1),
      (j.choose b : ℝ) • (partialY^[b] f * partialY^[j - b] g)) p =
      (iterPartial i 0 (∑ b ∈ Finset.range (j + 1),
        (j.choose b : ℝ) • (partialY^[b] f * partialY^[j - b] g))) p := rfl
  rw [h1, hlin, Finset.sum_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hm : ContDiff ℝ ∞ (partialY^[b] f * partialY^[j - b] g) :=
    (contDiff_iterPartialY b hf).mul (contDiff_iterPartialY (j - b) hg)
  have hsm := iterPartial_smul i 0 (j.choose b : ℝ) hm
  rw [hsm, Pi.smul_apply, smul_eq_mul]
  change (j.choose b : ℝ) * partialX^[i] (partialY^[b] f * partialY^[j - b] g) p = _
  rw [iterPartialX_mul i (contDiff_iterPartialY b hf) (contDiff_iterPartialY (j - b) hg) p,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

private lemma iterPartial_prod_1D (i j : ℕ) {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (p : ℝ × ℝ) :
    iterPartial i j (fun q : ℝ × ℝ => a q.1 * b q.2) p =
      iteratedDeriv i a p.1 * iteratedDeriv j b p.2 := by
  have hy : ∀ k : ℕ, ∀ q : ℝ × ℝ,
      partialY^[k] (fun r : ℝ × ℝ => a r.1 * b r.2) q = a q.1 * iteratedDeriv k b q.2 := by
    intro k
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      rw [Function.iterate_succ_apply']
      have hfun : partialY^[k] (fun r : ℝ × ℝ => a r.1 * b r.2) =
          fun r => a r.1 * iteratedDeriv k b r.2 := funext ih
      rw [hfun]
      unfold partialY
      dsimp only
      rw [deriv_const_mul _ ((contDiff_iteratedDeriv_1D hb k).differentiable (by simp)).differentiableAt,
        ← iteratedDeriv_succ]
  have hx : ∀ k : ℕ, ∀ c : ℝ → ℝ, ∀ q : ℝ × ℝ,
      partialX^[k] (fun r : ℝ × ℝ => a r.1 * c r.2) q = iteratedDeriv k a q.1 * c q.2 := by
    intro k c
    induction k with
    | zero => intro q; simp
    | succ k ih =>
      intro q
      rw [Function.iterate_succ_apply']
      have hfun : partialX^[k] (fun r : ℝ × ℝ => a r.1 * c r.2) =
          fun r => iteratedDeriv k a r.1 * c r.2 := funext ih
      rw [hfun]
      unfold partialX
      dsimp only
      rw [deriv_mul_const ((contDiff_iteratedDeriv_1D ha k).differentiable (by simp)).differentiableAt,
        ← iteratedDeriv_succ]
  unfold iterPartial
  have hfun : partialY^[j] (fun r : ℝ × ℝ => a r.1 * b r.2) =
      fun r => a r.1 * iteratedDeriv j b r.2 := funext (hy j)
  rw [hfun, hx i (iteratedDeriv j b) p]

private lemma iteratedDeriv_comp_div (k : ℕ) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {ε : ℝ}
    (x : ℝ) :
    iteratedDeriv k (fun t : ℝ => a (t / ε)) x = (ε⁻¹) ^ k * iteratedDeriv k a (x / ε) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t : ℝ => a (t / ε)) =
        fun t => (ε⁻¹) ^ k * iteratedDeriv k a (t / ε) := funext ih
    rw [hfun, deriv_const_mul]
    · have h1 : HasDerivAt (fun t : ℝ => t / ε) ε⁻¹ x := by
        have heq : (fun t : ℝ => t / ε) = fun t => t * ε⁻¹ := funext fun t => div_eq_mul_inv t ε
        rw [heq]
        simpa using (hasDerivAt_id x).mul_const ε⁻¹
      have h2 : HasDerivAt (iteratedDeriv k a) (iteratedDeriv (k + 1) a (x / ε)) (x / ε) := by
        rw [iteratedDeriv_succ]
        exact ((contDiff_iteratedDeriv_1D ha k).differentiable (by simp)).differentiableAt.hasDerivAt
      have hcomp : (fun t : ℝ => iteratedDeriv k a (t / ε)) =
          iteratedDeriv k a ∘ (fun t : ℝ => t / ε) := rfl
      rw [hcomp, (h2.comp x h1).deriv, pow_succ]
      ring
    · exact ((contDiff_iteratedDeriv_1D ha k).comp (contDiff_id.div_const ε)).differentiable (by simp)
        |>.differentiableAt

private lemma tsupport_partialX_subset (f : ℝ × ℝ → ℝ) :
    tsupport (partialX f) ⊆ tsupport f := by
  refine closure_minimal (fun p hp => ?_) (isClosed_tsupport f)
  by_contra hnot
  have hU : (tsupport f)ᶜ ∈ nhds p := (isClosed_tsupport f).isOpen_compl.mem_nhds hnot
  have hzero : (fun x : ℝ => f (x, p.2)) =ᶠ[nhds p.1] fun _ => 0 := by
    have hcont : ContinuousAt (fun x : ℝ => (x, p.2)) p.1 :=
      continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.preimage_mem_nhds hU] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  have h0 : partialX f p = 0 := by unfold partialX; rw [hzero.deriv_eq, deriv_const]
  exact hp h0

private lemma tsupport_partialY_subset (f : ℝ × ℝ → ℝ) :
    tsupport (partialY f) ⊆ tsupport f := by
  refine closure_minimal (fun p hp => ?_) (isClosed_tsupport f)
  by_contra hnot
  have hU : (tsupport f)ᶜ ∈ nhds p := (isClosed_tsupport f).isOpen_compl.mem_nhds hnot
  have hzero : (fun y : ℝ => f (p.1, y)) =ᶠ[nhds p.2] fun _ => 0 := by
    have hcont : ContinuousAt (fun y : ℝ => (p.1, y)) p.2 :=
      continuousAt_const.prodMk continuousAt_id
    filter_upwards [hcont.preimage_mem_nhds hU] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have h0 : partialY f p = 0 := by unfold partialY; rw [hzero.deriv_eq, deriv_const]
  exact hp h0

private lemma tsupport_iterPartial_subset (i j : ℕ) (f : ℝ × ℝ → ℝ) :
    tsupport (iterPartial i j f) ⊆ tsupport f := by
  unfold iterPartial
  have hx : ∀ k : ℕ, ∀ g : ℝ × ℝ → ℝ, tsupport (partialX^[k] g) ⊆ tsupport g := by
    intro k; induction k with
    | zero => intro g; exact subset_rfl
    | succ k ih =>
      intro g; rw [Function.iterate_succ_apply']
      exact (tsupport_partialX_subset _).trans (ih g)
  have hy : ∀ k : ℕ, ∀ g : ℝ × ℝ → ℝ, tsupport (partialY^[k] g) ⊆ tsupport g := by
    intro k; induction k with
    | zero => intro g; exact subset_rfl
    | succ k ih =>
      intro g; rw [Function.iterate_succ_apply']
      exact (tsupport_partialY_subset _).trans (ih g)
  exact (hx i _).trans (hy j f)

/-! ### Section 2: Seminorm helpers, bump functions, and 2D Taylor remainder bound -/

private def seminorm (N : ℕ) (K : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
    sSup ((fun p : ℝ × ℝ => |iterPartial i j f p|) '' K)

private lemma sSup_abs_image_nonneg (h : ℝ × ℝ → ℝ) (K : Set (ℝ × ℝ)) :
    0 ≤ sSup ((fun p : ℝ × ℝ => |h p|) '' K) := by
  by_cases hK : K.Nonempty
  · exact Real.sSup_nonneg fun y hy => by
      rcases hy with ⟨p, _, rfl⟩
      exact abs_nonneg _
  · rw [Set.not_nonempty_iff_eq_empty.mp hK, Set.image_empty, Real.sSup_empty]

private lemma sSup_abs_image_le {h : ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ)} {B : ℝ}
    (hB : 0 ≤ B) (hbd : ∀ p ∈ K, |h p| ≤ B) :
    sSup ((fun p : ℝ × ℝ => |h p|) '' K) ≤ B := by
  by_cases hK : K.Nonempty
  · refine csSup_le (hK.image _) fun y hy => ?_
    rcases hy with ⟨p, hp, rfl⟩
    exact hbd p hp
  · rw [Set.not_nonempty_iff_eq_empty.mp hK, Set.image_empty, Real.sSup_empty]
    exact hB

private lemma abs_le_sSup_image {h : ℝ × ℝ → ℝ} (hh : Continuous h) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) {p : ℝ × ℝ} (hp : p ∈ K) :
    |h p| ≤ sSup ((fun q : ℝ × ℝ => |h q|) '' K) := by
  have hbdd : BddAbove ((fun q : ℝ × ℝ => |h q|) '' K) :=
    (hK.image hh.abs).bddAbove
  exact le_csSup hbdd ⟨p, hp, rfl⟩

private lemma abs_iterPartial_le_seminorm {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {p : ℝ × ℝ} (hp : p ∈ K) :
    |iterPartial i j f p| ≤ seminorm N K f := by
  unfold seminorm
  have h1 : |iterPartial i j f p| ≤ sSup ((fun q : ℝ × ℝ => |iterPartial i j f q|) '' K) :=
    abs_le_sSup_image (contDiff_iterPartial i j hf).continuous hK hp
  have h2 : sSup ((fun q : ℝ × ℝ => |iterPartial i j f q|) '' K) ≤
      ∑ b ∈ Finset.range (N + 1), sSup ((fun q : ℝ × ℝ => |iterPartial i b f q|) '' K) :=
    Finset.single_le_sum (fun b _ => sSup_abs_image_nonneg (iterPartial i b f) K)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have h3 : (∑ b ∈ Finset.range (N + 1), sSup ((fun q : ℝ × ℝ => |iterPartial i b f q|) '' K)) ≤
      ∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        sSup ((fun q : ℝ × ℝ => |iterPartial a b f q|) '' K) :=
    Finset.single_le_sum
      (fun a _ => Finset.sum_nonneg fun b _ => sSup_abs_image_nonneg (iterPartial a b f) K)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  linarith

private lemma seminorm_nonneg (N : ℕ) (K : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) :
    0 ≤ seminorm N K f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sSup_abs_image_nonneg _ K

private lemma seminorm_le_of_bound {N : ℕ} {K : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B)
    (hbd : ∀ i ≤ N, ∀ j ≤ N, ∀ p ∈ K, |iterPartial i j f p| ≤ B) :
    seminorm N K f ≤ ((N + 1) * (N + 1) : ℕ) * B := by
  unfold seminorm
  calc ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          sSup ((fun p : ℝ × ℝ => |iterPartial i j f p|) '' K)
      ≤ ∑ _i ∈ Finset.range (N + 1), ∑ _j ∈ Finset.range (N + 1), B := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
        exact sSup_abs_image_le hB (hbd i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
          j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    _ = ((N + 1) * (N + 1) : ℕ) * B := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
        ring

private def bump1DBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def bump1D : ℝ → ℝ := bump1DBump

private lemma contDiff_bump1D : ContDiff ℝ ∞ bump1D :=
  bump1DBump.contDiff (n := (⊤ : ℕ∞))

private lemma bump1D_nonneg (x : ℝ) : 0 ≤ bump1D x :=
  bump1DBump.nonneg

private lemma bump1D_eq_one {x : ℝ} (hx : |x| ≤ 1) : bump1D x = 1 := by
  apply bump1DBump.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, bump1DBump] using hx

private lemma bump1D_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : bump1D x = 0 := by
  by_contra hne
  have hmem : x ∈ Function.support bump1DBump := hne
  rw [bump1DBump.support_eq] at hmem
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, bump1DBump] at hmem
  linarith

private lemma tsupport_bump1D_subset : tsupport bump1D ⊆ Set.Icc (-2) 2 := by
  change tsupport (bump1DBump : ℝ → ℝ) ⊆ Set.Icc (-2) 2
  rw [bump1DBump.tsupport_eq]
  intro x hx
  simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, bump1DBump] at hx
  exact abs_le.mp hx

private lemma exists_bound_iteratedDeriv_bump1D (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |iteratedDeriv k bump1D x| ≤ M := by
  have hK : IsCompact (Set.Icc (-2 : ℝ) 2) := isCompact_Icc
  have hcont : Continuous (fun x : ℝ => |iteratedDeriv k bump1D x|) :=
    (contDiff_iteratedDeriv_1D contDiff_bump1D k).continuous.abs
  obtain ⟨x₀, _, hx₀⟩ := hK.exists_isMaxOn (⟨0, by norm_num⟩ : (Set.Icc (-2 : ℝ) 2).Nonempty)
    hcont.continuousOn
  refine ⟨|iteratedDeriv k bump1D x₀|, abs_nonneg _, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (-2 : ℝ) 2
  · exact hx₀ hx
  · have hzero : iteratedDeriv k bump1D x = 0 := by
      have hnot : x ∉ tsupport bump1D := fun h => hx (tsupport_bump1D_subset h)
      have hU : (tsupport bump1D)ᶜ ∈ nhds x := (isClosed_tsupport bump1D).isOpen_compl.mem_nhds hnot
      have hev : bump1D =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [hU] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hiter : iteratedDeriv k bump1D =ᶠ[nhds x] iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) :=
        hev.iteratedDeriv k
      have h0 : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) x = 0 := by
        cases k with
        | zero => rfl
        | succ k => simp
      rw [hiter.eq_of_nhds, h0]
    rw [hzero, abs_zero]
    exact abs_nonneg _

private def psi (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  bump1D (p.1 / ε) * bump1D (p.2 / ε)

private lemma contDiff_psi (ε : ℝ) : ContDiff ℝ ∞ (psi ε) :=
  (contDiff_bump1D.comp (contDiff_fst.div_const ε)).mul
    (contDiff_bump1D.comp (contDiff_snd.div_const ε))

private lemma tsupport_psi_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (psi ε) ⊆ Set.Icc (-2 * ε) (2 * ε) ×ˢ Set.Icc (-2 * ε) (2 * ε) := by
  refine closure_minimal (fun p hp => ?_) (isClosed_Icc.prod isClosed_Icc)
  have h1 : bump1D (p.1 / ε) ≠ 0 := fun h => hp (by simp [psi, h])
  have h2 : bump1D (p.2 / ε) ≠ 0 := fun h => hp (by simp [psi, h])
  have hx : |p.1 / ε| < 2 := by
    by_contra hge; push Not at hge; exact h1 (bump1D_eq_zero hge)
  have hy : |p.2 / ε| < 2 := by
    by_contra hge; push Not at hge; exact h2 (bump1D_eq_zero hge)
  rw [abs_div, abs_of_pos hε, div_lt_iff₀ hε] at hx hy
  have hx' := abs_le.mp hx.le
  have hy' := abs_le.mp hy.le
  exact ⟨⟨by linarith [hx'.1], by linarith [hx'.2]⟩, ⟨by linarith [hy'.1], by linarith [hy'.2]⟩⟩

private lemma hasCompactSupport_psi {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (psi ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
    (subset_closure.trans (tsupport_psi_subset hε))

private lemma psi_eq_one {ε : ℝ} (hε : 0 < ε) {p : ℝ × ℝ} (hx : |p.1| ≤ ε) (hy : |p.2| ≤ ε) :
    psi ε p = 1 := by
  unfold psi
  have hx' : |p.1 / ε| ≤ 1 := by rw [abs_div, abs_of_pos hε, div_le_one hε]; exact hx
  have hy' : |p.2 / ε| ≤ 1 := by rw [abs_div, abs_of_pos hε, div_le_one hε]; exact hy
  rw [bump1D_eq_one hx', bump1D_eq_one hy', mul_one]

private lemma exists_bound_iterPartial_psi (i j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {ε : ℝ}, 0 < ε → ∀ p : ℝ × ℝ,
      |iterPartial i j (psi ε) p| ≤ M * (ε⁻¹) ^ (i + j) := by
  obtain ⟨Mi, hMi, hbi⟩ := exists_bound_iteratedDeriv_bump1D i
  obtain ⟨Mj, hMj, hbj⟩ := exists_bound_iteratedDeriv_bump1D j
  refine ⟨Mi * Mj, mul_nonneg hMi hMj, fun {ε} hε p => ?_⟩
  have heq : iterPartial i j (psi ε) p =
      (ε⁻¹) ^ (i + j) * iteratedDeriv i bump1D (p.1 / ε) * iteratedDeriv j bump1D (p.2 / ε) := by
    have h1 := iterPartial_prod_1D i j (a := fun t => bump1D (t / ε)) (b := fun t => bump1D (t / ε))
      (contDiff_bump1D.comp (contDiff_id.div_const ε))
      (contDiff_bump1D.comp (contDiff_id.div_const ε)) p
    change iterPartial i j (psi ε) p = _ at h1
    rw [h1, iteratedDeriv_comp_div i contDiff_bump1D, iteratedDeriv_comp_div j contDiff_bump1D,
      pow_add]
    ring
  rw [heq, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) _)]
  calc (ε⁻¹) ^ (i + j) * |iteratedDeriv i bump1D (p.1 / ε)| * |iteratedDeriv j bump1D (p.2 / ε)|
      ≤ (ε⁻¹) ^ (i + 1 - 1 + j) * Mi * Mj := by
        have h1 : |iteratedDeriv i bump1D (p.1 / ε)| ≤ Mi := hbi _
        have h2 : |iteratedDeriv j bump1D (p.2 / ε)| ≤ Mj := hbj _
        have hpos : 0 ≤ (ε⁻¹) ^ (i + j) := pow_nonneg (inv_nonneg.mpr hε.le) _
        have hi1 : i + 1 - 1 + j = i + j := by omega
        rw [hi1]
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hpos) h2 (abs_nonneg _)
          (mul_nonneg hpos hMi)
    _ = Mi * Mj * (ε⁻¹) ^ (i + j) := by
        have hi1 : i + 1 - 1 + j = i + j := by omega
        rw [hi1]; ring

private lemma abs_le_of_iteratedDeriv_zero {γ : ℝ → ℝ} {k : ℕ} {B : ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hB : 0 ≤ B)
    (h0 : ∀ r < k, iteratedDeriv r γ 0 = 0)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv k γ t| ≤ B) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, |γ t| ≤ B := by
  induction k generalizing γ with
  | zero =>
    intro t ht
    simpa using hbd t ht
  | succ k ih =>
    have hderiv_bd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |deriv γ s| ≤ B := by
      refine ih (contDiff_deriv_1D hγ) ?_ ?_
      · intro r hr
        have hrew : iteratedDeriv r (deriv γ) 0 = iteratedDeriv (r + 1) γ 0 :=
          (congrFun (iteratedDeriv_succ' (n := r) (f := γ)) 0).symm
        rw [hrew]
        exact h0 (r + 1) (Nat.succ_lt_succ hr)
      · intro t ht
        have hrew : iteratedDeriv k (deriv γ) t = iteratedDeriv (k + 1) γ t :=
          (congrFun (iteratedDeriv_succ' (n := k) (f := γ)) t).symm
        rw [hrew]
        exact hbd t ht
    intro t ht
    have hγ0 : γ 0 = 0 := by simpa using h0 0 (Nat.succ_pos k)
    have hdiff : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt γ (deriv γ s) (Set.Icc 0 1) s :=
      fun s _ => ((hγ.differentiable (by simp)).differentiableAt.hasDerivAt).hasDerivWithinAt
    have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hdiff
      (fun s hs => by simpa [Real.norm_eq_abs] using hderiv_bd s (Set.Ico_subset_Icc_self hs)) t ht
    rw [hγ0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
    have ht1 : t ≤ 1 := ht.2
    nlinarith

private lemma iteratedDeriv_ray {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (x y : ℝ) (r : ℕ) (t : ℝ) :
    iteratedDeriv r (fun s : ℝ => h (s * x, s * y)) t =
      ∑ a ∈ Finset.range (r + 1),
        (r.choose a : ℝ) * x ^ a * y ^ (r - a) * iterPartial a (r - a) h (t * x, t * y) := by
  induction r generalizing t with
  | zero => simp [iterPartial]
  | succ r ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv r (fun s : ℝ => h (s * x, s * y)) =
        fun s => ∑ a ∈ Finset.range (r + 1),
          (r.choose a : ℝ) * x ^ a * y ^ (r - a) * iterPartial a (r - a) h (s * x, s * y) :=
      funext ih
    rw [hfun]
    have hray_deriv : ∀ {g : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ g → ∀ s : ℝ,
        HasDerivAt (fun u : ℝ => g (u * x, u * y))
          (x * partialX g (s * x, s * y) + y * partialY g (s * x, s * y)) s := by
      intro g hg s
      have h1 : HasDerivAt (fun u : ℝ => (u * x, u * y)) (x, y) s := by
        simpa using ((hasDerivAt_id s).mul_const x).prodMk ((hasDerivAt_id s).mul_const y)
      have h2 : HasFDerivAt g (fderiv ℝ g (s * x, s * y)) (s * x, s * y) :=
        (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hc := h2.comp_hasDerivAt s h1
      have hlin : fderiv ℝ g (s * x, s * y) (x, y) =
          x * partialX g (s * x, s * y) + y * partialY g (s * x, s * y) := by
        have hxy : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
          ext <;> simp
        rw [hxy, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          ← partialX_eq_fderiv hg, ← partialY_eq_fderiv hg]
      rwa [hlin] at hc
    have hsum_hd : HasDerivAt
        (fun s : ℝ => ∑ a ∈ Finset.range (r + 1),
          (r.choose a : ℝ) * x ^ a * y ^ (r - a) * iterPartial a (r - a) h (s * x, s * y))
        (∑ a ∈ Finset.range (r + 1),
          (r.choose a : ℝ) * x ^ a * y ^ (r - a) *
            (x * partialX (iterPartial a (r - a) h) (t * x, t * y) +
              y * partialY (iterPartial a (r - a) h) (t * x, t * y))) t := by
      refine HasDerivAt.fun_sum fun a _ => ?_
      exact (hray_deriv (contDiff_iterPartial a (r - a) hh) t).const_mul _
    rw [hsum_hd.deriv]
    have hterm : ∀ a ∈ Finset.range (r + 1),
        (r.choose a : ℝ) * x ^ a * y ^ (r - a) *
          (x * partialX (iterPartial a (r - a) h) (t * x, t * y) +
            y * partialY (iterPartial a (r - a) h) (t * x, t * y)) =
        (r.choose a : ℝ) * (x ^ (a + 1) * y ^ (r - a) * iterPartial (a + 1) (r - a) h (t * x, t * y)) +
        (r.choose a : ℝ) * (x ^ a * y ^ (r - a + 1) * iterPartial a (r - a + 1) h (t * x, t * y)) := by
      intro a _
      have hx' : partialX (iterPartial a (r - a) h) = iterPartial (a + 1) (r - a) h := by
        unfold iterPartial; rw [← Function.iterate_succ_apply' partialX a]
      have hy' : partialY (iterPartial a (r - a) h) = iterPartial a (r - a + 1) h := by
        have hcomm : ∀ k : ℕ, ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g →
            partialY (partialX^[k] g) = partialX^[k] (partialY g) := by
          intro k; induction k with
          | zero => intro g _; rfl
          | succ k ihk =>
            intro g hg
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
              ← partialX_partialY_comm (contDiff_iterPartialX k hg), ihk g hg]
        unfold iterPartial
        rw [hcomm a _ (contDiff_iterPartialY (r - a) hh), ← Function.iterate_succ_apply' partialY (r - a)]
      rw [hx', hy', pow_succ, pow_succ]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hshift :
        ∑ a ∈ Finset.range (r + 1),
          (r.choose a : ℝ) * (x ^ (a + 1) * y ^ (r - a) * iterPartial (a + 1) (r - a) h (t * x, t * y)) =
        (∑ a ∈ Finset.Icc 1 r,
          (r.choose (a - 1) : ℝ) * (x ^ a * y ^ (r + 1 - a) * iterPartial a (r + 1 - a) h (t * x, t * y))) +
        (r.choose r : ℝ) * (x ^ (r + 1) * y ^ 0 * iterPartial (r + 1) 0 h (t * x, t * y)) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_bij (fun a _ => a + 1) (fun a ha => by
            rw [Finset.mem_range] at ha; rw [Finset.mem_Icc]; omega)
          (fun a₁ _ a₂ _ heq => by omega)
          (fun b hb => by
            rw [Finset.mem_Icc] at hb; refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun a ha => by
            rw [Finset.mem_range] at ha
            have h1 : a + 1 - 1 = a := by omega
            have h2 : r + 1 - (a + 1) = r - a := by omega
            rw [h1, h2])
      · simp
    have hsplit :
        ∑ a ∈ Finset.range (r + 1),
          (r.choose a : ℝ) * (x ^ a * y ^ (r - a + 1) * iterPartial a (r - a + 1) h (t * x, t * y)) =
        (r.choose 0 : ℝ) * (x ^ 0 * y ^ (r + 1) * iterPartial 0 (r + 1) h (t * x, t * y)) +
        ∑ a ∈ Finset.Icc 1 r,
          (r.choose a : ℝ) * (x ^ a * y ^ (r + 1 - a) * iterPartial a (r + 1 - a) h (t * x, t * y)) := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_bij (fun a _ => a + 1) (fun a ha => by
          rw [Finset.mem_range] at ha; rw [Finset.mem_Icc]; omega)
        (fun a₁ _ a₂ _ heq => by omega)
        (fun b hb => by
          rw [Finset.mem_Icc] at hb; refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩)
        (fun a ha => by
          rw [Finset.mem_range] at ha
          have h2 : r + 1 - (a + 1) = r - (a + 1) + 1 := by omega
          rw [h2])
    have hrhs :
        ∑ a ∈ Finset.range (r + 2),
          ((r + 1).choose a : ℝ) * x ^ a * y ^ (r + 1 - a) * iterPartial a (r + 1 - a) h (t * x, t * y) =
        ((r + 1).choose 0 : ℝ) * (x ^ 0 * y ^ (r + 1) * iterPartial 0 (r + 1) h (t * x, t * y)) +
        (∑ a ∈ Finset.Icc 1 r,
          ((r + 1).choose a : ℝ) * (x ^ a * y ^ (r + 1 - a) * iterPartial a (r + 1 - a) h (t * x, t * y))) +
        ((r + 1).choose (r + 1) : ℝ) * (x ^ (r + 1) * y ^ 0 * iterPartial (r + 1) 0 h (t * x, t * y)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have h0 : r + 1 - 0 = r + 1 := by omega
      have h1 : r + 1 - (r + 1) = 0 := by omega
      rw [h0, h1]
      have hmid :
          ∑ k ∈ Finset.range r,
            ((r + 1).choose (k + 1) : ℝ) * x ^ (k + 1) * y ^ (r + 1 - (k + 1)) *
              iterPartial (k + 1) (r + 1 - (k + 1)) h (t * x, t * y) =
          ∑ a ∈ Finset.Icc 1 r,
            ((r + 1).choose a : ℝ) * (x ^ a * y ^ (r + 1 - a) * iterPartial a (r + 1 - a) h (t * x, t * y)) := by
        refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => by
            rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
          (fun k₁ _ k₂ _ heq => by omega)
          (fun b hb => by
            rw [Finset.mem_Icc] at hb; refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun k _ => by ring)
      rw [hmid]
      ring
    rw [hshift, hsplit, hrhs]
    have hcomb :
        (∑ a ∈ Finset.Icc 1 r,
          (r.choose (a - 1) : ℝ) * (x ^ a * y ^ (r + 1 - a) * iterPartial a (r + 1 - a) h (t * x, t * y))) +
        (∑ a ∈ Finset.Icc 1 r,
          (r.choose a : ℝ) * (x ^ a * y ^ (r + 1 - a) * iterPartial a (r + 1 - a) h (t * x, t * y))) =
        ∑ a ∈ Finset.Icc 1 r,
          ((r + 1).choose a : ℝ) * (x ^ a * y ^ (r + 1 - a) * iterPartial a (r + 1 - a) h (t * x, t * y)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_Icc] at ha
      obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
      have hch : ((r + 1).choose (k + 1) : ℝ) = (r.choose k : ℝ) + (r.choose (k + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ r k
      have hk : k + 1 - 1 = k := by omega
      rw [hk, hch]
      ring
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one] at *
    linarith

private lemma vanish_bound {h : ℝ × ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (k : ℕ)
    (hvan : ∀ a b : ℕ, a + b < k → iterPartial a b h (0, 0) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2, |h p| ≤ C * (|p.1| + |p.2|) ^ k := by
  let K : Set (ℝ × ℝ) := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let M : ℝ := seminorm k K h
  refine ⟨M, seminorm_nonneg k K h, fun p hp => ?_⟩
  let γ : ℝ → ℝ := fun t => h (t * p.1, t * p.2)
  have hγ : ContDiff ℝ ∞ γ :=
    hh.comp ((contDiff_id.mul contDiff_const).prodMk (contDiff_id.mul contDiff_const))
  have h0 : ∀ r < k, iteratedDeriv r γ 0 = 0 := by
    intro r hr
    rw [iteratedDeriv_ray hh p.1 p.2 r 0]
    refine Finset.sum_eq_zero fun a ha => ?_
    have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hsum_lt : a + (r - a) < k := by omega
    simp only [zero_mul, hvan a (r - a) hsum_lt, mul_zero]
  have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv k γ t| ≤ M * (|p.1| + |p.2|) ^ k := by
    intro t ht
    rw [iteratedDeriv_ray hh p.1 p.2 k t]
    have htp : (t * p.1, t * p.2) ∈ K := by
      rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      rcases ht with ⟨ht0, ht1⟩
      refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    calc |∑ a ∈ Finset.range (k + 1),
            (k.choose a : ℝ) * p.1 ^ a * p.2 ^ (k - a) *
              iterPartial a (k - a) h (t * p.1, t * p.2)|
        ≤ ∑ a ∈ Finset.range (k + 1),
            |(k.choose a : ℝ) * p.1 ^ a * p.2 ^ (k - a) *
              iterPartial a (k - a) h (t * p.1, t * p.2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ Finset.range (k + 1),
            (k.choose a : ℝ) * |p.1| ^ a * |p.2| ^ (k - a) * M := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_pow]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact abs_iterPartial_le_seminorm hak (Nat.sub_le k a) hh hK htp
      _ = M * (|p.1| + |p.2|) ^ k := by
          rw [add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring
  have hM_nn : 0 ≤ M := seminorm_nonneg k K h
  have hres := abs_le_of_iteratedDeriv_zero hγ (by positivity) h0 hbd 1 ⟨by norm_num, le_rfl⟩
  simpa [γ] using hres

/-! ### Section 3: Structure of distributions supported at `{0}` and curl-free `(U', V')` -/

private lemma iteratedDeriv_pow_zero (i a : ℕ) :
    iteratedDeriv i (fun x : ℝ => x ^ a) 0 = if i = a then (a.factorial : ℝ) else 0 := by
  induction i generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a => simp
  | succ i ih =>
    rw [iteratedDeriv_succ']
    cases a with
    | zero =>
      simp only [pow_zero]
      have h0 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by funext x; simp
      rw [h0]
      have hz : iteratedDeriv i (fun _ : ℝ => (0 : ℝ)) 0 = 0 := by
        cases i with
        | zero => rfl
        | succ i => simp
      simp [hz]
    | succ a =>
      have hd : deriv (fun x : ℝ => x ^ (a + 1)) = fun x => ((a + 1 : ℕ) : ℝ) * x ^ a := by
        funext x
        simp [(hasDerivAt_pow (a + 1) x).deriv]
      rw [hd, iteratedDeriv_const_mul_field, ih a]
      by_cases h : i = a
      · subst h
        simp [Nat.factorial_succ]
      · simp [h]

private lemma isDist_partialX_comp {Ω : Set (ℝ × ℝ)} {T : TestFunc Ω →ₗ[ℝ] ℝ} (hT : IsDist T) :
    IsDist
      ({ toFun := fun f => T (testPartialX f)
         map_add' := fun f g => by
           have heq : testPartialX (f + g) = testPartialX f + testPartialX g :=
             Subtype.ext (partialX_add f.2.1 g.2.1)
           rw [heq, map_add]
         map_smul' := fun c f => by
           have heq : testPartialX (c • f) = c • testPartialX f :=
             Subtype.ext (partialX_smul c f.2.1)
           rw [heq, map_smul]; rfl } : TestFunc Ω →ₗ[ℝ] ℝ) := by
  intro K hK hKΩ
  obtain ⟨N, C, hC, hbd⟩ := hT K hK hKΩ
  refine ⟨N + 1, C, hC, fun f hf => ?_⟩
  have hf' : tsupport (testPartialX f).1 ⊆ K := (tsupport_partialX_subset f.1).trans hf
  have h1 := hbd (testPartialX f) hf'
  refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hC)
  have hrew : ∀ i j : ℕ, iterPartial i j (testPartialX f).1 = iterPartial (i + 1) j f.1 :=
    fun i j => iterPartial_partialX i j f.2.1
  simp_rw [hrew]
  calc ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          sSup ((fun p : ℝ × ℝ => |iterPartial (i + 1) j f.1 p|) '' K)
      ≤ ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 2),
          sSup ((fun p : ℝ × ℝ => |iterPartial (i + 1) j f.1 p|) '' K) := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => sSup_abs_image_nonneg _ K)
    _ ≤ ∑ i ∈ Finset.range (N + 2), ∑ j ∈ Finset.range (N + 2),
          sSup ((fun p : ℝ × ℝ => |iterPartial i j f.1 p|) '' K) := by
        conv_rhs => rw [Finset.sum_range_succ']
        linarith [Finset.sum_nonneg (s := Finset.range (N + 2))
          fun j _ => sSup_abs_image_nonneg (iterPartial 0 j f.1) K]

private lemma isDist_partialY_comp {Ω : Set (ℝ × ℝ)} {T : TestFunc Ω →ₗ[ℝ] ℝ} (hT : IsDist T) :
    IsDist
      ({ toFun := fun f => T (testPartialY f)
         map_add' := fun f g => by
           have heq : testPartialY (f + g) = testPartialY f + testPartialY g :=
             Subtype.ext (partialY_add f.2.1 g.2.1)
           rw [heq, map_add]
         map_smul' := fun c f => by
           have heq : testPartialY (c • f) = c • testPartialY f :=
             Subtype.ext (partialY_smul c f.2.1)
           rw [heq, map_smul]; rfl } : TestFunc Ω →ₗ[ℝ] ℝ) := by
  intro K hK hKΩ
  obtain ⟨N, C, hC, hbd⟩ := hT K hK hKΩ
  refine ⟨N + 1, C, hC, fun f hf => ?_⟩
  have hf' : tsupport (testPartialY f).1 ⊆ K := (tsupport_partialY_subset f.1).trans hf
  have h1 := hbd (testPartialY f) hf'
  refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hC)
  have hrew : ∀ i j : ℕ, iterPartial i j (testPartialY f).1 = iterPartial i (j + 1) f.1 :=
    fun i j => iterPartial_partialY i j f.1
  simp_rw [hrew]
  calc ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
          sSup ((fun p : ℝ × ℝ => |iterPartial i (j + 1) f.1 p|) '' K)
      ≤ ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 2),
          sSup ((fun p : ℝ × ℝ => |iterPartial i j f.1 p|) '' K) := by
        refine Finset.sum_le_sum fun i _ => ?_
        conv_rhs => rw [Finset.sum_range_succ']
        linarith [sSup_abs_image_nonneg (iterPartial i 0 f.1) K]
    _ ≤ ∑ i ∈ Finset.range (N + 2), ∑ j ∈ Finset.range (N + 2),
          sSup ((fun p : ℝ × ℝ => |iterPartial i j f.1 p|) '' K) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => Finset.sum_nonneg fun _ _ => sSup_abs_image_nonneg _ K)

private lemma isDist_add {Ω : Set (ℝ × ℝ)} {T₁ T₂ : TestFunc Ω →ₗ[ℝ] ℝ}
    (h1 : IsDist T₁) (h2 : IsDist T₂) : IsDist (T₁ + T₂) := by
  intro K hK hKΩ
  obtain ⟨N₁, C₁, hC₁, hbd₁⟩ := h1 K hK hKΩ
  obtain ⟨N₂, C₂, hC₂, hbd₂⟩ := h2 K hK hKΩ
  let N := max N₁ N₂
  refine ⟨N, C₁ + C₂, add_nonneg hC₁ hC₂, fun f hf => ?_⟩
  have hmono : ∀ n ≤ N, seminorm n K f.1 ≤ seminorm N K f.1 := fun n hn => by
    unfold seminorm
    calc ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
            sSup ((fun p : ℝ × ℝ => |iterPartial i j f.1 p|) '' K)
        ≤ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (N + 1),
            sSup ((fun p : ℝ × ℝ => |iterPartial i j f.1 p|) '' K) :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega)) (fun _ _ _ => sSup_abs_image_nonneg _ K)
      _ ≤ ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            sSup ((fun p : ℝ × ℝ => |iterPartial i j f.1 p|) '' K) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            (fun _ _ _ => Finset.sum_nonneg fun _ _ => sSup_abs_image_nonneg _ K)
  have hb1 : |T₁ f| ≤ C₁ * seminorm N K f.1 :=
    le_trans (hbd₁ f hf) (mul_le_mul_of_nonneg_left (hmono N₁ (le_max_left _ _)) hC₁)
  have hb2 : |T₂ f| ≤ C₂ * seminorm N K f.1 :=
    le_trans (hbd₂ f hf) (mul_le_mul_of_nonneg_left (hmono N₂ (le_max_right _ _)) hC₂)
  calc |(T₁ + T₂) f| = |T₁ f + T₂ f| := rfl
    _ ≤ |T₁ f| + |T₂ f| := abs_add_le _ _
    _ ≤ (C₁ + C₂) * seminorm N K f.1 := by linarith

private lemma isDist_smul {Ω : Set (ℝ × ℝ)} (c : ℝ) {T : TestFunc Ω →ₗ[ℝ] ℝ} (hT : IsDist T) :
    IsDist (c • T) := by
  intro K hK hKΩ
  obtain ⟨N, C, hC, hbd⟩ := hT K hK hKΩ
  refine ⟨N, |c| * C, mul_nonneg (abs_nonneg c) hC, fun f hf => ?_⟩
  change |c * T f| ≤ _
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd f hf) (abs_nonneg c)

private lemma isDist_point_deriv (a b : ℕ) :
    IsDist
      ({ toFun := fun f : TestFunc plane => iterPartial a b f.1 (0, 0)
         map_add' := fun f g => by
           change iterPartial a b (f.1 + g.1) (0, 0) = _
           rw [iterPartial_add a b f.2.1 g.2.1]; rfl
         map_smul' := fun c f => by
           change iterPartial a b (c • f.1) (0, 0) = _
           rw [iterPartial_smul a b c f.2.1]; rfl } : TestFunc plane →ₗ[ℝ] ℝ) := by
  intro K hK _
  refine ⟨max a b, 1, by norm_num, fun f hf => ?_⟩
  change |iterPartial a b f.1 (0, 0)| ≤ _
  rw [one_mul]
  by_cases h0 : (0, 0) ∈ K
  · exact abs_iterPartial_le_seminorm (le_max_left a b) (le_max_right a b) f.2.1 hK h0
  · have hzero : iterPartial a b f.1 (0, 0) = 0 := by
      have hnot : (0, 0) ∉ tsupport (iterPartial a b f.1) :=
        fun h => h0 (hf (tsupport_iterPartial_subset a b f.1 h))
      exact image_eq_zero_of_notMem_tsupport hnot
    rw [hzero, abs_zero]
    exact seminorm_nonneg _ _ _

private lemma point_dist_structure {W : TestFunc plane →ₗ[ℝ] ℝ} (hW : IsDist W)
    (hsupp : ∀ f : TestFunc puncturedPlane, W (includeTest (Set.subset_univ _) f) = 0) :
    ∃ (M : ℕ) (c : ℕ → ℕ → ℝ),
      c 0 0 = W ⟨psi 1, contDiff_psi 1, hasCompactSupport_psi zero_lt_one, Set.subset_univ _⟩ ∧
      ∀ f : TestFunc plane,
        W f = ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
          c a b * iterPartial a b f.1 (0, 0) := by
  let K : Set (ℝ × ℝ) := Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨N, C, hC, hbd⟩ := hW K hK (Set.subset_univ _)
  let M : ℕ := 2 * N
  let monom : ℕ → ℕ → TestFunc plane := fun a b =>
    ⟨fun p : ℝ × ℝ => psi 1 p * (p.1 ^ a * p.2 ^ b),
      (contDiff_psi 1).mul ((contDiff_fst.pow a).mul (contDiff_snd.pow b)),
      (hasCompactSupport_psi zero_lt_one).mul_right,
      Set.subset_univ _⟩
  let c : ℕ → ℕ → ℝ := fun a b =>
    if a + b ≤ M then W (monom a b) / ((a.factorial * b.factorial : ℕ) : ℝ) else 0
  have hc00 : c 0 0 =
      W ⟨psi 1, contDiff_psi 1, hasCompactSupport_psi zero_lt_one, Set.subset_univ _⟩ := by
    have hmon0 : monom 0 0 =
        ⟨psi 1, contDiff_psi 1, hasCompactSupport_psi zero_lt_one, Set.subset_univ _⟩ := by
      apply Subtype.ext; funext p; simp [monom]
    simp [c, hmon0]
  refine ⟨M, c, hc00, fun f => ?_⟩
  let P : ℝ × ℝ → ℝ := fun p =>
    ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      if a + b ≤ M then
        (iterPartial a b f.1 (0, 0) / ((a.factorial * b.factorial : ℕ) : ℝ)) * (p.1 ^ a * p.2 ^ b)
      else 0
  have hP_smooth : ContDiff ℝ ∞ P := by
    refine ContDiff.sum fun a _ => ContDiff.sum fun b _ => ?_
    split_ifs
    · exact contDiff_const.mul ((contDiff_fst.pow a).mul (contDiff_snd.pow b))
    · exact contDiff_const
  let R : ℝ × ℝ → ℝ := fun p => f.1 p - P p
  have hR_smooth : ContDiff ℝ ∞ R := f.2.1.sub hP_smooth
  have hR_van : ∀ a b : ℕ, a + b ≤ M → iterPartial a b R (0, 0) = 0 := by
    intro a b hab
    have hP_val : iterPartial a b P (0, 0) = iterPartial a b f.1 (0, 0) := by
      let coeff : ℕ → ℕ → ℝ := fun a' b' =>
        if a' + b' ≤ M then
          (iterPartial a' b' f.1 (0, 0) / ((a'.factorial * b'.factorial : ℕ) : ℝ))
        else 0
      have hcm : ∀ a' b' : ℕ,
          ContDiff ℝ ∞ (coeff a' b' • fun p : ℝ × ℝ => p.1 ^ a' * p.2 ^ b') := fun a' b' => by
        change ContDiff ℝ ∞ (fun p : ℝ × ℝ => coeff a' b' • (p.1 ^ a' * p.2 ^ b'))
        exact ((contDiff_fst.pow a').mul (contDiff_snd.pow b')).const_smul (coeff a' b')
      have hP_eq : P = ∑ a' ∈ Finset.range (M + 1), ∑ b' ∈ Finset.range (M + 1),
          coeff a' b' • (fun p : ℝ × ℝ => p.1 ^ a' * p.2 ^ b') := by
        funext p
        simp only [P, coeff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => ?_
        split_ifs <;> ring
      rw [hP_eq, iterPartial_finsetSum _ a b _ (fun a' _ => contDiff_finsetSum _ _ fun b' _ =>
        hcm a' b'), Finset.sum_apply]
      rw [Finset.sum_eq_single a]
      · rw [iterPartial_finsetSum _ a b _ (fun b' _ => hcm a b'), Finset.sum_apply]
        rw [Finset.sum_eq_single b]
        · rw [iterPartial_smul a b _ ((contDiff_fst.pow a).mul (contDiff_snd.pow b)),
            Pi.smul_apply, smul_eq_mul,
            iterPartial_prod_1D a b (show ContDiff ℝ ∞ (fun x : ℝ => x ^ a) from contDiff_id.pow a)
              (show ContDiff ℝ ∞ (fun y : ℝ => y ^ b) from contDiff_id.pow b) (0, 0),
            iteratedDeriv_pow_zero a a, iteratedDeriv_pow_zero b b, if_pos rfl, if_pos rfl]
          simp only [coeff, if_pos hab]
          have hfac : (((a.factorial * b.factorial : ℕ) : ℝ)) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b))
          push_cast at hfac ⊢
          field_simp [hfac]
        · intro b' _ hb'
          rw [iterPartial_smul a b _ ((contDiff_fst.pow a).mul (contDiff_snd.pow b')),
            Pi.smul_apply, smul_eq_mul,
            iterPartial_prod_1D a b (show ContDiff ℝ ∞ (fun x : ℝ => x ^ a) from contDiff_id.pow a)
              (show ContDiff ℝ ∞ (fun y : ℝ => y ^ b') from contDiff_id.pow b') (0, 0),
            iteratedDeriv_pow_zero b b', if_neg (Ne.symm hb'), mul_zero, mul_zero]
        · intro hb; exact False.elim (hb (Finset.mem_range.mpr (by omega)))
      · intro a' _ ha'
        rw [iterPartial_finsetSum _ a b _ (fun b' _ => hcm a' b'), Finset.sum_apply]
        refine Finset.sum_eq_zero fun b' _ => ?_
        rw [iterPartial_smul a b _ ((contDiff_fst.pow a').mul (contDiff_snd.pow b')),
          Pi.smul_apply, smul_eq_mul,
          iterPartial_prod_1D a b (show ContDiff ℝ ∞ (fun x : ℝ => x ^ a') from contDiff_id.pow a')
            (show ContDiff ℝ ∞ (fun y : ℝ => y ^ b') from contDiff_id.pow b') (0, 0),
          iteratedDeriv_pow_zero a a', if_neg (Ne.symm ha'), zero_mul, mul_zero]
      · intro ha; exact False.elim (ha (Finset.mem_range.mpr (by omega)))
    change iterPartial a b (f.1 - P) (0, 0) = 0
    rw [iterPartial_sub a b f.2.1 hP_smooth, Pi.sub_apply, hP_val, sub_self]
  let psiP : TestFunc plane :=
    ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
      (if a + b ≤ M then
        (iterPartial a b f.1 (0, 0) / ((a.factorial * b.factorial : ℕ) : ℝ))
      else 0) • monom a b
  have hpsiP_val : psiP.1 = fun p => psi 1 p * P p := by
    funext p
    simp only [psiP, P, Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, monom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  have hW_psiP : W psiP =
      ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        c a b * iterPartial a b f.1 (0, 0) := by
    simp only [psiP, map_sum, map_smul, smul_eq_mul, c]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  have hdiff_zero : W (f - psiP) = 0 := by
    have hvan_near : ∀ (g : TestFunc plane) {ε : ℝ}, 0 < ε →
        (∀ p : ℝ × ℝ, |p.1| < ε → |p.2| < ε → g.1 p = 0) → W g = 0 := by
      intro g ε hε hg0
      have hts : tsupport g.1 ⊆ puncturedPlane := by
        intro p hp
        change p ≠ (0, 0)
        intro h0
        subst h0
        have hopen : IsOpen {q : ℝ × ℝ | |q.1| < ε ∧ |q.2| < ε} :=
          (isOpen_lt continuous_fst.abs continuous_const).inter
            (isOpen_lt continuous_snd.abs continuous_const)
        have hdisj : Disjoint {q : ℝ × ℝ | |q.1| < ε ∧ |q.2| < ε} (Function.support g.1) := by
          rw [Set.disjoint_left]
          intro q hq hsupp_q
          exact hsupp_q (hg0 q hq.1 hq.2)
        have hnot : ((0 : ℝ), (0 : ℝ)) ∉ closure (Function.support g.1) := by
          rw [mem_closure_iff]
          push Not
          refine ⟨{q : ℝ × ℝ | |q.1| < ε ∧ |q.2| < ε}, hopen, ⟨by simpa, by simpa⟩, ?_⟩
          rw [Set.disjoint_iff_inter_eq_empty] at hdisj
          exact hdisj
        exact hnot hp
      exact hsupp ⟨g.1, g.2.1, g.2.2.1, hts⟩
    have hR_bound : ∀ i ≤ N, ∀ j ≤ N,
        ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
          ∀ p ∈ K, |iterPartial i j (psi ε * R) p| ≤ B * ε := by
      intro i hi j hj
      have hterm_bd : ∀ a ∈ Finset.range (i + 1), ∀ b ∈ Finset.range (j + 1),
          ∃ B : ℝ, 0 ≤ B ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ p ∈ K,
            |(i.choose a : ℝ) * (j.choose b : ℝ) *
              iterPartial a b (psi ε) p * iterPartial (i - a) (j - b) R p| ≤ B * ε := by
        intro a ha b hb
        have hai : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hbj : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
        obtain ⟨Mψ, hMψ, hbdψ⟩ := exists_bound_iterPartial_psi a b
        let k : ℕ := M + 1 - ((i - a) + (j - b))
        have hR_van_ij : ∀ u v : ℕ, u + v < k →
            iterPartial u v (iterPartial (i - a) (j - b) R) (0, 0) = 0 := by
          intro u v huv
          have hcomp : iterPartial u v (iterPartial (i - a) (j - b) R) =
              iterPartial (u + (i - a)) (v + (j - b)) R := by
            have hadd_x : ∀ m n : ℕ, ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g →
                iterPartial m 0 (iterPartial n 0 g) = iterPartial (m + n) 0 g := by
              intro m n g _
              unfold iterPartial
              simp only [Function.iterate_zero, id_eq]
              rw [← Function.iterate_add_apply]
            have hcomm : ∀ n₁ n₂ m₁ m₂ : ℕ, ∀ g : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g →
                iterPartial n₁ n₂ (iterPartial m₁ m₂ g) = iterPartial (n₁ + m₁) (n₂ + m₂) g := by
              intro n₁ n₂ m₁ m₂
              induction n₂ generalizing m₂ with
              | zero =>
                intro g hg
                unfold iterPartial
                simp only [Function.iterate_zero, id_eq, zero_add]
                rw [← Function.iterate_add_apply]
              | succ n₂ ihn =>
                intro g hg
                have hstep : iterPartial n₁ (n₂ + 1) (iterPartial m₁ m₂ g) =
                    iterPartial n₁ n₂ (partialY (iterPartial m₁ m₂ g)) :=
                  (iterPartial_partialY n₁ n₂ _).symm
                have hpy_comm : ∀ q : ℕ, ∀ g' : ℝ × ℝ → ℝ, ContDiff ℝ ∞ g' →
                    partialY (partialX^[q] g') = partialX^[q] (partialY g') := by
                  intro q; induction q with
                  | zero => intro g' _; rfl
                  | succ q ihq =>
                    intro g' hg'
                    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                      ← partialX_partialY_comm (contDiff_iterPartialX q hg'), ihq g' hg']
                have hpy_it : partialY (iterPartial m₁ m₂ g) = iterPartial m₁ (m₂ + 1) g := by
                  unfold iterPartial
                  rw [hpy_comm m₁ _ (contDiff_iterPartialY m₂ hg),
                    ← Function.iterate_succ_apply' partialY m₂]
                rw [hstep, hpy_it, ihn (m₂ + 1) g hg]
                congr 1; omega
            rw [hcomm u v (i - a) (j - b) R hR_smooth]
          rw [hcomp]
          exact hR_van _ _ (by omega)
        obtain ⟨CR, hCR, hbdR⟩ := vanish_bound (contDiff_iterPartial (i - a) (j - b) hR_smooth) k
          hR_van_ij
        refine ⟨(i.choose a : ℝ) * (j.choose b : ℝ) * Mψ * CR * (4 : ℝ) ^ k, by positivity,
          fun {ε} hε hε1 p hp => ?_⟩
        by_cases hpin : p ∈ Set.Icc (-2 * ε) (2 * ε) ×ˢ Set.Icc (-2 * ε) (2 * ε)
        · have hnorm_p : |p.1| + |p.2| ≤ 4 * ε := by
            rcases hpin with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
            have hax : |p.1| ≤ 2 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
            have hay : |p.2| ≤ 2 * ε := abs_le.mpr ⟨by linarith, by linarith⟩
            linarith
          have hR_p : |iterPartial (i - a) (j - b) R p| ≤ CR * (4 * ε) ^ k :=
            le_trans (hbdR p hp) (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hnorm_p k) hCR)
          have hψ_p : |iterPartial a b (psi ε) p| ≤ Mψ * (ε⁻¹) ^ (a + b) := hbdψ hε p
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (Nat.cast_nonneg _)]
          have hprod : |iterPartial a b (psi ε) p| * |iterPartial (i - a) (j - b) R p| ≤
              (Mψ * (ε⁻¹) ^ (a + b)) * (CR * (4 * ε) ^ k) :=
            mul_le_mul hψ_p hR_p (abs_nonneg _) (by positivity)
          have hexp : a + b < k := by omega
          have hpow_simp : (ε⁻¹) ^ (a + b) * (4 * ε) ^ k = (4 : ℝ) ^ k * ε ^ (k - (a + b)) := by
            have hk_eq : k = (a + b) + (k - (a + b)) := by omega
            have hεk : ε ^ k = ε ^ (a + b) * ε ^ (k - (a + b)) := by
              conv_lhs => rw [hk_eq, pow_add]
            have hcancel : (ε⁻¹) ^ (a + b) * ε ^ (a + b) = 1 := by
              rw [← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]
            rw [mul_pow, hεk]
            calc (ε⁻¹) ^ (a + b) * ((4 : ℝ) ^ k * (ε ^ (a + b) * ε ^ (k - (a + b))))
                = (4 : ℝ) ^ k * ((ε⁻¹) ^ (a + b) * ε ^ (a + b)) * ε ^ (k - (a + b)) := by ring
              _ = (4 : ℝ) ^ k * ε ^ (k - (a + b)) := by rw [hcancel, mul_one]
          have hε_pow : ε ^ (k - (a + b)) ≤ ε := by
            have hge1 : 1 ≤ k - (a + b) := by omega
            calc ε ^ (k - (a + b)) ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le hε1 hge1
              _ = ε := pow_one ε
          calc (i.choose a : ℝ) * (j.choose b : ℝ) *
                  |iterPartial a b (psi ε) p| * |iterPartial (i - a) (j - b) R p|
              = (i.choose a : ℝ) * (j.choose b : ℝ) *
                  (|iterPartial a b (psi ε) p| * |iterPartial (i - a) (j - b) R p|) := by ring
            _ ≤ (i.choose a : ℝ) * (j.choose b : ℝ) *
                  ((Mψ * (ε⁻¹) ^ (a + b)) * (CR * (4 * ε) ^ k)) :=
                mul_le_mul_of_nonneg_left hprod (by positivity)
            _ = (i.choose a : ℝ) * (j.choose b : ℝ) * Mψ * CR *
                  ((ε⁻¹) ^ (a + b) * (4 * ε) ^ k) := by ring
            _ = (i.choose a : ℝ) * (j.choose b : ℝ) * Mψ * CR *
                  ((4 : ℝ) ^ k * ε ^ (k - (a + b))) := by rw [hpow_simp]
            _ ≤ (i.choose a : ℝ) * (j.choose b : ℝ) * Mψ * CR * ((4 : ℝ) ^ k * ε) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hε_pow (by positivity))
                  (by positivity)
            _ = (i.choose a : ℝ) * (j.choose b : ℝ) * Mψ * CR * (4 : ℝ) ^ k * ε := by ring
        · have hzero : iterPartial a b (psi ε) p = 0 := by
            have hnot : p ∉ tsupport (iterPartial a b (psi ε)) :=
              fun h => hpin (tsupport_psi_subset hε (tsupport_iterPartial_subset a b (psi ε) h))
            exact image_eq_zero_of_notMem_tsupport hnot
          rw [hzero, mul_zero, zero_mul, abs_zero]
          positivity
      choose B hB_nn hB_bd using hterm_bd
      let B' : ℕ → ℕ → ℝ := fun a b =>
        if h : a ∈ Finset.range (i + 1) ∧ b ∈ Finset.range (j + 1) then B a h.1 b h.2 else 0
      let Btot : ℝ := ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), B' a b
      refine ⟨Btot, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
          dsimp only [B']
          split_ifs with h
          · exact hB_nn a h.1 b h.2
          · exact le_rfl,
        fun {ε} hε hε1 p hp => ?_⟩
      rw [iterPartial_mul i j (contDiff_psi ε) hR_smooth p]
      calc |∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
              (i.choose a : ℝ) * (j.choose b : ℝ) *
                iterPartial a b (psi ε) p * iterPartial (i - a) (j - b) R p|
          ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
              |(i.choose a : ℝ) * (j.choose b : ℝ) *
                iterPartial a b (psi ε) p * iterPartial (i - a) (j - b) R p| := by
            calc _ ≤ ∑ a ∈ Finset.range (i + 1),
                    |∑ b ∈ Finset.range (j + 1),
                      (i.choose a : ℝ) * (j.choose b : ℝ) *
                        iterPartial a b (psi ε) p * iterPartial (i - a) (j - b) R p| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1), B' a b * ε := by
            refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
            have hB'_eq : B' a b = B a ha b hb := dif_pos ⟨ha, hb⟩
            rw [hB'_eq]
            exact hB_bd a ha b hb hε hε1 p hp
        _ = Btot * ε := by
            simp only [Btot, Finset.sum_mul]
    choose Bij hBij_nn hBij_bd using hR_bound
    let Bij' : ℕ → ℕ → ℝ := fun i j => if h : i ≤ N ∧ j ≤ N then Bij i h.1 j h.2 else 0
    have hBij'_nn : ∀ i j : ℕ, 0 ≤ Bij' i j := fun i j => by
      dsimp only [Bij']; split_ifs with h; exact hBij_nn i h.1 j h.2; exact le_rfl
    let Bmax : ℝ := ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), Bij' i j
    have hBmax_nn : 0 ≤ Bmax := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hBij'_nn i j
    have hsmall : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        |W (f - psiP)| ≤ C * ((N + 1) * (N + 1) : ℕ) * Bmax * ε := by
      intro ε hε hε1
      let gε : TestFunc plane :=
        ⟨psi ε * R, (contDiff_psi ε).mul hR_smooth, (hasCompactSupport_psi hε).mul_right,
          Set.subset_univ _⟩
      have heqW : W (f - psiP) = W gε := by
        have hsub0 : W ((f - psiP) - gε) = 0 := by
          refine hvan_near _ hε fun p hx hy => ?_
          change f.1 p - psiP.1 p - psi ε p * R p = 0
          rw [hpsiP_val]
          dsimp only
          rw [psi_eq_one hε hx.le hy.le, psi_eq_one zero_lt_one (by linarith) (by linarith)]
          simp only [R]; ring
        rw [map_sub] at hsub0
        linarith
      rw [heqW]
      have hts_gε : tsupport gε.1 ⊆ K := fun p hp => by
        have h1 := tsupport_psi_subset hε (tsupport_mul_subset_left hp)
        exact ⟨⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩,
          ⟨by linarith [h1.2.1], by linarith [h1.2.2]⟩⟩
      have h1 := hbd gε hts_gε
      have h2 : seminorm N K gε.1 ≤ ((N + 1) * (N + 1) : ℕ) * (Bmax * ε) := by
        refine seminorm_le_of_bound (mul_nonneg hBmax_nn hε.le) fun i hi j hj p hp => ?_
        have hle_sum : Bij i hi j hj ≤ Bmax := by
          have heq' : Bij i hi j hj = Bij' i j := by
            dsimp only [Bij']; rw [dif_pos (⟨hi, hj⟩ : i ≤ N ∧ j ≤ N)]
          rw [heq']
          have hinner : Bij' i j ≤ ∑ b ∈ Finset.range (N + 1), Bij' i b :=
            Finset.single_le_sum (fun b _ => hBij'_nn i b) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
          exact le_trans hinner (Finset.single_le_sum
            (fun a _ => Finset.sum_nonneg fun b _ => hBij'_nn a b)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
        exact le_trans (hBij_bd i hi j hj hε hε1 p hp) (mul_le_mul_of_nonneg_right hle_sum hε.le)
      calc |W gε| ≤ C * seminorm N K gε.1 := h1
        _ ≤ C * (((N + 1) * (N + 1) : ℕ) * (Bmax * ε)) := mul_le_mul_of_nonneg_left h2 hC
        _ = C * ((N + 1) * (N + 1) : ℕ) * Bmax * ε := by ring
    by_contra hne
    have hpos : 0 < |W (f - psiP)| := abs_pos.mpr hne
    let D : ℝ := C * ((N + 1) * (N + 1) : ℕ) * Bmax + 1
    have hD_pos : 0 < D := by positivity
    let ε : ℝ := min 1 (|W (f - psiP)| / (2 * D))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hpos (by positivity))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_le2 : ε ≤ |W (f - psiP)| / (2 * D) := min_le_right _ _
    have hle := hsmall hε_pos hε_le1
    have hlt : C * ((N + 1) * (N + 1) : ℕ) * Bmax * ε < |W (f - psiP)| := by
      calc C * ((N + 1) * (N + 1) : ℕ) * Bmax * ε
          ≤ D * ε := mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
        _ ≤ D * (|W (f - psiP)| / (2 * D)) := mul_le_mul_of_nonneg_left hε_le2 hD_pos.le
        _ = |W (f - psiP)| / 2 := by field_simp [hD_pos.ne']
        _ < |W (f - psiP)| := by linarith
    linarith
  rw [map_sub] at hdiff_zero
  linarith

/-! ### Section 4: Parametric interval integrals and compact-support Poincaré decomposition -/

private def paramGradCLM (H : ℝ × ℝ → ℝ → ℝ) (p : ℝ × ℝ) (u : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (partialX (fun q => H q u) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (partialY (fun q => H q u) p) • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma param_partialX_eq {H : ℝ × ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => H q.1 q.2)) (p : ℝ × ℝ) (u : ℝ) :
    partialX (fun q => H q u) p =
      fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => H q.1 q.2) (p, u) ((1, 0), 0) := by
  have h1 : HasDerivAt (fun x : ℝ => ((x, p.2), u)) ((1, 0), 0) p.1 :=
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).prodMk (hasDerivAt_const p.1 u)
  have h2 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => H q.1 q.2)
      (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => H q.1 q.2) (p, u)) (p, u) :=
    (hH.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact (h2.comp_hasDerivAt p.1 h1).deriv

private lemma param_partialY_eq {H : ℝ × ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => H q.1 q.2)) (p : ℝ × ℝ) (u : ℝ) :
    partialY (fun q => H q u) p =
      fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => H q.1 q.2) (p, u) ((0, 1), 0) := by
  have h1 : HasDerivAt (fun y : ℝ => ((p.1, y), u)) ((0, 1), 0) p.2 :=
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).prodMk (hasDerivAt_const p.2 u)
  have h2 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => H q.1 q.2)
      (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => H q.1 q.2) (p, u)) (p, u) :=
    (hH.differentiable (by simp)).differentiableAt.hasFDerivAt
  exact (h2.comp_hasDerivAt p.2 h1).deriv

private lemma contDiff_param_partialX {H : ℝ × ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => H q.1 q.2)) :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => partialX (fun r => H r q.2) q.1) := by
  have heq : (fun q : (ℝ × ℝ) × ℝ => partialX (fun r => H r q.2) q.1) =
      fun q => fderiv ℝ (fun r : (ℝ × ℝ) × ℝ => H r.1 r.2) q ((1, 0), 0) :=
    funext fun q => param_partialX_eq hH q.1 q.2
  rw [heq]
  exact (hH.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_param_partialY {H : ℝ × ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => H q.1 q.2)) :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => partialY (fun r => H r q.2) q.1) := by
  have heq : (fun q : (ℝ × ℝ) × ℝ => partialY (fun r => H r q.2) q.1) =
      fun q => fderiv ℝ (fun r : (ℝ × ℝ) × ℝ => H r.1 r.2) q ((0, 1), 0) :=
    funext fun q => param_partialY_eq hH q.1 q.2
  rw [heq]
  exact (hH.fderiv_right (by simp)).clm_apply contDiff_const

private lemma hasFDerivAt_paramGradCLM {H : ℝ × ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => H q.1 q.2)) (p : ℝ × ℝ) (u : ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ => H q u) (paramGradCLM H p u) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q, u))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ) |>.prod 0) p :=
    (hasFDerivAt_id p).prodMk (hasFDerivAt_const u p)
  have h2 : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => H q.1 q.2)
      (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => H q.1 q.2) (p, u)) (p, u) :=
    (hH.differentiable (by simp)).differentiableAt.hasFDerivAt
  refine (h2.comp p h1).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  have hvp : (v, (0 : ℝ)) = v.1 • (((1 : ℝ), (0 : ℝ)), (0 : ℝ)) +
      v.2 • (((0 : ℝ), (1 : ℝ)), (0 : ℝ)) := by ext <;> simp
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, paramGradCLM, add_apply, smul_apply, smul_eq_mul]
  rw [hvp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← param_partialX_eq hH, ← param_partialY_eq hH]
  change v.1 * partialX (fun q => H q u) p + v.2 * partialY (fun q => H q u) p =
    partialX (fun q => H q u) p * v.1 + partialY (fun q => H q u) p * v.2
  ring

private lemma hasFDerivAt_intervalIntegral_unit {H : ℝ × ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => H q.1 q.2)) (p₀ : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => ∫ u in (0 : ℝ)..1, H p u)
      (∫ u in (0 : ℝ)..1, paramGradCLM H p₀ u) p₀ := by
  have hF'_cont : Continuous (fun q : (ℝ × ℝ) × ℝ => paramGradCLM H q.1 q.2) :=
    ((contDiff_param_partialX hH).continuous.smul continuous_const).add
      ((contDiff_param_partialY hH).continuous.smul continuous_const)
  have hnorm_fst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa using norm_fst_le v
  have hnorm_snd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa using norm_snd_le v
  let g : (ℝ × ℝ) × ℝ → ℝ := fun q =>
    |partialX (fun r => H r q.2) q.1| + |partialY (fun r => H r q.2) q.1|
  have hg_cont : Continuous g :=
    (contDiff_param_partialX hH).continuous.abs.add (contDiff_param_partialY hH).continuous.abs
  have hnorm_le : ∀ p u, ‖paramGradCLM H p u‖ ≤ g (p, u) := by
    intro p u
    unfold paramGradCLM g
    calc ‖(partialX (fun q => H q u) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (partialY (fun q => H q u) p) • ContinuousLinearMap.snd ℝ ℝ ℝ‖
        ≤ ‖(partialX (fun q => H q u) p) • ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
            ‖(partialY (fun q => H q u) p) • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
      _ = |partialX (fun q => H q u) p| * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ +
            |partialY (fun q => H q u) p| * ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ |partialX (fun q => H q u) p| * 1 + |partialY (fun q => H q u) p| * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hnorm_fst (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hnorm_snd (abs_nonneg _))
      _ = |partialX (fun q => H q u) p| + |partialY (fun q => H q u) p| := by ring
  let s : Set (ℝ × ℝ) := Metric.closedBall p₀ 1
  have hs : s ∈ nhds p₀ := Metric.closedBall_mem_nhds p₀ zero_lt_one
  have hK : IsCompact (s ×ˢ Set.Icc (0 : ℝ) 1) := (isCompact_closedBall p₀ 1).prod isCompact_Icc
  obtain ⟨q₀, _, hq₀⟩ := hK.exists_isMaxOn
    (⟨(p₀, 0), Metric.mem_closedBall_self zero_le_one, by norm_num⟩)
    hg_cont.continuousOn
  have hbd : ∀ u ∈ Set.uIoc (0 : ℝ) 1, ∀ p ∈ s,
      ‖paramGradCLM H p u‖ ≤ g q₀ := by
    intro u hu p hp
    rw [Set.uIoc_of_le zero_le_one] at hu
    exact le_trans (hnorm_le p u) (hq₀ ⟨hp, hu.1.le, hu.2⟩)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (bound := fun _ => g q₀) hs ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun p =>
      (hH.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hH.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  · exact (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_uIoc]
    exact Filter.Eventually.of_forall hbd
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun u p _ => hasFDerivAt_paramGradCLM hH p u

private lemma contDiff_intervalIntegral_unit_nat (n : ℕ) :
    ∀ {H : ℝ × ℝ → ℝ → ℝ}, ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => H q.1 q.2) →
      ContDiff ℝ n (fun p : ℝ × ℝ => ∫ u in (0 : ℝ)..1, H p u) := by
  induction n with
  | zero =>
    intro H hH
    simp only [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hH.continuous 0 1
  | succ n ih =>
    intro H hH
    simp only [Nat.cast_succ]
    rw [contDiff_succ_iff_fderiv]
    have hHx_smooth := contDiff_param_partialX hH
    have hHy_smooth := contDiff_param_partialY hH
    refine ⟨fun p => (hasFDerivAt_intervalIntegral_unit hH p).differentiableAt, ?_, ?_⟩
    · simp
    · have hfd_eq : fderiv ℝ (fun p : ℝ × ℝ => ∫ u in (0 : ℝ)..1, H p u) =
          fun p => (∫ u in (0 : ℝ)..1, partialX (fun q => H q u) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (∫ u in (0 : ℝ)..1, partialY (fun q => H q u) p) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        funext p
        rw [(hasFDerivAt_intervalIntegral_unit hH p).fderiv]
        have hadd : (∫ u in (0 : ℝ)..1, paramGradCLM H p u) =
            (∫ u in (0 : ℝ)..1, (partialX (fun q => H q u) p) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
              (∫ u in (0 : ℝ)..1, (partialY (fun q => H q u) p) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
          refine intervalIntegral.integral_add ?_ ?_
          · exact ((hHx_smooth.continuous.comp (continuous_const.prodMk continuous_id)).smul
              continuous_const).intervalIntegrable 0 1
          · exact ((hHy_smooth.continuous.comp (continuous_const.prodMk continuous_id)).smul
              continuous_const).intervalIntegrable 0 1
        rw [hadd, intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const]
      rw [hfd_eq]
      exact ((ih hHx_smooth).smul contDiff_const).add ((ih hHy_smooth).smul contDiff_const)

private lemma contDiff_intervalIntegral_unit {H : ℝ × ℝ → ℝ → ℝ}
    (hH : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℝ => H q.1 q.2)) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => ∫ u in (0 : ℝ)..1, H p u) :=
  contDiff_infty.mpr fun n => contDiff_intervalIntegral_unit_nat n hH

private lemma contDiff_intervalIntegral_var {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (a : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => ∫ t in a..p.2, G (p.1, t)) := by
  have heq : (fun p : ℝ × ℝ => ∫ t in a..p.2, G (p.1, t)) =
      fun p => (p.2 - a) * ∫ u in (0 : ℝ)..1, G (p.1, a + u * (p.2 - a)) := by
    funext p
    by_cases hp : p.2 - a = 0
    · have ha : p.2 = a := sub_eq_zero.mp hp
      rw [ha, sub_self, zero_mul, intervalIntegral.integral_same]
    · have hsub := intervalIntegral.integral_comp_mul_add
        (fun t => G (p.1, t)) (a := (0 : ℝ)) (b := 1) (c := p.2 - a) (d := a) hp
      have h0 : (p.2 - a) * (0 : ℝ) + a = a := by ring
      have h1 : (p.2 - a) * (1 : ℝ) + a = p.2 := by ring
      rw [h0, h1] at hsub
      have hrew : (fun u : ℝ => G (p.1, a + u * (p.2 - a))) =
          fun u => G (p.1, (p.2 - a) * u + a) := by
        funext u; congr 1; ring
      rw [hrew, hsub, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]
  rw [heq]
  refine (contDiff_snd.sub contDiff_const).mul ?_
  refine contDiff_intervalIntegral_unit (H := fun p u => G (p.1, a + u * (p.2 - a))) ?_
  exact hG.comp ((contDiff_fst.comp contDiff_fst).prodMk
    (contDiff_const.add (contDiff_snd.mul ((contDiff_snd.comp contDiff_fst).sub contDiff_const))))

private lemma contDiff_intervalIntegral_const {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (a b : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ => ∫ t in a..b, G (x, t)) := by
  have h2 := contDiff_intervalIntegral_var hG a
  exact h2.comp (contDiff_id.prodMk contDiff_const)

private lemma partialY_intervalIntegral_var {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (a : ℝ)
    (p : ℝ × ℝ) :
    partialY (fun q : ℝ × ℝ => ∫ t in a..q.2, G (q.1, t)) p = G p := by
  unfold partialY
  have hcont : Continuous (fun t : ℝ => G (p.1, t)) :=
    hG.continuous.comp (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable a p.2)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).deriv

private lemma partialX_intervalIntegral_var {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (a : ℝ)
    (p : ℝ × ℝ) :
    partialX (fun q : ℝ × ℝ => ∫ t in a..q.2, G (q.1, t)) p =
      ∫ t in a..p.2, partialX G (p.1, t) := by
  unfold partialX
  let s : Set ℝ := Metric.closedBall p.1 1
  have hs : s ∈ nhds p.1 := Metric.closedBall_mem_nhds p.1 zero_lt_one
  have hK : IsCompact (s ×ˢ Set.uIcc a p.2) := (isCompact_closedBall p.1 1).prod isCompact_uIcc
  obtain ⟨q₀, _, hq₀⟩ := hK.exists_isMaxOn
    (⟨(p.1, a), Metric.mem_closedBall_self zero_le_one, Set.left_mem_uIcc⟩)
    (contDiff_partialX hG).continuous.norm.continuousOn
  let B : ℝ := ‖partialX G q₀‖
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (μ := volume)
    (F := fun x t => G (x, t))
    (F' := fun x t => (partialX G (x, t)) • ContinuousLinearMap.id ℝ ℝ)
    (bound := fun _ => B) hs
    (Filter.Eventually.of_forall fun x =>
      (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a p.2)
    (((contDiff_partialX hG).continuous.comp (continuous_const.prodMk continuous_id)).smul
      continuous_const).aestronglyMeasurable
    (by
      rw [ae_restrict_iff' measurableSet_uIoc]
      refine Filter.Eventually.of_forall fun t ht x hx => ?_
      have hmem : (x, t) ∈ s ×ˢ Set.uIcc a p.2 := ⟨hx, Set.uIoc_subset_uIcc ht⟩
      have h1 : ‖(partialX G (x, t)) • ContinuousLinearMap.id ℝ ℝ‖ = ‖partialX G (x, t)‖ := by
        rw [norm_smul, ContinuousLinearMap.norm_id, mul_one]
      rw [h1]
      exact hq₀ hmem)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t x _ => by
      have hd := hasDerivAt_partialX hG (x, t)
      exact hd.hasFDerivAt.congr_fderiv (by ext; simp))
  have hd : HasDerivAt (fun x : ℝ => ∫ t in a..p.2, G (x, t))
      (∫ t in a..p.2, partialX G (p.1, t)) p.1 := by
    have h1 := hfd.hasDerivAt
    rw [intervalIntegral.integral_smul_const] at h1
    simpa using h1
  exact hd.deriv

private lemma iterPartial_intervalIntegral_var (i : ℕ) {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (a : ℝ) (p : ℝ × ℝ) :
    partialX^[i] (fun q : ℝ × ℝ => ∫ t in a..q.2, G (q.1, t)) p =
      ∫ t in a..p.2, partialX^[i] G (p.1, t) := by
  induction i generalizing p with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hfun : partialX^[i] (fun q : ℝ × ℝ => ∫ t in a..q.2, G (q.1, t)) =
        fun q => ∫ t in a..q.2, partialX^[i] G (q.1, t) := funext ih
    rw [hfun, partialX_intervalIntegral_var (contDiff_iterPartialX i hG) a p]
    simp_rw [Function.iterate_succ_apply']

private def rhoRaw (t : ℝ) : ℝ := bump1D (4 * (t - 3 / 2))

private lemma contDiff_rhoRaw : ContDiff ℝ ∞ rhoRaw :=
  contDiff_bump1D.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

private lemma rhoRaw_nonneg (t : ℝ) : 0 ≤ rhoRaw t := bump1D_nonneg _

private lemma tsupport_rhoRaw_subset : tsupport rhoRaw ⊆ Set.Icc 1 2 := by
  refine closure_minimal (fun t ht => ?_) isClosed_Icc
  have hlt : |4 * (t - 3 / 2)| < 2 := by
    by_contra hge; push Not at hge; exact ht (bump1D_eq_zero hge)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hlt
  have h1 := abs_lt.mp (by linarith : |t - 3 / 2| < 1 / 2)
  exact ⟨by linarith, by linarith⟩

private lemma integral_rhoRaw_pos : 0 < ∫ t : ℝ, rhoRaw t := by
  have hint : Integrable rhoRaw :=
    contDiff_rhoRaw.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
        (subset_closure.trans tsupport_rhoRaw_subset))
  have hsub : Set.Icc (5 / 4 : ℝ) (7 / 4) ⊆ Set.univ := Set.subset_univ _
  have h1 : ∀ t ∈ Set.Icc (5 / 4 : ℝ) (7 / 4), rhoRaw t = 1 := by
    intro t ⟨ht1, ht2⟩
    apply bump1D_eq_one
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h4 : |t - 3 / 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hle : ∫ t in Set.Icc (5 / 4 : ℝ) (7 / 4), rhoRaw t ≤ ∫ t : ℝ, rhoRaw t :=
    setIntegral_le_integral hint (Filter.Eventually.of_forall rhoRaw_nonneg)
  have hval : ∫ t in Set.Icc (5 / 4 : ℝ) (7 / 4), rhoRaw t = 1 / 2 := by
    rw [setIntegral_congr_fun measurableSet_Icc h1, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by norm_num)]
    norm_num
  linarith

private def rho (t : ℝ) : ℝ := (∫ s : ℝ, rhoRaw s)⁻¹ * rhoRaw t

private lemma contDiff_rho : ContDiff ℝ ∞ rho :=
  contDiff_const.mul contDiff_rhoRaw

private lemma tsupport_rho_subset : tsupport rho ⊆ Set.Icc 1 2 := fun _ ht =>
  tsupport_rhoRaw_subset (tsupport_mul_subset_right ht)

private lemma integral_rho : ∫ t : ℝ, rho t = 1 := by
  unfold rho
  rw [integral_const_mul, inv_mul_cancel₀ integral_rhoRaw_pos.ne']

private lemma intervalIntegral_rho {a b : ℝ} (ha : a ≤ 1) (hb : 2 ≤ b) :
    ∫ t in a..b, rho t = 1 := by
  rw [intervalIntegral.integral_of_le (by linarith : a ≤ b),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hEq : ∫ t in Set.Icc a b, rho t = ∫ t : ℝ, rho t := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hnot : t ∉ Set.Icc 1 2 := by
      intro hmem
      exact ht ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    exact image_eq_zero_of_notMem_tsupport (fun h => hnot (tsupport_rho_subset h))
  rw [hEq, integral_rho]

private def chi (p : ℝ × ℝ) : ℝ := rho p.1 * rho p.2

private lemma contDiff_chi : ContDiff ℝ ∞ chi :=
  (contDiff_rho.comp contDiff_fst).mul (contDiff_rho.comp contDiff_snd)

private lemma tsupport_chi_subset : tsupport chi ⊆ Set.Icc 1 2 ×ˢ Set.Icc 1 2 := by
  refine closure_minimal (fun p hp => ?_) (isClosed_Icc.prod isClosed_Icc)
  have h1 : rho p.1 ≠ 0 := fun h => hp (by simp [chi, h])
  have h2 : rho p.2 ≠ 0 := fun h => hp (by simp [chi, h])
  exact ⟨tsupport_rho_subset (subset_closure h1), tsupport_rho_subset (subset_closure h2)⟩

private def chiTest : TestFunc puncturedPlane :=
  ⟨chi, contDiff_chi,
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
      (subset_closure.trans tsupport_chi_subset),
    tsupport_chi_subset.trans fun p hp => by
      change p ≠ (0, 0)
      intro h0
      subst h0
      linarith [hp.1.1]⟩

private lemma exists_box_of_compact {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ R : ℝ, 3 ≤ R ∧ K ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℝ × ℝ)
  let R : ℝ := max 3 (r + 1)
  refine ⟨R, le_max_left 3 (r + 1), fun p hp => ?_⟩
  have h1 := hr hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at h1
  have hrR : r ≤ R - 1 := by linarith [le_max_right 3 (r + 1)]
  have hx : |p.1| ≤ R - 1 := le_trans (le_max_left _ _) (le_trans h1 hrR)
  have hy : |p.2| ≤ R - 1 := le_trans (le_max_right _ _) (le_trans h1 hrR)
  exact ⟨abs_le.mp hx, abs_le.mp hy⟩

private def cVal (f : TestFunc plane) : ℝ :=
  ∫ x : ℝ, ∫ y : ℝ, f.1 (x, y)

private lemma cVal_eq_interval {f : TestFunc plane} {R : ℝ} (hR : 1 ≤ R)
    (hf : tsupport f.1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1)) :
    cVal f = ∫ x in (-R)..R, ∫ y in (-R)..R, f.1 (x, y) := by
  unfold cVal
  have hinner : ∀ x : ℝ, ∫ y : ℝ, f.1 (x, y) = ∫ y in (-R)..R, f.1 (x, y) := by
    intro x
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    have hnot : (x, y) ∉ tsupport f.1 := fun h => by
      have hm := hf h
      exact hy ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩
    exact image_eq_zero_of_notMem_tsupport hnot
  simp_rw [hinner]
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  refine intervalIntegral_eq_zero_of_forall fun y _ => ?_
  have hnot : (x, y) ∉ tsupport f.1 := fun h => by
    have hm := hf h
    exact hx ⟨by linarith [hm.1.1], by linarith [hm.1.2]⟩
  exact image_eq_zero_of_notMem_tsupport hnot

private lemma cVal_add (f g : TestFunc plane) : cVal (f + g) = cVal f + cVal g := by
  obtain ⟨R, hR, hbox⟩ := exists_box_of_compact (f.2.2.1.union g.2.2.1)
  have hf : tsupport f.1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) :=
    Set.subset_union_left.trans hbox
  have hg : tsupport g.1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) :=
    Set.subset_union_right.trans hbox
  have hfg : tsupport (f + g).1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) :=
    (tsupport_add f.1 g.1).trans hbox
  rw [cVal_eq_interval (by linarith) hfg, cVal_eq_interval (by linarith) hf,
    cVal_eq_interval (by linarith) hg]
  have h1 : ∀ x : ℝ, ∫ y in (-R)..R, (f + g).1 (x, y) =
      (∫ y in (-R)..R, f.1 (x, y)) + ∫ y in (-R)..R, g.1 (x, y) := fun x =>
    intervalIntegral.integral_add
      ((f.2.1.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((g.2.1.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [h1]
  exact intervalIntegral.integral_add
    ((contDiff_intervalIntegral_const f.2.1 (-R) R).continuous.intervalIntegrable _ _)
    ((contDiff_intervalIntegral_const g.2.1 (-R) R).continuous.intervalIntegrable _ _)

private lemma cVal_smul (c : ℝ) (f : TestFunc plane) : cVal (c • f) = c * cVal f := by
  obtain ⟨R, hR, hf⟩ := exists_box_of_compact f.2.2.1
  have hcf : tsupport (c • f).1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) :=
    (tsupport_smul_subset_right (fun _ => c) f.1).trans hf
  rw [cVal_eq_interval (by linarith) hcf, cVal_eq_interval (by linarith) hf]
  have h1 : ∀ x : ℝ, ∫ y in (-R)..R, (c • f).1 (x, y) = c * ∫ y in (-R)..R, f.1 (x, y) := fun x =>
    intervalIntegral.integral_const_mul c _
  simp_rw [h1]
  exact intervalIntegral.integral_const_mul c _

private def gFunc (f : TestFunc plane) (p : ℝ × ℝ) : ℝ :=
  f.1 p - cVal f * chi p

private def AFunc (f : TestFunc plane) (x : ℝ) : ℝ :=
  ∫ s in Set.Iic x, ∫ t : ℝ, gFunc f (s, t)

private def alphaFunc (f : TestFunc plane) (p : ℝ × ℝ) : ℝ :=
  AFunc f p.1 * rho p.2

private def betaFunc (f : TestFunc plane) (p : ℝ × ℝ) : ℝ :=
  ∫ t in Set.Iic p.2, (gFunc f (p.1, t) - partialX (alphaFunc f) (p.1, t))

private lemma gFunc_tsupport_subset {f : TestFunc plane} {R : ℝ} (hR : 3 ≤ R)
    (hf : tsupport f.1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1)) :
    tsupport (gFunc f) ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) := by
  have hchi : tsupport chi ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) :=
    tsupport_chi_subset.trans fun p ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ =>
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  change tsupport (f.1 - (cVal f) • chi) ⊆ _
  refine (tsupport_sub _ _).trans (Set.union_subset hf ?_)
  exact (tsupport_smul_subset_right (fun _ : ℝ × ℝ => cVal f) chi).trans hchi

private lemma gFunc_smooth (f : TestFunc plane) : ContDiff ℝ ∞ (gFunc f) :=
  f.2.1.sub (contDiff_const.mul contDiff_chi)

private lemma integral_Iic_eq_interval {F : ℝ → ℝ} (hF : Continuous F) {R : ℝ} (hR : 1 ≤ R)
    (hsupp : ∀ s : ℝ, |s| ≥ R - 1 → F s = 0) (x : ℝ) :
    ∫ s in Set.Iic x, F s = ∫ s in (-R)..x, F s := by
  have hzero_le : ∀ s : ℝ, s ≤ -R → F s = 0 := fun s hs =>
    hsupp s (by rw [abs_of_neg (by linarith)]; linarith)
  by_cases hx : -R ≤ x
  · rw [intervalIntegral.integral_of_le hx]
    have hsplit : Set.Iic x = Set.Iic (-R) ∪ Set.Ioc (-R) x := by
      ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]; constructor
      · intro hs; by_cases h : s ≤ -R; exact Or.inl h; exact Or.inr ⟨lt_of_not_ge h, hs⟩
      · rintro (h | ⟨_, h⟩); linarith; exact h
    have hdisj : Disjoint (Set.Iic (-R)) (Set.Ioc (-R) x) := by
      rw [Set.disjoint_left]; intro s h1 h2; linarith [Set.mem_Iic.mp h1, h2.1]
    have hint1 : IntegrableOn F (Set.Iic (-R)) := by
      have h0 : Set.EqOn F 0 (Set.Iic (-R)) := fun s hs => hzero_le s hs
      exact integrableOn_zero.congr_fun h0.symm measurableSet_Iic
    have hint2 : IntegrableOn F (Set.Ioc (-R) x) :=
      (hF.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
    have hzero1 : ∫ s in Set.Iic (-R), F s = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero hzero_le
    rw [hzero1, zero_add]
  · push Not at hx
    have h1 : ∫ s in Set.Iic x, F s = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs => hzero_le s (le_trans hs hx.le)
    have h2 : ∫ s in (-R)..x, F s = 0 := by
      rw [intervalIntegral.integral_symm, neg_eq_zero]
      refine intervalIntegral_eq_zero_of_forall fun s hs => ?_
      rw [Set.uIcc_of_le hx.le] at hs
      exact hzero_le s hs.2
    rw [h1, h2]

private lemma AFunc_eq_interval {f : TestFunc plane} {R : ℝ} (hR : 3 ≤ R)
    (hf : tsupport f.1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1)) (x : ℝ) :
    AFunc f x = ∫ s in (-R)..x, ∫ t in (-R)..R, gFunc f (s, t) := by
  have hg := gFunc_tsupport_subset hR hf
  have hinner : ∀ s : ℝ, ∫ t : ℝ, gFunc f (s, t) = ∫ t in (-R)..R, gFunc f (s, t) := by
    intro s
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
    have hnot : (s, t) ∉ tsupport (gFunc f) := fun h => by
      have hm := hg h; exact ht ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩
    exact image_eq_zero_of_notMem_tsupport hnot
  unfold AFunc
  simp_rw [hinner]
  refine integral_Iic_eq_interval (contDiff_intervalIntegral_const (gFunc_smooth f) (-R) R).continuous
    (by linarith) (fun s hs => ?_) x
  refine intervalIntegral_eq_zero_of_forall fun t _ => ?_
  by_cases hlt : R - 1 < |s|
  · exact image_eq_zero_of_notMem_tsupport fun h => by
      have hm := abs_le.mpr (hg h).1; linarith
  · have hzero_on : ∀ u : ℝ, R - 1 < |u| → gFunc f (u, t) = 0 := fun u hu =>
      image_eq_zero_of_notMem_tsupport fun h => by
        have hm := abs_le.mpr (hg h).1; linarith
    have hcont : Continuous (fun u : ℝ => gFunc f (u, t)) :=
      (gFunc_smooth f).continuous.comp (continuous_id.prodMk continuous_const)
    have hlim : Tendsto (fun n : ℕ => gFunc f (s + (if 0 ≤ s then 1 else -1) / ((n + 1 : ℕ) : ℝ), t))
        atTop (nhds (gFunc f (s, t))) := by
      have harg : Tendsto (fun n : ℕ => s + (if 0 ≤ s then (1 : ℝ) else -1) / ((n + 1 : ℕ) : ℝ))
          atTop (nhds s) := by
        simpa using tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
      exact hcont.continuousAt.tendsto.comp harg
    have hev : ∀ n : ℕ, gFunc f (s + (if 0 ≤ s then 1 else -1) / ((n + 1 : ℕ) : ℝ), t) = 0 := by
      intro n
      apply hzero_on
      have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
      split_ifs with h0
      · have hs1 : |s| = s := abs_of_nonneg h0
        rw [abs_of_nonneg (by linarith)]
        linarith
      · push Not at h0
        have hneg : s + (-1) / ((n + 1 : ℕ) : ℝ) < 0 := by
          have : (-1 : ℝ) / ((n + 1 : ℕ) : ℝ) < 0 := by
            rw [neg_div]; exact neg_lt_zero.mpr hpos
          linarith
        have hs1 : |s| = -s := abs_of_neg h0
        rw [abs_of_neg hneg]
        have : (-1 : ℝ) / ((n + 1 : ℕ) : ℝ) = -(1 / ((n + 1 : ℕ) : ℝ)) := neg_div _ _
        linarith
    simp_rw [hev] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

private lemma AFunc_smooth (f : TestFunc plane) : ContDiff ℝ ∞ (AFunc f) := by
  obtain ⟨R, hR, hf⟩ := exists_box_of_compact f.2.2.1
  have heq : AFunc f = fun x => ∫ s in (-R)..x, ∫ t in (-R)..R, gFunc f (s, t) :=
    funext (AFunc_eq_interval hR hf)
  rw [heq]
  let F : ℝ × ℝ → ℝ := fun p => ∫ t in (-R)..R, gFunc f (p.2, t)
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_intervalIntegral_const (gFunc_smooth f) (-R) R).comp contDiff_snd
  exact (contDiff_intervalIntegral_var hF (-R)).comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

private lemma deriv_AFunc (f : TestFunc plane) (x : ℝ) :
    deriv (AFunc f) x = ∫ t : ℝ, gFunc f (x, t) := by
  obtain ⟨R, hR, hf⟩ := exists_box_of_compact f.2.2.1
  have hg := gFunc_tsupport_subset hR hf
  have heq : AFunc f = fun s => ∫ u in (-R)..s, ∫ t in (-R)..R, gFunc f (u, t) :=
    funext (AFunc_eq_interval hR hf)
  rw [heq]
  have hcont : Continuous (fun u : ℝ => ∫ t in (-R)..R, gFunc f (u, t)) :=
    (contDiff_intervalIntegral_const (gFunc_smooth f) (-R) R).continuous
  rw [(intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable (-R) x)
    hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).deriv]
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  have hnot : (x, t) ∉ tsupport (gFunc f) := fun h => by
    have hm := hg h; exact ht ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩
  exact image_eq_zero_of_notMem_tsupport hnot

private lemma integral_gFunc_eq_zero {f : TestFunc plane} {R : ℝ} (hR : 3 ≤ R)
    (hf : tsupport f.1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1)) :
    ∫ s in (-R)..R, ∫ t in (-R)..R, gFunc f (s, t) = 0 := by
  have hinner : ∀ s : ℝ, ∫ t in (-R)..R, gFunc f (s, t) =
      (∫ t in (-R)..R, f.1 (s, t)) - cVal f * rho s := by
    intro s
    unfold gFunc chi
    have hsub : ∫ t in (-R)..R, (f.1 (s, t) - cVal f * (rho s * rho t)) =
        (∫ t in (-R)..R, f.1 (s, t)) - ∫ t in (-R)..R, (cVal f * rho s) * rho t := by
      have hrew : (fun t : ℝ => f.1 (s, t) - cVal f * (rho s * rho t)) =
          fun t => f.1 (s, t) - (cVal f * rho s) * rho t := by funext t; ring
      rw [hrew]
      exact intervalIntegral.integral_sub
        ((f.2.1.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
        ((continuous_const.mul contDiff_rho.continuous).intervalIntegrable _ _)
    rw [hsub, intervalIntegral.integral_const_mul, intervalIntegral_rho (by linarith) (by linarith),
      mul_one]
  simp_rw [hinner]
  have hint1 : IntervalIntegrable (fun s : ℝ => ∫ t in (-R)..R, f.1 (s, t)) volume (-R) R :=
    (contDiff_intervalIntegral_const f.2.1 (-R) R).continuous.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s : ℝ => cVal f * rho s) volume (-R) R :=
    (continuous_const.mul contDiff_rho.continuous).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint1 hint2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_rho (by linarith) (by linarith),
    mul_one, ← cVal_eq_interval (by linarith) hf, sub_self]

private lemma AFunc_eq_zero_outside {f : TestFunc plane} {R : ℝ} (hR : 3 ≤ R)
    (hf : tsupport f.1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1))
    {x : ℝ} (hx : R ≤ |x|) :
    AFunc f x = 0 := by
  rw [AFunc_eq_interval hR hf x]
  have hg := gFunc_tsupport_subset hR hf
  have hzero_out : ∀ s : ℝ, R - 1 < |s| → ∫ t in (-R)..R, gFunc f (s, t) = 0 := fun s hs =>
    intervalIntegral_eq_zero_of_forall fun t _ =>
      image_eq_zero_of_notMem_tsupport fun h => by
        have hm := abs_le.mpr (hg h).1; linarith
  rcases le_abs.mp hx with hge | hle
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      ((contDiff_intervalIntegral_const (gFunc_smooth f) (-R) R).continuous.intervalIntegrable (-R) R)
      ((contDiff_intervalIntegral_const (gFunc_smooth f) (-R) R).continuous.intervalIntegrable R x)]
    rw [integral_gFunc_eq_zero hR hf, zero_add]
    refine intervalIntegral_eq_zero_of_forall fun s hs => ?_
    rw [Set.uIcc_of_le hge] at hs
    exact hzero_out s (by rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.1])
  · rw [intervalIntegral.integral_symm, neg_eq_zero]
    refine intervalIntegral_eq_zero_of_forall fun s hs => ?_
    rw [Set.uIcc_of_le (by linarith : x ≤ -R)] at hs
    exact hzero_out s (by rw [abs_of_neg (by linarith [hs.2])]; linarith [hs.2])

private lemma alphaFunc_smooth (f : TestFunc plane) : ContDiff ℝ ∞ (alphaFunc f) :=
  ((AFunc_smooth f).comp contDiff_fst).mul (contDiff_rho.comp contDiff_snd)

private lemma alphaFunc_tsupport_subset {f : TestFunc plane} {R : ℝ} (hR : 3 ≤ R)
    (hf : tsupport f.1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1)) :
    tsupport (alphaFunc f) ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
  refine closure_minimal (fun p hp => ?_) (isClosed_Icc.prod isClosed_Icc)
  have h1 : AFunc f p.1 ≠ 0 := fun h => hp (by simp [alphaFunc, h])
  have h2 : rho p.2 ≠ 0 := fun h => hp (by simp [alphaFunc, h])
  have hx : |p.1| < R := by
    by_contra hge; push Not at hge; exact h1 (AFunc_eq_zero_outside hR hf hge)
  have hy := tsupport_rho_subset (subset_closure h2)
  exact ⟨abs_le.mp hx.le, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩

private lemma partialX_alphaFunc (f : TestFunc plane) (p : ℝ × ℝ) :
    partialX (alphaFunc f) p = (∫ t : ℝ, gFunc f (p.1, t)) * rho p.2 := by
  have h1 := iterPartial_prod_1D 1 0 (AFunc_smooth f) contDiff_rho p
  change partialX (alphaFunc f) p = iteratedDeriv 1 (AFunc f) p.1 * rho p.2 at h1
  rw [h1, iteratedDeriv_one, deriv_AFunc]

private lemma betaFunc_eq_interval {f : TestFunc plane} {R : ℝ} (hR : 3 ≤ R)
    (hf : tsupport f.1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1))
    (p : ℝ × ℝ) :
    betaFunc f p = ∫ t in (-R)..p.2, (gFunc f (p.1, t) - partialX (alphaFunc f) (p.1, t)) := by
  have hg := gFunc_tsupport_subset hR hf
  unfold betaFunc
  have hcont : Continuous (fun t : ℝ => gFunc f (p.1, t) - partialX (alphaFunc f) (p.1, t)) :=
    ((gFunc_smooth f).sub (contDiff_partialX (alphaFunc_smooth f))).continuous.comp
      (continuous_const.prodMk continuous_id)
  refine integral_Iic_eq_interval hcont (by linarith) (fun t ht => ?_) p.2
  have h1 : gFunc f (p.1, t) = 0 := by
    by_cases hlt : R - 1 < |t|
    · exact image_eq_zero_of_notMem_tsupport fun h => by
        have hm := abs_le.mpr (hg h).2; linarith
    · have hcont_g : Continuous (fun u : ℝ => gFunc f (p.1, u)) :=
        (gFunc_smooth f).continuous.comp (continuous_const.prodMk continuous_id)
      have hlim : Tendsto (fun n : ℕ => gFunc f (p.1, t + (if 0 ≤ t then 1 else -1) / ((n + 1 : ℕ) : ℝ)))
          atTop (nhds (gFunc f (p.1, t))) := by
        have harg : Tendsto (fun n : ℕ => t + (if 0 ≤ t then (1 : ℝ) else -1) / ((n + 1 : ℕ) : ℝ))
            atTop (nhds t) := by
          simpa using tendsto_const_nhds.add
            (tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
        exact hcont_g.continuousAt.tendsto.comp harg
      have hev : ∀ n : ℕ, gFunc f (p.1, t + (if 0 ≤ t then 1 else -1) / ((n + 1 : ℕ) : ℝ)) = 0 := by
        intro n
        refine image_eq_zero_of_notMem_tsupport fun h => ?_
        have hm := abs_le.mpr (hg h).2
        have hpos : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
        split_ifs at hm with h0
        · have ht1 : |t| = t := abs_of_nonneg h0
          rw [abs_of_nonneg (by linarith)] at hm
          linarith
        · push Not at h0
          have hneg : t + (-1) / ((n + 1 : ℕ) : ℝ) < 0 := by
            rw [neg_div]; linarith
          have ht1 : |t| = -t := abs_of_neg h0
          rw [abs_of_neg hneg] at hm
          have : (-1 : ℝ) / ((n + 1 : ℕ) : ℝ) = -(1 / ((n + 1 : ℕ) : ℝ)) := neg_div _ _
          linarith
      simp_rw [hev] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
  have h2 : partialX (alphaFunc f) (p.1, t) = 0 := by
    rw [partialX_alphaFunc]
    have hrho0 : rho t = 0 := by
      by_cases hmem : t ∈ Set.Icc (1 : ℝ) 2
      · have ht2 : t = 2 := by
          have habs : |t| = t := abs_of_nonneg (by linarith [hmem.1])
          linarith [hmem.2]
        subst ht2
        unfold rho rhoRaw
        have hb0 : bump1D (4 * ((2 : ℝ) - 3 / 2)) = 0 := by
          apply bump1D_eq_zero
          norm_num
        rw [hb0, mul_zero]
      · exact image_eq_zero_of_notMem_tsupport fun h => hmem (tsupport_rho_subset h)
    rw [hrho0, mul_zero]
  rw [h1, h2, sub_self]

private lemma betaFunc_smooth (f : TestFunc plane) : ContDiff ℝ ∞ (betaFunc f) := by
  obtain ⟨R, hR, hf⟩ := exists_box_of_compact f.2.2.1
  have heq : betaFunc f = fun p =>
      ∫ t in (-R)..p.2, (gFunc f (p.1, t) - partialX (alphaFunc f) (p.1, t)) :=
    funext (betaFunc_eq_interval hR hf)
  rw [heq]
  exact contDiff_intervalIntegral_var
    ((gFunc_smooth f).sub (contDiff_partialX (alphaFunc_smooth f))) (-R)

private lemma partialY_betaFunc (f : TestFunc plane) (p : ℝ × ℝ) :
    partialY (betaFunc f) p = gFunc f p - partialX (alphaFunc f) p := by
  obtain ⟨R, hR, hf⟩ := exists_box_of_compact f.2.2.1
  have heq : betaFunc f = fun q =>
      ∫ t in (-R)..q.2, (gFunc f (q.1, t) - partialX (alphaFunc f) (q.1, t)) :=
    funext (betaFunc_eq_interval hR hf)
  rw [heq]
  exact partialY_intervalIntegral_var
    ((gFunc_smooth f).sub (contDiff_partialX (alphaFunc_smooth f))) (-R) p

private lemma betaFunc_tsupport_subset {f : TestFunc plane} {R : ℝ} (hR : 3 ≤ R)
    (hf : tsupport f.1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1)) :
    tsupport (betaFunc f) ⊆ Set.Icc (-R) R ×ˢ Set.Icc (-R) R := by
  have hg := gFunc_tsupport_subset hR hf
  have hzero_x : ∀ x : ℝ, R - 1 < |x| → ∀ t : ℝ,
      gFunc f (x, t) - partialX (alphaFunc f) (x, t) = 0 := by
    intro x hx t
    have h1 : gFunc f (x, t) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => by
        have hm := abs_le.mpr (hg h).1; linarith
    have h2 : partialX (alphaFunc f) (x, t) = 0 := by
      rw [partialX_alphaFunc]
      have hint0 : ∫ s : ℝ, gFunc f (x, s) = 0 :=
        integral_eq_zero_of_ae (Filter.Eventually.of_forall fun s =>
          image_eq_zero_of_notMem_tsupport fun h => by
            have hm := abs_le.mpr (hg h).1; linarith)
      rw [hint0, zero_mul]
    rw [h1, h2, sub_self]
  have hzero_y : ∀ x : ℝ, ∀ t : ℝ, R - 1 < |t| →
      gFunc f (x, t) - partialX (alphaFunc f) (x, t) = 0 := by
    intro x t ht
    have h1 : gFunc f (x, t) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => by
        have hm := abs_le.mpr (hg h).2; linarith
    have h2 : partialX (alphaFunc f) (x, t) = 0 := by
      rw [partialX_alphaFunc]
      have hrho0 : rho t = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => by
          have hm := tsupport_rho_subset h
          have : |t| ≤ 2 := by rw [abs_of_nonneg (by linarith [hm.1])]; exact hm.2
          linarith
      rw [hrho0, mul_zero]
    rw [h1, h2, sub_self]
  have hint_full : ∀ x : ℝ,
      ∫ t in (-R)..R, (gFunc f (x, t) - partialX (alphaFunc f) (x, t)) = 0 := by
    intro x
    have hi1 : IntervalIntegrable (fun t : ℝ => gFunc f (x, t)) volume (-R) R :=
      ((gFunc_smooth f).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ => partialX (alphaFunc f) (x, t)) volume (-R) R :=
      ((contDiff_partialX (alphaFunc_smooth f)).continuous.comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2]
    simp_rw [partialX_alphaFunc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral_rho (by linarith) (by linarith), mul_one]
    have heq : ∫ t in (-R)..R, gFunc f (x, t) = ∫ t : ℝ, gFunc f (x, t) := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
      exact image_eq_zero_of_notMem_tsupport fun h => by
        have hm := hg h; exact ht ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩
    rw [heq, sub_self]
  refine closure_minimal (fun p hp => ?_) (isClosed_Icc.prod isClosed_Icc)
  have hbeta_eq := betaFunc_eq_interval hR hf p
  have hx : |p.1| ≤ R := by
    by_contra hgt; push Not at hgt
    apply hp
    rw [hbeta_eq]
    exact intervalIntegral_eq_zero_of_forall fun t _ => hzero_x p.1 (by linarith) t
  have hy : |p.2| ≤ R := by
    by_contra hgt; push Not at hgt
    apply hp
    rw [hbeta_eq]
    rcases lt_abs.mp hgt with hpos | hneg
    · have hi1 : IntervalIntegrable
          (fun t : ℝ => gFunc f (p.1, t) - partialX (alphaFunc f) (p.1, t)) volume (-R) R :=
        (((gFunc_smooth f).sub (contDiff_partialX (alphaFunc_smooth f))).continuous.comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable (-R) R
      have hi2 : IntervalIntegrable
          (fun t : ℝ => gFunc f (p.1, t) - partialX (alphaFunc f) (p.1, t)) volume R p.2 :=
        (((gFunc_smooth f).sub (contDiff_partialX (alphaFunc_smooth f))).continuous.comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable R p.2
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hint_full p.1, zero_add]
      refine intervalIntegral_eq_zero_of_forall fun t ht => ?_
      rw [Set.uIcc_of_le hpos.le] at ht
      exact hzero_y p.1 t (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1])
    · rw [intervalIntegral.integral_symm, neg_eq_zero]
      refine intervalIntegral_eq_zero_of_forall fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith : p.2 ≤ -R)] at ht
      exact hzero_y p.1 t (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2])
  exact ⟨abs_le.mp hx, abs_le.mp hy⟩

private def alphaTest (f : TestFunc plane) : TestFunc plane :=
  ⟨alphaFunc f, alphaFunc_smooth f, by
    obtain ⟨R, hR, hf⟩ := exists_box_of_compact f.2.2.1
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
      (subset_closure.trans (alphaFunc_tsupport_subset hR hf)),
    Set.subset_univ _⟩

private def betaTest (f : TestFunc plane) : TestFunc plane :=
  ⟨betaFunc f, betaFunc_smooth f, by
    obtain ⟨R, hR, hf⟩ := exists_box_of_compact f.2.2.1
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
      (subset_closure.trans (betaFunc_tsupport_subset hR hf)),
    Set.subset_univ _⟩

private lemma alphaTest_add (f g : TestFunc plane) :
    alphaTest (f + g) = alphaTest f + alphaTest g := by
  apply Subtype.ext
  funext p
  obtain ⟨R, hR, hbox⟩ := exists_box_of_compact (f.2.2.1.union g.2.2.1)
  have hf : tsupport f.1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) :=
    Set.subset_union_left.trans hbox
  have hg : tsupport g.1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) :=
    Set.subset_union_right.trans hbox
  have hfg : tsupport (f + g).1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) :=
    (tsupport_add f.1 g.1).trans hbox
  change AFunc (f + g) p.1 * rho p.2 = AFunc f p.1 * rho p.2 + AFunc g p.1 * rho p.2
  rw [AFunc_eq_interval hR hfg, AFunc_eq_interval hR hf, AFunc_eq_interval hR hg]
  have hadd_g : ∀ s t : ℝ, gFunc (f + g) (s, t) = gFunc f (s, t) + gFunc g (s, t) := by
    intro s t; unfold gFunc; rw [cVal_add]; change f.1 (s, t) + g.1 (s, t) - _ = _; ring
  have hinner : ∀ s : ℝ, ∫ t in (-R)..R, gFunc (f + g) (s, t) =
      (∫ t in (-R)..R, gFunc f (s, t)) + ∫ t in (-R)..R, gFunc g (s, t) := by
    intro s; simp_rw [hadd_g]
    exact intervalIntegral.integral_add
      ((gFunc_smooth f).continuous.comp (continuous_const.prodMk continuous_id) |>.intervalIntegrable _ _)
      ((gFunc_smooth g).continuous.comp (continuous_const.prodMk continuous_id) |>.intervalIntegrable _ _)
  simp_rw [hinner]
  rw [intervalIntegral.integral_add
    ((contDiff_intervalIntegral_const (gFunc_smooth f) (-R) R).continuous.intervalIntegrable _ _)
    ((contDiff_intervalIntegral_const (gFunc_smooth g) (-R) R).continuous.intervalIntegrable _ _)]
  ring

private lemma alphaTest_smul (c : ℝ) (f : TestFunc plane) :
    alphaTest (c • f) = c • alphaTest f := by
  apply Subtype.ext
  funext p
  obtain ⟨R, hR, hf⟩ := exists_box_of_compact f.2.2.1
  have hcf : tsupport (c • f).1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) :=
    (tsupport_smul_subset_right (fun _ => c) f.1).trans hf
  change AFunc (c • f) p.1 * rho p.2 = c * (AFunc f p.1 * rho p.2)
  rw [AFunc_eq_interval hR hcf, AFunc_eq_interval hR hf]
  have hsm_g : ∀ s t : ℝ, gFunc (c • f) (s, t) = c * gFunc f (s, t) := by
    intro s t; unfold gFunc; rw [cVal_smul]; change c * f.1 (s, t) - _ = _; ring
  have hinner : ∀ s : ℝ, ∫ t in (-R)..R, gFunc (c • f) (s, t) =
      c * ∫ t in (-R)..R, gFunc f (s, t) := by
    intro s; simp_rw [hsm_g]; exact intervalIntegral.integral_const_mul c _
  simp_rw [hinner]
  rw [intervalIntegral.integral_const_mul]
  ring

private lemma betaTest_add (f g : TestFunc plane) :
    betaTest (f + g) = betaTest f + betaTest g := by
  apply Subtype.ext
  funext p
  obtain ⟨R, hR, hbox⟩ := exists_box_of_compact (f.2.2.1.union g.2.2.1)
  have hf : tsupport f.1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) :=
    Set.subset_union_left.trans hbox
  have hg : tsupport g.1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) :=
    Set.subset_union_right.trans hbox
  have hfg : tsupport (f + g).1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) :=
    (tsupport_add f.1 g.1).trans hbox
  change betaFunc (f + g) p = betaFunc f p + betaFunc g p
  rw [betaFunc_eq_interval hR hfg, betaFunc_eq_interval hR hf, betaFunc_eq_interval hR hg]
  have hα_add : alphaFunc (f + g) = alphaFunc f + alphaFunc g := congrArg Subtype.val (alphaTest_add f g)
  have hp_add : partialX (alphaFunc (f + g)) = partialX (alphaFunc f) + partialX (alphaFunc g) := by
    rw [hα_add, partialX_add (alphaFunc_smooth f) (alphaFunc_smooth g)]
  have hterm : ∀ t : ℝ, gFunc (f + g) (p.1, t) - partialX (alphaFunc (f + g)) (p.1, t) =
      (gFunc f (p.1, t) - partialX (alphaFunc f) (p.1, t)) +
        (gFunc g (p.1, t) - partialX (alphaFunc g) (p.1, t)) := by
    intro t
    rw [hp_add, Pi.add_apply]
    unfold gFunc; rw [cVal_add, Submodule.coe_add, Pi.add_apply]; ring
  simp_rw [hterm]
  exact intervalIntegral.integral_add
    (((gFunc_smooth f).sub (contDiff_partialX (alphaFunc_smooth f))).continuous.comp
      (continuous_const.prodMk continuous_id) |>.intervalIntegrable _ _)
    (((gFunc_smooth g).sub (contDiff_partialX (alphaFunc_smooth g))).continuous.comp
      (continuous_const.prodMk continuous_id) |>.intervalIntegrable _ _)

private lemma betaTest_smul (c : ℝ) (f : TestFunc plane) :
    betaTest (c • f) = c • betaTest f := by
  apply Subtype.ext
  funext p
  obtain ⟨R, hR, hf⟩ := exists_box_of_compact f.2.2.1
  have hcf : tsupport (c • f).1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) :=
    (tsupport_smul_subset_right (fun _ => c) f.1).trans hf
  change betaFunc (c • f) p = c * betaFunc f p
  rw [betaFunc_eq_interval hR hcf, betaFunc_eq_interval hR hf]
  have hα_sm : alphaFunc (c • f) = c • alphaFunc f := congrArg Subtype.val (alphaTest_smul c f)
  have hp_sm : partialX (alphaFunc (c • f)) = c • partialX (alphaFunc f) := by
    rw [hα_sm, partialX_smul c (alphaFunc_smooth f)]
  have hterm : ∀ t : ℝ, gFunc (c • f) (p.1, t) - partialX (alphaFunc (c • f)) (p.1, t) =
      c * (gFunc f (p.1, t) - partialX (alphaFunc f) (p.1, t)) := by
    intro t
    rw [hp_sm, Pi.smul_apply, smul_eq_mul]
    unfold gFunc; rw [cVal_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hterm]
  exact intervalIntegral.integral_const_mul c _

private lemma poincare_decomp (f : TestFunc plane) :
    f = cVal f • includeTest (Set.subset_univ _) chiTest +
      testPartialX (alphaTest f) + testPartialY (betaTest f) := by
  apply Subtype.ext
  funext p
  change f.1 p = cVal f * chi p + partialX (alphaFunc f) p + partialY (betaFunc f) p
  rw [partialY_betaFunc f p]
  unfold gFunc
  ring

private lemma poincare_seminorm_bounds {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {R : ℝ} (hR : 3 ≤ R)
    (hKbox : K ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1)) (N : ℕ) :
    ∃ (Cα Cβ Cc : ℝ), 0 ≤ Cα ∧ 0 ≤ Cβ ∧ 0 ≤ Cc ∧
      ∀ f : TestFunc plane, tsupport f.1 ⊆ K →
        |cVal f| ≤ Cc * seminorm N K f.1 ∧
        seminorm N (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) (alphaFunc f) ≤ Cα * seminorm N K f.1 ∧
        seminorm N (Set.Icc (-R) R ×ˢ Set.Icc (-R) R) (betaFunc f) ≤ Cβ * seminorm N K f.1 := by
  let K_R : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hK_R : IsCompact K_R := isCompact_Icc.prod isCompact_Icc
  let Mχ : ℝ := seminorm N K_R chi
  have hMχ_nn : 0 ≤ Mχ := seminorm_nonneg N K_R chi
  have hrho_bd : ∃ Mρ : ℝ, 0 ≤ Mρ ∧ ∀ j ≤ N, ∀ y : ℝ, |iteratedDeriv j rho y| ≤ Mρ := by
    have hex : ∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |iteratedDeriv j rho y| ≤ M := by
      intro j
      obtain ⟨y₀, _, hy₀⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_isMaxOn
        (⟨1, by norm_num⟩ : (Set.Icc (1 : ℝ) 2).Nonempty)
        (contDiff_iteratedDeriv_1D contDiff_rho j).continuous.abs.continuousOn
      refine ⟨|iteratedDeriv j rho y₀|, abs_nonneg _, fun y => ?_⟩
      by_cases hy : y ∈ Set.Icc (1 : ℝ) 2
      · exact hy₀ hy
      · have hnot : y ∉ tsupport rho := fun h => hy (tsupport_rho_subset h)
        have hU : (tsupport rho)ᶜ ∈ nhds y := (isClosed_tsupport rho).isOpen_compl.mem_nhds hnot
        have hev : rho =ᶠ[nhds y] fun _ => 0 := by
          filter_upwards [hU] with z hz
          exact image_eq_zero_of_notMem_tsupport hz
        have h0 : iteratedDeriv j (fun _ : ℝ => (0 : ℝ)) y = 0 := by
          cases j with
          | zero => rfl
          | succ j => simp
        rw [(hev.iteratedDeriv j).eq_of_nhds, h0, abs_zero]
        exact abs_nonneg _
    choose M hM_nn hM_bd using hex
    refine ⟨∑ j ∈ Finset.range (N + 1), M j, Finset.sum_nonneg fun j _ => hM_nn j,
      fun j hj y => le_trans (hM_bd j y) (Finset.single_le_sum (fun k _ => hM_nn k)
        (Finset.mem_range.mpr (by omega)))⟩
  obtain ⟨Mρ, hMρ_nn, hMρ_bd⟩ := hrho_bd
  let Cc : ℝ := (2 * R) ^ 2
  let Mg : ℝ := 1 + Cc * Mχ
  let Bα : ℝ := ((2 * R) ^ 2 + 2 * R) * Mg * Mρ
  let Bβ : ℝ := (1 + 2 * R) * (Mg + 2 * R * Mg * Mρ)
  let Cα : ℝ := ((N + 1) * (N + 1) : ℕ) * Bα
  let Cβ : ℝ := ((N + 1) * (N + 1) : ℕ) * Bβ
  refine ⟨Cα, Cβ, Cc, by positivity, by positivity, by positivity, fun f hfK => ?_⟩
  have hfbox : tsupport f.1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) :=
    hfK.trans hKbox
  let S : ℝ := seminorm N K f.1
  have hS_nn : 0 ≤ S := seminorm_nonneg N K f.1
  have hf_bd : ∀ i ≤ N, ∀ j ≤ N, ∀ p : ℝ × ℝ, |iterPartial i j f.1 p| ≤ S := by
    intro i hi j hj p
    by_cases hp : p ∈ K
    · exact abs_iterPartial_le_seminorm hi hj f.2.1 hK hp
    · have hnot : p ∉ tsupport (iterPartial i j f.1) :=
        fun h => hp (hfK (tsupport_iterPartial_subset i j f.1 h))
      rw [image_eq_zero_of_notMem_tsupport hnot, abs_zero]
      exact hS_nn
  have hc_bd : |cVal f| ≤ Cc * S := by
    rw [cVal_eq_interval (by linarith) hfbox]
    have hinner : ∀ x ∈ Set.uIcc (-R) R, |∫ y in (-R)..R, f.1 (x, y)| ≤ (2 * R) * S := by
      intro x _
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
        (f := fun y => f.1 (x, y)) (C := S) (fun y _ => by
          simpa [Real.norm_eq_abs, iterPartial] using hf_bd 0 (Nat.zero_le N) 0 (Nat.zero_le N) (x, y))
      rw [Real.norm_eq_abs] at h1
      have hlen : |R - -R| = 2 * R := by rw [abs_of_nonneg (by linarith)]; ring
      rw [hlen] at h1
      linarith
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
      (f := fun x => ∫ y in (-R)..R, f.1 (x, y)) (C := (2 * R) * S) (fun x hx => by
        simpa [Real.norm_eq_abs] using hinner x (Set.uIoc_subset_uIcc hx))
    rw [Real.norm_eq_abs] at h2
    have hlen : |R - -R| = 2 * R := by rw [abs_of_nonneg (by linarith)]; ring
    rw [hlen] at h2
    calc |∫ x in (-R)..R, ∫ y in (-R)..R, f.1 (x, y)|
        ≤ (2 * R) * S * (2 * R) := h2
      _ = Cc * S := by simp only [Cc]; ring
  have hg_bd : ∀ i ≤ N, ∀ j ≤ N, ∀ p ∈ K_R, |iterPartial i j (gFunc f) p| ≤ Mg * S := by
    intro i hi j hj p hp
    have heq : iterPartial i j (gFunc f) p =
        iterPartial i j f.1 p - cVal f * iterPartial i j chi p := by
      have hsm : ContDiff ℝ ∞ ((cVal f) • chi) := contDiff_chi.const_smul (cVal f)
      change iterPartial i j (f.1 - (cVal f) • chi) p = _
      rw [iterPartial_sub i j f.2.1 hsm, iterPartial_smul i j (cVal f) contDiff_chi]
      rfl
    rw [heq]
    have hchi_p : |iterPartial i j chi p| ≤ Mχ :=
      abs_iterPartial_le_seminorm hi hj contDiff_chi hK_R hp
    calc |iterPartial i j f.1 p - cVal f * iterPartial i j chi p|
        ≤ |iterPartial i j f.1 p| + |cVal f * iterPartial i j chi p| := abs_sub _ _
      _ = |iterPartial i j f.1 p| + |cVal f| * |iterPartial i j chi p| := by rw [abs_mul]
      _ ≤ S + (Cc * S) * Mχ := add_le_add (hf_bd i hi j hj p)
          (mul_le_mul hc_bd hchi_p (abs_nonneg _) (by positivity))
      _ = Mg * S := by simp only [Mg]; ring
  have hA_iter : ∀ i : ℕ, 1 ≤ i → ∀ x : ℝ,
      iteratedDeriv i (AFunc f) x = ∫ t in (-R)..R, iterPartial (i - 1) 0 (gFunc f) (x, t) := by
    intro i hi x
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, iteratedDeriv_succ']
    have hfun : deriv (AFunc f) = fun s => ∫ t in (-R)..R, gFunc f (s, t) := by
      funext s
      rw [deriv_AFunc f s, intervalIntegral.integral_of_le (by linarith)]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_).symm
      have hg := gFunc_tsupport_subset hR hfbox
      exact image_eq_zero_of_notMem_tsupport fun h => by
        have hm := hg h; exact ht ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩
    rw [hfun]
    have hiter : ∀ m : ℕ, ∀ s : ℝ,
        iteratedDeriv m (fun u => ∫ t in (-R)..R, gFunc f (u, t)) s =
          ∫ t in (-R)..R, iterPartial m 0 (gFunc f) (s, t) := by
      intro m
      induction m with
      | zero => intro s; simp [iterPartial]
      | succ m ihm =>
        intro s
        rw [iteratedDeriv_succ]
        have hfn : iteratedDeriv m (fun u => ∫ t in (-R)..R, gFunc f (u, t)) =
            fun u => ∫ t in (-R)..R, iterPartial m 0 (gFunc f) (u, t) := funext ihm
        rw [hfn]
        have hpx := partialX_intervalIntegral_var (contDiff_iterPartial m 0 (gFunc_smooth f)) (-R) (s, R)
        simpa [partialX, iterPartial, Function.iterate_succ_apply'] using hpx
    exact hiter k x
  have hMg_nn : 0 ≤ Mg := by positivity
  have hA_bd : ∀ i ≤ N, ∀ x ∈ Set.Icc (-R) R, |iteratedDeriv i (AFunc f) x| ≤
      ((2 * R) ^ 2 + 2 * R) * Mg * S := by
    intro i hi x hx
    cases i with
    | zero =>
      simp only [iteratedDeriv_zero]
      rw [AFunc_eq_interval hR hfbox x]
      have hinner : ∀ s ∈ Set.uIcc (-R) x, |∫ t in (-R)..R, gFunc f (s, t)| ≤ (2 * R) * (Mg * S) := by
        intro s hs
        rw [Set.uIcc_of_le hx.1] at hs
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
          (f := fun t => gFunc f (s, t)) (C := Mg * S) (fun t ht => by
            have ht' : t ∈ Set.Icc (-R) R := by
              rw [Set.uIoc_of_le (by linarith)] at ht; exact ⟨ht.1.le, ht.2⟩
            simpa [Real.norm_eq_abs, iterPartial] using
              hg_bd 0 (Nat.zero_le N) 0 (Nat.zero_le N) (s, t) ⟨⟨hs.1, le_trans hs.2 hx.2⟩, ht'⟩)
        rw [Real.norm_eq_abs] at h1
        have hlen : |R - -R| = 2 * R := by rw [abs_of_nonneg (by linarith)]; ring
        rw [hlen] at h1
        linarith
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := x)
        (f := fun s => ∫ t in (-R)..R, gFunc f (s, t)) (C := (2 * R) * (Mg * S))
        (fun s hs => by simpa [Real.norm_eq_abs] using hinner s (Set.uIoc_subset_uIcc hs))
      rw [Real.norm_eq_abs] at h2
      have hlen : |x - -R| ≤ 2 * R := by
        rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
      have hmul : (2 * R) * (Mg * S) * |x - -R| ≤ (2 * R) * (Mg * S) * (2 * R) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      have hnonneg : 0 ≤ (2 * R) * Mg * S := by positivity
      linarith [show (2 * R) * (Mg * S) * (2 * R) = (2 * R) ^ 2 * Mg * S by ring,
        show ((2 * R) ^ 2 + 2 * R) * Mg * S = (2 * R) ^ 2 * Mg * S + (2 * R) * Mg * S by ring]
    | succ k =>
      rw [hA_iter (k + 1) (Nat.succ_pos k) x]
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
        (f := fun t => iterPartial k 0 (gFunc f) (x, t)) (C := Mg * S) (fun t ht => by
          have ht' : t ∈ Set.Icc (-R) R := by
            rw [Set.uIoc_of_le (by linarith)] at ht; exact ⟨ht.1.le, ht.2⟩
          simpa [Real.norm_eq_abs] using hg_bd k (by omega) 0 (Nat.zero_le N) (x, t) ⟨hx, ht'⟩)
      rw [Real.norm_eq_abs] at h1
      have hlen : |R - -R| = 2 * R := by rw [abs_of_nonneg (by linarith)]; ring
      rw [hlen] at h1
      have hnonneg : 0 ≤ (2 * R) ^ 2 * Mg * S := by positivity
      linarith [show Mg * S * (2 * R) = 2 * R * Mg * S by ring,
        show ((2 * R) ^ 2 + 2 * R) * Mg * S = (2 * R) ^ 2 * Mg * S + 2 * R * Mg * S by ring]
  have hα_pt : ∀ i ≤ N, ∀ j ≤ N, ∀ p ∈ K_R, |iterPartial i j (alphaFunc f) p| ≤ Bα * S := by
    intro i hi j hj p hp
    have h1 := iterPartial_prod_1D i j (AFunc_smooth f) contDiff_rho p
    change iterPartial i j (alphaFunc f) p = iteratedDeriv i (AFunc f) p.1 * iteratedDeriv j rho p.2 at h1
    rw [h1, abs_mul]
    calc |iteratedDeriv i (AFunc f) p.1| * |iteratedDeriv j rho p.2|
        ≤ (((2 * R) ^ 2 + 2 * R) * Mg * S) * Mρ :=
          mul_le_mul (hA_bd i hi p.1 hp.1) (hMρ_bd j hj p.2) (abs_nonneg _) (by positivity)
      _ = Bα * S := by simp only [Bα]; ring
  have hα_semi : seminorm N K_R (alphaFunc f) ≤ Cα * S := by
    have h := seminorm_le_of_bound (N := N) (K := K_R) (f := alphaFunc f) (B := Bα * S)
      (by positivity) hα_pt
    calc seminorm N K_R (alphaFunc f) ≤ ((N + 1) * (N + 1) : ℕ) * (Bα * S) := h
      _ = Cα * S := by simp only [Cα]; ring
  have hpα_bd : ∀ i ≤ N, ∀ j ≤ N, ∀ p ∈ K_R,
      |iterPartial i j (partialX (alphaFunc f)) p| ≤ (2 * R * Mg * Mρ) * S := by
    intro i hi j hj p hp
    rw [iterPartial_partialX i j (alphaFunc_smooth f)]
    have h1 := iterPartial_prod_1D (i + 1) j (AFunc_smooth f) contDiff_rho p
    change iterPartial (i + 1) j (alphaFunc f) p =
      iteratedDeriv (i + 1) (AFunc f) p.1 * iteratedDeriv j rho p.2 at h1
    rw [h1, hA_iter (i + 1) (Nat.succ_pos i) p.1, abs_mul]
    have hsub : i + 1 - 1 = i := by omega
    rw [hsub]
    have hint_bd : |∫ t in (-R)..R, iterPartial i 0 (gFunc f) (p.1, t)| ≤ (2 * R) * (Mg * S) := by
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := R)
        (f := fun t => iterPartial i 0 (gFunc f) (p.1, t)) (C := Mg * S) (fun t ht => by
          have ht' : t ∈ Set.Icc (-R) R := by
            rw [Set.uIoc_of_le (by linarith)] at ht; exact ⟨ht.1.le, ht.2⟩
          simpa [Real.norm_eq_abs] using hg_bd i hi 0 (Nat.zero_le N) (p.1, t) ⟨hp.1, ht'⟩)
      rw [Real.norm_eq_abs] at h2
      have hlen : |R - -R| = 2 * R := by rw [abs_of_nonneg (by linarith)]; ring
      rw [hlen] at h2
      linarith
    calc |∫ t in (-R)..R, iterPartial i 0 (gFunc f) (p.1, t)| * |iteratedDeriv j rho p.2|
        ≤ ((2 * R) * (Mg * S)) * Mρ :=
          mul_le_mul hint_bd (hMρ_bd j hj p.2) (abs_nonneg _) (by positivity)
      _ = (2 * R * Mg * Mρ) * S := by ring
  have hβ_pt : ∀ i ≤ N, ∀ j ≤ N, ∀ p ∈ K_R, |iterPartial i j (betaFunc f) p| ≤ Bβ * S := by
    intro i hi j hj p hp
    cases j with
    | zero =>
      have hfun : betaFunc f = fun q =>
          ∫ t in (-R)..q.2, (gFunc f (q.1, t) - partialX (alphaFunc f) (q.1, t)) :=
        funext (betaFunc_eq_interval hR hfbox)
      change |partialX^[i] (betaFunc f) p| ≤ Bβ * S
      rw [hfun, iterPartial_intervalIntegral_var i
        ((gFunc_smooth f).sub (contDiff_partialX (alphaFunc_smooth f))) (-R) p]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -R) (b := p.2)
        (f := fun t => partialX^[i] (fun q => gFunc f q - partialX (alphaFunc f) q) (p.1, t))
        (C := (Mg + 2 * R * Mg * Mρ) * S) (fun t ht => by
          have ht' : t ∈ Set.Icc (-R) R := by
            rw [Set.uIoc_of_le hp.2.1] at ht; exact ⟨ht.1.le, le_trans ht.2 hp.2.2⟩
          have hsub : partialX^[i] (fun q => gFunc f q - partialX (alphaFunc f) q) (p.1, t) =
              iterPartial i 0 (gFunc f) (p.1, t) - iterPartial i 0 (partialX (alphaFunc f)) (p.1, t) := by
            change iterPartial i 0 (gFunc f - partialX (alphaFunc f)) (p.1, t) = _
            rw [iterPartial_sub i 0 (gFunc_smooth f) (contDiff_partialX (alphaFunc_smooth f))]
            rfl
          rw [Real.norm_eq_abs, hsub]
          calc |iterPartial i 0 (gFunc f) (p.1, t) - iterPartial i 0 (partialX (alphaFunc f)) (p.1, t)|
              ≤ |iterPartial i 0 (gFunc f) (p.1, t)| + |iterPartial i 0 (partialX (alphaFunc f)) (p.1, t)| :=
                abs_sub _ _
            _ ≤ Mg * S + (2 * R * Mg * Mρ) * S :=
                add_le_add (hg_bd i hi 0 (Nat.zero_le N) (p.1, t) ⟨hp.1, ht'⟩)
                  (hpα_bd i hi 0 (Nat.zero_le N) (p.1, t) ⟨hp.1, ht'⟩)
            _ = (Mg + 2 * R * Mg * Mρ) * S := by ring)
      rw [Real.norm_eq_abs] at h1
      have hlen : |p.2 - -R| ≤ 2 * R := by
        rw [abs_of_nonneg (by linarith [hp.2.1])]; linarith [hp.2.2]
      have hmul : (Mg + 2 * R * Mg * Mρ) * S * |p.2 - -R| ≤ (Mg + 2 * R * Mg * Mρ) * S * (2 * R) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      have hnonneg : 0 ≤ (Mg + 2 * R * Mg * Mρ) * S := by positivity
      linarith [show Bβ * S = (Mg + 2 * R * Mg * Mρ) * S + (Mg + 2 * R * Mg * Mρ) * S * (2 * R) by
        simp only [Bβ]; ring]
    | succ k =>
      have heq : iterPartial i (k + 1) (betaFunc f) p =
          iterPartial i k (gFunc f) p - iterPartial i k (partialX (alphaFunc f)) p := by
        rw [← iterPartial_partialY i k (betaFunc f)]
        have hpy : partialY (betaFunc f) = gFunc f - partialX (alphaFunc f) :=
          funext (partialY_betaFunc f)
        rw [hpy, iterPartial_sub i k (gFunc_smooth f) (contDiff_partialX (alphaFunc_smooth f))]
        rfl
      rw [heq]
      have hnonneg : 0 ≤ (2 * R) * (Mg + 2 * R * Mg * Mρ) * S := by positivity
      calc |iterPartial i k (gFunc f) p - iterPartial i k (partialX (alphaFunc f)) p|
          ≤ |iterPartial i k (gFunc f) p| + |iterPartial i k (partialX (alphaFunc f)) p| := abs_sub _ _
        _ ≤ Mg * S + (2 * R * Mg * Mρ) * S :=
            add_le_add (hg_bd i hi k (by omega) p hp) (hpα_bd i hi k (by omega) p hp)
        _ ≤ Bβ * S := by
            linarith [show Bβ * S = (Mg * S + (2 * R * Mg * Mρ) * S) +
              (2 * R) * (Mg + 2 * R * Mg * Mρ) * S by simp only [Bβ]; ring]
  have hβ_semi : seminorm N K_R (betaFunc f) ≤ Cβ * S := by
    have h := seminorm_le_of_bound (N := N) (K := K_R) (f := betaFunc f) (B := Bβ * S)
      (by positivity) hβ_pt
    calc seminorm N K_R (betaFunc f) ≤ ((N + 1) * (N + 1) : ℕ) * (Bβ * S) := h
      _ = Cβ * S := by simp only [Cβ]; ring
  exact ⟨hc_bd, hα_semi, hβ_semi⟩

/-! ### Section 5: Main extension theorem -/

private lemma main_proof :
    ∀ (φ : TestFunc puncturedPlane →ₗ[ℝ] ℝ) (U V : TestFunc plane →ₗ[ℝ] ℝ),
      IsDist φ → IsDist U → IsDist V →
      (∀ f : TestFunc puncturedPlane,
        U (includeTest (Set.subset_univ _) f) = -φ (testPartialX f)) →
      (∀ f : TestFunc puncturedPlane,
        V (includeTest (Set.subset_univ _) f) = -φ (testPartialY f)) →
      ∃ φ_ext : TestFunc plane →ₗ[ℝ] ℝ,
        IsDist φ_ext ∧
        ∀ f : TestFunc puncturedPlane,
          φ_ext (includeTest (Set.subset_univ _) f) = φ f := by
  intro φ U V _hφ hU hV hU_ext hV_ext
  let Uy : TestFunc plane →ₗ[ℝ] ℝ :=
    { toFun := fun f => U (testPartialY f)
      map_add' := fun f g => by
        have heq : testPartialY (f + g) = testPartialY f + testPartialY g :=
          Subtype.ext (partialY_add f.2.1 g.2.1)
        rw [heq, map_add]
      map_smul' := fun c f => by
        have heq : testPartialY (c • f) = c • testPartialY f :=
          Subtype.ext (partialY_smul c f.2.1)
        rw [heq, map_smul]; rfl }
  let Vx : TestFunc plane →ₗ[ℝ] ℝ :=
    { toFun := fun f => V (testPartialX f)
      map_add' := fun f g => by
        have heq : testPartialX (f + g) = testPartialX f + testPartialX g :=
          Subtype.ext (partialX_add f.2.1 g.2.1)
        rw [heq, map_add]
      map_smul' := fun c f => by
        have heq : testPartialX (c • f) = c • testPartialX f :=
          Subtype.ext (partialX_smul c f.2.1)
        rw [heq, map_smul]; rfl }
  let W : TestFunc plane →ₗ[ℝ] ℝ := (-1 : ℝ) • Uy + Vx
  have hW_dist : IsDist W := isDist_add (isDist_smul (-1) (isDist_partialY_comp hU))
    (isDist_partialX_comp hV)
  have hW_supp : ∀ f : TestFunc puncturedPlane, W (includeTest (Set.subset_univ _) f) = 0 := by
    intro f
    have h1 : testPartialY (includeTest (Set.subset_univ _) f) =
        includeTest (Set.subset_univ _) (testPartialY f) := rfl
    have h2 : testPartialX (includeTest (Set.subset_univ _) f) =
        includeTest (Set.subset_univ _) (testPartialX f) := rfl
    have hcomm : testPartialX (testPartialY f) = testPartialY (testPartialX f) :=
      Subtype.ext (partialX_partialY_comm f.2.1)
    change -1 * U (testPartialY (includeTest (Set.subset_univ _) f)) +
      V (testPartialX (includeTest (Set.subset_univ _) f)) = 0
    rw [h1, h2, hU_ext, hV_ext, hcomm]
    ring
  obtain ⟨M, c, hc00, hW_eq⟩ := point_dist_structure hW_dist hW_supp
  have hc00_zero : c 0 0 = 0 := by
    rw [hc00]
    let ψ1 : TestFunc plane :=
      ⟨psi 1, contDiff_psi 1, hasCompactSupport_psi zero_lt_one, Set.subset_univ _⟩
    have hts_x : tsupport (partialX (psi 1)) ⊆ puncturedPlane := by
      intro p hp
      change p ≠ (0, 0)
      intro h0
      subst h0
      have hopen : IsOpen {q : ℝ × ℝ | |q.1| < 1 ∧ |q.2| < 1} :=
        (isOpen_lt continuous_fst.abs continuous_const).inter
          (isOpen_lt continuous_snd.abs continuous_const)
      have hdisj : Disjoint {q : ℝ × ℝ | |q.1| < 1 ∧ |q.2| < 1}
          (Function.support (partialX (psi 1))) := by
        rw [Set.disjoint_left]
        intro q hq hsupp_q
        have hconst : (fun x : ℝ => psi 1 (x, q.2)) =ᶠ[nhds q.1] fun _ => 1 := by
          have hI : Set.Ioo (-1 : ℝ) 1 ∈ nhds q.1 :=
            isOpen_Ioo.mem_nhds (abs_lt.mp hq.1)
          filter_upwards [hI] with x hx
          exact psi_eq_one zero_lt_one (abs_le.mpr ⟨hx.1.le, hx.2.le⟩) hq.2.le
        have hd0 : partialX (psi 1) q = 0 := by
          unfold partialX; rw [hconst.deriv_eq, deriv_const]
        exact hsupp_q hd0
      have hnot : ((0 : ℝ), (0 : ℝ)) ∉ closure (Function.support (partialX (psi 1))) := by
        rw [mem_closure_iff]; push Not
        refine ⟨{q : ℝ × ℝ | |q.1| < 1 ∧ |q.2| < 1}, hopen, ⟨by norm_num, by norm_num⟩, ?_⟩
        exact Set.disjoint_iff_inter_eq_empty.mp hdisj
      exact hnot hp
    have hts_y : tsupport (partialY (psi 1)) ⊆ puncturedPlane := by
      intro p hp
      change p ≠ (0, 0)
      intro h0
      subst h0
      have hopen : IsOpen {q : ℝ × ℝ | |q.1| < 1 ∧ |q.2| < 1} :=
        (isOpen_lt continuous_fst.abs continuous_const).inter
          (isOpen_lt continuous_snd.abs continuous_const)
      have hdisj : Disjoint {q : ℝ × ℝ | |q.1| < 1 ∧ |q.2| < 1}
          (Function.support (partialY (psi 1))) := by
        rw [Set.disjoint_left]
        intro q hq hsupp_q
        have hconst : (fun y : ℝ => psi 1 (q.1, y)) =ᶠ[nhds q.2] fun _ => 1 := by
          have hI : Set.Ioo (-1 : ℝ) 1 ∈ nhds q.2 :=
            isOpen_Ioo.mem_nhds (abs_lt.mp hq.2)
          filter_upwards [hI] with y hy
          exact psi_eq_one zero_lt_one hq.1.le (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
        have hd0 : partialY (psi 1) q = 0 := by
          unfold partialY; rw [hconst.deriv_eq, deriv_const]
        exact hsupp_q hd0
      have hnot : ((0 : ℝ), (0 : ℝ)) ∉ closure (Function.support (partialY (psi 1))) := by
        rw [mem_closure_iff]; push Not
        refine ⟨{q : ℝ × ℝ | |q.1| < 1 ∧ |q.2| < 1}, hopen, ⟨by norm_num, by norm_num⟩, ?_⟩
        exact Set.disjoint_iff_inter_eq_empty.mp hdisj
      exact hnot hp
    let ψ1x : TestFunc puncturedPlane :=
      ⟨partialX (psi 1), contDiff_partialX (contDiff_psi 1),
        (testPartialX ψ1).2.2.1, hts_x⟩
    let ψ1y : TestFunc puncturedPlane :=
      ⟨partialY (psi 1), contDiff_partialY (contDiff_psi 1),
        (testPartialY ψ1).2.2.1, hts_y⟩
    have h1 : testPartialY ψ1 = includeTest (Set.subset_univ _) ψ1y := rfl
    have h2 : testPartialX ψ1 = includeTest (Set.subset_univ _) ψ1x := rfl
    have hcomm : testPartialX ψ1y = testPartialY ψ1x :=
      Subtype.ext (partialX_partialY_comm (contDiff_psi 1))
    change -1 * U (testPartialY ψ1) + V (testPartialX ψ1) = 0
    rw [h1, h2, hU_ext ψ1y, hV_ext ψ1x, hcomm]
    ring
  let ptD : ℕ → ℕ → (TestFunc plane →ₗ[ℝ] ℝ) := fun a b =>
    { toFun := fun f => iterPartial a b f.1 (0, 0)
      map_add' := fun f g => by
        change iterPartial a b (f.1 + g.1) (0, 0) = _
        rw [iterPartial_add a b f.2.1 g.2.1]; rfl
      map_smul' := fun r f => by
        change iterPartial a b (r • f.1) (0, 0) = _
        rw [iterPartial_smul a b r f.2.1]; rfl }
  have hptD_dist : ∀ a b : ℕ, IsDist (ptD a b) := isDist_point_deriv
  let ΔU : TestFunc plane →ₗ[ℝ] ℝ :=
    ∑ b ∈ Finset.Icc 1 M, (c 0 b) • ptD 0 (b - 1)
  let ΔV : TestFunc plane →ₗ[ℝ] ℝ :=
    (-1 : ℝ) • ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.range (M + 1), (c a b) • ptD (a - 1) b
  have hΔU_dist : IsDist ΔU := by
    have hsum : ∀ (s : Finset ℕ) (F : ℕ → (TestFunc plane →ₗ[ℝ] ℝ)),
        (∀ k ∈ s, IsDist (F k)) → IsDist (∑ k ∈ s, F k) := by
      intro s F hF
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        intro K _ _; refine ⟨0, 0, le_rfl, fun f _ => by simp⟩
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact isDist_add (hF a (Finset.mem_insert_self a s))
          (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))
    exact hsum _ _ fun b _ => isDist_smul _ (hptD_dist 0 (b - 1))
  have hΔV_dist : IsDist ΔV := by
    have hsum : ∀ (s : Finset ℕ) (F : ℕ → (TestFunc plane →ₗ[ℝ] ℝ)),
        (∀ k ∈ s, IsDist (F k)) → IsDist (∑ k ∈ s, F k) := by
      intro s F hF
      classical
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty]
        intro K _ _; refine ⟨0, 0, le_rfl, fun f _ => by simp⟩
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact isDist_add (hF a (Finset.mem_insert_self a s))
          (ih fun k hk => hF k (Finset.mem_insert_of_mem hk))
    refine isDist_smul (-1) (hsum _ _ fun a _ => hsum _ _ fun b _ => ?_)
    exact isDist_smul _ (hptD_dist (a - 1) b)
  let U' : TestFunc plane →ₗ[ℝ] ℝ := U + ΔU
  let V' : TestFunc plane →ₗ[ℝ] ℝ := V + ΔV
  have hU'_dist : IsDist U' := isDist_add hU hΔU_dist
  have hV'_dist : IsDist V' := isDist_add hV hΔV_dist
  have hptD_zero_punc : ∀ a b : ℕ, ∀ f : TestFunc puncturedPlane,
      ptD a b (includeTest (Set.subset_univ _) f) = 0 := by
    intro a b f
    have hnot : ((0 : ℝ), (0 : ℝ)) ∉ tsupport (iterPartial a b f.1) := fun h =>
      (f.2.2.2 (tsupport_iterPartial_subset a b f.1 h)) rfl
    change iterPartial a b f.1 (0, 0) = 0
    exact image_eq_zero_of_notMem_tsupport hnot
  have hU'_ext : ∀ f : TestFunc puncturedPlane,
      U' (includeTest (Set.subset_univ _) f) = -φ (testPartialX f) := by
    intro f
    have hΔ0 : ΔU (includeTest (Set.subset_univ _) f) = 0 := by
      simp only [ΔU, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [hptD_zero_punc, mul_zero]
    change U (includeTest (Set.subset_univ _) f) + ΔU (includeTest (Set.subset_univ _) f) = _
    rw [hΔ0, add_zero, hU_ext]
  have hV'_ext : ∀ f : TestFunc puncturedPlane,
      V' (includeTest (Set.subset_univ _) f) = -φ (testPartialY f) := by
    intro f
    have hΔ0 : ΔV (includeTest (Set.subset_univ _) f) = 0 := by
      simp only [ΔV, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
      have h0 : ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.range (M + 1),
          c a b * ptD (a - 1) b (includeTest (Set.subset_univ _) f) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          rw [hptD_zero_punc, mul_zero]
      rw [h0, mul_zero]
    change V (includeTest (Set.subset_univ _) f) + ΔV (includeTest (Set.subset_univ _) f) = _
    rw [hΔ0, add_zero, hV_ext]
  have hcurl_free : ∀ f : TestFunc plane, U' (testPartialY f) = V' (testPartialX f) := by
    intro f
    have hΔU_y : ΔU (testPartialY f) =
        ∑ b ∈ Finset.Icc 1 M, c 0 b * iterPartial 0 b f.1 (0, 0) := by
      simp only [ΔU, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
      change c 0 b * iterPartial 0 (b - 1) (partialY f.1) (0, 0) = _
      rw [iterPartial_partialY, show b - 1 + 1 = b by omega]
    have hΔV_x : ΔV (testPartialX f) =
        -(∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.range (M + 1),
          c a b * iterPartial a b f.1 (0, 0)) := by
      simp only [ΔV, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
        neg_one_mul]
      congr 1
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ => ?_
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      change c a b * iterPartial (a - 1) b (partialX f.1) (0, 0) = _
      rw [iterPartial_partialX (a - 1) b f.2.1, show a - 1 + 1 = a by omega]
    have hW_split : W f = ΔU (testPartialY f) - ΔV (testPartialX f) := by
      rw [hW_eq f, hΔU_y, hΔV_x, sub_neg_eq_add]
      rw [Finset.sum_range_succ']
      have hshift_a :
          ∑ k ∈ Finset.range M, ∑ b ∈ Finset.range (M + 1),
            c (k + 1) b * iterPartial (k + 1) b f.1 (0, 0) =
          ∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.range (M + 1),
            c a b * iterPartial a b f.1 (0, 0) := by
        refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => by
            rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
          (fun k₁ _ k₂ _ h => by omega)
          (fun a ha => by
            rw [Finset.mem_Icc] at ha; refine ⟨a - 1, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun _ _ => rfl)
      have h0_split :
          ∑ b ∈ Finset.range (M + 1), c 0 b * iterPartial 0 b f.1 (0, 0) =
          ∑ b ∈ Finset.Icc 1 M, c 0 b * iterPartial 0 b f.1 (0, 0) := by
        rw [Finset.sum_range_succ', hc00_zero, zero_mul, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) (fun k hk => by
            rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega)
          (fun k₁ _ k₂ _ h => by omega)
          (fun b hb => by
            rw [Finset.mem_Icc] at hb; refine ⟨b - 1, Finset.mem_range.mpr (by omega), by omega⟩)
          (fun _ _ => rfl)
      rw [hshift_a, h0_split, add_comm]
    have hW_def : W f = -U (testPartialY f) + V (testPartialX f) := by
      change (-1 : ℝ) * U (testPartialY f) + V (testPartialX f) = _; ring
    change U (testPartialY f) + ΔU (testPartialY f) = V (testPartialX f) + ΔV (testPartialX f)
    linarith
  let φ_ext : TestFunc plane →ₗ[ℝ] ℝ :=
    { toFun := fun f => cVal f * φ chiTest - U' (alphaTest f) - V' (betaTest f)
      map_add' := fun f g => by
        rw [cVal_add, alphaTest_add, betaTest_add, map_add, map_add]; ring
      map_smul' := fun r f => by
        rw [cVal_smul, alphaTest_smul, betaTest_smul, map_smul, map_smul]
        simp only [smul_eq_mul, RingHom.id_apply]; ring }
  refine ⟨φ_ext, ?_, ?_⟩
  · intro K hK _
    obtain ⟨R, hR, hKbox⟩ := exists_box_of_compact hK
    let K_R : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
    have hK_R : IsCompact K_R := isCompact_Icc.prod isCompact_Icc
    obtain ⟨Nu, Cu, hCu, hbdu⟩ := hU'_dist K_R hK_R (Set.subset_univ _)
    obtain ⟨Nv, Cv, hCv, hbdv⟩ := hV'_dist K_R hK_R (Set.subset_univ _)
    let N : ℕ := max Nu Nv
    obtain ⟨Cα, Cβ, Cc, hCα, hCβ, hCc, hpoinc⟩ := poincare_seminorm_bounds hK hR hKbox N
    refine ⟨N, Cc * |φ chiTest| + Cu * Cα + Cv * Cβ, by positivity, fun f hfK => ?_⟩
    have hfbox : tsupport f.1 ⊆ Set.Icc (-(R - 1)) (R - 1) ×ˢ Set.Icc (-(R - 1)) (R - 1) :=
      hfK.trans hKbox
    have hα_supp : tsupport (alphaTest f).1 ⊆ K_R := alphaFunc_tsupport_subset hR hfbox
    have hβ_supp : tsupport (betaTest f).1 ⊆ K_R := betaFunc_tsupport_subset hR hfbox
    obtain ⟨hc_bd, hα_bd, hβ_bd⟩ := hpoinc f hfK
    have hmono : ∀ (n : ℕ) (g : ℝ × ℝ → ℝ), n ≤ N → seminorm n K_R g ≤ seminorm N K_R g := by
      intro n g hn
      unfold seminorm
      calc ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
              sSup ((fun p : ℝ × ℝ => |iterPartial i j g p|) '' K_R)
          ≤ ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (N + 1),
              sSup ((fun p : ℝ × ℝ => |iterPartial i j g p|) '' K_R) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega)) (fun _ _ _ => sSup_abs_image_nonneg _ K_R)
        _ ≤ ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
              sSup ((fun p : ℝ × ℝ => |iterPartial i j g p|) '' K_R) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => sSup_abs_image_nonneg _ K_R)
    have hU_bd : |U' (alphaTest f)| ≤ Cu * Cα * seminorm N K f.1 := by
      calc |U' (alphaTest f)| ≤ Cu * seminorm Nu K_R (alphaFunc f) := hbdu (alphaTest f) hα_supp
        _ ≤ Cu * seminorm N K_R (alphaFunc f) :=
            mul_le_mul_of_nonneg_left (hmono Nu _ (le_max_left _ _)) hCu
        _ ≤ Cu * (Cα * seminorm N K f.1) := mul_le_mul_of_nonneg_left hα_bd hCu
        _ = Cu * Cα * seminorm N K f.1 := by ring
    have hV_bd : |V' (betaTest f)| ≤ Cv * Cβ * seminorm N K f.1 := by
      calc |V' (betaTest f)| ≤ Cv * seminorm Nv K_R (betaFunc f) := hbdv (betaTest f) hβ_supp
        _ ≤ Cv * seminorm N K_R (betaFunc f) :=
            mul_le_mul_of_nonneg_left (hmono Nv _ (le_max_right _ _)) hCv
        _ ≤ Cv * (Cβ * seminorm N K f.1) := mul_le_mul_of_nonneg_left hβ_bd hCv
        _ = Cv * Cβ * seminorm N K f.1 := by ring
    change |cVal f * φ chiTest - U' (alphaTest f) - V' (betaTest f)| ≤
      (Cc * |φ chiTest| + Cu * Cα + Cv * Cβ) * seminorm N K f.1
    calc |cVal f * φ chiTest - U' (alphaTest f) - V' (betaTest f)|
        ≤ |cVal f * φ chiTest - U' (alphaTest f)| + |V' (betaTest f)| := abs_sub _ _
      _ ≤ (|cVal f * φ chiTest| + |U' (alphaTest f)|) + |V' (betaTest f)| :=
          add_le_add (abs_sub _ _) le_rfl
      _ = |cVal f| * |φ chiTest| + |U' (alphaTest f)| + |V' (betaTest f)| := by rw [abs_mul]
      _ ≤ (Cc * seminorm N K f.1) * |φ chiTest| + Cu * Cα * seminorm N K f.1 +
            Cv * Cβ * seminorm N K f.1 :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc_bd (abs_nonneg _)) hU_bd) hV_bd
      _ = (Cc * |φ chiTest| + Cu * Cα + Cv * Cβ) * seminorm N K f.1 := by ring
  · intro f
    let fP : TestFunc plane := includeTest (Set.subset_univ _) f
    have hnot0 : ((0 : ℝ), (0 : ℝ)) ∉ tsupport f.1 := fun h => (f.2.2.2 h) rfl
    have hU0 : (tsupport f.1)ᶜ ∈ nhds ((0 : ℝ), (0 : ℝ)) :=
      (isClosed_tsupport f.1).isOpen_compl.mem_nhds hnot0
    rcases Metric.mem_nhds_iff.mp hU0 with ⟨r, hr_pos, hr_sub⟩
    let δ : ℝ := min (1 / 4) (r / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_ler : δ ≤ r / 4 := min_le_right _ _
    have hf_zero_near : ∀ p : ℝ × ℝ, |p.1| < 2 * δ → |p.2| < 2 * δ → fP.1 p = 0 := by
      intro p hx hy
      have hdist : dist p (0, 0) < r := by
        change dist p (0 : ℝ × ℝ) < r
        rw [dist_zero_right, Prod.norm_def]
        exact lt_of_lt_of_le (max_lt hx hy) (by linarith)
      exact image_eq_zero_of_notMem_tsupport (hr_sub hdist)
    have hchi_zero_near : ∀ p : ℝ × ℝ, |p.1| < 2 * δ → |p.2| < 2 * δ → chi p = 0 := by
      intro p hx _
      exact image_eq_zero_of_notMem_tsupport fun h => by
        have hm := (tsupport_chi_subset h).1.1
        have := (abs_lt.mp hx).2
        linarith
    have hdiv_zero_near : ∀ p : ℝ × ℝ, |p.1| < 2 * δ → |p.2| < 2 * δ →
        partialX (alphaFunc fP) p + partialY (betaFunc fP) p = 0 := by
      intro p hx hy
      have hd := congrArg (fun g : TestFunc plane => g.1 p) (poincare_decomp fP)
      change fP.1 p = cVal fP * chi p + partialX (alphaFunc fP) p + partialY (betaFunc fP) p at hd
      rw [hf_zero_near p hx hy, hchi_zero_near p hx hy, mul_zero, zero_add] at hd
      linarith
    let hPrim : ℝ × ℝ → ℝ := fun p =>
      (∫ t in (0 : ℝ)..p.2, alphaFunc fP (p.1, t)) - ∫ s in (0 : ℝ)..p.1, betaFunc fP (s, 0)
    have hB0_int : ContDiff ℝ ∞ (fun q : ℝ × ℝ => ∫ s in (0 : ℝ)..q.1, betaFunc fP (s, 0)) := by
      let B0 : ℝ × ℝ → ℝ := fun q => betaFunc fP (q.2, 0)
      have hB0 : ContDiff ℝ ∞ B0 :=
        (betaFunc_smooth fP).comp (contDiff_snd.prodMk contDiff_const)
      exact (contDiff_intervalIntegral_var hB0 0).comp
        ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_fst)
    have hhPrim_smooth : ContDiff ℝ ∞ hPrim :=
      (contDiff_intervalIntegral_var (alphaFunc_smooth fP) 0).sub hB0_int
    have hpy_hPrim : ∀ p : ℝ × ℝ, partialY hPrim p = alphaFunc fP p := by
      intro p
      have h1 := partialY_intervalIntegral_var (alphaFunc_smooth fP) 0 p
      have h2 : partialY (fun q : ℝ × ℝ => ∫ s in (0 : ℝ)..q.1, betaFunc fP (s, 0)) p = 0 := by
        unfold partialY; simp
      have hsub := partialY_sub (contDiff_intervalIntegral_var (alphaFunc_smooth fP) 0) hB0_int
      have hp := congrFun hsub p
      change partialY hPrim p = _ - _ at hp
      rw [hp, h1, h2, sub_zero]
    have hpx_hPrim : ∀ p : ℝ × ℝ, |p.1| < 2 * δ → |p.2| < 2 * δ →
        partialX hPrim p = -betaFunc fP p := by
      intro p hx hy
      have h1 := partialX_intervalIntegral_var (alphaFunc_smooth fP) 0 p
      have h2 : partialX (fun q : ℝ × ℝ => ∫ s in (0 : ℝ)..q.1, betaFunc fP (s, 0)) p =
          betaFunc fP (p.1, 0) := by
        unfold partialX
        have hcont : Continuous (fun s : ℝ => betaFunc fP (s, 0)) :=
          (betaFunc_smooth fP).continuous.comp (continuous_id.prodMk continuous_const)
        exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 p.1)
          hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt).deriv
      have hsub := partialX_sub (contDiff_intervalIntegral_var (alphaFunc_smooth fP) 0) hB0_int
      have hp := congrFun hsub p
      change partialX hPrim p = _ - _ at hp
      rw [hp, h1, h2]
      have hintegrand : ∀ t ∈ Set.uIcc (0 : ℝ) p.2,
          partialX (alphaFunc fP) (p.1, t) = -partialY (betaFunc fP) (p.1, t) := by
        intro t ht
        have ht_abs : |t| < 2 * δ := by
          rcases le_total 0 p.2 with h0p | hp0
          · rw [Set.uIcc_of_le h0p] at ht
            rw [abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 (lt_of_le_of_lt (le_abs_self p.2) hy)
          · rw [Set.uIcc_of_ge hp0] at ht
            rw [abs_of_nonpos ht.2]
            have hneg : -p.2 < 2 * δ := lt_of_le_of_lt (neg_le_abs p.2) hy
            linarith [ht.1]
        linarith [hdiv_zero_near (p.1, t) hx ht_abs]
      have hint_eq : ∫ t in (0 : ℝ)..p.2, partialX (alphaFunc fP) (p.1, t) =
          -(∫ t in (0 : ℝ)..p.2, partialY (betaFunc fP) (p.1, t)) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr hintegrand
      have hftc : ∫ t in (0 : ℝ)..p.2, partialY (betaFunc fP) (p.1, t) =
          betaFunc fP (p.1, p.2) - betaFunc fP (p.1, 0) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun t : ℝ => betaFunc fP (p.1, t))
          (f' := fun t : ℝ => partialY (betaFunc fP) (p.1, t))
          (fun t _ => hasDerivAt_partialY (betaFunc_smooth fP) (p.1, t))
          ((contDiff_partialY (betaFunc_smooth fP)).continuous.comp
            (continuous_const.prodMk continuous_id) |>.intervalIntegrable 0 p.2)
      rw [hint_eq, hftc]
      ring
    let ψδ : ℝ × ℝ → ℝ := psi (δ / 2)
    have hδ2_pos : 0 < δ / 2 := by positivity
    let ψh : TestFunc plane :=
      ⟨ψδ * hPrim, (contDiff_psi (δ / 2)).mul hhPrim_smooth,
        (hasCompactSupport_psi hδ2_pos).mul_right, Set.subset_univ _⟩
    let α' : TestFunc plane := alphaTest fP - testPartialY ψh
    let β' : TestFunc plane := betaTest fP + testPartialX ψh
    have hα'_punc : tsupport α'.1 ⊆ puncturedPlane := by
      intro p hp
      change p ≠ (0, 0)
      intro h0
      subst h0
      have hopen : IsOpen {q : ℝ × ℝ | |q.1| < δ / 2 ∧ |q.2| < δ / 2} :=
        (isOpen_lt continuous_fst.abs continuous_const).inter
          (isOpen_lt continuous_snd.abs continuous_const)
      have hdisj : Disjoint {q : ℝ × ℝ | |q.1| < δ / 2 ∧ |q.2| < δ / 2}
          (Function.support α'.1) := by
        rw [Set.disjoint_left]
        intro q hq hsupp_q
        have hloc : (fun y : ℝ => ψh.1 (q.1, y)) =ᶠ[nhds q.2] fun y => hPrim (q.1, y) := by
          have hI : Set.Ioo (-(δ / 2)) (δ / 2) ∈ nhds q.2 :=
            isOpen_Ioo.mem_nhds (abs_lt.mp hq.2)
          filter_upwards [hI] with y hy
          change psi (δ / 2) (q.1, y) * hPrim (q.1, y) = hPrim (q.1, y)
          rw [psi_eq_one (p := (q.1, y)) hδ2_pos hq.1.le
            (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩), one_mul]
        have hpy_eq : partialY ψh.1 q = partialY hPrim q := hloc.deriv_eq
        have hα0 : α'.1 q = 0 := by
          change alphaFunc fP q - partialY ψh.1 q = 0
          rw [hpy_eq, hpy_hPrim q, sub_self]
        exact hsupp_q hα0
      have hnot : ((0 : ℝ), (0 : ℝ)) ∉ closure (Function.support α'.1) := by
        rw [mem_closure_iff]; push Not
        refine ⟨{q : ℝ × ℝ | |q.1| < δ / 2 ∧ |q.2| < δ / 2}, hopen, ⟨by simpa, by simpa⟩, ?_⟩
        exact Set.disjoint_iff_inter_eq_empty.mp hdisj
      exact hnot hp
    have hβ'_punc : tsupport β'.1 ⊆ puncturedPlane := by
      intro p hp
      change p ≠ (0, 0)
      intro h0
      subst h0
      have hopen : IsOpen {q : ℝ × ℝ | |q.1| < δ / 2 ∧ |q.2| < δ / 2} :=
        (isOpen_lt continuous_fst.abs continuous_const).inter
          (isOpen_lt continuous_snd.abs continuous_const)
      have hdisj : Disjoint {q : ℝ × ℝ | |q.1| < δ / 2 ∧ |q.2| < δ / 2}
          (Function.support β'.1) := by
        rw [Set.disjoint_left]
        intro q hq hsupp_q
        have hloc : (fun x : ℝ => ψh.1 (x, q.2)) =ᶠ[nhds q.1] fun x => hPrim (x, q.2) := by
          have hI : Set.Ioo (-(δ / 2)) (δ / 2) ∈ nhds q.1 :=
            isOpen_Ioo.mem_nhds (abs_lt.mp hq.1)
          filter_upwards [hI] with x hx
          change psi (δ / 2) (x, q.2) * hPrim (x, q.2) = hPrim (x, q.2)
          rw [psi_eq_one (p := (x, q.2)) hδ2_pos
            (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) hq.2.le, one_mul]
        have hpx_eq : partialX ψh.1 q = partialX hPrim q := hloc.deriv_eq
        have hβ0 : β'.1 q = 0 := by
          change betaFunc fP q + partialX ψh.1 q = 0
          rw [hpx_eq, hpx_hPrim q (by linarith [hq.1]) (by linarith [hq.2]), add_neg_cancel]
        exact hsupp_q hβ0
      have hnot : ((0 : ℝ), (0 : ℝ)) ∉ closure (Function.support β'.1) := by
        rw [mem_closure_iff]; push Not
        refine ⟨{q : ℝ × ℝ | |q.1| < δ / 2 ∧ |q.2| < δ / 2}, hopen, ⟨by simpa, by simpa⟩, ?_⟩
        exact Set.disjoint_iff_inter_eq_empty.mp hdisj
      exact hnot hp
    let α'p : TestFunc puncturedPlane := ⟨α'.1, α'.2.1, α'.2.2.1, hα'_punc⟩
    let β'p : TestFunc puncturedPlane := ⟨β'.1, β'.2.1, β'.2.2.1, hβ'_punc⟩
    have hUV_eq : U' (alphaTest fP) + V' (betaTest fP) =
        U' (includeTest (Set.subset_univ _) α'p) + V' (includeTest (Set.subset_univ _) β'p) := by
      have h1 : includeTest (Set.subset_univ _) α'p = alphaTest fP - testPartialY ψh := rfl
      have h2 : includeTest (Set.subset_univ _) β'p = betaTest fP + testPartialX ψh := rfl
      rw [h1, h2, map_sub, map_add, hcurl_free ψh]
      ring
    have hdecomp_punc : f = cVal fP • chiTest + testPartialX α'p + testPartialY β'p := by
      apply Subtype.ext
      have hd := congrArg Subtype.val (poincare_decomp fP)
      have hpx_α : partialX α'.1 = partialX (alphaFunc fP) - partialX (partialY ψh.1) :=
        partialX_sub (alphaFunc_smooth fP) (contDiff_partialY ψh.2.1)
      have hpy_β : partialY β'.1 = partialY (betaFunc fP) + partialY (partialX ψh.1) :=
        partialY_add (betaFunc_smooth fP) (contDiff_partialX ψh.2.1)
      have hcomm := partialX_partialY_comm ψh.2.1
      funext p
      have hdp := congrFun hd p
      have hcomm_p : partialX (partialY ψh.1) p = partialY (partialX ψh.1) p := congrFun hcomm p
      change f.1 p = cVal fP * chi p + partialX (alphaFunc fP) p + partialY (betaFunc fP) p at hdp
      change f.1 p = cVal fP * chi p + partialX α'.1 p + partialY β'.1 p
      rw [hpx_α, hpy_β, Pi.sub_apply, Pi.add_apply, hcomm_p]
      linarith
    change cVal fP * φ chiTest - U' (alphaTest fP) - V' (betaTest fP) = φ f
    have hsum : U' (alphaTest fP) + V' (betaTest fP) = -(φ (testPartialX α'p) + φ (testPartialY β'p)) := by
      rw [hUV_eq, hU'_ext α'p, hV'_ext β'p]; ring
    have hφ_f : φ f = cVal fP * φ chiTest + φ (testPartialX α'p) + φ (testPartialY β'p) := by
      conv_lhs => rw [hdecomp_punc]
      rw [map_add, map_add, map_smul, smul_eq_mul]
    linarith

end

end OMA.P_mo_288487

theorem OMA.solution : type_of% @OMA.S_mo_288487.main :=
  OMA.P_mo_288487.main_proof


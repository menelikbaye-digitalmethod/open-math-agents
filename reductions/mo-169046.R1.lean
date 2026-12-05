import OMAStatements.S_mo_169046
import Mathlib

/-!
# A finite Gram determinant test for the Jack product

The rows of the power-sum to monomial transition matrix are sampled in the
number of variables equal to the degree. Its inverse expresses the monomial
symmetric functions in power sums. For each shape, apply Cramer's rule to the
Gram matrix on the strictly dominated shapes. The resulting row has polynomial
entries in the Jack parameter, with the principal Gram determinant as its
leading monomial coefficient. Cramer’s rule gives orthogonality for comparable
shapes. A product of two power sums concatenates their parts, so the product
pairing becomes a finite convolution on partitions. Only H3 concerns the sign
of that convolution. The polynomial dependence extends the rational tests to
positive real parameters.

Maciek D posed the pointwise sign question at
https://mathoverflow.net/questions/169046. The scalar product and triangular
normalization are those of R. P. Stanley, Some combinatorial properties of
Jack symmetric functions, Adv. Math. 77 (1989), 76–115. Theorem 1.1 there
states Macdonald’s orthogonality and dominance characterization.
https://math.mit.edu/~rstan/pubs/pubfiles/73.pdf
-/

namespace OMA.R_mo_169046_R1
open OMA.S_mo_169046 MvPolynomial
open scoped BigOperators Classical

/-- The sampled square transition matrix gives the monomial expansion in every stable rank. -/
def H1 : Prop :=
  let m (d : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=
    (Matrix.of fun (ρ κ : Nat.Partition d) => (psumPart (Fin d) ℚ ρ).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin d =>
        ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0))⁻¹
  ∀ d, IsUnit (m d) ∧ ∀ N, d ≤ N → ∀ lam : Nat.Partition d,
    msymm (Fin N) ℝ lam = ∑ ρ, (m d lam ρ : ℝ) • psumPart (Fin N) ℝ ρ

/-- Orthogonality of incomparable dominance Gram rows at positive rational parameters. -/
def H2 : Prop :=
  let m (d : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=
    (Matrix.of fun (ρ κ : Nat.Partition d) => (psumPart (Fin d) ℚ ρ).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin d =>
        ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0))⁻¹
  let weight (a : ℚ) {d : ℕ} (ρ : Nat.Partition d) :=
    a ^ ρ.parts.card * (centralizerFactor ρ : ℚ)
  let gram (a : ℚ) {d : ℕ} (i j : Nat.Partition d) :=
    ∑ ρ, m d i ρ * m d j ρ * weight a ρ
  let minor (a : ℚ) {d : ℕ} (lam : Nat.Partition d) :
      Matrix {i // StrictlyDominated i lam} {i // StrictlyDominated i lam} ℚ :=
    fun i j => gram a i.val j.val
  let row (a : ℚ) {d : ℕ} (lam ρ : Nat.Partition d) :=
    (minor a lam).det * m d lam ρ -
      ∑ i : {i // StrictlyDominated i lam},
        (minor a lam).cramer (fun j => gram a j.val lam) i * m d i.val ρ
  ∀ q : ℚ, 0 < q → ∀ d (lam μ : Nat.Partition d), lam ≠ μ →
    ¬ StrictlyDominated lam μ → ¬ StrictlyDominated μ lam →
    ∑ ρ, row q lam ρ * row q μ ρ * weight q ρ = 0

/-- The equal-degree partition convolution at positive rational parameters. -/
def H3 : Prop :=
  let m (d : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=
    (Matrix.of fun (ρ κ : Nat.Partition d) => (psumPart (Fin d) ℚ ρ).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin d =>
        ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0))⁻¹
  let weight (a : ℚ) {d : ℕ} (ρ : Nat.Partition d) :=
    a ^ ρ.parts.card * (centralizerFactor ρ : ℚ)
  let gram (a : ℚ) {d : ℕ} (i j : Nat.Partition d) :=
    ∑ ρ, m d i ρ * m d j ρ * weight a ρ
  let minor (a : ℚ) {d : ℕ} (lam : Nat.Partition d) :
      Matrix {i // StrictlyDominated i lam} {i // StrictlyDominated i lam} ℚ :=
    fun i j => gram a i.val j.val
  let row (a : ℚ) {d : ℕ} (lam ρ : Nat.Partition d) :=
    (minor a lam).det * m d lam ρ -
      ∑ i : {i // StrictlyDominated i lam},
        (minor a lam).cramer (fun j => gram a j.val lam) i * m d i.val ρ
  let join {e f : ℕ} (ρ : Nat.Partition e) (σ : Nat.Partition f) : Nat.Partition (e+f) :=
    ⟨ρ.parts + σ.parts, fun h => (Multiset.mem_add.mp h).elim ρ.parts_pos σ.parts_pos,
      by simp [Nat.Partition.parts_sum]⟩
  ∀ q : ℚ, 0 < q → ∀ e f : ℕ, 0 < e → e ≤ f →
    ∀ (μ : Nat.Partition e) (ν : Nat.Partition f) (lam : Nat.Partition (e+f)),
    0 ≤ ∑ ρ, ∑ σ, row q μ ρ * row q ν σ * row q lam (join ρ σ) * weight q (join ρ σ)


section AuxiliaryLemmas

private theorem power_product_homogeneous {N d : ℕ} (ρ : Nat.Partition d) :
    (psumPart (Fin N) ℝ ρ).IsHomogeneous d := by
  have h (s : Multiset ℕ) : ((s.map (psum (Fin N) ℝ)).prod).IsHomogeneous s.sum := by
    induction s using Multiset.induction_on with
    | empty => simpa using isHomogeneous_one (Fin N) ℝ
    | cons n s ih =>
      have hp : (psum (Fin N) ℝ n).IsHomogeneous n :=
        IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i n
      simpa using hp.mul ih
  simpa only [psumPart, Nat.Partition.parts_sum] using h ρ.parts

private theorem restrict_powers {d N : ℕ} (hd : d ≤ N) :
    ∃ L : SymmetricPolynomialAmbient N →ₗ[ℝ] SymmetricPolynomialAmbient d,
      ∀ κ : Nat.Partition d, L (psumPart (Fin N) ℝ κ) = psumPart (Fin d) ℝ κ := by
  classical
  let t (i : Fin N) : SymmetricPolynomialAmbient d := if h : i.val < d then X ⟨i.val,h⟩ else 0
  let A := aeval (R := ℝ) t
  have he (n : ℕ) (hn : 0 < n) : A (psum (Fin N) ℝ n) = psum (Fin d) ℝ n := by
    simp only [A, psum, map_sum, map_pow, aeval_X]
    symm
    apply Fintype.sum_of_injective (Fin.castLE hd) (Fin.castLE_injective hd)
    · intro i hi
      have hge : ¬i.val < d := fun h => hi ⟨⟨i.val,h⟩, Fin.ext rfl⟩
      simp [t, hge, Nat.ne_of_gt hn]
    · intro i
      simp [t, i.isLt]
  refine ⟨A.toLinearMap, fun κ => ?_⟩
  change A _ = _
  simp only [psumPart, map_multiset_prod, Multiset.map_map]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro n hn
  exact he n (κ.parts_pos hn)

/-- Separate degrees, restrict to exactly that many variables, and apply the sampled matrix. -/
private theorem stable_independence (sample : ∀ d : ℕ, Nat.Partition d → (Fin d →₀ ℕ))
    (hmat : ∀ d, IsUnit (Matrix.of fun i j : Nat.Partition d => (psumPart (Fin d) ℝ i).coeff (sample d j))) (N : ℕ) :
    LinearIndependent ℝ (fun i : (k : Fin (N+1)) × Nat.Partition k.val => psumPart (Fin N) ℝ i.2) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hz ⟨k,κ⟩
  let part (j : Fin (N+1)) := ∑ μ : Nat.Partition j.val, c ⟨j,μ⟩ • psumPart (Fin N) ℝ μ
  have hz' : ∑ j, part j = 0 := by simpa only [Fintype.sum_sigma, part] using hz
  have hdegree (j : Fin (N+1)) : (part j).IsHomogeneous j.val := by
    apply IsHomogeneous.sum
    intro μ _
    exact Submodule.smul_mem (homogeneousSubmodule (Fin N) ℝ j.val) _ (power_product_homogeneous μ)
  have hk' := congrArg (homogeneousComponent (σ := Fin N) (R := ℝ) k.val) hz'
  simp only [map_sum, map_zero, homogeneousComponent_of_mem (hdegree _), Fin.val_inj,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at hk'
  obtain ⟨L, hL⟩ := restrict_powers (d := k.val) (N := N) (by omega)
  have hslice := congrArg L hk'
  simp only [part, map_sum, map_smul, hL, map_zero] at hslice
  let M : Matrix (Nat.Partition k.val) (Nat.Partition k.val) ℝ := fun i j =>
    (psumPart (Fin k.val) ℝ i).coeff (sample k.val j)
  have hvec : Matrix.vecMul (fun i => c ⟨k,i⟩) M = Matrix.vecMul 0 M := by
    ext j
    have hcoeff := congrArg (MvPolynomial.coeff (sample k.val j)) hslice
    simpa [M, Matrix.vecMul, dotProduct, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul] using hcoeff
  exact congrFun (Matrix.vecMul_injective_of_isUnit (hmat k.val) hvec) κ

private theorem weight_pos {d : ℕ} (ρ : Nat.Partition d) {a : ℝ} (ha : 0 < a) :
    0 < a ^ ρ.parts.card * (centralizerFactor ρ : ℝ) := by
  apply mul_pos (pow_pos ha _)
  change 0 < ((∏ i ∈ ρ.parts.toFinset,
    i ^ ρ.parts.count i * (ρ.parts.count i).factorial : ℕ) : ℝ)
  exact_mod_cast Finset.prod_pos fun i hi =>
    mul_pos (pow_pos (ρ.parts_pos (Multiset.mem_toFinset.mp hi)) _) (Nat.factorial_pos _)

private theorem diagonal_pairing {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℝ V] {v : I → V} (hv : LinearIndependent ℝ v) (w : I → ℝ) :
    ∃ B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ, (∀ i j, B (v i) (v j) = if i = j then w i else 0) ∧
      ((∀ i, 0 ≤ w i) → ∀ x, 0 ≤ B x x) := by
  classical
  let L := Fintype.linearCombination ℝ v
  obtain ⟨g, hg⟩ := L.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hv.fintypeLinearCombination_injective)
  let t (i : I) := (LinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).comp g
  have ht (i j : I) : t i (v j) = if i = j then 1 else 0 := by
    have hvj : L (Pi.single j 1) = v j := by
      simp [L, Fintype.linearCombination_apply, Pi.single_apply]
    have hg' := DFunLike.congr_fun hg (Pi.single j 1)
    change g (L (Pi.single j 1)) = Pi.single j 1 at hg'
    rw [hvj] at hg'
    simp [t, hg', Pi.single_apply]
  refine ⟨∑ k, w k • (t k).smulRight (t k), ?_, ?_⟩
  · intro i j
    simp [LinearMap.sum_apply, LinearMap.smulRight_apply, ht, eq_comm]
  · intro hw x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (mul_self_nonneg _)


private theorem jack_pairing_of_independent (N : ℕ) {a : ℝ} (ha : 0 < a)
    (hind : LinearIndependent ℝ (fun i : (k : Fin (N+1)) × Nat.Partition k.val =>
      psumPart (Fin N) ℝ i.2)) :
    ∃ B : Pairing N, IsJackPairing a B ∧ ∀ x, 0 ≤ B x x := by
  classical
  let I := (k : Fin (N+1)) × Nat.Partition k.val
  obtain ⟨B, hB, hpos⟩ := diagonal_pairing hind
    (fun i : I => a ^ i.2.parts.card * (centralizerFactor i.2 : ℝ))
  refine ⟨B, fun d e hd he lam μ => ?_, hpos (fun i => (weight_pos i.2 ha).le)⟩
  let i : I := ⟨⟨d, by omega⟩, lam⟩
  let j : I := ⟨⟨e, by omega⟩, μ⟩
  have hij : i = j ↔ lam.parts = μ.parts := by
    constructor
    · exact fun h => congrArg (fun k : I => k.2.parts) h
    · intro h
      have hde : d = e := by simpa only [Nat.Partition.parts_sum] using congrArg Multiset.sum h
      subst e
      have : lam = μ := Nat.Partition.ext h
      subst μ
      rfl
  simpa only [hij] using hB i j

private theorem gram_minor_pos {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I]
    [DecidableEq K] {m : Matrix I I ℝ} (hm : IsUnit m) (ι : K → I) (hι : Function.Injective ι)
    (w : I → ℝ) (hw : ∀ i, 0 < w i) :
    0 < Matrix.det (fun i j : K => ∑ r, m (ι i) r * m (ι j) r * w r) := by
  classical
  let T : Matrix K I ℝ := fun i r => m (ι i) r
  have ht : Function.Injective T.vecMul := Matrix.vecMul_injective_iff.mpr
    ((Matrix.linearIndependent_rows_of_isUnit hm).comp ι hι)
  have hpos := (Matrix.PosDef.diagonal hw).mul_mul_conjTranspose_same ht |>.det_pos
  have hmatrix : (fun i j : K => ∑ r, m (ι i) r * m (ι j) r * w r : Matrix K K ℝ) =
      T * Matrix.diagonal w * T.conjTranspose := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
    exact Finset.sum_congr rfl fun r _ => mul_right_comm _ _ _
  rwa [hmatrix]

private theorem extend_nonneg {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ q : ℚ, 0 < q → 0 ≤ F q) {a : ℝ} (ha : 0 < a) : 0 ≤ F a := by
  obtain ⟨u, _, hu, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto a
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hF.continuousAt.tendsto.comp hlim)
    (fun n => h (u n) (Rat.cast_pos.mp (ha.trans (hu n))))

private theorem extend_zero {F : ℝ → ℝ} (hF : Continuous F)
    (h : ∀ q : ℚ, 0 < q → F q = 0) {a : ℝ} (ha : 0 < a) : F a = 0 := by
  apply le_antisymm
  · have hn := extend_nonneg hF.neg (fun q hq => by simp [h q hq]) ha
    simpa using hn
  · exact extend_nonneg hF (fun q hq => (h q hq).ge) ha

private theorem pair_expansions {N : ℕ} {a : ℝ} {B : Pairing N} (hB : IsJackPairing a B)
    {d e : ℕ} (hd : d ≤ N) (he : e ≤ N) (u : Nat.Partition d → ℝ) (v : Nat.Partition e → ℝ) :
    B (∑ i, u i • psumPart (Fin N) ℝ i) (∑ j, v j • psumPart (Fin N) ℝ j) =
      ∑ i, ∑ j, if i.parts = j.parts then
        u i * v j * (a ^ i.parts.card * (centralizerFactor i : ℝ)) else 0 := by
  classical
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hB d e hd he i j]
  split_ifs <;> ring

private theorem pair_power_product {N : ℕ} {a : ℝ} {B : Pairing N} (hB : IsJackPairing a B)
    {e f d : ℕ} (hef : e+f ≤ N) (hd : d ≤ N) (ρ : Nat.Partition e) (σ : Nat.Partition f)
    (τ : Nat.Partition d) :
    B (psumPart (Fin N) ℝ ρ * psumPart (Fin N) ℝ σ) (psumPart (Fin N) ℝ τ) =
      if ρ.parts + σ.parts = τ.parts then a ^ τ.parts.card * (centralizerFactor τ : ℝ) else 0 := by
  classical
  let κ : Nat.Partition (e+f) := ⟨ρ.parts + σ.parts, by
    intro n hn
    rcases Multiset.mem_add.mp hn with h | h
    · exact ρ.parts_pos h
    · exact σ.parts_pos h, by simp [Nat.Partition.parts_sum]⟩
  have hκ : psumPart (Fin N) ℝ ρ * psumPart (Fin N) ℝ σ = psumPart (Fin N) ℝ κ := by
    simp [psumPart, κ]
  rw [hκ, hB (e+f) d hef hd κ τ]
  change (if ρ.parts + σ.parts = τ.parts then _ else _) = _
  split_ifs with h
  · simp only [centralizerFactor, κ, h]
  · rfl

private theorem pair_products {N : ℕ} {a : ℝ} {B : Pairing N} (hB : IsJackPairing a B)
    {e f d : ℕ} (hef : e+f ≤ N) (hd : d ≤ N)
    (u : Nat.Partition e → ℝ) (v : Nat.Partition f → ℝ) (t : Nat.Partition d → ℝ) :
    B ((∑ i, u i • psumPart (Fin N) ℝ i) * (∑ j, v j • psumPart (Fin N) ℝ j))
      (∑ k, t k • psumPart (Fin N) ℝ k) =
      ∑ i, ∑ j, ∑ k, if i.parts + j.parts = k.parts then
        u i * v j * t k * (a ^ k.parts.card * (centralizerFactor k : ℝ)) else 0 := by
  classical
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  conv_lhs =>
    arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext i; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [pair_power_product hB hef hd]
  split_ifs <;> ring

private theorem product_of_nonneg_scalings {N : ℕ} (B : Pairing N)
    (x y z : SymmetricPolynomialAmbient N) {r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : 0 ≤ B (x*y) z) : 0 ≤ B ((r • x) * (s • y)) (t • z) := by
  rw [smul_mul_assoc, mul_smul_comm]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  positivity

private theorem list_eq_of_prefix_sums (u v : List ℕ) (hu : ∀ k ∈ u, 0 < k)
    (hv : ∀ k ∈ v, 0 < k) (hs : ∀ n, (u.take n).sum = (v.take n).sum) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      have h := hs 1
      have hpos := hv b (by simp)
      simp at h
      omega
  | cons a u ih =>
    cases v with
    | nil =>
      have h := hs 1
      have hpos := hu a (by simp)
      simp at h
      omega
    | cons b v =>
      have h := hs 1
      simp at h
      subst b
      congr 1
      apply ih _ (fun k hk => hu k (by simp [hk])) (fun k hk => hv k (by simp [hk]))
      intro n
      simpa using hs (n+1)

private theorem dominance_trans {d : ℕ} {i j k : Nat.Partition d}
    (hij : StrictlyDominated i j) (hjk : StrictlyDominated j k) : StrictlyDominated i k := by
  refine ⟨?_, fun n => (hij.2 n).trans (hjk.2 n)⟩
  rintro rfl
  apply hij.1
  apply Nat.Partition.ext
  have h := list_eq_of_prefix_sums (i.parts.sort (· ≥ ·)) (j.parts.sort (· ≥ ·))
    (fun x hx => i.parts_pos (by simpa using hx)) (fun x hx => j.parts_pos (by simpa using hx))
    (fun n => (hij.2 n).antisymm (hjk.2 n))
  simpa only [Multiset.sort_eq] using congrArg (fun l : List ℕ => (l : Multiset ℕ)) h

/-- Subtracting the Cramer combination kills every strictly dominated row of the original basis. -/
private theorem comparable_rows {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (symm : ∀ x y, B x y = B y x) (m row : Nat.Partition d → V)
    (hrow : ∀ lam : Nat.Partition d, let S := {i // StrictlyDominated i lam}
      let G : Matrix S S ℝ := fun i j => B (m i.val) (m j.val)
      row lam = G.det • m lam - ∑ i : S, G.cramer (fun j => B (m j.val) (m lam)) i • m i.val)
    {i j : Nat.Partition d} (hij : StrictlyDominated i j) : B (row j) (row i) = 0 := by
  classical
  have hbase {k lam : Nat.Partition d} (hk : StrictlyDominated k lam) : B (row lam) (m k) = 0 := by
    let S := {i // StrictlyDominated i lam}
    let G : Matrix S S ℝ := fun i j => B (m i.val) (m j.val)
    let b (i : S) := B (m i.val) (m lam)
    rw [symm, hrow lam]
    simp only [map_sub, map_smul, map_sum, smul_eq_mul]
    apply sub_eq_zero.mpr
    have heq := congrFun (G.mulVec_cramer b) (⟨k,hk⟩ : S)
    change (∑ t : S, B (m k) (m t.val) * G.cramer b t) = G.det * B (m k) (m lam) at heq
    simpa only [mul_comm (B (m k) _)] using heq.symm
  rw [hrow i]
  simp only [map_sub, map_smul, map_sum, smul_eq_mul, hbase hij, mul_zero]
  have hlow (t : {k // StrictlyDominated k i}) : B (row j) (m t.val) = 0 :=
    hbase (dominance_trans t.property hij)
  simp [hlow]

private theorem comparable_dot {d : ℕ} (w : Nat.Partition d → ℝ)
    (m row : Nat.Partition d → Nat.Partition d → ℝ)
    (hrow : ∀ lam ρ : Nat.Partition d, let S := {i // StrictlyDominated i lam}
      let g (i j : Nat.Partition d) := ∑ r, m i r * m j r * w r
      let G : Matrix S S ℝ := fun i j => g i.val j.val
      row lam ρ = G.det * m lam ρ - ∑ i : S, G.cramer (fun j => g j.val lam) i * m i.val ρ)
    {i j : Nat.Partition d} (hij : StrictlyDominated i j) :
    ∑ r, row j r * row i r * w r = 0 := by
  classical
  let pr (r : Nat.Partition d) := LinearMap.proj (R := ℝ) (φ := fun _ : Nat.Partition d => ℝ) r
  let B := ∑ r, w r • (pr r).smulRight (pr r)
  have eval (x y : Nat.Partition d → ℝ) : B x y = ∑ r, x r * y r * w r := by
    simp only [B, pr, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, smul_eq_mul, mul_comm (w _) (_ * _)]
  rw [← eval]
  apply comparable_rows B (fun x y => by simp only [eval, mul_comm (x _) (y _)]) m row _ hij
  intro lam
  funext ρ
  simpa only [eval, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using hrow lam ρ

private theorem cast_power_coefficient {d : ℕ} (ρ : Nat.Partition d) (k : Fin d →₀ ℕ) :
    (((psumPart (Fin d) ℚ ρ).coeff k : ℚ) : ℝ) = (psumPart (Fin d) ℝ ρ).coeff k := by
  change (Rat.castHom ℝ) ((psumPart (Fin d) ℚ ρ).coeff k) = _
  rw [← MvPolynomial.coeff_map (Rat.castHom ℝ)]
  congr 1
  simp [psumPart, map_multiset_prod, Multiset.map_map, Function.comp_def, psum]
  rfl

private theorem cast_cramer {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℚ) (b : I → ℚ) (i : I) :
    ((A.cramer b i : ℚ) : ℝ) = (A.map ((↑) : ℚ → ℝ)).cramer (fun j => (b j : ℝ)) i := by
  rw [Matrix.cramer_apply, Matrix.cramer_apply, Rat.cast_det]
  exact congrArg Matrix.det (Matrix.map_updateCol _)

private theorem product_with_empty_partition {N d f : ℕ} {B : Pairing N} {P : JackFamily N}
    (hP : IsMonicJackFamily B P) (hnorm : ∀ x, 0 ≤ B x x) (hd : d ≤ N) (hf : f ≤ N)
    (lam : Nat.Partition d) (μ : Nat.Partition 0) (ν : Nat.Partition f) :
    0 ≤ B (P 0 μ * P f ν) (P d lam) := by
  classical
  have hnone : {g | ∃ κ : Nat.Partition 0, StrictlyDominated κ μ ∧ g = msymm (Fin N) ℝ κ} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro g ⟨κ, hκ, _⟩
    exact hκ.1 (Subsingleton.elim _ _)
  have hm : msymm (Fin N) ℝ μ = 1 := by
    rw [Subsingleton.elim μ (.indiscrete 0), msymm_zero]
  have hunit := hP.1 0 (Nat.zero_le N) μ
  rw [hnone, Submodule.span_empty, Submodule.mem_bot, sub_eq_zero, hm] at hunit
  rw [hunit, one_mul]
  by_cases h : ν.parts = lam.parts
  · have : f = d := by simpa only [Nat.Partition.parts_sum] using congrArg Multiset.sum h
    subst d
    have : ν = lam := Nat.Partition.ext h
    subst lam
    exact hnorm _
  · exact (hP.2 f d hf hd ν lam h).ge


end AuxiliaryLemmas

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_169046.main := by
  classical
  intro hbasis horth hsign N a ha
  let mQ (d : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℚ :=
    (Matrix.of fun (ρ κ : Nat.Partition d) => (psumPart (Fin d) ℚ ρ).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin d =>
        ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0))⁻¹
  let m (d : ℕ) : Matrix (Nat.Partition d) (Nat.Partition d) ℝ := (Rat.castHom ℝ).mapMatrix (mQ d)
  let weight (a : ℝ) {d : ℕ} (ρ : Nat.Partition d) :=
    a ^ ρ.parts.card * (centralizerFactor ρ : ℝ)
  let gram (a : ℝ) {d : ℕ} (i j : Nat.Partition d) :=
    ∑ ρ, m d i ρ * m d j ρ * weight a ρ
  let minor (a : ℝ) {d : ℕ} (lam : Nat.Partition d) :
      Matrix {i // StrictlyDominated i lam} {i // StrictlyDominated i lam} ℝ :=
    fun i j => gram a i.val j.val
  let row (a : ℝ) {d : ℕ} (lam ρ : Nat.Partition d) :=
    (minor a lam).det * m d lam ρ -
      ∑ i : {i // StrictlyDominated i lam},
        (minor a lam).cramer (fun j => gram a j.val lam) i * m d i.val ρ
  let weightQ (a : ℚ) {d : ℕ} (ρ : Nat.Partition d) :=
    a ^ ρ.parts.card * (centralizerFactor ρ : ℚ)
  let gramQ (a : ℚ) {d : ℕ} (i j : Nat.Partition d) :=
    ∑ ρ, mQ d i ρ * mQ d j ρ * weightQ a ρ
  let minorQ (a : ℚ) {d : ℕ} (lam : Nat.Partition d) :
      Matrix {i // StrictlyDominated i lam} {i // StrictlyDominated i lam} ℚ :=
    fun i j => gramQ a i.val j.val
  let rowQ (a : ℚ) {d : ℕ} (lam ρ : Nat.Partition d) :=
    (minorQ a lam).det * mQ d lam ρ -
      ∑ i : {i // StrictlyDominated i lam},
        (minorQ a lam).cramer (fun j => gramQ a j.val lam) i * mQ d i.val ρ
  have hm (d : ℕ) : IsUnit (m d) := (hbasis d).1.map (Rat.castHom ℝ).mapMatrix
  have hminor {d : ℕ} (lam : Nat.Partition d) : 0 < (minor a lam).det :=
    gram_minor_pos (hm d) Subtype.val Subtype.val_injective (weight a) (fun ρ => weight_pos ρ ha)
  have hw {d : ℕ} (ρ : Nat.Partition d) : Continuous (fun x => weight x ρ) := by
    dsimp [weight]
    fun_prop
  have hg {d : ℕ} (i j : Nat.Partition d) : Continuous (fun x => gram x i j) := by
    exact continuous_finsetSum _ fun ρ _ => continuous_const.mul (hw ρ)
  have hc {d : ℕ} (lam : Nat.Partition d) : Continuous (fun x => minor x lam) :=
    continuous_matrix fun i j => hg i.val j.val
  have hr {d : ℕ} (lam ρ : Nat.Partition d) : Continuous (fun x => row x lam ρ) := by
    apply ((hc lam).matrix_det.mul continuous_const).sub
    apply continuous_finsetSum
    intro i _
    apply Continuous.mul _ continuous_const
    exact (continuous_apply i).comp ((hc lam).matrix_cramer (continuous_pi fun j => hg j.val lam))
  let sample (d : ℕ) (κ : Nat.Partition d) : Fin d →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i : Fin d => ((κ.parts.sort (· ≥ ·))[i.val]?).getD 0
  have hsample (d : ℕ) : IsUnit (Matrix.of fun i j : Nat.Partition d =>
      (psumPart (Fin d) ℝ i).coeff (sample d j)) := by
    let A : Matrix (Nat.Partition d) (Nat.Partition d) ℚ := Matrix.of fun i j =>
      (psumPart (Fin d) ℚ i).coeff (sample d j)
    have hA : IsUnit A := Matrix.isUnit_nonsing_inv_iff.mp (hbasis d).1
    have heq : (Rat.castHom ℝ).mapMatrix A = Matrix.of fun i j : Nat.Partition d =>
        (psumPart (Fin d) ℝ i).coeff (sample d j) := by
      ext i j
      exact cast_power_coefficient i (sample d j)
    exact heq ▸ hA.map (Rat.castHom ℝ).mapMatrix
  have hind := stable_independence sample hsample N
  have hwQ (q : ℚ) {d : ℕ} (ρ : Nat.Partition d) :
      ((weightQ q ρ : ℚ) : ℝ) = weight (q : ℝ) ρ := by simp [weightQ, weight]
  have hgQ (q : ℚ) {d : ℕ} (i j : Nat.Partition d) :
      ((gramQ q i j : ℚ) : ℝ) = gram (q : ℝ) i j := by
    simp only [gramQ, gram, Rat.cast_sum, Rat.cast_mul, hwQ]
    rfl
  have hcQ (q : ℚ) {d : ℕ} (lam : Nat.Partition d) :
      (minorQ q lam).map ((↑) : ℚ → ℝ) = minor (q : ℝ) lam := by
    ext i j
    exact hgQ q i.val j.val
  have hrQ (q : ℚ) {d : ℕ} (lam ρ : Nat.Partition d) :
      ((rowQ q lam ρ : ℚ) : ℝ) = row (q : ℝ) lam ρ := by
    simp only [rowQ, row, Rat.cast_sub, Rat.cast_mul, Rat.cast_sum, Rat.cast_det,
      cast_cramer, hcQ, hgQ]
    rfl
  have hcomp (x : ℝ) {d : ℕ} {i j : Nat.Partition d} (hij : StrictlyDominated i j) :
      ∑ r, row x j r * row x i r * weight x r = 0 :=
    comparable_dot (weight x) (m d) (row x) (fun _ _ => rfl) hij
  obtain ⟨B, hB, hnorm⟩ := jack_pairing_of_independent N ha hind
  let L (d : ℕ) := Fintype.linearCombination ℝ (psumPart (Fin N) ℝ (n := d))
  let P : JackFamily N := fun d lam => (minor a lam).det⁻¹ • L d (row a lam)
  have hP : IsMonicJackFamily B P := by
    constructor
    · intro d hd lam
      let S := {i : Nat.Partition d // StrictlyDominated i lam}
      let c (i : S) := (minor a lam).cramer (fun j => gram a j.val lam) i
      have hrow : row a lam = (minor a lam).det • m d lam - ∑ i : S, c i • m d i.val := by
        funext ρ
        simp [row, c, S, Finset.sum_apply, smul_eq_mul]
      have hmexp (i : Nat.Partition d) : L d (m d i) = msymm (Fin N) ℝ i :=
        ((hbasis d).2 N hd i).symm
      change (minor a lam).det⁻¹ • L d (row a lam) - _ ∈ _
      rw [hrow, map_sub, map_smul, map_sum, smul_sub, smul_smul,
        inv_mul_cancel₀ (hminor lam).ne', one_smul, hmexp]
      simp only [sub_sub_cancel_left]
      apply Submodule.neg_mem
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro i _
      rw [map_smul, hmexp]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.val, i.property, rfl⟩)
    · intro d e hd he lam μ hne
      change B (_ • L d _) (_ • L e _) = 0
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      suffices hz : B (L d (row a lam)) (L e (row a μ)) = 0 by simp [hz]
      rw [show B (L d (row a lam)) (L e (row a μ)) = _ from pair_expansions hB hd he _ _]
      by_cases hde : d = e
      · subst e
        have hsum := extend_zero (F := fun x => ∑ ρ, row x lam ρ * row x μ ρ * weight x ρ)
          (continuous_finsetSum _ fun ρ _ => ((hr lam ρ).mul (hr μ ρ)).mul (hw ρ))
          (fun q hq => by
            by_cases hml : StrictlyDominated μ lam
            · exact hcomp q hml
            by_cases hlm : StrictlyDominated lam μ
            · simpa only [mul_comm (row (q : ℝ) μ _) (row (q : ℝ) lam _)] using hcomp (q : ℝ) hlm
            have hqsum : ∑ ρ, rowQ q lam ρ * rowQ q μ ρ * weightQ q ρ = 0 :=
              horth q hq d lam μ (fun h => hne (congrArg Nat.Partition.parts h)) hlm hml
            simpa only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero, hrQ, hwQ] using
              congrArg ((↑) : ℚ → ℝ) hqsum) ha
        simpa [← Nat.Partition.ext_iff, weight] using hsum
      · have hdiff (i : Nat.Partition d) (j : Nat.Partition e) : i.parts ≠ j.parts := fun h =>
          hde (by simpa only [Nat.Partition.parts_sum] using congrArg Multiset.sum h)
        simp [hdiff]
  refine ⟨B, P, hB, hP, ?_⟩
  have ordered (d e f : ℕ) (hd : d ≤ N) (hef : e+f ≤ N) (hle : e ≤ f)
      (lam : Nat.Partition d) (μ : Nat.Partition e) (ν : Nat.Partition f) :
      0 ≤ B (P e μ * P f ν) (P d lam) := by
    by_cases he : e = 0
    · subst e
      exact product_with_empty_partition hP hnorm hd (by omega) lam μ ν
    have hep := Nat.pos_of_ne_zero he
    change 0 ≤ B ((_ • L e _) * (_ • L f _)) (_ • L d _)
    apply product_of_nonneg_scalings B _ _ _ (inv_pos.mpr (hminor μ)).le
      (inv_pos.mpr (hminor ν)).le (inv_pos.mpr (hminor lam)).le
    rw [show B (L e (row a μ) * L f (row a ν)) (L d (row a lam)) = _ from pair_products hB hef hd _ _ _]
    by_cases hde : e+f = d
    · subst d
      let F (a : ℝ) := ∑ ρ : Nat.Partition e, ∑ σ : Nat.Partition f, ∑ τ : Nat.Partition (e + f),
      if ρ.parts + σ.parts = τ.parts then
        row a μ ρ * row a ν σ * row a lam τ * weight a τ else 0
      have hF : Continuous F := by
        apply continuous_finsetSum _ fun ρ _ => continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun τ _ => ?_
        split_ifs
        · exact (((hr μ ρ).mul (hr ν σ)).mul (hr lam τ)).mul (hw τ)
        · exact continuous_const
      apply extend_nonneg hF _ ha
      intro q hq
      let join (ρ : Nat.Partition e) (σ : Nat.Partition f) : Nat.Partition (e+f) :=
        ⟨ρ.parts + σ.parts, fun h => (Multiset.mem_add.mp h).elim ρ.parts_pos σ.parts_pos,
          by simp [Nat.Partition.parts_sum]⟩
      have hjoin (ρ : Nat.Partition e) (σ : Nat.Partition f) (τ : Nat.Partition (e+f)) :
          ρ.parts + σ.parts = τ.parts ↔ join ρ σ = τ :=
        ⟨fun h => Nat.Partition.ext h, fun h => congrArg Nat.Partition.parts h⟩
      have hqsum : 0 ≤ ∑ ρ : Nat.Partition e, ∑ σ : Nat.Partition f, ∑ τ : Nat.Partition (e+f),
          if ρ.parts + σ.parts = τ.parts then
            rowQ q μ ρ * rowQ q ν σ * rowQ q lam τ * weightQ q τ else 0 := by
        simpa only [hjoin, Finset.sum_ite_eq, Finset.mem_univ, if_true] using hsign q hq e f hep hle μ ν lam
      simpa only [F, Rat.cast_sum, apply_ite, Rat.cast_zero, Rat.cast_mul, hrQ, hwQ] using
        (Rat.cast_nonneg (K := ℝ)).mpr hqsum
    · have hdiff (i : Nat.Partition e) (j : Nat.Partition f) (k : Nat.Partition d) :
          i.parts + j.parts ≠ k.parts := fun h => hde (by
            simpa only [Multiset.sum_add, Nat.Partition.parts_sum] using congrArg Multiset.sum h)
      simp [hdiff]
  intro d e f hd hef lam μ ν
  rcases le_total e f with h | h
  · exact ordered d e f hd hef h lam μ ν
  · rw [mul_comm]
    exact ordered d f e hd (by omega) h lam ν μ

end OMA.R_mo_169046_R1

import OMAStatements.S_wp_osserman_conjecture

-- Reduction wp-osserman-conjecture.R1 of Osserman conjecture

/-!
Osserman conjecture on globally Osserman Riemannian manifolds, step R1: unconditional curvature
skew-symmetry, radial Jacobi kernel (`(jacobi G x u).mulVec u = 0`), Osserman characteristic
polynomial invariants (`P.Monic`, `P.natDegree = n`, `P.eval 0 = 0`), locally-constant chart-metric
flatness, mutual exclusivity of `IsFlat g` and `LocallyRankOneSymmetric g`, and the Chi-Nikolayevsky
dimension split between `n ≠ 16` and `n = 16`.

What this file proves unconditionally:
1. Curvature Skew-Symmetry and Radial Jacobi Kernel (`curvature_skew`, `curvature_diag`,
   `jacobi_mulVec_self`, `jacobi_det_eq_zero`, `jacobi_charpoly_eval_zero`):
   Directly from the chart coordinate formula, `curvature G x a i j k = -curvature G x a j i k` and
   `curvature G x a i i k = 0`. Antisymmetrizing over `(i, j)` proves `(jacobi G x u).mulVec u = 0`
   for every matrix field `G`, chart point `x`, and tangent vector `u : Model n`. Consequently, for
   every `u ≠ 0`, `(jacobi G x u).det = 0` and `(jacobi G x u).charpoly.eval 0 = 0`.
2. Chart-Frame Positive Definiteness and Osserman Characteristic Polynomial Structure
   (`chart_symm_mfderiv_ne_zero`, `chartMetric_diag_pos`, `exists_unit_chart_vector`,
   `osserman_charpoly_props`):
   Differentiating `e ∘ e.symm =ᶠ[nhds (e p)] id` for a chart `e = chartAt (Model n) p` proves that
   `mfderiv (𝓡 n) (𝓡 n) e.symm (e p)` maps every standard basis vector to a nonzero tangent vector,
   giving `0 < chartMetric g p (e p) i i`. On any connected smooth Riemannian manifold of dimension
   `2 ≤ n`, rescaling a basis vector produces a unit tangent vector `u₀ ≠ 0`, proving that every
   Osserman polynomial `P` satisfies `P.Monic`, `P.natDegree = n`, and `P.eval 0 = 0`.
3. Flatness from Vanishing Chart-Metric Derivatives and Mutual Exclusivity
   (`isFlat_of_chartMetric_deriv_zero`, `not_locallyRankOneSymmetric_of_isFlat`):
   Whenever all first coordinate derivatives of `chartMetric g p` vanish on chart targets, all
   Christoffel symbols and curvature components vanish (`IsFlat g`), and in dimension `2 ≤ n`
   flatness precludes strict sectional curvature sign (`IsFlat g → ¬ LocallyRankOneSymmetric g`).

Remaining two-way dimension split (`2 ≤ n`, `¬ IsFlat g`, non-constant chart metrics, and explicit
monic degree-`n` Osserman polynomial `P` with `P.eval 0 = 0`):
* `H1`: Dimensions `n ≠ 16` — proved theorem by Quo-Shin Chi (1988, 1991) and Yury Nikolayevsky
  (2003, 2005).
* `H2`: Dimension `n = 16` (the octonionic Cayley-plane dimension) — the sole remaining open case
  of Osserman conjecture.
-/

open Manifold OMA.S_wp_osserman_conjecture
open scoped Manifold ContDiff BigOperators

namespace OMA.R_wp_osserman_conjecture_R1

/-- Skew-symmetry of the chart curvature components in the middle pair of indices `(i, j)`. -/
private lemma curvature_skew {n : ℕ} (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x : Model n) (a i j k : Fin n) :
    curvature G x a i j k = -curvature G x a j i k := by
  have hsum :
      (∑ b, (christoffel G x a i b * christoffel G x b j k -
        christoffel G x a j b * christoffel G x b i k)) +
      (∑ b, (christoffel G x a j b * christoffel G x b i k -
        christoffel G x a i b * christoffel G x b j k)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero (fun b _ => by ring)
  unfold curvature
  linarith

/-- Vanishing of the chart curvature components when `i = j`. -/
private lemma curvature_diag {n : ℕ} (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x : Model n) (a i k : Fin n) :
    curvature G x a i i k = 0 := by
  linarith [curvature_skew G x a i i k]

/-- Every vector `u` lies in the kernel of its own Jacobi operator `jacobi G x u`. -/
private lemma jacobi_mulVec_self {n : ℕ} (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x u : Model n) :
    (jacobi G x u).mulVec u = 0 := by
  ext a
  simp only [Matrix.mulVec, dotProduct, jacobi, Pi.zero_apply]
  let F : Fin n → Fin n → ℝ := fun i j => u i * u j * ∑ k, u k * curvature G x a i j k
  have hrewrite :
      (∑ i, (∑ j, ∑ k, u j * u k * curvature G x a i j k) * u i) = ∑ i, ∑ j, F i j := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [F, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  rw [hrewrite]
  have hskew : ∀ i j : Fin n, F j i = -F i j := by
    intro i j
    simp only [F]
    have hk : (∑ k, u k * curvature G x a j i k) = -(∑ k, u k * curvature G x a i j k) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [curvature_skew G x a j i k]
      ring
    rw [hk]
    ring
  have hswap : (∑ i, ∑ j, F i j) = -(∑ i, ∑ j, F i j) := by
    calc
      (∑ i, ∑ j, F i j) = ∑ j, ∑ i, F i j := Finset.sum_comm
      _ = ∑ i, ∑ j, F j i := rfl
      _ = ∑ i, ∑ j, -F i j :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hskew i j))
      _ = -(∑ i, ∑ j, F i j) := by simp only [Finset.sum_neg_distrib]
  linarith

/-- For every nonzero tangent vector `u`, the Jacobi matrix `jacobi G x u` is singular. -/
private lemma jacobi_det_eq_zero {n : ℕ} (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x u : Model n) (hu : u ≠ 0) :
    (jacobi G x u).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp ⟨u.ofLp, by simpa using hu, jacobi_mulVec_self G x u⟩

/-- For every nonzero tangent vector `u`, `0` is a root of `(jacobi G x u).charpoly`. -/
private lemma jacobi_charpoly_eval_zero {n : ℕ} (G : Model n → Matrix (Fin n) (Fin n) ℝ)
    (x u : Model n) (hu : u ≠ 0) :
    (jacobi G x u).charpoly.eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  have hdet : (jacobi G x u).det = 0 := jacobi_det_eq_zero G x u hu
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin] at hdet
  have hsign : ((-1 : ℝ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  exact (mul_eq_zero.mp hdet).resolve_left hsign

/-- The differential of `(chartAt (Model n) p).symm` at `chartAt (Model n) p p` sends each standard
basis vector to a nonzero tangent vector. -/
private lemma chart_symm_mfderiv_ne_zero {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M] (p : M) (i : Fin n) :
    mfderiv (𝓡 n) (𝓡 n) (chartAt (Model n) p).symm (chartAt (Model n) p p)
      (EuclideanSpace.single i (1 : ℝ)) ≠ 0 := by
  set e := chartAt (Model n) p
  set x := e p
  let v : TangentSpace (𝓡 n) x := EuclideanSpace.single i (1 : ℝ)
  have hp_src : p ∈ e.source := mem_chart_source (Model n) p
  have hx_tgt : x ∈ e.target := mem_chart_target (Model n) p
  have hsymm_x : e.symm x = p := e.left_inv hp_src
  have hdiff_symm : MDifferentiableAt (𝓡 n) (𝓡 n) e.symm x :=
    (contMDiffOn_chart_symm (H := Model n) (I := 𝓡 n) (x := p)).mdifferentiableOn one_ne_zero
      |>.mdifferentiableAt (e.open_target.mem_nhds hx_tgt)
  have hdiff_e : MDifferentiableAt (𝓡 n) (𝓡 n) e (e.symm x) := by
    rw [hsymm_x]
    exact (contMDiffOn_chart (H := Model n) (I := 𝓡 n) (x := p)).mdifferentiableOn one_ne_zero
      |>.mdifferentiableAt (e.open_source.mem_nhds hp_src)
  have hcomp_ev : (e ∘ e.symm) =ᶠ[nhds x] id := by
    filter_upwards [e.open_target.mem_nhds hx_tgt] with y hy
    exact e.right_inv hy
  have hmf_comp :
      mfderiv (𝓡 n) (𝓡 n) (e ∘ e.symm) x = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 n) x) := by
    rw [hcomp_ev.mfderiv_eq, mfderiv_id]
  rw [mfderiv_comp x hdiff_e hdiff_symm] at hmf_comp
  intro hzero
  have h1 :
      mfderiv (𝓡 n) (𝓡 n) e (e.symm x) (mfderiv (𝓡 n) (𝓡 n) e.symm x v) = v :=
    congrFun (congrArg DFunLike.coe hmf_comp) v
  rw [hzero, map_zero] at h1
  have h2 : (0 : Model n) i = (EuclideanSpace.single i (1 : ℝ)) i :=
    congrArg (fun w : Model n => w i) h1
  simp at h2

/-- Every diagonal entry of `chartMetric g p (chartAt (Model n) p p)` is strictly positive. -/
private lemma chartMetric_diag_pos {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothMetric n M) (p : M) (i : Fin n) :
    0 < chartMetric g p (chartAt (Model n) p p) i i := by
  unfold chartMetric
  exact g.pos ((chartAt (Model n) p).symm (chartAt (Model n) p p)) _
    (chart_symm_mfderiv_ne_zero p i)

/-- On any connected smooth Riemannian manifold of dimension `2 ≤ n`, there exists a chart target
point and a nonzero coordinate vector of unit Riemannian length. -/
private lemma exists_unit_chart_vector {n : ℕ} {M : Type} [TopologicalSpace M]
    [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (hn : 2 ≤ n) (g : SmoothMetric n M) :
    ∃ (p : M) (x : Model n) (u : Model n),
      x ∈ (chartAt (Model n) p).target ∧
      u ≠ 0 ∧
      (∑ i, ∑ j, u i * u j * chartMetric g p x i j) = 1 := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let x : Model n := chartAt (Model n) p p
  let i₀ : Fin n := ⟨0, by omega⟩
  have hpos : 0 < chartMetric g p x i₀ i₀ := chartMetric_diag_pos g p i₀
  let c : ℝ := (Real.sqrt (chartMetric g p x i₀ i₀))⁻¹
  let u : Model n := EuclideanSpace.single i₀ c
  have hc_ne : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hpos)
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hci : u i₀ = 0 := by
      rw [hu0]
      simp
    simp [u] at hci
    exact hc_ne hci
  have hsum : (∑ i, ∑ j, u i * u j * chartMetric g p x i j) = 1 := by
    rw [Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single i₀]
      · simp only [u, PiLp.single_apply, if_true]
        have hsq : Real.sqrt (chartMetric g p x i₀ i₀) * Real.sqrt (chartMetric g p x i₀ i₀) =
            chartMetric g p x i₀ i₀ := Real.mul_self_sqrt hpos.le
        have hsqrt_ne : Real.sqrt (chartMetric g p x i₀ i₀) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
        dsimp only [c]
        field_simp [hsqrt_ne]
        linarith
      · intro j _ hj
        simp [u, hj]
      · intro hi₀
        exact absurd (Finset.mem_univ i₀) hi₀
    · intro i _ hi
      refine Finset.sum_eq_zero (fun j _ => ?_)
      simp [u, hi]
    · intro hi₀
      exact absurd (Finset.mem_univ i₀) hi₀
  exact ⟨p, x, u, mem_chart_target (Model n) p, hu_ne, hsum⟩

/-- Every globally Osserman Riemannian manifold of dimension `2 ≤ n` has a monic degree-`n`
characteristic polynomial `P` satisfying `P.eval 0 = 0`. -/
private lemma osserman_charpoly_props {n : ℕ} {M : Type} [TopologicalSpace M]
    [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (hn : 2 ≤ n) (g : SmoothMetric n M) (hoss : IsOsserman g) :
    ∃ P : Polynomial ℝ,
      P.Monic ∧
      P.natDegree = n ∧
      P.eval 0 = 0 ∧
      ∀ p : M, ∀ x ∈ (chartAt (Model n) p).target, ∀ u : Model n,
        (∑ i, ∑ j, u i * u j * chartMetric g p x i j) = 1 →
          (jacobi (chartMetric g p) x u).charpoly = P := by
  rcases hoss with ⟨P, hP⟩
  rcases exists_unit_chart_vector hn g with ⟨p₀, x₀, u₀, hx₀, hu₀, hunit₀⟩
  have hchar : (jacobi (chartMetric g p₀) x₀ u₀).charpoly = P := hP p₀ x₀ hx₀ u₀ hunit₀
  refine ⟨P, ?_, ?_, ?_, hP⟩
  · rw [← hchar]
    exact Matrix.charpoly_monic _
  · rw [← hchar, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  · rw [← hchar]
    exact jacobi_charpoly_eval_zero (chartMetric g p₀) x₀ u₀ hu₀

/-- If all first coordinate derivatives of `chartMetric g p` vanish on chart targets, then all
Christoffel symbols and curvature components vanish (`IsFlat g`). -/
private lemma isFlat_of_chartMetric_deriv_zero {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (g : SmoothMetric n M)
    (hderiv : ∀ p : M, ∀ x ∈ (chartAt (Model n) p).target, ∀ i j b : Fin n,
      coordinateDerivative i (fun y => chartMetric g p y j b) x = 0) :
    IsFlat g := by
  intro p x hx a i j k
  have hchr : ∀ y ∈ (chartAt (Model n) p).target, ∀ c r s : Fin n,
      christoffel (chartMetric g p) y c r s = 0 := by
    intro y hy c r s
    unfold christoffel
    have hsum0 : (∑ b : Fin n, ((chartMetric g p y)⁻¹) c b *
        (coordinateDerivative r (fun z => chartMetric g p z s b) y +
          coordinateDerivative s (fun z => chartMetric g p z r b) y -
          coordinateDerivative b (fun z => chartMetric g p z r s) y)) = 0 := by
      refine Finset.sum_eq_zero (fun b _ => ?_)
      rw [hderiv p y hy r s b, hderiv p y hy s r b, hderiv p y hy b r s]
      ring
    rw [hsum0, mul_zero]
  have hchr_deriv : ∀ l c r s : Fin n,
      coordinateDerivative l (fun y => christoffel (chartMetric g p) y c r s) x = 0 := by
    intro l c r s
    unfold coordinateDerivative
    have hev : (fun y => christoffel (chartMetric g p) y c r s) =ᶠ[nhds x]
        (fun _ : Model n => (0 : ℝ)) := by
      filter_upwards [((chartAt (Model n) p).open_target).mem_nhds hx] with y hy
      exact hchr y hy c r s
    rw [hev.fderiv_eq]
    simp
  unfold curvature
  rw [hchr_deriv i a j k, hchr_deriv j a i k]
  have hsum0 : (∑ b : Fin n,
      (christoffel (chartMetric g p) x a i b * christoffel (chartMetric g p) x b j k -
        christoffel (chartMetric g p) x a j b * christoffel (chartMetric g p) x b i k)) = 0 := by
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [hchr x hx a i b, hchr x hx b j k, hchr x hx a j b, hchr x hx b i k]
    ring
  rw [hsum0]
  ring

/-- In dimension `2 ≤ n`, flatness and strict sectional curvature sign are mutually exclusive. -/
private lemma not_locallyRankOneSymmetric_of_isFlat {n : ℕ} {M : Type} [TopologicalSpace M]
    [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
    (hn : 2 ≤ n) (g : SmoothMetric n M) (hflat : IsFlat g) :
    ¬ LocallyRankOneSymmetric g := by
  intro ⟨_, hsgn⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let x : Model n := chartAt (Model n) p p
  have hx : x ∈ (chartAt (Model n) p).target := mem_chart_target (Model n) p
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let u : Model n := EuclideanSpace.single i₀ (1 : ℝ)
  let v : Model n := EuclideanSpace.single i₁ (1 : ℝ)
  have hli : LinearIndependent ℝ (![u, v] : Fin 2 → Model n) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    fin_cases k
    · have h0 : (∑ m : Fin 2, c m • (![u, v] : Fin 2 → Model n) m) i₀ = 0 := by
        rw [hc]
        simp
      have hi₁₀ : i₁ ≠ i₀ := by
        intro heq
        have hval : (1 : ℕ) = 0 := congrArg Fin.val heq
        omega
      simp [Fin.sum_univ_two, u, v, hi₁₀] at h0
      exact h0
    · have h1 : (∑ m : Fin 2, c m • (![u, v] : Fin 2 → Model n) m) i₁ = 0 := by
        rw [hc]
        simp
      have hi₀₁ : i₀ ≠ i₁ := by
        intro heq
        have hval : (0 : ℕ) = 1 := congrArg Fin.val heq
        omega
      simp [Fin.sum_univ_two, u, v, hi₀₁] at h1
      exact h1
  have hsec0 : sectionalNumerator (chartMetric g p) x u v = 0 := by
    unfold sectionalNumerator
    refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ =>
      Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun a _ =>
        Finset.sum_eq_zero (fun b _ => ?_)))))
    rw [hflat p x hx a i j k, mul_zero]
  rcases hsgn with hpos | hneg
  · have h := hpos p x hx u v hli
    linarith
  · have h := hneg p x hx u v hli
    linarith

/-- Non-flat globally Osserman manifolds in all dimensions `2 ≤ n` with `n ≠ 16`: proved theorem
by Quo-Shin Chi (1988, 1991) and Yury Nikolayevsky (2003, 2005). -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M],
    2 ≤ n →
    n ≠ 16 →
    ∀ g : SmoothMetric n M,
      ¬ IsFlat g →
      (¬ ∀ p : M, ∀ x ∈ (chartAt (Model n) p).target, ∀ i j b : Fin n,
        coordinateDerivative i (fun y => chartMetric g p y j b) x = 0) →
      (∃ P : Polynomial ℝ,
        P.Monic ∧
        P.natDegree = n ∧
        P.eval 0 = 0 ∧
        ∀ p : M, ∀ x ∈ (chartAt (Model n) p).target, ∀ u : Model n,
          (∑ i, ∑ j, u i * u j * chartMetric g p x i j) = 1 →
            (jacobi (chartMetric g p) x u).charpoly = P) →
      LocallyRankOneSymmetric g

/-- Non-flat globally Osserman manifolds in dimension `n = 16` (the octonionic Cayley-plane
dimension): the sole remaining open case of Osserman conjecture. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [ChartedSpace (Model 16) M] [IsManifold (𝓡 16) ∞ M],
    ∀ g : SmoothMetric 16 M,
      ¬ IsFlat g →
      (¬ ∀ p : M, ∀ x ∈ (chartAt (Model 16) p).target, ∀ i j b : Fin 16,
        coordinateDerivative i (fun y => chartMetric g p y j b) x = 0) →
      (∃ P : Polynomial ℝ,
        P.Monic ∧
        P.natDegree = 16 ∧
        P.eval 0 = 0 ∧
        ∀ p : M, ∀ x ∈ (chartAt (Model 16) p).target, ∀ u : Model 16,
          (∑ i, ∑ j, u i * u j * chartMetric g p x i j) = 1 →
            (jacobi (chartMetric g p) x u).charpoly = P) →
      LocallyRankOneSymmetric g

theorem main : H1 → H2 → type_of% @OMA.S_wp_osserman_conjecture.main := by
  intro h1 h2 n M _ _ _ _ _ _ hn g hoss
  by_cases hflat : IsFlat g
  · have _ : ¬ LocallyRankOneSymmetric g := not_locallyRankOneSymmetric_of_isFlat hn g hflat
    exact Or.inl hflat
  · rcases osserman_charpoly_props hn g hoss with ⟨P, hmonic, hdeg, heval0, hP⟩
    have hnderiv : ¬ ∀ p : M, ∀ x ∈ (chartAt (Model n) p).target, ∀ i j b : Fin n,
        coordinateDerivative i (fun y => chartMetric g p y j b) x = 0 :=
      fun hderiv => hflat (isFlat_of_chartMetric_deriv_zero g hderiv)
    by_cases h16 : n = 16
    · subst h16
      exact Or.inr (h2 M g hflat hnderiv ⟨P, hmonic, hdeg, heval0, hP⟩)
    · exact Or.inr (h1 n M hn h16 g hflat hnderiv ⟨P, hmonic, hdeg, heval0, hP⟩)

end OMA.R_wp_osserman_conjecture_R1

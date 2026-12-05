import OMAStatements.S_wp_hopf_conjecture

/-!
Reduction of Hopf's sectional-curvature sign conjecture for closed connected even-dimensional
Riemannian manifolds into low even dimensions (dimensions 2 and 4, covered by Gauss-Bonnet and
Chern's 1955 theorem) and higher even dimensions (2 * d >= 6).

Unconditional results established before splitting:
1. Existence of a linearly independent coordinate tangent plane in Model (2 * d) for every
   positive d, and mutual exclusivity of globally positive and globally negative sectional
   curvature on any connected manifold M.
2. Identical vanishing of coordinate derivatives, Christoffel symbols, Riemann curvature
   components, and sectional curvature numerators at any chart point around which the pulled-back
   metric tensor is locally constant, unconditionally discharging all Riemannian manifolds with a
   locally Euclidean chart patch (including all flat manifolds such as flat even-dimensional tori)
   across all even dimensions 2 * d.
-/

open Manifold AlgebraicTopology OMA.S_wp_hopf_conjecture
open scoped Manifold ContDiff BigOperators

namespace OMA.R_wp_hopf_conjecture_R1

private lemma linearIndependent_coord_pair {d : ℕ} (hd : 0 < d) :
    LinearIndependent ℝ
      (![EuclideanSpace.single (⟨0, by omega⟩ : Fin (2 * d)) (1 : ℝ),
         EuclideanSpace.single (⟨1, by omega⟩ : Fin (2 * d)) (1 : ℝ)] :
        Fin 2 → Model (2 * d)) := by
  let k₀ : Fin (2 * d) := ⟨0, by omega⟩
  let k₁ : Fin (2 * d) := ⟨1, by omega⟩
  let e₀ : Model (2 * d) := EuclideanSpace.single k₀ (1 : ℝ)
  let e₁ : Model (2 * d) := EuclideanSpace.single k₁ (1 : ℝ)
  change LinearIndependent ℝ (![e₀, e₁] : Fin 2 → Model (2 * d))
  rw [linearIndependent_iff'']
  intro s c hnot hsum i
  have huniv : ∑ j : Fin 2, c j • (![e₀, e₁] j) = 0 := by
    rw [← hsum]
    exact (Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => by simp [hnot j hj])).symm
  rw [Fin.sum_univ_two] at huniv
  have h0 : (c 0 • e₀ + c 1 • e₁) k₀ = (0 : Model (2 * d)) k₀ :=
    congr_arg (fun w : Model (2 * d) => w k₀) huniv
  have h1 : (c 0 • e₀ + c 1 • e₁) k₁ = (0 : Model (2 * d)) k₁ :=
    congr_arg (fun w : Model (2 * d) => w k₁) huniv
  have hk01 : k₀ ≠ k₁ := by
    intro heq
    exact Nat.zero_ne_one (congr_arg Fin.val heq)
  have hc0 : c 0 = 0 := by
    simpa [e₀, e₁, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.single_apply,
      hk01] using h0
  have hc1 : c 1 = 0 := by
    simpa [e₀, e₁, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, PiLp.single_apply,
      hk01.symm] using h1
  fin_cases i
  · exact hc0
  · exact hc1

private lemma not_pos_and_neg_sectionalSign {d : ℕ} (hd : 0 < d)
    {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (Model (2 * d)) M] [IsManifold (𝓡 (2 * d)) ∞ M]
    (g : SmoothMetric (2 * d) M) :
    ¬ (SectionalSign g (fun s => 0 < s) ∧ SectionalSign g (fun s => s < 0)) := by
  rintro ⟨hpos, hneg⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let x : Model (2 * d) := chartAt (Model (2 * d)) p p
  have hx : x ∈ (chartAt (Model (2 * d)) p).target := mem_chart_target (Model (2 * d)) p
  let e₀ : Model (2 * d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e₁ : Model (2 * d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have hlin := linearIndependent_coord_pair hd
  have hp_gt : 0 < sectionalNumerator (chartMetric g p) x e₀ e₁ := hpos p x hx e₀ e₁ hlin
  have hp_lt : sectionalNumerator (chartMetric g p) x e₀ e₁ < 0 := hneg p x hx e₀ e₁ hlin
  linarith

private lemma sectionalNumerator_eq_zero_of_eventually_const {n : ℕ}
    {G : Model n → Matrix (Fin n) (Fin n) ℝ} {x : Model n}
    {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ᶠ y in nhds x, G y = C) (u v : Model n) :
    sectionalNumerator G x u v = 0 := by
  have hcd : ∀ i j b : Fin n,
      (fun y => coordinateDerivative i (fun z => G z j b) y) =ᶠ[nhds x] fun _ => 0 := by
    intro i j b
    have hijb : (fun z => G z j b) =ᶠ[nhds x] fun _ => C j b :=
      hC.mono fun _ hz => congr_fun (congr_fun hz j) b
    exact (hijb.fderiv (𝕜 := ℝ)).mono fun y hy => by
      simp [coordinateDerivative, hy, fderiv_const_apply]
  have hchr : ∀ a i j : Fin n,
      (fun y => christoffel G y a i j) =ᶠ[nhds x] fun _ => 0 := by
    intro a i j
    have hall : ∀ᶠ y in nhds x, ∀ b : Fin n,
        coordinateDerivative i (fun z => G z j b) y = 0 ∧
        coordinateDerivative j (fun z => G z i b) y = 0 ∧
        coordinateDerivative b (fun z => G z i j) y = 0 :=
      Filter.eventually_all.mpr fun b =>
        (hcd i j b).and ((hcd j i b).and (hcd b i j))
    exact hall.mono fun y hy => by
      unfold christoffel
      simp [(hy _).1, (hy _).2.1, (hy _).2.2]
  have hcurv : ∀ a i j k : Fin n, curvature G x a i j k = 0 := by
    intro a i j k
    have hcd1 : coordinateDerivative i (fun y => christoffel G y a j k) x = 0 := by
      simp [coordinateDerivative, (hchr a j k).fderiv_eq, fderiv_const_apply]
    have hcd2 : coordinateDerivative j (fun y => christoffel G y a i k) x = 0 := by
      simp [coordinateDerivative, (hchr a i k).fderiv_eq, fderiv_const_apply]
    have hchr0 : ∀ p q r : Fin n, christoffel G x p q r = 0 :=
      fun p q r => (hchr p q r).self_of_nhds
    unfold curvature
    simp [hcd1, hcd2, hchr0]
  unfold sectionalNumerator
  simp [hcurv]

private lemma not_strict_sectionalSign_of_eventually_const {d : ℕ} (hd : 0 < d)
    {M : Type} [TopologicalSpace M] [ChartedSpace (Model (2 * d)) M]
    [IsManifold (𝓡 (2 * d)) ∞ M] {g : SmoothMetric (2 * d) M}
    {p : M} {x : Model (2 * d)} (hx : x ∈ (chartAt (Model (2 * d)) p).target)
    {C : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ}
    (hC : ∀ᶠ y in nhds x, chartMetric g p y = C)
    {sgn : ℝ → Prop} (hsgn0 : ¬ sgn 0) :
    ¬ SectionalSign g sgn := by
  intro hsgn
  let e₀ : Model (2 * d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e₁ : Model (2 * d) := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
  have hval := hsgn p x hx e₀ e₁ (linearIndependent_coord_pair hd)
  rw [sectionalNumerator_eq_zero_of_eventually_const hC e₀ e₁] at hval
  exact hsgn0 hval

def H1 : Prop :=
  ∀ (d : ℕ), d = 1 ∨ d = 2 →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model (2 * d)) M]
      [IsManifold (𝓡 (2 * d)) ∞ M] (g : SmoothMetric (2 * d) M),
      ¬ (SectionalSign g (fun s => 0 < s) ∧ SectionalSign g (fun s => s < 0)) →
      (∀ (p : M), ∀ x ∈ (chartAt (Model (2 * d)) p).target,
        ∀ C : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ,
          ¬ (∀ᶠ y in nhds x, chartMetric g p y = C)) →
      (SectionalSign g (fun s => 0 < s) → 0 < eulerCharacteristic (2 * d) M) ∧
        (SectionalSign g (fun s => s < 0) → 0 < (-1 : ℤ) ^ d * eulerCharacteristic (2 * d) M)

def H2 : Prop :=
  ∀ (d : ℕ), 3 ≤ d →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Model (2 * d)) M]
      [IsManifold (𝓡 (2 * d)) ∞ M] (g : SmoothMetric (2 * d) M),
      ¬ (SectionalSign g (fun s => 0 < s) ∧ SectionalSign g (fun s => s < 0)) →
      (∀ (p : M), ∀ x ∈ (chartAt (Model (2 * d)) p).target,
        ∀ C : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ,
          ¬ (∀ᶠ y in nhds x, chartMetric g p y = C)) →
      (SectionalSign g (fun s => 0 < s) → 0 < eulerCharacteristic (2 * d) M) ∧
        (SectionalSign g (fun s => s < 0) → 0 < (-1 : ℤ) ^ d * eulerCharacteristic (2 * d) M)

theorem main : H1 → H2 → type_of% @OMA.S_wp_hopf_conjecture.main := by
  intro h1 h2 d M _ _ _ _ _ _ _ hd g
  by_cases hflat : ∃ (p : M), ∃ x ∈ (chartAt (Model (2 * d)) p).target,
      ∃ C : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ, ∀ᶠ y in nhds x, chartMetric g p y = C
  · rcases hflat with ⟨p, x, hx, C, hC⟩
    exact ⟨fun hpos => False.elim
        (not_strict_sectionalSign_of_eventually_const (sgn := fun s => 0 < s)
          hd hx hC (lt_irrefl 0) hpos),
      fun hneg => False.elim
        (not_strict_sectionalSign_of_eventually_const (sgn := fun s => s < 0)
          hd hx hC (lt_irrefl 0) hneg)⟩
  · have hno_flat : ∀ (p : M), ∀ x ∈ (chartAt (Model (2 * d)) p).target,
        ∀ C : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ,
          ¬ (∀ᶠ y in nhds x, chartMetric g p y = C) :=
      fun p x hx C hC => hflat ⟨p, x, hx, C, hC⟩
    have hexcl := not_pos_and_neg_sectionalSign hd g
    by_cases hd12 : d = 1 ∨ d = 2
    · exact h1 d hd12 M g hexcl hno_flat
    · have hd3 : 3 ≤ d := by omega
      exact h2 d hd3 M g hexcl hno_flat

end OMA.R_wp_hopf_conjecture_R1

import Mathlib

/-!
# Associative convolution on p-adic distribution

Source: https://mathoverflow.net/questions/207503
Credit: @pankajarm

What is stated:
We refute the general associativity of the Vladimirov convolution on the space `D'(ℚ_[p])` of
all p-adic distributions (linear functionals on the space `D(ℚ_[p])` of locally constant
compactly supported functions). Specifically, it is NOT true that whenever the convolutions
`f * g`, `(f * g) * h`, `g * h`, and `f * (g * h)` all exist, we must have `(f * g) * h = f * (g * h)`.

Reading choices:
- Test functions `TestSpace p` are real-valued locally constant functions on `ℚ_[p]` with compact
  support (`IsLocallyConstant φ ∧ HasCompactSupport φ`), and distributions are `ℝ`-linear
  functionals `TestSpace p →ₗ[ℝ] ℝ`.
- Following Vladimirov's definition quoted in the question, `innerTest k φ x` is the test function
  `y ↦ 1_{B(0, p^k)}(y) · φ(x + y)` and `outerTest g k φ` is `x ↦ g (innerTest k φ x)`, which
  again lies in `TestSpace p`. Note that by the ultrametric inequality on `ℚ_[p]`, for `k` large
  enough that `supp(φ) ⊆ B(0, p^k)`, the cutoffs `1_{B(0, p^k)}(y)`, `1_{B(0, p^k)}(x)`, and
  `1_{B(0, p^k)}(x) · 1_{B(0, p^k)}(y)` all agree identically on the support of `(x, y) ↦ φ(x + y)`.
- `IsConv f g h` states that `f (outerTest g k φ) → h φ` as `k → ∞` for every `φ : TestSpace p`.

Asks left out:
- The follow-up question asking whether some other associative convolution can be defined on
  distributions (e.g., by restricting to compactly supported distributions as noted in the answer)
  is not formalized; we settle the primary yes/no question of whether Vladimirov's convolution is
  associative on `D'(ℚ_[p])`.

How it is settled:
Disproved on `ℚ_[3]` with Haar measure `μ` normalized by `μ(B(0, 1)) = 1`. Using the orthogonal
convolution idempotents `d_n = e_n - e_{n+1}` where `e_n = 3^(-n) · 1_{B(0, 3^n)}`, define
`f = 1`, `g = 5 ∑_{n ≥ 0} 2^(-n) d_n`, and `h = ∑_{n ≥ 0} 2^n d_n`. Then `f * g = 0` (so
`(f * g) * h = 0`), whereas `g * h = 5 · 1_{B(0, 1)}` so `f * (g * h) = 5 f ≠ 0`.
-/

namespace OMA.S_mo_207503

/-- The space `D(ℚ_[p])` of locally constant compactly supported real-valued functions on `ℚ_[p]`. -/
def TestSpace (p : ℕ) [Fact p.Prime] : Submodule ℝ (ℚ_[p] → ℝ) where
  carrier := {φ | IsLocallyConstant φ ∧ HasCompactSupport φ}
  add_mem' hφ hψ := ⟨hφ.1.add hψ.1, hφ.2.add hψ.2⟩
  zero_mem' := ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  smul_mem' c {_} hφ := ⟨hφ.1.comp (c * ·), hφ.2.smul_left⟩

/-- For a test function `φ`, radius parameter `k`, and point `x`, the truncated shifted test
function `y ↦ 1_{B(0, p^k)}(y) · φ(x + y)`. -/
noncomputable def innerTest {p : ℕ} [Fact p.Prime] (k : ℕ) (φ : TestSpace p) (x : ℚ_[p]) :
    TestSpace p :=
  ⟨(Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k)).indicator (fun y => φ.1 (x + y)), by
    have hpos : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) k
    have hclopen : IsClopen (Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k)) :=
      IsUltrametricDist.isClopen_closedBall 0 hpos.ne'
    have hshift : IsLocallyConstant (fun y : ℚ_[p] => φ.1 (x + y)) :=
      φ.2.1.comp_continuous (continuous_const.add continuous_id)
    have hloc : IsLocallyConstant
        ((Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k)).indicator (fun y => φ.1 (x + y))) := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro y
      by_cases hy : y ∈ Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k)
      · have hev : ∀ᶠ z in nhds y, φ.1 (x + z) = φ.1 (x + y) :=
          (IsLocallyConstant.iff_eventually_eq _).mp hshift y
        filter_upwards [hclopen.isOpen.mem_nhds hy, hev] with z hz hfz
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem hy, hfz]
      · filter_upwards [hclopen.isClosed.isOpen_compl.mem_nhds hy] with z hz
        rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hy]
    have hcomp : HasCompactSupport
        ((Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k)).indicator (fun y => φ.1 (x + y))) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 _)
        Set.support_indicator_subset
    exact ⟨hloc, hcomp⟩⟩

/-- For a distribution `g : D(ℚ_[p]) →ₗ[ℝ] ℝ`, radius parameter `k`, and test function `φ`,
the function `x ↦ ⟨g(y), 1_{B(0, p^k)}(y) · φ(x + y)⟩`, which again lies in `D(ℚ_[p])`. -/
noncomputable def outerTest {p : ℕ} [Fact p.Prime] (g : TestSpace p →ₗ[ℝ] ℝ) (k : ℕ)
    (φ : TestSpace p) : TestSpace p :=
  ⟨fun x => g (innerTest k φ x), by
    have huc : ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℚ_[p], dist u v < δ → φ.1 u = φ.1 v := by
      have hopen : ∀ u : ℚ_[p], ∃ r : ℝ, 0 < r ∧ ∀ v, dist v u < r → φ.1 v = φ.1 u := by
        intro u
        have hev : ∀ᶠ v in nhds u, φ.1 v = φ.1 u :=
          (IsLocallyConstant.iff_eventually_eq _).mp φ.2.1 u
        rw [Metric.eventually_nhds_iff] at hev
        exact hev
      choose r hrpos hr using hopen
      have hcov : tsupport φ.1 ⊆ ⋃ u ∈ tsupport φ.1, Metric.ball u (r u / 2) := fun u hu =>
        Set.mem_biUnion hu (Metric.mem_ball_self (half_pos (hrpos u)))
      obtain ⟨s, _, hsfin, hscov⟩ := φ.2.2.elim_finite_subcover_image
        (fun u _ => Metric.isOpen_ball) hcov
      let sf : Finset ℚ_[p] := hsfin.toFinset
      let δ : ℝ := if hne : sf.Nonempty then sf.inf' hne (fun u => r u / 2) else 1
      have hδpos : 0 < δ := by
        by_cases hne : sf.Nonempty
        · simp only [δ, dif_pos hne, Finset.lt_inf'_iff]
          intro u _
          exact half_pos (hrpos u)
        · simp [δ, dif_neg hne]
      refine ⟨δ, hδpos, fun u v huv => ?_⟩
      by_cases hu : u ∈ tsupport φ.1
      · obtain ⟨w, hw, huw⟩ := Set.mem_iUnion₂.mp (hscov hu)
        rw [Metric.mem_ball] at huw
        have hwf : w ∈ sf := hsfin.mem_toFinset.mpr hw
        have hδw : δ ≤ r w / 2 := by
          have hne : sf.Nonempty := ⟨w, hwf⟩
          simp only [δ, dif_pos hne]
          exact Finset.inf'_le (fun a => r a / 2) hwf
        have h1 : dist u w < r w := lt_trans huw (half_lt_self (hrpos w))
        have h2 : dist v w < r w :=
          lt_of_le_of_lt (dist_triangle v u w) (by
            rw [dist_comm v u]
            linarith [hrpos w])
        rw [hr w u h1, hr w v h2]
      · by_cases hv : v ∈ tsupport φ.1
        · obtain ⟨w, hw, hvw⟩ := Set.mem_iUnion₂.mp (hscov hv)
          rw [Metric.mem_ball] at hvw
          have hwf : w ∈ sf := hsfin.mem_toFinset.mpr hw
          have hδw : δ ≤ r w / 2 := by
            have hne : sf.Nonempty := ⟨w, hwf⟩
            simp only [δ, dif_pos hne]
            exact Finset.inf'_le (fun a => r a / 2) hwf
          have h1 : dist v w < r w := lt_trans hvw (half_lt_self (hrpos w))
          have h2 : dist u w < r w :=
            lt_of_le_of_lt (dist_triangle u v w) (by linarith [hrpos w])
          rw [hr w u h2, hr w v h1]
        · rw [image_eq_zero_of_notMem_tsupport hu, image_eq_zero_of_notMem_tsupport hv]
    have hloc : IsLocallyConstant (fun x => g (innerTest k φ x)) := by
      rcases huc with ⟨δ, hδpos, hδ⟩
      rw [IsLocallyConstant.iff_eventually_eq]
      intro x
      rw [Metric.eventually_nhds_iff]
      refine ⟨δ, hδpos, fun z hz => ?_⟩
      congr 1
      apply Subtype.ext
      funext y
      by_cases hy : y ∈ Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k)
      · simp only [innerTest, Set.indicator_of_mem hy]
        apply hδ
        simpa [dist_eq_norm] using hz
      · simp [innerTest, Set.indicator_of_notMem hy]
    have hcomp : HasCompactSupport (fun x => g (innerTest k φ x)) := by
      obtain ⟨R, hR⟩ := φ.2.2.isBounded.subset_closedBall (0 : ℚ_[p])
      let M : ℝ := max R ((p : ℝ) ^ k)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℚ_[p]) M) ?_
      intro x hx
      by_contra hxM
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hxM
      have hzero : innerTest k φ x = 0 := by
        apply Subtype.ext
        funext y
        by_cases hy : y ∈ Metric.closedBall (0 : ℚ_[p]) ((p : ℝ) ^ k)
        · simp only [innerTest, Set.indicator_of_mem hy, Submodule.coe_zero, Pi.zero_apply]
          have hyn : ‖y‖ ≤ (p : ℝ) ^ k := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
          have hxy : ‖x + y‖ = ‖x‖ := by
            have hlt : ‖y‖ < ‖x‖ := lt_of_le_of_lt hyn (lt_of_le_of_lt (le_max_right R _) hxM)
            exact (IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne').trans
              (max_eq_left hlt.le)
          have hnot : x + y ∉ tsupport φ.1 := fun hmem => by
            have hle : ‖x + y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
            rw [hxy] at hle
            exact not_lt_of_ge hle (lt_of_le_of_lt (le_max_left R _) hxM)
          exact image_eq_zero_of_notMem_tsupport hnot
        · simp [innerTest, Set.indicator_of_notMem hy]
      exact hx (by simp [hzero])
    exact ⟨hloc, hcomp⟩⟩

/-- `IsConv f g h` holds when the Vladimirov convolution `f * g` of distributions `f, g` exists
and equals `h`, i.e., `⟨f(x), ⟨g(y), 1_{B(0, p^k)}(y) · φ(x + y)⟩⟩ → ⟨h, φ⟩` as `k → ∞` for
every test function `φ ∈ D(ℚ_[p])`. -/
def IsConv {p : ℕ} [Fact p.Prime] (f g h : TestSpace p →ₗ[ℝ] ℝ) : Prop :=
  ∀ φ : TestSpace p,
    Filter.Tendsto (fun k : ℕ => f (outerTest g k φ)) Filter.atTop (nhds (h φ))

theorem main :
    ¬ (∀ (p : ℕ) [Fact p.Prime]
        (f g h fg gh fgh₁ fgh₂ : TestSpace p →ₗ[ℝ] ℝ),
        IsConv f g fg → IsConv fg h fgh₁ →
        IsConv g h gh → IsConv f gh fgh₂ →
        fgh₁ = fgh₂) := by
  sorry

end OMA.S_mo_207503

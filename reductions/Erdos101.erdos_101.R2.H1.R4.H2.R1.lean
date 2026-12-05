import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4

/-!
# Three-partite minimum-degree core peeling and log-additive potential quantization

We reduce `OMA.R_Erdos101_erdos_101_R2_H1_R4.H2` (multiplicative three-gauge
barycentric weight quantization in `ℝˣ`) to log-additive real-valued potential
quantization on a minimum-degree three-partite core.

Unconditionally, we prove:
1. For pairwise disjoint parts `V0, V1, V2`, every collinear triple `(a, b, c)`
   with `a ∈ V0`, `b ∈ V1`, `c ∈ V2`, and `c = (1 - t) • a + t • b` satisfies
   `t ≠ 0` and `1 - t ≠ 0`.
2. Any additive real potentials `α, β, γ : V → ℝ` and finite additive alphabet
   `A : Finset ℝ` of size at most `m` satisfying
   `Real.log |1 - t| + α a - γ c ∈ A` and `Real.log |t| + β b - γ c ∈ A`
   exponentiate to multiplicative gauges `φ, ψ, χ : V → ℝˣ` and a signed
   multiplicative alphabet `G : Finset ℝˣ` of size at most `2 * m` witnessing
   `(1 - t) * (φ a / χ c) ∈ G` and `t * (ψ b / χ c) ∈ G`.

The reduction splits `OMA.R_Erdos101_erdos_101_R2_H1_R4.H2` into:
- `H1`: Minimum-degree core peeling of a dense three-partite triple family `T`
  down to a dense core `T' ⊆ T` (`|T'| ≥ (ρ / 2) |V|^2`) in which every vertex
  participating in any of the three coordinates has `T'`-degree at least
  `(ρ / 6) |V|`.
- `H2`: Log-additive potential quantization on such a minimum-degree three-partite
  core into a finite additive real alphabet of uniformly bounded size.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Minimum-degree three-partite core peeling: from any dense line-injective
three-partite family `T ⊆ V0 × V1 × V2` of collinear triples on four-point lines
of a five-free set `V`, extract a dense subfamily `T' ⊆ T` in which every vertex
occurring in the first, second, or third coordinate has linear `T'`-degree. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ ρ' δ : ℝ, 0 < ρ' ∧ 0 < δ ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ V0 V1 V2 : Finset ℝ²,
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V1 V2 →
      ∀ T : Finset (V × V × V), ρ * (V.card : ℝ) ^ 2 ≤ T.card →
        (T : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T, (e.1 : ℝ²) ∈ V0 ∧ (e.2.1 : ℝ²) ∈ V1 ∧ (e.2.2 : ℝ²) ∈ V2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        ∃ T' ⊆ T, ρ' * (V.card : ℝ) ^ 2 ≤ (T'.card : ℝ) ∧
          (∀ e ∈ T',
            δ * (V.card : ℝ) ≤ ((T'.filter (fun f => f.1 = e.1)).card : ℝ) ∧
            δ * (V.card : ℝ) ≤ ((T'.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
            δ * (V.card : ℝ) ≤ ((T'.filter (fun f => f.2.2 = e.2.2)).card : ℝ))

/-- Log-additive barycentric potential quantization on a minimum-degree three-partite
core: every dense minimum-degree line-injective three-partite family `T'` of
collinear triples on four-point lines of a five-free set admits a dense subfamily
`U ⊆ T'`, real vertex potentials `α, β, γ : V → ℝ`, and a finite additive alphabet
`A : Finset ℝ` of uniformly bounded cardinality capturing both
`Real.log |1 - t| + α e.1 - γ e.2.2` and `Real.log |t| + β e.2.1 - γ e.2.2`. -/
def H2 : Prop :=
  ∀ ρ' δ : ℝ, 0 < ρ' → 0 < δ → ∃ m : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ V0 V1 V2 : Finset ℝ²,
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V1 V2 →
      ∀ T' : Finset (V × V × V), ρ' * (V.card : ℝ) ^ 2 ≤ (T'.card : ℝ) →
        (T' : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T', (e.1 : ℝ²) ∈ V0 ∧ (e.2.1 : ℝ²) ∈ V1 ∧ (e.2.2 : ℝ²) ∈ V2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
        (∀ e ∈ T',
          δ * (V.card : ℝ) ≤ ((T'.filter (fun f => f.1 = e.1)).card : ℝ) ∧
          δ * (V.card : ℝ) ≤ ((T'.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
          δ * (V.card : ℝ) ≤ ((T'.filter (fun f => f.2.2 = e.2.2)).card : ℝ)) →
        ∃ U ⊆ T', η * (V.card : ℝ) ^ 2 ≤ (U.card : ℝ) ∧
          ∃ α β γ : V → ℝ, ∃ A : Finset ℝ, A.card ≤ m ∧
            ∀ e ∈ U, ∀ t : ℝ, (e.2.2 : ℝ²) = (1 - t) • (e.1 : ℝ²) + t • (e.2.1 : ℝ²) →
              Real.log |1 - t| + α e.1 - γ e.2.2 ∈ A ∧
              Real.log |t| + β e.2.1 - γ e.2.2 ∈ A

/-- For pairwise disjoint parts `V0, V1, V2`, the barycentric weight `t` of any
triple `(a, b, c) ∈ V0 × V1 × V2` satisfies `t ≠ 0` and `1 - t ≠ 0`. -/
theorem barycentric_param_ne_zero_one {V0 V1 V2 : Finset ℝ²}
    (d02 : Disjoint V0 V2) (d12 : Disjoint V1 V2)
    {a b c : ℝ²} (ha : a ∈ V0) (hb : b ∈ V1) (hc : c ∈ V2)
    {t : ℝ} (ht : c = (1 - t) • a + t • b) :
    t ≠ 0 ∧ 1 - t ≠ 0 := by
  constructor
  · intro ht0
    have hca : c = a := by simpa [ht0] using ht
    exact Finset.disjoint_left.mp d02 ha (hca ▸ hc)
  · intro ht1
    have ht' : t = 1 := by linarith
    have hcb : c = b := by simpa [ht'] using ht
    exact Finset.disjoint_left.mp d12 hb (hcb ▸ hc)

/-- Exponentiating a real additive witness `Real.log |x| + p - q ∈ A` places
`x * (exp p / exp q)` inside the signed exponential alphabet of `A`. -/
theorem signed_exp_mem_of_log_mem {A : Finset ℝ} {x p q : ℝ} (hx : x ≠ 0)
    (hlog : Real.log |x| + p - q ∈ A) :
    let posImg : Finset ℝˣ := A.image (fun r => Units.mk0 (Real.exp r) (Real.exp_ne_zero r))
    let negImg : Finset ℝˣ := A.image (fun r => Units.mk0 (-Real.exp r) (neg_ne_zero.mpr (Real.exp_ne_zero r)))
    ∃ u ∈ posImg ∪ negImg, (u : ℝ) = x * (Real.exp p / Real.exp q) := by
  intro posImg negImg
  have habs_pos : 0 < |x| := abs_pos.mpr hx
  have hexp : Real.exp (Real.log |x| + p - q) = |x| * (Real.exp p / Real.exp q) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log habs_pos,
      div_eq_mul_inv, mul_assoc]
  rcases le_or_gt 0 x with hnonneg | hneg
  · have hxa : |x| = x := abs_of_nonneg hnonneg
    refine ⟨Units.mk0 (Real.exp (Real.log |x| + p - q)) (Real.exp_ne_zero _),
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hlog), ?_⟩
    change Real.exp (Real.log |x| + p - q) = x * (Real.exp p / Real.exp q)
    rw [hexp, hxa]
  · have hxa : |x| = -x := abs_of_neg hneg
    refine ⟨Units.mk0 (-Real.exp (Real.log |x| + p - q)) (neg_ne_zero.mpr (Real.exp_ne_zero _)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hlog), ?_⟩
    change -Real.exp (Real.log |x| + p - q) = x * (Real.exp p / Real.exp q)
    rw [hexp, hxa]
    ring

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R4.H2 := by
  intro h1 h2 ρ hρ
  obtain ⟨ρ', δ, hρ', hδ, N1, hpeel⟩ := h1 ρ hρ
  obtain ⟨m, η, hη, N2, hquant⟩ := h2 ρ' δ hρ' hδ
  refine ⟨2 * m, η, hη, max N1 N2, ?_⟩
  intro V hN hVnc V0 V1 V2 hV0 hV1 hV2 d01 d02 d12 T hTcard hTinj hTprop
  obtain ⟨T', hT'sub, hT'card, hT'deg⟩ :=
    hpeel V ((le_max_left _ _).trans hN) hVnc V0 V1 V2 hV0 hV1 hV2 d01 d02 d12 T hTcard hTinj hTprop
  have hT'inj : (T' : Set (V × V × V)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :=
    hTinj.mono (Finset.coe_subset.mpr hT'sub)
  have hT'prop : ∀ e ∈ T', (e.1 : ℝ²) ∈ V0 ∧ (e.2.1 : ℝ²) ∈ V1 ∧ (e.2.2 : ℝ²) ∈ V2 ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] :=
    fun e he => hTprop e (hT'sub he)
  obtain ⟨U, hUT', hUcard, α, β, γ, A, hAcard, hAlog⟩ :=
    hquant V ((le_max_right _ _).trans hN) hVnc V0 V1 V2 hV0 hV1 hV2 d01 d02 d12 T'
      hT'card hT'inj hT'prop hT'deg
  let φ : V → ℝˣ := fun v => Units.mk0 (Real.exp (α v)) (Real.exp_ne_zero _)
  let ψ : V → ℝˣ := fun v => Units.mk0 (Real.exp (β v)) (Real.exp_ne_zero _)
  let χ : V → ℝˣ := fun v => Units.mk0 (Real.exp (γ v)) (Real.exp_ne_zero _)
  let posImg : Finset ℝˣ := A.image (fun r => Units.mk0 (Real.exp r) (Real.exp_ne_zero r))
  let negImg : Finset ℝˣ :=
    A.image (fun r => Units.mk0 (-Real.exp r) (neg_ne_zero.mpr (Real.exp_ne_zero r)))
  let G : Finset ℝˣ := posImg ∪ negImg
  have hGcard : G.card ≤ 2 * m := by
    calc
      G.card ≤ posImg.card + negImg.card := Finset.card_union_le posImg negImg
      _ ≤ A.card + A.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ 2 * m := by omega
  refine ⟨U, hUT'.trans hT'sub, hUcard, φ, ψ, χ, G, hGcard, ?_⟩
  intro e heU t ht
  have heT : e ∈ T := hT'sub (hUT' heU)
  obtain ⟨ha0, hb1, hc2, _, _⟩ := hTprop e heT
  obtain ⟨ht0, ht1⟩ := barycentric_param_ne_zero_one d02 d12 ha0 hb1 hc2 ht
  obtain ⟨hlog1, hlog2⟩ := hAlog e heU t ht
  obtain ⟨u1, hu1G, hu1eq⟩ := signed_exp_mem_of_log_mem ht1 hlog1
  obtain ⟨u2, hu2G, hu2eq⟩ := signed_exp_mem_of_log_mem ht0 hlog2
  refine ⟨u1, hu1G, u2, hu2G, ?_, ?_⟩
  · simpa [φ, χ] using hu1eq
  · simpa [ψ, χ] using hu2eq

end OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R1

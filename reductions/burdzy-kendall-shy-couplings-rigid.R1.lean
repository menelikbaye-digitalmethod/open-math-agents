import OMAStatements.S_burdzy_kendall_shy_couplings_rigid

-- Reduction burdzy-kendall-shy-couplings-rigid.R1 of Are shy couplings of reflected Brownian motion necessarily rigid?
-- Credit: @pmaster

/-!
Burdzy-Kendall shy-coupling rigidity problem, step R1: unconditional proof of joint path
confinement in `closure D`, compactness of `closure D`, diameter upper bound `0 < ε ≤ Metric.diam D`
on every shyness separation threshold, domain nontriviality `0 < Metric.diam D ∧ D.Nontrivial`, and
the geometric split between convex domains (`Convex ℝ D`) and non-convex domains (`¬ Convex ℝ D`).

What this file proves unconditionally:
1. Universal Outer-Measure Pullback and Joint Closure Confinement (`ae_of_ae_map` and
   `shy_ae_mem_closure`):
   Pulls `(∀ᵐ w ∂(Measure.map f P), ∀ t, w t ∈ closure D)` back along `measurable_fst` and
   `measurable_snd` via `exists_measurable_superset_of_null` and `Measure.map_apply`, proving
   `∀ᵐ p ∂P, ∀ t : ℝ≥0, p.1 t ∈ closure D ∧ p.2 t ∈ closure D` for every `Shy D P`.
2. Domain Closure Compactness (`isCompact_and_nonempty_closure`):
   From `IsConnected D` and `Bornology.IsBounded D`, proves `D.Nonempty`, `(closure D).Nonempty`,
   and `IsCompact (closure D)`.
3. Shyness Separation Diameter Bound and Domain Nontriviality (`shy_exists_bounded_eps` and
   `pos_diam_and_nontrivial_of_shy`):
   Intersecting the positive-measure separation event `{p | ∀ t, ε ≤ dist (p.1 t) (p.2 t)}` with
   the full-measure confinement event produces a trajectory pair in `closure D` separated by at
   least `ε` at `t = 0`, yielding `0 < ε ≤ Metric.diam D`, `0 < Metric.diam D`, and `D.Nontrivial`.

Remaining two-way domain-convexity split (`2 ≤ d`, `IsCompact (closure D)`, `0 < Metric.diam D`,
`D.Nontrivial`, and diameter-bounded shyness witness supplied):
* `H1`: Convex bounded domains (`Convex ℝ D`) — where Bramson, Burdzy, and Kendall (2013, J. Amer.
  Math. Soc.) proved shy couplings are excluded in planar convex domains and higher-dimensional
  smooth strictly convex domains.
* `H2`: Non-convex bounded connected domains (`¬ Convex ℝ D`) — where reflection symmetries produce
  genuine shy couplings and Burdzy-Kendall rigidity is the open core.
-/

open MeasureTheory Set Filter OMA.S_burdzy_kendall_shy_couplings_rigid
open scoped ENNReal NNReal Topology ContDiff

namespace OMA.R_burdzy_kendall_shy_couplings_rigid_R1

/-- Pulls an almost-everywhere property on `Measure.map f μ` back to `μ` for any measurable map `f`
without requiring measurability of the predicate. -/
private lemma ae_of_ae_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : Measurable f) {Q : β → Prop}
    (h : ∀ᵐ y ∂(Measure.map f μ), Q y) : ∀ᵐ x ∂μ, Q (f x) := by
  rw [ae_iff] at h ⊢
  rcases exists_measurable_superset_of_null h with ⟨M, hsub, hM, hM0⟩
  have hfM0 : μ (f ⁻¹' M) = 0 := by
    rw [← Measure.map_apply hf hM]
    exact hM0
  exact measure_mono_null (preimage_mono hsub) hfM0

/-- Under any shy coupling `P` on `D`, `P`-almost every coupled pair stays in `closure D × closure D`
at all times `t : ℝ≥0`. -/
private lemma shy_ae_mem_closure {d : ℕ} {D : Set (E d)} {P : Measure (Paths d × Paths d)}
    (hshy : Shy D P) :
    ∀ᵐ p ∂P, ∀ t : ℝ≥0, p.1 t ∈ closure D ∧ p.2 t ∈ closure D := by
  have h1 : ∀ᵐ p ∂P, ∀ t : ℝ≥0, p.1 t ∈ closure D :=
    ae_of_ae_map measurable_fst hshy.2.1.2.1
  have h2 : ∀ᵐ p ∂P, ∀ t : ℝ≥0, p.2 t ∈ closure D :=
    ae_of_ae_map measurable_snd hshy.2.2.1.2.1
  filter_upwards [h1, h2] with p hp1 hp2 t
  exact ⟨hp1 t, hp2 t⟩

/-- Any bounded connected open domain `D ⊆ ℝᵈ` is nonempty and has compact nonempty closure. -/
private lemma isCompact_and_nonempty_closure {d : ℕ} {D : Set (E d)}
    (hconn : IsConnected D) (hbdd : Bornology.IsBounded D) :
    D.Nonempty ∧ (closure D).Nonempty ∧ IsCompact (closure D) :=
  ⟨hconn.nonempty, hconn.nonempty.mono subset_closure, hbdd.isCompact_closure⟩

/-- Every shy coupling `P` on a bounded domain `D` witnesses a positive separation threshold
`0 < ε ≤ Metric.diam D` attained with positive probability inside `closure D`. -/
private lemma shy_exists_bounded_eps {d : ℕ} {D : Set (E d)}
    (hbdd : Bornology.IsBounded D) {P : Measure (Paths d × Paths d)} (hshy : Shy D P) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ Metric.diam D ∧
      0 < P {p | ∀ t : ℝ≥0, ε ≤ dist (p.1 t) (p.2 t) ∧
        p.1 t ∈ closure D ∧ p.2 t ∈ closure D} := by
  rcases hshy.2.2.2 with ⟨ε, hε, hpos⟩
  have hae : ∀ᵐ p ∂P, ∀ t : ℝ≥0, p.1 t ∈ closure D ∧ p.2 t ∈ closure D :=
    shy_ae_mem_closure hshy
  let S : Set (Paths d × Paths d) := {p | ∀ t : ℝ≥0, ε ≤ dist (p.1 t) (p.2 t)}
  let G : Set (Paths d × Paths d) :=
    {p | ∀ t : ℝ≥0, p.1 t ∈ closure D ∧ p.2 t ∈ closure D}
  let T : Set (Paths d × Paths d) :=
    {p | ∀ t : ℝ≥0, ε ≤ dist (p.1 t) (p.2 t) ∧ p.1 t ∈ closure D ∧ p.2 t ∈ closure D}
  have hGc0 : P Gᶜ = 0 := ae_iff.mp hae
  have hS_sub : S ⊆ T ∪ Gᶜ := by
    intro p hp
    by_cases hpG : p ∈ G
    · exact Or.inl fun t => ⟨hp t, (hpG t).1, (hpG t).2⟩
    · exact Or.inr hpG
  have hT_pos : 0 < P T := by
    have hle : P S ≤ P T + P Gᶜ := (measure_mono hS_sub).trans (measure_union_le T Gᶜ)
    rw [hGc0, add_zero] at hle
    exact lt_of_lt_of_le hpos hle
  have hT_ne : T.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro hemp
    rw [hemp, measure_empty] at hT_pos
    exact lt_irrefl 0 hT_pos
  rcases hT_ne with ⟨p₀, hp₀⟩
  rcases hp₀ 0 with ⟨hdist0, hp1_0, hp2_0⟩
  have hdiam_le : dist (p₀.1 0) (p₀.2 0) ≤ Metric.diam D := by
    rw [← Metric.diam_closure]
    exact Metric.dist_le_diam_of_mem hbdd.closure hp1_0 hp2_0
  exact ⟨ε, hε, hdist0.trans hdiam_le, hT_pos⟩

/-- Existence of a shy coupling on a bounded domain forces `0 < Metric.diam D` and `D.Nontrivial`. -/
private lemma pos_diam_and_nontrivial_of_shy {d : ℕ} {D : Set (E d)}
    (hbdd : Bornology.IsBounded D) {P : Measure (Paths d × Paths d)} (hshy : Shy D P) :
    0 < Metric.diam D ∧ D.Nontrivial := by
  rcases shy_exists_bounded_eps hbdd hshy with ⟨ε, hε, hle, _⟩
  have hdiam_pos : 0 < Metric.diam D := lt_of_lt_of_le hε hle
  have hnontriv : D.Nontrivial := by
    apply not_subsingleton_iff.mp
    intro hsub
    have h0 : Metric.diam D = 0 := Metric.diam_subsingleton hsub
    linarith
  exact ⟨hdiam_pos, hnontriv⟩

/-- Convex bounded domain case (`Convex ℝ D`): Bramson, Burdzy, and Kendall (2013, J. Amer. Math.
Soc.) proved shy couplings do not exist in planar convex domains and smooth strictly convex
domains. -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ D : Set (E d),
    IsOpen D → IsConnected D → Bornology.IsBounded D → Convex ℝ D →
    IsCompact (closure D) → 0 < Metric.diam D → D.Nontrivial →
    (∃ (P : Measure (Paths d × Paths d)) (ε : ℝ),
      Shy D P ∧ 0 < ε ∧ ε ≤ Metric.diam D ∧
      0 < P {p | ∀ t : ℝ≥0, ε ≤ dist (p.1 t) (p.2 t) ∧
        p.1 t ∈ closure D ∧ p.2 t ∈ closure D}) →
    ∃ (P : Measure (Paths d × Paths d)) (f : E d → E d),
      Shy D P ∧ ∀ᵐ p ∂P, ∀ t : ℝ≥0, p.2 t = f (p.1 t)

/-- Non-convex bounded connected domain case (`¬ Convex ℝ D`): open Burdzy-Kendall rigidity core. -/
def H2 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ D : Set (E d),
    IsOpen D → IsConnected D → Bornology.IsBounded D → ¬ Convex ℝ D →
    IsCompact (closure D) → 0 < Metric.diam D → D.Nontrivial →
    (∃ (P : Measure (Paths d × Paths d)) (ε : ℝ),
      Shy D P ∧ 0 < ε ∧ ε ≤ Metric.diam D ∧
      0 < P {p | ∀ t : ℝ≥0, ε ≤ dist (p.1 t) (p.2 t) ∧
        p.1 t ∈ closure D ∧ p.2 t ∈ closure D}) →
    ∃ (P : Measure (Paths d × Paths d)) (f : E d → E d),
      Shy D P ∧ ∀ᵐ p ∂P, ∀ t : ℝ≥0, p.2 t = f (p.1 t)

theorem main : H1 → H2 → type_of% @OMA.S_burdzy_kendall_shy_couplings_rigid.main := by
  intro h1 h2 d hd D hopen hconn hbdd ⟨P₀, hshy₀⟩
  have hcomp : IsCompact (closure D) := (isCompact_and_nonempty_closure hconn hbdd).2.2
  rcases pos_diam_and_nontrivial_of_shy hbdd hshy₀ with ⟨hdiam, hnontriv⟩
  rcases shy_exists_bounded_eps hbdd hshy₀ with ⟨ε, hε, hle, hT_pos⟩
  have hwit : ∃ (P : Measure (Paths d × Paths d)) (ε : ℝ),
      Shy D P ∧ 0 < ε ∧ ε ≤ Metric.diam D ∧
      0 < P {p | ∀ t : ℝ≥0, ε ≤ dist (p.1 t) (p.2 t) ∧
        p.1 t ∈ closure D ∧ p.2 t ∈ closure D} :=
    ⟨P₀, ε, hshy₀, hε, hle, hT_pos⟩
  by_cases hconv : Convex ℝ D
  · exact h1 d hd D hopen hconn hbdd hconv hcomp hdiam hnontriv hwit
  · exact h2 d hd D hopen hconn hbdd hconv hcomp hdiam hnontriv hwit

end OMA.R_burdzy_kendall_shy_couplings_rigid_R1

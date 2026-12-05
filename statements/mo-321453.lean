import Mathlib

/-!
# Fiber-bundle : continuity of transition maps and inverse in general

Source: https://mathoverflow.net/questions/321453
Credit: @joaonevess

The question. Let `(E, π, B)` be a locally trivial fibration with fiber a topological space `F`,
and let `Φ_i`, `Φ_j` be two trivializations over `U_i` and `U_j`. The transition map is the
homeomorphism `Φ_ji : (U_i ∩ U_j) × F → (U_i ∩ U_j) × F, (x, y) ↦ (x, φ_ji,x (y))`, with
`φ_ji,x ∈ Homeo(F)`, where `Homeo(F) ⊂ F^F` carries the trace of the compact-open topology
of `F^F`. Since `Homeo(F)` need not be a topological group, the asker asks:
  So can we or can't we say that the map `x ↦ (φ_ji,x)^(-1)` is continuous in general?
and adds: a similar reasoning can be made for composition: `x ∈ U_i ∩ U_j ∩ U_k ↦
φ_ki,x = φ_kj,x ∘ φ_ji,x` is continuous although the composition in `Homeo(F)` is continuous
only under conditions such as `F` locally compact. Is there something wrong hidden in what I say?

What is stated. `main` is the conjunction of the two continuity claims, for all topological
spaces `B`, `F`, `E` and every locally trivial `π : E → B` (every point of `B` lies in the base
set of some trivialization):
1. for any two trivializations `Φ_i`, `Φ_j`, the map `x ↦ (φ_ji,x)^(-1)` on `U_i ∩ U_j` is
   continuous;
2. for any three trivializations, the map `x ↦ φ_kj,x ∘ φ_ji,x` on `U_i ∩ U_j ∩ U_k` is
   continuous.
The answer is yes (nothing is wrong with the asker's argument): the exponential law in the
direction used in the question (a continuous map `U × F → F` curries to a continuous map
`U → C(F, F)` for the compact-open topology) holds for all topological spaces, with no local
compactness; it is Mathlib's `ContinuousMap.continuous_of_continuous_uncurry`. The thread's
only answer (score 0) discusses the follow-up about subgroups and does not dispute this.

How the notions are read.
* A trivialization `Φ_i` over `U_i` is a Mathlib `Bundle.Trivialization F π` with base set
  `U_i` (an open set; `Φ_i` is a homeomorphism from `π⁻¹ U_i` onto `U_i × F` over `U_i`).
* `φ_ji,x` is `transition Φ_i Φ_j x`, Mathlib's `coordChangeHomeomorph`: the homeomorphism
  `y ↦ pr_2 (Φ_j (Φ_i^(-1) (x, y)))` of `F`, so `Φ_ji (x, y) = (x, φ_ji,x (y))`.
* `Homeo(F)` with the trace of the compact-open topology of `F^F`: `toCO` is the inclusion
  `Homeo(F) → C(F, F)` (continuous self-maps of `F` with the compact-open topology). A map into
  a subspace is continuous exactly when its composite with the inclusion is, so each claim says
  that `toCO` of the map is continuous. `U_i ∩ U_j` carries the subspace topology of `B`.
* `φ_kj,x ∘ φ_ji,x` is `(φ_ji,x).trans φ_kj,x`.

Left out: the closing alternative, Or does that mean that the subset of `Homeo(F)` image of the
exponential (i.e. obtained through a continuous map like `Φ_ji`) is in fact a topological group?
It is not a precise claim (the subset is not specified, and the image of one map is not a
group). Under the natural reading, all transition functions of all bundles, it says that
`Homeo(F)` is a topological group, since the trivial bundle has every `f ∈ Homeo(F)` as a
transition function (the thread's answer); the asker states that this fails in general.

Data check: none needed (no numeric data); the statement compiles in a scratch file.
-/

namespace OMA.S_mo_321453

open Bundle

universe u v w

/-- The transition function `φ_ji,x : F ≃ₜ F` from the trivialization `ei = Φ_i` to
`ej = Φ_j` at a point `x ∈ U_i ∩ U_j`: `y ↦ pr_2 (Φ_j (Φ_i^(-1) (x, y)))`. -/
noncomputable def transition {B : Type u} {F : Type v} {E : Type w} [TopologicalSpace B]
    [TopologicalSpace F] [TopologicalSpace E] {proj : E → B} (ei ej : Trivialization F proj)
    {x : B} (hi : x ∈ ei.baseSet) (hj : x ∈ ej.baseSet) : F ≃ₜ F :=
  ei.coordChangeHomeomorph ej hi hj

/-- The inclusion `Homeo(F) ⊂ F^F`, the target carrying the compact-open topology. -/
def toCO {F : Type v} [TopologicalSpace F] (h : F ≃ₜ F) : C(F, F) :=
  ⟨h, h.continuous⟩

theorem main :
    (∀ (B : Type u) (F : Type v) (E : Type w) [TopologicalSpace B] [TopologicalSpace F]
      [TopologicalSpace E] (proj : E → B),
      (∀ b : B, ∃ e : Trivialization F proj, b ∈ e.baseSet) →
      ∀ ei ej : Trivialization F proj,
        Continuous fun x : ↥(ei.baseSet ∩ ej.baseSet) =>
          toCO (transition ei ej x.2.1 x.2.2).symm) ∧
    (∀ (B : Type u) (F : Type v) (E : Type w) [TopologicalSpace B] [TopologicalSpace F]
      [TopologicalSpace E] (proj : E → B),
      (∀ b : B, ∃ e : Trivialization F proj, b ∈ e.baseSet) →
      ∀ ei ej ek : Trivialization F proj,
        Continuous fun x : ↥(ei.baseSet ∩ ej.baseSet ∩ ek.baseSet) =>
          toCO ((transition ei ej x.2.1.1 x.2.1.2).trans
            (transition ej ek x.2.1.2 x.2.2))) := by
  sorry

end OMA.S_mo_321453

import OMAStatements.S_mo_354071
import Mathlib

namespace OMA.W252b
open scoped Manifold ContDiff
open Topology

variable (p : ℕ) [Fact p.Prime]

/-- multiplicative copy of the p-adic integers -/
def ZpM : Type := Multiplicative ℤ_[p]

noncomputable instance : Group (ZpM p) := inferInstanceAs (Group (Multiplicative ℤ_[p]))
instance : TopologicalSpace (ZpM p) := inferInstanceAs (TopologicalSpace ℤ_[p])
instance : CompactSpace (ZpM p) := inferInstanceAs (CompactSpace ℤ_[p])
instance : T2Space (ZpM p) := inferInstanceAs (T2Space ℤ_[p])

/-- the coordinate -/
def emb : ZpM p → ℚ_[p] := fun x => ((Multiplicative.toAdd x : ℤ_[p]) : ℚ_[p])

theorem emb_isOpenEmbedding : IsOpenEmbedding (emb p) := PadicInt.isOpenEmbedding_coe

theorem emb_mul (x y : ZpM p) : emb p (x * y) = emb p x + emb p y := by
  exact PadicInt.coe_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)

theorem emb_inv (x : ZpM p) : emb p x⁻¹ = - emb p x := by
  exact PadicInt.coe_neg (Multiplicative.toAdd x)

instance : IsTopologicalGroup (ZpM p) := inferInstanceAs (IsTopologicalGroup (Multiplicative ℤ_[p]))

noncomputable instance instCS : ChartedSpace ℚ_[p] (ZpM p) := (emb_isOpenEmbedding p).singletonChartedSpace

instance instMan : IsManifold 𝓘(ℚ_[p], ℚ_[p]) ω (ZpM p) where
  __ := (emb_isOpenEmbedding p).singleton_hasGroupoid (contDiffGroupoid ω 𝓘(ℚ_[p], ℚ_[p]))

theorem emb_smooth : ContMDiff 𝓘(ℚ_[p], ℚ_[p]) 𝓘(ℚ_[p], ℚ_[p]) ω (emb p) := by
  intro x
  have h := contMDiffOn_extChartAt (I := 𝓘(ℚ_[p], ℚ_[p])) (n := ω) (x := x)
  have hs : (chartAt ℚ_[p] x).source = Set.univ :=
    IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have he : (extChartAt 𝓘(ℚ_[p], ℚ_[p]) x : ZpM p → ℚ_[p]) = emb p := by
    rw [extChartAt_coe]
    simp only [modelWithCornersSelf_coe, Function.id_comp]
    exact IsOpenEmbedding.singletonChartedSpace_chartAt_eq _
  rw [hs, he] at h
  exact (h x (Set.mem_univ _)).contMDiffAt Filter.univ_mem

theorem smooth_into {M : Type} [TopologicalSpace M] {E' H' : Type} [NormedAddCommGroup E']
    [NormedSpace ℚ_[p] E'] [TopologicalSpace H'] {I' : ModelWithCorners ℚ_[p] E' H'}
    [ChartedSpace H' M] [IsManifold I' ω M]
    (g : M → ZpM p) (hc : Continuous g)
    (hg : ContMDiff I' 𝓘(ℚ_[p], ℚ_[p]) ω (emb p ∘ g)) :
    ContMDiff I' 𝓘(ℚ_[p], ℚ_[p]) ω g := by
  rw [contMDiff_iff_target]
  refine ⟨hc, fun y => ?_⟩
  have he : (extChartAt 𝓘(ℚ_[p], ℚ_[p]) y : ZpM p → ℚ_[p]) = emb p := by
    rw [extChartAt_coe]
    simp only [modelWithCornersSelf_coe, Function.id_comp]
    exact IsOpenEmbedding.singletonChartedSpace_chartAt_eq _
  rw [he]
  exact hg.contMDiffOn

instance instLie : LieGroup 𝓘(ℚ_[p], ℚ_[p]) ω (ZpM p) where
  contMDiff_mul := by
    apply smooth_into p _ continuous_mul
    have : (emb p ∘ fun q : ZpM p × ZpM p => q.1 * q.2) =
        fun q => emb p q.1 + emb p q.2 := by
      funext q; exact emb_mul p _ _
    rw [this]
    exact ((emb_smooth p).comp contMDiff_fst).add ((emb_smooth p).comp contMDiff_snd)
  contMDiff_inv := by
    apply smooth_into p _ continuous_inv
    have : (emb p ∘ fun a : ZpM p => a⁻¹) = fun a => - emb p a := by
      funext a; exact emb_inv p _
    rw [this]
    exact (emb_smooth p).neg


/-- discrete nonabelian finite group -/
def SD : Type := DihedralGroup 3

instance : Group SD := inferInstanceAs (Group (DihedralGroup 3))
instance : TopologicalSpace SD := ⊥
instance : DiscreteTopology SD := ⟨rfl⟩
instance : Finite SD := inferInstanceAs (Finite (DihedralGroup 3))

/-- zero dimensional model -/
abbrev E0 : Type := Fin 0 → ℚ_[p]

noncomputable instance instCSD : ChartedSpace (E0 p) SD := ChartedSpace.ofDiscreteTopology

instance instManD : IsManifold 𝓘(ℚ_[p], E0 p) ω SD := IsManifold.of_discreteTopology _

instance instLieD : LieGroup 𝓘(ℚ_[p], E0 p) ω SD where
  contMDiff_mul := contMDiff_of_discreteTopology
  contMDiff_inv := contMDiff_of_discreteTopology

/-- the counterexample group -/
def GG : Type := ZpM p × SD

noncomputable instance : Group (GG p) := inferInstanceAs (Group (ZpM p × SD))
instance : TopologicalSpace (GG p) := inferInstanceAs (TopologicalSpace (ZpM p × SD))
instance : CompactSpace (GG p) := inferInstanceAs (CompactSpace (ZpM p × SD))
instance : T2Space (GG p) := inferInstanceAs (T2Space (ZpM p × SD))
noncomputable instance instCSG : ChartedSpace (ℚ_[p] × E0 p) (GG p) :=
  prodChartedSpace ℚ_[p] (ZpM p) (E0 p) SD

theorem lieGG' : LieGroup (𝓘(ℚ_[p], ℚ_[p]).prod 𝓘(ℚ_[p], E0 p)) ω (ZpM p × SD) := inferInstance

instance instLieGG : LieGroup 𝓘(ℚ_[p], ℚ_[p] × E0 p) ω (GG p) := by
  rw [modelWithCornersSelf_prod]
  exact lieGG' p

theorem rank_E : Module.finrank ℚ_[p] (ℚ_[p] × E0 p) = 1 := by
  simp

theorem not_comm : ∃ a b : GG p, a * b ≠ b * a := by
  refine ⟨((1 : ZpM p), (DihedralGroup.r 1 : DihedralGroup 3)),
    ((1 : ZpM p), (DihedralGroup.sr 0 : DihedralGroup 3)), ?_⟩
  intro h
  have h2 := congrArg Prod.snd h
  change (DihedralGroup.r 1 : DihedralGroup 3) * DihedralGroup.sr 0 =
    DihedralGroup.sr 0 * DihedralGroup.r 1 at h2
  exact (by decide : ¬ ((DihedralGroup.r 1 : DihedralGroup 3) * DihedralGroup.sr 0 =
    DihedralGroup.sr 0 * DihedralGroup.r 1)) h2

theorem gl1_comm (A B : Matrix.GeneralLinearGroup (Fin 1) ℚ_[p]) : A * B = B * A := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply, mul_comm]

theorem key : ¬ OMA.S_mo_354071.EmbeddingClaim ℚ_[p] 1 := by
  intro h
  obtain ⟨a, b, hab⟩ := not_comm p
  rcases h (ℚ_[p] × E0 p) (rank_E p) (GG p) with ⟨f, hf, -⟩ | ⟨f, hf⟩
  · apply hab
    apply hf.injective
    rw [map_mul, map_mul, mul_comm]
  · apply hab
    apply hf.injective
    rw [map_mul, map_mul, gl1_comm]

end OMA.W252b

theorem OMA.solution : type_of% @OMA.S_mo_354071.main := by
  refine ⟨fun h => ?_, fun p _ => OMA.W252b.key p⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact OMA.W252b.key 2 (h ℚ_[2] 1)


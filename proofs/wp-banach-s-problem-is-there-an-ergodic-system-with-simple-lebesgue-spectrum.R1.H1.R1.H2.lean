import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1
import Mathlib
-- Adapted from OpenAI, openai/math @3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0.
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology
namespace OAI.ThreeTorus
abbrev TripleTorus := UnitAddCircle × UnitAddCircle × UnitAddCircle
abbrev slowVolume : Measure (UnitAddCircle × UnitAddCircle) :=
  AddCircle.haarAddCircle.prod AddCircle.haarAddCircle
abbrev tripleVolume : Measure TripleTorus := AddCircle.haarAddCircle.prod slowVolume
instance tripleVolume_regular : tripleVolume.Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure tripleVolume

/-- Volume invariance is closed under uniform convergence of continuous maps
on the actual compact torus. No invertibility of the limit is assumed here. -/
lemma measurePreserving_uniform_limit {F : ℕ → C(TripleTorus,TripleTorus)}
    {G : C(TripleTorus,TripleTorus)} (hG : Tendsto F atTop (𝓝 G))
    (hF : ∀ n, MeasurePreserving (F n) tripleVolume tripleVolume) :
    MeasurePreserving G tripleVolume tripleVolume := by
  let : (Measure.map G tripleVolume).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  refine ⟨G.continuous.measurable,?_⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have ht : Tendsto (fun n => ∫ x, f (F n x) ∂tripleVolume) atTop
      (𝓝 (∫ x, f (G x) ∂tripleVolume)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f.toContinuousMap‖)
    · intro n
      exact (f.continuous.comp (F n).continuous).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ (fun x => f.toContinuousMap.norm_coe_le_norm (F n x))
    · exact ae_of_all _ (fun x => f.continuous.continuousAt.tendsto.comp (hG.eval_const x))
  have hconst (n : ℕ) : (∫ x, f (F n x) ∂tripleVolume)=∫ x, f x ∂tripleVolume := by
    change (∫ x, f.toContinuousMap (F n x) ∂tripleVolume)=∫ x, f.toContinuousMap x ∂tripleVolume
    rw [← integral_map (hF n).measurable.aemeasurable f.continuous.aestronglyMeasurable,(hF n).map_eq]
  simp only [hconst] at ht
  change (∫ x, f.toContinuousMap x ∂Measure.map G tripleVolume)=∫ x, f.toContinuousMap x ∂tripleVolume
  rw [integral_map G.continuous.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique ht tendsto_const_nhds
end OAI.ThreeTorus
open MeasureTheory Filter
open scoped Topology
open OAI.ThreeTorus
theorem OMA.solution : OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1.H2 := by
  intro A p v h0 hadd hC hv
  choose G hG using fun k => cauchySeq_tendsto_of_complete (hC k)
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hv
  have zero x : G 0 x = x := tendsto_nhds_unique ((hG 0).eval_const x) (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (h0 n x).symm))
  have add (i j : ℤ) x : G (i+j) x = G i (G j x) := tendsto_nhds_unique
    (((hG _).eval_const x).congr' (Eventually.of_forall fun n => hadd n i j x)) ((hG i).eval ((hG j).eval_const x))
  let T : TripleTorus ≃ᵐ TripleTorus := {
    toFun := G 1, invFun := G (-1), measurable_toFun := (G _).continuous.measurable,
    measurable_invFun := (G _).continuous.measurable,
    left_inv := fun x => by rw [← add]; exact zero x,
    right_inv := fun x => by rw [← add]; exact zero x }
  have mp k := measurePreserving_uniform_limit (hG k) (fun n => p n k)
  refine ⟨T,mp 1,f,fun k => ?_⟩
  have ht := hf.compMeasurePreservingLp (hG k) (fun n => p n k) (mp k) (by norm_num)
  have it (i : ℤ) (j : ℕ) : (⇑(G i))^[j] = ⇑(G ((j:ℤ)*i)) := by
    induction j with
    | zero => funext x; simpa using (zero x).symm
    | succ j ih => funext x; rw [Function.iterate_succ_apply,ih, Nat.cast_succ,add_mul,one_mul,add]
  have iter (i : ℤ) (j : ℕ) : (Lp.compMeasurePreserving (E := ℂ) (p := 2) (G i) (mp i))^[j] f =
      Lp.compMeasurePreserving (G ((j:ℤ)*i)) (mp _) f := by
    rw [Lp.compMeasurePreserving_iterate]
    simp only [it]
  cases k with
  | ofNat j =>
    change Tendsto _ _ (𝓝 ((Lp.compMeasurePreserving (G 1) (mp 1))^[j] f))
    rw [iter,mul_one]
    exact ht
  | negSucc j =>
    change Tendsto _ _ (𝓝 ((Lp.compMeasurePreserving (G (-1)) (mp (-1)))^[j+1] f))
    rw [iter]
    simpa only [Nat.cast_add,Nat.cast_one,mul_neg_one,Int.negSucc_eq] using ht

import OMAStatements.S_mo_507618
import Mathlib

namespace OMA.W77_507618

open OMA.S_mo_507618 Filter Topology
open scoped ENNReal

section Lim

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
  {H : ι → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace 𝕜 (H i)]

def S (T : ∀ (i j : ι), i ≤ j → H j →L[𝕜] H i) : Submodule 𝕜 (lp H ∞) where
  carrier := {x | ∀ i j (h : i ≤ j), T i j h (x j) = x i}
  add_mem' := by
    intro a b ha hb i j h
    simp only [lp.coeFn_add, Pi.add_apply, map_add, ha i j h, hb i j h]
  zero_mem' := by intro i j h; simp
  smul_mem' := by
    intro c a ha i j h
    simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, ha i j h]

lemma mono_norm (T : ∀ (i j : ι), i ≤ j → H j →L[𝕜] H i)
    (hT : ∀ i j h, IsContraction (T i j h)) (x : S T) :
    Monotone (fun i => ‖(x : lp H ∞) i‖) := by
  intro i j h
  simp only
  rw [← x.2 i j h]
  exact hT i j h _

lemma tendsto_norm' (T : ∀ (i j : ι), i ≤ j → H j →L[𝕜] H i)
    (hT : ∀ i j h, IsContraction (T i j h)) (x : S T) :
    Tendsto (fun i => ‖(x : lp H ∞) i‖) atTop (𝓝 ‖x‖) := by
  have h := tendsto_atTop_ciSup (mono_norm T hT x) (memℓp_infty_iff.mp (lp.memℓp (x : lp H ∞)))
  have e : ‖x‖ = ⨆ i, ‖(x : lp H ∞) i‖ := lp.norm_eq_ciSup _
  rw [e]; exact h

lemma par (T : ∀ (i j : ι), i ≤ j → H j →L[𝕜] H i)
    (hT : ∀ i j h, IsContraction (T i j h)) (x y : S T) :
    ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖ = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
  have t := fun z : S T => tendsto_norm' T hT z
  have h1 := ((t (x+y)).mul (t (x+y))).add ((t (x-y)).mul (t (x-y)))
  have h2 := (((t x).mul (t x)).add ((t y).mul (t y))).const_mul 2
  refine tendsto_nhds_unique h1 (h2.congr (fun i => ?_))
  simp only [Submodule.coe_add, Submodule.coe_sub, lp.coeFn_add, lp.coeFn_sub, Pi.add_apply,
    Pi.sub_apply]
  have hh := parallelogram_law_with_norm 𝕜 ((x : lp H ∞) i) ((y : lp H ∞) i)
  simp only [sq] at hh
  linarith

lemma isClosed_S (T : ∀ (i j : ι), i ≤ j → H j →L[𝕜] H i) :
    IsClosed ((S T : Submodule 𝕜 (lp H ∞)) : Set (lp H ∞)) := by
  have : ((S T : Submodule 𝕜 (lp H ∞)) : Set (lp H ∞)) =
      ⋂ i, ⋂ j, ⋂ (h : i ≤ j), {x : lp H ∞ | T i j h (x j) = x i} := by
    ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq]; rfl
  rw [this]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun h => ?_
  exact isClosed_eq ((T i j h).continuous.comp (lp.evalCLM 𝕜 H ∞ j).continuous)
    (lp.evalCLM 𝕜 H ∞ i).continuous

end Lim

lemma part2 (𝕜 : Type) [RCLike 𝕜] :
    ¬ (∃ (L : Type) (_ : NormedAddCommGroup L) (_ : InnerProductSpace 𝕜 L)
            (p q : L →L[𝕜] 𝕜),
          IsContraction p ∧ IsContraction q ∧
          ∀ (f g : 𝕜 →L[𝕜] 𝕜), IsContraction f → IsContraction g →
            ∃ u : 𝕜 →L[𝕜] L, IsContraction u ∧ ∀ x, p (u x) = f x ∧ q (u x) = g x) := by
  rintro ⟨L, _, _, p, q, hp, hq, hU⟩
  have hid : IsContraction (ContinuousLinearMap.id 𝕜 𝕜) := fun x => le_rfl
  have h0 : IsContraction (0 : 𝕜 →L[𝕜] 𝕜) := fun x => by simp
  obtain ⟨u1, hu1, hu1'⟩ := hU _ _ hid h0
  obtain ⟨u3, hu3, hu3'⟩ := hU _ _ hid hid
  set v := u1 1
  set z := u3 1
  have pv : p v = 1 := by simpa using (hu1' 1).1
  have qv : q v = 0 := by simpa using (hu1' 1).2
  have pz : p z = 1 := by simpa using (hu3' 1).1
  have qz : q z = 1 := by simpa using (hu3' 1).2
  have nv : ‖v‖ ≤ 1 := by simpa using hu1 1
  have nz : ‖z‖ ≤ 1 := by simpa using hu3 1
  have hs : 2 ≤ ‖v + z‖ := by
    have := hp (v + z)
    rw [map_add, pv, pz] at this
    have h2 : ‖(1:𝕜) + 1‖ = 2 := by
      rw [show (1:𝕜) + 1 = ((2:ℝ):𝕜) by push_cast; ring, RCLike.norm_ofReal]; norm_num
    linarith
  have hpl := parallelogram_law_with_norm 𝕜 v z
  have hn0 := norm_nonneg v
  have hz0 := norm_nonneg z
  have hd : ‖v - z‖ * ‖v - z‖ ≤ 0 := by nlinarith
  have : ‖v - z‖ = 0 := by nlinarith [norm_nonneg (v - z)]
  have hvz : v = z := sub_eq_zero.mp (norm_eq_zero.mp this)
  rw [hvz, qz] at qv
  exact one_ne_zero qv

end OMA.W77_507618

open scoped ENNReal in
open OMA.S_mo_507618 OMA.W77_507618 in
theorem OMA.solution : type_of% @OMA.S_mo_507618.main := by
  intro 𝕜 _
  refine ⟨?_, part2 𝕜⟩
  intro ι _ _ _ H _ _ T hT hid hcomp
  letI : InnerProductSpace 𝕜 (S T) := InnerProductSpace.ofNorm (𝕜 := 𝕜) (par T hT)
  let π : ∀ i, S T →L[𝕜] H i := fun i =>
    LinearMap.mkContinuous
      { toFun := fun x => (x : lp H ∞) i
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl } 1
      (fun x => by
        rw [one_mul]; exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x : lp H ∞) i)
  refine ⟨S T, inferInstance, inferInstance, π, ?_, ?_, ?_, ?_⟩
  · intro hc
    exact (isClosed_S T).completeSpace_coe
  · intro i x
    exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x : lp H ∞) i
  · intro i j h x
    exact x.2 i j h
  · intro X _ _ f hf hfc
    let e : X → S T := fun x =>
      ⟨⟨fun i => f i x, memℓp_infty ⟨‖x‖, by rintro _ ⟨i, rfl⟩; exact hf i x⟩⟩,
        fun i j h => hfc i j h x⟩
    let u : X →L[𝕜] S T :=
      LinearMap.mkContinuous
        { toFun := e
          map_add' := fun x y => by
            apply Subtype.ext; apply lp.ext; funext i
            show f i (x + y) = f i x + f i y
            exact map_add _ _ _
          map_smul' := fun c x => by
            apply Subtype.ext; apply lp.ext; funext i
            show f i (c • x) = c • f i x
            exact map_smul _ _ _ } 1
        (fun x => by
          rw [one_mul]
          exact lp.norm_le_of_forall_le (norm_nonneg x) (fun i => hf i x))
    refine ⟨u, ⟨fun x => ?_, fun i x => rfl⟩, ?_⟩
    · exact lp.norm_le_of_forall_le (norm_nonneg x) (fun i => hf i x)
    · rintro v ⟨-, hv⟩
      ext x i
      exact hv i x

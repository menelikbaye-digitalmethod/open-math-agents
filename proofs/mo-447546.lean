import OMAStatements.S_mo_447546
import Mathlib

namespace OMA.P447546

open Set Topology OMA.S_mo_447546
open scoped Topology.Homotopy

theorem card_eq_of_weak (X Y : TopCat.{0}) (h : weakComparison X Y) :
    Cardinal.mk (ZerothHomotopy X) = Cardinal.mk (ZerothHomotopy Y) := by
  obtain ⟨f, hf, _⟩ := h
  exact Cardinal.mk_congr (Equiv.ofBijective _ hf)

theorem card_eq_of_same (X Y : TopCat.{0}) (h : sameWeakType X Y) :
    Cardinal.mk (ZerothHomotopy X) = Cardinal.mk (ZerothHomotopy Y) := by
  induction h with
  | rel x y h => exact card_eq_of_weak x y h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem countable_open (A : Set ℝ) (hA : IsOpen A) : Countable (ZerothHomotopy A) := by
  haveI := hA.locallyPathConnectedSpace
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense A
  have hs : Function.Surjective (fun d : D => ZerothHomotopy.mk (d : A)) := by
    intro q
    induction q with
    | mk x =>
      obtain ⟨d, hd1, hd2⟩ := hDd.inter_open_nonempty (pathComponent x) (IsOpen.pathComponent x)
        ⟨x, mem_pathComponent_self x⟩
      refine ⟨⟨d, hd2⟩, ?_⟩
      have := ZerothHomotopy.preimage_singleton_eq_pathComponent x
      have h3 : d ∈ ZerothHomotopy.mk ⁻¹' {ZerothHomotopy.mk x} := by rw [this]; exact hd1
      exact h3
  haveI : Countable D := hDc.to_subtype
  exact hs.countable

theorem uncountable_cantor (S : Set ℝ) (hS : S = cantorSet) :
    ¬ Countable (ZerothHomotopy S) := by
  subst hS
  intro hc
  have hinj : Function.Injective (ZerothHomotopy.mk (X := cantorSet)) := by
    intro a b hab
    have hj : Joined a b := Quotient.exact hab
    obtain ⟨p⟩ := hj
    have := TotallyDisconnectedSpace.eq_of_continuous (fun t => cantorSetHomeomorphNatToBool (p t))
      (cantorSetHomeomorphNatToBool.continuous.comp p.continuous) 0 1
    simpa using this
  haveI : Countable cantorSet := hinj.countable
  have hc2 : Countable (ℕ → Bool) := cantorSetHomeomorphNatToBool.surjective.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨m, hm⟩ := hf (fun n => !f n n)
  have := congrFun hm m
  cases h : f m m <;> simp [h] at this

noncomputable def SL {x : ℝ} {ε : ℝ} (n : ℕ) (a : Metric.ball x ε)
    (p q : Ω^ (Fin n) (Metric.ball x ε) a) :
    ContinuousMap.HomotopyRel p.val q.val (Cube.boundary (Fin n)) where
  toFun z := ⟨(1 - (z.1 : ℝ)) * (p.val z.2 : ℝ) + (z.1 : ℝ) * (q.val z.2 : ℝ),
    (convex_ball x ε) (p.val z.2).2 (q.val z.2).2 (sub_nonneg.2 z.1.2.2) z.1.2.1 (by ring)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    fun_prop
  map_zero_left y := by apply Subtype.ext; simp
  map_one_left y := by apply Subtype.ext; simp
  prop' t y hy := by
    apply Subtype.ext
    have h1 : p.val y = a := GenLoop.boundary p y hy
    have h2 : q.val y = a := GenLoop.boundary q y hy
    simp only [ContinuousMap.coe_mk]
    rw [h1, h2]; ring

theorem lwc_real : locallyWeaklyContractible ℝ := by
  intro x V hV hx
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hV x hx
  refine ⟨Metric.ball x ε, Metric.isOpen_ball, Metric.mem_ball_self hε, hsub, ?_⟩
  apply Relation.EqvGen.rel
  have hpc : PathConnectedSpace (Metric.ball x ε) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_ball x ε).isPathConnected ⟨x, Metric.mem_ball_self hε⟩)
  refine ⟨⟨fun _ => (), continuous_const⟩, ⟨?_, ?_⟩, ?_⟩
  · intro u v _
    induction u with
    | mk u =>
    induction v with
    | mk v => exact ZerothHomotopy.sound (PathConnectedSpace.somePath u v)
  · intro u
    induction u with
    | mk u => exact ⟨ZerothHomotopy.mk ⟨x, Metric.mem_ball_self hε⟩, rfl⟩
  · intro n _ a
    constructor
    · intro u v _
      induction u using Quotient.inductionOn with
      | h p =>
      induction v using Quotient.inductionOn with
      | h q => exact Quotient.sound ⟨SL n a p q⟩
    · intro u
      refine ⟨Quotient.mk _ GenLoop.const, ?_⟩
      induction u using Quotient.inductionOn with
      | h p =>
        apply Quotient.sound
        have : loopMap ⟨fun _ => (), continuous_const⟩ n a GenLoop.const = p :=
          GenLoop.ext _ _ (fun _ => rfl)
        rw [this]

noncomputable def fC (x : ℝ) : ℝ := Metric.infDist x cantorSet

theorem fC_proper : IsProperMap fC := by
  have hc : Continuous fC := Metric.continuous_infDist_pt _
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hc, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  apply Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hc)
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R + 2)).subset ?_
  intro y hy
  have h1 : fC y ∈ Metric.closedBall (0 : ℝ) R := hR hy
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
  have h2 : Metric.infDist y cantorSet < R + 1 := by
    have := le_abs_self (fC y); unfold fC at this h1; linarith
  obtain ⟨c, hc, hdc⟩ := (Metric.infDist_lt_iff ⟨0, zero_mem_cantorSet⟩).mp h2
  have hc1 := cantorSet_subset_unitInterval hc
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  rw [Real.dist_eq] at hdc
  rw [abs_lt] at hdc
  rw [abs_le]; constructor <;> linarith [hc1.1, hc1.2]

theorem fC_fiber : fC ⁻¹' {0} = cantorSet := by
  ext x
  rw [isClosed_cantorSet.mem_iff_infDist_zero ⟨0, zero_mem_cantorSet⟩]
  rfl

end OMA.P447546

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_447546.main) := by
  intro h
  obtain ⟨U, hU, _, _, hw⟩ := h ℝ ℝ OMA.P447546.lwc_real OMA.P447546.lwc_real OMA.P447546.fC
    OMA.P447546.fC_proper 0 Set.univ isOpen_univ trivial
  have e := OMA.P447546.card_eq_of_same _ _ hw
  have hcount := OMA.P447546.countable_open (OMA.P447546.fC ⁻¹' U)
    (hU.preimage OMA.P447546.fC_proper.continuous)
  apply OMA.P447546.uncountable_cantor _ OMA.P447546.fC_fiber
  rw [← Cardinal.mk_le_aleph0_iff] at hcount ⊢
  exact e ▸ hcount

import OMAStatements.S_mo_248967
import Mathlib
open OMA.S_mo_248967
theorem OMA.solution : type_of% @OMA.S_mo_248967.main := by
  classical
  intro P K _ _ _
  let A := incidence P K
  obtain ⟨ι, a, ha, hs, hind⟩ := exists_linearIndependent' K A.col
  let s := (Set.range a).toFinset
  have mem (z : s) : z.val ∈ Set.range a := Set.mem_toFinset.mp z.property
  let g (z : s) := (mem z).choose
  have hg (z : s) : a (g z) = z.val := (mem z).choose_spec
  have gi : Function.Injective g := fun x y h => Subtype.ext ((hg x).symm.trans ((congrArg a h).trans (hg y)))
  have hi : LinearIndependent K (fun z : s => A.col z.val) := by simpa [Function.comp_def, hg] using hind.comp g gi
  have ranges : Set.range (fun z : s => A.col z.val) = Set.range (A.col ∘ a) := by
    ext v
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨g z, congrArg A.col (hg z)⟩
    · rintro ⟨i,rfl⟩; exact ⟨⟨a i, by simp [s]⟩,rfl⟩
  have hr : A.rank = s.card := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hs, ← ranges, finrank_span_eq_card hi, Fintype.card_coe]
  let f : solutions P K →ₗ[K] ({z : TopIdx P // z ∉ s} → K) :=
    { toFun := fun x j => x.val j.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    have hzero : ∀ j ∉ s, x.val j = 0 := fun j hj => congrFun (LinearMap.mem_ker.mp hx) ⟨j,hj⟩
    have hsum : ∑ i : s, x.val i.val • A.col i.val = 0 := by
      rw [← s.sum_subtype (fun _ => Iff.rfl) (fun i => x.val i • A.col i)]
      rw [Finset.sum_subset (Finset.subset_univ s) (fun i _ hn => by simp [hzero i hn])]
      ext w
      have hw : A.mulVec x.val w = 0 := congrFun (LinearMap.mem_ker.mp x.property) w
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hw
    have h := Fintype.linearIndependent_iff.mp hi (fun i => x.val i.val) hsum
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ s
    · exact h ⟨j,hj⟩
    · exact hzero j hj
  have dim := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  change A.rank + Module.finrank K (solutions P K) = _ at dim
  rw [hr, Module.finrank_pi] at dim
  have d : Module.finrank K (solutions P K) = Module.finrank K ({z : TopIdx P // z ∉ s} → K) := by
    rw [Module.finrank_pi, Fintype.card_subtype_compl, Fintype.card_coe]; omega
  have surj : Function.Surjective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d).mp inj
  let e := LinearEquiv.ofBijective f ⟨inj,surj⟩
  refine ⟨s, (Pi.basisFun K _).map e.symm, hr, hi, ?_⟩
  intro i j
  change e (e.symm ((Pi.basisFun K _) i)) j = _
  simp [Pi.basisFun_apply, Pi.single_apply]

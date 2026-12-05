import FormalConjectures.ErdosProblems.«1098»
import Mathlib.GroupTheory.CosetCover

open scoped Pointwise

namespace OMA

private abbrev C {G : Type*} [Group G] (x : G) := Subgroup.centralizer ({x} : Set G)

private def finCent (G : Type*) [Group G] : Subgroup G where
  carrier := {x | (C x).FiniteIndex}
  one_mem' := by
    have : C (1 : G) = ⊤ := by ext z; simp [C, Subgroup.mem_centralizer_singleton_iff]
    show (C (1 : G)).FiniteIndex; rw [this]; infer_instance
  mul_mem' := fun {x y} hx hy => by
    haveI : (C x).FiniteIndex := hx; haveI : (C y).FiniteIndex := hy
    refine Subgroup.finiteIndex_of_le (H := C x ⊓ C y) fun z hz => ?_
    have h1 : Commute z x := Subgroup.mem_centralizer_singleton_iff.mp hz.1
    have h2 : Commute z y := Subgroup.mem_centralizer_singleton_iff.mp hz.2
    exact Subgroup.mem_centralizer_singleton_iff.mpr (h1.mul_right h2).eq
  inv_mem' := fun {x} hx => by
    have : C x⁻¹ = C x := by
      ext z; simp only [C, Subgroup.mem_centralizer_singleton_iff]
      exact ⟨fun h => (Commute.inv_right_iff.mp h).eq, fun h => (Commute.inv_right_iff.mpr h).eq⟩
    show (C x⁻¹).FiniteIndex; rwa [this]

private lemma finCent_finIdx {G : Type*} [Group G]
    (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite) :
    (finCent G).FiniteIndex := by
  classical
  let F := finCent G
  obtain ⟨s, hs⟩ := zorn_subset {s : Set G | s ⊆ (F : Set G)ᶜ ∧ (Erdos1098.nonCommutingGraph G).IsClique s} fun c hc hch =>
    ⟨⋃₀ c, ⟨fun _ ⟨_, ht, hx⟩ => (hc ht).1 hx, fun _ ⟨u, hu, hx⟩ _ ⟨v, hv, hy⟩ hne =>
      (hch.total hu hv).elim (fun huv => (hc hv).2 (huv hx) hy hne) fun hvu => (hc hu).2 hx (hvu hy) hne⟩,
      fun _ => Set.subset_sUnion_of_mem⟩
  have hcov (x : G) : x ∈ F ∨ ∃ y ∈ s, x ∈ C y := by
    by_contra! hn
    have hcl : (Erdos1098.nonCommutingGraph G).IsClique (insert x s) := hs.1.2.insert fun y hy _ =>
      (Erdos1098.nonCommutingGraph_adj x y).2 fun heq => hn.2 y hy (Subgroup.mem_centralizer_singleton_iff.mpr heq)
    exact hn.2 x (hs.2 ⟨Set.insert_subset_iff.mpr ⟨hn.1, hs.1.1⟩, hcl⟩ (Set.subset_insert x s) (Set.mem_insert x s))
      (Subgroup.mem_centralizer_singleton_iff.mpr rfl)
  let H : Option G → Subgroup G := Option.elim' F C
  let I := insert none ((h s hs.1.2).toFinset.image some)
  have hc : (⋃ i ∈ I, (1 : G) • (H i : Set G)) = Set.univ := Set.eq_univ_of_forall fun x => by
    rcases hcov x with hx | ⟨y, hy, hxy⟩
    · exact Set.mem_iUnion₂.mpr ⟨none, by simp [I], by simpa [H] using hx⟩
    · exact Set.mem_iUnion₂.mpr ⟨some y, by simp [I, hy], by simpa [H] using hxy⟩
  obtain ⟨i, hi, hfi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hc
  cases i with
  | none => exact hfi
  | some y => exact (hs.1.1 (by simpa [I] using hi) hfi).elim

private structure State (G : Type*) [Group G] where
  D : Subgroup G
  p : G
  seen : Set G
  fi : D.FiniteIndex
  leF : D ≤ finCent G
  cp : ∀ d ∈ D, Commute d p
  cs : ∀ d ∈ D, ∀ z ∈ seen, Commute d z
  sep : ∀ z ∈ seen, ¬ Commute z p

private lemma extend {G : Type*} [Group G]
    (hnc : ∀ D : Subgroup G, D.FiniteIndex → D ≤ finCent G → ∃ x ∈ D, ∃ y ∈ D, ¬ Commute x y)
    (S : State G) : ∃ (z : G) (T : State G), T.seen = insert z S.seen ∧ ∀ w ∈ S.seen, ¬ Commute w z := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnc S.D S.fi S.leF
  have hcan (a b c : G) (ha : Commute a c) (h : Commute a (b * c)) : Commute a b := by
    simpa [mul_assoc] using h.mul_right ha.inv_right
  letI := S.fi; letI : (C x).FiniteIndex := S.leF hx; letI : (C y).FiniteIndex := S.leF hy
  refine ⟨S.p * y, ⟨S.D ⊓ C x ⊓ C y, S.p * x, insert (S.p * y) S.seen, inferInstance,
    inf_le_left.trans (inf_le_left.trans S.leF), ?_, ?_, ?_⟩, rfl, fun w hw hc =>
    S.sep w hw (hcan w S.p y (S.cs y hy w hw).symm hc)⟩
  · exact fun d hd => (S.cp d hd.1.1).mul_right (Subgroup.mem_centralizer_singleton_iff.mp hd.1.2)
  · rintro d hd w (rfl | hw)
    · exact (S.cp d hd.1.1).mul_right (Subgroup.mem_centralizer_singleton_iff.mp hd.2)
    · exact S.cs d hd.1.1 w hw
  · rintro w (rfl | hw) hc
    · have hzx : Commute (S.p * y) x := by
        simpa [mul_assoc] using ((Commute.refl S.p).mul_left (S.cp y hy)).inv_right.mul_right hc
      exact hxy (by simpa [mul_assoc] using (S.cp x hx).inv_right.mul_right hzx.symm)
    · exact S.sep w hw (hcan w S.p x (S.cs x hx w hw).symm hc)

private lemma exists_abelian_finIdx {G : Type*} [Group G] [(finCent G).FiniteIndex]
    (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite) :
    ∃ D : Subgroup G, D.FiniteIndex ∧ ∀ a b : D, Commute (a : G) (b : G) := by
  classical
  by_contra! hn
  have hnc : ∀ D : Subgroup G, D.FiniteIndex → D ≤ finCent G → ∃ x ∈ D, ∃ y ∈ D, ¬ Commute x y := fun D hD _ =>
    let ⟨a, b, hab⟩ := hn D hD; ⟨a, a.2, b, b.2, hab⟩
  let st : ℕ → State G := Nat.rec
    ⟨finCent G, 1, ∅, inferInstance, le_rfl, fun d _ => Commute.one_right d, by simp, by simp⟩
    fun _ S => (extend hnc S).choose_spec.choose
  let z (n : ℕ) := (extend hnc (st n)).choose
  have hs (n : ℕ) : (st (n + 1)).seen = insert (z n) (st n).seen ∧ ∀ w ∈ (st n).seen, ¬ Commute w (z n) :=
    (extend hnc (st n)).choose_spec.choose_spec
  have hmono : Monotone fun n => (st n).seen :=
    monotone_nat_of_le_succ fun n => (hs n).1.symm ▸ Set.subset_insert _ _
  have hlt {i j} (hij : i < j) : ¬ Commute (z i) (z j) :=
    (hs j).2 _ (hmono hij (by change z i ∈ (st (i + 1)).seen; rw [(hs i).1]; exact Set.mem_insert _ _))
  have hinj : Function.Injective z := fun i j heq => by_contra fun hne =>
    (lt_or_gt_of_ne hne).elim (fun h => hlt h (heq ▸ Commute.refl _)) fun h => hlt h (heq ▸ Commute.refl _)
  refine (Set.infinite_range_of_injective hinj) (h _ ?_)
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact (lt_or_gt_of_ne fun heq => hne (congrArg z heq)).elim hlt fun hji hc => hlt hji hc.symm

private lemma cent_finIdx_of_abelian {G : Type*} [Group G] (D : Subgroup G) [D.FiniteIndex]
    (hD : ∀ a b : D, Commute (a : G) (b : G))
    (h : ∀ s : Set G, (Erdos1098.nonCommutingGraph G).IsClique s → s.Finite) (g : G) :
    (C g).FiniteIndex := by
  classical
  let K := (C g).subgroupOf D
  by_contra hn
  have hnot : ¬ K.FiniteIndex := fun hK => hn <|
    haveI : (K.map D.subtype).FiniteIndex :=
      ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero hK.index_ne_zero ‹D.FiniteIndex›.index_ne_zero⟩
    Subgroup.finiteIndex_of_le (H := K.map D.subtype) fun _ ⟨_, hx, hx'⟩ => hx' ▸ hx
  haveI : Infinite (D ⧸ K) := not_finite_iff_infinite.mp fun _ => hnot K.finiteIndex_of_finite_quotient
  let f (q : D ⧸ K) := g * (q.out : G)
  have hsep (i j : D ⧸ K) (hc : Commute (f i) (f j)) : i = j := by
    let a := i.out; let b := j.out
    have hab : (a : G) * g * b = b * g * a := mul_left_cancel (a := g) (by simpa [f, a, b, mul_assoc] using hc.eq)
    have hcomm : g * ((a : G)⁻¹ * b) = (a : G)⁻¹ * b * g := by
      have h1 := congrArg (fun w : G => (a : G)⁻¹ * w * (a : G)⁻¹) hab
      have h2 := (hD a b).symm.inv_right.eq
      calc g * ((a : G)⁻¹ * b) = g * (b * (a : G)⁻¹) := congrArg (g * ·) h2.symm
        _ = (a : G)⁻¹ * (a * g * b) * (a : G)⁻¹ := by group
        _ = (a : G)⁻¹ * (b * g * a) * (a : G)⁻¹ := h1
        _ = (a : G)⁻¹ * b * g := by group
    have hq : QuotientGroup.mk (s := K) a = QuotientGroup.mk (s := K) b :=
      QuotientGroup.eq.mpr (Subgroup.mem_centralizer_singleton_iff.mpr hcomm.symm)
    simpa [a, b] using hq
  exact (Set.infinite_range_of_injective (f := f) fun i j hij => hsep i j (by rw [hij])) (h _ <| by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hc; exact hne (congrArg f (hsep i j hc)))

end OMA

theorem OMA.solution : type_of% @Erdos1098.erdos_1098.variants.center_finiteIndex := fun G _ =>
  ⟨fun h => by
    classical
    letI := OMA.finCent_finIdx h
    obtain ⟨D, hDfi, hD⟩ := OMA.exists_abelian_finIdx h
    letI := hDfi
    obtain ⟨t, _, ht⟩ := Subgroup.exists_leftTransversal_of_FiniteIndex (D := D) (H := ⊤) le_top
    letI : (⨅ i ∈ t, OMA.C (i : G)).FiniteIndex :=
      Subgroup.finiteIndex_iInf' _ fun i _ => OMA.cent_finIdx_of_abelian D hD h i
    refine Subgroup.finiteIndex_of_le (H := D ⊓ ⨅ i ∈ t, OMA.C (i : G)) fun x hx =>
      Subgroup.mem_center_iff.mpr fun g => ?_
    obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.mp (show g ∈ ⋃ i ∈ t, (i : G) • (D : Set G) from ht.symm ▸ Subgroup.mem_top g)
    obtain ⟨d, hd, rfl⟩ := Set.mem_smul_set.mp hgi
    have hxi : Commute x i := Subgroup.mem_centralizer_singleton_iff.mp
      ((Subgroup.mem_iInf.mp ((Subgroup.mem_iInf.mp hx.2) i)) hi)
    exact (hxi.mul_right (hD ⟨x, hx.1⟩ ⟨d, hd⟩)).eq.symm,
  fun h s hs => by
    haveI := h
    refine Set.Finite.of_finite_image (f := QuotientGroup.mk (s := Subgroup.center G)) (Set.toFinite _) fun x hx y hy hxy => by_contra fun hne => ?_
    have hcomm := (Commute.refl x).mul_right (Subgroup.mem_center_iff.mp (QuotientGroup.eq.mp hxy) x)
    exact (Erdos1098.nonCommutingGraph_adj x y).mp (hs hx hy hne) (by simpa using hcomm.eq)⟩

import OMAStatements.S_mo_188642
import Mathlib

namespace OMA.P_mo_188642

open Set Topology

universe u v w

/-- One step of the Urysohn construction: extend `f` from `P` (closed in `Q` through `g`) to `Q`,
keeping the value 0 on `A'` and 1 on `B'` (Tietze on the closed set `range g ∪ A' ∪ B'`). -/
lemma step {P Q : Type*} [TopologicalSpace P] [CompactSpace P] [TopologicalSpace Q]
    [CompactSpace Q] [T2Space Q] (g : P → Q) (hg : Continuous g) (hinj : Function.Injective g)
    (A' B' : Set Q) (hA : IsClosed A') (hB : IsClosed B') (f : C(P, ℝ))
    (h0 : ∀ y, g y ∈ A' → f y = 0) (h1 : ∀ y, g y ∈ B' → f y = 1) (hAB : Disjoint A' B') :
    ∃ f' : C(Q, ℝ), (∀ y, f' (g y) = f y) ∧ (∀ z ∈ A', f' z = 0) ∧ ∀ z ∈ B', f' z = 1 := by
  classical
  let h : Q → ℝ := fun z => if z ∈ B' then 1 else Function.extend g f 0 z
  have hg' : ∀ y, h (g y) = f y := by
    intro y
    simp only [h]
    split_ifs with hb
    · exact (h1 y hb).symm
    · exact hinj.extend_apply f 0 y
  have hA' : ∀ z ∈ A', h z = 0 := by
    intro z hz
    have hb : z ∉ B' := fun hb => Set.disjoint_left.1 hAB hz hb
    simp only [h, if_neg hb]
    by_cases hr : ∃ y, g y = z
    · obtain ⟨y, rfl⟩ := hr
      rw [hinj.extend_apply]
      exact h0 y hz
    · rw [Function.extend_apply' _ _ _ hr]
      rfl
  have hB' : ∀ z ∈ B', h z = 1 := fun z hz => by simp only [h, if_pos hz]
  have he := hg.isClosedEmbedding hinj
  have hR : ContinuousOn h (Set.range g) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let φ := he.isEmbedding.toHomeomorph
    have hφ : ∀ y, ((φ y : Set.range g) : Q) = g y := fun y => rfl
    have e : (Set.range g).domRestrict h = f ∘ φ.symm := by
      funext z
      obtain ⟨y, hy⟩ := z.2
      have hz : z = φ y := Subtype.ext (by rw [hφ, hy])
      rw [hz]
      rw [Function.comp_apply, Homeomorph.symm_apply_apply]
      exact hg' y
    rw [e]
    exact f.continuous.comp φ.symm.continuous
  have hcA : ContinuousOn h A' := (continuousOn_const (c := (0 : ℝ))).congr hA'
  have hcB : ContinuousOn h B' := (continuousOn_const (c := (1 : ℝ))).congr hB'
  have hT : ContinuousOn h (Set.range g ∪ A' ∪ B') :=
    (hR.union_of_isClosed hcA he.isClosed_range hA).union_of_isClosed hcB
      (he.isClosed_range.union hA) hB
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq ((he.isClosed_range.union hA).union hB)
    ⟨_, hT.domRestrict⟩
  have hG' : ∀ z ∈ Set.range g ∪ A' ∪ B', G z = h z := fun z hz => by
    have := DFunLike.congr_fun hG ⟨z, hz⟩
    simpa using this
  exact ⟨G, fun y => by rw [hG' _ (Or.inl (Or.inl ⟨y, rfl⟩)), hg'],
    fun z hz => by rw [hG' z (Or.inl (Or.inr hz)), hA' z hz],
    fun z hz => by rw [hG' z (Or.inr hz), hB' z hz]⟩

section limit

variable {X : Type u} [TopologicalSpace X] {Y : ℕ → Type v} [∀ n, TopologicalSpace (Y n)]
    [∀ n, CompactSpace (Y n)] [∀ n, T2Space (Y n)]

/-- Urysohn functions on the direct limit. -/
lemma urysohnX (g : ∀ n, Y n → Y (n + 1)) (ι : ∀ n, Y n → X)
    (hg : ∀ n, Continuous (g n)) (hι : ∀ n, Continuous (ι n)) (hc : ∀ n, ι (n + 1) ∘ g n = ι n)
    (hinj : ∀ n, Function.Injective (ι n)) (hU : ⋃ n, Set.range (ι n) = Set.univ)
    (hfin : ∀ s : Set X, (∀ n, IsOpen (ι n ⁻¹' s)) → IsOpen s)
    (A B : Set X) (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    ∃ F : X → ℝ, Continuous F ∧ (∀ x ∈ A, F x = 0) ∧ ∀ x ∈ B, F x = 1 := by
  classical
  have hc' : ∀ n y, ι (n + 1) (g n y) = ι n y := fun n y => congrFun (hc n) y
  have hginj : ∀ n, Function.Injective (g n) := fun n a b hab =>
    hinj n (by rw [← hc' n a, ← hc' n b, hab])
  let P : ℕ → Type v := fun n =>
    {f : C(Y n, ℝ) // (∀ y, ι n y ∈ A → f y = 0) ∧ ∀ y, ι n y ∈ B → f y = 1}
  have base : Nonempty (P 0) := by
    obtain ⟨f, f0, f1, -⟩ := exists_continuous_zero_one_of_isClosed
      (hA.preimage (hι 0)) (hB.preimage (hι 0)) (hd.preimage _)
    exact ⟨⟨f, fun y hy => f0 hy, fun y hy => f1 hy⟩⟩
  have succ : ∀ n (f : P n), ∃ f' : P (n + 1), ∀ y, f'.1 (g n y) = f.1 y := by
    intro n f
    obtain ⟨f', e, a0, a1⟩ := step (g n) (hg n) (hginj n) (ι (n + 1) ⁻¹' A) (ι (n + 1) ⁻¹' B)
      (hA.preimage (hι _)) (hB.preimage (hι _)) f.1
      (fun y hy => f.2.1 y (by rw [← hc' n y]; exact hy))
      (fun y hy => f.2.2 y (by rw [← hc' n y]; exact hy)) (hd.preimage _)
    exact ⟨⟨f', fun y hy => a0 y hy, fun y hy => a1 y hy⟩, e⟩
  let sq : ∀ n, P n := fun n =>
    Nat.rec (Classical.choice base) (fun n f => Classical.choose (succ n f)) n
  have sq_succ : ∀ n y, (sq (n + 1)).1 (g n y) = (sq n).1 y := fun n y =>
    Classical.choose_spec (succ n (sq n)) y
  have lift : ∀ n (y : Y n) (d : ℕ), ∃ y' : Y (n + d), ι (n + d) y' = ι n y ∧
      (sq (n + d)).1 y' = (sq n).1 y := by
    intro n y d
    induction d with
    | zero => exact ⟨y, rfl, rfl⟩
    | succ d ih =>
      obtain ⟨y', h1, h2⟩ := ih
      exact ⟨g (n + d) y', by rw [← h1]; exact hc' (n + d) y', by rw [← h2]; exact sq_succ (n + d) y'⟩
  have compat : ∀ n (y : Y n) m (y' : Y m), ι n y = ι m y' → (sq n).1 y = (sq m).1 y' := by
    intro n y m y' hyy
    rcases le_total n m with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨z, h1, h2⟩ := lift n y d
      have : z = y' := hinj _ (h1.trans hyy)
      rw [← this, h2]
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨z, h1, h2⟩ := lift m y' d
      have : z = y := hinj _ (h1.trans hyy.symm)
      rw [← this, h2]
  have hsurj : ∀ x : X, ∃ n, ∃ y : Y n, ι n y = x := by
    intro x
    have : x ∈ ⋃ n, Set.range (ι n) := by rw [hU]; trivial
    obtain ⟨n, y, rfl⟩ := Set.mem_iUnion.1 this
    exact ⟨n, y, rfl⟩
  let F : X → ℝ := fun x =>
    (sq (Classical.choose (hsurj x))).1 (Classical.choose (Classical.choose_spec (hsurj x)))
  have hF : ∀ n (y : Y n), F (ι n y) = (sq n).1 y := fun n y =>
    compat _ _ n y (Classical.choose_spec (Classical.choose_spec (hsurj (ι n y))))
  refine ⟨F, ?_, ?_, ?_⟩
  · rw [continuous_def]
    intro O hO
    apply hfin
    intro n
    have : ι n ⁻¹' (F ⁻¹' O) = (sq n).1 ⁻¹' O := by
      ext y
      simp only [Set.mem_preimage, hF]
    rw [this]
    exact hO.preimage (sq n).1.continuous
  · intro x hx
    obtain ⟨n, y, rfl⟩ := hsurj x
    rw [hF]
    exact (sq n).2.1 y hx
  · intro x hx
    obtain ⟨n, y, rfl⟩ := hsurj x
    rw [hF]
    exact (sq n).2.2 y hx

end limit

/-- A Lindelöf T1 space with Urysohn functions is paracompact. -/
lemma paracompact_of_urysohn {X : Type u} [TopologicalSpace X] [T1Space X] [LindelofSpace X]
    (hur : ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
      ∃ F : X → ℝ, Continuous F ∧ (∀ x ∈ A, F x = 0) ∧ ∀ x ∈ B, F x = 1) :
    ParacompactSpace X := by
  classical
  refine ⟨fun α s hs hcov => ?_⟩
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨PEmpty, fun b => b.elim, fun b => b.elim, ?_, fun x => (hX.false x).elim,
      fun b => b.elim⟩
    exact Set.eq_univ_of_forall fun x => (hX.false x).elim
  have hmem : ∀ x : X, ∃ a, x ∈ s a := fun x => by
    have : x ∈ ⋃ a, s a := by rw [hcov]; trivial
    exact Set.mem_iUnion.1 this
  choose a ha using hmem
  have hfx : ∀ x : X, ∃ F : X → ℝ, Continuous F ∧ (∀ z ∈ (s (a x))ᶜ, F z = 0) ∧
      ∀ z ∈ ({x} : Set X), F z = 1 := fun x =>
    hur _ _ (hs (a x)).isClosed_compl isClosed_singleton
      (Set.disjoint_left.2 fun z hz hzx => hz (by rw [Set.mem_singleton_iff.1 hzx]; exact ha x))
  choose f fc f0 f1 using hfx
  obtain ⟨r, hrc, hr⟩ := isLindelof_univ.elim_countable_subcover (fun x => {z | 0 < f x z})
    (fun x => isOpen_lt continuous_const (fc x))
    (fun x _ => Set.mem_iUnion.2 ⟨x, by
      show 0 < f x x
      rw [f1 x x rfl]
      exact one_pos⟩)
  have hrne : r.Nonempty := by
    obtain ⟨x⟩ := hX
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hr (Set.mem_univ x))
    obtain ⟨hir, -⟩ := Set.mem_iUnion.1 hi
    exact ⟨i, hir⟩
  obtain ⟨p, hp⟩ := hrc.exists_eq_range hrne
  have hpos : ∀ x : X, ∃ i : ℕ, 0 < f (p i) x := by
    intro x
    obtain ⟨y, hy⟩ := Set.mem_iUnion.1 (hr (Set.mem_univ x))
    obtain ⟨hyr, hyx⟩ := Set.mem_iUnion.1 hy
    rw [hp] at hyr
    obtain ⟨i, rfl⟩ := hyr
    exact ⟨i, hyx⟩
  let V : ℕ → Set X := fun i =>
    {z | 0 < f (p i) z} ∩ ⋂ j ∈ Finset.range i, {z | f (p j) z < 1 / ((i : ℝ) + 1)}
  have hVo : ∀ i, IsOpen (V i) := fun i =>
    (isOpen_lt continuous_const (fc _)).inter
      (isOpen_biInter_finset fun j _ => isOpen_lt (fc _) continuous_const)
  have hVcov : ⋃ i, V i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hex := hpos x
    refine Set.mem_iUnion.2 ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    simp only [Set.mem_iInter, Finset.mem_range]
    intro j hj
    have hle : f (p j) x ≤ 0 := not_lt.1 (Nat.find_min hex hj)
    show f (p j) x < 1 / (((Nat.find hex : ℕ) : ℝ) + 1)
    have : (0 : ℝ) < 1 / (((Nat.find hex : ℕ) : ℝ) + 1) := by positivity
    linarith
  have hVsub : ∀ i, V i ⊆ s (a (p i)) := by
    intro i z hz
    by_contra hzs
    have h1 : (0 : ℝ) < f (p i) z := hz.1
    rw [f0 (p i) z hzs] at h1
    exact lt_irrefl _ h1
  have hVlf : LocallyFinite V := by
    intro x
    obtain ⟨j, hj⟩ := hpos x
    refine ⟨{z | f (p j) x / 2 < f (p j) z},
      (isOpen_lt continuous_const (fc _)).mem_nhds (by
        show f (p j) x / 2 < f (p j) x
        linarith), ?_⟩
    apply (Set.finite_Iic (max j ⌈2 / f (p j) x⌉₊)).subset
    rintro i ⟨z, hzV, hzN⟩
    show i ≤ max j ⌈2 / f (p j) x⌉₊
    by_contra hcon
    rw [not_le, max_lt_iff] at hcon
    have hzN' : f (p j) x / 2 < f (p j) z := hzN
    have h2 : f (p j) z < 1 / ((i : ℝ) + 1) := by
      have := hzV.2
      simp only [Set.mem_iInter, Finset.mem_range] at this
      exact this j hcon.1
    have h3 : 2 / f (p j) x < (i : ℝ) := Nat.lt_of_ceil_lt hcon.2
    have h4 : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have h5 : f (p j) x / 2 * ((i : ℝ) + 1) < 1 := by
      have := lt_trans hzN' h2
      rwa [lt_div_iff₀ h4] at this
    have h6 : 2 < (i : ℝ) * f (p j) x := by
      rwa [div_lt_iff₀ hj] at h3
    nlinarith
  refine ⟨ULift.{u} ℕ, fun b => V b.down, fun b => hVo _, ?_, ?_, fun b => ⟨_, hVsub _⟩⟩
  · apply Set.eq_univ_of_forall
    intro x
    have : x ∈ ⋃ i, V i := by rw [hVcov]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 this
    exact Set.mem_iUnion.2 ⟨⟨i⟩, hi⟩
  · exact hVlf.comp_injective ULift.down_injective

end OMA.P_mo_188642

open OMA.P_mo_188642 in
theorem OMA.solution : type_of% @OMA.S_mo_188642.main := by
  intro X _ Y _ _ _ g ι hg hι hc hinj hU hfin
  have hur := urysohnX g ι hg hι hc hinj hU hfin
  have hT1 : T1Space X := by
    refine ⟨fun x => ?_⟩
    rw [← isOpen_compl_iff]
    apply hfin
    intro n
    rw [Set.preimage_compl, isOpen_compl_iff]
    have hsub : (ι n ⁻¹' {x}).Subsingleton := fun a ha b hb => hinj n (by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at ha hb
      rw [ha, hb])
    exact hsub.isClosed
  have hN : NormalSpace X := by
    refine ⟨fun A B hA hB hd => ?_⟩
    obtain ⟨F, hF, F0, F1⟩ := hur A B hA hB hd
    refine ⟨F ⁻¹' Set.Iio (1 / 2), F ⁻¹' Set.Ioi (1 / 2), isOpen_Iio.preimage hF,
      isOpen_Ioi.preimage hF, fun x hx => ?_, fun x hx => ?_, ?_⟩
    · show F x < 1 / 2
      rw [F0 x hx]
      norm_num
    · show 1 / 2 < F x
      rw [F1 x hx]
      norm_num
    · exact Set.disjoint_left.2 fun x h1 h2 => lt_irrefl _ (lt_trans (show F x < 1 / 2 from h1) h2)
  have hT4 : T4Space X := {}
  have hS : SigmaCompactSpace X :=
    ⟨⟨fun n => Set.range (ι n), fun n => isCompact_range (hι n), hU⟩⟩
  have hP : ParacompactSpace X := paracompact_of_urysohn hur
  refine ⟨inferInstance, hN, hP, fun κ U hUo hUc => ?_⟩
  exact PartitionOfUnity.exists_isSubordinate isClosed_univ U hUo hUc.ge

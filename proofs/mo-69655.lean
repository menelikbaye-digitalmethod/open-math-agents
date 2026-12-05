import OMAStatements.S_mo_69655

open Set Function Topology

namespace OMA.Mo69655Proof

open OMA.S_mo_69655

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
variable {a b : Ordinal.{0}} {s t : Set X}

private theorem sigma_base (ha : a ≤ 1) : SigmaBorel a s ↔ IsOpen s := by
  rw [SigmaBorel, if_neg (not_lt_of_ge ha)]

private theorem sigma_union_form (ha : 1 < a) :
    SigmaBorel a s ↔
      ∃ f : ℕ → Set X, (∀ n, ∃ b : Set.Ioo 0 a, SigmaBorel b.1 (f n)ᶜ) ∧
        s = ⋃ n, f n := by
  rw [SigmaBorel, if_pos ha]

private theorem sigma_of_lower_compl (ha : 1 < a) (hb : 0 < b) (hba : b < a)
    (hs : SigmaBorel b sᶜ) : SigmaBorel a s := by
  refine (sigma_union_form ha).2 ⟨fun _ => s, fun _ => ⟨⟨b, hb, hba⟩, hs⟩, ?_⟩
  ext x
  simp only [mem_iUnion]
  exact ⟨fun h => ⟨0, h⟩, fun ⟨_, h⟩ => h⟩

private theorem sigma_empty (a : Ordinal.{0}) : SigmaBorel a (∅ : Set X) := by
  by_cases ha : 1 < a
  · exact sigma_of_lower_compl ha zero_lt_one ha
      ((sigma_base le_rfl).2 (by simp))
  · exact (sigma_base (le_of_not_gt ha)).2 isOpen_empty

private theorem sigma_compl_of_gdelta (ha : 1 < a) (hs : IsGδ s) : SigmaBorel a sᶜ := by
  obtain ⟨f, hf, rfl⟩ := hs.eq_iInter_nat
  refine (sigma_union_form ha).2 ⟨fun n => (f n)ᶜ, ?_, compl_iInter f⟩
  exact fun n => ⟨⟨1, zero_lt_one, ha⟩, by simpa using (sigma_base le_rfl).2 (hf n)⟩

private theorem sigma_mono [PerfectlyNormalSpace X] (hab : a ≤ b) (hs : SigmaBorel a s) :
    SigmaBorel b s := by
  by_cases hb : 1 < b
  · by_cases ha : 1 < a
    · obtain ⟨f, hf, hsf⟩ := (sigma_union_form ha).1 hs
      refine (sigma_union_form hb).2 ⟨f, ?_, hsf⟩
      intro n
      obtain ⟨c, hc⟩ := hf n
      exact ⟨⟨c.1, c.2.1, c.2.2.trans_le hab⟩, hc⟩
    · have hsOpen := (sigma_base (le_of_not_gt ha)).1 hs
      simpa using sigma_compl_of_gdelta hb hsOpen.isClosed_compl.isGδ
  · have hb' := le_of_not_gt hb
    exact (sigma_base hb').2 ((sigma_base (hab.trans hb')).1 hs)

private theorem sigma_preimage {f : Z → X} (hf : Continuous f) (hs : SigmaBorel a s) :
    SigmaBorel a (f ⁻¹' s) := by
  induction a using WellFoundedLT.induction generalizing s with
  | ind a ih =>
    by_cases ha : 1 < a
    · obtain ⟨g, hg, rfl⟩ := (sigma_union_form ha).1 hs
      refine (sigma_union_form ha).2 ⟨fun n => f ⁻¹' g n, ?_, preimage_iUnion⟩
      intro n
      obtain ⟨b, hb⟩ := hg n
      exact ⟨b, by simpa only [preimage_compl] using ih b.1 b.2.2 hb⟩
    · have ha' := le_of_not_gt ha
      exact (sigma_base ha').2 (hf.isOpen_preimage _ ((sigma_base ha').1 hs))

private theorem sigma_lift {f : Z → X} {s : Set Z} (hf : IsInducing f) (hs : SigmaBorel a s) :
    ∃ t : Set X, SigmaBorel a t ∧ f ⁻¹' t = s := by
  induction a using WellFoundedLT.induction generalizing s with
  | ind a ih =>
    by_cases ha : 1 < a
    · obtain ⟨g, hg, rfl⟩ := (sigma_union_form ha).1 hs
      choose b hb using hg
      choose k hk hpre using fun n => ih (b n).1 (b n).2.2 (hb n)
      refine ⟨⋃ n, (k n)ᶜ, (sigma_union_form ha).2 ⟨_, ?_, rfl⟩, ?_⟩
      · exact fun n => ⟨b n, by simpa using hk n⟩
      · simp [preimage_iUnion, preimage_compl, hpre]
    · have ha' := le_of_not_gt ha
      obtain ⟨t, ht, hpre⟩ := hf.isOpen_iff.1 ((sigma_base ha').1 hs)
      exact ⟨t, (sigma_base ha').2 ht, hpre⟩

private theorem sigma_iUnion {ι : Type*} [Countable ι] {f : ι → Set X}
    (hf : ∀ i, SigmaBorel a (f i)) : SigmaBorel a (⋃ i, f i) := by
  by_cases ha : 1 < a
  · cases isEmpty_or_nonempty ι with
    | inl h =>
      simpa using (sigma_empty (X := X) a)
    | inr h =>
      choose g hg heq using fun i => (sigma_union_form ha).1 (hf i)
      obtain ⟨p, hp⟩ := exists_surjective_nat (ι × ℕ)
      refine (sigma_union_form ha).2
        ⟨fun n => g (p n).1 (p n).2, fun n => hg (p n).1 (p n).2, ?_⟩
      rw [iUnion_congr_of_surjective (g := fun q => g q.1 q.2) p hp (fun _ => rfl),
        iUnion_prod']
      exact iUnion_congr heq
  · have ha' := le_of_not_gt ha
    exact (sigma_base ha').2 (isOpen_iUnion fun n => (sigma_base ha').1 (hf n))

private theorem sigma_union (hs : SigmaBorel a s) (ht : SigmaBorel a t) :
    SigmaBorel a (s ∪ t) := by
  have h : ∀ i : Bool, SigmaBorel a (if i then s else t) := by
    intro i
    cases i <;> simpa
  convert sigma_iUnion h using 1
  ext x
  simp [Bool.exists_bool, or_comm]

private theorem sigma_inter [PerfectlyNormalSpace X] (hs : SigmaBorel a s)
    (ht : SigmaBorel a t) : SigmaBorel a (s ∩ t) := by
  by_cases ha : 1 < a
  · obtain ⟨f, hf, rfl⟩ := (sigma_union_form ha).1 hs
    obtain ⟨g, hg, rfl⟩ := (sigma_union_form ha).1 ht
    rw [iUnion_inter]
    simp only [inter_iUnion]
    apply sigma_iUnion
    intro i
    apply sigma_iUnion
    intro j
    obtain ⟨c, hc⟩ := hf i
    obtain ⟨d, hd⟩ := hg j
    apply sigma_of_lower_compl (b := max c.1 d.1) ha
      (c.2.1.trans_le (le_max_left _ _)) (max_lt c.2.2 d.2.2)
    rw [compl_inter]
    exact sigma_union (sigma_mono (le_max_left _ _) hc) (sigma_mono (le_max_right _ _) hd)
  · have ha' := le_of_not_gt ha
    exact (sigma_base ha').2 (((sigma_base ha').1 hs).inter ((sigma_base ha').1 ht))

/-- For two additive sets covering the space, let the earliest lower-level piece
    containing a point determine which side of the partition receives it. -/
private theorem sigma_reduce_cover [PerfectlyNormalSpace X] (ha : 1 < a)
    (hs : SigmaBorel a s) (ht : SigmaBorel a t) (hst : s ∪ t = univ) :
    ∃ E : Set X, DeltaBorel a E ∧ E ⊆ s ∧ Eᶜ ⊆ t := by
  classical
  obtain ⟨f, hf, hsf⟩ := (sigma_union_form ha).1 hs
  obtain ⟨g, hg, htg⟩ := (sigma_union_form ha).1 ht
  let e := Equiv.natSumNatEquivNat
  let F (n : ℕ) : Set X := Sum.elim f g (e.symm n)
  let left (n : ℕ) : Prop := match e.symm n with
    | Sum.inl _ => True
    | Sum.inr _ => False
  have hF (n : ℕ) : ∃ c : Set.Ioo 0 a, SigmaBorel c.1 (F n)ᶜ := by
    cases h : e.symm n with
    | inl i => simpa [F, h] using hf i
    | inr j => simpa [F, h] using hg j
  have cover (x : X) : ∃ n, x ∈ F n := by
    have hx : x ∈ s ∪ t := hst.symm ▸ mem_univ x
    rcases hx with hx | hx
    · rw [hsf, mem_iUnion] at hx
      obtain ⟨i, hi⟩ := hx
      exact ⟨e (Sum.inl i), by simpa [F] using hi⟩
    · rw [htg, mem_iUnion] at hx
      obtain ⟨j, hj⟩ := hx
      exact ⟨e (Sum.inr j), by simpa [F] using hj⟩
  let first (x : X) : ℕ := Nat.find (cover x)
  let avoid (n : ℕ) : Set X := {x | ∀ m < n, x ∉ F m}
  have avoid_succ (n : ℕ) : avoid (n + 1) = avoid n ∩ (F n)ᶜ := by
    ext x
    change (∀ m < n + 1, x ∉ F m) ↔ (∀ m < n, x ∉ F m) ∧ x ∉ F n
    constructor
    · intro h
      exact ⟨fun m hm => h m (by omega), h n (by omega)⟩
    · rintro ⟨h, hn⟩ m hm
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | rfl
      · exact h m hlt
      · exact hn
  have avoid_sigma (n : ℕ) : SigmaBorel a (avoid n) := by
    induction n with
    | zero =>
      have heq : avoid 0 = univ := by ext x; simp [avoid]
      rw [heq]
      exact sigma_mono ha.le ((sigma_base le_rfl).2 isOpen_univ)
    | succ n ih =>
      obtain ⟨c, hc⟩ := hF n
      rw [avoid_succ]
      exact sigma_inter ih (sigma_mono c.2.2.le hc)
  have cell_sigma (n : ℕ) : SigmaBorel a (F n ∩ avoid n) := by
    obtain ⟨c, hc⟩ := hF n
    exact sigma_inter (sigma_of_lower_compl ha c.2.1 c.2.2 hc) (avoid_sigma n)
  have cell_iff (x : X) (n : ℕ) : x ∈ F n ∩ avoid n ↔ first x = n := by
    constructor
    · rintro ⟨hn, hbefore⟩
      exact le_antisymm (Nat.find_min' (cover x) hn)
        (le_of_not_gt fun hlt => hbefore (first x) hlt (Nat.find_spec (cover x)))
    · rintro rfl
      exact ⟨Nat.find_spec (cover x), fun _ hm => Nat.find_min (cover x) hm⟩
  have label_sigma (p : ℕ → Prop) : SigmaBorel a {x | p (first x)} := by
    have heq : {x | p (first x)} = ⋃ i : {n // p n}, F i ∩ avoid i := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, cell_iff]
      constructor
      · intro hx
        exact ⟨⟨first x, hx⟩, rfl⟩
      · rintro ⟨i, hi⟩
        rw [hi]
        exact i.2
    rw [heq]
    exact sigma_iUnion fun i => cell_sigma i
  refine ⟨{x | left (first x)}, ⟨label_sigma left, label_sigma fun n => ¬left n⟩, ?_, ?_⟩
  · intro x hx
    have hit : x ∈ F (first x) := Nat.find_spec (cover x)
    cases h : e.symm (first x) with
    | inl i =>
      rw [hsf]
      exact mem_iUnion_of_mem i (by simpa [F, h] using hit)
    | inr j => simp [left, h] at hx
  · intro x hx
    have hit : x ∈ F (first x) := Nat.find_spec (cover x)
    cases h : e.symm (first x) with
    | inl i => simp [left, h] at hx
    | inr j =>
      rw [htg]
      exact mem_iUnion_of_mem j (by simpa [F, h] using hit)

private theorem delta_lift_gdelta [PerfectlyNormalSpace X] {f : Z → X} {s : Set Z}
    (ha : 1 < a) (hf : IsInducing f) (hr : IsGδ (range f)) (hs : DeltaBorel a s) :
    ∃ E : Set X, DeltaBorel a E ∧ f ⁻¹' E = s := by
  obtain ⟨A, hA, hpreA⟩ := sigma_lift hf hs.1
  obtain ⟨B, hB, hpreB⟩ := sigma_lift hf hs.2
  have hcover : (A ∪ (range f)ᶜ) ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ range f
    · obtain ⟨z, rfl⟩ := hx
      by_cases hz : z ∈ s
      · left
        left
        change z ∈ f ⁻¹' A
        rwa [hpreA]
      · right
        change z ∈ f ⁻¹' B
        rwa [hpreB]
    · exact Or.inl (Or.inr hx)
  obtain ⟨E, hE, hEA, hEB⟩ :=
    sigma_reduce_cover ha (sigma_union hA (sigma_compl_of_gdelta ha hr)) hB hcover
  refine ⟨E, hE, ?_⟩
  ext z
  constructor
  · intro hz
    have hzA : z ∈ f ⁻¹' A := (hEA hz).resolve_right (fun hn => hn ⟨z, rfl⟩)
    rwa [hpreA] at hzA
  · intro hz
    by_contra hn
    have hzB : z ∈ f ⁻¹' B := hEB hn
    rw [hpreB] at hzB
    exact hzB hz

private abbrev CantorGrid := ℕ → ℕ → Bool

/-- The codes use exactly one true entry in each row. -/
private def oneHot : Set CantorGrid := {c | ∀ n : ℕ, ∃! k : ℕ, c n k = true}

private theorem grid_open (n k : ℕ) : IsOpen {c : CantorGrid | c n k = true} := by
  have hr : Continuous (fun c : CantorGrid => c n) := continuous_apply n
  have hk : Continuous (fun r : ℕ → Bool => r k) := continuous_apply k
  change IsOpen ((fun c : CantorGrid => c n k) ⁻¹' ({true} : Set Bool))
  exact (hk.comp hr).isOpen_preimage _ (isOpen_discrete _)

private theorem oneHot_gdelta : IsGδ oneHot := by
  have hexists (n : ℕ) : IsOpen {c : CantorGrid | ∃ k : ℕ, c n k = true} := by
    convert isOpen_iUnion (grid_open n) using 1
    ext c
    simp
  have hunique (n : ℕ) :
      IsClosed {c : CantorGrid | ∀ i j : ℕ, c n i = true → c n j = true → i = j} := by
    have heq : {c : CantorGrid | ∀ i j : ℕ, c n i = true → c n j = true → i = j} =
        ⋂ (i : ℕ) (j : ℕ), {c : CantorGrid | c n i = true → c n j = true → i = j} := by
      ext c
      simp
    rw [heq]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · have hEq : {c : CantorGrid | c n i = true → c n j = true → i = j} =
          ({c : CantorGrid | c n i = true} ∩ {c : CantorGrid | c n j = true})ᶜ := by
        ext c
        simp only [mem_ofPred_eq, mem_compl_iff, mem_inter_iff, hij]
        tauto
      rw [hEq]
      exact ((grid_open n i).inter (grid_open n j)).isClosed_compl
  have heq : oneHot =
      ⋂ n : ℕ, {c : CantorGrid | ∃ k : ℕ, c n k = true} ∩
        {c : CantorGrid | ∀ i j : ℕ, c n i = true → c n j = true → i = j} := by
    ext c
    simp only [oneHot, mem_ofPred_eq, mem_iInter, mem_inter_iff]
    constructor
    · intro h n
      exact ⟨(h n).exists, fun _ _ hi hj => (h n).unique hi hj⟩
    · intro h n
      obtain ⟨k, hk⟩ := (h n).1
      exact ⟨k, hk, fun j hj => (h n).2 j k hj hk⟩
  rw [heq]
  exact IsGδ.iInter fun n => (hexists n).isGδ.inter (hunique n).isGδ

private noncomputable def decode (c : oneHot) (n : ℕ) : ℕ :=
  (c.property n).exists.choose

private theorem decode_eq (c : oneHot) (n k : ℕ) :
    decode c n = k ↔ c.val n k = true := by
  have h : c.val n (decode c n) = true := (c.property n).exists.choose_spec
  exact ⟨fun e => e ▸ h, fun hk => (c.property n).unique h hk⟩

private theorem decode_continuous : Continuous decode := by
  apply continuous_pi
  intro n
  rw [continuous_def]
  intro s _
  have heq : ((fun c : oneHot => decode c n) ⁻¹' s) =
      ⋃ k : s, Subtype.val ⁻¹' {c : CantorGrid | c n k.val = true} := by
    ext c
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, ← decode_eq]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨k, hk⟩ => hk.symm ▸ k.property⟩
  rw [heq]
  exact isOpen_iUnion fun k => (grid_open n k.val).preimage continuous_subtype_val

private theorem decode_surjective : Surjective decode := by
  intro p
  let c : oneHot :=
    ⟨fun n k => decide (k = p n), fun n => ⟨p n, by simp, by simp⟩⟩
  exact ⟨c, funext fun n => (decode_eq c n (p n)).2 (by simp [c])⟩

private theorem gdelta_image [PerfectlyNormalSpace X] {f : Z → X} {s : Set Z}
    (hf : IsClosedEmbedding f) (hs : IsGδ s) : IsGδ (f '' s) := by
  obtain ⟨g, hgo, hsg⟩ := hs.eq_iInter_nat
  choose k hko hkg using fun n => hf.isInducing.isOpen_iff.1 (hgo n)
  have heq : s = f ⁻¹' (⋂ n, k n) := by simp [hsg, preimage_iInter, hkg]
  rw [heq, image_preimage_eq_inter_range]
  exact (IsGδ.iInter_of_isOpen hko).inter hf.isClosed_range.isGδ

/-- Restrict the diagonal to a G-delta copy of the coding space, then extend it
    within the same ambiguous class before applying universality. -/
private theorem no_delta_universal [PolishSpace X] [Uncountable X] [PolishSpace Z]
    (ha : 1 < a) : ¬ ∃ U : Set (Z × X), DeltaUniversal a U := by
  classical
  rintro ⟨U, hU, hUniversal⟩
  have hempty : DeltaBorel a (∅ : Set X) :=
    ⟨sigma_empty a, by simpa using sigma_mono ha.le ((sigma_base le_rfl).2
      (isOpen_univ : IsOpen (univ : Set X)))⟩
  obtain ⟨z, _⟩ := hUniversal ∅ hempty
  have : Nonempty Z := ⟨z⟩
  obtain ⟨q, hq, hqSurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective Z
  obtain ⟨j, _, hj, hjInj⟩ := (isClosed_univ : IsClosed (univ : Set X))
    |>.exists_nat_bool_injection_of_not_countable not_countable_univ
  let e : CantorGrid → X := j ∘ cantorSpaceHomeomorphNatToCantorSpace.symm
  have he : IsClosedEmbedding e :=
    (hj.isClosedEmbedding hjInj).comp cantorSpaceHomeomorphNatToCantorSpace.symm.isClosedEmbedding
  let f : oneHot → X := e ∘ Subtype.val
  have hf : IsEmbedding f := he.isEmbedding.comp IsEmbedding.subtypeVal
  have hRange : IsGδ (range f) := by
    have heq : range f = e '' oneHot := by
      ext x
      exact ⟨fun ⟨c, hc⟩ => ⟨c.val, c.property, hc⟩,
        fun ⟨c, hc, hec⟩ => ⟨⟨c, hc⟩, hec⟩⟩
    rw [heq]
    exact gdelta_image he oneHot_gdelta
  let param : oneHot → Z := q ∘ decode
  have hParam : Surjective param := hqSurj.comp decode_surjective
  let diagonal (c : oneHot) : Z × X := (param c, f c)
  have hDiagonal : Continuous diagonal := (hq.comp decode_continuous).prodMk hf.continuous
  let D : Set oneHot := diagonal ⁻¹' Uᶜ
  have hD : DeltaBorel a D := by
    refine ⟨sigma_preimage hDiagonal hU.2, ?_⟩
    simpa only [D, ← preimage_compl, compl_compl] using sigma_preimage hDiagonal hU.1
  obtain ⟨S, hS, hpre⟩ := delta_lift_gdelta ha hf.isInducing hRange hD
  obtain ⟨y, hy⟩ := hUniversal S hS
  obtain ⟨c, rfl⟩ := hParam y
  have hcontra : diagonal c ∈ U ↔ diagonal c ∉ U := calc
    diagonal c ∈ U ↔ f c ∈ S := by rw [hy]; rfl
    _ ↔ c ∈ D := by change c ∈ f ⁻¹' S ↔ _; rw [hpre]
    _ ↔ diagonal c ∉ U := Iff.rfl
  by_cases hc : diagonal c ∈ U
  · exact (hcontra.1 hc) hc
  · exact hc (hcontra.2 hc)

end OMA.Mo69655Proof

theorem OMA.solution : type_of% @OMA.S_mo_69655.main := by
  intro X _ _ _ Y _ _ a ha _
  exact OMA.Mo69655Proof.no_delta_universal ha

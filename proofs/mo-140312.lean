import OMAStatements.S_mo_140312

-- Problem: Linearly Lindelöf spaces with Lindelöf degree of uncountable cofinality
-- Upstream: formal-conjectures statements/mo-140312.lean:0 (declaration OMA.S_mo_140312.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Cardinal Ordinal Set

namespace OMA.Mo140312

-- The points of a component are the subsets of its coordinate set of size below the cutoff.
def Support (k : Cardinal.{0}) := {s : Set k.out // Cardinal.mk s < k}

def basic {k : Cardinal.{0}} (F : Finset k.out) : Set (Support k) :=
  {x | ∀ d ∈ F, d ∉ x.val}

def LocallyBasic {k : Cardinal.{0}} (V : Set (Support k)) : Prop :=
  ∀ x ∈ V, ∃ F : Finset k.out, x ∈ basic F ∧ basic F ⊆ V

theorem basic_downward {k : Cardinal.{0}} {F : Finset k.out}
    {x y : Support k} (hxy : x.val ⊆ y.val) (hy : y ∈ basic F) : x ∈ basic F :=
  fun d hd hdx => hy d hd (hxy hdx)

theorem locallyBasic_downward {k : Cardinal.{0}} {V : Set (Support k)}
    (hV : LocallyBasic V) {x y : Support k} (hxy : x.val ⊆ y.val) (hy : y ∈ V) :
    x ∈ V := by
  obtain ⟨F, hyF, hF⟩ := hV y hy
  exact hF (basic_downward hxy hyF)

theorem basic_inter {k : Cardinal.{0}} [DecidableEq k.out] (F G : Finset k.out) :
    basic (F ∪ G) = (basic F ∩ basic G : Set (Support k)) := by
  ext x
  constructor
  · intro h
    exact ⟨fun d hd => h d (Finset.mem_union_left _ hd),
      fun d hd => h d (Finset.mem_union_right _ hd)⟩
  · intro h d hd
    rcases Finset.mem_union.mp hd with hF | hG
    · exact h.1 d hF
    · exact h.2 d hG

def Covers {Y D : Type} (C : Set (Set Y)) (f : D → Y) : Prop :=
  ∀ x, ∃ U ∈ C, f x ∈ U

-- Choose a cover member for each basic open set that lies inside some member.
theorem thinCover {Y : Type} {k : Cardinal.{0}} (hk : ℵ₀ ≤ k)
    {C : Set (Set Y)} {f : Support k → Y} (hC : Covers C f)
    (hopen : ∀ U ∈ C, LocallyBasic (f ⁻¹' U)) :
    ∃ S ⊆ C, Covers S f ∧ Cardinal.mk S ≤ k := by
  classical
  let B : Set (Finset k.out) := {F | ∃ U ∈ C, basic F ⊆ f ⁻¹' U}
  have hex (F : B) : ∃ U ∈ C, basic F.val ⊆ f ⁻¹' U := F.property
  choose U hUC hUF using hex
  refine ⟨Set.range U, ?_, ?_, ?_⟩
  · rintro _ ⟨F, rfl⟩
    exact hUC F
  · intro x
    obtain ⟨V, hVC, hxV⟩ := hC x
    obtain ⟨F, hxF, hFV⟩ := hopen V hVC x hxV
    let b : B := ⟨F, V, hVC, hFV⟩
    exact ⟨U b, ⟨b, rfl⟩, hUF b hxF⟩
  · have : Infinite k.out := Cardinal.aleph0_le_mk_iff.mp (by simpa using hk)
    calc
      Cardinal.mk (Set.range U) ≤ Cardinal.mk B := Cardinal.mk_range_le
      _ ≤ Cardinal.mk (Finset k.out) :=
        Cardinal.mk_le_of_injective (f := Subtype.val) Subtype.val_injective
      _ = k := by rw [Cardinal.mk_finset_of_infinite, Cardinal.mk_out]

-- A smaller cover has a member containing every point at each fixed stage.
theorem countableSubcover {Y : Type} {k : Cardinal.{0}} (hk : ℵ₀ ≤ k)
    (b : ℕ → Cardinal.{0}) (hb : ∀ n, b n < k)
    (hcofinal : ∀ a < k, ∃ n, a ≤ b n)
    {C : Set (Set Y)} {f : Support k → Y} (hC : Covers C f)
    (hopen : ∀ U ∈ C, LocallyBasic (f ⁻¹' U)) (hsize : Cardinal.mk C < k) :
    ∃ S ⊆ C, Covers S f ∧ Cardinal.mk S ≤ ℵ₀ := by
  classical
  have hex (n : ℕ) : ∃ U ∈ C, ∀ x : Support k, Cardinal.mk x.val ≤ b n → f x ∈ U := by
    by_contra! h
    have hw (U : C) : ∃ x : Support k, Cardinal.mk x.val ≤ b n ∧ f x ∉ U.val :=
      h U.val U.property
    choose x hxb hxU using hw
    have hsmall : Cardinal.mk (⋃ U : C, (x U).val) < k := by
      refine (Cardinal.mk_iUnion_le _).trans_lt ?_
      apply Cardinal.mul_lt_of_lt hk hsize
      exact (ciSup_le' hxb).trans_lt (hb n)
    let z : Support k := ⟨⋃ U : C, (x U).val, hsmall⟩
    obtain ⟨U, hUC, hzU⟩ := hC z
    have hsub : (x ⟨U, hUC⟩).val ⊆ z.val := Set.subset_iUnion (fun V : C => (x V).val) ⟨U, hUC⟩
    exact hxU ⟨U, hUC⟩ (locallyBasic_downward (hopen U hUC) hsub hzU)
  choose U hUC hUx using hex
  refine ⟨Set.range U, ?_, ?_, Cardinal.mk_range_le.trans_eq Cardinal.mk_nat⟩
  · rintro _ ⟨n, rfl⟩
    exact hUC n
  · intro x
    obtain ⟨n, hn⟩ := hcofinal _ x.property
    exact ⟨U n, ⟨n, rfl⟩, hUx n x hn⟩

theorem componentCover {Y : Type} {k : Cardinal.{0}} (hk : ℵ₀ ≤ k)
    (hcf : k.ord.cof ≤ ℵ₀) (b : ℕ → Cardinal.{0}) (hb : ∀ n, b n < k)
    (hcofinal : ∀ a < k, ∃ n, a ≤ b n)
    {C : Set (Set Y)} {f : Support k → Y} (hC : Covers C f)
    (hopen : ∀ U ∈ C, LocallyBasic (f ⁻¹' U)) :
    ∃ S ⊆ C, Covers S f ∧ Cardinal.mk S ≤ k ∧ (Cardinal.mk S).ord.cof ≤ ℵ₀ := by
  obtain ⟨S, hSC, hc, hn⟩ := thinCover hk hC hopen
  rcases hn.lt_or_eq with hn | hn
  · obtain ⟨T, hTS, hTc, hT⟩ :=
      countableSubcover hk b hb hcofinal hc (fun U hU => hopen U (hSC hU)) hn
    exact ⟨T, hTS.trans hSC, hTc, hT.trans hk, (Ordinal.cof_ord_le _).trans hT⟩
  · exact ⟨S, hSC, hc, hn.le, hn.symm ▸ hcf⟩

-- Use a small representative of the ordinal below which the component ranks range.
abbrev Index := (ω₁ : Ordinal.{0}).ToType

noncomputable def rank (i : Index) : Ordinal.{0} := (Ordinal.ToType.mk.symm i).val

theorem rank_lt (i : Index) : rank i < ω₁ := (Ordinal.ToType.mk.symm i).property

@[simp] theorem rank_mk (o : Set.Iio (ω₁ : Ordinal.{0})) :
    rank (Ordinal.ToType.mk o) = o.val := by simp [rank]

noncomputable def degree : Cardinal.{0} := Cardinal.aleph ω₁

noncomputable def cutoff (i : Index) : Cardinal.{0} := Cardinal.aleph (rank i + ω)

noncomputable def stage (i : Index) (n : ℕ) : Cardinal.{0} := Cardinal.aleph (rank i + n)

theorem cutoff_ge (i : Index) : ℵ₀ ≤ cutoff i := Cardinal.aleph0_le_aleph _

theorem cutoff_lt (i : Index) : cutoff i < degree := by
  have hi : (rank i).card ≤ ℵ₀ :=
    Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp (rank_lt i))
  apply Cardinal.aleph_lt_aleph.mpr
  apply Cardinal.lt_omega_iff_card_lt.mpr
  rw [Ordinal.card_add, Ordinal.card_omega0, Cardinal.add_eq_max' le_rfl, max_eq_right hi]
  exact Cardinal.aleph0_lt_aleph_one

theorem stage_lt (i : Index) (n : ℕ) : stage i n < cutoff i :=
  Cardinal.aleph_lt_aleph.mpr ((Ordinal.isNormal_add_right (rank i)).strictMono (Ordinal.natCast_lt_omega0 n))

theorem stage_cofinal (i : Index) (a : Cardinal.{0}) (ha : a < cutoff i) :
    ∃ n, a ≤ stage i n := by
  rcases le_or_gt ℵ₀ a with h | h
  · obtain ⟨o, rfl⟩ := Cardinal.mem_range_aleph_iff.mpr h
    have ho : o < rank i + ω := Cardinal.aleph_lt_aleph.mp ha
    rw [← Ordinal.iSup_natCast, Ordinal.add_iSup] at ho
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp ho
    exact ⟨n, Cardinal.aleph_le_aleph.mpr hn.le⟩
  · exact ⟨0, h.le.trans (Cardinal.aleph0_le_aleph _)⟩

theorem cutoff_cof (i : Index) : (cutoff i).ord.cof ≤ ℵ₀ := by
  rw [cutoff, Cardinal.ord_aleph,
    Ordinal.cof_omega (Ordinal.isSuccLimit_add _ Ordinal.isSuccLimit_omega0),
    Ordinal.cof_add _ Ordinal.omega0_ne_zero, Ordinal.cof_omega0]

theorem degree_ge : ℵ₀ ≤ degree := Cardinal.aleph0_le_aleph _

theorem cutoff_cofinal (a : Cardinal.{0}) (ha : a < degree) : ∃ i, a < cutoff i := by
  have hlt (o : Ordinal.{0}) : Cardinal.aleph o < Cardinal.aleph (o + ω) :=
    Cardinal.aleph_lt_aleph.mpr (lt_add_of_pos_right _ Ordinal.omega0_pos)
  rcases le_or_gt ℵ₀ a with h | h
  · obtain ⟨o, rfl⟩ := Cardinal.mem_range_aleph_iff.mpr h
    refine ⟨Ordinal.ToType.mk ⟨o, Cardinal.aleph_lt_aleph.mp ha⟩, ?_⟩
    rw [cutoff, rank_mk]
    exact hlt o
  · let i : Index := Ordinal.ToType.mk ⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one⟩
    exact ⟨i, h.trans_le (cutoff_ge i)⟩

theorem degree_cof : ℵ₀ < degree.ord.cof := by
  rw [degree, Cardinal.ord_aleph, Ordinal.cof_omega (Cardinal.isSuccLimit_omega 1),
    Cardinal.cof_omega_one]
  exact Cardinal.aleph0_lt_aleph_one

def Space := Option (Σ i : Index, Support (cutoff i))

def point (i : Index) (x : Support (cutoff i)) : Space := some ⟨i, x⟩

theorem point_injective (i : Index) : Function.Injective (point i) := by
  intro x y h
  exact eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj h)).2

theorem index_eq_of_point_eq {i j : Index} {x : Support (cutoff i)}
    {y : Support (cutoff j)} (h : point i x = point j y) : i = j :=
  congrArg Sigma.fst (Option.some.inj h)

-- A neighborhood of none contains every point in all but finitely many components.
instance spaceTopology : TopologicalSpace Space where
  IsOpen U := (∀ i : Index, LocallyBasic (point i ⁻¹' U)) ∧
    (none ∈ U → ∃ F : Finset Index, ∀ i ∉ F, ∀ x, point i x ∈ U)
  isOpen_univ := by
    constructor
    · intro i x _
      exact ⟨∅, by simp [basic], fun _ _ => Set.mem_univ _⟩
    · exact fun _ => ⟨∅, fun _ _ _ => Set.mem_univ _⟩
  isOpen_inter U V hU hV := by
    classical
    constructor
    · intro i x hx
      obtain ⟨F, hxF, hFU⟩ := hU.1 i x hx.1
      obtain ⟨G, hxG, hGV⟩ := hV.1 i x hx.2
      refine ⟨F ∪ G, ?_, ?_⟩
      · rw [basic_inter]
        exact ⟨hxF, hxG⟩
      · rw [basic_inter]
        exact fun _ hy => ⟨hFU hy.1, hGV hy.2⟩
    · intro h
      obtain ⟨F, hF⟩ := hU.2 h.1
      obtain ⟨G, hG⟩ := hV.2 h.2
      refine ⟨F ∪ G, fun i hi x => ⟨?_, ?_⟩⟩
      · exact hF i (fun h => hi (Finset.mem_union.mpr (Or.inl h))) x
      · exact hG i (fun h => hi (Finset.mem_union.mpr (Or.inr h))) x
  isOpen_sUnion C hC := by
    constructor
    · intro i x hx
      obtain ⟨U, hUC, hxU⟩ := Set.mem_sUnion.mp hx
      obtain ⟨F, hxF, hFU⟩ := (hC U hUC).1 i x hxU
      exact ⟨F, hxF, fun _ hy => Set.mem_sUnion.mpr ⟨U, hUC, hFU hy⟩⟩
    · intro h
      obtain ⟨U, hUC, hnU⟩ := Set.mem_sUnion.mp h
      obtain ⟨F, hF⟩ := (hC U hUC).2 hnU
      exact ⟨F, fun i hi x => Set.mem_sUnion.mpr ⟨U, hUC, hF i hi x⟩⟩

theorem mk_union_cof {Y : Type} {S T : Set Y}
    (hS : (Cardinal.mk S).ord.cof ≤ ℵ₀) (hT : (Cardinal.mk T).ord.cof ≤ ℵ₀) :
    (Cardinal.mk (S ∪ T : Set Y)).ord.cof ≤ ℵ₀ := by
  by_cases h : ℵ₀ ≤ max (Cardinal.mk S) (Cardinal.mk T)
  · have hadd : Cardinal.mk S + Cardinal.mk T = max (Cardinal.mk S) (Cardinal.mk T) := by
      rcases le_total (Cardinal.mk S) (Cardinal.mk T) with hs | ht
      · rw [max_eq_right hs] at h
        exact Cardinal.add_eq_max' h
      · rw [max_eq_left ht] at h
        exact Cardinal.add_eq_max h
    have heq : Cardinal.mk (S ∪ T : Set Y) = max (Cardinal.mk S) (Cardinal.mk T) :=
      ((Cardinal.mk_union_le S T).trans_eq hadd).antisymm
        (max_le (Cardinal.mk_le_mk_of_subset Set.subset_union_left)
          (Cardinal.mk_le_mk_of_subset Set.subset_union_right))
    rw [heq]
    rcases le_total (Cardinal.mk S) (Cardinal.mk T) with hs | ht
    · simpa only [max_eq_right hs] using hT
    · simpa only [max_eq_left ht] using hS
  · apply (Ordinal.cof_ord_le _).trans
    apply (Cardinal.mk_union_le S T).trans
    have hh := (not_le.mp h).le
    simpa only [Cardinal.add_eq_self (le_refl ℵ₀)] using
      add_le_add ((le_max_left _ _).trans hh) ((le_max_right _ _).trans hh)

theorem mk_union_bound {Y : Type} {S T : Set Y} {a : Cardinal.{0}} (ha : ℵ₀ ≤ a)
    (hS : Cardinal.mk S ≤ a) (hT : Cardinal.mk T ≤ a) :
    Cardinal.mk (S ∪ T : Set Y) ≤ a :=
  (Cardinal.mk_union_le S T).trans ((add_le_add hS hT).trans_eq (Cardinal.add_eq_self ha))

theorem covers_id_iff {Y : Type} {C : Set (Set Y)} : Covers C (id : Y → Y) ↔ ⋃₀ C = Set.univ := by
  simp only [Covers, id_eq, eq_univ_iff_forall, mem_sUnion]

theorem spaceCover {C : Set (Set Space)} (hopen : ∀ U ∈ C, IsOpen U)
    (hC : Covers C (id : Space → Space)) :
    ∃ S ⊆ C, Covers S (id : Space → Space) ∧ Cardinal.mk S ≤ degree ∧
      (Cardinal.mk S).ord.cof ≤ ℵ₀ := by
  classical
  obtain ⟨U, hUC, hnU⟩ := hC none
  have hopenU : IsOpen U := hopen U hUC
  obtain ⟨F, hF⟩ := hopenU.2 hnU
  have hcomponent (i : Index) :
      ∃ S ⊆ C, Covers S (point i) ∧ Cardinal.mk S ≤ degree ∧
        (Cardinal.mk S).ord.cof ≤ ℵ₀ := by
    have hlocal (V : Set Space) (hVC : V ∈ C) : LocallyBasic (point i ⁻¹' V) :=
      (hopen V hVC).1 i
    obtain ⟨S, hSC, hcov, hcard, hcof⟩ :=
      componentCover (cutoff_ge i) (cutoff_cof i) (stage i) (stage_lt i) (stage_cofinal i)
        (fun x => hC (point i x)) hlocal
    exact ⟨S, hSC, hcov, hcard.trans (cutoff_lt i).le, hcof⟩
  have hfinite (G : Finset Index) :
      ∃ S ⊆ C, (∀ i ∈ G, Covers S (point i)) ∧ Cardinal.mk S ≤ degree ∧
        (Cardinal.mk S).ord.cof ≤ ℵ₀ := by
    induction G using Finset.induction_on with
    | empty =>
      refine ⟨∅, Set.empty_subset _, by simp, ?_, ?_⟩
      · simp
      · exact (Ordinal.cof_ord_le _).trans (by simp)
    | @insert i G hi ih =>
      obtain ⟨S, hSC, hSG, hS, hScof⟩ := ih
      obtain ⟨T, hTC, hTi, hT, hTcof⟩ := hcomponent i
      refine ⟨S ∪ T, Set.union_subset hSC hTC, ?_,
        mk_union_bound degree_ge hS hT, mk_union_cof hScof hTcof⟩
      intro j hj x
      rcases Finset.mem_insert.mp hj with rfl | hj
      · obtain ⟨V, hVT, hxV⟩ := hTi x
        exact ⟨V, Or.inr hVT, hxV⟩
      · obtain ⟨V, hVS, hxV⟩ := hSG j hj x
        exact ⟨V, Or.inl hVS, hxV⟩
  obtain ⟨S, hSC, hSF, hS, hScof⟩ := hfinite F
  have hsingle : Cardinal.mk ({U} : Set (Set Space)) ≤ ℵ₀ := by simp
  refine ⟨S ∪ {U}, Set.union_subset hSC (Set.singleton_subset_iff.mpr hUC), ?_,
    mk_union_bound degree_ge hS (hsingle.trans degree_ge),
    mk_union_cof hScof ((Ordinal.cof_ord_le _).trans hsingle)⟩
  intro p
  rcases p with _ | ⟨i, x⟩
  · exact ⟨U, Or.inr rfl, hnU⟩
  · by_cases hi : i ∈ F
    · obtain ⟨V, hVS, hxV⟩ := hSF i hi x
      exact ⟨V, Or.inl hVS, hxV⟩
    · exact ⟨U, Or.inr rfl, hF i hi x⟩

def outside (i : Index) : Set Space := (Set.range (point i))ᶜ

def missing (i : Index) (d : (cutoff i).out) : Set Space :=
  point i '' basic {d}

theorem not_mem_outside (i : Index) (x : Support (cutoff i)) : point i x ∉ outside i :=
  fun h => h ⟨x, rfl⟩

theorem mem_outside_of_ne {i j : Index} (h : j ≠ i) (x : Support (cutoff j)) :
    point j x ∈ outside i := by
  rintro ⟨y, hxy⟩
  exact h (index_eq_of_point_eq hxy.symm)

theorem point_mem_missing (i : Index) (x : Support (cutoff i)) (d : (cutoff i).out) :
    point i x ∈ missing i d ↔ d ∉ x.val := by
  change point i x ∈ point i '' basic {d} ↔ _
  constructor
  · rintro ⟨y, hy, he⟩
    have h := point_injective i he
    subst y
    simpa [basic] using hy
  · intro h
    exact ⟨x, by simpa [basic] using h, rfl⟩

theorem missing_subset_fiber (i : Index) (d : (cutoff i).out) :
    missing i d ⊆ Set.range (point i) := by
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

theorem open_outside (i : Index) : IsOpen (outside i) := by
  classical
  constructor
  · intro j x hx
    have hji : j ≠ i := by
      intro h
      subst j
      exact not_mem_outside i x hx
    exact ⟨∅, by simp [basic], fun y _ => mem_outside_of_ne hji y⟩
  · intro _
    exact ⟨{i}, fun j hj x => mem_outside_of_ne (by simpa using hj) x⟩

theorem open_missing (i : Index) (d : (cutoff i).out) : IsOpen (missing i d) := by
  constructor
  · intro j x hx
    have hex : point j x ∈ Set.range (point i) := missing_subset_fiber i d hx
    obtain ⟨y, hy⟩ := hex
    have hij := index_eq_of_point_eq hy
    subst j
    have hx' := (point_mem_missing i x d).mp hx
    exact ⟨{d}, by simpa [basic] using hx', fun z hz =>
      (point_mem_missing i z d).mpr (by simpa [basic] using hz)⟩
  · intro h
    obtain ⟨x, hx⟩ := missing_subset_fiber i d h
    cases hx

theorem missing_injective (i : Index) : Function.Injective (missing i) := by
  intro d e h
  by_contra hne
  let x : Support (cutoff i) := ⟨{d}, by
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_lt_aleph0.trans_le (cutoff_ge i)⟩
  have hx : point i x ∈ missing i e := (point_mem_missing i x e).mpr (by
    change e ∉ ({d} : Set (cutoff i).out)
    simpa using Ne.symm hne)
  rw [← h] at hx
  exact (point_mem_missing i x d).mp hx (Set.mem_singleton d)

def witnessCover (i : Index) : Set (Set Space) := insert (outside i) (Set.range (missing i))

theorem witnessCover_open (i : Index) : ∀ U ∈ witnessCover i, IsOpen U := by
  intro U hU
  rcases Set.mem_insert_iff.mp hU with rfl | ⟨d, rfl⟩
  · exact open_outside i
  · exact open_missing i d

theorem witnessCover_covers (i : Index) : Covers (witnessCover i) (id : Space → Space) := by
  intro p
  by_cases hp : p ∈ outside i
  · exact ⟨outside i, Set.mem_insert _ _, hp⟩
  · have hr : p ∈ Set.range (point i) := by simpa [outside] using hp
    obtain ⟨x, rfl⟩ := hr
    have hcoord : ∃ d, d ∉ x.val := by
      by_contra! h
      have heq : x.val = Set.univ := Set.eq_univ_of_forall h
      have hsmall := x.property
      rw [heq, Cardinal.mk_univ, Cardinal.mk_out] at hsmall
      exact (lt_irrefl _) hsmall
    obtain ⟨d, hd⟩ := hcoord
    exact ⟨missing i d, Set.mem_insert_of_mem _ ⟨d, rfl⟩,
      (point_mem_missing i x d).mpr hd⟩

-- The coordinates used by a subcover must exhaust the coordinate set.
theorem witnessCover_lower (i : Index) {S : Set (Set Space)} (hS : S ⊆ witnessCover i)
    (hcov : Covers S (id : Space → Space)) : cutoff i ≤ Cardinal.mk S := by
  by_contra! hsmall
  let A : Set (cutoff i).out := {d | missing i d ∈ S}
  let g (d : A) : S := ⟨missing i d.val, d.property⟩
  have hg : Function.Injective g := by
    intro d e h
    exact Subtype.ext (missing_injective i (congrArg Subtype.val h))
  let x : Support (cutoff i) := ⟨A, (Cardinal.mk_le_of_injective hg).trans_lt hsmall⟩
  obtain ⟨U, hUS, hxU⟩ := hcov (point i x)
  rcases Set.mem_insert_iff.mp (hS hUS) with rfl | ⟨d, rfl⟩
  · exact not_mem_outside i x hxU
  · exact (point_mem_missing i x d).mp hxU hUS

theorem degree_eq : sInf {k : Cardinal.{0} |
    ∀ C : Set (Set Space), (∀ U ∈ C, IsOpen U) → ⋃₀ C = Set.univ →
      ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ Cardinal.mk S ≤ k} = degree := by
  let bounds : Set Cardinal.{0} := {k |
    ∀ C : Set (Set Space), (∀ U ∈ C, IsOpen U) → ⋃₀ C = Set.univ →
      ∃ S ⊆ C, ⋃₀ S = Set.univ ∧ Cardinal.mk S ≤ k}
  change sInf bounds = degree
  have hdegree : degree ∈ bounds := by
    intro C hopen hC
    obtain ⟨S, hSC, hcov, hcard, _⟩ := spaceCover hopen (covers_id_iff.mpr hC)
    exact ⟨S, hSC, covers_id_iff.mp hcov, hcard⟩
  refine (csInf_le (OrderBot.bddBelow bounds) hdegree).antisymm ?_
  apply le_csInf ⟨degree, hdegree⟩
  intro k hk
  by_contra! hlt
  obtain ⟨i, hi⟩ := cutoff_cofinal k hlt
  obtain ⟨S, hS, hcov, hcard⟩ :=
    hk (witnessCover i) (witnessCover_open i) (covers_id_iff.mp (witnessCover_covers i))
  exact hi.not_ge ((witnessCover_lower i hS (covers_id_iff.mpr hcov)).trans hcard)

end OMA.Mo140312

open OMA.Mo140312

theorem OMA.solution : type_of% @OMA.S_mo_140312.main := by
  refine ⟨Space, spaceTopology, ?_, ?_⟩
  · intro C hopen hC
    obtain ⟨S, hS, hcov, _, hcof⟩ := spaceCover hopen (covers_id_iff.mpr hC)
    exact ⟨S, hS, covers_id_iff.mp hcov, hcof⟩
  · rw [degree_eq]
    exact degree_cof

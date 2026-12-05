import OMAStatements.S_mo_97844

namespace ZetaLattice

open Set Finset OMA.S_mo_97844

variable {D : Type} [DistribLattice D] [BoundedOrder D]

instance intervalDistrib (a : D) : DistribLattice (Iic a) :=
  { (inferInstance : Lattice (Iic a)) with le_sup_inf := fun _ _ _ => le_sup_inf }

def pairIso {a b : D} (h : IsCompl a b) : D ≃o Iic a × Iic b where
  toFun x := (⟨x ⊓ a, inf_le_right⟩, ⟨x ⊓ b, inf_le_right⟩)
  invFun f := f.1.val ⊔ f.2.val
  left_inv x := by
    change (x ⊓ a) ⊔ (x ⊓ b) = x
    rw [← inf_sup_left, h.sup_eq_top, inf_top_eq]
  right_inv f := by
    apply Prod.ext <;> apply Subtype.ext
    · change (f.1.val ⊔ f.2.val) ⊓ a = f.1.val
      rw [inf_sup_right, inf_eq_left.mpr f.1.property,
        disjoint_iff.mp (h.disjoint.symm.mono_left f.2.property), sup_bot_eq]
    · change (f.1.val ⊔ f.2.val) ⊓ b = f.2.val
      rw [inf_sup_right, disjoint_iff.mp (h.disjoint.mono_left f.1.property),
        inf_eq_left.mpr f.2.property, bot_sup_eq]
  map_rel_iff' := by
    intro x y
    constructor
    · intro hxy
      have h' : x ⊓ a ⊔ x ⊓ b ≤ y ⊓ a ⊔ y ⊓ b :=
        sup_le_sup hxy.1 hxy.2
      simpa only [← inf_sup_left, h.sup_eq_top, inf_top_eq] using h'
    · intro hxy
      exact ⟨inf_le_inf_right a hxy, inf_le_inf_right b hxy⟩

lemma eq_bot_or_top (hD : DirectlyIndecomposable D) {a b : D} (h : IsCompl a b) :
    a = ⊥ ∨ a = ⊤ := by
  rcases hD.2 (Iic a) (Iic b) ⟨pairIso h⟩ with ha | hb
  · left
    exact congrArg Subtype.val (ha.elim (⊤ : Iic a) ⊥)
  · right
    have hz : b = ⊥ := congrArg Subtype.val (hb.elim (⊤ : Iic b) ⊥)
    simpa only [hz, sup_bot_eq] using h.sup_eq_top

def partitionIso {I : Type} [Fintype I] (a : I → D)
    (hd : ∀ i j, i ≠ j → Disjoint (a i) (a j)) (ht : univ.sup a = ⊤) :
    D ≃o (∀ i, Iic (a i)) := by
  let restrictToParts (x : D) (i : I) : Iic (a i) := ⟨x ⊓ a i, inf_le_right⟩
  let joinParts (v : ∀ i, Iic (a i)) : D := univ.sup fun i => (v i).val
  have hleft (x : D) : joinParts (restrictToParts x) = x := by
    change (univ.sup fun i => x ⊓ a i) = x
    rw [← Finset.sup_inf_distrib_left, ht, inf_top_eq]
  refine ⟨⟨restrictToParts, joinParts, hleft, ?_⟩, ?_⟩
  · intro v
    funext i
    apply Subtype.ext
    change (univ.sup fun j => (v j).val) ⊓ a i = (v i).val
    rw [Finset.sup_inf_distrib_right]
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      by_cases hji : j = i
      · subst j
        exact inf_le_left
      · rw [disjoint_iff.mp ((hd j i hji).mono_left (v j).property)]
        exact bot_le
    · exact (inf_eq_left.mpr (v i).property).ge.trans (Finset.le_sup (f := fun j => (v j).val ⊓ a i)
        (Finset.mem_univ i))
  · intro x y
    constructor
    · intro hxy
      change ∀ i, (restrictToParts x i).val ≤ (restrictToParts y i).val at hxy
      rw [← hleft x, ← hleft y]
      change univ.sup (fun i => (restrictToParts x i).val) ≤
        univ.sup (fun i => (restrictToParts y i).val)
      exact Finset.sup_le fun i hi => (hxy i).trans
        (Finset.le_sup (f := fun j => (restrictToParts y j).val) hi)
    · intro hxy i
      exact inf_le_inf_right (a i) hxy

lemma refine_partition (s : Finset D) (hs : IsUnitPartition s)
    {a u v : D} (ha : a ∈ s) (hu : u ≠ ⊥) (hv : v ≠ ⊥) (hd : Disjoint u v)
    (hj : u ⊔ v = a) :
    ∃ t : Finset D, IsUnitPartition t ∧ t.card = s.card + 1 := by
  classical
  have huLe : u ≤ a := hj ▸ le_sup_left
  have hvLe : v ≤ a := hj ▸ le_sup_right
  have huv : u ≠ v := by
    intro h
    subst v
    exact hu (disjoint_self.mp hd)
  have hdis (x : D) (hx : x ∈ s.erase a) : Disjoint a x :=
    hs.2.1 a ha x (Finset.mem_erase.mp hx).2 (Ne.symm (Finset.mem_erase.mp hx).1)
  have huNot : u ∉ s.erase a := fun h => hu (disjoint_self.mp ((hdis u h).mono_left huLe))
  have hvNot : v ∉ s.erase a := fun h => hv (disjoint_self.mp ((hdis v h).mono_left hvLe))
  have huNot' : u ∉ insert v (s.erase a) := by simp [huv, huNot]
  refine ⟨insert u (insert v (s.erase a)), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert] at hx
    rcases hx with rfl | rfl | hx
    · exact hu
    · exact hv
    · exact hs.1 x (Finset.mem_erase.mp hx).2
  · intro x hx y hy hxy
    simp only [Finset.mem_insert] at hx hy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
    · exact (hxy rfl).elim
    · exact hd
    · exact (hdis y hy).mono_left huLe
    · exact hd.symm
    · exact (hxy rfl).elim
    · exact (hdis y hy).mono_left hvLe
    · exact (hdis x hx).symm.mono_right huLe
    · exact (hdis x hx).symm.mono_right hvLe
    · exact hs.2.1 x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2 hxy
  · rw [Finset.sup_insert, Finset.sup_insert]
    change u ⊔ (v ⊔ (s.erase a).sup id) = ⊤
    rw [← sup_assoc, hj]
    change id a ⊔ (s.erase a).sup id = ⊤
    rw [← Finset.sup_insert, Finset.insert_erase ha, hs.2.2]
  · rw [Finset.card_insert_of_notMem huNot', Finset.card_insert_of_notMem hvNot,
      Finset.card_erase_add_one ha]

lemma irreducible_interval (s : Finset D) (hs : IsUnitPartition s) {a : D}
    (ha : a ∈ s) (hmax : ∀ t : Finset D, IsUnitPartition t → t.card ≤ s.card) :
    DirectlyIndecomposable (Iic a) := by
  classical
  constructor
  · refine ⟨⟨⊤, ⊥, ?_⟩⟩
    exact fun h => hs.1 a ha (congrArg Subtype.val h)
  · intro A B _ _ _ _ ⟨e⟩
    by_cases ha' : Subsingleton A
    · exact Or.inl ha'
    by_cases hb' : Subsingleton B
    · exact Or.inr hb'
    exfalso
    haveI : Nontrivial A := not_subsingleton_iff_nontrivial.mp ha'
    haveI : Nontrivial B := not_subsingleton_iff_nontrivial.mp hb'
    let u := e.symm ((⊤ : A), (⊥ : B))
    let v := e.symm ((⊥ : A), (⊤ : B))
    have hu : u ≠ ⊥ := by
      intro h
      have hh := congrArg (fun z : Iic a => (e z).1) h
      exact (top_ne_bot : (⊤ : A) ≠ ⊥) (by simpa [u] using hh)
    have hv : v ≠ ⊥ := by
      intro h
      have hh := congrArg (fun z : Iic a => (e z).2) h
      exact (top_ne_bot : (⊤ : B) ≠ ⊥) (by simpa [v] using hh)
    have huv : IsCompl u v :=
      e.symm.isCompl (by
        constructor
        · simp [Prod.disjoint_iff]
        · simp [Prod.codisjoint_iff])
    have ⟨hd, hj⟩ := Iic.isCompl_iff.mp huv
    obtain ⟨t, ht, htc⟩ := refine_partition s hs ha
      (fun h => hu (Subtype.ext h)) (fun h => hv (Subtype.ext h)) hd hj
    have := hmax t ht
    omega

lemma decomp_of_max_partition {n : ℕ} {s : Finset D} (hs : IsUnitPartition s)
    (hc : s.card = n) (hmax : ∀ t : Finset D, IsUnitPartition t → t.card ≤ n) :
    HasDecomposition D n := by
  classical
  let e : Fin n ≃ s := (Fintype.equivFinOfCardEq (by simpa using hc)).symm
  let a (i : Fin n) : D := (e i).val
  have htop : univ.sup a = ⊤ := by
    have he : (univ : Finset (Fin n)).image a = s := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, a]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).property
      · intro hx
        obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    have h := congrArg (fun u : Finset D => u.sup id) he
    simpa [Finset.sup_image, hs.2.2] using h
  have hdis (i j : Fin n) (hij : i ≠ j) : Disjoint (a i) (a j) :=
    hs.2.1 _ (e i).property _ (e j).property (fun h => hij (e.injective (Subtype.ext h)))
  exact ⟨fun i => Iic (a i), inferInstance, inferInstance,
    fun i => irreducible_interval s hs (e i).property (fun t ht => by simpa only [hc] using hmax t ht),
    ⟨partitionIso a hdis htop⟩⟩

lemma max_partition_of_decomp {n : ℕ} (h : HasDecomposition D n) :
    (∃ s : Finset D, IsUnitPartition s ∧ s.card = n) ∧
      ∀ s : Finset D, IsUnitPartition s → s.card ≤ n := by
  classical
  obtain ⟨A, _, _, hA, ⟨e⟩⟩ := h
  let axis (i j : Fin n) : A j := if i = j then ⊤ else ⊥
  have ha i : axis i i ≠ ⊥ := by
    haveI : Nontrivial (A i) := (hA i).1
    simpa [axis] using (top_ne_bot : (⊤ : A i) ≠ ⊥)
  let p (i : Fin n) : D := e.symm (axis i)
  have hp : Function.Injective p := by
    intro i j hij
    by_contra hne
    have hh := congrFun (e.symm.injective hij) i
    exact ha i (by simpa [axis, Ne.symm hne] using hh)
  constructor
  · refine ⟨univ.image p, ⟨?_, ?_, ?_⟩, by rw [Finset.card_image_of_injective _ hp]; simp⟩
    · intro a ha'
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha'
      intro hb
      have hh := congrArg (fun z : D => e z i) hb
      exact ha i (by simpa [p] using hh)
    · intro a ha' b hb' hab
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb'
      have hij : i ≠ j := fun h => hab (congrArg p h)
      have haxis : Disjoint (axis i) (axis j) := by
        apply disjoint_iff.mpr
        funext k
        change (axis i k ⊓ axis j k) = ⊥
        by_cases hik : i = k
        · subst k
          simp [axis, Ne.symm hij]
        · simp [axis, hik]
      exact haxis.map_orderIso e.symm
    · have ht : (univ : Finset (Fin n)).sup axis = ⊤ := by
        apply le_antisymm le_top
        intro i
        simpa [axis] using (Finset.le_sup (f := axis) (Finset.mem_univ i) : axis i ≤ univ.sup axis) i
      rw [Finset.sup_image]
      change univ.sup (e.symm ∘ axis) = ⊤
      rw [← map_finset_sup e.symm univ axis, ht, e.symm.map_top]
  · intro s hs
    have hc (a : s) : ∃ i, e a.val i = ⊤ := by
      have hd : Disjoint a.val ((s.erase a.val).sup id) :=
        Finset.disjoint_sup_right.mpr fun b hb =>
          hs.2.1 a.val a.property b (Finset.mem_erase.mp hb).2 (Ne.symm (Finset.mem_erase.mp hb).1)
      have ht : a.val ⊔ (s.erase a.val).sup id = ⊤ := by
        change id a.val ⊔ (s.erase a.val).sup id = ⊤
        rw [← Finset.sup_insert, Finset.insert_erase a.property, hs.2.2]
      have he := e.isCompl (⟨hd, codisjoint_iff.mpr ht⟩ :
        IsCompl a.val ((s.erase a.val).sup id))
      by_contra! hn
      have hb : e a.val = ⊥ := by
        funext i
        have hj : IsCompl (e a.val i) (e ((s.erase a.val).sup id) i) :=
          ⟨disjoint_iff.mpr (congrFun he.inf_eq_bot i), codisjoint_iff.mpr (congrFun he.sup_eq_top i)⟩
        exact (eq_bot_or_top (hA i) hj).resolve_right (hn i)
      exact hs.1 _ a.property (e.injective (hb.trans e.map_bot.symm))
    choose f hf using hc
    have hfi : Function.Injective f := by
      intro a b hab
      by_contra hne
      have hd := hs.2.1 a.val a.property b.val b.property (fun h => hne (Subtype.ext h))
      have he : Disjoint (e a.val (f a)) (e b.val (f a)) :=
        disjoint_iff.mpr (congrFun (disjoint_iff.mp (hd.map_orderIso e)) (f a))
      rw [hf a, hab, hf b] at he
      haveI : Nontrivial (A (f b)) := (hA (f b)).1
      exact top_ne_bot (disjoint_self.mp he)
    simpa using Fintype.card_le_of_injective f hfi

noncomputable abbrev intervalBoolean {B : Type} [BooleanAlgebra B] (a : B) :
    BooleanAlgebra (Iic a) := by
  letI : ComplementedLattice (Iic a) := ⟨fun x => by
    refine ⟨⟨(x.val)ᶜ ⊓ a, inf_le_right⟩, Iic.isCompl_iff.mpr ⟨?_, ?_⟩⟩
    · apply disjoint_iff.mpr
      rw [← inf_assoc, inf_compl_eq_bot, bot_inf_eq]
    · change x.val ⊔ (x.valᶜ ⊓ a) = a
      rw [sup_inf_left, sup_compl_eq_top, top_inf_eq, sup_eq_right.mpr x.property]⟩
  exact DistribLattice.booleanAlgebraOfComplemented (Iic a)

lemma booleanIrreducible_card {B : Type} [BooleanAlgebra B]
    (hB : BooleanIrreducible B) : Nat.card B = 2 := by
  haveI : Nontrivial B := hB.1
  refine Nat.card_eq_two_iff.mpr ⟨⊥, ⊤, bot_ne_top, ?_⟩
  ext a
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  letI := intervalBoolean a
  letI := intervalBoolean (aᶜ)
  rcases hB.2 (Iic a) (Iic aᶜ) ⟨pairIso (isCompl_compl (x := a))⟩ with ha | hb
  · exact Or.inl (congrArg Subtype.val (ha.elim (⊤ : Iic a) ⊥))
  · have hz : aᶜ = ⊥ := congrArg Subtype.val (hb.elim (⊤ : Iic aᶜ) ⊥)
    exact Or.inr (compl_eq_bot.mp hz)

lemma booleanDecomposition_card {B : Type} [BooleanAlgebra B] {n : ℕ}
    (h : HasBooleanDecomposition B n) : Finite B ∧ Nat.card B = 2 ^ n := by
  obtain ⟨A, _, hA, ⟨e⟩⟩ := h
  have hcard (i : Fin n) : Nat.card (A i) = 2 := booleanIrreducible_card (hA i)
  haveI (i : Fin n) : Finite (A i) := Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  refine ⟨Finite.of_injective e e.injective, ?_⟩
  rw [Nat.card_congr e.toEquiv, Nat.card_pi]
  simp [hcard]

lemma booleanDecomposition_of_decomposition {B : Type} [BooleanAlgebra B] {n : ℕ}
    (h : HasDecomposition B n) : HasBooleanDecomposition B n := by
  classical
  obtain ⟨A, _, _, hA, ⟨e⟩⟩ := h
  letI comp (i : Fin n) : ComplementedLattice (A i) := ⟨fun a => by
    let x (j : Fin n) : A j := if h : i = j then h ▸ a else ⊥
    have hxi : x i = a := by simp [x]
    let b := e ((e.symm x)ᶜ)
    have hxy : IsCompl x b := by
      have h := e.isCompl (isCompl_compl (x := e.symm x))
      simpa [b] using h
    refine ⟨b i, ?_⟩
    rw [← hxi]
    exact ⟨disjoint_iff.mpr (congrFun hxy.inf_eq_bot i),
      codisjoint_iff.mpr (congrFun hxy.sup_eq_top i)⟩⟩
  let alg (i : Fin n) : BooleanAlgebra (A i) := DistribLattice.booleanAlgebraOfComplemented (A i)
  refine ⟨A, alg, fun i => ⟨(hA i).1, ?_⟩, ⟨e⟩⟩
  intro P Q _ _ hPQ
  exact (hA i).2 P Q hPQ

lemma finite_max_partition {B : Type} [DistribLattice B] [BoundedOrder B] [Finite B] :
    ∃ s : Finset B, IsUnitPartition s ∧ ∀ t : Finset B, IsUnitPartition t → t.card ≤ s.card := by
  classical
  letI := Fintype.ofFinite B
  let partitions := (univ : Finset (Finset B)).filter IsUnitPartition
  have hnon : partitions.Nonempty := by
    by_cases ht : (⊤ : B) = ⊥
    · refine ⟨∅, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      exact ⟨by simp, by simp, by simpa using ht.symm⟩
    · refine ⟨{⊤}, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      exact ⟨by simpa using ht, by simp, by simp⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image partitions Finset.card hnon
  exact ⟨s, (mem_filter.mp hs).2, fun t ht => hmax t (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩

lemma booleanDecomposition_iff {B : Type} [BooleanAlgebra B] (n : ℕ) :
    HasBooleanDecomposition B n ↔ Finite B ∧ Nat.card B = 2 ^ n := by
  refine ⟨booleanDecomposition_card, ?_⟩
  rintro ⟨hfinite, hcard⟩
  obtain ⟨s, hs, hmax⟩ := finite_max_partition (B := B)
  have hd := booleanDecomposition_of_decomposition (decomp_of_max_partition hs rfl hmax)
  have hn : s.card = n :=
    pow_right_injective₀ (by decide : 0 < (2 : ℕ)) (by decide) ((booleanDecomposition_card hd).2.symm.trans hcard)
  rwa [hn] at hd

lemma mapPartition {A : Type} [DistribLattice A] [BoundedOrder A] [DecidableEq A]
    (e : D ≃o A) (s : Finset D) (hs : IsUnitPartition s) :
    IsUnitPartition (s.image e) := by
  classical
  constructor
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    intro hz
    exact hs.1 x hx (e.injective (hz.trans e.map_bot.symm))
  · constructor
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      exact (hs.2.1 x hx y hy (fun h => hab (congrArg e h))).map_orderIso e
    · rw [Finset.sup_image]
      change s.sup (e ∘ id) = ⊤
      rw [← map_finset_sup e s id, hs.2.2, e.map_top]

lemma mem_lower_sup {V I : Type} [PartialOrder V] (s : Finset I)
    (f : I → LowerSet V) (x : V) :
    x ∈ s.sup f ↔ ∃ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sup_insert, LowerSet.mem_sup_iff, ih]
    constructor
    · rintro (hx | ⟨j, hj, hx⟩)
      · exact ⟨i, Finset.mem_insert_self _ _, hx⟩
      · exact ⟨j, Finset.mem_insert_of_mem hj, hx⟩
    · rintro ⟨j, hj, hx⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact Or.inl hx
      · exact Or.inr ⟨j, hj, hx⟩

lemma comp_mk_eq_of_le {V : Type} [PartialOrder V] {x y : V} (h : x ≤ y) :
    (comparability V).connectedComponentMk x = (comparability V).connectedComponentMk y := by
  by_cases he : x = y
  · rw [he]
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
      (G := comparability V) ⟨he, Or.inl h⟩

def componentLowerSet {V : Type} [PartialOrder V] (c : (comparability V).ConnectedComponent) :
    LowerSet V :=
  ⟨{x | (comparability V).connectedComponentMk x = c},
    fun _ _ hxy hy => (comp_mk_eq_of_le hxy).trans hy⟩

lemma lowerSet_partition_of_components (V : Type) [PartialOrder V] [Finite V] :
    ∃ s : Finset (LowerSet V), IsUnitPartition s ∧
      s.card = Nat.card (comparability V).ConnectedComponent := by
  classical
  let G := comparability V
  letI := Fintype.ofFinite G.ConnectedComponent
  have he (c : G.ConnectedComponent) : ∃ x, G.connectedComponentMk x = c := Quot.mk_surjective c
  have hne (c : G.ConnectedComponent) : componentLowerSet c ≠ ⊥ := by
    intro h
    obtain ⟨x, hx⟩ := he c
    have hmem : x ∈ componentLowerSet c := hx
    rw [h] at hmem
    exact hmem
  have hinj : Function.Injective (componentLowerSet (V := V)) := by
    intro c d hcd
    obtain ⟨x, hx⟩ := he c
    have hmem : x ∈ componentLowerSet c := hx
    rw [hcd] at hmem
    exact hx.symm.trans hmem
  refine ⟨univ.image componentLowerSet, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hs
    exact hne c
  · intro s hs t ht hst
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp ht
    apply disjoint_iff.mpr
    ext x
    change (G.connectedComponentMk x = c ∧ G.connectedComponentMk x = d) ↔ False
    exact ⟨fun ⟨hx, hy⟩ => hst (congrArg componentLowerSet (hx.symm.trans hy)), False.elim⟩
  · ext x
    change x ∈ (Finset.univ.image (componentLowerSet (V := V))).sup id ↔ x ∈ (⊤ : LowerSet V)
    rw [mem_lower_sup]
    exact ⟨fun _ => trivial, fun _ =>
      ⟨componentLowerSet (G.connectedComponentMk x),
        mem_image.mpr ⟨G.connectedComponentMk x, mem_univ _, rfl⟩, rfl⟩⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card]

lemma lowerSet_partition_card_le (V : Type) [PartialOrder V] [Finite V]
    (s : Finset (LowerSet V)) (hs : IsUnitPartition s) :
    s.card ≤ Nat.card (comparability V).ConnectedComponent := by
  classical
  let G := comparability V
  letI := Fintype.ofFinite G.ConnectedComponent
  have hnon (a : s) : ∃ x : V, x ∈ a.val := by
    by_contra! h
    exact hs.1 _ a.property (by ext x; exact ⟨h x, False.elim⟩)
  choose p hp using hnon
  have hcover (x : V) : ∃ a ∈ s, x ∈ a := by
    apply (mem_lower_sup s id x).mp
    rw [hs.2.2]
    trivial
  have unique (a b : LowerSet V) (ha : a ∈ s) (hb : b ∈ s) (x : V)
      (hx : x ∈ a) (hy : x ∈ b) : a = b := by
    by_contra h
    have hm : x ∈ a ⊓ b := ⟨hx, hy⟩
    rw [disjoint_iff.mp (hs.2.1 a ha b hb h)] at hm
    exact hm
  have hstep (a : s) {x y : V} (h : G.Adj x y) (hx : x ∈ a.val) : y ∈ a.val := by
    change x ≠ y ∧ (x ≤ y ∨ y ≤ x) at h
    rcases h.2 with hxy | hyx
    · obtain ⟨b, hb, hyb⟩ := hcover y
      have he := unique _ _ a.property hb x hx (b.lower hxy hyb)
      rwa [he]
    · exact a.val.lower hyx hx
  have hwalk (a : s) {x y : V} (w : G.Walk x y) : x ∈ a.val → y ∈ a.val := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hx => ih (hstep a h hx)
  have hinj : Function.Injective (fun a : s => G.connectedComponentMk (p a)) := by
    intro a b h
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact h
    exact Subtype.ext (unique _ _ a.property b.property (p b) (hwalk a w (hp a)) (hp b))
  simpa only [Fintype.card_coe, Nat.card_eq_fintype_card] using Fintype.card_le_of_injective _ hinj

lemma decomposition_of_components [Finite D] (n : ℕ)
    (h : Nat.card (comparability {a : D // SupIrred a}).ConnectedComponent = n) :
    HasDecomposition D n := by
  classical
  letI := Fintype.ofFinite D
  let e := OrderIso.lowerSetSupIrred (α := D)
  obtain ⟨s, hs, hc⟩ := lowerSet_partition_of_components {a : D // SupIrred a}
  refine decomp_of_max_partition (mapPartition e.symm s hs) ?_ ?_
  · rw [Finset.card_image_of_injective _ e.symm.injective, hc, h]
  · intro t ht
    have hl := lowerSet_partition_card_le {a : D // SupIrred a} (t.image e) (mapPartition e t ht)
    rwa [Finset.card_image_of_injective _ e.injective, h] at hl

end ZetaLattice

open Finset ZetaLattice OMA.S_mo_97844

theorem OMA.solution : type_of% @OMA.S_mo_97844.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro D _ _ n
    constructor
    · exact max_partition_of_decomp
    · rintro ⟨⟨s, hs, hcard⟩, hmax⟩
      exact decomp_of_max_partition hs hcard hmax
  · intro B _ n
    exact booleanDecomposition_iff n
  · intro D _ _ _ n
    exact decomposition_of_components n

import OMAStatements.S_mo_208962

/-!
This adapts the alternating-path gadget of Lawrence Hollom and Benedict Randall
Shaw, "Counterexamples to conjectures on strong maximality and minimality",
Electronic Journal of Combinatorics 33(2) (2026), #P2.11, Sections 2–3.3.
https://doi.org/10.37236/14948

One gadget is enough for each finite initial segment of the natural numbers.
Its private vertices can be covered by the inner pairs alone. Covering a base
vertex in that gadget costs an additional set. Two groups that cover base
vertices can thus be replaced by their inner pairs and the outer sets of one
larger gadget, strictly decreasing the number of changed sets.
-/

namespace MO208962

open Finset OMA.S_mo_208962
open scoped BigOperators

noncomputable section

private abbrev Vertex := ℕ ⊕ (Σ g : ℕ, Fin g × Bool)
private abbrev Group := ℕ ⊕ ℕ

private def base (x : ℕ) : Vertex := Sum.inl x
private def auxiliary (g : ℕ) (i : Fin g) (b : Bool) : Vertex := Sum.inr ⟨g, i, b⟩

/-- These are the pairs permitted to occur together in an independent set. -/
private def Compatible : Vertex → Vertex → Prop
  | .inl x, .inr ⟨_, i, b⟩ => x = i.val + if b then 1 else 0
  | .inr ⟨_, i, b⟩, .inl x => x = i.val + if b then 1 else 0
  | .inr ⟨g, i, false⟩, .inr ⟨h, j, true⟩ => g = h ∧ (i.val = j.val ∨ i.val = j.val + 1)
  | .inr ⟨g, i, true⟩, .inr ⟨h, j, false⟩ => g = h ∧ (j.val = i.val ∨ j.val = i.val + 1)
  | _, _ => False

private theorem compatible_symm {v w : Vertex} (h : Compatible v w) : Compatible w v := by
  rcases v with x | ⟨g, i, b⟩ <;> rcases w with y | ⟨k, j, c⟩
  · exact h
  · exact h
  · exact h
  · cases b <;> cases c <;> simp_all [Compatible, eq_comm]

private def graph : SimpleGraph Vertex where
  Adj v w := v ≠ w ∧ ¬ Compatible v w
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun hc => h.2 (compatible_symm hc)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem has_compat {S : Set Vertex} (hS : graph.IsIndepSet S)
    {v w : Vertex} (hv : v ∈ S) (hw : w ∈ S) (hne : v ≠ w) : Compatible v w := by
  by_contra hc
  exact hS hv hw hne ⟨hne, hc⟩

private theorem indep_of_compat {S : Set Vertex}
    (h : ∀ ⦃v w⦄, v ∈ S → w ∈ S → v ≠ w → Compatible v w) : graph.IsIndepSet S :=
  fun _ hv _ hw hne hAdj => hAdj.2 (h hv hw hne)

private theorem compatible_aux_group {g h : ℕ} {i : Fin g} {j : Fin h} {a b : Bool}
    (hc : Compatible (auxiliary g i a) (auxiliary h j b)) : g = h := by
  cases a <;> cases b <;> simp_all [Compatible, auxiliary]

private theorem aux_same_group {S : Set Vertex} (hS : graph.IsIndepSet S)
    {g h : ℕ} {i : Fin g} {j : Fin h} {a b : Bool}
    (hi : auxiliary g i a ∈ S) (hj : auxiliary h j b ∈ S) : g = h := by
  by_cases he : auxiliary g i a = auxiliary h j b
  · exact congrArg Sigma.fst (Sum.inr.inj he)
  · exact compatible_aux_group (has_compat hS hi hj he)

private theorem same_side_unique {S : Set Vertex} (hS : graph.IsIndepSet S)
    {g : ℕ} {i j : Fin g} {b : Bool}
    (hi : auxiliary g i b ∈ S) (hj : auxiliary g j b ∈ S) : i = j := by
  by_contra he
  have hn : auxiliary g i b ≠ auxiliary g j b := by
    simpa [auxiliary] using he
  have hc := has_compat hS hi hj hn
  cases b <;> exact hc

private theorem aux_order {S : Set Vertex} (hS : graph.IsIndepSet S) {g : ℕ} {i j : Fin g}
    (hi : auxiliary g i false ∈ S) (hj : auxiliary g j true ∈ S) : j.val ≤ i.val := by
  have hn : auxiliary g i false ≠ auxiliary g j true := by simp [auxiliary]
  have hc := has_compat hS hi hj hn
  change g = g ∧ (i.val = j.val ∨ i.val = j.val + 1) at hc
  omega

private theorem base_with_aux {S : Set Vertex} (hS : graph.IsIndepSet S)
    {x g : ℕ} {i : Fin g} {b : Bool} (hx : base x ∈ S) (hi : auxiliary g i b ∈ S) :
    x = i.val + if b then 1 else 0 :=
  has_compat hS hx hi (by simp [base, auxiliary])

private def tagged (A : Group) (S : Set Vertex) : Prop :=
  match A with
  | .inl x => S = {base x}
  | .inr g => ∃ (i : Fin g) (b : Bool), auxiliary g i b ∈ S

private def cost (A : Group) : ℕ := A.elim (fun _ => 0) id
private def bound (A : Group) : ℕ := A.elim id id

private def pool (A : Group) : Set Vertex :=
  match A with
  | .inl x => {base x}
  | .inr g => Set.range (fun j : Fin (g + 1) => base j.val) ∪
      Set.range (fun j : Fin g × Bool => auxiliary g j.1 j.2)

private theorem pool_finite (A : Group) : (pool A).Finite := by
  rcases A with x | g
  · exact Set.finite_singleton _
  · exact (Set.finite_range _).union (Set.finite_range _)

private theorem subset_pool {A : Group} {S : Set Vertex} (hS : graph.IsIndepSet S)
    (ht : tagged A S) : S ⊆ pool A := by
  rcases A with x | g
  · exact ht.le
  · obtain ⟨i, b, hi⟩ := ht
    intro v hv
    rcases v with y | ⟨h, j, c⟩
    · have he := base_with_aux hS hv hi
      have hlt : y < g + 1 := by cases b <;> simp at he <;> omega
      exact Or.inl ⟨⟨y, hlt⟩, rfl⟩
    · have he := aux_same_group hS hi hv
      subst h
      exact Or.inr ⟨(j, c), rfl⟩

private theorem base_bound {A : Group} {S : Set Vertex} (hS : graph.IsIndepSet S)
    (ht : tagged A S) {x : ℕ} (hx : base x ∈ S) : x ≤ bound A := by
  rcases A with y | g
  · have hp : base x ∈ ({base y} : Set Vertex) := subset_pool hS ht hx
    have he : x = y := Sum.inl.inj (Set.mem_singleton_iff.mp hp)
    exact he.le
  · obtain ⟨i, b, hi⟩ := ht
    have he := base_with_aux hS hx hi
    change x ≤ g
    cases b <;> simp at he <;> omega

private theorem tag_unique {A B : Group} {S : Set Vertex} (hS : graph.IsIndepSet S)
    (hA : tagged A S) (hB : tagged B S) : A = B := by
  rcases A with x | g <;> rcases B with y | h
  · have he : ({base x} : Set Vertex) = {base y} := hA.symm.trans hB
    exact congrArg Sum.inl (Sum.inl.inj (Set.singleton_injective he))
  · obtain ⟨i, b, hi⟩ := hB
    rw [hA] at hi
    simp [auxiliary, base] at hi
  · obtain ⟨i, b, hi⟩ := hA
    rw [hB] at hi
    simp [auxiliary, base] at hi
  · obtain ⟨i, a, hi⟩ := hA
    obtain ⟨j, b, hj⟩ := hB
    exact congrArg Sum.inr (aux_same_group hS hi hj)

private theorem base_has_tag {S : Set Vertex} {x : ℕ}
    (hS : graph.IsIndepSet S) (hx : base x ∈ S) : ∃ A, tagged A S := by
  by_cases h : ∃ (g : ℕ) (i : Fin g) (b : Bool), auxiliary g i b ∈ S
  · obtain ⟨g, i, b, hi⟩ := h
    exact ⟨.inr g, i, b, hi⟩
  · use .inl x
    change S = {base x}
    ext v
    constructor
    · intro hv
      rcases v with y | ⟨g, i, b⟩
      · by_cases he : base y = base x
        · exact Set.mem_singleton_iff.mpr he
        · exact False.elim (has_compat hS hv hx he)
      · exact False.elim (h ⟨g, i, b, hv⟩)
    · rintro hv
      rwa [Set.mem_singleton_iff.mp hv]

private theorem covered {M : Set (Set Vertex)} (hM : IsIndepCover graph M) (v : Vertex) :
    ∃ S ∈ M, v ∈ S := by
  apply Set.mem_sUnion.mp
  rw [hM.2]
  exact Set.mem_univ _

private theorem finite_family {M : Set (Set Vertex)} (hM : IsIndepCover graph M) (A : Group) :
    {S | S ∈ M ∧ tagged A S}.Finite :=
  (pool_finite A).powerset.subset fun S hS => subset_pool (hM.1 S hS.1) hS.2

private def family {M : Set (Set Vertex)} (hM : IsIndepCover graph M) (A : Group) :
    Finset (Set Vertex) := (finite_family hM A).toFinset

private theorem mem_family {M : Set (Set Vertex)} (hM : IsIndepCover graph M)
    {A : Group} {S : Set Vertex} : S ∈ family hM A ↔ S ∈ M ∧ tagged A S :=
  Set.Finite.mem_toFinset _

private theorem family_disjoint {M : Set (Set Vertex)} (hM : IsIndepCover graph M)
    {A B : Group} (hne : A ≠ B) : Disjoint (family hM A) (family hM B) := by
  apply Finset.disjoint_left.mpr
  intro S hA hB
  obtain ⟨hSM, htA⟩ := (mem_family hM).mp hA
  exact hne (tag_unique (hM.1 S hSM) htA ((mem_family hM).mp hB).2)

/-- Choose one set covering each private vertex on a specified side. -/
private def selection {M : Set (Set Vertex)} (hM : IsIndepCover graph M)
    (g : ℕ) (b : Bool) (i : Fin g) : family hM (.inr g) :=
  let h := (covered hM (auxiliary g i b)).choose_spec
  ⟨(covered hM (auxiliary g i b)).choose, (mem_family hM).mpr ⟨h.1, i, b, h.2⟩⟩

private theorem selection_mem {M : Set (Set Vertex)} (hM : IsIndepCover graph M)
    (g : ℕ) (b : Bool) (i : Fin g) : auxiliary g i b ∈ (selection hM g b i).val :=
  (covered hM (auxiliary g i b)).choose_spec.2

private theorem selection_injective {M : Set (Set Vertex)} (hM : IsIndepCover graph M)
    (g : ℕ) (b : Bool) : Function.Injective (selection hM g b) := by
  intro i j hij
  have hS := (mem_family hM).mp (selection hM g b j).property
  exact same_side_unique (hM.1 _ hS.1) (hij ▸ selection_mem hM g b i) (selection_mem hM g b j)

private theorem auxiliary_count {M : Set (Set Vertex)} (hM : IsIndepCover graph M) (g : ℕ) :
    g ≤ (family hM (.inr g)).card := by
  simpa using Fintype.card_le_of_injective _ (selection_injective hM g false)

private theorem active_auxiliary_count {M : Set (Set Vertex)} (hM : IsIndepCover graph M)
    (g : ℕ) {S : Set Vertex} (hS : S ∈ family hM (.inr g)) {x : ℕ}
    (hx : base x ∈ S) : g + 1 ≤ (family hM (.inr g)).card := by
  classical
  by_contra! hsmall
  have hc : (family hM (.inr g)).card = g := by
    have := auxiliary_count hM g
    omega
  have hb (b : Bool) : Function.Bijective (selection hM g b) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨selection_injective hM g b, by simp [hc]⟩
  let eL := Equiv.ofBijective (selection hM g false) (hb false)
  let eR := Equiv.ofBijective (selection hM g true) (hb true)
  let p : Equiv.Perm (Fin g) := eL.trans eR.symm
  have hr (i : Fin g) : auxiliary g (p i) true ∈ (eL i).val := by
    have he : eR (p i) = eL i := by simp [p]
    have hm := selection_mem hM g true (p i)
    change auxiliary g (p i) true ∈ (eR (p i)).val at hm
    rwa [he] at hm
  have hle (i : Fin g) : (p i).val ≤ i.val := by
    have hi := (mem_family hM).mp (eL i).property
    exact aux_order (hM.1 _ hi.1) (selection_mem hM g false i) (hr i)
  have heq (i : Fin g) : p i = i := by
    apply Fin.ext
    apply le_antisymm (hle i)
    by_contra! hn
    have hsum := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin g)))
      (fun j _ => hle j) ⟨i, Finset.mem_univ _, hn⟩
    have he := Equiv.sum_comp p (fun j : Fin g => j.val)
    omega
  let i := eL.symm ⟨S, hS⟩
  have hi : eL i = ⟨S, hS⟩ := eL.apply_symm_apply _
  have hmL := selection_mem hM g false i
  change auxiliary g i false ∈ (eL i).val at hmL
  have hmR := hr i
  rw [heq, hi] at hmR
  rw [hi] at hmL
  have hs := hM.1 _ ((mem_family hM).mp hS).1
  have hL := base_with_aux hs hx hmL
  have hR := base_with_aux hs hx hmR
  simp only [Bool.false_eq_true, if_false, if_true, add_zero] at hL hR
  omega

private theorem active_count {M : Set (Set Vertex)} (hM : IsIndepCover graph M)
    {A : Group} {S : Set Vertex} (hS : S ∈ family hM A) {x : ℕ} (hx : base x ∈ S) :
    cost A + 1 ≤ (family hM A).card := by
  rcases A with y | g
  · exact Finset.one_le_card.mpr ⟨S, hS⟩
  · exact active_auxiliary_count hM g hS hx


private def inner (g : ℕ) (i : Fin g) : Set Vertex :=
  {auxiliary g i false, auxiliary g i true}

private theorem inner_independent (g : ℕ) (i : Fin g) : graph.IsIndepSet (inner g i) := by
  apply indep_of_compat
  intro v w hv hw hne
  have h (x : Vertex) : x ∈ inner g i ↔ x = auxiliary g i false ∨ x = auxiliary g i true := by
    simp [inner]
  rcases (h v).mp hv with rfl | rfl <;> rcases (h w).mp hw with rfl | rfl
  · exact False.elim (hne rfl)
  · exact ⟨rfl, Or.inl rfl⟩
  · exact ⟨rfl, Or.inl rfl⟩
  · exact False.elim (hne rfl)

private def outer (g : ℕ) (j : Fin (g + 1)) : Set Vertex :=
  {v | v = base j.val ∨
    (∃ i : Fin g, v = auxiliary g i false ∧ i.val = j.val) ∨
    (∃ i : Fin g, v = auxiliary g i true ∧ i.val + 1 = j.val)}

private theorem outer_independent (g : ℕ) (j : Fin (g + 1)) : graph.IsIndepSet (outer g j) := by
  apply indep_of_compat
  intro v w hv hw hne
  rcases hv with rfl | ⟨i, rfl, hi⟩ | ⟨i, rfl, hi⟩ <;>
    rcases hw with rfl | ⟨k, rfl, hk⟩ | ⟨k, rfl, hk⟩
  · exact False.elim (hne rfl)
  · exact hk.symm
  · exact hk.symm
  · exact hi.symm
  · have he : i = k := Fin.ext (hi.trans hk.symm)
    exact False.elim (hne (congrArg (fun ii => auxiliary g ii false) he))
  · exact ⟨rfl, Or.inr (by omega)⟩
  · exact hi.symm
  · exact ⟨rfl, Or.inr (by omega)⟩
  · have he : i = k := Fin.ext (by omega)
    exact False.elim (hne (congrArg (fun ii => auxiliary g ii true) he))

private def inner_family (A : Group) : Finset (Set Vertex) := by
  classical
  exact A.elim (fun _ => ∅) (fun g => Finset.univ.image (inner g))

private def outer_family (g : ℕ) : Finset (Set Vertex) := by
  classical
  exact Finset.univ.image (outer g)

private theorem inner_card (A : Group) : (inner_family A).card ≤ cost A := by
  classical
  rcases A with x | g
  · exact Nat.zero_le _
  · change (Finset.univ.image (inner g)).card ≤ g
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin g))) (f := inner g)

private theorem outer_card (g : ℕ) : (outer_family g).card ≤ g + 1 := by
  classical
  change (Finset.univ.image (outer g)).card ≤ g + 1
  simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin (g + 1)))) (f := outer g)

private theorem inner_family_independent {A : Group} {S : Set Vertex}
    (hS : S ∈ inner_family A) : graph.IsIndepSet S := by
  classical
  rcases A with x | g
  · exact False.elim (Finset.notMem_empty _ hS)
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
    exact inner_independent g i

private theorem outer_family_independent {g : ℕ} {S : Set Vertex}
    (hS : S ∈ outer_family g) : graph.IsIndepSet S := by
  classical
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
  exact outer_independent g i

private theorem outer_covers_base {g x : ℕ} (h : x ≤ g) :
    ∃ S ∈ outer_family g, base x ∈ S := by
  classical
  let j : Fin (g + 1) := ⟨x, by omega⟩
  exact ⟨outer g j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, Or.inl rfl⟩

private theorem outer_covers_aux (g : ℕ) (i : Fin g) (b : Bool) :
    ∃ S ∈ outer_family g, auxiliary g i b ∈ S := by
  classical
  cases b
  · let j : Fin (g + 1) := ⟨i.val, by omega⟩
    exact ⟨outer g j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
      Or.inr (Or.inl ⟨i, rfl, rfl⟩)⟩
  · let j : Fin (g + 1) := ⟨i.val + 1, by omega⟩
    exact ⟨outer g j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
      Or.inr (Or.inr ⟨i, rfl, rfl⟩)⟩

private theorem outer_covers_pool {g : ℕ} {v : Vertex} (h : v ∈ pool (.inr g)) :
    ∃ S ∈ outer_family g, v ∈ S := by
  rcases h with ⟨i, rfl⟩ | ⟨⟨i, b⟩, rfl⟩
  · exact outer_covers_base (by omega)
  · exact outer_covers_aux g i b

private theorem replace_old {A : Group} {g : ℕ} {S : Set Vertex} {v : Vertex}
    (hS : graph.IsIndepSet S) (ht : tagged A S) (hv : v ∈ S) (hbound : bound A ≤ g) :
    (∃ T ∈ inner_family A, v ∈ T) ∨ (∃ T ∈ outer_family g, v ∈ T) := by
  classical
  rcases v with x | ⟨k, i, b⟩
  · exact Or.inr (outer_covers_base ((base_bound hS ht hv).trans hbound))
  · rcases A with x | j
    · change S = {base x} at ht
      rw [ht] at hv
      simp [base] at hv
    · obtain ⟨i', b', hi'⟩ := ht
      have he := aux_same_group hS hv hi'
      subst j
      refine Or.inl ⟨inner k i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
      cases b <;> simp [inner, auxiliary]

private theorem finite_exchange {M : Set (Set Vertex)} (hM : IsStronglyMinimal graph M)
    (D E : Finset (Set Vertex)) (hD : (D : Set (Set Vertex)) ⊆ M)
    (hK : IsIndepCover graph ((M \ (D : Set (Set Vertex))) ∪ (E : Set (Set Vertex)))) :
    D.card ≤ E.card := by
  classical
  let K := (M \ (D : Set (Set Vertex))) ∪ (E : Set (Set Vertex))
  have h₁ : M \ K = ((D \ E : Finset (Set Vertex)) : Set (Set Vertex)) := by
    ext S
    have hDS : S ∈ D → S ∈ M := fun hs => hD hs
    simp only [K, Set.mem_sdiff, Set.mem_union, Finset.mem_coe, Finset.mem_sdiff]
    tauto
  have h₂ : K \ M ⊆ ((E \ D : Finset (Set Vertex)) : Set (Set Vertex)) := by
    intro S
    have hDS : S ∈ D → S ∈ M := fun hs => hD hs
    simp only [K, Set.mem_sdiff, Set.mem_union, Finset.mem_coe, Finset.mem_sdiff]
    tauto
  have hc : Cardinal.mk ↥(M \ K) ≤ Cardinal.mk ↥(K \ M) := hM.2 K hK
  rw [h₁] at hc
  have hc' := hc.trans (Cardinal.mk_le_mk_of_subset h₂)
  rw [Finset.coe_sort_coe, Finset.coe_sort_coe, Cardinal.mk_coe_finset, Cardinal.mk_coe_finset] at hc'
  have hcard : (D \ E).card ≤ (E \ D).card := by exact_mod_cast hc'
  have hcardD := Finset.card_sdiff_add_card_inter D E
  have hcardE := Finset.card_sdiff_add_card_inter E D
  rw [Finset.inter_comm E D] at hcardE
  omega

private theorem tag_at {M : Set (Set Vertex)} (hM : IsIndepCover graph M) (x : ℕ) :
    ∃ A S, S ∈ family hM A ∧ base x ∈ S := by
  obtain ⟨S, hSM, hx⟩ := covered hM (base x)
  obtain ⟨A, ht⟩ := base_has_tag (hM.1 _ hSM) hx
  exact ⟨A, S, (mem_family hM).mpr ⟨hSM, ht⟩, hx⟩

private theorem not_strongly_minimal (M : Set (Set Vertex)) :
    ¬ IsStronglyMinimal graph M := by
  classical
  intro hM
  let h : IsIndepCover graph M := hM.1
  obtain ⟨A, S, hS, hx⟩ := tag_at h 0
  obtain ⟨B, T, hT, hy⟩ := tag_at h (bound A + 1)
  have hAB : A ≠ B := by
    rintro rfl
    obtain ⟨hTM, htT⟩ := (mem_family h).mp hT
    have := base_bound (h.1 _ hTM) htT hy
    omega
  let g := max (bound A) (bound B) + 1
  have hAg : bound A < g := Nat.lt_succ_of_le (le_max_left _ _)
  have hBg : bound B < g := Nat.lt_succ_of_le (le_max_right _ _)
  have hAne : A ≠ .inr g := fun he => hAg.ne (congrArg bound he)
  have hBne : B ≠ .inr g := fun he => hBg.ne (congrArg bound he)
  let D := (family h A ∪ family h B) ∪ family h (.inr g)
  let E := (inner_family A ∪ inner_family B) ∪ outer_family g
  have hD : (D : Set (Set Vertex)) ⊆ M := by
    intro X hX
    change X ∈ D at hX
    rcases Finset.mem_union.mp hX with hX | hX
    · rcases Finset.mem_union.mp hX with hX | hX
      · exact ((mem_family h).mp hX).1
      · exact ((mem_family h).mp hX).1
    · exact ((mem_family h).mp hX).1
  have hE {X : Set Vertex} (hX : X ∈ E) : graph.IsIndepSet X := by
    rcases Finset.mem_union.mp hX with hX | hX
    · rcases Finset.mem_union.mp hX with hX | hX
      · exact inner_family_independent hX
      · exact inner_family_independent hX
    · exact outer_family_independent hX
  have recover {X : Set Vertex} {v : Vertex} (hX : X ∈ D) (hv : v ∈ X) :
      ∃ Y ∈ E, v ∈ Y := by
    have hin (G : Group) (hG : bound G ≤ g) (hXG : X ∈ family h G)
        (hEG : inner_family G ⊆ inner_family A ∪ inner_family B) :
        ∃ Y ∈ E, v ∈ Y := by
      obtain ⟨hXM, htX⟩ := (mem_family h).mp hXG
      rcases replace_old (h.1 _ hXM) htX hv hG with ⟨Y, hY, hmem⟩ | ⟨Y, hY, hmem⟩
      · exact ⟨Y, Finset.mem_union_left _ (hEG hY), hmem⟩
      · exact ⟨Y, Finset.mem_union_right _ hY, hmem⟩
    rcases Finset.mem_union.mp hX with hX | hX
    · rcases Finset.mem_union.mp hX with hX | hX
      · exact hin A hAg.le hX (fun _ hY => Finset.mem_union_left _ hY)
      · exact hin B hBg.le hX (fun _ hY => Finset.mem_union_right _ hY)
    · obtain ⟨hXM, htX⟩ := (mem_family h).mp hX
      obtain ⟨Y, hY, hmem⟩ := outer_covers_pool (subset_pool (h.1 _ hXM) htX hv)
      exact ⟨Y, Finset.mem_union_right _ hY, hmem⟩
  have hK : IsIndepCover graph ((M \ (D : Set (Set Vertex))) ∪ (E : Set (Set Vertex))) := by
    constructor
    · intro X hX
      rcases hX with hX | hX
      · exact h.1 _ hX.1
      · exact hE hX
    · apply Set.eq_univ_iff_forall.mpr
      intro v
      obtain ⟨X, hXM, hv⟩ := covered h v
      apply Set.mem_sUnion.mpr
      by_cases hX : X ∈ D
      · obtain ⟨Y, hY, hmem⟩ := recover hX hv
        exact ⟨Y, Or.inr hY, hmem⟩
      · exact ⟨X, Or.inl ⟨hXM, hX⟩, hv⟩
  have hDE := finite_exchange hM D E hD hK
  have hDcard : D.card = (family h A).card + (family h B).card + (family h (.inr g)).card := by
    have hu : Disjoint (family h A ∪ family h B) (family h (.inr g)) :=
      Finset.disjoint_union_left.mpr ⟨family_disjoint h hAne, family_disjoint h hBne⟩
    change ((family h A ∪ family h B) ∪ family h (.inr g)).card = _
    rw [Finset.card_union_of_disjoint hu, Finset.card_union_of_disjoint (family_disjoint h hAB)]
  have hEcard : E.card ≤ cost A + cost B + (g + 1) := by
    have hh := Finset.card_union_le (inner_family A ∪ inner_family B) (outer_family g)
    have hj := Finset.card_union_le (inner_family A) (inner_family B)
    have hIA := inner_card A
    have hIB := inner_card B
    have hOG := outer_card g
    change ((inner_family A ∪ inner_family B) ∪ outer_family g).card ≤ _
    omega
  have hAC := active_count h hS hx
  have hBC := active_count h hT hy
  have hGC := auxiliary_count h g
  omega

end

end MO208962

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208962.main) := by
  intro h
  obtain ⟨M, hM⟩ := h MO208962.Vertex MO208962.graph
  exact MO208962.not_strongly_minimal M hM


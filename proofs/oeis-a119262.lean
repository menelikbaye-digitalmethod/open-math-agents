import OMAStatements.S_oeis_a119262

/-! Ludovic Schwob's conjecture for the Young–Fibonacci lattice, OEIS A119262.
For a nonempty lower ideal, retain the suffixes of its words starting with two.
These form a smaller ideal A. Its forced extension contains 2|A|+1 words.
Every other word extends one of |A|+1 chains by initial ones. Stars and bars
counts these independent extensions and gives the balanced-tree recurrence. -/

namespace OMA.A119262
open OMA.S_oeis_a119262 Finset
open scoped Classical

abbrev Word := List Bool

noncomputable def top (I : Finset Word) : Finset Word :=
  I.preimage (true :: ·) (fun _ _ _ _ e => List.cons.inj e |>.2)

@[simp] theorem mem_top {I : Finset Word} {w : Word} : w ∈ top I ↔ true::w ∈ I :=
  Finset.mem_preimage

theorem top_lower {I : Finset Word} (hi : lowerIdeal I) : lowerIdeal (top I) := by
  intro w hw v hv
  exact mem_top.mpr (hi _ (mem_top.mp hw) (by simp [predecessors,hv]))

private theorem empty_mem {I : Finset Word} (hi : lowerIdeal I) {w : Word} (hw : w ∈ I) :
    [] ∈ I := by
  induction w with
  | nil => exact hw
  | cons b w ih =>
    cases b
    · exact ih (hi _ hw (by simp [predecessors]))
    · have h : false::w ∈ I := hi _ hw (by simp [predecessors])
      exact ih (hi _ h (by simp [predecessors]))

private def base (A : Finset Word) : Finset Word :=
  insert [] (A.image (false::·) ∪ A.image (true::·))

@[simp] private theorem nil_base {A : Finset Word} : [] ∈ base A := by simp [base]

@[simp] private theorem cons_base {A : Finset Word} {b : Bool} {w : Word} :
    b::w ∈ base A ↔ w ∈ A := by cases b <;> simp [base]

private theorem base_card (A : Finset Word) : (base A).card = 2*A.card+1 := by
  have d : Disjoint (A.image (false::·)) (A.image (true::·)) := by
    apply Finset.disjoint_left.mpr
    intro w hw hv
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hw
    simp at hv
  rw [base,Finset.card_insert_of_notMem (by simp),Finset.card_union_of_disjoint d,
    Finset.card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2),
    Finset.card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2)]
  omega

private theorem base_subset {I : Finset Word} (hi : lowerIdeal I) (ne : I.Nonempty) :
    base (top I) ⊆ I := by
  intro w hw
  cases w with
  | nil => obtain ⟨w,hw⟩ := ne; exact empty_mem hi hw
  | cons b w =>
    have h := mem_top.mp (cons_base.mp hw)
    cases b
    · exact hi _ h (by simp [predecessors])
    · exact h

theorem base_bound {I : Finset Word} (hi : lowerIdeal I) (ne : I.Nonempty) :
    2*(top I).card+1 ≤ I.card := by
  rw [←base_card]
  exact Finset.card_le_card (base_subset hi ne)

private def root : Option Word → Word
  | none => []
  | some w => true::w

private def ray (r : Option Word) : ℕ → Word
  | 0 => root r
  | n+1 => false :: ray r n

private def splitRay : Word → Option Word × ℕ
  | [] => (none,0)
  | true::w => (some w,0)
  | false::w => let (r,n) := splitRay w; (r,n+1)

private theorem split_ray (r : Option Word) (n : ℕ) : splitRay (ray r n) = (r,n) := by
  induction n with
  | zero => cases r <;> rfl
  | succ n ih => simp [ray,splitRay,ih]

private theorem ray_split (w : Word) : ray (splitRay w).1 (splitRay w).2 = w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [splitRay,ray,root,ih]

private theorem ray_down {I : Finset Word} (hi : lowerIdeal I) (r : Option Word)
    {j n : ℕ} (hjn : j ≤ n) (hw : ray r n ∈ I) : ray r j ∈ I := by
  induction n with
  | zero => simpa only [show j=0 by omega] using hw
  | succ n ih =>
    by_cases eq : j=n+1
    · simpa [eq] using hw
    · exact ih (by omega) (hi _ hw (by simp [ray,predecessors]))

private theorem exists_missing (I : Finset Word) (r : Option Word) : ∃ n, ray r n ∉ I := by
  by_contra! h
  have inj : Function.Injective (ray r) := fun i j e => by
    have := congrArg (fun w => (splitRay w).2) e
    simpa only [split_ray] using this
  have sub : (Finset.range (I.card+1)).image (ray r) ⊆ I := by
    intro w hw
    obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hw
    exact h n
  have c := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Finset.card_range] at c
  omega

private noncomputable def height (I : Finset Word) (r : Option Word) : ℕ :=
  Nat.find (exists_missing I r)

private theorem ray_mem {I : Finset Word} (hi : lowerIdeal I) (r : Option Word) (n : ℕ) :
    ray r n ∈ I ↔ n < height I r := by
  constructor
  · intro h
    by_contra! le
    exact Nat.find_spec (exists_missing I r) (ray_down hi r le h)
  · intro lt
    exact of_not_not (Nat.find_min (exists_missing I r) lt)

private theorem inside_base {A : Finset Word} (ha : lowerIdeal A) : A ⊆ base A := by
  intro w hw
  cases w with
  | nil => exact nil_base
  | cons b w =>
    apply cons_base.mpr
    cases b
    · exact ha _ hw (by simp [predecessors])
    · have hw' : false::w ∈ A := ha _ hw (by simp [predecessors])
      exact ha _ hw' (by simp [predecessors])

private theorem base_lower {A : Finset Word} (ha : lowerIdeal A) : lowerIdeal (base A) := by
  intro w hw v hv
  cases w with
  | nil => simp [predecessors] at hv
  | cons b w =>
    have wa := cons_base.mp hw
    cases b
    · obtain rfl : v=w := by simpa [predecessors] using hv
      exact inside_base ha wa
    · rcases Finset.mem_insert.mp hv with rfl | h
      · exact cons_base.mpr wa
      · obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
        exact cons_base.mpr (ha _ wa hu)

private def raw {A : Finset Word} (r : Option (↥A)) : Option Word := r.map Subtype.val

private theorem raw_inj {A : Finset Word} : Function.Injective (raw (A:=A)) := by
  intro r s hs
  cases r with
  | none => cases s <;> first | rfl | contradiction
  | some x =>
    cases s with
    | none => contradiction
    | some y => exact congrArg some (Subtype.ext (Option.some.inj hs))

private noncomputable def expand {A : Finset Word} (h : Option (↥A) → ℕ) : Finset Word :=
  Finset.univ.biUnion fun r => (Finset.range (h r)).image (ray (raw r))

private theorem expand_mem {A : Finset Word} (h : Option (↥A) → ℕ) (w : Word) :
    w ∈ expand h ↔ ∃ r i, i < h r ∧ ray (raw r) i = w := by simp [expand]

private theorem ray_inj {A : Finset Word} {r s : Option (↥A)} {i j : ℕ}
    (e : ray (raw r) i = ray (raw s) j) : r=s ∧ i=j := by
  have h := congrArg splitRay e
  simp only [split_ray,Prod.mk.injEq] at h
  exact ⟨raw_inj h.1,h.2⟩

private theorem ray_expand {A : Finset Word} (h : Option (↥A) → ℕ) (r : Option (↥A)) (i : ℕ) :
    ray (raw r) i ∈ expand h ↔ i < h r := by
  rw [expand_mem]
  constructor
  · rintro ⟨s,j,lt,eq⟩
    obtain ⟨rfl,rfl⟩ := ray_inj eq
    exact lt
  · intro lt
    exact ⟨r,i,lt,rfl⟩

private theorem expand_card {A : Finset Word} (h : Option (↥A) → ℕ) :
    (expand h).card = ∑ r,h r := by
  unfold expand
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_image_of_injective _ (fun i j e => (ray_inj e).2), Finset.card_range]
  · intro r _ s _ neq
    apply Finset.disjoint_left.mpr
    intro w ha hb
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp hb
    exact neq (ray_inj eq.symm).1

private theorem decompose {I : Finset Word} (hi : lowerIdeal I) (A : Finset Word)
    (ht : top I = A) : expand (fun r : Option (↥A) => height I (raw r)) = I := by
  ext w
  rw [expand_mem]
  constructor
  · rintro ⟨r,j,hj,rfl⟩
    exact (ray_mem hi _ _).mpr hj
  · intro hw
    obtain ⟨r,n,wn⟩ : ∃ r n, ray r n = w := ⟨_,_,ray_split w⟩
    subst w
    cases r with
    | none => exact ⟨none,n,(ray_mem hi _ _).mp hw,rfl⟩
    | some w =>
      have root_mem := ray_down hi (some w) (Nat.zero_le n) hw
      have ha : w ∈ A := ht ▸ mem_top.mpr root_mem
      exact ⟨some ⟨w,ha⟩,n,(ray_mem hi _ _).mp hw,rfl⟩

private theorem top_base (A : Finset Word) : top (base A) = A := by ext; simp

private noncomputable def floors (A : Finset Word) (r : Option (↥A)) := height (base A) (raw r)

private noncomputable def extend (A : Finset Word) (g : Option (↥A) → ℕ) : Finset Word :=
  expand (fun r => floors A r + g r)

private theorem base_extend {A : Finset Word} (ha : lowerIdeal A) (g : Option (↥A) → ℕ) :
    base A ⊆ extend A g := by
  intro w hw
  rw [←decompose (base_lower ha) A (top_base A),expand_mem] at hw
  obtain ⟨r,n,lt,rfl⟩ := hw
  exact (ray_expand _ r n).mpr (lt.trans_le (Nat.le_add_right _ _))

private theorem extend_top {A : Finset Word} (ha : lowerIdeal A) (g : Option (↥A) → ℕ) :
    top (extend A g) = A := by
  ext w
  rw [mem_top]
  constructor
  · intro hw
    obtain ⟨r,n,_,eq⟩ := (expand_mem _ _).mp hw
    have he := congrArg splitRay eq
    rw [split_ray] at he
    have first : raw r = some w := congrArg Prod.fst he
    cases r with
    | none => cases first
    | some v => have e : v.val = w := Option.some.inj first; exact e ▸ v.property
  · intro hw
    exact base_extend ha g (cons_base.mpr hw)

private theorem extend_lower {A : Finset Word} (ha : lowerIdeal A) (g : Option (↥A) → ℕ) :
    lowerIdeal (extend A g) := by
  intro w hw v hv
  obtain ⟨r,n,lt,rfl⟩ := (expand_mem _ _).mp hw
  cases n with
  | zero =>
    apply base_extend ha g
    apply base_lower ha _ _ hv
    cases r with
    | none => exact nil_base
    | some v => exact cons_base.mpr v.property
  | succ n =>
    obtain rfl : v = ray (raw r) n := by simpa [ray,predecessors] using hv
    exact (ray_expand _ r n).mpr (Nat.lt_of_succ_lt lt)

private theorem extend_card {A : Finset Word} (ha : lowerIdeal A) (g : Option (↥A) → ℕ) :
    (extend A g).card = (2*A.card+1) + ∑ r, g r := by
  have floor_count := congrArg Finset.card (decompose (base_lower ha) A (top_base A))
  rw [expand_card,base_card] at floor_count
  rw [extend,expand_card,Finset.sum_add_distrib]
  exact congrArg (· + ∑ r,g r) floor_count

private noncomputable def extra (A I : Finset Word) (r : Option (↥A)) : ℕ :=
  height I (raw r) - floors A r

private theorem recover {A I : Finset Word} (ha : lowerIdeal A) (hi : lowerIdeal I)
    (ne : I.Nonempty) (ht : top I = A) : extend A (extra A I) = I := by
  change expand (fun r => floors A r + extra A I r) = I
  calc
    _ = expand (fun r : Option (↥A) => height I (raw r)) := by
      apply congrArg expand
      funext r
      have sub : base A ⊆ I := ht ▸ base_subset hi ne
      have le : floors A r ≤ height I (raw r) := by
        by_contra! bad
        have mem := (ray_mem (base_lower ha) (raw r) (height I (raw r))).mpr bad
        have lt := (ray_mem hi _ _).mp (sub mem)
        exact lt_irrefl _ lt
      unfold extra
      omega
    _ = I := decompose hi A ht

private theorem extra_extend {A : Finset Word} (ha : lowerIdeal A) (g : Option (↥A) → ℕ) :
    extra A (extend A g) = g := by
  funext r
  have cuts (i : ℕ) : i < height (extend A g) (raw r) ↔ i < floors A r + g r :=
    (ray_mem (extend_lower ha g) _ _).symm.trans (ray_expand _ _ _)
  have c := cuts (floors A r + g r)
  have b := cuts (height (extend A g) (raw r))
  unfold extra
  omega

noncomputable def fiberEquiv (A : Finset Word) (hA : lowerIdeal A) (m : ℕ)
    (hm : 2*A.card+1 ≤ m) :
    {I : Finset Word // (lowerIdeal I ∧ I.card = m) ∧ top I = A} ≃
      {h : Option (↥A) → ℕ // ∑ i, h i = m-(2*A.card+1)} where
  toFun I := ⟨extra A I.val,by
    obtain ⟨⟨hi,hc⟩,ht⟩ := I.property
    have ne : I.val.Nonempty := Finset.card_pos.mp (by omega)
    have card := extend_card hA (extra A I.val)
    rw [recover hA hi ne ht,hc] at card
    omega⟩
  invFun h := ⟨extend A h.val, ⟨extend_lower hA _,by
    rw [extend_card hA, h.property]
    omega⟩, extend_top hA _⟩
  left_inv I := by
    obtain ⟨⟨hi,hc⟩,ht⟩ := I.property
    exact Subtype.ext (recover hA hi (Finset.card_pos.mp (by omega)) ht)
  right_inv h := Subtype.ext (extra_extend hA h.val)

end OMA.A119262

namespace OMA.A119262.Count
open OMA.S_oeis_a119262
open Finset
open scoped Classical

abbrev Word := List Bool
abbrev Ideals (m : ℕ) := {I : Finset Word // lowerIdeal I ∧ I.card = m}
abbrev Keys (m : ℕ) := ↥(Icc 1 ((m+1)/2))
abbrev Index (m : ℕ) := (k : Keys m) × Ideals (k.val-1)
abbrev Heights (A : Finset Word) (m : ℕ) :=
  {h : Option ↥A → ℕ // ∑ i, h i = m-(2*A.card+1)}

theorem index_ext {m : ℕ} {u v : Index m} (eq : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨⟨k,hk⟩,⟨A,ha,hA⟩⟩
  rcases v with ⟨⟨l,hl⟩,⟨B,hb,hB⟩⟩
  change A = B at eq
  subst B
  have kl := (mem_Icc.mp hk).1
  have ll := (mem_Icc.mp hl).1
  change A.card = k-1 at hA
  change A.card = l-1 at hB
  have : k=l := by omega
  subst l
  rfl

noncomputable def group {m : ℕ} (hm : 0 < m)
    (top : Finset Word → Finset Word)
    (closed : ∀ I, lowerIdeal I → lowerIdeal (top I))
    (bound : ∀ I, lowerIdeal I → I.Nonempty → 2*(top I).card+1 ≤ I.card)
    (i : Ideals m) : Index m := by
  have hi := i.2
  have nonempty : i.val.Nonempty := card_pos.mp (by rwa [hi.2])
  have b := bound i.val hi.1 nonempty
  rw [hi.2] at b
  exact ⟨⟨(top i.val).card+1,mem_Icc.mpr ⟨by omega,by omega⟩⟩,
    ⟨top i.val,closed i.val hi.1,by simp⟩⟩

noncomputable def unpack {m : ℕ} (hm : 0 < m)
    (top : Finset Word → Finset Word)
    (closed : ∀ I, lowerIdeal I → lowerIdeal (top I))
    (bound : ∀ I, lowerIdeal I → I.Nonempty → 2*(top I).card+1 ≤ I.card)
    (i : Index m) :
    {x : Ideals m // group hm top closed bound x = i} ≃
    {I : Finset Word // (lowerIdeal I ∧ I.card=m) ∧ top I = i.2.val} where
  toFun x := ⟨x.1.val,x.1.property,congrArg (fun j : Index m => j.2.val) x.2⟩
  invFun x := ⟨⟨x.1,x.2.1⟩,index_ext x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem height_count {A : Finset Word} {m k : ℕ} (hk : 1≤k)
    (hA : A.card = k-1) (bound : 2*A.card+1 ≤ m) :
    Nat.card (Heights A m) = (m+1-k-1).choose (k-1) := by
  classical
  let t := m-(2*A.card+1)
  let eqv := Sym.equivNatSumOfFintype (Option ↥A) t
  calc
    Nat.card (Heights A m) = Nat.card (Sym (Option ↥A) t) := Nat.card_congr eqv.symm
    _ = (Fintype.card (Option ↥A)+t-1).choose t := by
      rw [Nat.card_eq_fintype_card,Sym.card_sym_eq_choose]
    _ = (m+1-k-1).choose (k-1) := by
      simp only [Fintype.card_option,Fintype.card_coe]
      have htop : A.card+1+t-1=m+1-k-1 := by dsimp [t]; omega
      rw [htop]
      have bottom : m+1-k-1-(k-1)=t := by dsimp [t]; omega
      rw [← bottom,Nat.choose_symm (by omega)]

theorem enumerate (top : Finset Word → Finset Word)
    (closed : ∀ I, lowerIdeal I → lowerIdeal (top I))
    (bound : ∀ I, lowerIdeal I → I.Nonempty → 2*(top I).card+1 ≤ I.card)
    (fiber : ∀ A : Finset Word, lowerIdeal A → ∀ m, 2*A.card+1 ≤ m →
      {I : Finset Word // (lowerIdeal I ∧ I.card=m) ∧ top I=A} ≃ Heights A m)
    (a : ℕ → ℕ) (one : a 1=1)
    (rec : ∀ n, 2≤n → a n=∑ k∈Icc 1 (n/2), a k*(n-k-1).choose (k-1)) :
    ∀ m, Finite (Ideals m) ∧ Nat.card (Ideals m) = a (m+1) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases zero : m=0
    · subst m
      let e : Ideals 0 ≃ Unit := {
        toFun := fun _ => ()
        invFun := fun _ => ⟨∅,by simp [lowerIdeal]⟩
        left_inv := by intro x; apply Subtype.ext; exact (card_eq_zero.mp x.2.2).symm
        right_inv := by intro x; cases x; rfl }
      exact ⟨Finite.of_equiv Unit e.symm,by simpa [one] using Nat.card_congr e⟩
    have hm : 0 < m := by omega
    have smaller (k : Keys m) : k.val-1 < m := by
      have := (mem_Icc.mp k.2).2
      omega
    let kid (k : Keys m) : Finite (Ideals (k.val-1)) := (ih _ (smaller k)).1
    let instK (k : Keys m) : Fintype (Ideals (k.val-1)) := Fintype.ofFinite _
    let hei (i : Index m) : Finite (Heights i.2.val m) :=
      Finite.of_equiv (Sym (Option ↥i.2.val) _) (Sym.equivNatSumOfFintype _ _)
    let instH (i : Index m) : Fintype (Heights i.2.val m) := Fintype.ofFinite _
    have bnd (i : Index m) : 2*i.2.val.card+1 ≤ m := by
      have hk := mem_Icc.mp i.1.2
      have hA := i.2.2.2
      omega
    let split : Ideals m ≃ (i : Index m) × Heights i.2.val m :=
      (Equiv.sigmaFiberEquiv (group hm top closed bound)).symm.trans
        (Equiv.sigmaCongrRight fun i => (unpack hm top closed bound i).trans
          (fiber i.2.val i.2.2.1 m (bnd i)))
    refine ⟨Finite.of_equiv _ split.symm,?_⟩
    rw [Nat.card_congr split,Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.sum_sigma]
    rw [rec (m+1) (by omega)]
    conv_rhs => rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro k _
    have hk := (mem_Icc.mp k.2).1
    have sub := (ih _ (smaller k)).2
    have hk' : k.val-1+1=k.val := by omega
    rw [hk'] at sub
    calc
      _ = ∑ _j : Ideals (k.val-1), (m+1-k.val-1).choose (k.val-1) := by
        apply Finset.sum_congr rfl
        intro j _
        exact (Nat.card_eq_fintype_card.symm.trans
          (height_count hk j.2.2 (bnd ⟨k,j⟩)))
      _ = _ := by simp [← Nat.card_eq_fintype_card,sub]

end OMA.A119262.Count

theorem OMA.solution : type_of% @OMA.S_oeis_a119262.main := by
  intro a _ one recurrence m
  exact (OMA.A119262.Count.enumerate OMA.A119262.top
    (fun _ => OMA.A119262.top_lower) (fun _ => OMA.A119262.base_bound)
    OMA.A119262.fiberEquiv a one recurrence m).2

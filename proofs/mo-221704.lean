import OMAStatements.S_mo_221704

/-
Crux: Let C be the additive group of ZMod 94643 and D the additive group
of ZMod 105, with b in D acting on C by multiplication by 8194 ^ b.val.
For every normal subgroup H of the semidirect product C ⋊ D, and every
a in C and b in D, (a,b) belongs to H if and only if both (a,0) and (0,b)
belong to H. Conjugating (a,b) by (0,1) and multiplying by (a,b)⁻¹
gives ((8194 - 1) * a,0), whose 35533rd power is (a,0).
-/

namespace OMA.Mo221704

open S_mo_221704 Multiplicative SemidirectProduct

private abbrev C := Multiplicative (ZMod 94643)
private abbrev D := Multiplicative (ZMod 105)

private def multiplier : (ZMod 94643)ˣ where
  val := 8194
  inv := 22627
  val_inv := by decide
  inv_val := by decide

private lemma multiplier_pow : multiplier ^ 105 = 1 := by
  apply Units.ext
  change ((8194 : ℕ) : ZMod 94643) ^ 105 = ((1 : ℕ) : ZMod 94643)
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
  decide

private def scalar : D →* (ZMod 94643)ˣ where
  toFun b := multiplier ^ b.toAdd.val
  map_one' := by change multiplier ^ 0 = 1; simp
  map_mul' b c := by
    change multiplier ^ (b.toAdd + c.toAdd).val =
      multiplier ^ b.toAdd.val * multiplier ^ c.toAdd.val
    rw [ZMod.val_add, ← pow_add]
    symm
    exact pow_eq_pow_mod _ multiplier_pow

private def scalarAut (n : ℕ) : (ZMod n)ˣ →* MulAut (Multiplicative (ZMod n)) where
  toFun s :=
    { toFun := fun a => ofAdd ((s : ZMod n) * a.toAdd)
      invFun := fun a => ofAdd ((↑s⁻¹ : ZMod n) * a.toAdd)
      left_inv := fun a => by
        change (↑s⁻¹ : ZMod n) * ((s : ZMod n) * a.toAdd) = a.toAdd
        rw [← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun a => by
        change (s : ZMod n) * ((↑s⁻¹ : ZMod n) * a.toAdd) = a.toAdd
        rw [← mul_assoc, Units.mul_inv, one_mul]
      map_mul' := fun a b => by
        change (s : ZMod n) * (a.toAdd + b.toAdd) =
          (s : ZMod n) * a.toAdd + (s : ZMod n) * b.toAdd
        rw [mul_add] }
  map_one' := by
    ext a
    change (1 : ZMod n) * a.toAdd = a.toAdd
    rw [one_mul]
  map_mul' s t := by
    ext a
    change (s : ZMod n) * (t : ZMod n) * a.toAdd =
      (s : ZMod n) * ((t : ZMod n) * a.toAdd)
    rw [mul_assoc]

private def action : D →* MulAut C := (scalarAut 94643).comp scalar

private abbrev G := C ⋊[action] D

private lemma action_apply (b : D) (a : C) :
    (action b a).toAdd = (scalar b : ZMod 94643) * a.toAdd := rfl

private lemma scalar_one_generator : (scalar (ofAdd (1 : ZMod 105)) : ZMod 94643) = 8194 := by
  change ((multiplier ^ 1 : (ZMod 94643)ˣ) : ZMod 94643) = 8194
  rw [pow_one]
  rfl

private lemma conj_inr (d : D) (g : G) :
    inr d * g * (inr d)⁻¹ = inl (action d g.left) * inr g.right := by
  apply SemidirectProduct.ext
  · simp
  · simp

private lemma normal_split (H : Subgroup G) (hN : H.Normal) (g : G) :
    g ∈ H ↔ (inl g.left : G) ∈ H ∧ (inr g.right : G) ∈ H := by
  constructor
  · intro hg
    let d : D := ofAdd (1 : ZMod 105)
    have hc := H.mul_mem (hN.conj_mem g hg (inr d)) (H.inv_mem hg)
    rw [conj_inr] at hc
    have he : inl (action d g.left) * inr g.right * g⁻¹ =
        (inl (action d g.left * g.left⁻¹) : G) := by
      have hg' : g⁻¹ = (inl g.left * inr g.right)⁻¹ :=
        congrArg Inv.inv (inl_left_mul_inr_right g).symm
      rw [hg', mul_inv_rev, mul_assoc, ← mul_assoc (inr g.right), mul_inv_cancel,
        one_mul, ← map_inv, ← map_mul]
    rw [he] at hc
    have ha := H.pow_mem hc 35533
    rw [← map_pow] at ha
    have hh : (action d g.left * g.left⁻¹) ^ 35533 = g.left := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_mul, toAdd_inv, action_apply, nsmul_eq_mul]
      change (35533 : ZMod 94643) *
        ((scalar d : ZMod 94643) * g.left.toAdd + -g.left.toAdd) = g.left.toAdd
      rw [show d = ofAdd (1 : ZMod 105) from rfl, scalar_one_generator,
        ← sub_eq_add_neg, ← sub_one_mul, ← mul_assoc]
      have h : (35533 : ZMod 94643) * (8194 - 1) = 1 := by decide
      rw [h, one_mul]
    rw [hh] at ha
    refine ⟨ha, ?_⟩
    have hgr : inl g.left * inr g.right ∈ H := by simpa only [inl_left_mul_inr_right] using hg
    simpa only [inv_mul_cancel_left] using H.mul_mem (H.inv_mem ha) hgr
  · rintro ⟨ha, hb⟩
    simpa only [inl_left_mul_inr_right] using H.mul_mem ha hb


private structure Coordinates (n : ℕ) where
  p : Fin 3 → ℕ
  prime : ∀ i, (p i).Prime
  proj : ∀ i, ZMod n →+* ZMod (p i)
  atom : Fin 3 → ZMod n
  proj_atom : ∀ i j, proj i (atom j) = if i = j then 1 else 0
  jointly_injective : ∀ {x y}, (∀ i, proj i x = proj i y) → x = y

private def primes (p q r : ℕ) (i : Fin 3) : ℕ :=
  if i = 0 then p else if i = 1 then q else r

private def residues (p q r : ℕ) (i : Fin 3) :
    ZMod (p * q * r) →+* ZMod (primes p q r i) :=
  ZMod.castHom (by
    fin_cases i
    · exact dvd_mul_of_dvd_left (dvd_mul_right p q) r
    · exact dvd_mul_of_dvd_left (dvd_mul_left q p) r
    · exact dvd_mul_left r (p * q)) _

private lemma residues_injective (p q r : ℕ) [NeZero (p * q * r)]
    (hpq : p.Coprime q) (hpqr : (p * q).Coprime r)
    {x y : ZMod (p * q * r)} (h : ∀ i, residues p q r i x = residues p q r i y) :
    x = y := by
  have hm (i : Fin 3) : x.val ≡ y.val [MOD primes p q r i] := by
    have hi := h i
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, map_natCast, map_natCast,
      ZMod.natCast_eq_natCast_iff] at hi
    exact hi
  have hp : x.val ≡ y.val [MOD p] := hm 0
  have hq : x.val ≡ y.val [MOD q] := hm 1
  have hr : x.val ≡ y.val [MOD r] := hm 2
  have ht := (Nat.modEq_and_modEq_iff_modEq_mul hpqr).mp
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul hpq).mp ⟨hp, hq⟩, hr⟩
  apply ZMod.val_injective
  exact ht.eq_of_lt_of_lt x.val_lt y.val_lt

private def threeAtoms {n : ℕ} (a b c : ZMod n) (i : Fin 3) : ZMod n :=
  if i = 0 then a else if i = 1 then b else c

private def leftCoords : Coordinates 94643 where
  p := primes 31 43 71
  prime := by intro i; fin_cases i <;> decide
  proj := residues 31 43 71
  atom := threeAtoms 88537 59427 41323
  proj_atom := by intro i j; fin_cases i <;> fin_cases j <;> decide
  jointly_injective := residues_injective 31 43 71 (by decide) (by decide)

private def rightCoords : Coordinates 105 where
  p := primes 3 5 7
  prime := by intro i; fin_cases i <;> decide
  proj := residues 3 5 7
  atom := threeAtoms 70 21 15
  proj_atom := by intro i j; fin_cases i <;> fin_cases j <;> decide
  jointly_injective := residues_injective 3 5 7 (by decide) (by decide)

private lemma scalar_mem {n : ℕ} [NeZero n] (H : Subgroup (Multiplicative (ZMod n)))
    (s x : ZMod n) (hx : ofAdd x ∈ H) : ofAdd (s * x) ∈ H := by
  rw [← ZMod.natCast_zmod_val s, ← nsmul_eq_mul, ofAdd_nsmul]
  exact H.pow_mem hx s.val

private lemma atom_mem_of_proj_ne_zero {n : ℕ} [NeZero n] (P : Coordinates n)
    (H : Subgroup (Multiplicative (ZMod n))) (i : Fin 3) {x : ZMod n}
    (hx : ofAdd x ∈ H) (hi : P.proj i x ≠ 0) : ofAdd (P.atom i) ∈ H := by
  let : Fact (P.p i).Prime := ⟨P.prime i⟩
  let : NeZero (P.p i) := ⟨(P.prime i).ne_zero⟩
  let s := (P.proj i x)⁻¹
  have he : (s.val : ZMod n) * (P.atom i * x) = P.atom i := by
    apply P.jointly_injective
    intro j
    simp only [map_mul, map_natCast, P.proj_atom]
    by_cases h : j = i
    · subst j
      simp [s, hi]
    · simp [h]
  rw [← he]
  exact scalar_mem H _ _ (scalar_mem H _ _ hx)

private lemma mem_of_atoms {n : ℕ} [NeZero n] (P : Coordinates n)
    (H : Subgroup (Multiplicative (ZMod n))) (x : ZMod n)
    (hx : ∀ i, P.proj i x ≠ 0 → ofAdd (P.atom i) ∈ H) : ofAdd x ∈ H := by
  let piece (i : Fin 3) : ZMod n := ((P.proj i x).val : ZMod n) * P.atom i
  have hm (i : Fin 3) : ofAdd (piece i) ∈ H := by
    by_cases hi : P.proj i x = 0
    · simp [piece, hi, show ofAdd (0 : ZMod n) = 1 from rfl]
    · exact scalar_mem H _ _ (hx i hi)
  have he : (∑ i, piece i) = x := by
    apply P.jointly_injective
    intro j
    let : NeZero (P.p j) := ⟨(P.prime j).ne_zero⟩
    simp [piece, P.proj_atom, mul_ite]
  rw [← he, Fin.sum_univ_three]
  exact H.mul_mem (H.mul_mem (hm 0) (hm 1)) (hm 2)


private def low (i : Fin 3) : DiagramVertex :=
  if i = 0 then .v1 else if i = 1 then .v2 else .v3

private def high (i : Fin 3) : DiagramVertex :=
  if i = 0 then .v4 else if i = 1 then .v5 else .v6

private lemma diagram_edge {v w : DiagramVertex} (h : diagramBelow v w) :
    ∃ i j, v = low i ∧ w = high j ∧ diagramBelow (low i) (high j) := by
  cases v <;> cases w <;> simp only [diagramBelow] at h <;> try contradiction
  · exact ⟨0, 0, rfl, rfl, trivial⟩
  · exact ⟨0, 1, rfl, rfl, trivial⟩
  · exact ⟨1, 0, rfl, rfl, trivial⟩
  · exact ⟨1, 2, rfl, rfl, trivial⟩
  · exact ⟨2, 1, rfl, rfl, trivial⟩
  · exact ⟨2, 2, rfl, rfl, trivial⟩

private lemma all_vertices {P : DiagramVertex → Prop}
    (hl : ∀ i, P (low i)) (hr : ∀ j, P (high j)) (v : DiagramVertex) : P v := by
  cases v
  · exact hl 0
  · exact hl 1
  · exact hl 2
  · exact hr 0
  · exact hr 1
  · exact hr 2

private def leftAtom (i : Fin 3) : G := inl (ofAdd (leftCoords.atom i))
private def rightAtom (j : Fin 3) : G := inr (ofAdd (rightCoords.atom j))

private def probe : DiagramVertex → G
  | .v1 => leftAtom 0
  | .v2 => leftAtom 1
  | .v3 => leftAtom 2
  | .v4 => rightAtom 0
  | .v5 => rightAtom 1
  | .v6 => rightAtom 2

private lemma probe_low (i : Fin 3) : probe (low i) = leftAtom i := by
  fin_cases i <;> rfl

private lemma probe_high (j : Fin 3) : probe (high j) = rightAtom j := by
  fin_cases j <;> rfl

private def scalarAt (i : Fin 3) : D →* (ZMod (leftCoords.p i))ˣ :=
  (Units.map (leftCoords.proj i).toMonoidHom).comp scalar

private lemma scalarAt_trivial (i j : Fin 3) :
    scalarAt i (ofAdd (rightCoords.atom j)) = 1 ↔ ¬ diagramBelow (low i) (high j) := by
  fin_cases i <;> fin_cases j <;> simp [low, high, diagramBelow] <;> decide

private lemma force_left (H : Subgroup G) (hN : H.Normal) (i j : Fin 3)
    (he : diagramBelow (low i) (high j)) (hj : rightAtom j ∈ H) : leftAtom i ∈ H := by
  let b : D := ofAdd (rightCoords.atom j)
  let a : C := ofAdd (1 : ZMod 94643)
  have hc := H.mul_mem (hN.conj_mem _ hj (inl a)) (H.inv_mem hj)
  change inl a * inr b * (inl a)⁻¹ * (inr b)⁻¹ ∈ H at hc
  have heq : inl a * inr b * (inl a)⁻¹ * (inr b)⁻¹ =
      (inl (a * (action b a)⁻¹) : G) := by
    apply SemidirectProduct.ext <;> simp
  rw [heq] at hc
  apply atom_mem_of_proj_ne_zero leftCoords (H.comap (inl : C →* G)) i hc
  intro hz
  have hs : scalarAt i b = 1 := by
    apply Units.ext
    change leftCoords.proj i (scalar b : ZMod 94643) = 1
    rw [toAdd_inv, action_apply] at hz
    change leftCoords.proj i (1 + -((scalar b : ZMod 94643) * 1)) = 0 at hz
    rw [← sub_eq_add_neg, map_sub, mul_one, map_one, sub_eq_zero] at hz
    exact hz.symm
  exact (scalarAt_trivial i j).mp hs he

private def support (H : {H : Subgroup G // H.Normal}) : LowerSet DiagramVertex where
  carrier := {v | probe v ∈ H.1}
  lower' := by
    intro w v hvw hw
    change v = w ∨ diagramBelow v w at hvw
    change probe w ∈ H.1 at hw
    change probe v ∈ H.1
    rcases hvw with rfl | he
    · exact hw
    · obtain ⟨i, j, rfl, rfl, hij⟩ := diagram_edge he
      rw [probe_high] at hw
      rw [probe_low]
      exact force_left H.1 H.2 i j hij hw

private lemma coord_le {n : ℕ} [NeZero n] (P : Coordinates n)
    {H K : Subgroup (Multiplicative (ZMod n))}
    (h : ∀ i, ofAdd (P.atom i) ∈ H → ofAdd (P.atom i) ∈ K) : H ≤ K := by
  intro x hx
  apply mem_of_atoms P K x.toAdd
  intro i hi
  exact h i (atom_mem_of_proj_ne_zero P H i hx hi)

private def supportEmbedding : {H : Subgroup G // H.Normal} ↪o LowerSet DiagramVertex :=
  OrderEmbedding.ofMapLEIff support (by
    intro H K
    constructor
    · intro h
      have hl : H.1.comap (inl : C →* G) ≤ K.1.comap inl :=
        coord_le leftCoords (fun i hi => by
          have hh : low i ∈ support H := by
            change probe (low i) ∈ H.1
            rwa [probe_low]
          have hk := h hh
          change probe (low i) ∈ K.1 at hk
          rwa [probe_low] at hk)
      have hr : H.1.comap (inr : D →* G) ≤ K.1.comap inr :=
        coord_le rightCoords (fun j hj => by
          have hh : high j ∈ support H := by
            change probe (high j) ∈ H.1
            rwa [probe_high]
          have hk := h hh
          change probe (high j) ∈ K.1 at hk
          rwa [probe_high] at hk)
      intro g hg
      obtain ⟨ha, hb⟩ := (normal_split H.1 H.2 g).mp hg
      exact (normal_split K.1 K.2 g).mpr ⟨hl ha, hr hb⟩
    · intro h v hv
      exact h hv)

private def leftResidue (i : Fin 3) :
    C →* Multiplicative (ZMod (leftCoords.p i)) :=
  (leftCoords.proj i).toAddMonoidHom.toMultiplicative

private def leftTest (i : Fin 3) :
    G →* SemidirectProduct (Multiplicative (ZMod (leftCoords.p i)))
      (ZMod (leftCoords.p i))ˣ (scalarAut (leftCoords.p i)) :=
  SemidirectProduct.map (leftResidue i) (scalarAt i) (by
    intro b
    apply MonoidHom.ext
    intro a
    change leftCoords.proj i ((scalar b : ZMod 94643) * a.toAdd) =
      leftCoords.proj i (scalar b : ZMod 94643) * leftCoords.proj i a.toAdd
    exact map_mul _ _ _)

private def rightTest (j : Fin 3) : G →* Multiplicative (ZMod (rightCoords.p j)) :=
  (rightCoords.proj j).toAddMonoidHom.toMultiplicative.comp rightHom

private lemma leftTest_leftAtom (i k : Fin 3) :
    leftTest i (leftAtom k) = 1 ↔ i ≠ k := by
  rw [leftAtom, leftTest, map_inl, ← map_one (inl : _ →* _), inl_inj]
  change leftCoords.proj i (leftCoords.atom k) = 0 ↔ i ≠ k
  rw [leftCoords.proj_atom]
  by_cases h : i = k
  · subst k
    have : Nontrivial (ZMod (leftCoords.p i)) := by
      let : Fact (1 < leftCoords.p i) := ⟨(leftCoords.prime i).one_lt⟩
      infer_instance
    simp
  · simp [h]

private lemma leftTest_rightAtom (i j : Fin 3) :
    leftTest i (rightAtom j) = 1 ↔ ¬ diagramBelow (low i) (high j) := by
  rw [rightAtom, leftTest, map_inr, ← map_one (inr : _ →* _), inr_inj]
  exact scalarAt_trivial i j

private lemma rightTest_leftAtom (j i : Fin 3) : rightTest j (leftAtom i) = 1 := by
  simp [rightTest, leftAtom]

private lemma rightTest_rightAtom (j k : Fin 3) :
    rightTest j (rightAtom k) = 1 ↔ j ≠ k := by
  change rightCoords.proj j (rightCoords.atom k) = 0 ↔ j ≠ k
  rw [rightCoords.proj_atom]
  by_cases h : j = k
  · subst k
    have : Nontrivial (ZMod (rightCoords.p j)) := by
      let : Fact (1 < rightCoords.p j) := ⟨(rightCoords.prime j).one_lt⟩
      infer_instance
    simp
  · simp [h]

private def fromLower (S : LowerSet DiagramVertex) : Subgroup G :=
  (⨅ (i : Fin 3) (_ : low i ∉ S), (leftTest i).ker) ⊓
  (⨅ (j : Fin 3) (_ : high j ∉ S), (rightTest j).ker)

private lemma fromLower_normal (S : LowerSet DiagramVertex) : (fromLower S).Normal := by
  unfold fromLower
  have := Subgroup.normal_iInf_normal (fun i : Fin 3 =>
    Subgroup.normal_iInf_normal (fun _ : low i ∉ S => (leftTest i).normal_ker))
  have := Subgroup.normal_iInf_normal (fun j : Fin 3 =>
    Subgroup.normal_iInf_normal (fun _ : high j ∉ S => (rightTest j).normal_ker))
  infer_instance

private lemma fromLower_mem (S : LowerSet DiagramVertex) (g : G) :
    g ∈ fromLower S ↔
      (∀ i, low i ∉ S → leftTest i g = 1) ∧
      (∀ j, high j ∉ S → rightTest j g = 1) := by
  simp only [fromLower, Subgroup.mem_inf, Subgroup.mem_iInf, MonoidHom.mem_ker]

private lemma fromLower_support (S : LowerSet DiagramVertex) :
    support ⟨fromLower S, fromLower_normal S⟩ = S := by
  classical
  apply SetLike.ext
  apply all_vertices
  · intro k
    change probe (low k) ∈ fromLower S ↔ low k ∈ S
    rw [probe_low, fromLower_mem]
    simp only [leftTest_leftAtom, rightTest_leftAtom, implies_true, and_true]
    constructor
    · intro h
      by_contra hn
      exact h k hn rfl
    · intro h i hi he
      exact hi (he.symm ▸ h)
  · intro k
    change probe (high k) ∈ fromLower S ↔ high k ∈ S
    rw [probe_high, fromLower_mem]
    simp only [leftTest_rightAtom, rightTest_rightAtom]
    constructor
    · intro h
      by_contra hn
      exact h.2 k hn rfl
    · intro h
      exact ⟨fun i hi he => hi (S.lower' (Or.inr he) h),
        fun j hj he => hj (he.symm ▸ h)⟩

private noncomputable def normalOrderIso : {H : Subgroup G // H.Normal} ≃o
    LowerSet DiagramVertex :=
  OrderIso.ofSurjective supportEmbedding
    (fun S => ⟨⟨fromLower S, fromLower_normal S⟩, fromLower_support S⟩)


private def normalIsoOfEquiv {E F : Type*} [Group E] [Group F] (e : E ≃* F) :
    {H : Subgroup E // H.Normal} ≃o {H : Subgroup F // H.Normal} where
  toFun H := ⟨e.symm.comapSubgroup H.1, H.2.comap e.symm.toMonoidHom⟩
  invFun H := ⟨e.comapSubgroup H.1, H.2.comap e.toMonoidHom⟩
  left_inv H := Subtype.ext (e.comapSubgroup.right_inv H.1)
  right_inv H := Subtype.ext (e.comapSubgroup.left_inv H.1)
  map_rel_iff' := e.symm.comapSubgroup.map_rel_iff

private lemma supersolvable_of_cyclic_kernel {E F : Type*} [Group E] [Group F]
    [IsCyclic F] (f : E →* F) (hf : Function.Surjective f) [IsCyclic f.ker] :
    IsSupersolvable E := by
  let H (i : Fin 3) : Subgroup E := if i = 0 then ⊥ else if i = 1 then f.ker else ⊤
  have hmono : Monotone H := by
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    fin_cases i
    · exact bot_le
    · exact le_top
  have hn (i : Fin 3) : (H i).Normal := by
    fin_cases i <;> dsimp [H] <;> infer_instance
  refine ⟨2, H, hmono, rfl, rfl, hn, ?_⟩
  intro i
  fin_cases i
  · change IsCyclic (f.ker ⧸ (⊥ : Subgroup E).subgroupOf f.ker)
    exact isCyclic_of_surjective (QuotientGroup.mk' _)
      (QuotientGroup.mk'_surjective _)
  · let ft := f.comp (⊤ : Subgroup E).subtype
    have hft : Function.Surjective ft := fun y => by
      obtain ⟨x, rfl⟩ := hf y
      exact ⟨⟨x, Subgroup.mem_top x⟩, rfl⟩
    change IsCyclic ((⊤ : Subgroup E) ⧸ ft.ker)
    exact (QuotientGroup.quotientKerEquivOfSurjective ft hft).isCyclic.mpr inferInstance

universe u

private lemma lifted_supersolvable : IsSupersolvable (ULift.{u} G) := by
  let e : ULift.{u} G ≃* G := MulEquiv.ulift
  let f := (rightHom : G →* D).comp e.toMonoidHom
  let l := e.symm.toMonoidHom.comp (inl : C →* G)
  let lk := l.codRestrict f.ker (fun a => by
    change (inl a : G).right = 1
    rfl)
  have hcyclic : IsCyclic f.ker := by
    apply isCyclic_of_surjective lk
    intro x
    have hx : x.val.down.right = 1 := x.property
    refine ⟨x.val.down.left, Subtype.ext (e.injective ?_)⟩
    change (inl x.val.down.left : G) = x.val.down
    exact SemidirectProduct.ext rfl hx.symm
  exact supersolvable_of_cyclic_kernel f (rightHom_surjective.comp e.surjective)

end OMA.Mo221704

open OMA.Mo221704 in
theorem OMA.solution : type_of% @OMA.S_mo_221704.main := by
  refine ⟨ULift G, inferInstance, lifted_supersolvable, ?_⟩
  exact ⟨(normalIsoOfEquiv MulEquiv.ulift).trans normalOrderIso⟩

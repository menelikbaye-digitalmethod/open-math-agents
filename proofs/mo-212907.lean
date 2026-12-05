import OMAStatements.S_mo_212907
import Mathlib

open Function OMA.S_mo_212907

/-!
Let `t` translate the first letter of a word, and let `a` fix the first letter
with sections `a` at zero and `t` at one. A conjugate of `a` and `a` itself
give a copy of the generated group in three adjacent branches. Powers of `t^3`
move these branches through disjoint blocks.

For amenability, the sections along eventually zero rays give an integer cocycle.
The resulting action on finitely supported integer labels has locally solvable
stabilizers. Cutoffs of small Dirichlet energy on the rays give nearly invariant
finite weights on the label configurations.
-/

namespace OMA.WreathEmbedding

noncomputable section

open scoped Classical

private abbrev Z := Multiplicative ℤ
private def step : Z := Multiplicative.ofAdd 1

/-- A portrait specifies a translation at each vertex of the rooted integer tree. -/
private def Tree := List Z → Z

private def sectionAt (p : Tree) (i : Z) : Tree := fun w => p (i :: w)

private def actWord (p : Tree) : List Z → List Z
  | [] => []
  | i :: w => (p [] * i) :: actWord (sectionAt p i) w

private def undoWord (p : Tree) : List Z → List Z
  | [] => []
  | i :: w => ((p [])⁻¹ * i) :: undoWord (sectionAt p ((p [])⁻¹ * i)) w

private instance : One Tree := ⟨fun _ => 1⟩
private instance : Mul Tree := ⟨fun p q w => p (actWord q w) * q w⟩
private instance : Inv Tree := ⟨fun p w => (p (undoWord p w))⁻¹⟩

private lemma actWord_one (w : List Z) : actWord (1 : Tree) w = w := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [actWord, show (1 : Tree) [] = 1 from rfl,
      show sectionAt 1 i = 1 from rfl, ih]

private lemma actWord_mul (p q : Tree) (w : List Z) :
    actWord (p * q) w = actWord p (actWord q w) := by
  induction w generalizing p q with
  | nil => rfl
  | cons i w ih =>
    have hs : sectionAt (p * q) i = sectionAt p (q [] * i) * sectionAt q i := rfl
    simp only [actWord, hs, ih, List.cons.injEq, and_true]
    exact mul_assoc _ _ _

private lemma undoWord_actWord (p : Tree) (w : List Z) :
    undoWord p (actWord p w) = w := by
  induction w generalizing p with
  | nil => rfl
  | cons i w ih => simp [actWord, undoWord, ih]

private instance : Group Tree where
  mul_assoc p q r := by
    funext w
    change p (actWord q (actWord r w)) * q (actWord r w) * r w =
      p (actWord (q * r) w) * (q (actWord r w) * r w)
    rw [actWord_mul, mul_assoc]
  one_mul p := by
    funext w
    exact one_mul _
  mul_one p := by
    funext w
    change p (actWord 1 w) * 1 = p w
    rw [actWord_one, mul_one]
  inv_mul_cancel p := by
    funext w
    change (p (undoWord p (actWord p w)))⁻¹ * p w = 1
    rw [undoWord_actWord, inv_mul_cancel]

private def rooted (z : Z) : Tree := fun w => if w = [] then z else 1

private def shift : Tree := rooted step

private def directed : Tree
  | [] => 1
  | i :: w => if i = 1 then directed w else if i = step then rooted step w else 1

private lemma step_ne_one : step ≠ 1 := by decide

private lemma directed_cons (i : Z) (w : List Z) :
    directed (i :: w) = if i = 1 then directed w else if i = step then shift w else 1 := by
  rw [directed]
  rfl

private def splice : (Tree ≀ᵣ Z) →* Tree where
  toFun x
    | [] => x.right
    | i :: w => x.left (x.right * i) w
  map_one' := by
    funext w
    cases w <;> rfl
  map_mul' x y := by
    funext w
    cases w with
    | nil => rfl
    | cons i w =>
      change (x.left ((x.right * y.right) * i) * y.left (x.right⁻¹ * ((x.right * y.right) * i))) w =
        x.left (x.right * (y.right * i)) (actWord (y.left (y.right * i)) w) *
          y.left (y.right * i) w
      rw [mul_assoc, inv_mul_cancel_left]
      rfl

private lemma splice_injective : Injective splice := by
  intro x y h
  have hr : x.right = y.right := congrFun h []
  apply RegularWreathProduct.ext
  · funext i w
    have he := congrFun h ((x.right⁻¹ * i) :: w)
    change x.left (x.right * (x.right⁻¹ * i)) w =
      y.left (y.right * (x.right⁻¹ * i)) w at he
    simpa [← hr] using he
  · exact hr

private def split : Tree ≃* (Tree ≀ᵣ Z) :=
  (MulEquiv.ofBijective splice ⟨splice_injective, fun p => ⟨
    ⟨fun i => sectionAt p ((p [])⁻¹ * i), p []⟩, by
      funext w
      cases w with
      | nil => rfl
      | cons i w =>
        change sectionAt p ((p [])⁻¹ * (p [] * i)) w = p (i :: w)
        rw [inv_mul_cancel_left]
        rfl⟩⟩).symm

private lemma split_right (p : Tree) : (split p).right = p [] := by
  have h := congrFun (split.symm_apply_apply p) []
  exact h

private lemma split_left (p : Tree) (i : Z) :
    (split p).left i = sectionAt p ((p [])⁻¹ * i) := by
  apply funext
  intro w
  have h := congrFun (split.symm_apply_apply p) (((p [])⁻¹ * i) :: w)
  change (split p).left ((split p).right * ((p [])⁻¹ * i)) w = _ at h
  simpa only [split_right, mul_inv_cancel_left, sectionAt] using h

private lemma split_shift : split shift = ⟨1, step⟩ := by
  apply RegularWreathProduct.ext
  · funext i w
    rw [split_left]
    change rooted step (((shift [])⁻¹ * i) :: w) = (1 : Tree) w
    rfl
  · exact split_right _

private def twoSections (a b : Tree) : Z → Tree :=
  fun i => if i = 1 then a else if i = step then b else 1

private lemma directed_root : directed [] = 1 := rfl

private lemma split_directed : split directed = ⟨twoSections directed shift, 1⟩ := by
  apply RegularWreathProduct.ext
  · funext i w
    rw [split_left, directed_root, inv_one, one_mul]
    change directed (i :: w) = (twoSections directed shift i) w
    rw [directed_cons]
    unfold twoSections
    split_ifs <;> rfl
  · exact split_right _

private def witness : Subgroup Tree := Subgroup.closure {shift, directed}

private lemma shift_mem : shift ∈ witness := Subgroup.subset_closure (by simp)
private lemma directed_mem : directed ∈ witness := Subgroup.subset_closure (by simp)

private abbrev G := ↥witness

private def shiftG : G := ⟨shift, shift_mem⟩
private def directedG : G := ⟨directed, directed_mem⟩

private theorem witness_fg : Group.FG G := by
  exact (Group.fg_iff_subgroup_fg witness).2 ((Subgroup.fg_iff witness).2
    ⟨{shift, directed}, rfl, Set.Finite.insert _ (Set.finite_singleton _)⟩)

private lemma node_restrict (g : G) : split (g : Tree) ∈ restrictedWreath Tree := by
  show (g : Tree) ∈ (restrictedWreath Tree).comap split.toMonoidHom
  refine (Subgroup.closure_le _).mpr ?_ g.property
  intro p hp
  rcases Set.mem_insert_iff.mp hp with rfl | hp
  · change HasFiniteMulSupport (split shift).left
    rw [split_shift]
    exact hasFiniteMulSupport_fun_one
  · rw [Set.mem_singleton_iff] at hp
    subst p
    change HasFiniteMulSupport (split directed).left
    rw [split_directed]
    exact (Set.finite_singleton (1 : Z) |>.insert step).subset (by
      intro i hi
      by_contra h
      have h1 : i ≠ 1 := fun e => h (by simp [e])
      have hs : i ≠ step := fun e => h (by simp [e])
      exact hi (by simp [twoSections, h1, hs]))

private def rootExp : G →* Z :=
  RegularWreathProduct.rightHom.comp (split.toMonoidHom.comp witness.subtype)

private def sectionExp : G →* Z where
  toFun p := ∏ᶠ i, (split (p : Tree)).left i []
  map_one' := by
    rw [show split ((1 : G) : Tree) = 1 from split.map_one]
    exact finprod_one
  map_mul' p q := by
    change (∏ᶠ i, (split ((p : Tree) * (q : Tree))).left i []) = _
    rw [map_mul]
    let f : Z → Z := fun i => (split (p : Tree)).left i []
    let h : Z → Z := fun i => (split (q : Tree)).left i []
    let e : Z ≃ Z := Equiv.mulLeft (split (p : Tree)).right⁻¹
    change (∏ᶠ i, f i * h (e i)) = (∏ᶠ i, f i) * (∏ᶠ i, h i)
    have hp : HasFiniteMulSupport f := gfs p
    have hq : HasFiniteMulSupport h := gfs q
    have he : HasFiniteMulSupport (fun i => h (e i)) := hq.preimage_embedding e.toEmbedding
    rw [finprod_mul_distrib hp he, finprod_comp_equiv e]
  where
    gfs (g : G) : HasFiniteMulSupport (fun i => (split (g : Tree)).left i []) :=
      (node_restrict g).subset (fun i hi he => hi (congrFun he []))

private lemma shift_exps : rootExp shiftG = step ∧ sectionExp shiftG = 1 := by
  constructor
  · exact split_right shift
  · change (∏ᶠ i, (split shift).left i []) = 1
    rw [split_shift]
    exact finprod_one

private lemma directed_exps : rootExp directedG = 1 ∧ sectionExp directedG = step := by
  constructor
  · exact split_right directed
  · change (∏ᶠ i, (split directed).left i []) = step
    rw [split_directed]
    have he (i : Z) : twoSections directed shift i [] = if i = step then step else 1 := by
      by_cases hi : i = step
      · subst i
        simp [twoSections, step_ne_one, shift, rooted]
      · by_cases h1 : i = 1 <;> simp [twoSections, hi, h1, directed_root, show (1 : Tree) [] = 1 from rfl]
    simp_rw [he]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := {step})]
    · simp
    · intro i hi
      by_contra hh
      exact hi (if_neg (by simpa using hh))

private def block (r : ℤ) : G →* Tree :=
  if r = 0 then
    (zpowersHom Tree directed).comp rootExp
  else if r = 1 then witness.subtype
  else
    (zpowersHom Tree shift).comp sectionExp

private lemma step_toAdd : step.toAdd = 1 := rfl

private def lamp (g : G) : Tree :=
  splice ⟨fun i => if i.toAdd = -1 then block 0 g
    else if i.toAdd = 0 then block 1 g
    else if i.toAdd = 1 then block 2 g else 1, 1⟩

private def lampHom : G →* Tree where
  toFun := lamp
  map_one' := by
    change splice _ = 1
    refine (congrArg splice ?_).trans splice.map_one
    apply RegularWreathProduct.ext
    · funext i
      change (if i.toAdd = -1 then block 0 1 else if i.toAdd = 0 then block 1 1
        else if i.toAdd = 1 then block 2 1 else 1) = 1
      split_ifs <;> simp
    · rfl
  map_mul' x y := by
    unfold lamp
    rw [← splice.map_mul]
    apply congrArg splice
    apply RegularWreathProduct.ext
    · funext i
      simp only [RegularWreathProduct.mul_left, Pi.mul_apply, inv_one, one_mul]
      split_ifs <;> simp
    · simp

private lemma block_zero (g : G) : block 0 g = directed ^ (rootExp g).toAdd := by
  simp [block]
private lemma block_one (g : G) : block 1 g = (g : Tree) := by norm_num [block]
private lemma block_two (g : G) : block 2 g = shift ^ (sectionExp g).toAdd := by norm_num [block]

private lemma lamp_on_shift : lamp shiftG = shift⁻¹ * directed * shift := by
  apply split.injective
  rw [map_mul, map_mul, map_inv, split_shift, split_directed]
  change split (splice _) = _
  have h (x : Tree ≀ᵣ Z) : split (splice x) = x := split.apply_symm_apply x
  rw [h]
  apply RegularWreathProduct.ext
  · funext i
    simp only [RegularWreathProduct.mul_left, RegularWreathProduct.inv_left,
      RegularWreathProduct.inv_right, RegularWreathProduct.mul_right, Pi.mul_apply,
      Pi.inv_apply, Pi.one_apply, inv_one, one_mul, mul_one, inv_inv]
    have hi₁ : step * i = 1 ↔ i.toAdd = -1 := by
      change 1 + i.toAdd = 0 ↔ i.toAdd = -1
      omega
    have hi₂ : step * i = step ↔ i.toAdd = 0 := by
      change 1 + i.toAdd = 1 ↔ i.toAdd = 0
      omega
    change (if i.toAdd = -1 then block 0 shiftG
        else if i.toAdd = 0 then block 1 shiftG
        else if i.toAdd = 1 then block 2 shiftG else 1) =
      twoSections directed shift (step * i)
    simp only [twoSections, hi₁, hi₂, block_zero, block_one, block_two,
      shift_exps.1, shift_exps.2, step_toAdd, show (1 : Z).toAdd = 0 from rfl,
      zpow_zero, zpow_one]
    split_ifs <;> rfl
  · simp

private lemma lamp_on_directed : lamp directedG = directed := by
  apply split.injective
  rw [split_directed]
  have h (x : Tree ≀ᵣ Z) : split (splice x) = x := split.apply_symm_apply x
  unfold lamp
  rw [h]
  apply RegularWreathProduct.ext
  · funext i
    change (if i.toAdd = -1 then block 0 directedG
        else if i.toAdd = 0 then block 1 directedG
        else if i.toAdd = 1 then block 2 directedG else 1) =
      twoSections directed shift i
    have hi₀ : i = 1 ↔ i.toAdd = 0 := Iff.rfl
    have hi₁ : i = step ↔ i.toAdd = 1 := Iff.rfl
    simp only [twoSections, hi₀, hi₁, block_zero, block_one, block_two, directed_exps.1,
      directed_exps.2, step_toAdd, show (1 : Z).toAdd = 0 from rfl, zpow_zero, zpow_one]
    split_ifs <;> first | rfl | omega
  · rfl

private lemma lamp_mem (g : G) : lamp g ∈ witness := by
  have h : ∀ x : G, lampHom x ∈ witness := by
    have htop : Subgroup.closure ({shiftG, directedG} : Set G) = ⊤ := by
      apply (Subgroup.map_injective witness.subtype_injective)
      rw [MonoidHom.map_closure]
      have he : witness.subtype '' ({shiftG, directedG} : Set G) = {shift, directed} := by
        rw [Set.image_insert_eq, Set.image_singleton]
        rfl
      rw [he]
      exact (witness.range_subtype.symm.trans (MonoidHom.range_eq_map _))
    intro x
    have hx : x ∈ Subgroup.closure ({shiftG, directedG} : Set G) := by simp [htop]
    have hle : Subgroup.closure ({shiftG, directedG} : Set G) ≤ witness.comap lampHom := by
      apply (Subgroup.closure_le _).2
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · change lamp shiftG ∈ witness
        rw [lamp_on_shift]
        exact witness.mul_mem (witness.mul_mem (witness.inv_mem shift_mem) directed_mem) shift_mem
      · rw [Set.mem_singleton_iff] at hz
        subst z
        change lamp directedG ∈ witness
        rw [lamp_on_directed]
        exact directed_mem
    exact hle hx
  exact h g

private def blockIndex (i : Z) : Z := Multiplicative.ofAdd ((i.toAdd + 1) / 3)
private def blockResidue (i : Z) : ℤ := (i.toAdd + 1) % 3
private def triple (i : Z) : Z := Multiplicative.ofAdd (3 * i.toAdd)

private lemma block_translate (j i : Z) :
    blockIndex (triple j * i) = j * blockIndex i ∧
      blockResidue (triple j * i) = blockResidue i := by
  constructor
  · change (3 * j.toAdd + i.toAdd + 1) / 3 = j.toAdd + (i.toAdd + 1) / 3
    omega
  · change (3 * j.toAdd + i.toAdd + 1) % 3 = (i.toAdd + 1) % 3
    omega

private lemma triple_inv (j : Z) : (triple j)⁻¹ = triple j⁻¹ := by
  change -(3 * j.toAdd) = 3 * -j.toAdd
  omega

private def wreathBlocks : (G ≀ᵣ Z) →* (Tree ≀ᵣ Z) where
  toFun f := ⟨fun i => block (blockResidue i) (f.left (blockIndex i)), triple f.right⟩
  map_one' := by
    apply RegularWreathProduct.ext
    · funext i
      exact (block _).map_one
    · rfl
  map_mul' f g := by
    apply RegularWreathProduct.ext
    · funext i
      simp only [RegularWreathProduct.mul_left, Pi.mul_apply, map_mul,
        triple_inv, (block_translate _ _).1, (block_translate _ _).2]
    · change 3 * (f.right.toAdd + g.right.toAdd) = 3 * f.right.toAdd + 3 * g.right.toAdd
      omega

private lemma wreathBlocks_injective : Injective wreathBlocks := by
  intro f g h
  apply RegularWreathProduct.ext
  · funext j
    have he := congrArg (fun x : Tree ≀ᵣ Z => x.left (triple j)) h
    have hidx : blockIndex (triple j) = j := by
      change (3 * j.toAdd + 1) / 3 = j.toAdd
      omega
    have hres : blockResidue (triple j) = 1 := by
      change (3 * j.toAdd + 1) % 3 = 1
      omega
    change block (blockResidue (triple j)) (f.left (blockIndex (triple j))) =
      block (blockResidue (triple j)) (g.left (blockIndex (triple j))) at he
    rw [hidx, hres] at he
    exact Subtype.ext (by simpa [block] using he)
  · have he := congrArg (fun x : Tree ≀ᵣ Z => x.right.toAdd) h
    change 3 * f.right.toAdd = 3 * g.right.toAdd at he
    change f.right.toAdd = g.right.toAdd
    omega

private def pointLamp (j : Z) (g : G) : G ≀ᵣ Z :=
  ⟨fun i => if i = j then g else 1, 1⟩

private def raisedShift (j : Z) : Tree := shift ^ ((triple j).toAdd)

private lemma split_raisedShift (j : Z) : split (raisedShift j) = ⟨1, triple j⟩ := by
  change split (shift ^ _) = _
  rw [map_zpow, split_shift]
  let W : Z →* Tree ≀ᵣ Z := RegularWreathProduct.inl
  change (W step) ^ _ = W (triple j)
  rw [← map_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp [toAdd_zpow, step_toAdd]

private lemma spliced_pointLamp (j : Z) (g : G) :
    splice (wreathBlocks (pointLamp j g)) = raisedShift j * lamp g * (raisedShift j)⁻¹ := by
  apply split.injective
  have h (x : Tree ≀ᵣ Z) : split (splice x) = x := split.apply_symm_apply x
  rw [h, map_mul, map_mul, map_inv, split_raisedShift]
  unfold lamp
  rw [h]
  apply RegularWreathProduct.ext
  · funext i
    simp only [RegularWreathProduct.mul_left, RegularWreathProduct.inv_left, Pi.mul_apply,
      Pi.inv_apply, Pi.one_apply, inv_one, one_mul, mul_one]
    set u := (triple j)⁻¹ * i
    change block (blockResidue i) (if blockIndex i = j then g else 1) =
      (if u.toAdd = -1 then block 0 g else if u.toAdd = 0 then block 1 g
        else if u.toAdd = 1 then block 2 g else 1)
    have hu : triple j * u = i := mul_inv_cancel_left _ _
    simp only [← hu, (block_translate _ _).1, (block_translate _ _).2, mul_eq_left]
    change block ((u.toAdd + 1) % 3) (if (u.toAdd + 1) / 3 = 0 then g else 1) = _
    by_cases hq : (u.toAdd + 1) / 3 = 0
    · rw [if_pos hq]
      have hi : u.toAdd = -1 ∨ u.toAdd = 0 ∨ u.toAdd = 1 := by omega
      rcases hi with hi | hi | hi <;> simp [hi] <;> norm_num
    · rw [if_neg hq, map_one]
      have h₁ : u.toAdd ≠ -1 := by omega
      have h₂ : u.toAdd ≠ 0 := by omega
      have h₃ : u.toAdd ≠ 1 := by omega
      simp [h₁, h₂, h₃]
  · simp [wreathBlocks, pointLamp, triple]

private lemma base_mem (f : Z → G) (hf : HasFiniteMulSupport f) :
    splice (wreathBlocks ⟨f, 1⟩) ∈ witness := by
  classical
  have go (s : Finset Z) (b : Z → G) (hb : mulSupport b ⊆ s) :
      splice (wreathBlocks ⟨b, 1⟩) ∈ witness := by
    induction s using Finset.induction_on generalizing b with
    | empty =>
      have e : b = 1 := by
        funext i
        by_contra he
        exact Finset.notMem_empty i (hb he)
      rw [e]
      exact (show splice (wreathBlocks (1 : G ≀ᵣ Z)) ∈ witness by simp)
    | @insert j s hj ih =>
      let c : Z → G := fun i => if i = j then 1 else b i
      have hc : mulSupport c ⊆ s := by
        intro i hi
        have hij : i ≠ j := fun eq => hi (by simp [c, eq])
        exact (Finset.mem_insert.mp (hb (by simpa [c, hij] using hi))).resolve_left hij
      have he : (⟨b, 1⟩ : G ≀ᵣ Z) = pointLamp j (b j) * ⟨c, 1⟩ := by
        apply RegularWreathProduct.ext
        · funext i
          by_cases hij : i = j <;> simp [pointLamp, c, hij]
        · simp [pointLamp]
      rw [he, map_mul, map_mul, spliced_pointLamp]
      have hz : raisedShift j ∈ witness := witness.zpow_mem shift_mem _
      exact witness.mul_mem
        (witness.mul_mem (witness.mul_mem hz (lamp_mem _)) (witness.inv_mem hz))
        (ih c hc)
  exact go hf.toFinset f (fun _ hi => hf.mem_toFinset.mpr hi)

private lemma tree_mul_apply (p q : Tree) (w : List Z) :
    (p * q) w = p (actWord q w) * q w := rfl

private lemma tree_one_apply (w : List Z) : (1 : Tree) w = 1 := rfl

private def sectionWord (p : Tree) (u : List Z) : Tree := fun w => p (u ++ w)

private lemma sectionWord_append (p : Tree) (u v : List Z) :
    sectionWord p (u ++ v) = sectionWord (sectionWord p u) v := by
  funext w
  simp [sectionWord, List.append_assoc]

private lemma actWord_append (p : Tree) (u v : List Z) :
    actWord p (u ++ v) = actWord p u ++ actWord (sectionWord p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons x u ih => simp only [List.cons_append, actWord, List.cons.injEq, true_and]
                   exact ih (sectionAt p x)

private lemma sectionWord_mul (p q : Tree) (u : List Z) :
    sectionWord (p * q) u = sectionWord p (actWord q u) * sectionWord q u := by
  funext w
  exact congrArg (fun v => p v * q (u ++ w)) (actWord_append q u w)

private lemma actWord_length (p : Tree) (u : List Z) : (actWord p u).length = u.length := by
  induction u generalizing p <;> simp_all [actWord]

private def rootHom : Tree →* Z where
  toFun p := p []
  map_one' := rfl
  map_mul' _ _ := rfl

private def rootedHom : Z →* Tree where
  toFun := rooted
  map_one' := by funext w; cases w <;> rfl
  map_mul' p q := by
    funext w
    cases w with
    | nil => rfl
    | cons i w => simp [tree_mul_apply, actWord, rooted]

private def sectionHom (i : Z) : rootHom.ker →* Tree where
  toFun p := sectionAt (p : Tree) i
  map_one' := rfl
  map_mul' p q := by
    have hq : (q : Tree) [] = 1 := q.property
    change sectionAt ((p : Tree) * (q : Tree)) i =
      sectionAt (p : Tree) i * sectionAt (q : Tree) i
    change sectionAt (p : Tree) ((q : Tree) [] * i) * sectionAt (q : Tree) i = _
    rw [hq, one_mul]

private lemma root_directed_pow (k : ℤ) : (directed ^ k) [] = 1 := by
  change rootHom (directed ^ k) = 1
  rw [map_zpow, show rootHom directed = 1 from rfl, one_zpow]

private lemma section_directed_pow (k : ℤ) (i : Z) :
    sectionAt (directed ^ k) i =
      if i = 1 then directed ^ k else if i = step then rooted (step ^ k) else 1 := by
  let a : rootHom.ker := ⟨directed, directed_root⟩
  change sectionHom i (a ^ k) = _
  rw [map_zpow]
  have h : sectionHom i a = twoSections directed shift i := by
    funext w
    change directed (i :: w) = _
    rw [directed_cons]
    unfold twoSections
    split_ifs <;> rfl
  rw [h]
  unfold twoSections
  split_ifs <;> try rfl
  · exact ((rootedHom.map_zpow step k)).symm
  · exact one_zpow k

private lemma directed_pow_injective : Injective (fun k : ℤ => directed ^ k) := by
  intro k l h
  have e := congrArg (fun p => sectionAt p step []) h
  rw [section_directed_pow, section_directed_pow] at e
  simp only [step_ne_one, if_false, if_true, rooted] at e
  have e' := congrArg Multiplicative.toAdd e
  simpa [toAdd_zpow, step_toAdd] using e'

private def Simple (p : Tree) : Prop := (∃ z : Z, p = rooted z) ∨ ∃ k : ℤ, p = directed ^ k

private lemma simple_one : Simple 1 := Or.inl ⟨1, rootedHom.map_one.symm⟩
private lemma simple_section (p : Tree) (h : Simple p) (i : Z) : Simple (sectionAt p i) := by
  rcases h with ⟨z,rfl⟩ | ⟨k,rfl⟩
  · exact simple_one
  · rw [section_directed_pow]
    split_ifs
    · exact Or.inr ⟨k,rfl⟩
    · exact Or.inl ⟨_,rfl⟩
    · exact simple_one

private lemma simple_inv (p : Tree) (h : Simple p) : Simple p⁻¹ := by
  rcases h with ⟨z,rfl⟩ | ⟨k,rfl⟩
  · exact Or.inl ⟨z⁻¹, (rootedHom.map_inv z).symm⟩
  · exact Or.inr ⟨-k, (zpow_neg directed k).symm⟩

private lemma simple_section_mul (p q : Tree) (hp : Simple p) (hq : Simple q) (i : Z) :
    Simple (sectionAt (p * q) i) := by
  change Simple (sectionAt p (q [] * i) * sectionAt q i)
  rcases hp with ⟨z,rfl⟩ | ⟨k,rfl⟩
  · change Simple ((1 : Tree) * sectionAt q i)
    simpa only [one_mul] using simple_section q hq i
  · rcases hq with ⟨z,rfl⟩ | ⟨l,rfl⟩
    · change Simple (sectionAt (directed ^ k) (rooted z [] * i) * (1 : Tree))
      simpa only [mul_one] using simple_section _ (Or.inr ⟨k,rfl⟩) _
    · rw [root_directed_pow, one_mul, section_directed_pow, section_directed_pow]
      split_ifs
      · exact Or.inr ⟨_, (zpow_add directed k l).symm⟩
      · exact Or.inl ⟨_, (rootedHom.map_mul _ _).symm⟩
      · simpa only [one_mul] using simple_one

private def AtDepth (p : Tree) (n : ℕ) : Prop :=
  ∀ w : List Z, w.length = n → Simple (sectionWord p w)

private lemma atDepth_succ {p : Tree} {n : ℕ} (h : AtDepth p n) : AtDepth p (n+1) := by
  intro w hw
  induction w using List.reverseRecOn with
  | nil => simp at hw
  | append_singleton u i _ =>
    rw [sectionWord_append]
    exact simple_section _ (h u (by simpa using hw)) i

private lemma atDepth_mono {p : Tree} {n m : ℕ} (h : AtDepth p n) (hnm : n ≤ m) : AtDepth p m :=
  Nat.le_induction h (fun _ _ ih => atDepth_succ ih) m hnm

private def good : Subgroup Tree where
  carrier := {p | ∃ n, AtDepth p n}
  one_mem' := ⟨0, fun _ _ => simple_one⟩
  mul_mem' {p q} hp hq := by
    obtain ⟨n,hn⟩ := hp
    obtain ⟨m,hm⟩ := hq
    let N := max n m
    refine ⟨N+1, fun w hw => ?_⟩
    induction w using List.reverseRecOn with
    | nil => simp at hw
    | append_singleton u i _ =>
      rw [sectionWord_append, sectionWord_mul]
      have hu : u.length = N := by simpa using hw
      exact simple_section_mul _ _
        (atDepth_mono hn (le_max_left _ _) _ ((actWord_length _ _).trans hu))
        (atDepth_mono hm (le_max_right _ _) _ hu) i
  inv_mem' {p} hp := by
    obtain ⟨n,hn⟩ := hp
    refine ⟨n, fun w hw => ?_⟩
    have h : sectionWord p (actWord p⁻¹ w) * sectionWord p⁻¹ w = 1 := by
      rw [← sectionWord_mul, mul_inv_cancel]
      rfl
    rw [eq_inv_of_mul_eq_one_right h]
    exact simple_inv _ (hn _ ((actWord_length _ _).trans hw))

private lemma witness_le_good : witness ≤ good := by
  apply (Subgroup.closure_le _).2
  intro p hp
  rcases Set.mem_insert_iff.mp hp with rfl | hp
  · refine ⟨0, fun w hw => ?_⟩
    have : w = [] := List.length_eq_zero_iff.mp hw
    subst w
    exact Or.inl ⟨_,rfl⟩
  · rw [Set.mem_singleton_iff] at hp
    subst p
    refine ⟨0, fun w hw => ?_⟩
    have : w = [] := List.length_eq_zero_iff.mp hw
    subst w
    exact Or.inr ⟨1, (zpow_one directed).symm⟩

private abbrev Stream := ℕ → Z

private def initialWord (x : Stream) (n : ℕ) : List Z :=
  List.ofFn (fun i : Fin n => x i)

private lemma prefix_length (x : Stream) (n : ℕ) : (initialWord x n).length = n := by simp [initialWord]
private lemma prefix_succ (x : Stream) (n : ℕ) :
    initialWord x (n+1) = initialWord x n ++ [x n] := by
  rw [initialWord, List.ofFn_succ']
  simp [initialWord, List.concat_eq_append]

private def run (p : Tree) (x : Stream) : Stream := fun n => p (initialWord x n) * x n

private lemma prefix_run (p : Tree) (x : Stream) (n : ℕ) :
    initialWord (run p x) n = actWord p (initialWord x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefix_succ, prefix_succ, actWord_append, ih]
    simp [actWord, run, sectionWord]

private lemma run_mul (p q : Tree) (x : Stream) : run (p*q) x = run p (run q x) := by
  funext n
  simp only [run, tree_mul_apply, prefix_run, mul_assoc]

private lemma run_one (x : Stream) : run 1 x = x := by
  funext n
  simp [run, tree_one_apply]

private def Ray := {x : Stream // ∃ N : ℕ, ∀ n ≥ N, x n = 1}

private lemma section_next (p : Tree) (x : Stream) (n : ℕ) :
    sectionWord p (initialWord x (n+1)) = sectionAt (sectionWord p (initialWord x n)) (x n) := by
  rw [prefix_succ, sectionWord_append]
  rfl

private lemma section_one_persists (p : Tree) (x : Stream) {n m : ℕ}
    (h : sectionWord p (initialWord x n) = 1) (hm : n ≤ m) :
    sectionWord p (initialWord x m) = 1 :=
  Nat.le_induction h (fun k _ hk => by rw [section_next, hk]; rfl) m hm

private lemma section_power_persists (p : Tree) (x : Stream) {n m : ℕ} {k : ℤ}
    (h : sectionWord p (initialWord x n) = directed ^ k)
    (hx : ∀ j, n ≤ j → x j = 1) (hm : n ≤ m) :
    sectionWord p (initialWord x m) = directed ^ k :=
  Nat.le_induction h (fun j hj ih => by
    rw [section_next, ih, section_directed_pow, hx j hj, if_pos rfl]) m hm

private lemma exists_germ (p : good) (x : Ray) :
    ∃ k : ℤ, ∃ N : ℕ, ∀ n ≥ N, sectionWord (p : Tree) (initialWord x.val n) = directed ^ k := by
  obtain ⟨D,hD⟩ := p.property
  obtain ⟨M,hM⟩ := x.property
  let N := max D M
  have hx (n : ℕ) (hn : N ≤ n) : x.val n = 1 := hM n ((le_max_right _ _).trans hn)
  have hs := atDepth_mono hD (le_max_left D M) (initialWord x.val N) (prefix_length _ _)
  rcases hs with ⟨z,hz⟩ | ⟨k,hk⟩
  · refine ⟨0,N+1, fun n hn => ?_⟩
    rw [zpow_zero]
    apply section_one_persists _ _ _ hn
    rw [section_next, hz]
    rfl
  · exact ⟨k,N,fun n hn => section_power_persists _ _ hk hx hn⟩

private def germ (p : good) (x : Ray) : ℤ := (exists_germ p x).choose

private lemma germ_spec (p : good) (x : Ray) :
    ∃ N : ℕ, ∀ n ≥ N, sectionWord (p : Tree) (initialWord x.val n) = directed ^ germ p x :=
  (exists_germ p x).choose_spec

private lemma germ_eq (p : good) (x : Ray) {k : ℤ}
    (h : ∃ N : ℕ, ∀ n ≥ N, sectionWord (p : Tree) (initialWord x.val n) = directed ^ k) :
    germ p x = k := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨M,hM⟩ := germ_spec p x
  exact directed_pow_injective ((hM _ (le_max_right N M)).symm.trans (hN _ (le_max_left N M)))

private def runRay (p : good) (x : Ray) : Ray :=
  ⟨run (p : Tree) x.val, by
    obtain ⟨N,hN⟩ := germ_spec p x
    obtain ⟨M,hM⟩ := x.property
    refine ⟨max N M,fun n hn => ?_⟩
    have e := congrFun (hN n ((le_max_left _ _).trans hn)) []
    change (p : Tree) (initialWord x.val n ++ []) = _ at e
    simp only [List.append_nil, root_directed_pow] at e
    rw [run, e, hM n ((le_max_right _ _).trans hn), one_mul]⟩

private instance : MulAction good Ray where
  smul := runRay
  one_smul x := Subtype.ext (run_one x.val)
  mul_smul p q x := Subtype.ext (run_mul p.val q.val x.val)

private lemma germ_one (x : Ray) : germ 1 x = 0 := by
  apply germ_eq
  exact ⟨0,fun n hn => by rw [zpow_zero]; rfl⟩

private lemma germ_mul (p q : good) (x : Ray) :
    germ (p*q) x = germ p (q • x) + germ q x := by
  apply germ_eq
  obtain ⟨N,hN⟩ := germ_spec p (q • x)
  obtain ⟨M,hM⟩ := germ_spec q x
  refine ⟨max N M,fun n hn => ?_⟩
  change sectionWord (p.val * q.val) (initialWord x.val n) = _
  rw [sectionWord_mul, ← prefix_run, zpow_add]
  change sectionWord p.val (initialWord (q • x).val n) *
    sectionWord q.val (initialWord x.val n) = _
  rw [hN n ((le_max_left _ _).trans hn), hM n ((le_max_right _ _).trans hn)]

private def origin : Ray := ⟨fun _ => 1, ⟨0,fun _ _ => rfl⟩⟩

private def treeAt (n : ℕ) : Subgroup Tree where
  carrier := {p | ∀ w : List Z, n ≤ w.length → p w = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' {p q} hp hq w hw := by
    rw [tree_mul_apply, hp _ ((actWord_length _ _).symm ▸ hw), hq _ hw, one_mul]
  inv_mem' {p} hp w hw := by
    have h : (p * p⁻¹) w = 1 := by rw [mul_inv_cancel]; rfl
    rw [tree_mul_apply, hp _ ((actWord_length _ _).symm ▸ hw), one_mul] at h
    exact h

private def rayOfWord (w : List Z) : Ray :=
  ⟨fun n => w[n]?.getD 1, ⟨w.length, fun n hn => by simp [List.getElem?_eq_none (by omega : w.length ≤ n)]⟩⟩

private lemma rayOfWord_prefix (w : List Z) : initialWord (rayOfWord w).val w.length = w := by
  apply List.ext_getElem <;> simp [initialWord, rayOfWord, List.getElem?_eq_getElem, List.getElem_ofFn]

private lemma eq_rayOfWord {x : Ray} {n : ℕ} (h : ∀ j ≥ n, x.val j = 1) :
    x = rayOfWord (initialWord x.val n) := by
  apply Subtype.ext
  funext j
  by_cases hj : j < n
  · simp [rayOfWord, initialWord, List.getElem?_eq_getElem, hj]
  · have hn : n ≤ j := by omega
    have hx : (initialWord x.val n).length ≤ j := (prefix_length _ _).symm ▸ hn
    simp [rayOfWord, List.getElem?_eq_none hx, h j hn]

private lemma germ_of_rooted {p : good} {x : Ray} {n : ℕ} {z : Z}
    (h : sectionWord p.val (initialWord x.val n) = rooted z) : germ p x = 0 := by
  apply germ_eq
  refine ⟨n+1,fun m hm => ?_⟩
  rw [zpow_zero]
  apply section_one_persists _ _ _ hm
  rw [section_next, h]
  rfl

private lemma germ_of_power {p : good} {x : Ray} {n : ℕ} {k : ℤ}
    (h : sectionWord p.val (initialWord x.val n) = directed ^ k)
    (ht : ∀ j ≥ n, x.val j = 1) : germ p x = k :=
  germ_eq p x ⟨n,fun _ hm => section_power_persists _ _ h ht hm⟩

private lemma germ_off_power {p : good} {x : Ray} {n : ℕ} {k : ℤ}
    (h : sectionWord p.val (initialWord x.val n) = directed ^ k)
    (ht : ¬ ∀ j ≥ n, x.val j = 1) : germ p x = 0 := by
  classical
  push_neg at ht
  let j := Nat.find ht
  have hj := Nat.find_spec ht
  have hs : sectionWord p.val (initialWord x.val j) = directed ^ k := by
    obtain ⟨u, hu⟩ : ∃ u, j = n + u := ⟨j-n, by omega⟩
    have go (m : ℕ) (hm : m ≤ j) (hn : n ≤ m) :
        sectionWord p.val (initialWord x.val m) = directed ^ k := by
      induction m, hn using Nat.le_induction with
      | base => exact h
      | succ m hnm ih =>
        have hxm : x.val m = 1 := by
          by_contra hne
          exact Nat.find_min ht (by omega : m < Nat.find ht) ⟨hnm,hne⟩
        rw [section_next, ih (by omega), section_directed_pow, hxm, if_pos rfl]
    exact go j le_rfl hj.1
  have hs' := section_next p.val x.val j
  rw [hs, section_directed_pow, if_neg hj.2] at hs'
  by_cases he : x.val j = step
  · rw [if_pos he] at hs'
    exact germ_of_rooted hs'
  · rw [if_neg he, ← rootedHom.map_one] at hs'
    exact germ_of_rooted hs'

private lemma mem_treeAt_of_zero_germ (p : good) (h : ∀ x, germ p x = 0) :
    ∃ n, p.val ∈ treeAt n := by
  obtain ⟨n,hn⟩ := p.property
  refine ⟨n+1, fun w hw => ?_⟩
  let u := w.take n
  let v := w.drop n
  have hu : u.length = n := by simp [u, Nat.min_eq_left (by omega : n ≤ w.length)]
  have hv : v ≠ [] := by
    intro he
    have : v.length = 0 := congrArg List.length he
    simp [v] at this
    omega
  have he : u ++ v = w := List.take_append_drop _ _
  rw [← he]
  change sectionWord p.val u v = 1
  rcases hn u hu with ⟨z,hz⟩ | ⟨k,hk⟩
  · rw [hz]
    simp [rooted,hv]
  · let x := rayOfWord u
    have ex : initialWord x.val n = u := by rw [← hu]; exact rayOfWord_prefix u
    have ht (j : ℕ) (hj : n ≤ j) : x.val j = 1 :=
      (by simp [x, rayOfWord, List.getElem?_eq_none (hu.symm ▸ hj)])
    have hk0 : k = 0 := (germ_of_power (ex.symm ▸ hk) ht).symm.trans (h x)
    rw [hk,hk0,zpow_zero]
    rfl

private def graft (n : ℕ) (v : Ray → ℤ) : Tree := fun w =>
  if n ≤ w.length then (directed ^ v (rayOfWord (w.take n))) (w.drop n) else 1

private lemma graft_section {n : ℕ} (v : Ray → ℤ) {w : List Z} (hw : w.length = n) :
    sectionWord (graft n v) w = directed ^ v (rayOfWord w) := by
  funext u
  subst n
  simp [graft, sectionWord, List.take_left, List.drop_left]

private lemma graft_germs (v : Ray → ℤ) (hv : (support v).Finite) :
    ∃ p : good, ∀ x : Ray, germ p x = v (p • x) := by
  classical
  let s := hv.toFinset
  let n := s.sup (fun x => x.property.choose)
  have hbound (x : Ray) (hx : v x ≠ 0) (j : ℕ) (hj : n ≤ j) : x.val j = 1 :=
    x.property.choose_spec _ ((Finset.le_sup (f := fun x => x.property.choose) (hv.mem_toFinset.mpr hx)).trans hj)
  let p : good := ⟨graft n v, ⟨n, fun _ h => Or.inr ⟨_,graft_section v h⟩⟩⟩
  have hsection (x : Ray) : sectionWord p.val (initialWord x.val n) =
      directed ^ v (rayOfWord (initialWord x.val n)) := graft_section v (prefix_length _ _)
  have hfix (x : Ray) (h : ∀ j ≥ n, x.val j = 1) : p • x = x := by
    apply Subtype.ext
    funext j
    change p.val (initialWord x.val j) * x.val j = x.val j
    suffices hroot : p.val (initialWord x.val j) = 1 by rw [hroot,one_mul]
    by_cases hj : n ≤ j
    · have e := congrFun (section_power_persists _ _ (hsection x) h hj) []
      simpa [sectionWord, root_directed_pow] using e
    · simp [p,graft,prefix_length,hj]
  refine ⟨p,fun x => ?_⟩
  by_cases h : ∀ j ≥ n, x.val j = 1
  · rw [hfix x h]
    exact (germ_of_power (hsection x) h).trans (congrArg v (eq_rayOfWord h).symm)
  · rw [germ_off_power (hsection x) h]
    by_contra hh
    have h' : p • (p • x) = p • x := hfix _ (hbound _ (Ne.symm hh))
    have he : p • x = x := (MulAction.injective p) h'
    exact h (he ▸ hbound _ (Ne.symm hh))

private abbrev Config := Ray → ℤ

private instance : MulAction good Config where
  smul p f x := f (p⁻¹ • x) + germ p (p⁻¹ • x)
  one_smul f := by
    funext x
    change f ((1 : good)⁻¹ • x) + germ 1 ((1 : good)⁻¹ • x) = f x
    simp [germ_one]
  mul_smul p q f := by
    funext x
    change f ((p*q)⁻¹ • x) + germ (p*q) ((p*q)⁻¹ • x) =
      (f (q⁻¹ • (p⁻¹ • x)) + germ q (q⁻¹ • (p⁻¹ • x))) + germ p (p⁻¹ • x)
    simp only [mul_inv_rev, mul_smul, germ_mul, smul_inv_smul]
    omega

section Weights

variable {A B H : Type}

private def mass (p : A →₀ ℝ) : ℝ := p.sum (fun _ r => r)
private def size (p : A →₀ ℝ) : ℝ := p.sum (fun _ r => |r|)

private lemma mass_ofSupport (f : A → ℝ) (hf : HasFiniteSupport f) :
    mass (Finsupp.ofSupportFinite f hf) = ∑ᶠ x, f x := by
  unfold mass Finsupp.sum
  simp only [Finsupp.ofSupportFinite_support,Finsupp.ofSupportFinite_coe]
  exact (finsum_eq_sum f hf).symm

private lemma size_finset (p : A →₀ ℝ) {s : Finset A} (h : p.support ⊆ s) :
    size p = ∑ x ∈ s, |p x| :=
  Finsupp.sum_of_support_subset p h _ (fun _ _ => abs_zero)

private lemma size_nonneg (p : A →₀ ℝ) : 0 ≤ size p :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

private lemma size_add (p q : A →₀ ℝ) : size (p+q) ≤ size p + size q := by
  classical
  let s := p.support ∪ q.support
  rw [size_finset _ (Finsupp.support_add (g₁ := p) (g₂ := q)),
    size_finset p (Finset.subset_union_left (s₂ := q.support)),
    size_finset q (Finset.subset_union_right (s₁ := p.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun x _ => abs_add_le _ _)

private lemma size_zero : size (0 : A →₀ ℝ) = 0 := by simp [size]

private lemma size_smul (r : ℝ) (p : A →₀ ℝ) : size (r • p) = |r| * size p := by
  classical
  rw [size_finset _ Finsupp.support_smul, size, Finsupp.sum, Finset.mul_sum]
  simp [abs_mul]

private lemma size_neg (p : A →₀ ℝ) : size (-p) = size p := by
  simpa using size_smul (-1) p

private lemma size_sum {I : Type} (s : Finset I) (p : I → A →₀ ℝ) :
    size (∑ i ∈ s, p i) ≤ ∑ i ∈ s, size (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [size_zero]
  | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (size_add _ _).trans (add_le_add_right ih _)

private def massHom : (A →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ (fun _ => LinearMap.id)

private lemma mass_eq (p : A →₀ ℝ) : mass p = massHom p := rfl

private lemma mass_map (f : A → B) (p : A →₀ ℝ) : mass (p.mapDomain f) = mass p := by
  exact Finsupp.sum_mapDomain_index_addMonoidHom (h := fun _ => AddMonoidHom.id ℝ)

private lemma size_eq_mass {p : A →₀ ℝ} (h : 0 ≤ p) : size p = mass p :=
  Finset.sum_congr rfl fun x _ => abs_of_nonneg (h x)

private lemma size_single (x : A) (r : ℝ) : size (Finsupp.single x r) = |r| := by
  simp [size, Finsupp.sum_single_index]

private lemma size_map_le (f : A → B) (p : A →₀ ℝ) : size (p.mapDomain f) ≤ size p := by
  rw [show p.mapDomain f = ∑ x ∈ p.support, Finsupp.single (f x) (p x) from rfl]
  exact (size_sum _ _).trans_eq (Finset.sum_congr rfl (fun _ _ => size_single _ _))

private lemma size_map_of_injective (f : A → B) (hf : Injective f) (p : A →₀ ℝ) :
    size (p.mapDomain f) = size p := by
  classical
  rw [size, size, Finsupp.sum, Finsupp.sum, Finsupp.mapDomain_support_of_injective hf,
    Finset.sum_image (fun x _ y _ e => hf e)]
  simp only [Finsupp.mapDomain_apply hf]

private def move [Group H] [MulAction H A] (g : H) (p : A →₀ ℝ) : A →₀ ℝ :=
  p.mapDomain (fun x => g • x)

private lemma move_mul [Group H] [MulAction H A] (g h : H) (p : A →₀ ℝ) :
    move (g*h) p = move g (move h p) := by
  rw [move, move, move, ← Finsupp.mapDomain_comp]
  congr 1
  funext x
  exact mul_smul g h x

private lemma move_one [Group H] [MulAction H A] (p : A →₀ ℝ) : move (1 : H) p = p := by
  rw [move, show (fun x : A => (1 : H) • x) = id from funext (one_smul H), Finsupp.mapDomain_id]

private def loss [Group H] [MulAction H A] (g : H) (p : A →₀ ℝ) : ℝ := size (move g p - p)

private lemma loss_mul [Group H] [MulAction H A] (g h : H) (p : A →₀ ℝ) :
    loss (g*h) p ≤ loss g p + loss h p := by
  have e : move (g*h) p - p = move g (move h p - p) + (move g p - p) := by
    rw [move_mul]
    change move g (move h p) - p = (move h p - p).mapDomain _ + (move g p - p)
    rw [Finsupp.mapDomain_sub]
    change move g (move h p) - p = (move g (move h p) - move g p) + (move g p - p)
    abel
  rw [loss, e]
  refine (size_add _ _).trans_eq ?_
  rw [move, size_map_of_injective _ (MulAction.injective g)]
  exact add_comm _ _

private lemma loss_inv [Group H] [MulAction H A] (g : H) (p : A →₀ ℝ) :
    loss g⁻¹ p = loss g p := by
  have e : move g (move g⁻¹ p - p) = -(move g p - p) := by
    change (move g⁻¹ p - p).mapDomain _ = _
    rw [Finsupp.mapDomain_sub]
    change move g (move g⁻¹ p) - move g p = _
    rw [← move_mul, mul_inv_cancel, move_one]
    abel
  unfold loss
  rw [← size_neg (move g p - p), ← e]
  exact (size_map_of_injective _ (MulAction.injective g) _).symm

private def Reiter (H A : Type) [Group H] [MulAction H A] : Prop :=
  ∀ (E : Finset H) (ε : ℝ), 0 < ε →
    ∃ p : A →₀ ℝ, 0 ≤ p ∧ mass p = 1 ∧ ∀ g ∈ E, loss g p < ε

private lemma reiter_of_generators [Group H] [MulAction H A] {S : Set H}
    (hS : Subgroup.closure S = ⊤)
    (h : ∀ ε > (0 : ℝ), ∃ p : A →₀ ℝ, 0 ≤ p ∧ mass p = 1 ∧ ∀ g ∈ S, loss g p ≤ ε) :
    Reiter H A := by
  let K : Subgroup H := {
    carrier := {g | ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : A →₀ ℝ) ε, 0 < ε →
      (∀ g ∈ S, loss g p ≤ ε) → loss g p ≤ C * ε}
    one_mem' := ⟨0, le_rfl, by simp [loss,move_one,size_zero]⟩
    mul_mem' := fun ⟨C,hC,hp⟩ ⟨D,hD,hq⟩ => ⟨C+D, add_nonneg hC hD,
      fun p ε hε hs => (loss_mul _ _ _).trans (by
        rw [add_mul]; exact add_le_add (hp p ε hε hs) (hq p ε hε hs))⟩
    inv_mem' := fun ⟨C,hC,hp⟩ => ⟨C,hC,fun p ε hε hs => by rw [loss_inv]; exact hp p ε hε hs⟩ }
  have hK : K = ⊤ := by
    apply top_unique
    rw [← hS]
    exact (Subgroup.closure_le _).2 fun g hg => ⟨1, zero_le_one,
      fun p ε _ hp => by simpa using hp g hg⟩
  intro E ε hε
  classical
  have hb (g : H) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : A →₀ ℝ) δ, 0 < δ →
      (∀ h ∈ S, loss h p ≤ δ) → loss g p ≤ C * δ := by
    exact (show g ∈ K by simp [hK])
  choose C hC hp using hb
  let L := ∑ g ∈ E, C g
  have hL : 0 ≤ L := Finset.sum_nonneg fun g _ => hC g
  let δ := ε / (1+L)
  have hd : 0 < δ := div_pos hε (by linarith)
  obtain ⟨p,hp₀,hp₁,hs⟩ := h δ hd
  refine ⟨p,hp₀,hp₁,fun g hg => (hp g p δ hd hs).trans_lt ?_⟩
  have hCL : C g ≤ L := Finset.single_le_sum (fun i _ => hC i) hg
  exact (mul_le_mul_of_nonneg_right hCL hd.le).trans_lt (by
    dsimp [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith : 0 < 1+L)]
    nlinarith)

private lemma reiter_abelian [Group H] [IsMulCommutative H] : Reiter H H := by
  classical
  intro E ε hε
  induction E using Finset.induction_on with
  | empty =>
      refine ⟨Finsupp.single 1 1, ?_, by simp [mass, Finsupp.sum_single_index], by simp⟩
      exact Finsupp.single_nonneg.mpr zero_le_one
  | @insert g E hg ih =>
      obtain ⟨p,hp,hm,hl⟩ := ih
      obtain ⟨n,hn⟩ := exists_nat_gt (2/ε)
      have hn₀ : 0 < (n:ℝ) := lt_trans (by positivity) hn
      have hn₁ : (n:ℝ) ≠ 0 := ne_of_gt hn₀
      let f : ℕ → H →₀ ℝ := fun k => move (g^k) p
      let q : H →₀ ℝ := ((n:ℝ)⁻¹) • ∑ k ∈ Finset.range n, f k
      have fpos (k : ℕ) : 0 ≤ f k := Finsupp.mapDomain_nonneg hp
      have fmass (k : ℕ) : mass (f k) = 1 := (mass_map _ _).trans hm
      refine ⟨q, smul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => fpos _), ?_, ?_⟩
      · simp only [q, mass_eq, map_smul, map_sum, smul_eq_mul]
        simp [← mass_eq, fmass, hn₁]
      · intro b hb
        have hdiff : move b q - q = ((n:ℝ)⁻¹) •
            ∑ k ∈ Finset.range n, (move b (f k) - f k) := by
          simp only [q, move, Finsupp.mapDomain_smul, Finsupp.mapDomain_finsetSum,
            Finset.sum_sub_distrib, smul_sub]
        rw [loss, hdiff, size_smul, abs_of_nonneg (by positivity)]
        rcases Finset.mem_insert.mp hb with rfl | hb
        · have hf (k : ℕ) : move b (f k) = f (k+1) := by
            change move b (move (b ^ k) p) = move (b ^ (k+1)) p
            rw [← move_mul, pow_succ']
          simp_rw [hf]
          rw [Finset.sum_range_sub]
          have hfs : size (f n - f 0) ≤ 2 := by
            calc
              _ ≤ size (f n) + size (-(f 0)) := by rw [sub_eq_add_neg]; exact size_add _ _
              _ = 2 := by rw [size_neg, size_eq_mass (fpos n), size_eq_mass (fpos 0), fmass, fmass]; norm_num
          apply (mul_le_mul_of_nonneg_left hfs (by positivity)).trans_lt
          rw [inv_mul_eq_div, div_lt_iff₀ hn₀]
          exact (div_lt_iff₀ hε).1 hn |>.trans_eq (mul_comm _ _)
        · refine (mul_le_mul_of_nonneg_left (size_sum _ _) (by positivity)).trans_lt ?_
          have hs (k : ℕ) : size (move b (f k) - f k) = loss b p := by
            have he : move b (f k) - f k = move (g^k) (move b p - p) := by
              change move b (move (g^k) p) - move (g^k) p =
                (move b p - p).mapDomain _
              rw [Finsupp.mapDomain_sub]
              change move b (move (g^k) p) - move (g^k) p =
                move (g^k) (move b p) - move (g^k) p
              rw [← move_mul, ← move_mul]
              exact congrArg (fun z : H => move z p - move (g ^ k) p) (IsMulCommutative.is_comm.comm b (g^k))
            rw [he]
            exact size_map_of_injective _ (MulAction.injective (g^k)) _
          simp_rw [hs]
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn₁, one_mul]
          exact hl b hb

private def setWeight (s : Finset A) : A →₀ ℝ := by
  classical
  exact Finsupp.ofSupportFinite (fun x => if x ∈ s then 1 else 0)
    (s.finite_toSet.subset fun x hx => by simpa [Function.mem_support] using hx)

private lemma setWeight_apply (s : Finset A) (x : A) :
    setWeight s x = if x ∈ s then 1 else 0 := by classical rfl

private lemma move_apply [Group H] [MulAction H A] (p : A →₀ ℝ) (g : H) (x : A) :
    move g p x = p (g⁻¹ • x) :=
  Finsupp.mapDomain_equiv_apply (f := MulAction.toPerm g) p x

private lemma mass_setWeight (s : Finset A) : mass (setWeight s) = s.card := by
  classical
  have he : (setWeight s).support = s := by ext x; simp [Finsupp.mem_support_iff,setWeight_apply]
  simp [mass,Finsupp.sum,he,setWeight_apply]

private lemma loss_setWeight [Group H] [MulAction H A] (g : H) (s : Finset A) :
    loss g (setWeight s) = by
      classical
      exact (((s.image (fun x => g • x) \ s) ∪ (s \ s.image (fun x => g • x))).card : ℝ) := by
  classical
  let b := (s.image (fun x => g • x) \ s) ∪ (s \ s.image (fun x => g • x))
  have himg (x : A) : x ∈ s.image (fun y => g • y) ↔ g⁻¹ • x ∈ s := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨_,hx,smul_inv_smul _ _⟩
  have he (x : A) : |(move g (setWeight s) - setWeight s) x| = if x ∈ b then 1 else 0 := by
    simp only [Finsupp.sub_apply, move_apply, setWeight_apply, b,
      Finset.mem_union, Finset.mem_sdiff, himg]
    by_cases h1 : g⁻¹ • x ∈ s <;> by_cases h2 : x ∈ s <;> norm_num [h1,h2]
  have hs : (move g (setWeight s) - setWeight s).support ⊆ b := by
    intro x hx
    by_contra hn
    exact (Finsupp.mem_support_iff.mp hx) (abs_eq_zero.mp (by simpa [hn] using he x))
  rw [loss,size_finset _ hs]
  change (∑ x ∈ b, _) = (b.card : ℝ)
  simp only [he]
  simp [Finset.sum_ite]

private lemma loss_layer [Group H] [MulAction H A] (g : H)
    (p : A →₀ ℝ) (d : ℝ) (hd : 0 ≤ d) (hp : ∀ x ∈ p.support, d ≤ p x) :
    loss g p = loss g (p - d • setWeight p.support) + d * loss g (setWeight p.support) := by
  classical
  let v := setWeight p.support
  let q := p - d • v
  let a := move g p - p
  let b := move g q - q
  let c := move g v - v
  let s := a.support ∪ b.support ∪ c.support
  change size a = size b + d * size c
  rw [size_finset a (s := s) (by exact Finset.subset_union_left.trans Finset.subset_union_left),
    size_finset b (s := s) (by exact Finset.subset_union_right.trans Finset.subset_union_left),
    size_finset c (s := s) Finset.subset_union_right, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [a,b,c,q,v,Finsupp.sub_apply,Finsupp.smul_apply,smul_eq_mul,move_apply,setWeight_apply]
  have hz (y : A) (hy : y ∉ p.support) : p y = 0 := Finsupp.notMem_support_iff.mp hy
  by_cases h₁ : g⁻¹ • x ∈ p.support <;> by_cases h₂ : x ∈ p.support
  · simp only [if_pos h₁,if_pos h₂,mul_one,sub_self,abs_zero,mul_zero,add_zero]
    congr 1
    ring
  · have he := hp _ h₁
    simp only [if_pos h₁,if_neg h₂,hz _ h₂,mul_one,mul_zero,sub_zero,abs_one,
      abs_of_nonneg (le_trans hd he), abs_of_nonneg (sub_nonneg.mpr he)]
    linarith
  · have he := hp _ h₂
    simp only [if_neg h₁,if_pos h₂,hz _ h₁,mul_one,mul_zero,sub_zero,zero_sub,abs_neg,abs_one,
      abs_of_nonneg (le_trans hd he), abs_of_nonneg (sub_nonneg.mpr he)]
    linarith
  · simp [h₁,h₂,hz _ h₁,hz _ h₂]

private lemma reiter_to_amenable [Group H] (h : Reiter H H) : IsAmenable H := by
  classical
  intro E ε hε
  let d := ε / ((E.card : ℝ) + 1)
  have hd : 0 < d := by positivity
  obtain ⟨p,hp,hm,hl⟩ := h E d hd
  by_contra contrary
  have hcut (s : Finset H) (hs : s.Nonempty) :
      ε * s.card ≤ ∑ g ∈ E, loss g (setWeight s) := by
    push_neg at contrary
    obtain ⟨g,hg,he⟩ := contrary s hs
    have hz : ε * s.card < loss g (setWeight s) := by
      rw [loss_setWeight]
      exact lt_of_not_ge he
    exact hz.le.trans (Finset.single_le_sum (f := fun b => loss b (setWeight s)) (fun _ _ => size_nonneg _) hg)
  have hweighted (q : H →₀ ℝ) (hq : 0 ≤ q) : ε * mass q ≤ ∑ g ∈ E, loss g q := by
    generalize hn : q.support.card = n
    induction n using Nat.strong_induction_on generalizing q with
    | h n ih =>
        by_cases hqz : q = 0
        · subst q
          simp [mass,loss,move,size_zero]
        have hs : q.support.Nonempty := Finsupp.support_nonempty_iff.mpr hqz
        obtain ⟨x,hx,hmin⟩ := Finset.exists_min_image q.support (fun x => q x) hs
        let c : ℝ := q x
        have hc : 0 ≤ c := hq x
        let u := q - c • setWeight q.support
        have hu : 0 ≤ u := by
          intro y
          change 0 ≤ q y - c * setWeight q.support y
          rw [setWeight_apply]
          split_ifs with hy
          · simpa using (hmin y hy)
          · simpa using hq y
        have hus : u.support ⊆ q.support := by
          intro y hy
          by_contra hy'
          exact Finsupp.mem_support_iff.mp hy (by simp [u,setWeight_apply,hy', Finsupp.notMem_support_iff.mp hy'])
        have hux : x ∉ u.support := by simp [u,setWeight_apply,hx,c]
        have hlt : u.support.card < n := by
          rw [← hn]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hus,fun e => hux (e ▸ hx)⟩)
        have h₁ := ih _ hlt u hu rfl
        have h₂ := mul_le_mul_of_nonneg_left (hcut q.support hs) hc
        have hh (g : H) := loss_layer g q c hc hmin
        simp_rw [hh, Finset.sum_add_distrib, ← Finset.mul_sum]
        have eqm : mass q = mass u + c * (q.support.card : ℝ) := by
          have eq' : q = u + c • setWeight q.support := by dsimp [u]; abel
          calc
            mass q = mass (u + c • setWeight q.support) := congrArg mass eq'
            _ = _ := by
              change massHom (u + c • setWeight q.support) = _
              rw [map_add,map_smul,smul_eq_mul,← mass_eq,← mass_eq,mass_setWeight]
        rw [eqm,mul_add]
        nlinarith
  have htotal := hweighted p hp
  rw [hm,mul_one] at htotal
  have hbound : (∑ g ∈ E, loss g p) ≤ E.card * d := by
    simpa using (Finset.sum_le_sum fun g hg => (hl g hg).le)
  have hn : (E.card : ℝ) * d < ε := by
    dsimp [d]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (E.card : ℝ)+1)]
    nlinarith
  exact (not_lt_of_ge (htotal.trans hbound)) hn

/-- Finite weights on an action can be lifted using finite weights on the point stabilizers. -/
private lemma reiter_lift [Group H] [MulAction H A] (h : Reiter H A)
    (hK : ∀ x : A, Reiter (MulAction.stabilizer H x) (MulAction.stabilizer H x)) :
    Reiter H H := by
  classical
  intro E ε hε
  obtain ⟨p,hp,hm,hl⟩ := h E (ε/2) (by positivity)
  let O := MulAction.orbitRel.Quotient H A
  let orbit : A → O := Quotient.mk''
  let anchor : O → A := Quotient.out
  have ho (g : H) (x : A) : orbit (g • x) = orbit x :=
    MulAction.orbitRel.Quotient.quotient_smul_eq
  have hs (x : A) : ∃ g : H, g • anchor (orbit x) = x :=
    Quotient.exact ((Quotient.out_eq (orbit x)).symm)
  choose s hs using hs
  let K (o : O) := MulAction.stabilizer H (anchor o)
  let k (g : H) (x : A) : K (orbit x) :=
    ⟨(s (g • x))⁻¹ * (g * s x), by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hs]
      have e := hs (g • x)
      rw [ho] at e
      calc
        (s (g • x))⁻¹ • (g • x) = (s (g • x))⁻¹ • (s (g • x) • anchor (orbit x)) := congrArg _ e.symm
        _ = _ := inv_smul_smul _ _⟩
  let U (o : O) : Finset (K o) := (E.product p.support).image
    (fun gx => if he : orbit gx.2 = o then he ▸ k gx.1 gx.2 else 1)
  have hu (o : O) := hK (anchor o) (U o) (ε/2) (by positivity)
  choose q hq₀ hq₁ hq₂ using hu
  let P (o : O) : H →₀ ℝ := (q o).mapDomain Subtype.val
  let col (x : A) : H →₀ ℝ := move (s x) (P (orbit x))
  have hc₀ (x : A) : 0 ≤ col x := Finsupp.mapDomain_nonneg (Finsupp.mapDomain_nonneg (hq₀ _))
  have hc₁ (x : A) : mass (col x) = 1 := (mass_map _ _).trans ((mass_map _ _).trans (hq₁ _))
  have hdiff (g : H) (hg : g ∈ E) (x : A) (hx : x ∈ p.support) :
      size (move g (col x) - col (g • x)) ≤ ε/2 := by
    have hmem : k g x ∈ U (orbit x) := Finset.mem_image.mpr
      ⟨(g,x), Finset.mem_product.mpr ⟨hg,hx⟩, by simp [U]⟩
    let b := k g x
    have he : s (g • x) * b.val = g * s x := by
      change s (g • x) * ((s (g • x))⁻¹ * (g * s x)) = _
      exact mul_inv_cancel_left _ _
    have eqpush : move b.val (P (orbit x)) = (move b (q (orbit x))).mapDomain Subtype.val := by
      change Finsupp.mapDomain (fun y : H => b.val * y) ((q (orbit x)).mapDomain Subtype.val) =
        Finsupp.mapDomain Subtype.val (Finsupp.mapDomain (fun y : K (orbit x) => b * y) (q (orbit x)))
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      rfl
    have e : move g (col x) - col (g • x) =
        move (s (g • x)) ((move b (q (orbit x)) - q (orbit x)).mapDomain Subtype.val) := by
      change move g (move (s x) (P (orbit x))) - move (s (g • x)) (P (orbit (g • x))) = _
      rw [ho, ← move_mul, ← he, move_mul, eqpush, Finsupp.mapDomain_sub]
      exact (Finsupp.mapDomain_sub (f := fun y : H => s (g • x) • y)).symm
    rw [e]
    change size (Finsupp.mapDomain _ _) ≤ _
    rw [size_map_of_injective _ (MulAction.injective (s (g • x))),
      size_map_of_injective _ Subtype.val_injective]
    exact (hq₂ _ _ hmem).le
  let L : (A →₀ ℝ) →ₗ[ℝ] (H →₀ ℝ) :=
    Finsupp.lsum ℝ (fun x => LinearMap.id.smulRight (col x))
  have hL (f : A →₀ ℝ) : L f = ∑ x ∈ f.support, f x • col x := rfl
  have normL (f : A →₀ ℝ) : size (L f) ≤ size f := by
    rw [hL]
    refine (size_sum _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro x _
    rw [size_smul,size_eq_mass (hc₀ x),hc₁,mul_one]
  refine ⟨L p, ?_, ?_, fun g hg => ?_⟩
  · rw [hL]
    exact Finset.sum_nonneg fun x _ => smul_nonneg (hp x) (hc₀ x)
  · rw [hL,mass_eq,map_sum]
    change (∑ x ∈ p.support, massHom (p x • col x)) = _
    simp only [map_smul,smul_eq_mul,← mass_eq,hc₁,mul_one]
    exact hm
  · have e : move g (L p) - L p =
        (∑ x ∈ p.support, p x • (move g (col x) - col (g • x))) + L (move g p - p) := by
      have hLmove : L (move g p) = ∑ x ∈ p.support, p x • col (g • x) := by
        rw [hL, move, Finsupp.mapDomain_support_of_injective (MulAction.injective g),
          Finset.sum_image (fun x _ y _ e => MulAction.injective g e)]
        simp only [Finsupp.mapDomain_apply (MulAction.injective g)]
      have hmoveL : move g (L p) = ∑ x ∈ p.support, p x • move g (col x) := by
        rw [hL]
        simp only [move, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_smul]
      rw [hmoveL, map_sub, hLmove]
      simp only [smul_sub, Finset.sum_sub_distrib]
      abel
    rw [loss,e]
    rw [show ε = ε/2 + ε/2 by ring]
    refine (size_add _ _).trans_lt (add_lt_add_of_le_of_lt ?_ ((normL _).trans_lt (hl g hg)))
    apply (size_sum _ _).trans
    calc
      _ ≤ ∑ x ∈ p.support, p x * (ε/2) := by
        apply Finset.sum_le_sum
        intro x hx
        rw [size_smul,abs_of_nonneg (hp x)]
        exact mul_le_mul_of_nonneg_left (hdiff g hg x hx) (hp x)
      _ = ε/2 := by rw [← Finset.sum_mul, show (∑ x ∈ p.support, p x) = 1 from hm, one_mul]

private lemma reiter_extension [Group H] (N : Subgroup H) [N.Normal]
    (hn : Reiter N N) (hq : Reiter (H ⧸ N) (H ⧸ N)) : Reiter H H := by
  classical
  let f := QuotientGroup.mk' N
  letI : MulAction H (H ⧸ N) := MulAction.compHom (H ⧸ N) f
  apply reiter_lift (A := H ⧸ N)
  · intro E ε he
    obtain ⟨p,hp,hm,hl⟩ := hq (E.image f) ε he
    exact ⟨p,hp,hm,fun g hg => hl _ (Finset.mem_image_of_mem _ hg)⟩
  · intro x
    have hN : MulAction.stabilizer H x = N := by
      ext g
      rw [MulAction.mem_stabilizer_iff]
      change f g * x = x ↔ g ∈ N
      rw [mul_eq_right]
      exact QuotientGroup.eq_one_iff g
    rw [hN]
    exact hn

private lemma reiter_solvable_aux (n : ℕ) (H : Type) [Group H]
    (hn : derivedSeries H n = ⊥) : Reiter H H := by
  induction n generalizing H with
  | zero =>
    have ht : (⊤ : Subgroup H) = ⊥ := hn
    haveI : Subsingleton H := ⟨fun a b => by
      have h (x : H) : x = 1 := Subgroup.mem_bot.mp (ht ▸ Subgroup.mem_top x)
      rw [h a,h b]⟩
    exact reiter_abelian
  | succ n ih =>
    let K := commutator H
    have ho (m : ℕ) : (derivedSeries K m).map K.subtype = derivedSeries H (m+1) := by
      induction m with
      | zero =>
        change (⊤ : Subgroup K).map K.subtype = K
        exact (MonoidHom.range_eq_map _).symm.trans K.range_subtype
      | succ m ih' =>
        change (⁅derivedSeries K m, derivedSeries K m⁆).map K.subtype =
          ⁅derivedSeries H (m+1),derivedSeries H (m+1)⁆
        rw [Subgroup.map_commutator,ih']
    apply reiter_extension K
    · apply ih
      apply Subgroup.map_injective K.subtype_injective
      rw [ho, hn, Subgroup.map_bot]
    · haveI : IsMulCommutative (H ⧸ K) := Subgroup.Normal.quotient_commutative_iff_commutator_le.2 le_rfl
      exact reiter_abelian

private lemma reiter_solvable (H : Type) [Group H] [Group.IsSolvable H] : Reiter H H := by
  obtain ⟨n,hn⟩ := (inferInstance : Group.IsSolvable H)
  exact reiter_solvable_aux n H hn

private lemma reiter_local [Group H] (h : ∀ E : Finset H, ∃ K : Subgroup H,
    (∀ g ∈ E, g ∈ K) ∧ Reiter K K) : Reiter H H := by
  classical
  intro E ε hε
  obtain ⟨K,hK,hRe⟩ := h E
  let U := E.attach.image (fun x => (⟨x.val,hK _ x.property⟩ : K))
  obtain ⟨p,hp,hm,hl⟩ := hRe U ε hε
  refine ⟨p.mapDomain K.subtype, Finsupp.mapDomain_nonneg hp, (mass_map _ _).trans hm, ?_⟩
  intro g hg
  let b : K := ⟨g,hK g hg⟩
  have hu : b ∈ U := Finset.mem_image.mpr ⟨⟨g,hg⟩,Finset.mem_attach _ _,rfl⟩
  have he : move g (p.mapDomain K.subtype) = (move b p).mapDomain K.subtype := by
    rw [move,move,← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp]
    rfl
  rw [loss,he,← Finsupp.mapDomain_sub]
  exact (size_map_le _ _).trans_lt (hl b hu)

private def fixWords (n : ℕ) : Subgroup Tree :=
  { carrier := {p | ∀ w : List Z, w.length ≤ n → actWord p w = w}
    one_mem' := fun _ _ => actWord_one _
    mul_mem' := fun hp hq w hw => by rw [actWord_mul, hq _ hw, hp _ hw]
    inv_mem' := fun {p} hp w hw => by
      have h := actWord_mul p⁻¹ p w
      rwa [inv_mul_cancel, actWord_one,hp _ hw,eq_comm] at h }

private lemma fixWords_mono (m n : ℕ) (h : m ≤ n) : fixWords n ≤ fixWords m :=
  fun _ hg w hw => hg w (hw.trans h)

private lemma fixWords_portrait (n : ℕ) (p : Tree) :
    p ∈ fixWords (n+1) ↔ ∀ w : List Z, w.length ≤ n → p w = 1 := by
  constructor
  · intro hp w hw
    have hf : actWord p (w ++ [1]) = w ++ [1] := hp (w ++ [1]) (by simpa using hw)
    have hu : actWord p w = w := hp w (by omega)
    simpa [actWord_append,hu,actWord,sectionWord] using hf
  · intro hf w hw
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton u i ih =>
      have hu : u.length ≤ n := by simpa using hw
      rw [actWord_append,ih (by omega)]
      simp [actWord,sectionWord,hf _ hu]

private lemma fixWords_comm (n : ℕ) :
    ⁅fixWords n, fixWords n⁆ ≤ fixWords (n+1) := by
  apply Subgroup.commutator_le.mpr
  intro p hp q hq
  apply (fixWords_portrait n _).2
  intro w hw
  have hpi := (fixWords n).inv_mem hp w hw
  have hqi := (fixWords n).inv_mem hq w hw
  have hinv (a : Tree) (ha : a ∈ fixWords n) : (a⁻¹) w = (a w)⁻¹ := by
    have h := congrFun (inv_mul_cancel a) w
    change (a⁻¹) (actWord a w) * a w = 1 at h
    rw [ha w hw] at h
    exact eq_inv_of_mul_eq_one_left h
  rw [commutatorElement_def]
  simp only [tree_mul_apply, actWord_mul, hpi, hqi, hq _ hw, hinv p hp, hinv q hq]
  simp [mul_assoc,mul_left_comm,mul_comm]

private lemma solvable_treeAt (n : ℕ) : Group.IsSolvable (treeAt n) := by
  have hs (k : ℕ) : derivedSeries (treeAt n) k ≤ (fixWords k).comap (treeAt n).subtype := by
    induction k with
    | zero =>
      intro p _ w hw
      have : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      subst w
      rfl
    | succ k ih =>
      rw [derivedSeries_succ, ← Subgroup.map_le_iff_le_comap] at *
      rw [Subgroup.map_commutator]
      exact (Subgroup.commutator_mono ih ih).trans (fixWords_comm k)
  refine ⟨⟨n,le_bot_iff.mp (fun p hp => ?_)⟩⟩
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  funext w
  change p.val w = 1
  by_cases hw : n ≤ w.length
  · exact p.property _ hw
  · obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
    exact (fixWords_portrait k _).1 (hs _ hp) _ (by omega)

private def shiftA : good := ⟨shift,witness_le_good shift_mem⟩
private def directedA : good := ⟨directed,witness_le_good directed_mem⟩
private def toGood : G →* good := Subgroup.inclusion witness_le_good

private lemma germ_shift (x : Ray) : germ shiftA x = 0 :=
  germ_of_rooted (n := 0) rfl

private lemma germ_directed (x : Ray) : germ directedA x = if x = origin then 1 else 0 := by
  classical
  have h : sectionWord directedA.val (initialWord x.val 0) = directed ^ (1 : ℤ) :=
    (zpow_one directed).symm
  split_ifs with hx
  · subst x
    exact germ_of_power h (fun _ _ => rfl)
  · apply germ_off_power h
    intro he
    exact hx (Subtype.ext (funext fun j => he j (Nat.zero_le _)))

private lemma germ_inv (p : good) (x : Ray) : germ p⁻¹ x = -germ p (p⁻¹ • x) := by
  have h := germ_mul p p⁻¹ x
  rw [mul_inv_cancel,germ_one] at h
  omega

private def finiteGerm : Subgroup good where
  carrier := {p | (support (germ p)).Finite}
  one_mem' := by
    change HasFiniteSupport (germ 1)
    rw [show germ 1 = 0 from funext germ_one]
    exact hasFiniteSupport_fun_zero
  mul_mem' {p q} hp hq := by
    change HasFiniteSupport (germ (p*q))
    rw [show germ (p*q) = (fun x => germ p (q • x)) + germ q from funext (germ_mul _ _)]
    have h : HasFiniteSupport (fun x => germ p (q • x)) :=
      hp.preimage_embedding ⟨_,MulAction.injective q⟩
    exact h.add hq
  inv_mem' {p} hp := by
    change HasFiniteSupport (germ p⁻¹)
    rw [show germ p⁻¹ = -(fun x => germ p (p⁻¹ • x)) from funext (germ_inv _)]
    have h : HasFiniteSupport (fun x => germ p (p⁻¹ • x)) := hp.preimage_embedding ⟨_,MulAction.injective p⁻¹⟩
    exact h.neg

private lemma toGood_finite (p : G) : toGood p ∈ finiteGerm := by
  have htop : Subgroup.closure ({shiftG, directedG} : Set G) = ⊤ := by
    apply (Subgroup.map_injective witness.subtype_injective)
    rw [MonoidHom.map_closure]
    have e : witness.subtype '' ({shiftG, directedG} : Set G) = {shift,directed} := by
      rw [Set.image_insert_eq,Set.image_singleton]
      rfl
    rw [e]
    exact witness.range_subtype.symm.trans (MonoidHom.range_eq_map _)
  have hsub : Subgroup.closure ({shiftG, directedG} : Set G) ≤ finiteGerm.comap toGood := by
    apply (Subgroup.closure_le _).2
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · change (support (germ shiftA)).Finite
      rw [show germ shiftA = 0 from funext germ_shift]
      exact hasFiniteSupport_fun_zero
    · rw [Set.mem_singleton_iff] at hx
      subst x
      change (support (germ directedA)).Finite
      exact (Set.finite_singleton origin).subset (by
        intro x hx
        by_contra he
        have hn : x ≠ origin := fun eq => he (eq ▸ Set.mem_singleton origin)
        exact hx (by simp [germ_directed,hn]))
  exact hsub (by rw [htop]; trivial)

private def FinConfig := {f : Config // (support f).Finite}

private instance actGConfig : MulAction G Config := MulAction.compHom Config toGood
private instance actGRay : MulAction G Ray := MulAction.compHom Ray toGood

private instance : MulAction G FinConfig where
  smul p f := ⟨p • f.val, by
    have hp := toGood_finite p
    have eq : p • f.val = (fun x : Ray => f.val ((toGood p)⁻¹ • x)) +
        (fun x : Ray => germ (toGood p) ((toGood p)⁻¹ • x)) := rfl
    rw [eq]
    have h : HasFiniteSupport (fun x : Ray => f.val ((toGood p)⁻¹ • x)) :=
      f.property.preimage_embedding ⟨_,MulAction.injective (toGood p)⁻¹⟩
    exact h.add (hp.preimage_embedding ⟨_,MulAction.injective (toGood p)⁻¹⟩)⟩
  one_smul f := Subtype.ext (one_smul G f.val)
  mul_smul p q f := Subtype.ext (mul_smul p q f.val)

private lemma reiter_config_stabilizer (v : FinConfig) :
    Reiter (MulAction.stabilizer G v) (MulAction.stabilizer G v) := by
  let H := MulAction.stabilizer G v
  obtain ⟨b,hb⟩ := graft_germs v.val v.property
  have hb' : b • (0 : Config) = v.val := by
    funext x
    change 0 + germ b (b⁻¹ • x) = v.val x
    rw [zero_add,hb,smul_inv_smul]
  let f : H →* Tree :=
    good.subtype.comp ((MulAut.conj b⁻¹).toMonoidHom.comp (toGood.comp H.subtype))
  have hfi : Injective f := good.subtype_injective.comp
    ((MulAut.conj b⁻¹).injective.comp ((Subgroup.inclusion_injective witness_le_good).comp H.subtype_injective))
  have hfinite (g : H) : ∃ n, f g ∈ treeAt n := by
    let p := MulAut.conj b⁻¹ (toGood g.val)
    have h₁ : toGood g.val • v.val = v.val :=
      congrArg (fun z : FinConfig => z.val) (MulAction.mem_stabilizer_iff.mp g.property)
    have he : p • (0 : Config) = 0 := by
      change (b⁻¹ * toGood g.val * b⁻¹⁻¹) • (0 : Config) = 0
      rw [inv_inv,mul_smul,hb',mul_smul,h₁,← hb',inv_smul_smul]
    apply mem_treeAt_of_zero_germ p
    intro x
    have h := congrFun he (p • x)
    change 0 + germ p (p⁻¹ • (p • x)) = 0 at h
    simpa only [zero_add,inv_smul_smul] using h
  apply reiter_local
  intro E
  classical
  choose n hn using hfinite
  let N := E.sup n
  let K := (treeAt N).comap f
  have hK : ∀ g ∈ E, g ∈ K := fun g hg w hw =>
    hn g w ((Finset.le_sup (f := n) hg).trans hw)
  letI : Group.IsSolvable (treeAt N) := solvable_treeAt N
  let I : K →* treeAt N := (f.comp K.subtype).codRestrict _ (fun x => x.property)
  letI : Group.IsSolvable K := Group.isSolvable_of_isSolvable_injective (f := I)
    (fun _ _ he => Subtype.ext (hfi (congrArg (fun z : treeAt N => z.val) he)))
  exact ⟨K,hK,reiter_solvable K⟩

end Weights

private def prepend (i : Z) (x : Ray) : Ray :=
  ⟨fun n => Nat.casesOn n i x.val,
    let ⟨N,hN⟩ := x.property
    ⟨N+1,fun n hn => by cases n with
      | zero => omega
      | succ n => exact hN _ (by omega)⟩⟩

private def tail (x : Ray) : Ray :=
  ⟨fun n => x.val (n+1), let ⟨N,hN⟩ := x.property; ⟨N,fun n hn => hN _ (by omega)⟩⟩

private def raySplit : Z × Ray ≃ Ray where
  toFun p := prepend p.1 p.2
  invFun x := (x.val 0,tail x)
  left_inv p := rfl
  right_inv x := by
    apply Subtype.ext
    funext n
    cases n <;> rfl

private lemma prefix_prepend (i : Z) (x : Ray) (n : ℕ) :
    initialWord (prepend i x).val (n+1) = i :: initialWord x.val n := by
  unfold initialWord
  rw [List.ofFn_succ]
  rfl

private lemma root_run (z : Z) (i : Z) (x : Ray) :
    run (rooted z) (prepend i x).val = (prepend (z*i) x).val := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    rw [run,prefix_prepend]
    change 1 * x.val n = x.val n
    exact one_mul _

private lemma shift_prepend (i : Z) (x : Ray) :
    shiftG • prepend i x = prepend (step*i) x :=
  Subtype.ext (root_run step i x)

private lemma directed_prepend (i : Z) (x : Ray) :
    directedG • prepend i x = prepend i
      (if i = 1 then directedG • x else if i = step then shiftG • x else x) := by
  apply Subtype.ext
  funext n
  cases n with
  | zero =>
    change directed [] * i = i
    rw [directed_root,one_mul]
  | succ n =>
    change run directed (prepend i x).val (n+1) = _
    rw [run,prefix_prepend,directed_cons]
    split_ifs <;> first | rfl | simp [prepend,tree_one_apply]

private lemma directed_origin : directedG • origin = origin := by
  apply Subtype.ext
  funext n
  change run directed origin.val n = 1
  have h : sectionWord directed (initialWord origin.val n) = directed ^ (1 : ℤ) :=
    section_power_persists (n := 0) _ _ ((zpow_one directed).symm :
      sectionWord directed (initialWord origin.val 0) = _) (by intros; rfl) (Nat.zero_le n)
  have eh := congrFun h []
  have hd : directed (initialWord origin.val n) = 1 := by
    simpa [sectionWord,root_directed_pow] using eh
  change directed (initialWord origin.val n) * 1 = 1
  simp [hd]

section Energy

variable {X Y I : Type}

private def energy (e : Equiv.Perm X) (f : X → ℝ) : ℝ :=
  ∑ᶠ x, (f (e x) - f x)^2

private lemma diff_finite (e : Equiv.Perm X) {f : X → ℝ} (hf : HasFiniteSupport f) :
    HasFiniteSupport (fun x => f (e x) - f x) := by
  have h : HasFiniteSupport (fun x => f (e x)) := hf.preimage_embedding e.toEmbedding
  exact h.sub hf

private lemma sq_finite {f : X → ℝ} (hf : HasFiniteSupport f) :
    HasFiniteSupport (fun x => f x ^ 2) :=
  hf.subset (fun x hx hx₀ => hx (by simp [hx₀]))

private lemma finite_const_mul {f : X → ℝ} (hf : HasFiniteSupport f) (c : ℝ) :
    HasFiniteSupport (fun x => c * f x) :=
  hf.subset (fun x hx hz => hx (by simp [hz]))

private lemma energy_nonneg (e : Equiv.Perm X) (f : X → ℝ) : 0 ≤ energy e f := by
  exact finsum_nonneg (fun x => sq_nonneg _)

private def IsCut (s : Finset X) (f : X → ℝ) : Prop :=
  HasFiniteSupport f ∧ (∀ x, f x ∈ Set.Icc 0 1) ∧ ∀ x ∈ s, f x = 1

private lemma energy_reduce [Finite I] (e : I → Equiv.Perm X) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s : Finset X, ∃ f, IsCut s f ∧ ∀ i, energy (e i) f ≤ C)
    (s : Finset X) (ε : ℝ) (hε : 0 < ε) :
    ∃ f, IsCut s f ∧ ∀ i, energy (e i) f < ε := by
  classical
  have go (n : ℕ) : ∃ f, IsCut s f ∧ ∀ i, energy (e i) f ≤ C / (n+1 : ℝ) := by
    induction n with
    | zero => simpa using h s
    | succ n ih =>
      obtain ⟨f,⟨hff,hfr,hfs⟩,hf⟩ := ih
      let V : Set X := (↑s : Set X) ∪ support f ∪
        (⋃ i, (e i) '' support f ∪ (e i).symm '' support f)
      have hV : V.Finite :=
        (s.finite_toSet.union hff).union (Set.finite_iUnion fun i =>
          (hff.image (e i)).union (hff.image (e i).symm))
      obtain ⟨u,⟨huf,hur,hus⟩,he⟩ := h hV.toFinset
      let a : ℝ := (n:ℝ)+1
      have ha : 0 < a := by dsimp [a]; positivity
      let v : X → ℝ := fun x => (a * f x + u x) / (a+1)
      have hvf : HasFiniteSupport v := (hff.union huf).subset (fun x hx => by
        by_contra h
        have he := not_or.mp (show ¬(x ∈ support f ∨ x ∈ support u) from h)
        exact hx (by simp [v, notMem_support.mp he.1, notMem_support.mp he.2]))
      refine ⟨v,⟨hvf,fun x => ?_,fun x hx => ?_⟩,fun i => ?_⟩
      · refine ⟨div_nonneg (by nlinarith [(hfr x).1,(hur x).1]) (by linarith),?_⟩
        apply (div_le_iff₀ (by linarith : 0 < a+1)).2
        nlinarith [(hfr x).2,(hur x).2]
      · have hu := hus x (hV.mem_toFinset.mpr (Or.inl (Or.inl hx)))
        simp [v,hfs x hx,hu,show a+1 ≠ 0 by linarith]
      · have ept (x : X) : (v (e i x)-v x)^2 =
            (a^2 * (f (e i x)-f x)^2 + (u (e i x)-u x)^2) / (a+1)^2 := by
          have ho : f (e i x)=f x ∨ u (e i x)=u x := by
            by_cases hx : x ∈ support f
            · have h1 := hus x (hV.mem_toFinset.mpr (Or.inl (Or.inr hx)))
              have h2 := hus (e i x) (hV.mem_toFinset.mpr (Or.inr
                (Set.mem_iUnion.mpr ⟨i, Or.inl ⟨x,hx,rfl⟩⟩)))
              exact Or.inr (h2.trans h1.symm)
            · by_cases he' : e i x ∈ support f
              · have h1 := hus (e i x) (hV.mem_toFinset.mpr (Or.inl (Or.inr he')))
                have h2 := hus x (hV.mem_toFinset.mpr (Or.inr
                  (Set.mem_iUnion.mpr ⟨i, Or.inr ⟨e i x,he',(e i).symm_apply_apply x⟩⟩)))
                exact Or.inr (h1.trans h2.symm)
              · exact Or.inl ((notMem_support.mp he').trans (notMem_support.mp hx).symm)
          have ha' : a+1 ≠ 0 := by linarith
          rcases ho with hh | hh <;> dsimp [v] <;> rw [hh] <;> field_simp <;> ring
        have eE : energy (e i) v =
            (a^2 * energy (e i) f + energy (e i) u)/(a+1)^2 := by
          unfold energy
          have hs := sq_finite (diff_finite (e i) hff)
          have ht := sq_finite (diff_finite (e i) huf)
          have hS := finite_const_mul hs (a^2)
          have heq : (∑ᶠ x, a^2 * (f (e i x)-f x)^2) = a^2 * ∑ᶠ x, (f (e i x)-f x)^2 := by
            calc
              _ = ∑ᶠ x, (f (e i x)-f x)^2*a^2 := finsum_congr (fun _ => mul_comm _ _)
              _ = _ := (finsum_mul' _ _ hs).symm.trans (mul_comm _ _)
          simp_rw [ept,div_eq_mul_inv]
          have hst : HasFiniteSupport (fun x => a^2 * (f (e i x)-f x)^2 + (u (e i x)-u x)^2) :=
            hS.add ht
          rw [← finsum_mul' _ _ hst, finsum_add_distrib hS ht,heq]
        rw [eE,Nat.cast_succ]
        change (a^2 * energy (e i) f + energy (e i) u)/(a+1)^2 ≤ C/(a+1)
        have hax : a+1 ≠ 0 := by linarith
        have hfa : a * energy (e i) f ≤ C := by
          have hh := (le_div_iff₀ ha).mp (hf i)
          exact (mul_comm _ _).symm.le.trans hh
        have hF := mul_le_mul_of_nonneg_left hfa ha.le
        calc
          _ ≤ (a*C+C)/(a+1)^2 := div_le_div_of_nonneg_right (by nlinarith [he i]) (sq_nonneg _)
          _ = _ := by field_simp <;> ring
  obtain ⟨n,hn⟩ := exists_nat_gt (C/ε)
  obtain ⟨f,hf,he⟩ := go n
  refine ⟨f,hf,fun i => (he i).trans_lt ?_⟩
  have h₁ := (div_lt_iff₀ hε).1 hn
  rw [div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)]
  nlinarith

private lemma energy_sum_prod {f : X → ℝ} {g : Y → ℝ}
    (hf : HasFiniteSupport f) (hg : HasFiniteSupport g) :
    (∑ᶠ p : X × Y, f p.1 * g p.2) = (∑ᶠ x, f x) * ∑ᶠ y, g y := by
  classical
  have hs : support (fun p : X × Y => f p.1 * g p.2) ⊆ ↑(hf.toFinset ×ˢ hg.toFinset) := by
    intro p hp
    exact Finset.mem_product.mpr ⟨hf.mem_toFinset.mpr (fun h => hp (by simp [h])),
      hg.mem_toFinset.mpr (fun h => hp (by simp [h]))⟩
  rw [finsum_eq_sum_of_support_subset _ hs, finsum_eq_sum f hf, finsum_eq_sum g hg,
    Finset.sum_product, Finset.sum_mul_sum]

private lemma base_uniform_cut (s : Finset Z) :
    ∃ f, IsCut s f ∧ energy (Equiv.mulLeft step) f ≤ 2 := by
  classical
  let M : ℕ := s.sup (fun i => i.toAdd.natAbs)
  let f : Z → ℝ := fun i => if -(M:ℤ) ≤ i.toAdd ∧ i.toAdd ≤ (M:ℤ) then 1 else 0
  have hf : HasFiniteSupport f := (Set.finite_Icc (-(M:ℤ)) (M:ℤ)).preimage
    (show Set.InjOn Multiplicative.toAdd _ from Multiplicative.toAdd.injective.injOn) |>.subset
      (fun i hi => by
        by_contra h
        exact hi (if_neg h))
  refine ⟨f,⟨hf,fun i => ?_,fun i hi => ?_⟩,?_⟩
  · unfold f
    split_ifs <;> simp
  · have h := Finset.le_sup (f := fun i : Z => i.toAdd.natAbs) hi
    change i.toAdd.natAbs ≤ M at h
    have h' : -(M:ℤ) ≤ i.toAdd ∧ i.toAdd ≤ (M:ℤ) := by omega
    simp [f,h']
  · let U : Finset Z := {Multiplicative.ofAdd (-(M:ℤ)-1),Multiplicative.ofAdd (M:ℤ)}
    have hU : support (fun i => (f ((Equiv.mulLeft step) i) - f i)^2) ⊆ U := by
      intro i hi
      by_contra h
      have h1 : i.toAdd ≠ -(M:ℤ)-1 := by
        intro he
        exact h (Finset.mem_insert.mpr (Or.inl he))
      have h2 : i.toAdd ≠ (M:ℤ) := by
        intro he
        exact h (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr he)))
      have he : (-(M:ℤ) ≤ 1+i.toAdd ∧ 1+i.toAdd ≤ (M:ℤ)) ↔
          (-(M:ℤ) ≤ i.toAdd ∧ i.toAdd ≤ (M:ℤ)) := by omega
      apply hi
      change ((if -(M:ℤ) ≤ 1+i.toAdd ∧ 1+i.toAdd ≤ (M:ℤ) then (1:ℝ) else 0) -
        (if -(M:ℤ) ≤ i.toAdd ∧ i.toAdd ≤ (M:ℤ) then 1 else 0))^2 = 0
      simp [he]
    rw [energy,finsum_eq_sum_of_support_subset _ hU]
    calc
      _ ≤ ∑ i ∈ U, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        unfold f
        split_ifs <;> norm_num
      _ ≤ 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (Finset.card_insert_le _ _).trans (by simp)

private lemma base_small_cut (s : Finset Z) (ε : ℝ) (he : 0 < ε) :
    ∃ f, IsCut s f ∧ energy (Equiv.mulLeft step) f < ε := by
  obtain ⟨f,hf,hh⟩ := energy_reduce (fun _ : Unit => Equiv.mulLeft step)
    (C := 2) (by norm_num) (fun s => by obtain ⟨u,hu,he⟩ := base_uniform_cut s; exact ⟨u,hu,fun _ => he⟩) s ε he
  exact ⟨f,hf,hh ()⟩

private def rayProduct (u : Z → ℝ) (f : Ray → ℝ) : Ray → ℝ :=
  fun x => u (x.val 0) * f (tail x)

private lemma rayProduct_prepend (u : Z → ℝ) (f : Ray → ℝ) (i : Z) (x : Ray) :
    rayProduct u f (prepend i x) = u i * f x := rfl

private lemma rayProduct_cut {s : Finset Ray} {u : Z → ℝ} {f : Ray → ℝ}
    (hu : IsCut (s.image (fun x => x.val 0)) u) (hf : IsCut (s.image tail) f) :
    IsCut s (rayProduct u f) := by
  classical
  refine ⟨?_,?_,?_⟩
  · apply ((hu.1.prod hf.1).image raySplit).subset
    intro x hx
    refine ⟨raySplit.symm x,⟨?_,?_⟩,raySplit.apply_symm_apply x⟩
    · change u (x.val 0) ≠ 0
      intro h
      exact hx (by simp [rayProduct,h])
    · change f (tail x) ≠ 0
      intro h
      exact hx (by simp [rayProduct,h])
  · intro x
    exact ⟨mul_nonneg (hu.2.1 _).1 (hf.2.1 _).1,
      mul_le_one₀ (hu.2.1 _).2 (hf.2.1 _).1 (hf.2.1 _).2⟩
  · intro x hx
    rw [rayProduct,hu.2.2 _ (Finset.mem_image_of_mem _ hx),
      hf.2.2 _ (Finset.mem_image_of_mem _ hx),one_mul]

private lemma rayProduct_shift {u : Z → ℝ} {f : Ray → ℝ}
    (hu : HasFiniteSupport u) (hf : HasFiniteSupport f) :
    energy (MulAction.toPerm shiftG) (rayProduct u f) =
      energy (Equiv.mulLeft step) u * ∑ᶠ x, f x ^ 2 := by
  unfold energy
  rw [← finsum_comp_equiv raySplit]
  convert energy_sum_prod (sq_finite (diff_finite (Equiv.mulLeft step) hu)) (sq_finite hf) using 2
  funext p
  rcases p with ⟨i,x⟩
  change (rayProduct u f (shiftG • prepend i x) - rayProduct u f (prepend i x))^2 = _
  rw [shift_prepend,rayProduct_prepend,rayProduct_prepend]
  change (u (step*i) * f x - u i * f x)^2 = (u (step*i)-u i)^2 * f x^2
  ring

private lemma rayProduct_directed {u : Z → ℝ} {f : Ray → ℝ}
    (hf : HasFiniteSupport f) (hu₀ : u 1 = 1) (hu₁ : u step = 1) :
    energy (MulAction.toPerm directedG) (rayProduct u f) =
      energy (MulAction.toPerm directedG) f + energy (MulAction.toPerm shiftG) f := by
  unfold energy
  rw [← finsum_comp_equiv raySplit]
  let v (j : Z) (i : Z) : ℝ := if i = j then 1 else 0
  have hfV (j : Z) : HasFiniteSupport (v j) :=
    (Set.finite_singleton j).subset fun i hi => by
      by_contra h
      exact hi (if_neg h)
  have hfS (j : Z) : ∑ᶠ x, v j x = 1 := by
    rw [finsum_eq_sum_of_support_subset (v j) (s := {j}) (by
      intro i hi
      by_contra h
      exact hi (if_neg (by simpa using h)))]
    simp [v]
  let B (x : Ray) := (f (directedG • x) - f x)^2
  let C (x : Ray) := (f (shiftG • x) - f x)^2
  have hb : HasFiniteSupport B := sq_finite (diff_finite (MulAction.toPerm directedG) hf)
  have hc : HasFiniteSupport C := sq_finite (diff_finite (MulAction.toPerm shiftG) hf)
  have e : (fun p : Z × Ray =>
      (rayProduct u f (directedG • raySplit p) - rayProduct u f (raySplit p))^2) =
      fun p => v 1 p.1 * B p.2 + v step p.1 * C p.2 := by
    funext p
    rcases p with ⟨i,x⟩
    change (rayProduct u f (directedG • prepend i x) - rayProduct u f (prepend i x))^2 = _
    rw [directed_prepend,rayProduct_prepend,rayProduct_prepend]
    by_cases hi : i = 1
    · subst i
      simp [v,hu₀,Ne.symm step_ne_one,B]
    · by_cases hj : i = step
      · subst i
        simp [v,hu₁,step_ne_one,C]
      · simp [v,hi,hj]
  change (∑ᶠ p : Z × Ray, (rayProduct u f (directedG • raySplit p) - rayProduct u f (raySplit p))^2) = _
  rw [e,finsum_add_distrib]
  · rw [energy_sum_prod (hfV 1) hb,energy_sum_prod (hfV step) hc,hfS,hfS,one_mul,one_mul]
    rfl
  · exact ((hfV 1).prod hb).subset fun p hp => ⟨fun h => hp (by simp [h]),fun h => hp (by simp [h])⟩
  · exact ((hfV step).prod hc).subset fun p hp => ⟨fun h => hp (by simp [h]),fun h => hp (by simp [h])⟩

private lemma singleton_ray_energy :
    ∃ f, IsCut {origin} f ∧ energy (MulAction.toPerm directedG) f = 0 ∧
      energy (MulAction.toPerm shiftG) f ≤ 2 := by
  classical
  let f : Ray → ℝ := fun x => if x = origin then 1 else 0
  refine ⟨f,⟨(Set.finite_singleton origin).subset ?_,?_,?_⟩,?_,?_⟩
  · intro x hx
    by_contra h
    exact hx (if_neg h)
  · intro x
    by_cases hx : x = origin <;> simp [f,hx]
  · intro x hx
    simpa [f] using hx
  · unfold energy
    have h (x : Ray) : (directedG • x = origin) ↔ x = origin :=
      (show directedG • x = origin ↔ directedG • x = directedG • origin by rw [directed_origin]).trans
        (MulAction.injective directedG).eq_iff
    change (∑ᶠ x : Ray, (f (directedG • x) - f x)^2) = 0
    simp [f,h]
  · unfold energy
    let e : Equiv.Perm Ray := MulAction.toPerm shiftG
    have hh : support (fun x => (f (e x) - f x)^2) ⊆ ({origin,e.symm origin} : Finset Ray) := by
      intro x hx
      by_contra h
      change ¬ x ∈ ({origin,e.symm origin} : Finset Ray) at h
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
      have hh : e x ≠ origin := fun he => h.2 (e.eq_symm_apply.mpr he)
      exact hx (by simp [f, h.1,hh])
    rw [finsum_eq_sum_of_support_subset _ hh]
    calc
      _ ≤ ∑ x ∈ ({origin,e.symm origin} : Finset Ray), (1:ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        unfold f
        split_ifs <;> norm_num
      _ ≤ 2 := by
        simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast (Finset.card_insert_le _ _).trans (by simp)

private lemma uniform_ray_cut (s : Finset Ray) :
    ∃ f, IsCut s f ∧ energy (MulAction.toPerm shiftG) f ≤ 3 ∧
      energy (MulAction.toPerm directedG) f ≤ 3 := by
  classical
  have stepCut (s : Finset Ray) (f : Ray → ℝ) (δ : ℝ) (hδ : 0 < δ)
      (hf : IsCut (s.image tail) f) :
      ∃ g, IsCut s g ∧ energy (MulAction.toPerm shiftG) g ≤ δ ∧
        energy (MulAction.toPerm directedG) g =
          energy (MulAction.toPerm directedG) f + energy (MulAction.toPerm shiftG) f := by
    let C := ∑ᶠ x, f x ^ 2
    have hc : 0 ≤ C := finsum_nonneg fun x => sq_nonneg _
    obtain ⟨u,hu,he⟩ := base_small_cut (insert 1 (insert step (s.image (fun x => x.val 0))))
      (δ/(1+C)) (by positivity)
    refine ⟨rayProduct u f,rayProduct_cut ⟨hu.1,hu.2.1,fun x hx => hu.2.2 x (by simp [hx])⟩ hf,?_,?_⟩
    · rw [rayProduct_shift hu.1 hf.1]
      change energy (Equiv.mulLeft step) u * C ≤ δ
      have h := (le_div_iff₀ (by positivity : 0 < 1+C)).mp he.le
      nlinarith [energy_nonneg (Equiv.mulLeft step) u]
    · exact rayProduct_directed hf.1 (hu.2.2 1 (by simp))
        (hu.2.2 step (by simp))
  have go (D : ℕ) (s : Finset Ray) (hD : ∀ x ∈ s, ∀ j ≥ D, x.val j = 1)
      (δ : ℝ) (hδ : 0 < δ) :
      ∃ f, IsCut s f ∧ energy (MulAction.toPerm shiftG) f ≤ δ ∧
        energy (MulAction.toPerm directedG) f ≤ 2+δ := by
    induction D generalizing s δ with
    | zero =>
      obtain ⟨f,hf,ha,ht⟩ := singleton_ray_energy
      have hs : IsCut (s.image tail) f := ⟨hf.1,hf.2.1,fun x hx => by
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
        apply hf.2.2
        exact Finset.mem_singleton.mpr (Subtype.ext (funext fun j => hD y hy _ (Nat.zero_le _)))⟩
      obtain ⟨g,hg,hgt,he⟩ := stepCut s f δ hδ hs
      exact ⟨g,hg,hgt,by linarith⟩
    | succ D ih =>
      have hs (x : Ray) (hx : x ∈ s.image tail) (j : ℕ) (hj : D ≤ j) : x.val j = 1 := by
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
        exact hD y hy _ (by omega)
      obtain ⟨f,hf,ht,ha⟩ := ih (s.image tail) hs (δ/2) (by positivity)
      obtain ⟨g,hg,hgt,he⟩ := stepCut s f δ hδ hf
      exact ⟨g,hg,hgt,by linarith⟩
  let D := s.sup (fun x => x.property.choose)
  have hD (x : Ray) (hx : x ∈ s) (j : ℕ) (hj : D ≤ j) : x.val j = 1 :=
    x.property.choose_spec _ ((Finset.le_sup (f := fun x => x.property.choose) hx).trans hj)
  obtain ⟨f,hf,ht,ha⟩ := go D s hD 1 (by norm_num)
  exact ⟨f,hf,by linarith,by linarith⟩

private lemma small_ray_cut (ε : ℝ) (he : 0 < ε) :
    ∃ f, IsCut {origin} f ∧ energy (MulAction.toPerm shiftG) f < ε ∧
      energy (MulAction.toPerm directedG) f < ε := by
  let E : Bool → Equiv.Perm Ray := fun b => if b then MulAction.toPerm shiftG else MulAction.toPerm directedG
  obtain ⟨f,hf,h⟩ := energy_reduce E (C := 3) (by norm_num)
    (fun s => by
      obtain ⟨f,hf,ht,ha⟩ := uniform_ray_cut s
      exact ⟨f,hf,fun b => by cases b <;> assumption⟩) {origin} ε he
  exact ⟨f,hf,h true,h false⟩

end Energy

private def delta (k : ℤ) : ℝ := if k = 0 then 1 else 0

private def amplitude (l : Ray → ℤ → ℝ) (v : FinConfig) : ℝ :=
  ∏ᶠ x, l x (v.val x)

private lemma amplitude_formula {S : Finset Ray} {l : Ray → ℤ → ℝ}
    (hl : ∀ x ∉ S, l x = delta) (v : FinConfig) :
    amplitude l v = if ∀ x ∉ S, v.val x = 0 then ∏ i : S, l i (v.val i) else 0 := by
  classical
  have hss : mulSupport (fun x => l x (v.val x)) ⊆ (↑S : Set Ray) ∪ support v.val := by
    intro x hx
    by_contra h
    have h₀ : x ∉ S := fun hs => h (Or.inl hs)
    have h₁ : v.val x = 0 := by
      by_contra he
      exact h (Or.inr he)
    exact hx (by simp [hl x h₀,h₁,delta])
  have hs : HasFiniteMulSupport (fun x => l x (v.val x)) :=
    (S.finite_toSet.union v.property).subset hss
  by_cases h : ∀ x ∉ S, v.val x = 0
  · rw [if_pos h,amplitude,finprod_eq_prod_of_mulSupport_subset _ (s := S)]
    · exact (Finset.prod_coe_sort (s := S) (f := fun i => l i (v.val i))).symm
    · intro x hx
      by_contra he
      exact hx (by simp [hl x he,h x he,delta])
  · rw [if_neg h,amplitude,finprod_eq_prod _ hs]
    push Not at h
    obtain ⟨x,hx,hz⟩ := h
    have e : l x (v.val x) = 0 := by simp [hl x hx,delta,hz]
    exact Finset.prod_eq_zero (hs.mem_toFinset.mpr (by simp [e])) e

private def padConfig (S : Finset Ray) (f : S → ℤ) : FinConfig :=
  ⟨fun x => if h : x ∈ S then f ⟨x,h⟩ else 0,
    S.finite_toSet.subset fun x hx => by
      by_contra h
      exact hx (dif_neg h)⟩

private lemma pad_inj (S : Finset Ray) : Injective (padConfig S) := by
  intro f g h
  funext i
  have e := congrArg (fun v : FinConfig => v.val i.val) h
  simpa [padConfig,i.property] using e

private lemma amp_finite {S : Finset Ray} {K : Finset ℤ} {l : Ray → ℤ → ℝ}
    (hl : ∀ x ∉ S, l x = delta) (hK : ∀ x ∈ S, ∀ k ∉ K, l x k = 0) :
    HasFiniteSupport (amplitude l) := by
  classical
  let E : Finset (S → ℤ) := Fintype.piFinset (fun _ => K)
  apply (E.image (padConfig S)).finite_toSet.subset
  intro v hv
  have ho : ∀ x ∉ S, v.val x = 0 := by
    by_contra h
    apply hv
    rw [amplitude_formula hl,if_neg h]
  let u : S → ℤ := fun x => v.val x
  refine Finset.mem_image.mpr ⟨u,Fintype.mem_piFinset.mpr (fun x => ?_),?_⟩
  · by_contra h
    apply hv
    rw [amplitude_formula hl,if_pos ho]
    exact Finset.prod_eq_zero (Finset.mem_univ x) (hK x x.property _ h)
  · apply Subtype.ext
    funext x
    by_cases hx : x ∈ S <;> simp [padConfig,hx,u,ho]

private lemma amp_inner {S : Finset Ray} {K : Finset ℤ} {l r : Ray → ℤ → ℝ}
    (hl : ∀ x ∉ S, l x = delta) (hr : ∀ x ∉ S, r x = delta)
    (hK : ∀ x ∈ S, ∀ k ∉ K, l x k = 0) :
    (∑ᶠ v, amplitude l v * amplitude r v) = ∏ i : S, ∑ k ∈ K, l i k * r i k := by
  classical
  let E : Finset (S → ℤ) := Fintype.piFinset (fun _ => K)
  have hs : support (fun v => amplitude l v * amplitude r v) ⊆ E.image (padConfig S) := by
    intro v hv
    have hv' : v ∈ support (amplitude l) := fun he => hv (by simp [he])
    have ho : ∀ x ∉ S, v.val x = 0 := by
      by_contra h
      apply hv'
      rw [amplitude_formula hl,if_neg h]
    let u : S → ℤ := fun x => v.val x
    refine Finset.mem_image.mpr ⟨u,Fintype.mem_piFinset.mpr (fun x => ?_),?_⟩
    · by_contra h
      apply hv'
      rw [amplitude_formula hl,if_pos ho]
      exact Finset.prod_eq_zero (Finset.mem_univ x) (hK x x.property _ h)
    · apply Subtype.ext
      funext x
      by_cases hx : x ∈ S <;> simp [padConfig,hx,u,ho]
  rw [finsum_eq_sum_of_support_subset _ hs,Finset.sum_image (fun a _ b _ e => pad_inj S e)]
  refine (Finset.sum_congr rfl (fun (f : S → ℤ) _ => ?_)).trans (Finset.sum_prod_piFinset K _)
  have h₀ : ∀ x ∉ S, (padConfig S f).val x = 0 := by
    intro x hx
    simp [padConfig,hx]
  rw [amplitude_formula hl,amplitude_formula hr,if_pos h₀,if_pos h₀,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp [padConfig,i.property]

private lemma one_sub_prod_le {I : Type} (s : Finset I) (c : I → ℝ)
    (hc : ∀ i ∈ s, c i ∈ Set.Icc 0 1) :
    1 - ∏ i ∈ s, c i ≤ ∑ i ∈ s, (1-c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hp : 0 ≤ ∏ j ∈ s, c j := Finset.prod_nonneg fun j hj => (hc _ (Finset.mem_insert_of_mem hj)).1
    have hu : ∏ j ∈ s, c j ≤ 1 := Finset.prod_le_one
      (fun j hj => (hc _ (Finset.mem_insert_of_mem hj)).1)
      (fun j hj => (hc _ (Finset.mem_insert_of_mem hj)).2)
    have hv := hc i (Finset.mem_insert_self _ _)
    have hih := ih (fun j hj => hc _ (Finset.mem_insert_of_mem hj))
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hu)]

private lemma amp_distance {S : Finset Ray} {K : Finset ℤ} {l r : Ray → ℤ → ℝ}
    (hl : ∀ x ∉ S, l x = delta) (hr : ∀ x ∉ S, r x = delta)
    (hlK : ∀ x ∈ S, ∀ k ∉ K, l x k = 0) (hrK : ∀ x ∈ S, ∀ k ∉ K, r x k = 0)
    (hln : ∀ x ∈ S, ∀ k, 0 ≤ l x k) (hrn : ∀ x ∈ S, ∀ k, 0 ≤ r x k)
    (hlu : ∀ x ∈ S, ∑ k ∈ K, (l x k)^2 = 1)
    (hru : ∀ x ∈ S, ∑ k ∈ K, (r x k)^2 = 1) :
    (∑ᶠ v, (amplitude l v - amplitude r v)^2) ≤
      ∑ x : S, ∑ k ∈ K, (l x k-r x k)^2 := by
  let c (x : S) : ℝ := ∑ k ∈ K, l x k * r x k
  have hcu (x : S) : c x ∈ Set.Icc 0 1 := by
    have hn : 0 ≤ c x := Finset.sum_nonneg fun _ _ => mul_nonneg (hln x x.property _) (hrn x x.property _)
    refine ⟨hn,?_⟩
    have h := Finset.sum_mul_sq_le_sq_mul_sq K (l x) (r x)
    rw [hlu x x.property,hru x x.property,one_mul] at h
    nlinarith
  have hlm : (∑ᶠ v, amplitude l v ^ 2) = 1 := by
    simp_rw [pow_two]
    rw [amp_inner hl hl hlK]
    simp [← pow_two, hlu]
  have hrm : (∑ᶠ v, amplitude r v ^ 2) = 1 := by
    simp_rw [pow_two]
    rw [amp_inner hr hr hrK]
    simp [← pow_two,hru]
  have hls := amp_finite hl hlK
  have hrs := amp_finite hr hrK
  have hcross : HasFiniteSupport (fun v => amplitude l v * amplitude r v) :=
    hls.subset (fun v hv he => hv (by simp [he]))
  have hform (v : FinConfig) : (amplitude l v-amplitude r v)^2 =
      (amplitude l v)^2+(amplitude r v)^2-2*(amplitude l v*amplitude r v) := by ring
  have hsum := one_sub_prod_le (Finset.univ : Finset S) c (fun i _ => hcu i)
  have hi (x : S) : ∑ k ∈ K, (l x k-r x k)^2 = 2*(1-c x) := by
    have e (k : ℤ) : (l x k-r x k)^2 = (l x k)^2+(r x k)^2-2*(l x k*r x k) := by ring
    simp_rw [e,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      hlu x x.property,hru x x.property]
    dsimp [c]
    ring
  simp_rw [hi,← Finset.mul_sum,hform]
  rw [finsum_sub_distrib, finsum_add_distrib, hlm,hrm]
  · have hcs : (∑ᶠ v, 2*(amplitude l v*amplitude r v)) =
        2 * ∑ᶠ v, amplitude l v * amplitude r v := by
      calc
        _ = ∑ᶠ v, (amplitude l v*amplitude r v)*2 :=
          finsum_congr (fun _ => mul_comm _ _)
        _ = _ := (finsum_mul' _ _ hcross).symm.trans (mul_comm _ _)
    rw [hcs,amp_inner hl hr hlK]
    change 1+1-2*(∏ x : S,c x) ≤ _
    linarith
  · exact sq_finite hls
  · exact sq_finite hrs
  · exact (sq_finite hls).add (sq_finite hrs)
  · exact finite_const_mul hcross _

private def flat (m : ℕ) (k : ℤ) : ℝ :=
  if 1 ≤ k ∧ k ≤ (m:ℤ) then (Real.sqrt m)⁻¹ else 0

private def spin (m : ℕ) (u : ℝ) (k : ℤ) : ℝ :=
  Real.cos (Real.pi*u/2) * delta k + Real.sin (Real.pi*u/2) * flat m k

private lemma spin_zero (m : ℕ) : spin m 0 = delta := by funext k; simp [spin]
private lemma spin_one (m : ℕ) : spin m 1 = flat m := by funext k; simp [spin]

private lemma spin_nonneg (m : ℕ) {u : ℝ} (hu : u ∈ Set.Icc 0 1) (k : ℤ) :
    0 ≤ spin m u k := by
  unfold spin
  have ha : 0 ≤ Real.pi*u/2 := by positivity [hu.1]
  have hb : Real.pi*u/2 ≤ Real.pi/2 := by nlinarith [Real.pi_pos,hu.2]
  have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hb⟩
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos])
  apply add_nonneg (mul_nonneg hc ?_) (mul_nonneg hs ?_)
  · unfold delta; split_ifs <;> norm_num
  · unfold flat; split_ifs <;> positivity

private lemma spin_cutoff (m : ℕ) (u : ℝ) (k : ℤ) (h : k ∉ Finset.Icc (-1 : ℤ) (m:ℤ)) :
    spin m u k = 0 := by
  have h' : ¬(-1 ≤ k ∧ k ≤ (m:ℤ)) := fun h' => h (Finset.mem_Icc.mpr h')
  have h0 : k ≠ 0 := by omega
  have hf : ¬(1 ≤ k ∧ k ≤ (m:ℤ)) := by omega
  simp [spin,delta,flat,h0,hf]

private lemma flat_square (m : ℕ) (hm : 0 < m) (d : ℤ) (hd : d = 0 ∨ d = 1) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) (m:ℤ), (flat m (k+d))^2 = 1 := by
  have hf : (Finset.Icc (-1 : ℤ) (m:ℤ)).filter
      (fun k => 1 ≤ k+d ∧ k+d ≤ (m:ℤ)) = Finset.Icc (1-d) ((m:ℤ)-d) := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_Icc]
    omega
  have hc : (Finset.Icc (1-d) ((m:ℤ)-d)).card = m := by
    rw [Int.card_Icc]
    congr 1
    omega
  simp_rw [flat, apply_ite (fun x : ℝ => x^2), zero_pow (by decide : 2 ≠ 0),
    Finset.sum_ite, hf, Finset.sum_const_zero, add_zero, Finset.sum_const, hc,
    nsmul_eq_mul, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (m:ℝ))]
  exact mul_inv_cancel₀ (by positivity)

private lemma spin_linear (m : ℕ) (hm : 0 < m) (a b : ℝ) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) (m:ℤ), (a*delta k + b*flat m k)^2 = a^2+b^2 := by
  have hf (k : ℤ) : (a*delta k+b*flat m k)^2 =
      a^2*(delta k)^2+b^2*(flat m k)^2 := by
    by_cases h : k = 0
    · simp [h,delta,flat]
    · simp [delta,h,mul_pow]
  have h₁ : ∑ k ∈ Finset.Icc (-1 : ℤ) (m:ℤ), delta k ^ 2 = 1 := by
    simp [delta,apply_ite (fun x : ℝ => x^2)]
  have h₂ : ∑ k ∈ Finset.Icc (-1 : ℤ) (m:ℤ), flat m k ^ 2 = 1 :=
    by simpa only [add_zero] using flat_square m hm 0 (Or.inl rfl)
  simp_rw [hf,Finset.sum_add_distrib,← Finset.mul_sum,h₁,h₂,mul_one]

private lemma spin_sq (m : ℕ) (hm : 0 < m) (u : ℝ) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) (m:ℤ), (spin m u k)^2 = 1 := by
  unfold spin
  rw [spin_linear m hm]
  linarith [Real.sin_sq_add_cos_sq (Real.pi*u/2)]

private lemma spin_change (m : ℕ) (hm : 0 < m) (u v : ℝ) :
    ∑ k ∈ Finset.Icc (-1 : ℤ) (m:ℤ), (spin m u k-spin m v k)^2 ≤
      (Real.pi^2/2)*(u-v)^2 := by
  have e (k : ℤ) : spin m u k - spin m v k =
      (Real.cos (Real.pi*u/2)-Real.cos (Real.pi*v/2))*delta k +
      (Real.sin (Real.pi*u/2)-Real.sin (Real.pi*v/2))*flat m k := by unfold spin; ring
  simp_rw [e]
  rw [spin_linear m hm]
  have h₁ := sq_le_sq.mpr (Real.abs_cos_sub_cos_le (Real.pi*u/2) (Real.pi*v/2))
  have h₂ := sq_le_sq.mpr (Real.abs_sin_sub_sin_le (Real.pi*u/2) (Real.pi*v/2))
  have h : (Real.pi*u/2-Real.pi*v/2)^2+(Real.pi*u/2-Real.pi*v/2)^2 =
      (Real.pi^2/2)*(u-v)^2 := by ring
  exact (add_le_add h₁ h₂).trans_eq h

private lemma spin_shift (m : ℕ) (hm : 0 < m) :
    (∑ k ∈ Finset.Icc (-1 : ℤ) (m:ℤ), (flat m (k+1)-flat m k)^2) ≤ 2/(m:ℝ) ∧
    (∑ k ∈ Finset.Icc (-1 : ℤ) (m:ℤ), (flat m (k+1))^2) = 1 := by
  refine ⟨?_,flat_square m hm 1 (Or.inr rfl)⟩
  have hf (k : ℤ) : (flat m (k+1)-flat m k)^2 =
      if k = 0 ∨ k = (m:ℤ) then (Real.sqrt m)⁻¹ ^ 2 else 0 := by
    unfold flat
    split_ifs <;> first | omega | ring
  simp_rw [hf, Finset.sum_ite,Finset.sum_const_zero,add_zero]
  have he : (Finset.Icc (-1 : ℤ) (m:ℤ)).filter (fun k => k = 0 ∨ k = (m:ℤ)) =
      {0,(m:ℤ)} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [he,Finset.sum_const,Finset.card_insert_of_notMem (by simp; omega),Finset.card_singleton,nsmul_eq_mul,inv_pow,
    Real.sq_sqrt (by positivity),div_eq_mul_inv]
  norm_num

private lemma squared_loss {A H : Type} [Group H] [MulAction H A]
    (f : A → ℝ) (hf : HasFiniteSupport f) (hu : (∑ᶠ x, f x^2) = 1)
    (g : H) (ε : ℝ) (hε : 0 < ε)
    (he : energy (MulAction.toPerm g) f ≤ ε^2/4) :
    loss g (Finsupp.ofSupportFinite (fun x => f x^2) (sq_finite hf)) ≤ ε := by
  classical
  let e : Equiv.Perm A := MulAction.toPerm g
  let p : A →₀ ℝ := Finsupp.ofSupportFinite (fun x => f x^2) (sq_finite hf)
  let T : Finset A := hf.toFinset ∪ hf.toFinset.image e.symm
  have hT (x : A) (hx : x ∉ T) : f x = 0 ∧ f (e x) = 0 := by
    constructor
    · by_contra hn
      exact hx (Finset.mem_union_left _ (hf.mem_toFinset.mpr hn))
    · by_contra hn
      exact hx (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨e x,hf.mem_toFinset.mpr hn,e.symm_apply_apply x⟩))
  have hS : (move g⁻¹ p - p).support ⊆ T := by
    intro x hx
    by_contra hn
    have e' := hT x hn
    exact (Finsupp.mem_support_iff.mp hx) (by
      simp only [Finsupp.sub_apply,move_apply,inv_inv,p,Finsupp.ofSupportFinite_coe]
      change f (e x)^2 - f x^2 = 0
      simp [e'])
  have hnorm : ∑ x ∈ T, (f (e x)+f x)^2 ≤ 4 := by
    have h₁ : (∑ x ∈ T, f x^2) = 1 := by
      rw [← finsum_eq_sum_of_support_subset (fun x => f x^2) (s := T)]
      · exact hu
      · intro x hx; by_contra h; exact hx (by simp [(hT x h).1])
    have h₂ : (∑ x ∈ T, f (e x)^2) = 1 := by
      rw [← finsum_eq_sum_of_support_subset (fun x => f (e x)^2) (s := T)]
      · exact (finsum_comp_equiv e (f := fun x => f x^2)).trans hu
      · intro x hx; by_contra h; exact hx (by simp [(hT x h).2])
    calc
      _ ≤ ∑ x ∈ T, (2*(f (e x)^2+f x^2)) :=
        Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg (f (e x)-f x)]
      _ = _ := by rw [← Finset.mul_sum,Finset.sum_add_distrib,h₁,h₂]; norm_num
  have hD : (∑ x ∈ T, (f (e x)-f x)^2) ≤ ε^2/4 := by
    rw [← finsum_eq_sum_of_support_subset _ (s := T)]
    · exact he
    · intro x hx; by_contra h; exact hx (by simp [(hT x h).1,(hT x h).2])
  have hC := Finset.sum_mul_sq_le_sq_mul_sq T
    (fun x => |f (e x)-f x|) (fun x => |f (e x)+f x|)
  simp only [sq_abs] at hC
  have eL : loss g p = ∑ x ∈ T, |f (e x)-f x| * |f (e x)+f x| := by
    rw [← loss_inv g p,loss,size_finset _ hS]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finsupp.sub_apply, move_apply, inv_inv,p,Finsupp.ofSupportFinite_coe,← abs_mul]
    congr 1
    change f (e x)^2 - f x^2 = _
    ring
  have hD₀ : 0 ≤ ∑ x ∈ T, (f (e x)-f x)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [eL]
  nlinarith [mul_le_mul hD hnorm (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity : 0 ≤ ε^2/4)]

private lemma almost_config : Reiter G FinConfig := by
  have htop : Subgroup.closure ({shiftG, directedG} : Set G) = ⊤ := by
    apply (Subgroup.map_injective witness.subtype_injective)
    rw [MonoidHom.map_closure]
    have he : witness.subtype '' ({shiftG, directedG} : Set G) = {shift,directed} := by
      rw [Set.image_insert_eq,Set.image_singleton]
      rfl
    rw [he]
    exact witness.range_subtype.symm.trans (MonoidHom.range_eq_map _)
  apply reiter_of_generators htop
  intro ε hε
  let C := Real.pi^2/2
  have hc : 0 ≤ C := by dsimp [C]; positivity
  let δ := ε^2/(32*(1+C))
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨f,hf,hft,hfa⟩ := small_ray_cut δ hd
  have hfo : f origin = 1 := hf.2.2 _ (by simp)
  obtain ⟨m,hm⟩ := exists_nat_gt (64/ε^2)
  have hm₀ : 0 < m := by exact_mod_cast (lt_trans (by positivity : 0 < 64/ε^2) hm)
  let K := Finset.Icc (-1 : ℤ) (m:ℤ)
  let r (x : Ray) := spin m (f x)
  have hrK (x : Ray) (k : ℤ) (hk : k ∉ K) : r x k = 0 := spin_cutoff m _ k hk
  have hn (x : Ray) (k : ℤ) : 0 ≤ r x k := spin_nonneg m (hf.2.1 x) k
  have hrU (x : Ray) : ∑ k ∈ K, (r x k)^2 = 1 := spin_sq m hm₀ _
  have hbase (x : Ray) (hx : x ∉ hf.1.toFinset) : r x = delta :=
    have h : f x = 0 := notMem_support.mp (fun h' => hx (hf.1.mem_toFinset.mpr h'))
    by simp only [r,h,spin_zero]
  have hAmp := amp_finite hbase (fun x _ k hk => hrK x k hk)
  have hNorm : (∑ᶠ v, amplitude r v ^ 2) = 1 := by
    simp_rw [pow_two]
    rw [amp_inner hbase hbase (fun x _ k hk => hrK x k hk)]
    simp [← pow_two,hrU]
  let p := Finsupp.ofSupportFinite (fun v => amplitude r v ^ 2) (sq_finite hAmp)
  have hp : mass p = 1 := (mass_ofSupport _ (sq_finite hAmp)).trans hNorm
  refine ⟨p,fun v => sq_nonneg _,hp,fun g hg => ?_⟩
  let e : Equiv.Perm Ray := MulAction.toPerm g
  let b (x : Ray) := germ (toGood g) x
  have hg' : g = shiftG ∨ g = directedG := by simpa using hg
  have hG : energy e f < δ := by rcases hg' with rfl|rfl <;> assumption
  have hb₀ (x : Ray) (hx : x ≠ origin) : b x = 0 := by
    rcases hg' with rfl|rfl
    · exact germ_shift x
    · simp [b,show toGood directedG = directedA from rfl,germ_directed,hx]
  have hb₁ : b origin = 0 ∨ (b origin = 1 ∧ e origin = origin) := by
    rcases hg' with rfl|rfl
    · exact Or.inl (germ_shift _)
    · exact Or.inr ⟨by simp [b,show toGood directedG = directedA from rfl,germ_directed],directed_origin⟩
  have hb (x : Ray) : b x = 0 ∨ (x = origin ∧ b x = 1 ∧ e x = origin) := by
    by_cases hx : x = origin
    · subst x
      exact hb₁.imp id (fun h => ⟨rfl,h⟩)
    · exact Or.inl (hb₀ _ hx)
  let S := insert origin (hf.1.toFinset ∪ hf.1.toFinset.image e.symm)
  let l (x : Ray) (k : ℤ) := spin m (f (e x)) (k+b x)
  have hl₀ (x : Ray) (hx : x ∉ S) : l x = delta := by
    have ho : x ≠ origin := fun h => hx (h ▸ Finset.mem_insert_self _ _)
    have he : e x ∉ hf.1.toFinset := fun h => hx (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e x,h,e.symm_apply_apply x⟩)))
    funext k
    simpa [l,hb₀ x ho] using congrFun (hbase _ he) k
  have hr₀ (x : Ray) (hx : x ∉ S) : r x = delta :=
    hbase x (fun h => hx (Finset.mem_insert_of_mem (Finset.mem_union_left _ h)))
  have hlK (x : Ray) (_ : x ∈ S) (k : ℤ) (hk : k ∉ K) : l x k = 0 := by
    rcases hb x with he|⟨ho,he,he'⟩
    · simpa [l,he] using spin_cutoff m (f (e x)) k hk
    · have ht : ¬(1 ≤ k+1 ∧ k+1 ≤ (m:ℤ)) := by
        intro h
        exact hk (Finset.mem_Icc.mpr (by omega))
      simp only [l,he,he',hfo,spin_one,flat,if_neg ht]
  have hlU (x : Ray) (_ : x ∈ S) : ∑ k ∈ K, (l x k)^2 = 1 := by
    rcases hb x with he|⟨ho,he,he'⟩
    · simpa [l,he] using spin_sq m hm₀ (f (e x))
    · simpa [l,he,he',hfo,spin_one] using (spin_shift m hm₀).2
  have hdiffer (x : Ray) : (∑ k ∈ K, (l x k-r x k)^2) ≤
      C*(f (e x)-f x)^2 + (if x = origin then 2/(m:ℝ) else 0) := by
    rcases hb x with he|⟨ho,he,he'⟩
    · have hh := spin_change m hm₀ (f (e x)) (f x)
      have h0 : 0 ≤ (if x = origin then 2/(m:ℝ) else 0) := by split_ifs <;> positivity
      exact (by simpa [l,r,he,C] using hh : _ ≤ C*(f (e x)-f x)^2).trans
        (le_add_of_nonneg_right h0)
    · subst x
      have hh := (spin_shift m hm₀).1
      simpa [l,r,he,he',hfo,spin_one] using hh
  have hD := amp_distance hl₀ hr₀ hlK (fun x _ k hk => hrK x k hk)
    (fun x _ k => spin_nonneg _ (hf.2.1 (e x)) _) (fun x _ k => hn x k)
    hlU (fun x _ => hrU x)
  have heq (v : FinConfig) : amplitude r (g • v) = amplitude l v := by
    symm
    calc
      _ = ∏ᶠ x, r (e x) ((g • v).val (e x)) := by
        apply finprod_congr
        intro x
        have he : ((g • v).val (e x)) = v.val x + b x := by
          change v.val ((toGood g)⁻¹ • ((toGood g) • x)) +
            germ (toGood g) ((toGood g)⁻¹ • ((toGood g) • x)) = _
          simp [b]
        rw [he]
      _ = _ := finprod_comp_equiv e (f := fun x => r x ((g • v).val x))
  have htotal : energy (MulAction.toPerm g) (amplitude r) ≤ C * energy e f + 2/(m:ℝ) := by
    unfold energy at ⊢
    simp_rw [show ∀ v : FinConfig, (MulAction.toPerm g) v = g • v from fun _ => rfl, heq]
    refine hD.trans ?_
    have he : (∑ x : S, ∑ k ∈ K, (l x k-r x k)^2) =
        ∑ x ∈ S, ∑ k ∈ K, (l x k-r x k)^2 :=
      Finset.sum_coe_sort (s := S) (f := fun x => ∑ k ∈ K, (l x k-r x k)^2)
    rw [he]
    refine (Finset.sum_le_sum (fun x _ => hdiffer x)).trans_eq ?_
    have hsup : support (fun x => (f (e x)-f x)^2) ⊆ S := by
      intro x hx
      by_contra h
      have h1 : f x = 0 := notMem_support.mp (fun he => h (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (hf.1.mem_toFinset.mpr he))))
      have h2 : f (e x) = 0 := notMem_support.mp (fun he => h (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨e x,hf.1.mem_toFinset.mpr he,e.symm_apply_apply x⟩))))
      exact hx (by simp [h1,h2])
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← finsum_eq_sum_of_support_subset _ hsup]
    simp [S]
  apply squared_loss _ hAmp hNorm g ε hε
  have h1 : C*δ ≤ ε^2/32 := by
    have h0 : 0 < 32*(1+C) := by positivity
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ h0]
    nlinarith [sq_nonneg ε]
  have h2 : 2/(m:ℝ) ≤ ε^2/32 := by
    have h := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hm
    exact (div_le_iff₀ (by positivity : 0 < (m:ℝ))).mpr (by nlinarith)
  nlinarith [htotal,(mul_le_mul_of_nonneg_left hG.le hc).trans h1,h2]

private theorem witness_amenable : IsAmenable G :=
  reiter_to_amenable (reiter_lift almost_config reiter_config_stabilizer)

private theorem witness_embeds : ∃ f : restrictedWreath G →* G, Injective f := by
  let hom : restrictedWreath G →* Tree :=
    splice.comp (wreathBlocks.comp (restrictedWreath G).subtype)
  have hr (f : restrictedWreath G) : hom f ∈ witness := by
    let v : G ≀ᵣ Z := f
    have h : v = (⟨v.left, 1⟩ : G ≀ᵣ Z) * RegularWreathProduct.inl v.right := by
      ext <;> simp
    change splice (wreathBlocks v) ∈ witness
    rw [h, map_mul, map_mul]
    apply witness.mul_mem (base_mem _ f.property)
    have he : wreathBlocks (RegularWreathProduct.inl v.right : G ≀ᵣ Z) =
        split (raisedShift v.right) := by
      rw [split_raisedShift]
      apply RegularWreathProduct.ext
      · funext i
        exact (block _).map_one
      · rfl
    rw [he]
    change split.symm (split (raisedShift v.right)) ∈ witness
    rw [split.symm_apply_apply]
    exact witness.zpow_mem shift_mem _
  exact ⟨hom.codRestrict witness hr, fun _ _ he =>
    Subtype.ext (wreathBlocks_injective (splice_injective (congrArg Subtype.val he)))⟩

end
end OMA.WreathEmbedding

theorem OMA.solution : type_of% @OMA.S_mo_212907.main := by
  exact ⟨_, inferInstance, OMA.WreathEmbedding.witness_fg,
    OMA.WreathEmbedding.witness_amenable, OMA.WreathEmbedding.witness_embeds⟩

import OMAReductions.R_oeis_a006946_R2

/-!
The sharp odd-order upper inequality of Lichiardopol, Proposition 4.3(b),
is proved here in the project model. Every nonconstant rotation orbit has
odd length, so selection along its cycle costs half a vertex relative to
one half of its length. If both constant words are selected, the orbits
of the words `0^(n-2j)(10)^j` force an additional missing vertex. Burnside's
lemma identifies the resulting rotation-orbit count with `binaryNecklaces`.

The XOR lift and finite witnesses give the lower inequality through order
19. The remaining prime and composite orders are separate hypotheses.
-/

/-! Parity and the single missing edge in a saturated odd rotation cycle. -/

namespace OddCycleParityScout

private def equalEdges (g : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun i => g i = g (i + 1)

private theorem card_equalEdges_succ (g : ℕ → Bool) (n : ℕ) :
    (equalEdges g (n + 1)).card = (equalEdges g n).card + (if g n = g (n + 1) then 1 else 0) := by
  unfold equalEdges
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases eq : g n = g (n + 1)
  · simp [eq]
  · simp [eq]

private theorem equal_edge_parity (g : ℕ → Bool) (n : ℕ) :
    ((g n).toNat + n + (equalEdges g n).card) % 2 = (g 0).toNat % 2 := by
  induction n with
  | zero => simp [equalEdges]
  | succ n previous =>
    rw [card_equalEdges_succ]
    cases first : g n <;> cases second : g (n + 1) <;> simp_all [Bool.toNat] <;> omega

/-- With equal endpoints and even length, a path with at most one nonalternating
edge has none. -/
theorem alternates_on_even_path (g : ℕ → Bool) (n : ℕ) (even_length : Even n)
    (ends : g n = g 0)
    (one_gap : ∀ i < n, ∀ j < n, g i = g (i + 1) → g j = g (j + 1) → i = j) :
    ∀ i < n, g (i + 1) = !g i := by
  have few : (equalEdges g n).card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
    have mi := Finset.mem_filter.mp hi
    have mj := Finset.mem_filter.mp hj
    exact one_gap i (Finset.mem_range.mp mi.1) j (Finset.mem_range.mp mj.1) mi.2 mj.2
  have parity := equal_edge_parity g n
  rw [ends] at parity
  obtain ⟨k, hk⟩ := even_length
  have empty : (equalEdges g n).card = 0 := by omega
  intro i hi
  have different : g i ≠ g (i + 1) := fun eq =>
    (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, eq⟩⟩).ne' empty
  cases a : g i <;> cases b : g (i + 1) <;> simp_all

/-- If independent selected vertices cover all but one edge of a cycle, the
predecessor and successor of any remaining edge are both omitted, at a unique position. -/
theorem at_most_one_equal_edge {V : Type*} [Fintype V] [DecidableEq V] (next : Equiv.Perm V)
    (g : V → Bool) (independent : ∀ x, g x = true → g (next x) = false)
    (saturated : 2 * (Finset.univ.filter fun x => g x = true).card + 1 = Fintype.card V) :
    ∀ x y, g x = g (next x) → g y = g (next y) → x = y := by
  let chosen := Finset.univ.filter fun x => g x = true
  let predecessor := chosen.map next.symm.toEmbedding
  let remaining : Finset V := Finset.univ \ (chosen ∪ predecessor)
  have in_chosen (x : V) : x ∈ chosen ↔ g x = true := by simp [chosen]
  have in_predecessor (x : V) : x ∈ predecessor ↔ g (next x) = true := by
    constructor
    · intro h
      obtain ⟨y, hy, eq⟩ := Finset.mem_map.mp h
      have forward : next x = y := by simpa using (congrArg next eq).symm
      rw [forward]
      exact (in_chosen y).mp hy
    · intro hx
      exact Finset.mem_map.mpr ⟨next x, (in_chosen _).mpr hx, next.symm_apply_apply _⟩
  have apart : Disjoint chosen predecessor := Finset.disjoint_left.mpr fun x hx hy =>
    Bool.false_ne_true ((independent x ((in_chosen x).mp hx)).symm.trans ((in_predecessor x).mp hy))
  have remaining_card : remaining.card = 1 := by
    change 2 * chosen.card + 1 = Fintype.card V at saturated
    dsimp only [remaining]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_union_of_disjoint apart, Finset.card_map]
    omega
  have gap (x : V) (eq : g x = g (next x)) : x ∈ remaining := by
    have omitted : g x ≠ true := fun selected => Bool.false_ne_true
      ((selected.symm.trans (eq.trans (independent x selected))).symm)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun member =>
      (Finset.mem_union.mp member).elim (fun hc => omitted ((in_chosen x).mp hc))
        (fun hp => omitted (eq.trans ((in_predecessor x).mp hp)))⟩
  exact fun x y hx hy =>
    Finset.card_le_one.mp (by omega : remaining.card ≤ 1) x (gap x hx) y (gap y hy)

/-- A rotation-invariant block can contain at most half its vertices from an independent set. -/
theorem card_inter_le_half {V : Type*} [DecidableEq V] (next : Equiv.Perm V)
    (vertices selected : Finset V) (invariant : ∀ x ∈ vertices, next x ∈ vertices)
    (independent : ∀ x ∈ selected ∩ vertices, next x ∉ selected) :
    (selected ∩ vertices).card ≤ vertices.card / 2 := by
  let inside := selected ∩ vertices
  let moved := inside.map next.toEmbedding
  have disjoint : Disjoint inside moved := by
    refine Finset.disjoint_left.mpr ?_
    intro x in_inside in_moved
    obtain ⟨y, hy, eq⟩ := Finset.mem_map.mp in_moved
    have h : next y = x := eq
    exact independent y hy (h.symm ▸ (Finset.mem_inter.mp in_inside).1)
  have subset : inside ∪ moved ⊆ vertices := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_inter.mp h).2
    · obtain ⟨y, hy, eq⟩ := Finset.mem_map.mp h
      have h : next y = x := eq
      exact h ▸ invariant y (Finset.mem_inter.mp hy).2
  have bound := Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint disjoint, Finset.card_map] at bound
  change inside.card ≤ vertices.card / 2
  omega

/-- Sum the independent-set bound over a disjoint partition into invariant blocks. -/
theorem card_le_sum_half {I V : Type*} [DecidableEq V] (next : Equiv.Perm V)
    (labels : Finset I) (blocks : I → Finset V) (selected : Finset V)
    (covered : selected ⊆ labels.biUnion blocks)
    (separate : (↑labels : Set I).PairwiseDisjoint blocks)
    (invariant : ∀ i ∈ labels, ∀ x ∈ blocks i, next x ∈ blocks i)
    (independent : ∀ i ∈ labels, ∀ x ∈ selected ∩ blocks i, next x ∉ selected) :
    selected.card ≤ ∑ i ∈ labels, (blocks i).card / 2 := by
  have partition : selected = labels.biUnion (fun i => selected ∩ blocks i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, hx'⟩ := Finset.mem_biUnion.mp (covered hx)
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_inter.mpr ⟨hx, hx'⟩⟩
    · rintro hx
      obtain ⟨i, _, hx'⟩ := Finset.mem_biUnion.mp hx
      exact (Finset.mem_inter.mp hx').1
  have separate' : (↑labels : Set I).PairwiseDisjoint (fun i => selected ∩ blocks i) := by
    intro i hi j hj no
    exact (separate hi hj no).mono Finset.inter_subset_right Finset.inter_subset_right
  calc
    selected.card = (labels.biUnion fun i => selected ∩ blocks i).card := congrArg Finset.card partition
    _ = ∑ i ∈ labels, (selected ∩ blocks i).card := Finset.card_biUnion separate'
    _ ≤ ∑ i ∈ labels, (blocks i).card / 2 := Finset.sum_le_sum fun i hi =>
      card_inter_le_half next (blocks i) selected (invariant i hi) (independent i hi)

end OddCycleParityScout

namespace DeBruijnNecklaceBurnside

private abbrev Words (n : ℕ) := ZMod n → Bool

private instance wordAction (n : ℕ) : AddAction (ZMod n) (Words n) where
  vadd g w x := w (x + g)
  zero_vadd w := by
    funext x
    change w (x + 0) = w x
    rw [add_zero]
  add_vadd g h w := by
    funext x
    change w (x + (g + h)) = w ((x + g) + h)
    rw [add_assoc]

lemma shift_apply {n : ℕ} (g : ZMod n) (w : Words n) (x : ZMod n) :
    (g +ᵥ w) x = w (x + g) := rfl

private noncomputable def fixedEquiv (n : ℕ) (g : ZMod n) :
    AddAction.fixedBy (Words n) g ≃ ((ZMod n ⧸ AddSubgroup.zmultiples g) → Bool) where
  toFun w := Quotient.lift (fun x => w.val x) (by
    intro x y hxy
    have hq : (QuotientAddGroup.mk x : ZMod n ⧸ AddSubgroup.zmultiples g) =
        QuotientAddGroup.mk y := Quotient.sound hxy
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq_iff_sub_mem.mp hq)
    have hw := AddAction.mem_fixedBy_zsmul w.property j
    have hv := congrFun (AddAction.mem_fixedBy.mp hw) y
    rw [shift_apply, hj, add_sub_cancel] at hv
    exact hv)
  invFun f := ⟨fun x => f (QuotientAddGroup.mk x), by
    apply AddAction.mem_fixedBy.mpr
    funext x
    rw [shift_apply]
    apply congrArg f
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    simp⟩
  left_inv w := by apply Subtype.ext; rfl
  right_inv f := by funext q; induction q using Quotient.inductionOn; rfl

lemma quotient_card (n : ℕ) [NeZero n] (g : ZMod n) :
    Nat.card (ZMod n ⧸ AddSubgroup.zmultiples g) = n / addOrderOf g := by
  have h := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (AddSubgroup.zmultiples g)
  rw [Nat.card_zmod, Nat.card_zmultiples] at h
  have hp := addOrderOf_pos g
  have hdiv := congrArg (fun k => k / addOrderOf g) h
  rw [Nat.mul_div_cancel _ hp] at hdiv
  exact hdiv.symm

lemma fixed_card (n : ℕ) [NeZero n] (g : ZMod n) :
    Nat.card (AddAction.fixedBy (Words n) g) = 2 ^ (n / addOrderOf g) := by
  classical
  let := Fintype.ofFinite (ZMod n ⧸ AddSubgroup.zmultiples g)
  rw [Nat.card_congr (fixedEquiv n g), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool, ← Nat.card_eq_fintype_card, quotient_card]

private abbrev Necklaces (n : ℕ) := AddAction.orbitRel.Quotient (ZMod n) (Words n)

lemma sum_fixedBy (n : ℕ) [NeZero n] :
    (∑ g : ZMod n, 2 ^ (n / addOrderOf g)) =
      ∑ d ∈ n.divisors, Nat.totient d * 2 ^ (n / d) := by
  classical
  have hdvd (g : ZMod n) : addOrderOf g ∣ n := by
    simpa using addOrderOf_dvd_natCard g
  calc
    _ = ∑ d ∈ n.divisors, ∑ g ∈ Finset.univ.filter (fun g : ZMod n => addOrderOf g = d),
          2 ^ (n / addOrderOf g) := by
      symm
      exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (g := addOrderOf)
        (fun g _ => Nat.mem_divisors.mpr ⟨hdvd g, NeZero.ne n⟩) _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      rw [Finset.sum_const_nat (m := 2 ^ (n / d)) (fun g hg => by rw [(Finset.mem_filter.mp hg).2])]
      congr 1
      exact IsAddCyclic.card_addOrderOf_eq_totient (α := ZMod n)
        (by simpa using (Nat.mem_divisors.mp hd).1)

theorem card_necklaces (n : ℕ) [NeZero n] :
    Nat.card (Necklaces n) = OMA.S_oeis_a006946.binaryNecklaces n := by
  classical
  let this (g : ZMod n) := Fintype.ofFinite (AddAction.fixedBy (Words n) g)
  let this : Fintype (Necklaces n) := Fintype.ofFinite _
  have h := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (ZMod n) (Words n)
  simp only [← Nat.card_eq_fintype_card, fixed_card, Nat.card_zmod] at h
  rw [sum_fixedBy] at h
  unfold OMA.S_oeis_a006946.binaryNecklaces
  rw [h, Nat.mul_div_cancel _ (NeZero.pos n)]

end DeBruijnNecklaceBurnside

namespace DeBruijnOddRuns

private def advance {n : ℕ} (k : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

@[simp] theorem advance_val {n : ℕ} (k : ℕ) (i : Fin n) :
    (advance k i).val = (i.val + k) % n := rfl

@[simp] theorem advance_zero {n : ℕ} (i : Fin n) : advance 0 i = i :=
  Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])

theorem advance_add {n : ℕ} (a b : ℕ) (i : Fin n) :
    advance (a + b) i = advance b (advance a i) := by
  apply Fin.ext
  simp [Nat.add_assoc]

theorem advance_comm {n : ℕ} (a b : ℕ) (i : Fin n) :
    advance a (advance b i) = advance b (advance a i) := by
  rw [← advance_add, ← advance_add, Nat.add_comm]

private theorem finRotate_eq_advance {n : ℕ} (i : Fin n) :
    finRotate n i = advance 1 i := by
  have := i.neZero
  apply Fin.ext
  rw [finRotate_apply, Fin.val_add, Fin.val_one', advance_val, Nat.add_mod_mod]

private def rotate (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun w i := w (finRotate n i)
  invFun w i := w ((finRotate n).symm i)
  left_inv w := funext fun i => congrArg w ((finRotate n).apply_symm_apply i)
  right_inv w := funext fun i => congrArg w ((finRotate n).symm_apply_apply i)

theorem rotate_pow_apply {n : ℕ} (k : ℕ) (w : Fin n → Bool) (i : Fin n) :
    ((rotate n ^ k) w) i = w (advance k i) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change ((rotate n ^ k) w) (finRotate n i) = _
    rw [ih, finRotate_eq_advance, Nat.add_comm k 1, advance_add]

theorem rotate_pow_length (n : ℕ) : rotate n ^ n = 1 := by
  ext w i
  rw [rotate_pow_apply]
  change w (advance n i) = w i
  congr 1
  exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])

/-- The word 0^(n-2j)(10)^j, in left-to-right coordinate order. -/
private def runWord (n j : ℕ) (i : Fin n) : Bool :=
  decide (n - 2 * j ≤ i.val ∧ (i.val - (n - 2 * j)) % 2 = 0)

theorem runWord_true_iff {n j : ℕ} (i : Fin n) :
    runWord n j i = true ↔ n - 2 * j ≤ i.val ∧ (i.val - (n - 2 * j)) % 2 = 0 := by
  simp [runWord]

theorem runWord_false_iff {n j : ℕ} (i : Fin n) :
    runWord n j i = false ↔ ¬(n - 2 * j ≤ i.val ∧ (i.val - (n - 2 * j)) % 2 = 0) := by
  simp [runWord]

/-- The first one is the only one whose cyclic two-step predecessor is zero. -/
theorem runWord_marker {n j : ℕ} (hj : 0 < j) (hp : 2 * j < n) (i : Fin n) :
    (runWord n j i = true ∧ runWord n j (advance (n - 2) i) = false) ↔
      i.val = n - 2 * j := by
  rw [runWord_true_iff, runWord_false_iff, advance_val]
  have hi := i.isLt
  constructor
  · rintro ⟨⟨h, parity⟩, omitted⟩
    by_contra! neq
    have gap : n - 2 * j + 2 ≤ i.val := by omega
    have hsum : i.val + (n - 2) = (i.val - 2) + n := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 2 < n)] at omitted
    exact omitted ⟨by omega, by omega⟩
  · intro eq
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    by_cases h : i.val < 2
    · have e : i.val + (n - 2) = n - 1 := by omega
      rw [e, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      omega
    · have e : i.val + (n - 2) = (i.val - 2) + n := by omega
      rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 2 < n)]
      omega

private theorem runWord_pow_fixed {n j k : ℕ} (hj : 0 < j) (hp : 2 * j < n) (hk : k < n)
    (h : (rotate n ^ k) (runWord n j) = runWord n j) : k = 0 := by
  let i : Fin n := ⟨n - 2 * j, by omega⟩
  obtain ⟨ha, hb⟩ := (runWord_marker hj hp i).mpr rfl
  have ha' := congrFun h i
  have hb' := congrFun h (advance (n - 2) i)
  rw [rotate_pow_apply] at ha' hb'
  rw [advance_comm k (n - 2)] at hb'
  have eq := (runWord_marker hj hp (advance k i)).mp ⟨ha'.trans ha, hb'.trans hb⟩
  have hmod : (n - 2 * j) + k ≡ (n - 2 * j) + 0 [MOD n] := by
    change (i.val + k) % n = (i.val + 0) % n
    rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
    exact eq
  have := Nat.ModEq.add_left_cancel' (n - 2 * j) hmod
  simpa [Nat.ModEq, Nat.mod_eq_of_lt hk] using this

/-- Every nontrivial 0^(n-2j)(10)^j has its full rotation orbit. -/
theorem runWord_rotations_injective {n j : ℕ} (hj : 0 < j) (hp : 2 * j < n) :
    Function.Injective (fun k : Fin n => (rotate n ^ k.val) (runWord n j)) := by
  suffices ordered : ∀ {k l : Fin n}, k.val ≤ l.val →
      (rotate n ^ k.val) (runWord n j) = (rotate n ^ l.val) (runWord n j) → k = l by
    intro k l h
    rcases le_total k.val l.val with hle | hle
    · exact ordered hle h
    · exact (ordered hle h.symm).symm
  intro k l hle h
  have he : l.val = k.val + (l.val - k.val) := by omega
  rw [he, pow_add, Equiv.Perm.mul_apply] at h
  have eq := (rotate n ^ k.val).injective h
  have := runWord_pow_fixed hj hp (by have := l.isLt; omega) eq.symm
  exact Fin.ext (by omega)

end DeBruijnOddRuns

namespace DeBruijnOddRuns

theorem advance_eq_finRotate {n : ℕ} (i : Fin n) : advance 1 i = finRotate n i := by
  have := i.neZero
  apply Fin.ext
  rw [finRotate_apply, Fin.val_add, Fin.val_one', advance_val, Nat.add_mod_mod]

theorem rotate_pow_residue (n k : ℕ) : rotate n ^ (k % n) = rotate n ^ k := by
  calc
    rotate n ^ (k % n) = rotate n ^ (k % n + n * (k / n)) := by
      rw [pow_add, pow_mul, rotate_pow_length, one_pow, mul_one]
    _ = rotate n ^ k := congrArg (rotate n ^ ·) (Nat.mod_add_div k n)

theorem rotate_next {n : ℕ} (w : Fin n → Bool) (i : Fin n) :
    (rotate n ^ (advance 1 i).val) w = rotate n ((rotate n ^ i.val) w) := by
  rw [advance_val, rotate_pow_residue, pow_succ', Equiv.Perm.mul_apply]

theorem finRotate_ne_self {n : ℕ} (hn : 1 < n) (i : Fin n) : finRotate n i ≠ i := by
  intro eq
  rw [← advance_eq_finRotate] at eq
  have he : i.val + 1 ≡ i.val + 0 [MOD n] := by
    simpa only [Nat.ModEq, Nat.add_zero, Nat.mod_eq_of_lt i.isLt, advance_val] using
      (congrArg Fin.val eq)
  have := Nat.ModEq.add_left_cancel' i.val he
  simp [Nat.ModEq, Nat.mod_eq_of_lt hn] at this

/-- Two omitted endpoints of an even wrapped path through a saturated cycle force
every other interior position, starting at zero. -/
theorem fill_even_interval {n last : ℕ} (hlast : last < n) (g : Fin n → Bool)
    (even_length : Even (last + 1))
    (start_false : g ⟨n - 1, by omega⟩ = false)
    (last_false : g ⟨last, hlast⟩ = false)
    (independent : ∀ i, g i = true → g (finRotate n i) = false)
    (saturated : 2 * (Finset.univ.filter fun x => g x = true).card + 1 = n) :
    ∀ i : Fin n, i.val < last → Even i.val → g i = true := by
  let first : Fin n := ⟨n - 1, by omega⟩
  let path (t : ℕ) := g (advance t first)
  have hstart : path 0 = false := by simpa [path, first] using start_false
  have from_first (i : Fin n) : advance (i.val + 1) first = i := by
    apply Fin.ext
    rw [advance_val, show first.val + (i.val + 1) = i.val + n by dsimp [first]; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hlast' : path (last + 1) = false := by
    change g (advance (last + 1) first) = false
    rw [from_first ⟨last, hlast⟩]
    exact last_false
  have hstep (t : ℕ) : advance (t + 1) first = finRotate n (advance t first) := by
    rw [advance_add, advance_eq_finRotate]
  have hgap := OddCycleParityScout.at_most_one_equal_edge (finRotate n) g independent
    (by simpa only [Fintype.card_fin] using saturated)
  have unique_gap : ∀ i < last + 1, ∀ j < last + 1,
      path i = path (i + 1) → path j = path (j + 1) → i = j := by
    intro i hi j hj eqi eqj
    have a := hgap (advance i first) (advance j first)
      (by simpa only [path, hstep] using eqi) (by simpa only [path, hstep] using eqj)
    have he : first.val + i ≡ first.val + j [MOD n] := by
      exact congrArg Fin.val a
    have h := Nat.ModEq.add_left_cancel' first.val he
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by omega : i < n),
      Nat.mod_eq_of_lt (by omega : j < n)] using h
  have alternates := OddCycleParityScout.alternates_on_even_path path (last + 1) even_length
    (hlast'.trans hstart.symm) unique_gap
  have values (t : ℕ) (ht : t ≤ last + 1) : path t = decide (t % 2 = 1) := by
    induction t with
    | zero => simp [hstart]
    | succ t ih =>
      rw [alternates t (by omega), ih (by omega)]
      by_cases parity : t % 2 = 1
      · have next : (t + 1) % 2 ≠ 1 := by omega
        simp [parity, next]
      · have next : (t + 1) % 2 = 1 := by omega
        simp [parity, next]
  intro i hi hEven
  have oddStep : (i.val + 1) % 2 = 1 := by
    obtain ⟨k, hk⟩ := hEven
    omega
  have checked := values (i.val + 1) (by omega)
  change g (advance (i.val + 1) first) = decide ((i.val + 1) % 2 = 1) at checked
  simpa only [from_first, oddStep, decide_true] using checked

end DeBruijnOddRuns

namespace DeBruijnOddChain

open OMA.S_oeis_a006946 DeBruijnOddRuns

private theorem prev_index {n i : ℕ} (hi : i < n) :
    (i + (n - 1)) % n = if i = 0 then n - 1 else i - 1 := by
  by_cases h : i = 0
  · simp [h, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
  · rw [if_neg h, show i + (n - 1) = (i - 1) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i - 1 < n)]

private theorem add_mod_ne_start {n p i : ℕ} (hp : p < n) (hi : 0 < i) (hin : i < n) :
    (i + p) % n ≠ p := by
  intro h
  have eq : p + i ≡ p + 0 [MOD n] := by
    simpa [Nat.ModEq, Nat.add_comm p i, Nat.mod_eq_of_lt hp] using h
  have := Nat.ModEq.add_left_cancel' p eq
  simp [Nat.ModEq, Nat.mod_eq_of_lt hin, hi.ne'] at this

private theorem initial_edges {n : ℕ} (hn : 2 < n) :
    deBruijnAdj (fun _ => false) ((rotate n ^ (n - 1)) (runWord n 1)) ∧
      deBruijnAdj ((rotate n ^ (n - 2)) (runWord n 1)) (fun _ => false) := by
  let a := (rotate n ^ (n - 1)) (runWord n 1)
  let b := (rotate n ^ (n - 2)) (runWord n 1)
  have zeroPrefix (i : ℕ) (hi : i + 1 < n) : a ⟨i, by omega⟩ = false := by
    change ((rotate n ^ (n - 1)) (runWord n 1)) _ = false
    rw [rotate_pow_apply, runWord_false_iff, advance_val]
    rw [prev_index (show i < n by omega)]
    split <;> omega
  have last : a ⟨n - 1, by omega⟩ = true := by
    change ((rotate n ^ (n - 1)) (runWord n 1)) _ = true
    rw [rotate_pow_apply, runWord_true_iff, advance_val, prev_index (by omega)]
    simp only [if_neg (by omega : n - 1 ≠ 0)]
    omega
  have first : b ⟨0, by omega⟩ = true := by
    change ((rotate n ^ (n - 2)) (runWord n 1)) _ = true
    rw [rotate_pow_apply, runWord_true_iff, advance_val]
    simp [Nat.mod_eq_of_lt (show n - 2 < n by omega)]
  have overlap (i : ℕ) (hi : i + 1 < n) :
      b ⟨i + 1, hi⟩ = a ⟨i, by omega⟩ := by
    change ((rotate n ^ (n - 2)) (runWord n 1)) _ = ((rotate n ^ (n - 1)) (runWord n 1)) _
    rw [rotate_pow_apply, rotate_pow_apply]
    apply congrArg (runWord n 1)
    apply Fin.ext
    simp only [advance_val]
    rw [show i + 1 + (n - 2) = i + (n - 1) by omega]
  refine ⟨⟨?_, Or.inl (fun i hi => (zeroPrefix i hi).symm)⟩,
    ⟨?_, Or.inl (fun i hi => (overlap i hi).trans (zeroPrefix i hi))⟩⟩
  · intro e
    exact Bool.false_ne_true ((congrFun e ⟨n - 1, by omega⟩).trans last)
  · intro e
    exact Bool.false_ne_true ((congrFun e ⟨0, by omega⟩).symm.trans first)

private theorem step_edges {n j : ℕ} (hj : 0 < j) (hp : 2 * (j + 1) < n) :
    deBruijnAdj (runWord n j) ((rotate n ^ (n - 1)) (runWord n (j + 1))) ∧
      deBruijnAdj ((rotate n ^ (n - 2 * j - 2)) (runWord n (j + 1)))
        ((rotate n ^ (n - 2 * j - 1)) (runWord n j)) := by
  let p := n - 2 * j
  have p_lt : p < n := by dsimp [p]; omega
  have p_ge : 3 ≤ p := by dsimp [p]; omega
  have next_p : n - 2 * (j + 1) = p - 2 := by dsimp [p]; omega
  have old_p : n - 2 * j = p := rfl
  have first_shift : shiftsTo (runWord n j) ((rotate n ^ (n - 1)) (runWord n (j + 1))) := by
    intro i hi
    rw [rotate_pow_apply]
    apply Bool.eq_iff_iff.mpr
    rw [runWord_true_iff, runWord_true_iff, advance_val, Fin.val_mk, Fin.val_mk,
      prev_index (by omega), next_p]
    split <;> dsimp [p] at * <;> omega
  have second_shift : shiftsTo ((rotate n ^ (p - 2)) (runWord n (j + 1)))
      ((rotate n ^ (p - 1)) (runWord n j)) := by
    intro i hi
    rw [rotate_pow_apply, rotate_pow_apply]
    apply Bool.eq_iff_iff.mpr
    rw [runWord_true_iff, runWord_true_iff, advance_val, advance_val, Fin.val_mk, Fin.val_mk,
      next_p, old_p, show i + (p - 1) = (i + 1) + (p - 2) by omega]
    have ne := add_mod_ne_start (p := p - 2) (by omega) (by omega : 0 < i + 1) hi
    omega
  refine ⟨⟨?_, Or.inl first_shift⟩, ⟨?_, Or.inl second_shift⟩⟩
  · intro e
    let i : Fin n := ⟨n - 1, by omega⟩
    have a : runWord n j i = false := by
      rw [runWord_false_iff]
      dsimp [i]
      omega
    have b : ((rotate n ^ (n - 1)) (runWord n (j + 1))) i = true := by
      rw [rotate_pow_apply, runWord_true_iff, advance_val, prev_index i.isLt]
      dsimp [i]
      rw [if_neg (by omega : n - 1 ≠ 0)]
      omega
    exact Bool.false_ne_true (a.symm.trans ((congrFun e i).trans b))
  · intro e
    let i : Fin n := ⟨0, by omega⟩
    have a : ((rotate n ^ (p - 2)) (runWord n (j + 1))) i = true := by
      rw [rotate_pow_apply, runWord_true_iff, advance_val, next_p]
      dsimp [i]
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : p - 2 < n)]
      omega
    have b : ((rotate n ^ (p - 1)) (runWord n j)) i = false := by
      rw [rotate_pow_apply, runWord_false_iff, advance_val, old_p]
      dsimp [i]
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < n)]
      omega
    exact Bool.false_ne_true (b.symm.trans ((congrFun e i).symm.trans a))

/-- Saturation measured via one copy of the complete rotation orbit. -/
private def Saturated {n : ℕ} (S : Finset (Fin n → Bool)) (w : Fin n → Bool) : Prop :=
  2 * (Finset.univ.filter fun i : Fin n => (rotate n ^ i.val) w ∈ S).card + 1 = n

theorem saturated_iff_inter {n : ℕ} (S : Finset (Fin n → Bool)) (w : Fin n → Bool)
    (hinj : Function.Injective (fun i : Fin n => (rotate n ^ i.val) w)) :
    Saturated S w ↔ 2 * (S ∩ Finset.univ.image (fun i : Fin n => (rotate n ^ i.val) w)).card + 1 = n := by
  let f (i : Fin n) := (rotate n ^ i.val) w
  have eq : S ∩ Finset.univ.image f = (Finset.univ.filter fun i : Fin n => f i ∈ S).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hS, hIm⟩ := Finset.mem_inter.mp hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hIm
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hS⟩, rfl⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hu, hs⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_inter.mpr ⟨hs, Finset.mem_image.mpr ⟨i, hu, rfl⟩⟩
  change Saturated S w ↔ 2 * (S ∩ Finset.univ.image f).card + 1 = n
  rw [eq, Finset.card_image_of_injective _ hinj]
  rfl

theorem shifts_rotate {n : ℕ} (w : Fin n → Bool) : shiftsTo w (rotate n w) := by
  intro i hi
  change w ⟨i + 1, hi⟩ = w (finRotate n ⟨i, by omega⟩)
  rw [← advance_eq_finRotate]
  apply congrArg w
  apply Fin.ext
  simp [Nat.mod_eq_of_lt hi]

private theorem independent_cycle {n : ℕ} (hn : 1 < n) {S : Finset (Fin n → Bool)}
    (hS : isIndependent S) (w : Fin n → Bool)
    (hinj : Function.Injective (fun i : Fin n => (rotate n ^ i.val) w))
    (i : Fin n) (hi : (rotate n ^ i.val) w ∈ S) :
    (rotate n ^ (finRotate n i).val) w ∉ S := by
  intro hv
  apply hS _ hi _ hv
  refine ⟨fun he => finRotate_ne_self hn i (hinj he).symm, Or.inl ?_⟩
  rw [← advance_eq_finRotate]
  rw [rotate_next]
  exact shifts_rotate _

private theorem parity_offset {n j : ℕ} (hn : Odd n) (hj : 2 * j < n) :
    Even (n - 2 * j + 1) := by
  obtain ⟨m, hm⟩ := hn
  exact ⟨m - j + 1, by omega⟩

/-- Under saturation of the indicated run-family, the all-zero vertex forces
the even rotations in the initial zero run of each family member. -/
theorem force_initial_even_rotations {n : ℕ} (hn : Odd n) (hn3 : 2 < n)
    {S : Finset (Fin n → Bool)} (hS : isIndependent S) (hz : (fun _ => false) ∈ S)
    (sat : ∀ j : ℕ, 0 < j → 2 * j < n → Saturated S (runWord n j)) :
    ∀ (j : ℕ), 0 < j → 2 * j < n →
      ∀ i : Fin n, i.val < n - 2 * j → Even i.val → (rotate n ^ i.val) (runWord n j) ∈ S := by
  intro j
  induction j with
  | zero => omega
  | succ j ih =>
    intro hj hjn i hi he
    let w := runWord n (j + 1)
    let last := n - 2 * (j + 1)
    let g (k : Fin n) : Bool := decide ((rotate n ^ k.val) w ∈ S)
    have hlast : last < n := by dsimp [last]; omega
    have independent (k : Fin n) (hk : g k = true) : g (finRotate n k) = false := by
      apply decide_eq_false_iff_not.mpr
      exact independent_cycle (by omega) hS w (runWord_rotations_injective hj hjn) k
        (of_decide_eq_true hk)
    have sat' : 2 * (Finset.univ.filter fun k => g k = true).card + 1 = n := by
      simpa only [g, decide_eq_true_eq, w, Saturated] using sat (j + 1) hj hjn
    have endpoints : (rotate n ^ (n - 1)) w ∉ S ∧ (rotate n ^ last) w ∉ S := by
      by_cases hj0 : j = 0
      · subst j
        obtain ⟨a, b⟩ := initial_edges hn3
        exact ⟨fun h => hS _ hz _ h a, fun h => hS _ h _ hz b⟩
      · have ha : runWord n j ∈ S := by
          let z : Fin n := ⟨0, by omega⟩
          simpa [z] using ih (by omega) (by omega) z (by dsimp [z]; omega)
            (show Even 0 by decide)
        let old : Fin n := ⟨n - 2 * j - 1, by omega⟩
        have evenOld : Even old.val := by
          obtain ⟨m, hm⟩ := hn
          refine ⟨m - j, ?_⟩
          dsimp [old]
          omega
        have hb := ih (by omega) (by omega) old (by dsimp [old]; omega) evenOld
        obtain ⟨a, b⟩ := step_edges (by omega : 0 < j) hjn
        have heq : last = n - 2 * j - 2 := by dsimp [last]; omega
        exact ⟨fun h => hS _ ha _ h a, fun h => hS _ (heq ▸ h) _ hb b⟩
    exact of_decide_eq_true (fill_even_interval hlast g (parity_offset hn hjn)
      (decide_eq_false_iff_not.mpr endpoints.1) (decide_eq_false_iff_not.mpr endpoints.2)
      independent sat' i hi he)

/-- The bitwise complement is an involutive permutation of the words. -/
private def complement (n : ℕ) : Equiv.Perm (Fin n → Bool) where
  toFun w i := !(w i)
  invFun w i := !(w i)
  left_inv _ := funext fun _ => Bool.not_not _
  right_inv _ := funext fun _ => Bool.not_not _

@[simp] theorem complement_apply {n : ℕ} (w : Fin n → Bool) (i : Fin n) :
    complement n w i = !(w i) := rfl

private theorem complement_involution {n : ℕ} (w : Fin n → Bool) :
    complement n (complement n w) = w := funext fun _ => Bool.not_not _

private def complemented {n : ℕ} (S : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  S.map (complement n).toEmbedding

private theorem mem_complemented {n : ℕ} (S : Finset (Fin n → Bool)) (w : Fin n → Bool) :
    w ∈ complemented S ↔ complement n w ∈ S := by
  constructor
  · intro hw
    obtain ⟨v, hv, h⟩ := Finset.mem_map.mp hw
    change complement n v = w at h
    rw [← h, complement_involution]
    exact hv
  · intro hw
    exact Finset.mem_map.mpr ⟨complement n w, hw, complement_involution w⟩

private theorem independent_complemented {n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : isIndependent S) : isIndependent (complemented S) := by
  intro u hu v hv hadj
  apply hS _ ((mem_complemented S u).mp hu) _ ((mem_complemented S v).mp hv)
  exact ⟨fun he => hadj.1 ((complement n).injective he),
    hadj.2.imp (fun h i hi => congrArg (!·) (h i hi)) (fun h i hi => congrArg (!·) (h i hi))⟩

private theorem complement_rotate {n : ℕ} (w : Fin n → Bool) (k : ℕ) :
    complement n ((rotate n ^ k) w) = (rotate n ^ k) (complement n w) := by
  funext i
  simp only [rotate_pow_apply, complement_apply]

private theorem saturated_complemented {n : ℕ} (S : Finset (Fin n → Bool)) (w : Fin n → Bool) :
    Saturated (complemented S) w ↔ Saturated S (complement n w) := by
  simp only [Saturated, mem_complemented, complement_rotate]

private theorem alternating_word_adj {n m : ℕ} (hn : n = 2 * m + 1) :
    deBruijnAdj (runWord n m) (complement n (runWord n m)) := by
  have shape (i : Fin n) : runWord n m i = decide (i.val % 2 = 1) := by
    apply Bool.eq_iff_iff.mpr
    rw [runWord_true_iff, decide_eq_true_eq, show n - 2 * m = 1 by omega]
    omega
  refine ⟨?_, Or.inl ?_⟩
  · intro e
    have h := congrFun e ⟨0, by omega⟩
    simp [shape] at h
  · intro i hi
    rw [complement_apply, shape, shape]
    change decide ((i + 1) % 2 = 1) = !decide (i % 2 = 1)
    by_cases h : i % 2 = 1
    · have next : (i + 1) % 2 ≠ 1 := by omega
      simp [h, next]
    · have next : (i + 1) % 2 = 1 := by omega
      simp [h, next]

/-- With both constants selected, not every full rotation orbit can be saturated. -/
theorem two_constants_force_defect {n : ℕ} (hn : Odd n) (hn3 : 2 < n)
    {S : Finset (Fin n → Bool)} (hS : isIndependent S)
    (hz : (fun _ => false) ∈ S) (ho : (fun _ => true) ∈ S)
    (sat : ∀ w : Fin n → Bool, Function.Injective (fun i : Fin n => (rotate n ^ i.val) w) →
      Saturated S w) :
    False := by
  obtain ⟨m, hm⟩ := hn
  have odd : Odd n := ⟨m, hm⟩
  have zero_compl : (fun _ => false) ∈ complemented S := by
    exact (mem_complemented S _).mpr ho
  have satRun (j : ℕ) (hj : 0 < j) (hjn : 2 * j < n) : Saturated S (runWord n j) :=
    sat _ (runWord_rotations_injective hj hjn)
  have satCompl (j : ℕ) (hj : 0 < j) (hjn : 2 * j < n) :
      Saturated (complemented S) (runWord n j) := by
    apply (saturated_complemented S _).mpr
    apply sat
    intro i k eq
    apply runWord_rotations_injective hj hjn
    apply (complement n).injective
    simpa only [complement_rotate] using eq
  let z : Fin n := ⟨0, by omega⟩
  have zlt : z.val < n - 2 * m := by dsimp [z]; omega
  have evenZ : Even z.val := show Even 0 by decide
  have a : runWord n m ∈ S := by
    simpa [z] using force_initial_even_rotations odd hn3 hS hz satRun m (by omega)
      (by omega) z zlt evenZ
  have b : runWord n m ∈ complemented S := by
    simpa [z] using force_initial_even_rotations odd hn3 (independent_complemented hS) zero_compl satCompl
      m (by omega) (by omega) z zlt evenZ
  exact hS _ a _ ((mem_complemented S _).mp b) (alternating_word_adj (by omega))

end DeBruijnOddChain

namespace DeBruijnCycleUpper

open OMA.S_oeis_a006946 DeBruijnOddRuns DeBruijnOddChain Equiv.Perm
open scoped BigOperators

private abbrev Word (n : ℕ) := Fin n → Bool

private theorem fixed_iff_constants {n : ℕ} (hn : 0 < n) (w : Word n) :
    rotate n w = w ↔ w = (fun _ => false) ∨ w = (fun _ => true) := by
  constructor
  · intro fixed
    let z : Fin n := ⟨0, hn⟩
    have value (i : Fin n) : w i = w z := by
      have atzero := congrFun (pow_apply_eq_self_of_apply_eq_self fixed i.val) z
      rw [rotate_pow_apply] at atzero
      have eq : advance i.val z = i := Fin.ext (by simp [z, Nat.mod_eq_of_lt i.isLt])
      rwa [eq] at atzero
    cases h : w z
    · exact Or.inl (funext fun i => (value i).trans h)
    · exact Or.inr (funext fun i => (value i).trans h)
  · rintro (rfl | rfl) <;> rfl

private theorem factor_length_dvd {n : ℕ} {c : Equiv.Perm (Word n)}
    (hc : c ∈ (rotate n).cycleFactorsFinset) : c.support.card ∣ n := by
  obtain ⟨x, hx⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
  exact ((isCycleOn_support_of_mem_cycleFactorsFinset hc).pow_apply_eq hx).mp (by simp [rotate_pow_length])

private theorem full_orbit_factor {n : ℕ} (hn : 1 < n) (w : Word n)
    (inj : Function.Injective (fun i : Fin n => (rotate n ^ i.val) w)) :
    ∃ c ∈ (rotate n).cycleFactorsFinset,
      c.support = Finset.univ.image (fun i : Fin n => (rotate n ^ i.val) w) := by
  classical
  have moved : w ∈ (rotate n).support := by
    rw [mem_support]
    intro eq
    have h : (⟨1, hn⟩ : Fin n) = ⟨0, by omega⟩ := inj (by simpa using eq)
    exact Nat.one_ne_zero (congrArg Fin.val h)
  let c := (rotate n).cycleOf w
  have hc : c ∈ (rotate n).cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr moved
  have hw : w ∈ c.support := (eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hc w).mp rfl
  have cycle := isCycleOn_support_of_mem_cycleFactorsFinset hc
  refine ⟨c, hc, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := cycle.exists_pow_eq hw hx
    have bound := Nat.le_of_dvd (by omega : 0 < n) (factor_length_dvd hc)
    exact Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩
  · intro hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
    have h := (zpow_apply_mem_support_of_mem_cycleFactorsFinset_iff
      (g := rotate n) (c := ⟨c, hc⟩) (x := w) (m := (k.val : ℤ))).mpr hw
    simpa using h

/-- The odd necklace upper bound expressed using permutation cycle factors. -/
theorem odd_cycle_upper {n : ℕ} (hn : Odd n) (hn3 : 2 < n) :
    2 * indepNum n + ((rotate n).cycleFactorsFinset.card + 2) ≤ 2 ^ n + 2 := by
  classical
  obtain ⟨S, independent, maximal⟩ := OMA.R_oeis_a006946_R2.maximum_exists n
  let R := rotate n
  let C := R.cycleFactorsFinset
  let z : Word n := fun _ => false
  let o : Word n := fun _ => true
  have zo : z ≠ o := fun h => Bool.false_ne_true (congrFun h (⟨0, by omega⟩ : Fin n))
  let constants : Finset (Word n) := {z, o}
  have ccard : constants.card = 2 := by simp [constants, zo]
  have csupp : R.support = Finset.univ \ constants := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, constants, Finset.mem_insert,
      Finset.mem_singleton, mem_support, R, z, o]
    exact not_congr (fixed_iff_constants (by omega) w)
  have suppSize : R.support.card + 2 = 2 ^ n := by
    rw [csupp, Finset.card_sdiff_of_subset (Finset.subset_univ _), ccard, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have : 2 ≤ 2 ^ n := by
      exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have factorsSeparate : (↑C : Set (Equiv.Perm (Word n))).PairwiseDisjoint support := by
    intro a ha b hb ne
    exact (cycleFactorsFinset_pairwise_disjoint R ha hb ne).disjoint_support
  have partition : R.support = C.biUnion support := by
    ext w
    rw [mem_support_iff_mem_support_of_mem_cycleFactorsFinset, Finset.mem_biUnion]
  have partSelected : S ∩ R.support = C.biUnion (fun c => S ∩ c.support) := by
    ext w
    constructor
    · intro hw
      obtain ⟨hs, hr⟩ := Finset.mem_inter.mp hw
      obtain ⟨c, hc, hw'⟩ := Finset.mem_biUnion.mp (partition ▸ hr)
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_inter.mpr ⟨hs, hw'⟩⟩
    · intro hw
      obtain ⟨c, hc, hw'⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨hs, hC⟩ := Finset.mem_inter.mp hw'
      exact Finset.mem_inter.mpr ⟨hs, partition.symm ▸ Finset.mem_biUnion.mpr ⟨c, hc, hC⟩⟩
  have cOdd (c : Equiv.Perm (Word n)) (hc : c ∈ C) : Odd c.support.card :=
    hn.of_dvd_nat (factor_length_dvd hc)
  let upper := ∑ c ∈ C, c.support.card / 2
  have sumCard : 2 * upper + C.card = R.support.card := by
    rw [partition, Finset.card_biUnion factorsSeparate]
    change 2 * (∑ c ∈ C, c.support.card / 2) + C.card = _
    have ones : (∑ _c ∈ C, (1 : ℕ)) = C.card := by simp
    rw [Finset.mul_sum, ← ones, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    obtain ⟨m, hm⟩ := cOdd c hc
    omega
  have component (c : Equiv.Perm (Word n)) (hc : c ∈ C) :
      (S ∩ c.support).card ≤ c.support.card / 2 := by
    have cycle := isCycleOn_support_of_mem_cycleFactorsFinset hc
    apply OddCycleParityScout.card_inter_le_half R c.support S
    · intro x hx
      exact cycle.apply_mem_iff.mpr hx
    · intro x hx hy
      have hpart := Finset.mem_inter.mp hx
      have he : c x = R x := (mem_cycleFactorsFinset_iff.mp hc).2 x hpart.2
      have hne : x ≠ R x := (mem_support.mp hpart.2).symm.trans_eq he
      exact independent _ hpart.1 _ hy ⟨hne, Or.inl (DeBruijnOddChain.shifts_rotate x)⟩
  have selectedSeparate : (↑C : Set (Equiv.Perm (Word n))).PairwiseDisjoint
      (fun c => S ∩ c.support) := by
    intro a ha b hb ne
    exact (factorsSeparate ha hb ne).mono Finset.inter_subset_right Finset.inter_subset_right
  have selSum : (S ∩ R.support).card = ∑ c ∈ C, (S ∩ c.support).card := by
    rw [partSelected, Finset.card_biUnion selectedSeparate]
  have nonconstantBound : (S ∩ R.support).card ≤ upper := by
    rw [selSum]
    exact Finset.sum_le_sum component
  have constantSubset : S \ R.support ⊆ constants := by
    intro x hx
    obtain ⟨_, hnc⟩ := Finset.mem_sdiff.mp hx
    by_contra he
    exact hnc (by simp [csupp, he])
  have constantBound := Finset.card_le_card constantSubset
  rw [ccard] at constantBound
  have cardinal := Finset.card_inter_add_card_sdiff S R.support
  have bound : S.card ≤ upper + 1 := by
    by_contra! tooMany
    have satEq : (S ∩ R.support).card = upper := by omega
    have cEq : S \ R.support = constants :=
      Finset.eq_of_subset_of_card_le constantSubset (by rw [ccard]; omega)
    have zeroIn : z ∈ S := (Finset.mem_sdiff.mp (cEq.symm ▸ (by simp [constants] : z ∈ constants))).1
    have oneIn : o ∈ S := (Finset.mem_sdiff.mp (cEq.symm ▸ (by simp [constants] : o ∈ constants))).1
    apply two_constants_force_defect hn hn3 independent zeroIn oneIn
    intro w inj
    obtain ⟨c, hc, hcEq⟩ := full_orbit_factor (by omega) w inj
    have eqSums : (∑ c ∈ C, (S ∩ c.support).card) = ∑ c ∈ C, c.support.card / 2 :=
      selSum.symm.trans satEq
    have satC := (Finset.sum_eq_sum_iff_of_le component).mp eqSums c hc
    have fullSize : c.support.card = n := by
      rw [hcEq, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin]
    apply (saturated_iff_inter S w inj).mpr
    rw [← hcEq, satC, fullSize]
    obtain ⟨k, hk⟩ := hn
    omega
  change 2 * indepNum n + (C.card + 2) ≤ 2 ^ n + 2
  omega

end DeBruijnCycleUpper

namespace DeBruijnOrbitIdentification

open DeBruijnOddRuns Equiv.Perm DeBruijnNecklaceBurnside

private abbrev Word (n : ℕ) := Fin n → Bool

private def coordinates (n : ℕ) [NeZero n] : Fin n ≃+ ZMod n := by
  let : CommRing (Fin n) := Fin.instCommRing n
  exact (ZMod.finEquiv n).toAddEquiv

private def indexedWords (n : ℕ) [NeZero n] : Words n ≃ Word n where
  toFun w i := w (coordinates n i)
  invFun w i := w ((coordinates n).symm i)
  left_inv w := funext fun i => congrArg w ((coordinates n).apply_symm_apply i)
  right_inv w := funext fun i => congrArg w ((coordinates n).symm_apply_apply i)

private theorem shift_indexed {n : ℕ} [NeZero n] (g : ZMod n) (w : Words n) :
    indexedWords n (g +ᵥ w) =
      (rotate n ^ ((coordinates n).symm g).val) (indexedWords n w) := by
  funext i
  rw [rotate_pow_apply]
  let k := (coordinates n).symm g
  change w (coordinates n i + g) = w (coordinates n (advance k.val i))
  have e : advance k.val i = i + k := Fin.ext (by simp only [advance_val, Fin.val_add])
  rw [e, map_add, (coordinates n).apply_symm_apply g]

private theorem fixed_is_constant {n : ℕ} [NeZero n] (w : Word n)
    (fixed : rotate n w = w) : w = fun _ => w ⟨0, NeZero.pos n⟩ := by
  funext i
  let z : Fin n := ⟨0, NeZero.pos n⟩
  have e : advance i.val z = i := Fin.ext (by simp [z, Nat.mod_eq_of_lt i.isLt])
  have eq := congrFun (pow_apply_eq_self_of_apply_eq_self fixed i.val) z
  rwa [rotate_pow_apply, e] at eq

private abbrev Factors (n : ℕ) := {c : Equiv.Perm (Word n) // c ∈ (rotate n).cycleFactorsFinset}

private noncomputable def label {n : ℕ} [NeZero n] (w : Word n) : Bool ⊕ Factors n := by
  classical
  exact if h : w ∈ (rotate n).support then
    .inr ⟨(rotate n).cycleOf w, cycleOf_mem_cycleFactorsFinset_iff.mpr h⟩
  else .inl (w ⟨0, NeZero.pos n⟩)

private theorem label_pow {n : ℕ} [NeZero n] (w : Word n) (k : ℕ) :
    label ((rotate n ^ k) w) = label w := by
  classical
  by_cases hm : w ∈ (rotate n).support
  · have hp : (rotate n ^ k) w ∈ (rotate n).support := pow_apply_mem_support.mpr hm
    simp only [label, dif_pos hm, dif_pos hp, Sum.inr.injEq, Subtype.mk.injEq]
    exact cycleOf_self_apply_pow (rotate n) k w
  · exact congrArg label (pow_apply_eq_self_of_apply_eq_self (notMem_support.mp hm) k)

private theorem label_eq_exists_rotation {n : ℕ} [NeZero n] {w v : Word n}
    (h : label w = label v) : ∃ k : Fin n, (rotate n ^ k.val) v = w := by
  classical
  by_cases hw : w ∈ (rotate n).support <;> by_cases hv : v ∈ (rotate n).support
  · have eq : (rotate n).cycleOf w = (rotate n).cycleOf v := by
      simpa only [label, dif_pos hw, dif_pos hv, Sum.inr.injEq, Subtype.mk.injEq] using h
    let c := (rotate n).cycleOf v
    have hc : c ∈ (rotate n).cycleFactorsFinset := cycleOf_mem_cycleFactorsFinset_iff.mpr hv
    have av : v ∈ c.support := (eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hc v).mp rfl
    have aw : w ∈ c.support := (eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hc w).mp eq.symm
    have cyc := isCycleOn_support_of_mem_cycleFactorsFinset hc
    have dvd : c.support.card ∣ n := (cyc.pow_apply_eq av).mp (by simp [rotate_pow_length])
    obtain ⟨k, hk, he⟩ := cyc.exists_pow_eq av aw
    exact ⟨⟨k, hk.trans_le (Nat.le_of_dvd (NeZero.pos n) dvd)⟩, he⟩
  · simp [label, hw, hv] at h
  · simp [label, hw, hv] at h
  · have val : w ⟨0, NeZero.pos n⟩ = v ⟨0, NeZero.pos n⟩ := by
      simpa only [label, dif_neg hw, dif_neg hv, Sum.inl.injEq] using h
    have eq : w = v := (fixed_is_constant w (notMem_support.mp hw)).trans
      ((congrArg (fun b : Bool => fun _ : Fin n => b) val).trans
        (fixed_is_constant v (notMem_support.mp hv)).symm)
    exact ⟨⟨0, NeZero.pos n⟩, by simpa using eq.symm⟩

private theorem label_surjective (n : ℕ) [NeZero n] : Function.Surjective (@label n _) := by
  classical
  rintro (b | ⟨c, hc⟩)
  · refine ⟨fun _ => b, ?_⟩
    have fixed : rotate n (fun _ => b) = fun _ => b := rfl
    simp [label, mem_support, fixed]
  · obtain ⟨w, hw⟩ := (mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    have hm : w ∈ (rotate n).support := mem_cycleFactorsFinset_support_le hc hw
    refine ⟨w, ?_⟩
    simp only [label, dif_pos hm, Sum.inr.injEq, Subtype.mk.injEq]
    exact (cycle_is_cycleOf hw hc).symm

private noncomputable def orbitLabel (n : ℕ) [NeZero n] : Necklaces n → Bool ⊕ Factors n :=
  Quotient.lift (fun x => label (indexedWords n x)) (by
    intro a b hab
    obtain ⟨k, rfl⟩ := AddAction.orbitRel_apply.mp hab
    rw [shift_indexed, label_pow])

private theorem orbitLabel_bijective (n : ℕ) [NeZero n] : Function.Bijective (orbitLabel n) := by
  constructor
  · intro a b
    induction a, b using Quotient.inductionOn₂ with
    | h a b =>
      intro eq
      change label (indexedWords n a) = label (indexedWords n b) at eq
      obtain ⟨k, hk⟩ := label_eq_exists_rotation eq
      apply Quotient.sound
      apply AddAction.orbitRel_apply.mpr
      refine ⟨coordinates n k, (indexedWords n).injective ?_⟩
      rw [shift_indexed, (coordinates n).symm_apply_apply]
      exact hk
  · intro y
    obtain ⟨w, hw⟩ := label_surjective n y
    refine ⟨Quotient.mk'' ((indexedWords n).symm w), ?_⟩
    change label (indexedWords n ((indexedWords n).symm w)) = y
    simpa using hw

theorem cycles_eq_necklaces (n : ℕ) [NeZero n] :
    (rotate n).cycleFactorsFinset.card + 2 = OMA.S_oeis_a006946.binaryNecklaces n := by
  classical
  let e := Equiv.ofBijective (orbitLabel n) (orbitLabel_bijective n)
  have he := Nat.card_congr e
  rw [card_necklaces n, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_bool,
    Fintype.card_coe] at he
  omega

end DeBruijnOrbitIdentification

namespace DeBruijnOddUpper

open OMA.S_oeis_a006946

/-- The Lichiardopol upper bound in the exact simple-graph and necklace conventions. -/
theorem upper_bound (n : ℕ) (hn : 1 ≤ n) (hodd : Odd n) :
    2 * indepNum n + binaryNecklaces n ≤ 2 ^ n + 2 := by
  by_cases small : n = 1
  · subst n
    obtain ⟨S, hS, hcard⟩ := OMA.R_oeis_a006946_R2.maximum_exists 1
    have bound : S.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
      by_contra hne
      exact hS x hx y hy ⟨hne, Or.inl (by intro i hi; omega)⟩
    rw [show binaryNecklaces 1 = 2 by decide +kernel]
    norm_num
    omega
  · let : NeZero n := ⟨by omega⟩
    rw [← DeBruijnOrbitIdentification.cycles_eq_necklaces n]
    apply DeBruijnCycleUpper.odd_cycle_upper hodd
    obtain ⟨k, hk⟩ := hodd
    omega

/-- Once the upper bound is proved, the original odd conjecture reduces to its lower bound. -/
theorem from_lower
    (lower : ∀ n : ℕ, 1 ≤ n → Odd n → 2 ^ n + 2 ≤ 2 * indepNum n + binaryNecklaces n) :
    OMA.R_oeis_a006946_R2.H1 :=
  fun n hn hodd => le_antisymm (upper_bound n hn hodd) (lower n hn hodd)

end DeBruijnOddUpper

/-! Choosing an independent maximum with the constant word, then lifting it by XOR. -/

namespace DeBruijnOddFiniteLift

open OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2

private theorem eq_if_fixed_off {n : ℕ} (j : Fin n) {u v : Fin n → Bool}
    (hu : u ≠ fun _ => true) (hv : v ≠ fun _ => true)
    (fu : ∀ i ≠ j, u i = true) (fv : ∀ i ≠ j, v i = true) : u = v := by
  have at_spot (w : Fin n → Bool) (nonconstant : w ≠ fun _ => true)
      (h : ∀ i ≠ j, w i = true) : w j = false := by
    cases value : w j
    · rfl
    · exfalso
      apply nonconstant
      funext i
      by_cases equal : i = j
      · simpa only [equal] using value
      · exact h i equal
  funext i
  by_cases eq : i = j
  · rw [eq, at_spot u hu fu, at_spot v hv fv]
  · rw [fu i eq, fv i eq]

private theorem constant_neighbors_adjacent {n : ℕ} (hn : 0 < n) {u v : Fin n → Bool}
    (hu : deBruijnAdj u (fun _ => true)) (hv : deBruijnAdj v (fun _ => true))
    (different : u ≠ v) : deBruijnAdj u v := by
  let first : Fin n := ⟨0, hn⟩
  let last : Fin n := ⟨n - 1, by omega⟩
  have fixed_after {w : Fin n → Bool} (h : shiftsTo w (fun _ => true))
      (i : Fin n) (hi : i ≠ first) : w i = true := by
    have nonzero : i.val ≠ 0 := fun eq => hi (Fin.ext eq)
    have within : i.val - 1 + 1 < n := by have := i.isLt; omega
    have eq : (⟨i.val - 1 + 1, within⟩ : Fin n) = i := by
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega
    exact (congrArg w eq).symm.trans (h (i.val - 1) within)
  have fixed_before {w : Fin n → Bool} (h : shiftsTo (fun _ => true) w)
      (i : Fin n) (hi : i ≠ last) : w i = true := by
    have not_last : i.val ≠ n - 1 := fun eq => hi (Fin.ext eq)
    have within : i.val + 1 < n := by have := i.isLt; omega
    exact (h i.val within).symm
  have across {x y : Fin n → Bool} (h₁ : shiftsTo x (fun _ => true))
      (h₂ : shiftsTo (fun _ => true) y) : shiftsTo x y := by
    intro i hi
    exact (h₁ i hi).trans (h₂ i hi)
  rcases hu.2 with a | a <;> rcases hv.2 with b | b
  · exact (different (eq_if_fixed_off first hu.1 hv.1 (fixed_after a) (fixed_after b))).elim
  · exact ⟨different, Or.inl (across a b)⟩
  · exact ⟨different, Or.inr (across b a)⟩
  · exact (different (eq_if_fixed_off last hu.1 hv.1 (fixed_before a) (fixed_before b))).elim

private theorem insert_independent_of_no_neighbor {n : ℕ} {S : Finset (Fin n → Bool)}
    (independent : isIndependent S) (c : Fin n → Bool)
    (no_neighbor : ∀ w ∈ S, ¬ deBruijnAdj w c) : isIndependent (insert c S) := by
  classical
  intro u hu v hv adj
  rcases Finset.mem_insert.mp hu with ueq | umem
  · subst u
    rcases Finset.mem_insert.mp hv with veq | vmem
    · subst v
      exact adj.1 rfl
    · exact no_neighbor v vmem ⟨adj.1.symm, adj.2.symm⟩
  · rcases Finset.mem_insert.mp hv with veq | vmem
    · subst v
      exact no_neighbor u umem adj
    · exact independent u umem v vmem adj

theorem maximum_contains_constant {n : ℕ} (hn : 0 < n) :
    ∃ S : Finset (Fin n → Bool), isIndependent S ∧ S.card = indepNum n ∧
      (fun _ => true) ∈ S := by
  classical
  let c : Fin n → Bool := fun _ => true
  obtain ⟨S, independent, largest⟩ := maximum_exists n
  by_cases present : c ∈ S
  · exact ⟨S, independent, largest, present⟩
  by_cases conflict : ∃ w ∈ S, deBruijnAdj w c
  · obtain ⟨w, hw, neighbor⟩ := conflict
    have remaining : ∀ v ∈ S.erase w, ¬ deBruijnAdj v c := by
      intro v hv adj
      have data := Finset.mem_erase.mp hv
      exact independent v data.2 w hw (constant_neighbors_adjacent hn adj neighbor data.1)
    have independent' : isIndependent (S.erase w) :=
      fun v hv u hu => independent v (Finset.mem_of_mem_erase hv) u (Finset.mem_of_mem_erase hu)
    have outside : c ∉ S.erase w := fun h => present (Finset.mem_of_mem_erase h)
    have positive : 0 < S.card := Finset.card_pos.mpr ⟨w, hw⟩
    refine ⟨insert c (S.erase w), insert_independent_of_no_neighbor independent' c remaining,
      ?_, Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem outside, Finset.card_erase_of_mem hw]
    omega
  · have independent' := insert_independent_of_no_neighbor independent c
      (fun w hw adj => conflict ⟨w, hw, adj⟩)
    have bound := le_independence independent'
    rw [Finset.card_insert_of_notMem present, largest] at bound
    omega

theorem one_step_lower {n : ℕ} (hn : 0 < n) :
    2 * indepNum n ≤ indepNum (n + 1) + 1 := by
  classical
  obtain ⟨S, independent, maximum, constant_mem⟩ := maximum_contains_constant hn
  let d (u : Fin (n + 1) → Bool) (i : Fin n) := Bool.xor (u i.castSucc) (u i.succ)
  let lift (x : Fin n → Bool) (b : Bool) : Fin (n + 1) → Bool :=
    Fin.induction b (fun j previous => Bool.xor previous (x j))
  let c : Fin n → Bool := fun _ => true
  let removed := lift c false
  let kept := lift c true
  let U := S.biUnion fun x => {lift x false, lift x true}
  let T := U.erase removed
  have head (x : Fin n → Bool) (b : Bool) : lift x b 0 = b := by simp [lift]
  have next (x : Fin n → Bool) (b : Bool) (i : Fin n) :
      lift x b i.succ = Bool.xor (lift x b i.castSucc) (x i) := by simp [lift]
  have cancel (a b c : Bool) (eq : Bool.xor a b = Bool.xor a c) : b = c := by
    cases a <;> cases b <;> cases c <;> simp_all
  have inv (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by cases a <;> cases b <;> decide
  have d_lift (x : Fin n → Bool) (b : Bool) : d (lift x b) = x := by
    funext i
    change (lift x b i.castSucc ^^ lift x b i.succ) = x i
    rw [next, inv]
  have same_head {u v : Fin (n + 1) → Bool} (words : d u = d v) (heads : u 0 = v 0) : u = v := by
    funext i
    induction i using Fin.induction with
    | zero => exact heads
    | succ i previous =>
      have word := congrFun words i
      change (u i.castSucc ^^ u i.succ) = (v i.castSucc ^^ v i.succ) at word
      rw [previous] at word
      exact cancel _ _ _ word
  have representative (u : Fin (n + 1) → Bool) : u = lift (d u) (u 0) :=
    (same_head (d_lift _ _) (head _ _)).symm
  have complement (u : Fin (n + 1) → Bool) : d (fun i => !(u i)) = d u := by
    funext i
    change ((!u i.castSucc) ^^ (!u i.succ)) = (u i.castSucc ^^ u i.succ)
    cases u i.castSucc <;> cases u i.succ <;> rfl
  have d_shift {u v : Fin (n + 1) → Bool} (hs : shiftsTo u v) : shiftsTo (d u) (d v) := by
    intro i hi
    exact congrArg₂ Bool.xor (hs i (by omega)) (hs (i + 1) (by omega))
  have only_alternating {u v : Fin (n + 1) → Bool} (hne : u ≠ v)
      (eq : d u = d v) (hs : shiftsTo u v) : d u = c := by
    have difference : u 0 ≠ v 0 := fun h => hne (same_head eq h)
    have opposite (a b : Bool) (different : a ≠ b) : b = !a := by
      cases a <;> cases b <;> first | rfl | exact (different rfl).elim
    have swap : v = fun i => !(u i) := by
      apply same_head (eq.symm.trans (complement u).symm)
      exact opposite _ _ difference
    subst v
    funext i
    have hi := hs i.val (by have := i.isLt; omega)
    change u i.succ = !(u i.castSucc) at hi
    change (u i.castSucc ^^ u i.succ) = true
    rw [hi]
    cases u i.castSucc <;> rfl
  have different (x : Fin n → Bool) : lift x false ≠ lift x true := by
    intro eq
    exact Bool.false_ne_true (by simpa only [head] using congrFun eq 0)
  have mem_lift (u : Fin (n + 1) → Bool) : u ∈ U ↔ d u ∈ S := by
    constructor
    · intro hu
      obtain ⟨x, hx, member⟩ := Finset.mem_biUnion.mp hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at member
      rcases member with rfl | rfl <;> rwa [d_lift]
    · intro h
      apply Finset.mem_biUnion.mpr
      refine ⟨d u, h, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have repr := representative u
      cases eq : u 0
      · exact Or.inl (by simpa only [eq] using repr)
      · exact Or.inr (by simpa only [eq] using repr)
  have present : removed ∈ U := (mem_lift _).mpr (by rwa [d_lift])
  have unique_alt {u : Fin (n + 1) → Bool} (hu : u ∈ T) (alt : d u = c) : u = kept := by
    have repr := representative u
    rw [alt] at repr
    cases eq : u 0
    · exact ((Finset.mem_erase.mp hu).1 (by simpa only [eq] using repr)).elim
    · simpa only [eq] using repr
  have excludes_shift {u v : Fin (n + 1) → Bool} (hu : u ∈ T) (hv : v ∈ T)
      (different : u ≠ v) (edge : shiftsTo u v) : False := by
    by_cases same : d u = d v
    · have alt := only_alternating different same edge
      exact different ((unique_alt hu alt).trans (unique_alt hv (same.symm.trans alt)).symm)
    · have u_base := (mem_lift _).mp (Finset.mem_of_mem_erase hu)
      have v_base := (mem_lift _).mp (Finset.mem_of_mem_erase hv)
      exact independent _ u_base _ v_base ⟨same, Or.inl (d_shift edge)⟩
  have T_independent : isIndependent T := by
    intro u hu v hv adjacency
    rcases adjacency.2 with edge | edge
    · exact excludes_shift hu hv adjacency.1 edge
    · exact excludes_shift hv hu adjacency.1.symm edge
  have cover_card : U.card = 2 * indepNum n := by
    rw [← maximum]
    exact card_double S d lift d_lift different
  have T_card : T.card + 1 = 2 * indepNum n := by
    change (U.erase removed).card + 1 = 2 * indepNum n
    exact (Finset.card_erase_add_one present).trans cover_card
  have at_most := le_independence T_independent
  omega

end DeBruijnOddFiniteLift

namespace DeBruijnOddFiniteMain

open OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2

/-- The finite order-one lower bound, including the loops' deletion. -/
lemma indepNum_one_lower : 1 ≤ indepNum 1 := by
  classical
  let w : Fin 1 → Bool := fun _ => false
  have independent : isIndependent {w} := by
    intro u hu v hv edge
    exact edge.1 ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)
  simpa using le_independence independent

lemma finite_lower
    (lowerStep : ∀ n : ℕ, 0 < n → 2 * indepNum n ≤ indepNum (n + 1) + 1)
    (even2 : 2 ≤ indepNum 2) (even4 : 7 ≤ indepNum 4) (even6 : 28 ≤ indepNum 6)
    (even8 : 114 ≤ indepNum 8) (even10 : 466 ≤ indepNum 10) (even12 : 1891 ≤ indepNum 12)
    (even14 : 7645 ≤ indepNum 14) (even16 : 30841 ≤ indepNum 16)
    {n : ℕ} (hn : 1 ≤ n) (odd : Odd n) (finite : n ≤ 17) :
    2 ^ n + 2 ≤ 2 * indepNum n + binaryNecklaces n := by
  have hcases : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 15 ∨ n = 17 := by
    obtain ⟨k, hk⟩ := odd
    omega
  have lower (m c necklaces : ℕ) (certificate : c ≤ indepNum m) (pos : 0 < m)
      (neck : binaryNecklaces (m + 1) = necklaces)
      (fit : 2 ^ (m + 1) + 2 = 2 * (2 * c - 1) + necklaces) :
      2 ^ (m + 1) + 2 ≤ 2 * indepNum (m + 1) + binaryNecklaces (m + 1) := by
    rw [neck, fit]
    have h := lowerStep m pos
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have neck : binaryNecklaces 1 = 2 := by decide +kernel
    have pow : 2 ^ 1 = (2 : ℕ) := by decide
    rw [neck, pow]
    have := indepNum_one_lower
    omega
  · exact lower 2 2 4 even2 (by decide) (by decide +kernel) (by decide)
  · exact lower 4 7 8 even4 (by decide) (by decide +kernel) (by decide)
  · exact lower 6 28 20 even6 (by decide) (by decide +kernel) (by decide)
  · exact lower 8 114 60 even8 (by decide) (by decide +kernel) (by decide)
  · exact lower 10 466 188 even10 (by decide) (by decide +kernel) (by decide)
  · exact lower 12 1891 632 even12 (by decide) (by decide +kernel) (by decide)
  · exact lower 14 7645 2192 even14 (by decide) (by decide +kernel) (by decide)
  · exact lower 16 30841 7712 even16 (by decide) (by decide +kernel) (by decide)

end DeBruijnOddFiniteMain

namespace DeBruijnBitCertificate

private def chosen {n : ℕ} (mask : ℕ) (w : BitVec n) : Bool := mask.testBit w.toNat

private def successor {n : ℕ} (w : BitVec n) (b : Bool) : BitVec n :=
  BitVec.ofNat n (2 * w.toNat + b.toNat)

private def safeShift {n : ℕ} (mask : ℕ) (w : BitVec n) (b : Bool) : Bool :=
  successor w b == w || !chosen mask (successor w b)

private def edgeCheck {n : ℕ} (mask : ℕ) (w : BitVec n) : Bool :=
  !chosen mask w || (safeShift mask w false && safeShift mask w true)

private abbrev Certificate {n : ℕ} (mask : ℕ) (good : BitVec n → Bool) (start width count : ℕ) : Prop :=
  ((List.range' start width).all (fun i => good (BitVec.ofNat n i)) = true) ∧
  ((List.range' start width).countP mask.testBit = count)

theorem join {n mask : ℕ} {good : BitVec n → Bool} {start a b c d : ℕ}
    (left : Certificate mask good start a c) (right : Certificate mask good (start + a) b d) :
    Certificate mask good start (a + b) (c + d) := by
  constructor
  · rw [← List.range'_append_1, List.all_append, left.1, right.1]
    rfl
  · rw [← List.range'_append_1, List.countP_append, left.2, right.2]

theorem good_at {n mask count : ℕ} {good : BitVec n → Bool}
    (h : Certificate mask good 0 (2 ^ n) count) (w : BitVec n) : good w = true := by
  have hmem : w.toNat ∈ List.range' 0 (2 ^ n) := by simp [w.isLt]
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using (List.all_eq_true.mp h.1) w.toNat hmem

private def witness (n mask : ℕ) : Finset (BitVec n) :=
  (((List.range' 0 (2 ^ n)).filter mask.testBit).toFinset).image (BitVec.ofNat n)

theorem mem_witness {n mask : ℕ} {w : BitVec n} :
    w ∈ witness n mask ↔ chosen mask w = true := by
  constructor
  · intro hw
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hirange, hchoice⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    have hlt : i < 2 ^ n := by simpa using hirange
    simpa [chosen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using hchoice
  · intro hw
    exact Finset.mem_image.mpr
      ⟨w.toNat, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨by simp [w.isLt], hw⟩),
       by simp [BitVec.ofNat_toNat]⟩

theorem witness_card {n mask count : ℕ} {good : BitVec n → Bool}
    (h : Certificate mask good 0 (2 ^ n) count) : (witness n mask).card = count := by
  have inj : Set.InjOn (BitVec.ofNat n)
      (↑(((List.range' 0 (2 ^ n)).filter mask.testBit).toFinset : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    have lt {i} (hi : i ∈ ((List.range' 0 (2 ^ n)).filter mask.testBit).toFinset) :
        i < 2 ^ n := by
      simpa using (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt hx), Nat.mod_eq_of_lt (lt hy)] using
      congrArg BitVec.toNat hxy
  rw [witness, Finset.card_image_of_injOn inj,
    List.toFinset_card_of_nodup ((List.nodup_range').filter _)]
  exact List.countP_eq_length_filter.symm.trans h.2

theorem witness_safe {n mask : ℕ} (h : ∀ w : BitVec n, edgeCheck mask w = true)
    (w : BitVec n) (hw : w ∈ witness n mask) (b : Bool) :
    successor w b = w ∨ successor w b ∉ witness n mask := by
  have both : (safeShift mask w false && safeShift mask w true) = true := by
    simpa only [edgeCheck, mem_witness.mp hw, Bool.not_true, Bool.false_or] using h w
  cases b
  · simpa [safeShift, mem_witness] using (Bool.and_eq_true_iff.mp both).1
  · simpa [safeShift, mem_witness] using (Bool.and_eq_true_iff.mp both).2

end DeBruijnBitCertificate

namespace DeBruijnProjectModel

open OMA.S_oeis_a006946 DeBruijnBitCertificate

private def readWord {n : ℕ} (w : BitVec n) (i : Fin n) : Bool := w.getMsbD i

theorem readWord_injective (n : ℕ) : Function.Injective (@readWord n) := by
  intro u v h
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  exact congrFun h ⟨i, hi⟩

private theorem successor_getMsbD {n : ℕ} (w : BitVec n) (b : Bool) (i : ℕ) :
    (successor w b).getMsbD i =
      if i + 1 < n then w.getMsbD (i + 1) else decide (i + 1 = n) && b := by
  have h : successor w b = (w.concat b).setWidth n := by
    apply BitVec.eq_of_toNat_eq
    simp [successor, BitVec.toNat_setWidth, Nat.mul_comm]
  rw [h, BitVec.getMsbD_setWidth]
  have hi : i + (n + 1) - n = i + 1 := by omega
  rw [hi]
  simp [BitVec.getMsbD_concat, show n - (n + 1) = 0 by omega]

private theorem shift_as_successor {n : ℕ} {u v : BitVec n}
    (h : shiftsTo (readWord u) (readWord v)) :
    successor u (v.getMsbD (n - 1)) = v := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [successor_getMsbD]
  by_cases hip : i + 1 < n
  · simpa [hip, readWord] using h i hip
  · have hlast : i + 1 = n := by omega
    have hi' : i = n - 1 := by omega
    rw [if_neg hip, hlast]
    simp [hi']

private def transported {n : ℕ} (S : Finset (BitVec n)) : Finset (Fin n → Bool) :=
  S.map ⟨readWord, readWord_injective n⟩

theorem independent_transported {n : ℕ} {S : Finset (BitVec n)}
    (h : ∀ w ∈ S, ∀ b, successor w b = w ∨ successor w b ∉ S) :
    isIndependent (transported S) := by
  intro a ha b hb hadj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
  have noShift {x y : BitVec n} (hx : x ∈ S) (hy : y ∈ S)
      (hne : readWord x ≠ readWord y) (hs : shiftsTo (readWord x) (readWord y)) : False := by
    have eq := shift_as_successor hs
    rcases h x hx (y.getMsbD (n - 1)) with he | hn
    · exact hne (congrArg readWord (he.symm.trans eq))
    · rw [eq] at hn
      exact hn hy
  rcases hadj.2 with hs | hs
  · exact noShift hu hv hadj.1 hs
  · exact noShift hv hu hadj.1.symm hs

theorem indepNum_lower {n count : ℕ} {S : Finset (BitVec n)}
    (h : ∀ w ∈ S, ∀ b, successor w b = w ∨ successor w b ∉ S)
    (card : S.card = count) : count ≤ indepNum n := by
  have bound := OMA.R_oeis_a006946_R2.le_independence (independent_transported h)
  simpa only [transported, Finset.card_map, card] using bound

end DeBruijnProjectModel

/- SHA-256 of 15-symmetric.json:
9fbfbcd00a0a444b8eba1d370d3f8679cdd9800345c3f1c7be743e645731ed84. -/
namespace DeBruijnLower14

open DeBruijnBitCertificate

private def mask14 : ℕ := 0xb0bf3000f0ffffff00bf000000000000ffff3000feffffffffffbabcffffffff00000000f0ffffff0003000000000000000000003033300f0000000000000000feff7abdfeffffff00ff000000000000ffff3000ffffffffffffbefefefffffffaff3030feffffff30ff303030ff3000ffff3030ffffffffffffbefbffffffff00030000c033300c0003000000000000ffff0000f0ffffffffffbeb0ffffffff00000000f0ffffff00000000000000000000000030030003000300000000000000330000f0bfb0bf0003000000000000b0ff0000f0fff0ffb0ff0000f0ffffff00000000f0bff0ff000000000000000000000000300300300000000000000000b9bf3000fcffffff00ff300030bb3000ffff3810fffffffffafffff8ffffffff00000000f0fffeff00bf00000000000000000000300330bf0000000000000000feffbefeffffffff00ff000000000000ffffbeb0fefffffffffffabafffffffffbffbff8feffffffb0ff3030f0ff3000ffffff30fffffffffffffffcfffffffff9bf3000f8ffffff00ff300030bb3000ffff3890faffffffffffffffffffffff30bb0000faffffff00bf000000fb000030fb0000f0ffbaff00bf000000000000fabf3fb8f9fffbff00bf300000bb0000beff7910fcfffefffffffebaffffffffbfff3df8fabfffffb0bf7130b0bbb000fabfbbbafcfffbffbeffbab9fbffbeff303c3000f0ffffff000f000000000000ffff0000f0fffffff0ff3030f0ffffff00000000f03ffcff0000000000000000003300000000003f0000000000000000ffffbbfeffffffff00ff000000030000ffff3000feffffffffffffbefefffffffeff38fffeffffffb0ff3030b0ff3000ffffbb30fefffffffffffebaffffffff00030000300300030000000000000000ffff0000f0ffffffffffbef0ffffffff00000000300330ff000300000000000000000000003330330000000000000000003000003000003f000300000000000030ff0000f0fff0ff00ff0000f0ffffff000000000000f0ff0000000000000000000000000000000f0000000000000000003c3000f0ffffff003f000000000000ffff0000f0fffffff0ff3030f0ffffff00000000f03f3cff003300000000000000000000000000000000000000000000f0ff3030feffffff0033000000000000ffff3000ffffffffffff0030fefffffff0ff0030feffffff00ff000030330000ffff3000feffffffffffbfbdffffffff00333000f000303f003c000000300000ffff3000f0ffffffffff3030ffffffff30030000c03cfcff000f0000000300000000000000033033000000000000000030000000f00c003f003330000000000030ff3000c0fcf0ff30ff303030ffffff0033300030303033000f000000300000300300003033303c003000003003000030bf3000f0ffffff00bf000000000000ffff3000feffffffffffbabcffffffff00000000f0ffffff00bf00000000000000bb0000b0bbb0bf00bb000000000000feff7abdfeffffff00ff300000030000ffff3000ffffffffffffbefefefffffffaff3030feffffff30ff303030ff3000ffff3030ffffffffffffbefbffffffff00000000303000030000000000000000ffff0000f0ffffffffffbeb0ffffffff00000000f0ffffff00030000000000000000000000003003000300000000000000030000f03f0000000300000000000030ff0000f0fff0ff30ff0000f0ffffff000000003030f0ff000300000000000000000000000330330000000000000000b9bf3000fcffffff00ff300030bb3000ffff3810fffffffffafffff8ffffffff00000000f0fffeff00bf00000000000000000000300300bf0000000000000000feffbefeffffffff00ff300000030000ffffbeb0fefffffffffffabafffffffffbffbff8feffffffb0ff3030f0ff3000ffffff30fffffffffffffffcfffffffff9bf3000f8ffffff00ff300030bb3000ffff3890faffffffffffffffffffffff30bb0000faffffff00bf000000fb000030fb0000f0ffbaff00bf000000000000fabf3fb8f9fffbff00bf300000bb0000beff7910fcfffefffffffebaffffffffbfff3df8fabfffffb0bf7130b0bbb000fabfbbbafcfffbffbeffbab9fbffbeffb0bf3000f0ffffff00bf000000000000ffff3000f0fffffff0ff3030f0ffffff00000000f0bffeff00bf00000000000000bb0000b0bbb0bf00bb000000000000ffffbbfeffffffff00ff300000030000ffff3000feffffffffffffbefefffffffeff38fffeffffffb0ff3030b0ff3000ffffbb30fefffffffffffebaffffffff00bf0000f0bfb0bf0003000000000000ffff3000f0ffffffffffbef0ffffffff00000000f0bffeff00000000000000000000000030bb30bf000300000000000000bf0000f0bfb0bf0003000000000000b0ff0000f0fff0ffb0ff3000f0ffffff00000000f0bff0ff0003000000000000000000003000300c000000000000000030bf3000f0ffffff00bf300030bb3000ffff3000f0fffffff0ff3030f0ffffff00000000f0bffeff00bf0000000000000000000030bb30bf0000000000000000f0ff3030feffffff00bf300000030000ffff3000ffffffffffffb0b0fefffffff0ff3030feffffff30ff303030bf3000ffff3030feffffffffffbfbdffffffffb0bf3000f0bfb0bf00bf300030bb3000ffff3000f0ffffffffffb0b0ffffffff30bb0000f0bffeff00bf00000033000030bb0000b0bbb0bf00bb00000000000030bf3030f0bfb0bf00bf300000330000b0ff3000f0fffaffb0ff3030f0ffffffb0bb3030f0bffaff30bf300030bb300030bb3000b0bfb0bfb0bf303030bbb039

private def valid14 (w : BitVec 14) : Bool := edgeCheck mask14 w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_0 : Certificate mask14 valid14 0 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_1 : Certificate mask14 valid14 128 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_2 : Certificate mask14 valid14 256 128 82 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_3 : Certificate mask14 valid14 384 128 47 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_4 : Certificate mask14 valid14 512 128 33 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_5 : Certificate mask14 valid14 640 128 45 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_6 : Certificate mask14 valid14 768 128 100 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_7 : Certificate mask14 valid14 896 128 52 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_8 : Certificate mask14 valid14 1024 128 112 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_9 : Certificate mask14 valid14 1152 128 72 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_10 : Certificate mask14 valid14 1280 128 103 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_11 : Certificate mask14 valid14 1408 128 58 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_12 : Certificate mask14 valid14 1536 128 17 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_13 : Certificate mask14 valid14 1664 128 33 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_14 : Certificate mask14 valid14 1792 128 90 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_15 : Certificate mask14 valid14 1920 128 58 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_16 : Certificate mask14 valid14 2048 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_17 : Certificate mask14 valid14 2176 128 25 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_18 : Certificate mask14 valid14 2304 128 76 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_19 : Certificate mask14 valid14 2432 128 30 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_20 : Certificate mask14 valid14 2560 128 19 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_21 : Certificate mask14 valid14 2688 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_22 : Certificate mask14 valid14 2816 128 104 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_23 : Certificate mask14 valid14 2944 128 30 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_24 : Certificate mask14 valid14 3072 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_25 : Certificate mask14 valid14 3200 128 85 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_26 : Certificate mask14 valid14 3328 128 110 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_27 : Certificate mask14 valid14 3456 128 73 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_28 : Certificate mask14 valid14 3584 128 31 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_29 : Certificate mask14 valid14 3712 128 33 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_30 : Certificate mask14 valid14 3840 128 90 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_31 : Certificate mask14 valid14 3968 128 47 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_32 : Certificate mask14 valid14 4096 128 106 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_33 : Certificate mask14 valid14 4224 128 82 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_34 : Certificate mask14 valid14 4352 128 109 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_35 : Certificate mask14 valid14 4480 128 67 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_36 : Certificate mask14 valid14 4608 128 41 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_37 : Certificate mask14 valid14 4736 128 52 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_38 : Certificate mask14 valid14 4864 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_39 : Certificate mask14 valid14 4992 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_40 : Certificate mask14 valid14 5120 128 120 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_41 : Certificate mask14 valid14 5248 128 87 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_42 : Certificate mask14 valid14 5376 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_43 : Certificate mask14 valid14 5504 128 72 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_44 : Certificate mask14 valid14 5632 128 11 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_45 : Certificate mask14 valid14 5760 128 34 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_46 : Certificate mask14 valid14 5888 128 111 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_47 : Certificate mask14 valid14 6016 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_48 : Certificate mask14 valid14 6144 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_49 : Certificate mask14 valid14 6272 128 18 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_50 : Certificate mask14 valid14 6400 128 72 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_51 : Certificate mask14 valid14 6528 128 14 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_52 : Certificate mask14 valid14 6656 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_53 : Certificate mask14 valid14 6784 128 30 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_54 : Certificate mask14 valid14 6912 128 101 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_55 : Certificate mask14 valid14 7040 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_56 : Certificate mask14 valid14 7168 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_57 : Certificate mask14 valid14 7296 128 75 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_58 : Certificate mask14 valid14 7424 128 110 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_59 : Certificate mask14 valid14 7552 128 69 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_60 : Certificate mask14 valid14 7680 128 31 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_61 : Certificate mask14 valid14 7808 128 35 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_62 : Certificate mask14 valid14 7936 128 107 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_63 : Certificate mask14 valid14 8064 128 46 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_64 : Certificate mask14 valid14 8192 128 22 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_65 : Certificate mask14 valid14 8320 128 22 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_66 : Certificate mask14 valid14 8448 128 72 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_67 : Certificate mask14 valid14 8576 128 20 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_68 : Certificate mask14 valid14 8704 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_69 : Certificate mask14 valid14 8832 128 30 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_70 : Certificate mask14 valid14 8960 128 98 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_71 : Certificate mask14 valid14 9088 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_72 : Certificate mask14 valid14 9216 128 110 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_73 : Certificate mask14 valid14 9344 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_74 : Certificate mask14 valid14 9472 128 99 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_75 : Certificate mask14 valid14 9600 128 51 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_76 : Certificate mask14 valid14 9728 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_77 : Certificate mask14 valid14 9856 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_78 : Certificate mask14 valid14 9984 128 88 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_79 : Certificate mask14 valid14 10112 128 40 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_80 : Certificate mask14 valid14 10240 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_81 : Certificate mask14 valid14 10368 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_82 : Certificate mask14 valid14 10496 128 70 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_83 : Certificate mask14 valid14 10624 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_84 : Certificate mask14 valid14 10752 128 10 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_85 : Certificate mask14 valid14 10880 128 16 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_86 : Certificate mask14 valid14 11008 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_87 : Certificate mask14 valid14 11136 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_88 : Certificate mask14 valid14 11264 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_89 : Certificate mask14 valid14 11392 128 85 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_90 : Certificate mask14 valid14 11520 128 110 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_91 : Certificate mask14 valid14 11648 128 71 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_92 : Certificate mask14 valid14 11776 128 10 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_93 : Certificate mask14 valid14 11904 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_94 : Certificate mask14 valid14 12032 128 88 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_95 : Certificate mask14 valid14 12160 128 40 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_96 : Certificate mask14 valid14 12288 128 106 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_97 : Certificate mask14 valid14 12416 128 82 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_98 : Certificate mask14 valid14 12544 128 109 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_99 : Certificate mask14 valid14 12672 128 67 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_100 : Certificate mask14 valid14 12800 128 41 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_101 : Certificate mask14 valid14 12928 128 52 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_102 : Certificate mask14 valid14 13056 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_103 : Certificate mask14 valid14 13184 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_104 : Certificate mask14 valid14 13312 128 120 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_105 : Certificate mask14 valid14 13440 128 87 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_106 : Certificate mask14 valid14 13568 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_107 : Certificate mask14 valid14 13696 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_108 : Certificate mask14 valid14 13824 128 13 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_109 : Certificate mask14 valid14 13952 128 34 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_110 : Certificate mask14 valid14 14080 128 111 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_111 : Certificate mask14 valid14 14208 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_112 : Certificate mask14 valid14 14336 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_113 : Certificate mask14 valid14 14464 128 23 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_114 : Certificate mask14 valid14 14592 128 74 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_115 : Certificate mask14 valid14 14720 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_116 : Certificate mask14 valid14 14848 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_117 : Certificate mask14 valid14 14976 128 28 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_118 : Certificate mask14 valid14 15104 128 101 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_119 : Certificate mask14 valid14 15232 128 14 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_120 : Certificate mask14 valid14 15360 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_121 : Certificate mask14 valid14 15488 128 75 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_122 : Certificate mask14 valid14 15616 128 110 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_123 : Certificate mask14 valid14 15744 128 65 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_124 : Certificate mask14 valid14 15872 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_125 : Certificate mask14 valid14 16000 128 30 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_126 : Certificate mask14 valid14 16128 128 107 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14_127 : Certificate mask14 valid14 16256 128 47 := by decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem certificate14 : Certificate mask14 valid14 0 (2 ^ 14) 7645 :=
  (join (join (join (join (join (join (join block14_0 block14_1) (join block14_2 block14_3))
          (join (join block14_4 block14_5) (join block14_6 block14_7)))
        (join (join (join block14_8 block14_9) (join block14_10 block14_11))
          (join (join block14_12 block14_13) (join block14_14 block14_15))))
      (join (join (join (join block14_16 block14_17) (join block14_18 block14_19))
          (join (join block14_20 block14_21) (join block14_22 block14_23)))
        (join (join (join block14_24 block14_25) (join block14_26 block14_27))
          (join (join block14_28 block14_29) (join block14_30 block14_31)))))
    (join (join (join (join (join block14_32 block14_33) (join block14_34 block14_35))
          (join (join block14_36 block14_37) (join block14_38 block14_39)))
        (join (join (join block14_40 block14_41) (join block14_42 block14_43))
          (join (join block14_44 block14_45) (join block14_46 block14_47))))
      (join (join (join (join block14_48 block14_49) (join block14_50 block14_51))
          (join (join block14_52 block14_53) (join block14_54 block14_55)))
        (join (join (join block14_56 block14_57) (join block14_58 block14_59))
          (join (join block14_60 block14_61) (join block14_62 block14_63))))))
  (join (join (join (join (join (join block14_64 block14_65) (join block14_66 block14_67))
          (join (join block14_68 block14_69) (join block14_70 block14_71)))
        (join (join (join block14_72 block14_73) (join block14_74 block14_75))
          (join (join block14_76 block14_77) (join block14_78 block14_79))))
      (join (join (join (join block14_80 block14_81) (join block14_82 block14_83))
          (join (join block14_84 block14_85) (join block14_86 block14_87)))
        (join (join (join block14_88 block14_89) (join block14_90 block14_91))
          (join (join block14_92 block14_93) (join block14_94 block14_95)))))
    (join (join (join (join (join block14_96 block14_97) (join block14_98 block14_99))
          (join (join block14_100 block14_101) (join block14_102 block14_103)))
        (join (join (join block14_104 block14_105) (join block14_106 block14_107))
          (join (join block14_108 block14_109) (join block14_110 block14_111))))
      (join (join (join (join block14_112 block14_113) (join block14_114 block14_115))
          (join (join block14_116 block14_117) (join block14_118 block14_119)))
        (join (join (join block14_120 block14_121) (join block14_122 block14_123))
          (join (join block14_124 block14_125) (join block14_126 block14_127)))))))

private def lowerSet : Finset (BitVec 14) := witness 14 mask14

private theorem lower_card : lowerSet.card = 7645 :=
  witness_card certificate14

private theorem lower_safe (w : BitVec 14) (hw : w ∈ lowerSet) (b : Bool) :
    successor w b = w ∨ successor w b ∉ lowerSet :=
  witness_safe (good_at certificate14) w hw b

theorem indepNum14_lower : 7645 ≤ OMA.S_oeis_a006946.indepNum 14 :=
  DeBruijnProjectModel.indepNum_lower lower_safe lower_card

end DeBruijnLower14

/- SHA-256 of 17-symmetric.json: 4f2a279bec331b29e2bcb8568c8571b3eb894c67ec485de1ae51bb64f2a3bcc1.
This mask is the consecutive-XOR projection of the order-17 SAT witness. -/

namespace DeBruijnOrder16

open DeBruijnBitCertificate

private def mask : ℕ := 0xb0ff0000ffffffff0000000000000000fefffba8fffffffffffffeffffffffff000300000030333f000000000000000000000000000300000000000000000000fbffb000ffffffff30ff300030303000ffffbabaffffffffffffffffffffffffffffb000ffffffffbbffb000bfffffffffffb000ffffffffffffffffffffffff0030000030ffffff0000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000303330330000000000000000000000000000000000000000000000000000000030ffffff00000000000000003030000030ffffff30000000000000000000000030ffffff000000000000000000000000000000000000000000000000f0fff0aaffffffff30ff000000000000fffffbbffffffffffaffffffffffffff00ff0000f8ffffff00bf00000000000000ff000000ff000000ff000000000000fffffbf8ffffffff30ff300030303000fffff9fafffffffffffffffffffffffffbfff8fffffffffffffffbf0fbffbefefffffffbfffffffffffffffffffffffff0fff0acffffffff30ff000000000000ffffbefffffffffffffffefffffffffff0ffb0abfaffffff30bf000000000000b0fffcfabbfffbffb6ff7ce2b6ffb4a2baffb8a9ffffffff30ff000000000000fffffbfffffffffffffffeffffffffffbcfff8faffffffffb8bff8b8fcfff8bcffffbcbffffffffffffffeffffffffff00ff000000ff33330000000000000000f0ff0000fffffffff8fffffffaffffff0000000000303000000000000000000000330000000000000000000000000000ffff0000ffffffff003f000000000000ffff3000ffffffffffffffffffffffffbbff0000fffffffffbff0000bffffffeffff0000ffffffffffffffffffffffff000000000030003f0000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000003c003300000000000000000000000000000000000000000000000000300000003f0000000000000000000000000000003000ff0030000030030003000000000000003000000000000000000000000000000000000000000000000000ff000000ff330f0000000000000000f0ff0000fffffffff8fffefffaffffff000000003003000000000000000000000000000000030000000000000000000000ff000030ff33300033000000000000f0ff3000fefffffff9fffaffffffffff30ff0000000f0033303000000030000030c30000c00f03f330c3000030cf33f330330000303f333c0000000000000000f0ff0000f8fffffff8fff8fffeffffff0000000000300000000000000000000000000000000300000000000000000000300f0000003f00330000000000000000303f3000003f303f000f0000003f300f00000000300f3000000000000000000000000000000300000000000000000000b0ff0000ffffffff30bf000030303000fcfffffcfffffffffffffbffffffffff00ff0000f0ffffff0000000000000000003f0000000000000033000000000000bffff000ffffffff30ff300030303000fffffabbfffffffffffffeffffffffffffffb000ffffffffbffff000ffffffffffffb000ffffffffffffffffffffffff00000000faffffff0000000000000000f0ffb000fffffffff8fffefffcffffff00000000f0bffbff00000000000000000000000000000000000000000000000030300000f0ffffff000000000000000000300000f0ffffff300000000000000300000000b0ffffff000000000000000000000000000000000000000000000000beffb8a8ffffffff30ff300030303000fefffbebffffffffffffffffffffffff00ff0000f8ffffff00bf00000000000000bf000000bf000000ff000000000000ffffbfaaffffffff30ff300030303000fffff8faffffffffffffffffffffffffbfffbdfdfffffffffffffff0bfffbefffffffffafffffffffffffffffffffffff0ffb0beffffffff30ff300030303000ffffb8ebfffffffffffffefffffffffff0fff8acfeffffff30bf300030330000f0fff0babffffffbb0ff3000b7ff3000baffbab8ffffffffb0ff30abf33bb000ffffffbafffffffffffffdfffffffffffafffcfafffffffffabfbabcbafbb8baffffb9aeffffffffffffffffffffffffb0ff0000ffffffff30ff000030303000ffffbffefdfffffffffffaffffffffff00bf0000b0fffbbf0000000000000000003f0000000300000033000000000000bfffb000ffffffff30ff300030303000fffffebcfffffffffffffefffffffffffbfff000fffffffffbffb000bfffbbbffffff000ffffffffffffffffffffffffb0bf0000bdbfffff30ff000030303000f0ffb000f9fffffffffffefff9ffffff00bf0000b0fffbff0003000000000000003c0000003300000000000000000000b0ff0000f9ffffff30bf000030303000b0ffb000feffffffb0fff0bbb0bff0fff0ff0000b9ffbfff00bf000000100000b0ff0000f9bffeff00ff000000100000f0ff3000fbffffff30bf300030303000fcfff8effffffffffbfffbfffbffffff00ff0000b0bfffff003f000000000000003f0000003f00000003000000000000b9fff8bcf8ffffff30ff300030303000fbfff8a8fefffffffcfffafaffffffffbbffb8a8fdfffffff9fff800b8ffb8faf9fff8b8fafffffffbfffffbfbffffffb0ff3000ffffbfff30bf300030303000f8ffb9fbfefffffff8fff9fffaffffffb0ff3000b0fffbff30bf300030330000b0bf3000b0bff0bbb0bf3000b0bb3000b8ffb8a8f9fffbff30bf300030303000b8fff9a8bdfffffff8bfb9bff8bffffffeffb8a8ffffffffb8ffb800b8bbbca8b8bfb8b8b8bfffffb9ffb8acb8fff8bf30ff0000ffffffff0000000000000000f0ff3000fffffffff0fff0fff0ffffff000f00000000000f000000000000000000000000003000000000000000000000fbff0000ffffffff00ff000000000000ffff3000ffffffffffffffffffffffffbbff3000fffffffffbff3000bfffffffffff3000ffffffffffffffffffffffff3000000000ffffff0000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000003330300000000000000000000000000003000000000000000000000000000030ffffff00000000000000003000000000ffffff00000000000000000000000030ffffff000000000000000000000000000000000000000000000000b0fff8a8ffffffff0033000000000000fefff8eefffffffffafffcffffffffff00ff000030ffffff0000000000000000003f000000030000000f000000000000ffffb9b9ffffffff00ff300000300000ffffbbeafffffffffffffeffffffffffbbffb8bbffffffffbffff8f0bbffbffdffffbffbffffffffffffffffffffffffb0ffb0aaffffffff00bf000000000000ffffbdedfffffffffefffafffdfffffff0ffb0a8b9ffffff00ff000000000000f0ffbbfaf9ffbfbff0ffb020b0ff3020b8ffb8a8ffffffff30ff000000000000ffffbabeffffffffffffffffffffffffb8ffb8a8ffffffffb8ffbcb8babbb8fcffffb8a8fffffffffffffeffffffffff30030000303f333f0000000000000000f0ff0000f0fffffff0fff0fff0ffffff0003000000300330000000000000000000000000000000000000000000000000bfff0000ffffffff003f000000000000ffff3000fffffffffffffeffffffffffffff3000ffffffffbbff3000fffffabaffff0000ffffffffffffffffffffffff00000000300033330000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000003f003300000000000000000000000000000000000000000000000030000000300c000c000000000000000000000000000000ff3000000030030000000000000000003300000000000000000000000000000000000000000000000000ff000030ff30030000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000303f033000000000000000000000000000030000000000000000000000ff0000003f330f0003000000000000f0ff3000f0fffffff0fff0f0ffffffff00ff000000ff3033300000000000003030ff0000f0ffffff30c00000f0ffffff303300003033303f000000000000000030ff0000f0ff333000f0f03030ffffff0000000000003033000000000000000000000000000c0000000000000000000000330000000f00330000000000000000003330003033300f30330030303f303300000000303c330300000000000000000000000000000000000000000000000030ff0000ffffffff0000000000000000f0ff0000fffffffff0fff0fff0ffffff0000000030000003000c00000000000000000000003300000000000000000000ffff3000ffffffff30ff000000303000ffff3000fffffffffffffeffffffffffbbff3000ffffffffbbff3000bfffffffffff3000ffffffffffffffffffffffff3000000030ffffff0000000000000000f0ff0000f0fffffff0fff0fff0ffffff000000000003300f0000000000000000000000000003000000000000000000000030000000ffffff00000000000000000030000030ffffff30000000303030000000000000ffffff00000000000000000000000000000000000000000000000030ff3000ffffffff300c300000000000f0ff0000fffffffff0fff0fff0ffffff00ff000030ffffff003c0000000000000000000000030000003c000000000000ffff3000ffffffff30ff000000300000ffff3000fffffffffffffefffffffffffbffb000ffffffffffffb0b0bbffb0f0fffffbf8ffffffffffffffffffffffff30ff0000ffffffff003c000000000000f0ff3000fffffffff0fff0fff0ffffff30ff000030ffffff000300000000000030ff000000ff303030ff300000ff000000ff0000ffffffff303c000030000000ffff3000fffffffffffffcffffffffff30ff0000ffffffff003c300000030000ffff0000fffffffffffffcffffffffff00ff0000f0ffffff0030000000000000f0ff3000f0fffffff0fff0fff0ffffff000f0000003f0300000000000000000000300000003000000030000000000000ffff0000ffffffff30ff300000000000ffff3000ffffffffffffffffffffffffffff3000ffffffffffff3000bfffbebaffff3000ffffffffffffffffffffffff303c0000003f300f003f000000000000f0ff0000f0fffffff0fff0fff0ffffff00300000003f333f0003000000000000000f000000330033000000000000000030300000303f333f000c000000000000003c0000003fffff303f0000303f0033003c0000003f303f00330000000000000030000000000030003000000000000030ff0000f0ffffff0000000030000000f0ff3000f0fffffff0fff0fff0ffffff003f0000303c00300003000000000000003f0000003c0000003300000000000030ff0000f0ffffff30ff000000300000f0ff3000f0fffffff0fff0f0ffffffff30ff3000f0ffffff30ff300000ff303030ff3000f0ffffff30ff3030f0ffffff303f0000303f333f003c000000300000f0ff3000f0fffffff0fff0fff0ffffff303f0000003c333f300c000000000000003f3000303c3000003f30000000000000030000303f333f0000000000000000303f0000303fffff303f3030300f333f303f3000303f303f303f300000000000303c0000303f330f303f0000003f300030ff0000ffffffff0000000000000000fefffba8fffffffffffffeffffffffff003f0000b0bfbbbf0000000000000000003f0000003f0000003f000000000000fbffb000ffffffff30ff300030303000ffffbabaffffffffffffffffffffffffffffb000ffffffffbbffb000bfffffffffffb000ffffffffffffffffffffffff00300000b0ffffff0000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000b0bfbbbf00000000000000000000000000000000000000000000000030300000b0ffffff000000000000000000300000b0ffffff300000000000000000000000b0ffffff000000000000000000000000000000000000000000000000f0fff0aaffffffff30ff000000000000fffffbbffffffffffaffffffffffffff00ff0000f8ffffff00bf00000000000000ff000000ff000000ff000000000000fffffbf8ffffffff30ff300030303000fffff9fafffffffffffffffffffffffffbfff8fffffffffffffffbf0fbffbefefffffffbfffffffffffffffffffffffff0fff0acffffffff30ff000000000000ffffbefffffffffffffffefffffffffff0ffb0abfaffffff30bf000000000000b0fffcfabbfffbffb6ff7ce2b6ffb4a2baffb8a9ffffffff30ff000000000000fffffbfffffffffffffffeffffffffffbcfff8faffffffffb8bff8b8fcfff8bcffffbcbffffffffffffffeffffffffff30ff0000003f333f0000000000000000f0ff3000fffffffff8fffffffaffffff00030000003f0303000000000000000000330000000f00000000000000000000ffff0000ffffffff303f000000000000ffff3000ffffffffffffffffffffffffbbff3000fffffffffbff3000bffffffeffff3000ffffffffffffffffffffffff00000000303c303c0000000000000000f0ff0000f0fffffff0fff0fff0ffffff000000003030033300000000000000000000000000030000000000000000000030300000303f3030000000000000000030000000003f00ff303000003000000c000000003000003000000000000000000000000000000000000000000000000030ff000030ff33330000000000000000f0ff3000fffffffff8fffefffaffffff00000000300c030c00000000000000000003000000330000000c00000000000000ff000030ff333f303c000000000000f0ff0000fefffffff9fffaffffffffff00ff000030300033003c00003000300000ff000030fff3ff30ff0000f0fff3ff303f0000303f333f0000000000000000f0ff0000f8fffffff8fff8fffeffffff0000000030333003000000000000000000000000000000000000000000000000303f0000303f333f0000000000000000303f0000300f303f30333030303f000f00000000303f333f000000000000000000000000000300000000000000000000b0ff0000ffffffff30bf000030303000fcfffffcfffffffffffffbffffffffff00ff0000f0ffffff00bf00000000000000bf000000bf000000bf000000000000bffff000ffffffff30ff300030303000fffffabbfffffffffffffeffffffffffffffb000ffffffffbffff000ffffffffffffb000ffffffffffffffffffffffff30000000faffffff0000000000000000f0ffb000fffffffff8fffefffcffffff00000000f0bffbff00000000000000000000000000030000000000000000000000000000f0ffffff000000000000000030300000f0ffffff000000000033303300000000b0ffffff000000000000000000000000000000000000000000000000beffb8a8ffffffff30ff300030303000fefffbebffffffffffffffffffffffff00ff0000f8ffffff00bf00000000000000bf000000bf000000ff000000000000ffffbfaaffffffff30ff300030303000fffff8faffffffffffffffffffffffffbfffbdfdfffffffffffffff0bfffbefffffffffafffffffffffffffffffffffff0ffb0beffffffff30ff300030303000ffffb8ebfffffffffffffefffffffffff0fff8acfeffffff30bf300030330000f0fff0babffffffbb0ff3000b7ff3000baffbab8ffffffffb0ff30abf33bb000ffffffbafffffffffffffdfffffffffffafffcfafffffffffabfbabcbafbb8baffffb9aeffffffffffffffffffffffffb0ff0000ffffffff30ff000030303000ffffbffefdfffffffffffaffffffffff00bf0000b0fffbbf00bf00000000000000bf000000bf000000bf000000000000bfffb000ffffffff30ff300030303000fffffebcfffffffffffffefffffffffffbfff000fffffffffbffb000bfffbbbffffff000ffffffffffffffffffffffffb0bf0000bdbfffff30ff000030303000f0ffb000f9fffffffffffefff9ffffff00bf0000b0fffbff00bf000000000000003f0000003300330000000000000000b0ff0000f9ffffff30bf000030303000b0ffb000feffffffb0fff0bbb0bff0fff0ff0000b9ffbfff00bf000000000000b0ff0000f9bffeff00ff000000000000f0ff3000fbffffff30bf300030303000fcfff8effffffffffbfffbfffbffffff00ff0000b0bfffff00bf00000000000000bf000000bf000000bf000000000000b9fff8bcf8ffffff30ff300030303000fbfff8a8fefffffffcfffafaffffffffbbffb8a8fdfffffff9fff800b8ffb8faf9fff8b8fafffffffbfffffbfbffffffb0ff3000ffffbfff30bf300030303000f8ffb9fbfefffffff8fff9fffaffffffb0ff3000b0fffbff30bf300030330000b0bf3000b0bff0bbb0bf3000b0bb3000b8ffb8a8f9fffbff30bf300030303000b8fff9a8bdfffffff8bfb9bff8bffffffeffb8a8ffffffffb8ffb800b8bbbca8b8bfb8b8b8bfffffb9ffb8acb8fff8bfb0ff0000ffffffff0000000000000000f8ff3000fffffffff8fff8fff8ffffff003f0000b0bfbbbf0000000000000000003f0000003f0000003f000000000000fbff3000ffffffff30ff300030303000ffff3000ffffffffffffffffffffffffbbff3000fffffffffbff3000bfffffffffff3000ffffffffffffffffffffffff00000000b0ffffff0000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000b0bfbbbf00000000000000000000000000030000000000000000000030300000b0ffffff000000000000000030300000b0ffffff300000000000000000000000b0ffffff000000000000000000000000000000000000000000000000b0fff8a8ffffffff30bf000000000000fefff8eefffffffffafffcffffffffff00ff0000b8ffffff00bf00000000000000bf000000bf000000bf000000000000ffffb9b9ffffffff30ff300030303000ffffbbeafffffffffffffeffffffffffbbffb8bbffffffffbffff8f0bbffbffdffffbffbffffffffffffffffffffffffb0ffb0aaffffffff30bf000000000000ffffbdedfffffffffefffafffdfffffff0ffb0a8b9ffffff30ff000000000000f0ffbbfaf9ffbfbff0ffb020b0ff3020b8ffb8a8ffffffff30ff000000000000ffffbabeffffffffffffffffffffffffb8ffb8a8ffffffffb8ffbcb8babbb8fcffffb8a8fffffffffffffeffffffffff30ff0000b0ffbbbf0000000000000000f0ff3000f0fffffff0fff0fff0ffffff003f0000b0bfbbbf0000000000000000003f0000003f0000003f000000000000bfff0000ffffffff303f000000000000ffff3000fffffffffffffeffffffffffffff3000ffffffffbbff3000fffffabaffff3000ffffffffffffffffffffffff00000000b0bfbbbf0000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000b0bfbbbf0000000000000000000000000003000000000000000000000030000030bfbbbf00000000000000000000000030bf30ff3030000030bf00bf000000000030003f00000000000000000000000000000000000000000000000030ff0000b0ffbbbf0000000000000000f0ff3000f0fffffff0fff0fff0ffffff003f0000b0bfbbbf0000000000000000003f0000003f0000003f00000000000030ff0000b0ffbbbf303f000000000000f0ff3000f0fffffff8fffafaffffffff30ff0000b0ffbbbf303f00003030303030ff0000f0ffffff30ff0000f0ffffff30bf0000b0bfbbbf0000000000000000f0ff3000f0fffffff0fff0fff0ffffff00000000b0bfbbbf000000000000000000000000000f0000000000000000000030bf0000b0bfbbbf000000000000000030bf3000b0bfbaff30bf303030bf30bf00000000b0bfbbbf000000000000000000000000000f0000000000000000000030ff0000ffffffff00bf000000000000f8ff3000fffffffff8fff8fff8ffffff00bf0000b0bfbbbf00bf00000000000000bf000000bf000000bf000000000000ffff3000ffffffff30ff300030303000ffff3000fffffffffffffeffffffffffbbff3000ffffffffbbff3000bfffffffffff3000ffffffffffffffffffffffff00000000b0ffffff0000000000000000f0ff0000f0fffffff0fff0fff0ffffff00000000b0bfbbbf00000000000000000000000000000000000000000000000000000000b0ffffff000000000000000000000000b0ffffff300000003003303300000000b0ffffff000000000000000000000000000000000000000000000000b0ff3000ffffffff30bf300030303000f8ff3000fffffffff8fff8fff8ffffff00ff0000b8ffffff00bf00000000000000bf000000bf000000bf000000000000ffff3000ffffffff30ff300030303000ffff3000fffffffffffffefffffffffffbffb000ffffffffffffb0b0bbffb0f0fffffbf8ffffffffffffffffffffffffb0ff3000ffffffff30bf300030303000f8ff3000fffffffff8fff8fff8ffffffb0ff3000b8ffffff30bf300000000000b0ff3000b8ffbbbbb0ff3000b0ff3000b0ff3000ffffffff30bf300030303000ffff3000fffffffffffffcffffffffffb0ff3000ffffffffb0bf3000b0bbb0b0ffff3000fffffffffffffcffffffffffb0ff0000f0ffffff00bf000000000000f0ff3000f0fffffff0fff0fff0ffffff00bf0000b0bfbbbf00bf00000000000000bf000000bf000000bf000000000000ffff3000ffffffff30ff300030303000ffff3000ffffffffffffffffffffffffffff3000ffffffffffff3000bfffbebaffff3000ffffffffffffffffffffffff30bf0000b0bfbbbf00bf000000000000f0ff0000f0fffffff0fff0fff0ffffff00bf0000b0bfbbbf00bf000000000000003f000000330033000000000000000030bf0000b0bfbbbf00bf00000000000030bf0000b0bfffff30bf000030bf30bf30bf0000b0bfbbbf00bf00000000000030bf000030bf303300bf00000000000030ff3000f0ffffff30bf300030303000f0ff3000f0fffffff0fff0fff0ffffff00bf0000b0bfbbbf00bf00000000000000bf000000bf000000bf000000000000b0ff3000f0ffffff30ff300030303000f0ff3000f0fffffff8fffafaffffffffb0ff3000f0ffffffb0ff3000b0ffb0b0b0ff3000f0ffffffb0ffb0baf0ffffffb0bf3000b0bfbbbf30bf300030303000f0ff3000f0fffffff0fff0fff0ffffff30bf3000b0bfbbbf30bf30000000000030bf300030bf303330bf30003030300030bf3000b0bfbbbf30bf300030303000b0bf3000b0bfffffb0bfb0bab0bfbbbfb0bf3000b0bfbbbf30bf30003030300030bf3000b0bfbbbfb0bf300030bfb039

private def good (w : BitVec 16) : Bool := edgeCheck mask w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block0 : Certificate mask good 0 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block1 : Certificate mask good 128 128 52 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block2 : Certificate mask good 256 128 79 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block3 : Certificate mask good 384 128 51 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block4 : Certificate mask good 512 128 43 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block5 : Certificate mask good 640 128 45 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block6 : Certificate mask good 768 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block7 : Certificate mask good 896 128 52 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block8 : Certificate mask good 1024 128 88 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block9 : Certificate mask good 1152 128 71 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10 : Certificate mask good 1280 128 99 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block11 : Certificate mask good 1408 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12 : Certificate mask good 1536 128 21 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block13 : Certificate mask good 1664 128 37 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block14 : Certificate mask good 1792 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block15 : Certificate mask good 1920 128 57 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block16 : Certificate mask good 2048 128 31 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block17 : Certificate mask good 2176 128 39 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block18 : Certificate mask good 2304 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block19 : Certificate mask good 2432 128 39 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block20 : Certificate mask good 2560 128 14 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block21 : Certificate mask good 2688 128 37 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block22 : Certificate mask good 2816 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block23 : Certificate mask good 2944 128 39 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block24 : Certificate mask good 3072 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block25 : Certificate mask good 3200 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block26 : Certificate mask good 3328 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block27 : Certificate mask good 3456 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block28 : Certificate mask good 3584 128 21 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block29 : Certificate mask good 3712 128 37 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block30 : Certificate mask good 3840 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block31 : Certificate mask good 3968 128 46 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block32 : Certificate mask good 4096 128 112 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block33 : Certificate mask good 4224 128 72 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block34 : Certificate mask good 4352 128 112 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block35 : Certificate mask good 4480 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block36 : Certificate mask good 4608 128 63 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block37 : Certificate mask good 4736 128 52 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block38 : Certificate mask good 4864 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block39 : Certificate mask good 4992 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block40 : Certificate mask good 5120 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block41 : Certificate mask good 5248 128 93 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block42 : Certificate mask good 5376 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block43 : Certificate mask good 5504 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block44 : Certificate mask good 5632 128 21 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block45 : Certificate mask good 5760 128 43 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block46 : Certificate mask good 5888 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block47 : Certificate mask good 6016 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block48 : Certificate mask good 6144 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block49 : Certificate mask good 6272 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block50 : Certificate mask good 6400 128 39 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block51 : Certificate mask good 6528 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block52 : Certificate mask good 6656 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block53 : Certificate mask good 6784 128 23 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block54 : Certificate mask good 6912 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block55 : Certificate mask good 7040 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block56 : Certificate mask good 7168 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block57 : Certificate mask good 7296 128 95 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block58 : Certificate mask good 7424 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block59 : Certificate mask good 7552 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block60 : Certificate mask good 7680 128 21 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block61 : Certificate mask good 7808 128 37 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block62 : Certificate mask good 7936 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block63 : Certificate mask good 8064 128 49 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block64 : Certificate mask good 8192 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block65 : Certificate mask good 8320 128 23 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block66 : Certificate mask good 8448 128 65 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block67 : Certificate mask good 8576 128 32 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block68 : Certificate mask good 8704 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block69 : Certificate mask good 8832 128 23 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block70 : Certificate mask good 8960 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block71 : Certificate mask good 9088 128 32 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block72 : Certificate mask good 9216 128 76 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block73 : Certificate mask good 9344 128 50 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block74 : Certificate mask good 9472 128 99 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block75 : Certificate mask good 9600 128 42 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block76 : Certificate mask good 9728 128 18 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block77 : Certificate mask good 9856 128 29 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block78 : Certificate mask good 9984 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block79 : Certificate mask good 10112 128 34 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block80 : Certificate mask good 10240 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block81 : Certificate mask good 10368 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block82 : Certificate mask good 10496 128 39 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block83 : Certificate mask good 10624 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block84 : Certificate mask good 10752 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block85 : Certificate mask good 10880 128 23 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block86 : Certificate mask good 11008 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block87 : Certificate mask good 11136 128 23 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block88 : Certificate mask good 11264 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block89 : Certificate mask good 11392 128 93 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block90 : Certificate mask good 11520 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block91 : Certificate mask good 11648 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block92 : Certificate mask good 11776 128 18 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block93 : Certificate mask good 11904 128 29 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block94 : Certificate mask good 12032 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block95 : Certificate mask good 12160 128 34 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block96 : Certificate mask good 12288 128 118 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block97 : Certificate mask good 12416 128 93 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block98 : Certificate mask good 12544 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block99 : Certificate mask good 12672 128 61 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block100 : Certificate mask good 12800 128 82 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block101 : Certificate mask good 12928 128 57 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block102 : Certificate mask good 13056 128 120 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block103 : Certificate mask good 13184 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block104 : Certificate mask good 13312 128 126 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block105 : Certificate mask good 13440 128 108 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block106 : Certificate mask good 13568 128 122 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block107 : Certificate mask good 13696 128 76 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block108 : Certificate mask good 13824 128 21 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block109 : Certificate mask good 13952 128 43 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block110 : Certificate mask good 14080 128 118 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block111 : Certificate mask good 14208 128 60 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block112 : Certificate mask good 14336 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block113 : Certificate mask good 14464 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block114 : Certificate mask good 14592 128 33 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block115 : Certificate mask good 14720 128 31 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block116 : Certificate mask good 14848 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block117 : Certificate mask good 14976 128 23 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block118 : Certificate mask good 15104 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block119 : Certificate mask good 15232 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block120 : Certificate mask good 15360 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block121 : Certificate mask good 15488 128 96 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block122 : Certificate mask good 15616 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block123 : Certificate mask good 15744 128 67 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block124 : Certificate mask good 15872 128 18 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block125 : Certificate mask good 16000 128 29 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block126 : Certificate mask good 16128 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block127 : Certificate mask good 16256 128 43 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block128 : Certificate mask good 16384 128 91 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block129 : Certificate mask good 16512 128 88 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block130 : Certificate mask good 16640 128 103 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block131 : Certificate mask good 16768 128 65 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block132 : Certificate mask good 16896 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block133 : Certificate mask good 17024 128 56 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block134 : Certificate mask good 17152 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block135 : Certificate mask good 17280 128 61 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block136 : Certificate mask good 17408 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block137 : Certificate mask good 17536 128 93 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block138 : Certificate mask good 17664 128 112 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block139 : Certificate mask good 17792 128 70 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block140 : Certificate mask good 17920 128 21 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block141 : Certificate mask good 18048 128 41 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block142 : Certificate mask good 18176 128 119 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block143 : Certificate mask good 18304 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block144 : Certificate mask good 18432 128 47 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block145 : Certificate mask good 18560 128 47 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block146 : Certificate mask good 18688 128 88 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block147 : Certificate mask good 18816 128 56 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block148 : Certificate mask good 18944 128 14 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block149 : Certificate mask good 19072 128 40 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block150 : Certificate mask good 19200 128 106 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block151 : Certificate mask good 19328 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block152 : Certificate mask good 19456 128 116 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block153 : Certificate mask good 19584 128 97 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block154 : Certificate mask good 19712 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block155 : Certificate mask good 19840 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block156 : Certificate mask good 19968 128 21 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block157 : Certificate mask good 20096 128 39 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block158 : Certificate mask good 20224 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block159 : Certificate mask good 20352 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block160 : Certificate mask good 20480 128 122 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block161 : Certificate mask good 20608 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block162 : Certificate mask good 20736 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block163 : Certificate mask good 20864 128 86 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block164 : Certificate mask good 20992 128 80 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block165 : Certificate mask good 21120 128 69 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block166 : Certificate mask good 21248 128 121 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block167 : Certificate mask good 21376 128 71 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block168 : Certificate mask good 21504 128 126 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block169 : Certificate mask good 21632 128 117 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block170 : Certificate mask good 21760 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block171 : Certificate mask good 21888 128 77 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block172 : Certificate mask good 22016 128 22 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block173 : Certificate mask good 22144 128 44 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block174 : Certificate mask good 22272 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block175 : Certificate mask good 22400 128 71 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block176 : Certificate mask good 22528 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block177 : Certificate mask good 22656 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block178 : Certificate mask good 22784 128 42 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block179 : Certificate mask good 22912 128 28 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block180 : Certificate mask good 23040 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block181 : Certificate mask good 23168 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block182 : Certificate mask good 23296 128 105 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block183 : Certificate mask good 23424 128 32 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block184 : Certificate mask good 23552 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block185 : Certificate mask good 23680 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block186 : Certificate mask good 23808 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block187 : Certificate mask good 23936 128 69 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block188 : Certificate mask good 24064 128 21 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block189 : Certificate mask good 24192 128 43 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block190 : Certificate mask good 24320 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block191 : Certificate mask good 24448 128 58 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block192 : Certificate mask good 24576 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block193 : Certificate mask good 24704 128 18 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block194 : Certificate mask good 24832 128 44 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block195 : Certificate mask good 24960 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block196 : Certificate mask good 25088 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block197 : Certificate mask good 25216 128 10 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block198 : Certificate mask good 25344 128 98 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block199 : Certificate mask good 25472 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block200 : Certificate mask good 25600 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block201 : Certificate mask good 25728 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block202 : Certificate mask good 25856 128 103 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block203 : Certificate mask good 25984 128 34 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block204 : Certificate mask good 26112 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block205 : Certificate mask good 26240 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block206 : Certificate mask good 26368 128 104 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block207 : Certificate mask good 26496 128 28 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block208 : Certificate mask good 26624 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block209 : Certificate mask good 26752 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block210 : Certificate mask good 26880 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block211 : Certificate mask good 27008 128 16 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block212 : Certificate mask good 27136 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block213 : Certificate mask good 27264 128 10 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block214 : Certificate mask good 27392 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block215 : Certificate mask good 27520 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block216 : Certificate mask good 27648 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block217 : Certificate mask good 27776 128 95 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block218 : Certificate mask good 27904 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block219 : Certificate mask good 28032 128 56 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block220 : Certificate mask good 28160 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block221 : Certificate mask good 28288 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block222 : Certificate mask good 28416 128 105 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block223 : Certificate mask good 28544 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block224 : Certificate mask good 28672 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block225 : Certificate mask good 28800 128 100 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block226 : Certificate mask good 28928 128 126 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block227 : Certificate mask good 29056 128 63 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block228 : Certificate mask good 29184 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block229 : Certificate mask good 29312 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block230 : Certificate mask good 29440 128 125 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block231 : Certificate mask good 29568 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block232 : Certificate mask good 29696 128 127 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block233 : Certificate mask good 29824 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block234 : Certificate mask good 29952 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block235 : Certificate mask good 30080 128 78 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block236 : Certificate mask good 30208 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block237 : Certificate mask good 30336 128 44 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block238 : Certificate mask good 30464 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block239 : Certificate mask good 30592 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block240 : Certificate mask good 30720 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block241 : Certificate mask good 30848 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block242 : Certificate mask good 30976 128 31 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block243 : Certificate mask good 31104 128 31 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block244 : Certificate mask good 31232 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block245 : Certificate mask good 31360 128 23 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block246 : Certificate mask good 31488 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block247 : Certificate mask good 31616 128 29 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block248 : Certificate mask good 31744 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block249 : Certificate mask good 31872 128 99 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block250 : Certificate mask good 32000 128 122 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block251 : Certificate mask good 32128 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block252 : Certificate mask good 32256 128 18 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block253 : Certificate mask good 32384 128 29 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block254 : Certificate mask good 32512 128 120 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block255 : Certificate mask good 32640 128 42 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block256 : Certificate mask good 32768 128 38 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block257 : Certificate mask good 32896 128 36 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block258 : Certificate mask good 33024 128 60 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block259 : Certificate mask good 33152 128 20 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block260 : Certificate mask good 33280 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block261 : Certificate mask good 33408 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block262 : Certificate mask good 33536 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block263 : Certificate mask good 33664 128 32 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block264 : Certificate mask good 33792 128 82 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block265 : Certificate mask good 33920 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block266 : Certificate mask good 34048 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block267 : Certificate mask good 34176 128 50 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block268 : Certificate mask good 34304 128 14 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block269 : Certificate mask good 34432 128 16 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block270 : Certificate mask good 34560 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block271 : Certificate mask good 34688 128 40 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block272 : Certificate mask good 34816 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block273 : Certificate mask good 34944 128 22 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block274 : Certificate mask good 35072 128 46 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block275 : Certificate mask good 35200 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block276 : Certificate mask good 35328 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block277 : Certificate mask good 35456 128 20 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block278 : Certificate mask good 35584 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block279 : Certificate mask good 35712 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block280 : Certificate mask good 35840 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block281 : Certificate mask good 35968 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block282 : Certificate mask good 36096 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block283 : Certificate mask good 36224 128 60 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block284 : Certificate mask good 36352 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block285 : Certificate mask good 36480 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block286 : Certificate mask good 36608 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block287 : Certificate mask good 36736 128 38 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block288 : Certificate mask good 36864 128 110 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block289 : Certificate mask good 36992 128 50 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block290 : Certificate mask good 37120 128 112 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block291 : Certificate mask good 37248 128 48 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block292 : Certificate mask good 37376 128 42 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block293 : Certificate mask good 37504 128 38 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block294 : Certificate mask good 37632 128 98 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block295 : Certificate mask good 37760 128 46 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block296 : Certificate mask good 37888 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block297 : Certificate mask good 38016 128 93 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block298 : Certificate mask good 38144 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block299 : Certificate mask good 38272 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block300 : Certificate mask good 38400 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block301 : Certificate mask good 38528 128 38 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block302 : Certificate mask good 38656 128 96 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block303 : Certificate mask good 38784 128 50 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block304 : Certificate mask good 38912 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block305 : Certificate mask good 39040 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block306 : Certificate mask good 39168 128 36 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block307 : Certificate mask good 39296 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block308 : Certificate mask good 39424 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block309 : Certificate mask good 39552 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block310 : Certificate mask good 39680 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block311 : Certificate mask good 39808 128 28 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block312 : Certificate mask good 39936 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block313 : Certificate mask good 40064 128 95 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block314 : Certificate mask good 40192 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block315 : Certificate mask good 40320 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block316 : Certificate mask good 40448 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block317 : Certificate mask good 40576 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block318 : Certificate mask good 40704 128 96 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block319 : Certificate mask good 40832 128 42 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block320 : Certificate mask good 40960 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block321 : Certificate mask good 41088 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block322 : Certificate mask good 41216 128 40 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block323 : Certificate mask good 41344 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block324 : Certificate mask good 41472 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block325 : Certificate mask good 41600 128 6 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block326 : Certificate mask good 41728 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block327 : Certificate mask good 41856 128 20 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block328 : Certificate mask good 41984 128 70 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block329 : Certificate mask good 42112 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block330 : Certificate mask good 42240 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block331 : Certificate mask good 42368 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block332 : Certificate mask good 42496 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block333 : Certificate mask good 42624 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block334 : Certificate mask good 42752 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block335 : Certificate mask good 42880 128 22 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block336 : Certificate mask good 43008 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block337 : Certificate mask good 43136 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block338 : Certificate mask good 43264 128 14 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block339 : Certificate mask good 43392 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block340 : Certificate mask good 43520 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block341 : Certificate mask good 43648 128 10 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block342 : Certificate mask good 43776 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block343 : Certificate mask good 43904 128 10 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block344 : Certificate mask good 44032 128 112 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block345 : Certificate mask good 44160 128 93 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block346 : Certificate mask good 44288 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block347 : Certificate mask good 44416 128 53 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block348 : Certificate mask good 44544 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block349 : Certificate mask good 44672 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block350 : Certificate mask good 44800 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block351 : Certificate mask good 44928 128 22 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block352 : Certificate mask good 45056 128 118 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block353 : Certificate mask good 45184 128 93 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block354 : Certificate mask good 45312 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block355 : Certificate mask good 45440 128 61 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block356 : Certificate mask good 45568 128 82 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block357 : Certificate mask good 45696 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block358 : Certificate mask good 45824 128 120 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block359 : Certificate mask good 45952 128 57 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block360 : Certificate mask good 46080 128 126 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block361 : Certificate mask good 46208 128 108 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block362 : Certificate mask good 46336 128 122 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block363 : Certificate mask good 46464 128 70 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block364 : Certificate mask good 46592 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block365 : Certificate mask good 46720 128 34 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block366 : Certificate mask good 46848 128 118 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block367 : Certificate mask good 46976 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block368 : Certificate mask good 47104 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block369 : Certificate mask good 47232 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block370 : Certificate mask good 47360 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block371 : Certificate mask good 47488 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block372 : Certificate mask good 47616 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block373 : Certificate mask good 47744 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block374 : Certificate mask good 47872 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block375 : Certificate mask good 48000 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block376 : Certificate mask good 48128 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block377 : Certificate mask good 48256 128 96 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block378 : Certificate mask good 48384 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block379 : Certificate mask good 48512 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block380 : Certificate mask good 48640 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block381 : Certificate mask good 48768 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block382 : Certificate mask good 48896 128 98 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block383 : Certificate mask good 49024 128 42 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block384 : Certificate mask good 49152 128 91 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block385 : Certificate mask good 49280 128 88 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block386 : Certificate mask good 49408 128 103 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block387 : Certificate mask good 49536 128 65 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block388 : Certificate mask good 49664 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block389 : Certificate mask good 49792 128 56 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block390 : Certificate mask good 49920 128 113 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block391 : Certificate mask good 50048 128 61 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block392 : Certificate mask good 50176 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block393 : Certificate mask good 50304 128 93 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block394 : Certificate mask good 50432 128 112 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block395 : Certificate mask good 50560 128 70 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block396 : Certificate mask good 50688 128 14 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block397 : Certificate mask good 50816 128 40 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block398 : Certificate mask good 50944 128 119 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block399 : Certificate mask good 51072 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block400 : Certificate mask good 51200 128 48 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block401 : Certificate mask good 51328 128 48 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block402 : Certificate mask good 51456 128 88 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block403 : Certificate mask good 51584 128 56 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block404 : Certificate mask good 51712 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block405 : Certificate mask good 51840 128 35 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block406 : Certificate mask good 51968 128 106 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block407 : Certificate mask good 52096 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block408 : Certificate mask good 52224 128 116 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block409 : Certificate mask good 52352 128 97 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block410 : Certificate mask good 52480 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block411 : Certificate mask good 52608 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block412 : Certificate mask good 52736 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block413 : Certificate mask good 52864 128 32 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block414 : Certificate mask good 52992 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block415 : Certificate mask good 53120 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block416 : Certificate mask good 53248 128 122 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block417 : Certificate mask good 53376 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block418 : Certificate mask good 53504 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block419 : Certificate mask good 53632 128 86 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block420 : Certificate mask good 53760 128 80 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block421 : Certificate mask good 53888 128 69 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block422 : Certificate mask good 54016 128 121 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block423 : Certificate mask good 54144 128 71 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block424 : Certificate mask good 54272 128 126 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block425 : Certificate mask good 54400 128 117 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block426 : Certificate mask good 54528 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block427 : Certificate mask good 54656 128 77 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block428 : Certificate mask good 54784 128 22 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block429 : Certificate mask good 54912 128 44 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block430 : Certificate mask good 55040 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block431 : Certificate mask good 55168 128 71 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block432 : Certificate mask good 55296 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block433 : Certificate mask good 55424 128 27 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block434 : Certificate mask good 55552 128 34 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block435 : Certificate mask good 55680 128 32 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block436 : Certificate mask good 55808 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block437 : Certificate mask good 55936 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block438 : Certificate mask good 56064 128 105 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block439 : Certificate mask good 56192 128 30 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block440 : Certificate mask good 56320 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block441 : Certificate mask good 56448 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block442 : Certificate mask good 56576 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block443 : Certificate mask good 56704 128 69 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block444 : Certificate mask good 56832 128 10 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block445 : Certificate mask good 56960 128 36 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block446 : Certificate mask good 57088 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block447 : Certificate mask good 57216 128 58 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block448 : Certificate mask good 57344 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block449 : Certificate mask good 57472 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block450 : Certificate mask good 57600 128 40 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block451 : Certificate mask good 57728 128 16 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block452 : Certificate mask good 57856 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block453 : Certificate mask good 57984 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block454 : Certificate mask good 58112 128 98 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block455 : Certificate mask good 58240 128 22 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block456 : Certificate mask good 58368 128 44 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block457 : Certificate mask good 58496 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block458 : Certificate mask good 58624 128 105 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block459 : Certificate mask good 58752 128 28 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block460 : Certificate mask good 58880 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block461 : Certificate mask good 59008 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block462 : Certificate mask good 59136 128 102 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block463 : Certificate mask good 59264 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block464 : Certificate mask good 59392 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block465 : Certificate mask good 59520 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block466 : Certificate mask good 59648 128 18 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block467 : Certificate mask good 59776 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block468 : Certificate mask good 59904 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block469 : Certificate mask good 60032 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block470 : Certificate mask good 60160 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block471 : Certificate mask good 60288 128 8 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block472 : Certificate mask good 60416 128 112 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block473 : Certificate mask good 60544 128 91 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block474 : Certificate mask good 60672 128 114 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block475 : Certificate mask good 60800 128 54 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block476 : Certificate mask good 60928 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block477 : Certificate mask good 61056 128 4 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block478 : Certificate mask good 61184 128 103 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block479 : Certificate mask good 61312 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block480 : Certificate mask good 61440 128 123 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block481 : Certificate mask good 61568 128 100 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block482 : Certificate mask good 61696 128 126 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block483 : Certificate mask good 61824 128 63 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block484 : Certificate mask good 61952 128 94 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block485 : Certificate mask good 62080 128 59 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block486 : Certificate mask good 62208 128 125 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block487 : Certificate mask good 62336 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block488 : Certificate mask good 62464 128 127 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block489 : Certificate mask good 62592 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block490 : Certificate mask good 62720 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block491 : Certificate mask good 62848 128 78 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block492 : Certificate mask good 62976 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block493 : Certificate mask good 63104 128 44 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block494 : Certificate mask good 63232 128 124 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block495 : Certificate mask good 63360 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block496 : Certificate mask good 63488 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block497 : Certificate mask good 63616 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block498 : Certificate mask good 63744 128 32 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block499 : Certificate mask good 63872 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block500 : Certificate mask good 64000 128 0 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block501 : Certificate mask good 64128 128 12 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block502 : Certificate mask good 64256 128 92 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block503 : Certificate mask good 64384 128 28 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block504 : Certificate mask good 64512 128 115 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block505 : Certificate mask good 64640 128 99 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block506 : Certificate mask good 64768 128 122 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block507 : Certificate mask good 64896 128 68 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block508 : Certificate mask good 65024 128 2 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block509 : Certificate mask good 65152 128 14 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block510 : Certificate mask good 65280 128 120 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block511 : Certificate mask good 65408 128 43 := by decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem certificate : Certificate mask good 0 (2 ^ 16) 30841 :=
  (join (join (join (join (join (join (join (join (join block0 block1) (join block2 block3))
              (join (join block4 block5) (join block6 block7)))
            (join (join (join block8 block9) (join block10 block11))
              (join (join block12 block13) (join block14 block15))))
          (join (join (join (join block16 block17) (join block18 block19))
              (join (join block20 block21) (join block22 block23)))
            (join (join (join block24 block25) (join block26 block27))
              (join (join block28 block29) (join block30 block31)))))
        (join (join (join (join (join block32 block33) (join block34 block35))
              (join (join block36 block37) (join block38 block39)))
            (join (join (join block40 block41) (join block42 block43))
              (join (join block44 block45) (join block46 block47))))
          (join (join (join (join block48 block49) (join block50 block51))
              (join (join block52 block53) (join block54 block55)))
            (join (join (join block56 block57) (join block58 block59))
              (join (join block60 block61) (join block62 block63))))))
      (join (join (join (join (join (join block64 block65) (join block66 block67))
              (join (join block68 block69) (join block70 block71)))
            (join (join (join block72 block73) (join block74 block75))
              (join (join block76 block77) (join block78 block79))))
          (join (join (join (join block80 block81) (join block82 block83))
              (join (join block84 block85) (join block86 block87)))
            (join (join (join block88 block89) (join block90 block91))
              (join (join block92 block93) (join block94 block95)))))
        (join (join (join (join (join block96 block97) (join block98 block99))
              (join (join block100 block101) (join block102 block103)))
            (join (join (join block104 block105) (join block106 block107))
              (join (join block108 block109) (join block110 block111))))
          (join (join (join (join block112 block113) (join block114 block115))
              (join (join block116 block117) (join block118 block119)))
            (join (join (join block120 block121) (join block122 block123))
              (join (join block124 block125) (join block126 block127)))))))
    (join (join (join (join (join (join (join block128 block129) (join block130 block131))
              (join (join block132 block133) (join block134 block135)))
            (join (join (join block136 block137) (join block138 block139))
              (join (join block140 block141) (join block142 block143))))
          (join (join (join (join block144 block145) (join block146 block147))
              (join (join block148 block149) (join block150 block151)))
            (join (join (join block152 block153) (join block154 block155))
              (join (join block156 block157) (join block158 block159)))))
        (join (join (join (join (join block160 block161) (join block162 block163))
              (join (join block164 block165) (join block166 block167)))
            (join (join (join block168 block169) (join block170 block171))
              (join (join block172 block173) (join block174 block175))))
          (join (join (join (join block176 block177) (join block178 block179))
              (join (join block180 block181) (join block182 block183)))
            (join (join (join block184 block185) (join block186 block187))
              (join (join block188 block189) (join block190 block191))))))
      (join (join (join (join (join (join block192 block193) (join block194 block195))
              (join (join block196 block197) (join block198 block199)))
            (join (join (join block200 block201) (join block202 block203))
              (join (join block204 block205) (join block206 block207))))
          (join (join (join (join block208 block209) (join block210 block211))
              (join (join block212 block213) (join block214 block215)))
            (join (join (join block216 block217) (join block218 block219))
              (join (join block220 block221) (join block222 block223)))))
        (join (join (join (join (join block224 block225) (join block226 block227))
              (join (join block228 block229) (join block230 block231)))
            (join (join (join block232 block233) (join block234 block235))
              (join (join block236 block237) (join block238 block239))))
          (join (join (join (join block240 block241) (join block242 block243))
              (join (join block244 block245) (join block246 block247)))
            (join (join (join block248 block249) (join block250 block251))
              (join (join block252 block253) (join block254 block255))))))))
  (join (join (join (join (join (join (join (join block256 block257) (join block258 block259))
              (join (join block260 block261) (join block262 block263)))
            (join (join (join block264 block265) (join block266 block267))
              (join (join block268 block269) (join block270 block271))))
          (join (join (join (join block272 block273) (join block274 block275))
              (join (join block276 block277) (join block278 block279)))
            (join (join (join block280 block281) (join block282 block283))
              (join (join block284 block285) (join block286 block287)))))
        (join (join (join (join (join block288 block289) (join block290 block291))
              (join (join block292 block293) (join block294 block295)))
            (join (join (join block296 block297) (join block298 block299))
              (join (join block300 block301) (join block302 block303))))
          (join (join (join (join block304 block305) (join block306 block307))
              (join (join block308 block309) (join block310 block311)))
            (join (join (join block312 block313) (join block314 block315))
              (join (join block316 block317) (join block318 block319))))))
      (join (join (join (join (join (join block320 block321) (join block322 block323))
              (join (join block324 block325) (join block326 block327)))
            (join (join (join block328 block329) (join block330 block331))
              (join (join block332 block333) (join block334 block335))))
          (join (join (join (join block336 block337) (join block338 block339))
              (join (join block340 block341) (join block342 block343)))
            (join (join (join block344 block345) (join block346 block347))
              (join (join block348 block349) (join block350 block351)))))
        (join (join (join (join (join block352 block353) (join block354 block355))
              (join (join block356 block357) (join block358 block359)))
            (join (join (join block360 block361) (join block362 block363))
              (join (join block364 block365) (join block366 block367))))
          (join (join (join (join block368 block369) (join block370 block371))
              (join (join block372 block373) (join block374 block375)))
            (join (join (join block376 block377) (join block378 block379))
              (join (join block380 block381) (join block382 block383)))))))
    (join (join (join (join (join (join (join block384 block385) (join block386 block387))
              (join (join block388 block389) (join block390 block391)))
            (join (join (join block392 block393) (join block394 block395))
              (join (join block396 block397) (join block398 block399))))
          (join (join (join (join block400 block401) (join block402 block403))
              (join (join block404 block405) (join block406 block407)))
            (join (join (join block408 block409) (join block410 block411))
              (join (join block412 block413) (join block414 block415)))))
        (join (join (join (join (join block416 block417) (join block418 block419))
              (join (join block420 block421) (join block422 block423)))
            (join (join (join block424 block425) (join block426 block427))
              (join (join block428 block429) (join block430 block431))))
          (join (join (join (join block432 block433) (join block434 block435))
              (join (join block436 block437) (join block438 block439)))
            (join (join (join block440 block441) (join block442 block443))
              (join (join block444 block445) (join block446 block447))))))
      (join (join (join (join (join (join block448 block449) (join block450 block451))
              (join (join block452 block453) (join block454 block455)))
            (join (join (join block456 block457) (join block458 block459))
              (join (join block460 block461) (join block462 block463))))
          (join (join (join (join block464 block465) (join block466 block467))
              (join (join block468 block469) (join block470 block471)))
            (join (join (join block472 block473) (join block474 block475))
              (join (join block476 block477) (join block478 block479)))))
        (join (join (join (join (join block480 block481) (join block482 block483))
              (join (join block484 block485) (join block486 block487)))
            (join (join (join block488 block489) (join block490 block491))
              (join (join block492 block493) (join block494 block495))))
          (join (join (join (join block496 block497) (join block498 block499))
              (join (join block500 block501) (join block502 block503)))
            (join (join (join block504 block505) (join block506 block507))
              (join (join block508 block509) (join block510 block511)))))))))

private def wordSet : Finset (BitVec 16) := witness 16 mask

private theorem wordSet_card : wordSet.card = 30841 := witness_card certificate

private theorem wordSet_safe (w : BitVec 16) (hw : w ∈ wordSet) (b : Bool) :
    successor w b = w ∨ successor w b ∉ wordSet := witness_safe (good_at certificate) w hw b

theorem indepNum16_lower : 30841 ≤ OMA.S_oeis_a006946.indepNum 16 :=
  DeBruijnProjectModel.indepNum_lower wordSet_safe wordSet_card

end DeBruijnOrder16

namespace DeBruijnSmallLower

open DeBruijnBitCertificate

/- 3-symmetric.json SHA-256: 5c2c5c34ca694578fed8c0068cd8e0e9c2b4e8708daf4817b58d74c938bc9376. -/
private def mask2 : ℕ := 0x9
private def good2 (w : BitVec 2) : Bool := edgeCheck mask2 w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block2_0 : Certificate mask2 good2 0 4 2 := by decide

private theorem certificate2 : Certificate mask2 good2 0 (2 ^ 2) 2 :=
  block2_0

theorem indepNum2_lower : 2 ≤ OMA.S_oeis_a006946.indepNum 2 :=
  DeBruijnProjectModel.indepNum_lower (witness_safe (good_at certificate2))
    (witness_card certificate2)

/- 5-symmetric.json SHA-256: e95858caf52341658b5f035ea657e2b88e1081e93f0504808ec77cac7d117d2d. -/
private def mask4 : ℕ := 0x9c0d
private def good4 (w : BitVec 4) : Bool := edgeCheck mask4 w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block4_0 : Certificate mask4 good4 0 16 7 := by decide

private theorem certificate4 : Certificate mask4 good4 0 (2 ^ 4) 7 :=
  block4_0

theorem indepNum4_lower : 7 ≤ OMA.S_oeis_a006946.indepNum 4 :=
  DeBruijnProjectModel.indepNum_lower (witness_safe (good_at certificate4))
    (witness_card certificate4)

/- 7-symmetric.json SHA-256: ac6127963220b2505d49b5ebe6c4b14d9fa136b85d9d46c056c5bd749cebc494. -/
private def mask6 : ℕ := 0x9c0dff0c0000ff0d
private def good6 (w : BitVec 6) : Bool := edgeCheck mask6 w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block6_0 : Certificate mask6 good6 0 64 28 := by decide

private theorem certificate6 : Certificate mask6 good6 0 (2 ^ 6) 28 :=
  block6_0

theorem indepNum6_lower : 28 ≤ OMA.S_oeis_a006946.indepNum 6 :=
  DeBruijnProjectModel.indepNum_lower (witness_safe (good_at certificate6))
    (witness_card certificate6)

/- 9-symmetric.json SHA-256: 6cedc3b78bac7929bff0673ad93276b29fdc5e81a01d9bc57c589ec4ed189fdf. -/
private def mask8 : ℕ := 0x9c0dfd0c000cfd0dfdfdff0d000cff0c000c000c0000fd0cfdfdff0d0000ff0d
private def good8 (w : BitVec 8) : Bool := edgeCheck mask8 w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block8_0 : Certificate mask8 good8 0 128 49 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block8_1 : Certificate mask8 good8 128 128 65 := by decide

private theorem certificate8 : Certificate mask8 good8 0 (2 ^ 8) 114 :=
  (join block8_0 block8_1)

theorem indepNum8_lower : 114 ≤ OMA.S_oeis_a006946.indepNum 8 :=
  DeBruijnProjectModel.indepNum_lower (witness_safe (good_at certificate8))
    (witness_card certificate8)

/- 11-symmetric.json SHA-256: 0f278a8fe80eb823a79f434d0ab5a9f1826a8b1f0218d53dcfedd5a02dcf63aa. -/
private def mask10 : ℕ := 0xb0ff0000fdfffbff000c000000300000f0ff3000fffffbfff0bff0f0b8bfbbbb00ff0000f0fffaff000000000030000000ff300000ff00ff303f30003030303030ff0000fdfffbff00bf000000330000f0ff3000fffffbfff0bff0f0b8bfbbbbb0ff0000f0fffaff30bf00003033000030ff3000b0ffbaffb0bf300030bfb039
private def good10 (w : BitVec 10) : Bool := edgeCheck mask10 w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10_0 : Certificate mask10 good10 0 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10_1 : Certificate mask10 good10 128 128 52 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10_2 : Certificate mask10 good10 256 128 87 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10_3 : Certificate mask10 good10 384 128 51 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10_4 : Certificate mask10 good10 512 128 44 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10_5 : Certificate mask10 good10 640 128 36 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10_6 : Certificate mask10 good10 768 128 87 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block10_7 : Certificate mask10 good10 896 128 45 := by decide

private theorem certificate10 : Certificate mask10 good10 0 (2 ^ 10) 466 :=
  (join (join (join block10_0 block10_1) (join block10_2 block10_3))
  (join (join block10_4 block10_5) (join block10_6 block10_7)))

theorem indepNum10_lower : 466 ≤ OMA.S_oeis_a006946.indepNum 10 :=
  DeBruijnProjectModel.indepNum_lower (witness_safe (good_at certificate10))
    (witness_card certificate10)

/- 13-symmetric.json SHA-256: 0b23ef2c9cc31db457cafc2cdc07ab32cb1a5d51d93c6346d319bfea1beb0003. -/
private def mask12 : ℕ := 0xb0ff0000fffffaff0000000000330000f2fffab6ffffbeffb0fff0f0ffffffff00f30000003330c3000000003003000030ff000000ff00ff0000000000000000b6ff0000ffffbbff30bf000030bb0030f6fff0fefffffeffb0ffb4f0fefffffff0ff0000befffeff30bf000030bb0000f0fff2f0fffffeffffffb0b0bffffeff30c30000ffffbfff0000000030300000f0ff3000fbffbefff0ff3030befff0ff00c3000000ff0003000000000003000030ff000030cf00ff000300000000000000ff0000ffffbaff3003000000030000f0ff3000ffffbeffb0ff3030bffffeff00ff000000f300ff00000000000300000000000030ff30ff300000000003000030ff0000fffffaff0000000030000000f2fffab6ffffbeffb0fff0f0ffffffff00ff0000b0ffb0fb003000003003000000ff0000b0ffb0ff3003000000330000b6ff0000ffffbbff30bf000030bb0030f6fff0fefffffeffb0ffb4f0fefffffff0ff0000befffeff30bf000030bb0000f0fff2f0fffffeffffffb0b0bffffeffb0ff0000ffffbfff0000000030330000f0ff3030fbffbefff0ff3030befffaff00ff0000b0ffb0fb000000003003000030ff0000b0ffb0ff300000000003000030ff0000ffffbaff30bb000030bb0000f0ff3030ffffbeffb0ff3030bffffeffb0ff0000b0ffb0ff30bb000030bb000030ff3030b0ffb0ffb0bb303030bbb039
private def good12 (w : BitVec 12) : Bool := edgeCheck mask12 w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_0 : Certificate mask12 good12 0 128 64 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_1 : Certificate mask12 good12 128 128 49 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_2 : Certificate mask12 good12 256 128 91 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_3 : Certificate mask12 good12 384 128 55 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_4 : Certificate mask12 good12 512 128 36 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_5 : Certificate mask12 good12 640 128 33 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_6 : Certificate mask12 good12 768 128 89 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_7 : Certificate mask12 good12 896 128 48 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_8 : Certificate mask12 good12 1024 128 104 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_9 : Certificate mask12 good12 1152 128 58 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_10 : Certificate mask12 good12 1280 128 106 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_11 : Certificate mask12 good12 1408 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_12 : Certificate mask12 good12 1536 128 38 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_13 : Certificate mask12 good12 1664 128 35 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_14 : Certificate mask12 good12 1792 128 105 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_15 : Certificate mask12 good12 1920 128 42 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_16 : Certificate mask12 good12 2048 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_17 : Certificate mask12 good12 2176 128 24 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_18 : Certificate mask12 good12 2304 128 89 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_19 : Certificate mask12 good12 2432 128 43 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_20 : Certificate mask12 good12 2560 128 28 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_21 : Certificate mask12 good12 2688 128 16 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_22 : Certificate mask12 good12 2816 128 85 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_23 : Certificate mask12 good12 2944 128 41 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_24 : Certificate mask12 good12 3072 128 104 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_25 : Certificate mask12 good12 3200 128 58 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_26 : Certificate mask12 good12 3328 128 106 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_27 : Certificate mask12 good12 3456 128 62 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_28 : Certificate mask12 good12 3584 128 26 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_29 : Certificate mask12 good12 3712 128 20 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_30 : Certificate mask12 good12 3840 128 105 := by decide
set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem block12_31 : Certificate mask12 good12 3968 128 45 := by decide

private theorem certificate12 : Certificate mask12 good12 0 (2 ^ 12) 1891 :=
  (join (join (join (join (join block12_0 block12_1) (join block12_2 block12_3))
      (join (join block12_4 block12_5) (join block12_6 block12_7)))
    (join (join (join block12_8 block12_9) (join block12_10 block12_11))
      (join (join block12_12 block12_13) (join block12_14 block12_15))))
  (join (join (join (join block12_16 block12_17) (join block12_18 block12_19))
      (join (join block12_20 block12_21) (join block12_22 block12_23)))
    (join (join (join block12_24 block12_25) (join block12_26 block12_27))
      (join (join block12_28 block12_29) (join block12_30 block12_31)))))

theorem indepNum12_lower : 1891 ≤ OMA.S_oeis_a006946.indepNum 12 :=
  DeBruijnProjectModel.indepNum_lower (witness_safe (good_at certificate12))
    (witness_card certificate12)

end DeBruijnSmallLower

/- Order 18 bit mask from the successive-XOR projection of the order 19 witness.
SHA-256 of the enumerated order 19 vertex list: 99419e800311d53639bb3de9f543aa249d9464b02234897481220b3b58b7d6df. -/
namespace DeBruijnOrder18

open DeBruijnBitCertificate

private def mask : ℕ := 0xb0ff0000ffffffff0000000000000000fffffaffffffffffffffffffffffffff0000000000330000000000000000000000000000000000000000000000000000fbfffbfbfffffffffcff0000fbfff6fffffffbfffffffffffffffffffffffffffafffebffffffffffafffdb2fffffffffffffffffffffffffffffbffffffffff00300000003000300000000000000000000f0000ffffffff0030000000c3000000000000003000000000000000000000000000000000000000000000000000000033000000033000000000000000000000330000000c30f300000000000000000000000000000000000000000000000000000000003000000000000000000000fbff2000ffffffffffbf0000b2b10000ffffffffffffffffffffffffffffffffb2ffa000ffffffff0000000000000000bbbf2000fffff0bfbaff0000f2ff0000fefffebffffffffffaffb0bebbfffffffffffffffffffffffffffffffffffffffffffebffffffffffefffbfffffffffffffffffffffffffffffffffffffffffffeffb030ffffffffb8ff9e00b0fababffffffffbfffffffffffffeffffffffffbcff3000fbffffffbeff0000b0b00000baffbfaafbffffffbaffffbafbfffffffbffffbffffffffffbfff0f9faffffbffffff6ffffffffffffffffffffffffffffffbeafffffffffbfffb0bebcfffebefffffafffffffffffffffabbffffffff00300000f3ffffff000000000000000000003000ffffffff30f330fcffffffff000000000000000000000000000000000000000000000000000000000000000030f3000033ffffff0000000000000000ffffffffffffffffbbfff8ffffffffff30303000f3ffffff0000000000ff300030330000ffffffff00f30000ffffffff000300000003300000000000000000000033000030ff300330300000000000000000000000000000000000000000000000000000000000000000000000000000000000000003300000000000000000000003000000300000000000000000000000000000000000000000000000000000000000000000000000000000000000000003000030fff0ff0000000000000000303f00003c03ffff30ff0033303330000000000000000030000000000000000000000000000300000000000000000000300f0000f0ffffff003000000000000030030000ffffffff30ff30ffffffffff3033000030003333003000000000000030330000000030330030000000000000003000000000300000000000000000000030000000ff003c00330000000030000000000000c30000000000000000000000000000000000000000000000000000000000003003330000000000000000003000000030ff3003300f0000000330030000000000330000000000000000000000000000003330300000000000000000f0ff0000ffffffff0030000000000000ffffffffffffffffffffffffffffffff30ff0000b0ffffbb0000000000000000303c0000303f00000000000000000000fafffbfbfffffffffeff0000f8fffafffbfffffffffffffffffffffffffffffffffff8bfffffffffffffffbfffffffffffffffffffffffffffffffffffffffffb0ff0000bfffffff3030000000000000f8ffb8bfffffffffffffbafffeffffff0000000000000000000000000000000030300000003f0000000000000000000030ff0000b0ffffbb003000000000000030ff0000b0ffffff30ff000030ff3030b0ff0000bafffbff0000000000000000b0ff0000b8fffbff0000000000000000baffb620fffffffff0ff0000b0bab0f0fffffffffffffffffbffffffffffffffb9fff000fffffffff0ff0000b0f4b9b0b0ffb0aefffffbfffdffb0b3f0fffdf0ffffffebffffffffbdfffafebbffffbffffffffffffffffffffffffffffffffffcfff0affffffffffffff0f2fffffffffffffffffffffffffffffafffffffffff9ffe008fffffffffabf0000b0bfb8bffbffffffffffffffffffbfffffffffffbcff3200fbfffffff8ff2030b0ff9030bafffbaefbffffffbefffebbfbfffbfff8ffb0b0ffffffffbeffbaf0beffbbfdfbfff7fffffffffffffffffffffffffffffff0ffffffffffbefff0fcfcbffbbffafffffffffffffffffffebffffffffff2ff6800ffffffff0033000000000000fdfff5bbfffffffffffff9ffffffffffb0ff2000bafffffb0000000000000000303c0000303f0000b0ff2000b0fffab0bafff7ebffffffffb0ffb0b0bbfbf0b9fffffffffffffffffdfffbfffffffffffbfff0fbffffffffb2fff0a0fffffffffffff6ffffffffffffffb9ffffffffffb0ff2000fbffffff0030000000000000b8fff0baffffffffffffbdfffaffffffb0ff2000f0ffffbf0000000000000000303c0000303f00000000000000000000b0ffb0a0fffffffbb0bfe5b1b0b0b0b0feffb0befbfffffff9fffbfffbfffffbb0fff0f0faffffffb0fff0e1b0bbf0b0b8fff0aabcfffbffb8fff0aab8fff8bbb0ff0000fffffffff0ff0000b0b00000ffffb0ffffffffffffffbaffffffffffb0ff0000b0ffffffa0b00000b0b00000b0ff0000f0ff0000b0ff0000b0bf0000befff5befffffffffdff00b0f6bbf1f6fbfffffffffffffffbfffffffffffffffeffb5ffffffffffb0fff0b7fffffffff8fff0bfffffffffffffffbffffffffff0ff0000ffffffffb0ff0000b0f00000fbfff3bbffffffffffffbffffbffffffb0ff0000f0fffffff0b00000b0b00000b0ff0000f0ff0000b0ff0000b0ff0000f0ffb0b0fbffffffb0ff00e0b0f0b0b0fdffbbfefffffffffffffcfffffffffff0ffb0a0bfffffffb0ffb0a0b0f0b0b0bfffbabbfffffffffbffb8bbffffffff00ff0000ffffffff0000000000000000fefff0fefffffffffffffeffffffffff0000000000000000000000000000000000000000000000000000000000000000f0ff0000ffffffff30ff000000003030fffffffffffffffffbfffffffffffffff0fff00ffffffffff0fff000ffffffffbafffafefffffffffeffbeebffffffff0033000000300030000000000000000000030000ffffffff003f000000330000003000000000000000000000000000000000000000000000000000000000000000000000003f3000000000000000000000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000030ff0000ffffffff3000000000000000f0fff0fefffffffffbffffffffffffff003f0000303f3000000000000000000000000000303300000003000000000000f8ffb0eaffffffffbaffb3ffbabbffbafffffffffffffffffffffffffffffffff0fff00ffffffffff0fff000fffffffffffffbfefffffffffffffaefffffffffb0ff0000ffffffff30bf000000003030bafff0fefffffffffbffbbffffffffffb0ff0000ffffffff30bf000000000000b0ff0000ffffffffb0ff0000b0fff0ff30ff0000fbffffff3033000000300000fbffbffffffffffffbfffaffffffffff30ff0000ffffffff303f000000300000faffb2bafffffffffbfffaafffffffff3033000030c3f3ff000000000000000000ff0000ffffffff30ff303330ff00ff0000000000000000000000000000000000300000000000000000000000000000303c000000ffffff000000000000000000ff0000ffffffff30ff00cf303c30ff30ff000030ff33030000000000300000000c000030ff30f000ff0000000c00ff00000000000003300000000000000000300c00000033000330300000000030000000000000000000000000000000000000000000000000000000000000000000000f000000ff330000000000000000000000000000ff00f300000000000000000000000000000000000000000000000000000000003300000000000000000000003c000003ffff3f000000000000000000333000ffffffff30ff3000303f30000030000000000000000000000000000000000000300000000000000000000000300f0000f0f3ffff0030000000000000003f0000f3fff0ff30ff00003cfff0ff3033000000303303003000000000000030030000000330300030000000300000003f000030ff30ff000000000000000030030000303300ff300300003030000c0030000000c000000000000000000000000000000000000000000000000000000000000000ff000000000000000000003003000000ff000f000f300000303000003300000000000000000000000000000000000000033000000000000000000000f30000c33fffff0000000000000000fbfff0f0ffffffffffffffffffffffff000c000000cc3030000000000000000000000000003c0000000000000000000030ff0000f3ffffff3033000000000030fffffbfffffffffffffffffffffffffff0fff00ffffffffff0fff000ffffffff30ff0000f3ffffff30ff0000003330ff3033000000c00330000000000000000030ff000030ff30ff3030003000ff303c00000000000000000000000000000000000c00000030000000000000000000000030000000ff0030000000000000000030f3000000ff33ff00000000000000000000000000c30000000000000000000000000000303c0000000000000000000030ff0000f3ffffff0030000000000000fffff0fbffffffffffffffffffffffff303f000000ff3033000000000000000000000000300c0000003300000000000030ff0000f3ffffff00ff000000003000fffffffffffffffffbfffffffffffffff0fff00ffffffffff0fff000fffffffffbfffbfbfffffffffffffaffffffffff30ff000030ff33ff000000000000003030ff300003cc30fc30ff30ff30ff30ff0003000030ff30030030000000000000003c000000300000003000000000003030ff000000ff00ff003300000000000030ff000000ff03fc30ff303000ff30ff303f000000ff3333300f000000300000303f000000ff3333303f0000003f303030ff0000ffffffff000000000000000000ff0000ffffffff30ff30ffffffffff0000000030ff000000000000000000000000000030330000000000000000000030ff0000ffffffff30ff00000000000033ff30ffffffffff30ff30ffffffffff30ff0000ffffffff00ff0000ffffffff30ff0000ffffffff30ff3000ffffffff3003000000cc30030000000000000000000c0000ffff30ff00c3303000fc00c300300000000000000000000000000000003000000000000000000000000000000003000030cc0000000000000000000030ff000000ff30c00000000000000000003f000000ff300000000000000000000000000000003000000000000000000000ff0000ffffffff000000000000000030ff0000ffffffff30ff00ffffffffff0030000000f0303000000000000000000000000030000000003000000000000030ff0000ffffffff00ff00000000000000ff30ffffffffff30ff30ffffffffff30ff0000ffffffff00ff0000ffffffff30ff0000ffffffff30ff0000ffffffff00ff000030ff30ff003000000000000030ff0000ffff03ff30ff00ff30ff30ff000c000030300003000000000000000000000000000f0000000000000000000000ff000030ff33ff300000000000000030ff000030ff33ff30ff00ff30ff30ff3000000030333030000000000000000000300000303f30300000000000000000f0ff0000ffffffff0000000000000000fffffaffffffffffffffffffffffffff0003000000ff0003000000000000000000000000000300000000000000000000fafffbfbfffffffffcff0000f8fbf0ffffffffffffffffffffffffffffffffffffffffbffffffffff8fffebbffffffffffffffffffffffffffffffffffffffff00ff0000ffffffff000000000000000030ff0000ffffffffb9ffbcfb30ff30ff000000000000000000000000000000000030000000000000000000000000000000ff000000ffff00000000000000000000ff000000ffffff00000000000000003033000000330003000000000000000000030000300303300000000000000000f8ff2000ffffffffbcff0000b0b00000ffffffffffffffffffffffffffffffffb1ffad20ffffffff0000000000000000f0bf2000b6ffb0bab8ff0000b0ff0000fefff0bafffffffffffff0fefbfffbbffffffffffffffffffbfffbfffffffffffffff0fffffffffffdfffebbfffffffffbfffffffffffffffffffffffffffffffffffdbaffffffffbfff0000b0bfb9befffffefffffffffffbfffeffffffffffbafffe30fbfffffffcbf00fdb0b00000baffbfbbfffffffffaffbffffbfffbfffffff3bffffffffff5bfafb0f8fffafffffffffffffffffffffffffffffffffffffff7ffffffffffffffbeffbefef9bffafffbfffffffffffffffffbffffffffb0ff0000ffffffff0000000000000000b0fff00bfffffffffdffffffffffffff003f000000ff0003000000000000000000300000000000000000000000000000f0ffb000fbffffffb0ff0000b0b0b0f0fffffffffffffffffbffbaffffffffffb0ffb00fffffffffb0fff000f0fff0ffb0fff0a0fffffffff0ffb000ffffffff003f000030ff033300000000000000003033000030f000003033303000003033000000000000000000000000000000000000000000000000000000000000000000ff000000ffff00000000000000000000ff000000ffffff0000000000000000000000000030000300000000000000000000000000330300000000000000000030ff0000ffffffff000000000000000030ff3000ffffffffbfffbbff30ff30333033000000f3000300000000000000000030000030300000000000000000000030ff0000ffffffff000000000000000030ff3000fffffffffdffbfffffffffff30bf0000bafffbbf000000000000000030bf0000faffbbbb30ff000000bf000030ff0000f9ffffff003000000000000030ff3000fffffffff0ffb0ffb8fffdff003000003000000000000000000000000030000000330000000000000000000030ff0000b9ffffff000000000000000030ff3000fbfffffff0ffb0ffb0fff0ff0033000030f33033000000000000000000300000003333000000000000000000f0ff0000ffffffff3033000000300000fffff0fbffffffffffffffffffffffffb0ff0000b0ffffbf0000000000000000303c0000303f0000b0bf0000b0ff0000fbfff7b2fffffffffeff0000f8fbf9b8fffffffffffffffffffffffffffffffffffff0bffffffffffefffbbbfffffffffffffffffffffffffffffffffffffffff0ff0000b9ffffff3033000000000000bcfffefbfffffffffbffffbbfeffffffb0ff0000f0ffffbb0000000000000000303c0000303f0000303f0000303f0000b0ff0000f8ffffffb0bb0000b0b00000b0ff0000baffffffb0ff0000f0fff0b0b0ff0000b8ffbbffb0ff0000a0b00000b0ff0000bdffbffff0bf0000b0ff0000f6ffffa8ffffffffbeff0ea7f0f0b0b0fffff9ffffffffffffffffffffffffffb0fff008fffffffffcff00b0bdb7b9f0f0ffb0e1f7fff3beb9ffb1a3f0ffb3bbffffffbffffffffff9fffffeffffffbffffffffffffffffffffffffffffffffffffff7effffffffffffffff2fffffffffffffffbffffffffffffffffffffffffbbff2500ffffffffbdff0000f0b0b8bffefffffbffffffffffffffffffffffffbfffbb0bfbfffffffbff0000b2b10030bfffffbefffffffffeffffbafffffbfffeffbcfafffffffffcffbdfefefff0bafffff6bffffffffffffffffffffffffffdfffcfefffffffffffff0b0fcfffff0ffffbfffffffffffffffffaefffffffff0ff2006ffffffff0030000000000000bffffcfbfffffffffffffdffffffffffb0ff6000f0ffffff0000000000000000303c0000303f0000b0ffa000b0fffcb2faffb0a0ffffffffffffbffefbbfb0fbfffffffffffffffffffffefffffffffff0fffdfffffffffff0fff0b9fffffffffffff6ffffffffffffffffffffffffffb0ff6100fdffffff0030000000000000fefff0bafffffffffffffebffeffffffbcff2000fdffffff0000000000000000303c0000303f00000000000000300000b0ffb0a0fdffffffbbff30ffb0b0b5b0befff0beffffffffbdffffffffffffffb0ffbaa0bffffbffb0bfb3a0b0f1f0b0b9ffb0aabaffbbbfb8ffb0aab8fffabbf2ff2000ffffffffb0ff0000b0b00000fcfffdfffffffffffdffb8ffffffffffb0ff3000b0fffffff0f00000f0f00000b0ff0000b0ff0000f0ff0000b0ff0000f8fff0f0ffffffffbfff00f0f0ffbdbcfbfffffffffffffffbfffeffffffffffbffffafbffffffffbdffbffffffffffffbfff0ffffffffffffffffbffffffffff2ff2002ffffffffbfff0000b0b50000fefffdfffffffffffffffeffffffffffb0ff20a0fffffffff9b80000b0f00000b8ff0000f0ff0000b0ff0000b0ff0000f0ffb0b0fffffffff0ff0cb0f4ffb0b2bdffbfbffffffffffffffefffffffffff3fffff0fffffffffaffeca0b0f0f0f0ffffb0bbfffffffffffffefffffffabfb0ff0000ffffffff0030000000000000fffff8ffffffffffffffffffffffffff0030000000ff0033000000000000000000000000000000000000000000000000f0ffb000ffffffffb0ff0000f0bef0f0fffffbfffffffffffbfffffffffffffff0fff00ffffffffff0fff000fffffffffffffaffffffffffffffffffffffffffb0ff0000bfffffff0030000000000000b0ff0000ffffffffb9ffbdbbb0fff0ff000000000030000000000000000000000000000000000000000000000000000000ff000000ffff00000000000000000000ff000000ffffff0000000000000000b0bf0000baffbbbb0030000000000000b0bf0000feffffffb0bf0000b0ff0000f0ff0000ffffffffb0bf0000b0b00000fffffbfffffffffffffffffffffffffff0ff0000fbffffff00000000b0b00000b0be0000f0fff0baf0ff0000b0bf0000bcffb1faffffffffbaffb0aebfbffbbbfffffffffffffffffffffffffffffffff0fff00ffffffffff0fff000fffffffffefffabffffffffffffffefbffffffffb0ff0000ffffffffb0bf0000b0b0b0fbfffff2fffffffffffffffafffffffffff0ff0000fbffffffb0ff0000b0b00000fbfffeaefffffffffaffbbbefeffbffff0ffb000fffffffff0ff0000f0f0b0f0fefff6bffffffffffffffffffffffffff0fff000fffffffff0fff000f0f0b0f0fbfffbfbffffffffffffbfffffffffffb0ff0000ffffffff0030000000000000b0ffb00bffffffffffffb8ffffffffff0000000000ff0030000000000000000000000000000000000000000000000000b0ffb000ffffffffb0bf0000f0bef0b0fbfffbffffffffffffffffffffffffffb0ffb00fffffffffb0ffb000f0ffb0fff0ffb0a0ffffffffb0fff0baffffffffb0ff0000b9ffffff0030000000000000f0ff0000bfffffffb0bfb0bbb0fff0bf000000000000000000000000000000000030000000000000000000000000000000ff000000ffff00000000000000000000ff000000ffffff00000000000000000030000000300030000000000000000000000000003300000000000000000000b0ff0000ffffffffb0ff0000b0f00000f0ffb00ffffffffffbfffffff0fff0ffb0bf0000b0ffbbbb00000000b0b00000f0be0000b0bf0000b0bf0000b0bf0000b0ffb000fbffffffb0ff0000b0bab0a0b0fff0aefffffffffbffbefffffffffff0bfb00ebffffbffb0bfb000b0fbf0faf0bff0b0bffffffbf0bff0eaf0fff0ffb0ff0000fcffffffb0bf0000b0b00000b0ffb000ffffffffb0ffb0ffb8ffb8ffb0bf0000b0ffbbbbb0b00000b0f00000b0fe0000b0bf0000b0bf0000f0ff0000b0ff0000bbffffffb0bb0000b0b00000b0ffb000ffffffffb0ffb0fff0fff0ffb0ff0000baffbbffb0bf0000f0b00000b0bfb000b9fffbffb0fff000b0ffb0bab0ff0000ffffffff0000000000000000fffffffffffffffffffffbffffffffff30ff0000b0ffffbb0000000000000000303c0000303f00000000000000000000f0fff000fbffffffb0ff0000f0fbf0b0fffffffffffffffffffffffffffffffff0fff00ffffffffff0fff000fffffffffffffeffffffffffffffffbfffffffffb0ff0000fbffffff0000000000000000f0ff0000ffffffffbdffb9bfbafff9ff30300000303c00000000000000000000303c0000303f00000000000000000000b0ff0000bafffffb0000000000000000b0ff0000f9ffffff0000000000000000b0ff0000f0ffffbf0000000000000000b0ff0000f0fffbbb0000000000000000b0ff0000ffffffffb0ff0000f0b00000fffffbfbffffffffffffffffffffffffb0ff0000fbffffff00000000b0f00000f0ff0000b0bff0baf0ff0000b0bf0000f0fff00bffffffffb0fff000fefffbbbfffffffffffffffffffffffffffffffff0fff00ffffffffff0fff000fffffffffffffbeffffffffffbfffbfffffffffff0ff0000fbfffffff0ff0000b0b0b0bbbeffb6fffffffffffffffbffffffffffb0ff0000fbfffffff0ff0000b0b00000baffb2aafbffffffbbffbafafbffbbfff0ffb000fbfffffff0ff0000b0f0b0b0bbffbffefffffffffffffbfffbfffffff0fff000fffffffff0ffa000b0f0b0b0faffb6fbffffffffffffbeffffffffffb0ff0000ffffffff0000000000000000f8fff0afffffffffbffffbffffffffff30ff0000b0fffbbb0000000000000000303c0000303f00000000000000000000f0fff000fbfffffff0ff0000b0fbf0f0fffffbfffffffffffffffcffffffffffb0ffb00fffffffffb0fff000fffffffff8ffb0bfffffffffb8fff0bfffffffffb0ff0000bbffffff0000000000000000f0ff0000fffffffffbffbdfbfcffbdff30bf000030ff00000000000000000000303c0000303f0000000000000000000030ff0000b8ffffbb000000000000000030ff0000b8ffffff000000000000000030ff0000faffbbbf000000000000000030ff0000b9fffbbf0000000000000000f0ff0000ffffffffb0bf0000f0b00000f8fff0abfffffffffbfffaffffffffffb0ff0000b0ffffff00000000b0b00000b0bf0000f0ff0000b0bf0000b0bf0000f0ffb000ffffffffb0ff0000f0fbf0b0f9fffafffffffffffffffbfffffffffff0ffb00bffffffffb0fff000fffffffff8fff0fffffffffff8fff0abffffffffb0ff0000ffffffffb0bf0000b0b00000f0ffb000ffffffffbdfff9ffffffbfffb0ff0000f0ffffffb0b00000b0b00000b0fe0000b0ff0000b0bf0000b0ff0000f0ffb000ffffffffb0ff0000b0b0a0b0f0ffb000fffffffffbffb8fffffffbffb0ffb000ffffffffb0ff0000b0f0b0b0b0ffb000ffffffffb0ffb000b0ffb0fb00ff0000ffffffff0000000000000000fffff2ffffffffffffffffffffffffff0000000000330000000000000000000000000000000000000000000000000000f8fff0f0fffffffff8ff0000fafff0f0fffffffffffffffffffffffffffffffffafffdbffffffffffafff0a0fffffffffffffbfffffffffffffffbffffffffff00330000003000300000000000000000000f0000ffffffff003f003000ff0000000000000000000000000000000000000000000000000000000000000000000000000000000030000000000000000000003f00000003303000000000000000000000000000000000000000000000000000000000000000000000000000000000b0ff0000ffffffff0000000000000000fffffbffffffffffffffffffffffffffb0ff0000ffffffff0000000000000000303c0000300f0030f0ff0000b0ff0000feffb0fafffffffffbfff0febbfffbbffffffffffffffffffbfffbfffffffffff9fff0bffffffffffdfffabefffffffffafffffffffffffffffffbfffffffffffcff0000ffffffffb8ff00000000b8befffffffbffffffffffffffffffffffffb8ff0000ffffffffb8bf000000000000baffffbbfbffffffbaffbffbffffffffb0fff0b0fffffffff0bfa0b0b0f0b0b0fffffbfffffffffffffffffffbffffffb0ffb0a0ffffffffb0ffe0a0b0b0b0b0fbfffefffffffffffeffbbffffffffff003f0000f3ffffff0000000000000000300f0000ffffffff30ff30ffffffffff000000000000000000000000000000000000000000000000000000000000000030fc0000330cf3ff0000000000000000fffffffffffffffffffff9ffffffffff00ff3000f3ffffff30c3000030ff3033303f0000ffffffff30ff0000ffffffff0003000000ff303300000000000000000000000000ff0003003000000030300000000000000000000000000000000000003000000030000000000000000000000000000000ff00000000000000000000000c0000000330300000000000000000003000000000000000000000000000000000000000000000000000000000000000000000000c3033000000000000000030000000ffffffff30ff3000303c30030000000000030000000000000000000000300000000300000000000000000000303300000003f0ff0030000000000000000f3000ffff000c30ff30ffffffffff30330000300030300000000000000000003300003000000000300000003000000000000000f03000000000000000000000cc3000330030ff003f00000033000000000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000000000000003003000030030003003c3000003300000030000000000000000000000000000000000030000000000000000030ff0000ffffffff0000000000000000fffffeffffffffffffffffffffffffff30ff000000ffff300000000000000000000c0000000000000000000000000000fbfff000fffffffffeff0000f8fff0b0fbfffffffffffffffbfffffffffffffffffff0bffffffffffffffbf0fffffffffffffeffffffffffffffffffffffffff00ff000030ffffff003000000000000030ff0000ffffffff30ff30bf30ff00ff000000000000000000000000000000000030000030330000000000000000000030ff000030ffff00000000000000000030ff000000ffffff00ff000000ff000030ff000000ff33ff000000000000000000ff000030ffbbbb0000000000000000f0ffb000ffffffffb0ff0000b0b0b0b0fffffafffffffffffbffffffffffffffb0ffb000ffffffffb0bf0000b0b0b0b0f0fff0e0b0ffb0fff0fff0e0f0fff0b0fffff7eafffffffffbfffbfefbfffffffffffffffffffffffffffffffffffffffffff3fffffffffffdfff6f7fffffffffffffffbfffffffffffffffeffffffffb9ff0000ffffffffb9bf00000000b8fffffffffbffffffffffffffffffffffffffff0000fbfffffff8ff000000000000bfffffaefbffffffbeffbffbfbfffffffbfff0b0fffffffff8fff0b0b0b0b0b0fafff2fffffffffffffffffffbfffffffbfff0b0ffffffffbafff0e0f0f0b0f0feffbefbfffffffffeffffbeffffffffb0ff0000ffffffff0000000000000000fdffb0fffffffffffdffbbffffffffffb0ff0000f0fffffb00000000000000003000000030300000b0ff0000b0fff0b0f0ffb0a0ffffffffb0ff00a0f0bfb0b0fffffbffffffffffbbffffffffffffffb0fff0afffffffffb0fff0a0ffffffffbafff6bfffffffffb9fffdfaffffffffb0ff0000f9ffffff0000000000000000b9fff0beffffffffb9ffbcfbfefffbffb0ff0000b0ffffff0000000000000000000c0000300000000000000000000000b0ff3000f9ffffff3033000000303000ffffb7bafbffffffbbffbebbfbffbfffb0ff3000bbffffff0033000030303030b0ff0000faffffbfb0ff3000b8fffabbb0ff0000ffffffff003c000000000000f8ffb0fbfffffffff9ffbffffffffffff0ff0000b0ffffff000000000000000000ff000030ff0000303f0000000c0000b0ffb0f0fffffffff0ff00b0f0fbb0f0ffffbefffffffffffbffffffffffffffb0ffb0afffffffffb0fff0b0fffffffffcfff2eefffffffffeffb9faffffffffb0ff0000fbffffff303c000000000000f8fffffbffffffffbffff9fffffffbffb0ff0000f0ffffff003000000000000000ff000030ff000030ff000000ff0000f0ffb0b0fbffffffb0ff00a0b0b0b0b0fafffbfeffffffffb9ffbbfffffffbffb0ffb0a0ffffffffb0ffa0a0b0f0b0f0bcffbabaffffffffb8ffb8bbfcfffafb00ff0000ffffffff0000000000000000f0fff0f0fffffffffffff0ffffffffff0000000000ff003000000000000000000000000000000000000000000000000030ff0000ffffffff30ff000000003000fbfffbfffffffffffbfffffffffffffff0fff00ffffffffff0fff000ffffffff30ff3000ffffffff30ff0000ffffffff0030000000c030f3000000000000000000030000ffffffff003f0030003c303f00000000000000000000000000000000000000000000000000000000000000000000000000ff3000000000000000000000030000003030300000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0000ffffffff303c000000000000f0fff0f0fffffffffffffeffffffffff300f00000003003000000000000000000030000000003030000300000000000030ff0000ffffffff00ff000000003030fffffffffffffffffffffffffffffffff0fff00ffffffffff0fff000fffffffff0fff000fffffffff0fff000ffffffff30ff0000ffffffff003f00000000000030ff3030ffffffff30ff30ffffffffff30ff0000ffffffff303300000000000030ff0000ffffffff00ff000000ff30ff30ff0000fbffffff303f00003030000030ff0000ffffffff33ff30ffffffffff30ff0000ffffffff300c00003000000000ff3000ffffffff30ff0000ffffffff00c300000000333f000000000000000030030000ff0333c000ff00ff30ff30ff00000000003c000000000000000000000000000000000000000000000000000030ff000000ffff3f0000000000000000000f0000ffff30ff300c30c0303c00ff00ff000030ff03fc00c0000000f03003303c000030fc33f000ff000030f0303000000000000030000000000000000000003c000000000003000000000000300000000000000000000000000000000000000000000000000000000000000000000000000000c00300000000000000000000000000000000f30000000000000000000000000000003000000000000000000000000000000000000000000000000030300000f3ccffff0000000000000000300c0000ffffffff00ff30ff303f30000003000000000030000000000000000000000000000000000000000000000000300000003030ff30003000000000000000300000ffffffff30f330fcfffff0ff300000000000300300000000000000000003000000003033000000000030000000030000300f00330000000000000000000f0000300c00030003000000ff30330000000000c33000000000000000000000000000000000000000000000000000000c0000000f000300000000000000000000000000ff30ff000f0000000000ff000000003000000000000000000000000000000000003303000000000000000000ff0000f3ffffc30000000000000000fffff0feffffffffffffffffffffffff30000000000f0030000000000000000000000000000c0000000000000000000030ff0000c3ffffff00ff000000000000fffffbfffffffffffffffffffffffffff0fff00ffffffffff0fff000ffffffff30ff000033ffffff30ff0000000f30f30033000030ff33ff000000000000000000000000300000030030300030ff0030000000000000000000000000000000000000000000030000000000000000000000ff0000000c0000000000000000000000ff000000ff303c00000000000000000000000000c3000000000000000000000000000000000000000000000000000030ff0000c3fcffff000c000000000000fffff0fbfffffffffbffffffffffffff0003000000ff3033000000000000000000000000000330000003000000000000300f0000f3ffffff000c000000000000fffffffffffffffffbfffffffffffffff0fff00ffffffffff0fff000fffffffffbfffbfbfffffffffbfff0ffffffffff30ff000030ff33ff000c00000000000030300000f0ff000030ff30ff30cc30ff3003000000ff30030000000000000000300c000000000000000000000000000030ff0000303333ff300000000030000030ff300030f033ff30ff00fc00ff30ff303c000030ff33333033000030303000303f000030ff3333303f00000033303000f30000f3ffffff000000000000000030ff0000ffffffff30ff30ffffffffff000f0000000c00000000000000000000000c0000303f0000000000000000000030ff0000f0ffffff30ff00000000000000ff00ffffffffff00ff00ffffffffff30ff0000ffffffff30ff0000ffffffff00ff0000ffffffff30ff0000ffffffff003f000000ff00ff000000000000000030000000ffff00ff00ff0000300c300f003000000000000000000000000000000030000000030000000000000000000030000000003300300000000000000000300c00003000000000000000000000000030000000ff000000000000000000000000000000003000000000000000000000f30000f3fffff3000000000000000030000000ffffffff30ff30ccffffffff00030000000c000000000000000000000000000000030000000000000000000030ff0000f3ff33ff0000000000000000003c303fffffffff30ff00ffffffffff303f0000ffffffff00ff0000ffffffff30ff0000ffffffff30ff0000ffffffff00ff000030ff30ff000000000000000000ff0000ff0f30ff00cf000030ff30f3300c00003000300000000000000000000000000000030000000000000000000000f00000000000ff000000000000000000330000030f33ff30ff00ff00ff00ff0000000030ff303000000000000000000000000000030000000000000033300030ff0000ffffffff0000000000000000fffff0ffffffffffffffffffffffffff00000000003f0000000000000000000000000000000000000000000000000000fafff0f3fffffffff8ff0000fafbf0f0fffffffffffffffffffffffffffffffffafffcbffffffffffefff0ebfffffffffffffffffffffffffffffbffffffffff00ff000030ffffff000000000000000030ff0000ffffffff00ff300300ff00ff000000000030000000000000000000000030000000000000000000000000000000ff000000ffff00000000000000000000ff000000ffffff0000000000000000000000000033000000000000000000000000000000000000000000000000000030ff0000ffffffff3000000000000000fffff0ffffffffffffffffffffffffff30ff0000ffffffff0000000000000000303c0000300c303030ff000000ff0000feffb6bafffffffff8ffb0bebbfffbbefffffffffffffffffbfffffffffffffffdfffabffffffffffcffffbbfffffffffbfffefffffffffffbfffbfffffffffffcff0000ffffffffb9ff00000000babeffffbffbfffffffffffffaffffffffffb8ff0000ffffffffb8ff000000000000baffbfaafbffffffbfffbbbafbfffbff30ff3000fbffffff3033000030303030fffff0ffffffffffffffbbffffffffff30ff3000ffffffff000300000000000030ff3000ffffffff30ff0000ffffffff00ff0000ffffffff000000000000000030ff3000ffffffff30ff30ffffffffff000000000030000000000000000000000000000000000000000000000000000000ff0000ffffffff0030000000000000fbffffffffffffff30ff30ffffffffff30ff3003ffffffff00ff000000ff303300ff0000ffffffff30ff3000ffffffff300f000030fc003300000000000000003033000030ff33033000300000303030000000000000000000000000000000000000000000000000000000000000000000ff000000ffff00000000000000000000ff000000ffffff0000000000000000000300000033300000000000000000000000000000030030000000000000000030ff0000ffffffff000000000000000030ff3000ffffffff30ff30ff30ff00300000000000f3000000000000000000000000000000330000000000000000000000ff0000fbffffff003000000000000030ff0000ffffffff30ff30ffffffffff003000000003330300000000000000000033000030303003000300003000000000ff000030ffffff000000000000000000ff0000ffffffff00ff00ff30ff00ff0003000000c3300000000000000000000000000000000000000000000000000000ff000000ffffff000000000000000000ff000000ffffff00ff00ff30ff00ff003000000030003000000000000000000000000030000000000000000000000030ff0000ffffffff0000000000000000fffff0fbffffffffffffffffffffffff30ff000030ffff30000000000000000000000000303f00000000000000000000f8fffcb2fffffffffeff0000b9fbf0b2fffffbfffffffffffbfffffffffffffffffff0bffffffffffefff3aefffffffffffffeffffffffffffffffffffffffff30ff000030ffffff000000000000000030ff3000ffffffff00ff300300ff30ff003000000030000000000000000000000000000000000000000000000000000030ff000030ffff00000000000000000030ff000030ffffff00ff000030ff000000ff000030ff33ff000000000000000030ff000000ff3033000000000000000030ff0000fbffffff303c000000000000fffff0fffffffffffbffffffffffffff00ff0000ffffffff300000000000000030ff300030ff303030ff000000ff3000ffffffbaffffffffb9fff7febbffffbffffffffffffffffffffffffffffffffffefff0affffffffffdfffef2fffffffffffffffbfffffffffffffbffffffffffb9ff0000ffffffffb8bf00000000b8bfffffffffffffffffbfffbbffffffffffbeff0000fffffffff8ff000000000000bafffbbefbffffffbefffefefbfffbfff8ffb0a2fffffffffbbfa0a6bab0b0b2fefffabffffffffffffffffffbfffffffbfff0f2ffffffffbafff0a0f6ffbffbbefff7fffffffffffeffffabfbffffff30ff0000ffffffff000000000000000030ff0000ffffffff30ff00ffffffffff00ff000030ffff000000000000000000003000000000000000ff000000ff000030ff3000ffffffff30ff000030303030fffffbffffffffff30ff30ffffffffff00ff3003ffffffff30ff3000ffffffff30ff3000ffffffff30ff3000ffffffff30ff000030ffffff003000000000000030ff0000ffffffff30ff303330ff33ff30ff000000ff330300000000000000000030000030030000000000000000000000ff300030ffff03300000000030000030ff300030ffffff30ff003000ff003300ff300000ff30ff300000000000003000ff300000ff033300ff000000ff000030ff0000ffffffff000f00000000000030ff3000ffffffff30ff30ffffffffff30ff000030ffffff000000000000000030ff000030ff0000303f0000303f000030ff3000ffffffff30ff00003030303030ff30ffffffffff30ff00ffffffffff30ff0003ffffffff30ff3000ffffffff30ff3000ffffffff00ff0000ffffffff30ff0000fbffffff303000000000000030ff3030ffffffff30ff30fffbfffbff30ff000030ffffff000000000000000030ff000030ff000000ff000000ff000030ff0000ffffffff303300003030000030ff3000ffffffff00ff30fffbfffbff30ff300030ffffff303c00000030000030ff000000ffffff30ff000030ff303330ff0000ffffffff0000000000000000fffff0fefffffffffffffbffffffffff0000000000000000000000000000000000000000003000000000000000000000f0ff0000ffffffff30ff000000003030fffffbfffffffffffbfffffffffffffff0fff00ffffffffff0fff000ffffffffbfffbefffffffffffbffbabbffffffff00ff000000ffffff003000000000000030ff0000ffffffff00ff003000ff30ff000000000000000000000000000000000000000000000000000000000000000000ff000000ffff00000000000000000000ff000000ffffff0000000000000000000000000003000000000000000000000000000000003000000000000000000030ff0000ffffffff0030000000000000fffff0fffffffffffbffffffffffffff00ff0000fbffffff0000000000000000300c0000303c300030330000003c0000b0fff0aaffffffffb0ffb00efbfbfbbbfffffffffffffffffffffffffffffffff0fff00ffffffffff0fff000fffffffffbfffbabfffffffffbfffeffffffffff30ff0000fbffffff3033000000000030bbfff2fafffffffffffffaffffffffff30ff0000fbffffff003c000000000000baffb2aaffffffffbaffbabbfbffbbff30ff0000fbffffff00bf000000003000fefffabffffffffffbfffbffffffffff30ff0000ffffffff00ff000000303030fafff2bbffffffffbaffbabbffffffff30ff0000fbffffff000000000000000030ff0000ffffffff00ff30ffffffffff000000000030003000000000000000000000000000000000000000000000000030ff0000ffffffff0030000000000000fbffffffffffffff30ff00ffffffffff00ff0000ffffffff30ff300000ff303300ff0000ffffffff30ff3000ffffffff00ff000000ffff30000000000000000030ff000000ffffff0003000000303030000000000000000000000000000000000000000000000000000000000000000000ff000000ffff00000000000000000000ff000000ffffff0000000000000000000000000030030000000000000000000030000000300000000000000000000000ff0000fbffffff003000000000000000ff0000ffffffff30ff30ff30ff30303003000030c3000000000000000000000000000000300000000000000000000030ff0000fbffffff003000000000000000ff0000ffffffff30ff30ffffffffff3033000030f3333300300000000000003030000030330033003000003030000000ff000030ffffff003000000000000000ff0000ffffffff30ff00ff30ff30ff303000003000000300000000000000000000000000300000003000000000000000ff000000ffffff000000000000000000ff000033ffffff30ff00ff30ff30ff0033000030c3003000000000000000000000000030030000000000000000000030ff0000ffffffff0000000000000000fffff0fffffffffffffffbffffffffff003f000000ff3300000000000000000030000000003000000000000000000000f0ff0000ffffffff30ff000000303030fffffbfffffffffffffffffffffffffff0fff00ffffffffff0fff000ffffffffffffbefbfffffffffffffaabffffffff00ff000000ffffff003000000000000000ff0000ffffffff30ff003000ff00ff0000000000300000000000000000000000000000000f0000000000000000000030ff000030ffff00000000000000000030ff000000ffffff0000000000000000003f000030ff30000000000000000000303f000000ff3000000000000000000030ff0000ffffffff3030000000000000fffff0fbfffffffffbffffffffffffff00ff0000ffffffff000000000000000000300000300c0030000f0000300c0000b0ff3000ffffffffb0ff0000fbfbfbbafffffffffffffffffbfffffffffffffff0fff00ffffffffff0fff000fffffffffbfffffbfffffffffbfffeffffffffffb0ff0000fbffffff303f000000003030fffff2bbfffffffffbffbaffffffffffb0ff0000fbffffff303f000000000000beffb2aefbffffffbffffaaafbffbfffb0ff0000fbffffff0033000030303000bbfffafbfffffffffbfffaffffffffffb0ff0000fbffffff303c000000303000faffb2bbfbffffffbafffaabffffffff00ff0000ffffffff000000000000000030ff3000ffffffff00ff30ffffffffff003f000000ff333000000000000000000030000000330000000000000000000030ff0000fbffffff30ff000000000000fffffbffffffffff30ff30ffffffffff30ff3000ffffffff00ff0000ffffffff30ff3000ffffffff30ff3000ffffffff00ff000030ffffff000000000000000030ff0000ffffffff00ff003000ff30ff003c00000033000000000000000000000000000000300000000000000000000000ff000030ffff30000000000000000030ff000000ffffff0000000000000000003f000000ff00000000000000000000003f000000ff3330000000000000000030ff0000ffffffff000000000000000030ff3000ffffffff30ff30ffffffffff00ff000030ffffff0000000000000000300c0000003c0000000000003000000030ff0000fbffffff00ff00000000000030ff30ffffffffff30ff30ffffffffff30ff0003ffffffff30ff0000ffffffff30ff3000ffffffff30ff0000ffffffff00ff000030ffffff000000000000000030ff0000ffffffff30ff30ff33ff30ff00ff000030ffffff000000000000000000300000303f0000000000000030000030ff000030ffffff000000000000000030ff0000ffffffff30ff00ff30ff30ff30ff000030ffffff000000000000000030ff000030ffffff30ff000030ff003030ff0000ffffffff0000000000000000fffffaffffffffffffffffffffffffff0000000000f30000000000000000000000000000000000000000000000000000fbfffbfbfffffffffcff0000fbfff6fffffffbfffffffffffffffffffffffffffafffebffffffffffafffdb2fffffffffffffffffffffffffffffbffffffffff003f000000ff00ff0000000000000000003f0000ffffffff0033000000ff00ff000000000000000000000000000000000000000000000000000000000000000000330000000c300000000000000000000033000000ff33ff00000000000000000000000000300000000000000000000000000000003000000000000000000000fbff2000ffffffffffbf0000b2b10000ffffffffffffffffffffffffffffffffb2ffa000ffffffff0000000000000000bbbf2000fffff0bfbaff0000f2ff0000fefffebffffffffffaffb0bebbfffffffffffffffffffffffffffffffffffffffffffebffffffffffefffbfffffffffffffffffffffffffffffffffffffffffffeffb030ffffffffb8ff9e00b0fababffffffffbfffffffffffffeffffffffffbcff3000fbffffffbeff0000b0b00000baffbfaafbffffffbaffffbafbfffffffbffffbffffffffffbfff0f9faffffbffffff6ffffffffffffffffffffffffffffffbeafffffffffbfffb0bebcfffebefffffafffffffffffffffabbffffffff30ff0000fbffffff0000000000000000b0ff3000ffffffffb9ffb8ffffffffff000000000030000000000000000000000000000000000000000000000000000030ff0000bbffffff0000000000000000ffffffffffffffffbbfff8ffffffffffb0ff3000fbffffffb0ff3000b0ffb0bb00ff0000ffffffff30ff0000ffffffff0003000030ff003300000000000000000030000000ff000330300000003030000000000000000000000000000000000000300000003000000000000000000000003c000000ff30000000000000000000000c00000033300300000000000000000033000000000000000000000000000000000000003000000000000000000000000f0000faffffff0000000000000000303f0000ffffffffb9ffb8ff303f30030000000000000030000000000000000000000000000000000000000000000000303f0000fbffffff0000000000000000303f3000ffffffffb9ffb8ffffffffff303300000000303000300000000000003033000030000030000000000000000030ff000000ff30ff000000000000000000ff300033ff30ff30ff00ff30ff30ff000000000030000000000000000000000000000000000000003000000000000030ff000030ff33ff000000000000000030ff000003ff33ff30ff30ff30ff30ff0030000000030000000000000000000000030000303000000000000000000000f0ff0000ffffffff0030000000000000ffffffffffffffffffffffffffffffff30ff0000b0ffffbb0000000000000000303c0000303f00000000000000000000fafffbfbfffffffffeff0000f8fffafffbfffffffffffffffffffffffffffffffffff8bfffffffffffffffbfffffffffffffffffffffffffffffffffffffffffb0ff0000bfffffff3030000000000000f8ffb8bfffffffffffffbafffeffffff0000000000000000000000000000000000000000003c0000000000000000000030ff0000b0ffffbb003000000000000030ff0000b0ffffff30ff000030ff3030b0ff0000bafffbff0000000000000000b0ff0000b8fffbff0000000000000000baffb620fffffffff0ff0000b0bab0f0fffffffffffffffffbffffffffffffffb9fff000fffffffff0ff0000b0f4b9b0b0ffb0aefffffbfffdffb0b3f0fffdf0ffffffebffffffffbdfffafebbffffbffffffffffffffffffffffffffffffffffcfff0affffffffffffff0f2fffffffffffffffffffffffffffffafffffffffff9ffe008fffffffffabf0000b0bfb8bffbffffffffffffffffffbfffffffffffbcff3200fbfffffff8ff2030b0ff9030bafffbaefbffffffbefffebbfbfffbfff8ffb0b0ffffffffbeffbaf0beffbbfdfbfff7fffffffffffffffffffffffffffffff0ffffffffffbefff0fcfcbffbbffafffffffffffffffffffebffffffffff2ff6800ffffffff0033000000000000fdfff5bbfffffffffffff9ffffffffffb0ff2000bafffffb0000000000000000303c0000303f0000b0ff2000b0fffab0bafff7ebffffffffb0ffb0b0bbfbf0b9fffffffffffffffffdfffbfffffffffffbfff0fbffffffffb2fff0a0fffffffffffff6ffffffffffffffb9ffffffffffb0ff2000fbffffff0030000000000000b8fff0baffffffffffffbdfffaffffffb0ff2000f0ffffbf0000000000000000303c0000303f00000000000000000000b0ffb0a0fffffffbb0bfe5b1b0b0b0b0feffb0befbfffffff9fffbfffbfffffbb0fff0f0faffffffb0fff0e1b0bbf0b0b8fff0aabcfffbffb8fff0aab8fff8bbb0ff0000fffffffff0ff0000b0b00000ffffb0ffffffffffffffbaffffffffffb0ff0000b0ffffffa0b00000b0b00000b0ff0000f0ff0000b0ff0000b0bf0000befff5befffffffffdff00b0f6bbf1f6fbfffffffffffffffbfffffffffffffffeffb5ffffffffffb0fff0b7fffffffff8fff0bfffffffffffffffbffffffffff0ff0000ffffffffb0ff0000b0f00000fbfff3bbffffffffffffbffffbffffffb0ff0000f0fffffff0b00000b0b00000b0ff0000f0ff0000b0ff0000b0ff0000f0ffb0b0fbffffffb0ff00e0b0f0b0b0fdffbbfefffffffffffffcfffffffffff0ffb0a0bfffffffb0ffb0a0b0f0b0b0bfffbabbfffffffffbffb8bbffffffff30ff0000ffffffff0000000000000000fefff0fefffffffffffffeffffffffff0000000000030000000000000000000000000000000000000000000000000000f0ff0000ffffffffb0ff00000000b0b0fffffffffffffffffbfffffffffffffff0fff00ffffffffff0fff000ffffffffbafffafefffffffffeffbeebffffffff0030000000ff33ff000000000000000000030000ffffffff003f000000ff30ff00300000000000000000000000000000003000000000000000000000000000000000000000ff3000000000000000000000000000003000ff0000000000000000000000000003000000000000000000000000000000000000000000000000000030ff0000ffffffff303c000000000000f8fff0fefffffffffbffffffffffffff303f000030ff33330000000000000000303c0000303f300030330000303f0000f8ffb0eaffffffffbaffb3ffbabbffbafffffffffffffffffffffffffffffffff0fff00ffffffffff0fff000fffffffffffffbfefffffffffffffaefffffffffb0ff0000ffffffffb0bf00000000b0babafff2fefffffffffbffbbffffffffffb0ff0000ffffffffb0bf000000000000b0ff0000ffffffffb0ff0000b0fff0ffb0ff0000fbffffffb0bf000030300000fbffbffffffffffffbfffaffffffffffb0ff0000ffffffffb0bf000030303030faffb2bafffffffffbfffaafffffffff00ff000030fffbff000000000000000030ff0000ffffffff30ff30ff30ff30ff000000000033000000000000000000000030000000000000000000000000000030ff000030ffffff000000000000000030ff3000ffffffff30ff30ff30ff30ff00ff000000ff03ff30ff000030ff000000ff000000ff03ff00ff000000ff30ff0000000000c0033300000000000000000030000000300003003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000c000000c300c000000000000000000000000000000030000000000000000000000000000000030000000000000000303c0000fbffffff0000000000000000303c3000ffffffffb9ffb8ff303f0000000000000000003000000000000000000000000000000000000000000000000000000000fbffffff0030000000000000003f0000ffffffffb9ffb8fffffffbff30000000000033030030000000000000300300003000003000300000000000000030000000ff30ff0000000000000000003f000000ff30ff30ff30ff30ff30ff0033000000f300000000000000000000000000000000000000300000000000000030000000ff30ff00000000000000003033000000ff03ff00ff00ff30ff00ff000300003003003000000000000000000003000000003003000000000000000030ff0000fbffffff0000000000000000fbfff0faffffffffffffffffffffffff000c000030ff00000000000000000000000c000030300000000000000000000030ff0000fbffffff00ff000000000030fffffbfffffffffffffffffffffffffff0fff00ffffffffff0fff000ffffffff30ff0000fbffffff30ff000000ff30ff00ff000030ff33ff000000000000000030ff0000ffff33ff00ff300030ff30ff000000000030000000000000000000003030000000000000000000000000000030ff000000ff3300000000000000000030ff000000ff33ff00000000000000003033000000c330000000000000000000303c0000000c0033000000000000000030ff0000fbffffff003c000000000000fffff0fbffffffffffffffffffffffff303c000000ff30030000000000000000303c0000300f0030000300000030000030ff0000fbffffff30ff000000000000fffffffffffffffffbfffffffffffffff0fff00ffffffffff0fff000fffffffffbfffbfbfffffffffffffaffffffffff30ff000030ff33ff003c00000000000030ff3000ffff33ff30ff30ff30ff30ff0000000030c0303300300000000000003030000030033030003000003000000030ff000030ff33ff303000000000000030ff300033ff33ff30ff30ff30ff30ff30ff000030ff33ff003300000000300030ff000030ff33ff303f00000033303030ff0000ffffffff0000000000000000b0ff3000ffffffffb9ffb8ffffffffff003f000030ff00300000000000000000003c000030000000000000000000000000ff0000ffffffff30ff000000000000bbffb9ffffffffffb9ffb8ffffffffff30ff0000ffffffff30ff0000ffffffff30ff3000ffffffff30ff3000ffffffff30ff000030ff00ff000000000000000000ff0000ffff30ff00ff003030ff00ff000000003003000000000000000000000030000000000000000000000000000030ff000030ff3300000000000000000030ff000000ff30ff0000000000000000000f000000f30303000000000000000000030000303c0033000000000000000030ff0000ffffffff0030000000000000b0ff3000ffffffffb9ffb8ffffffffff003f000000000030000000000000000030000000003c0000000000000030000030ff0000ffffffff00ff000000000000b0ffb0ffffffffffb9ffb8ffffffffffb0ff0000ffffffffb0ff0000ffffffffb0ff0000ffffffffb0ff0000ffffffff00ff000030ff30ff003000000000000030ff0000ffff33ff30ff30ff30ff30ff00330000003000030000000000000000303c000030300000000000000030000030ff000030ff33ff000000000000000030ff000033ff33ff30ff00ff30ff00ff300f0000303330330000000000000000303f0000303f3030000f000000330030f0ff0000ffffffff0000000000000000fffffaffffffffffffffffffffffffff0033000000ff0033000000000000000000000000003300000000000000000000fafffbfbfffffffffcff0000f8fbf0ffffffffffffffffffffffffffffffffffffffffbffffffffff8fffebbffffffffffffffffffffffffffffffffffffffff30ff0000ffffffff000000000000000030ff0000ffffffffb9ffbcfb30ff30ff003000000030000000000000000000000030000000000000000000000000000000ff000000ffff00000000000000000000ff000000ffffff00000000000000003033000030333333000000000000000030330000303333330000000000000000f8ff2000ffffffffbcff0000b0b00000ffffffffffffffffffffffffffffffffb1ffad20ffffffff0000000000000000f0bf2000b6ffb0bab8ff0000b0ff0000fefff0bafffffffffffff0fefbfffbbffffffffffffffffffbfffbfffffffffffffff0fffffffffffdfffebbfffffffffbfffffffffffffffffffffffffffffffffffdbaffffffffbfff0000b0bfb9befffffefffffffffffbfffeffffffffffbafffe30fbfffffffcbf00fdb0b00000baffbfbbfffffffffaffbffffbfffbfffffff3bffffffffff5bfafb0f8fffafffffffffffffffffffffffffffffffffffffff7ffffffffffffffbeffbefef9bffafffbfffffffffffffffffbffffffffb0ff0000ffffffff0000000000000000b0fff00bfffffffffdffffffffffffff003f000000ff0033000000000000000000000000000300000000000000000000f0ffb000fbffffffb0ff0000b0b0b0f0fffffffffffffffffbffbaffffffffffb0ffb00fffffffffb0fff000f0fff0ffb0fff0a0fffffffff0ffb000ffffffff303f000030ff33330000000000000000303f000030ff33333033303030333033000000000000000000000000000000000000000000000000000000000000000000ff000000ffff00000000000000000000ff000000ffffff0000000000000000003300000033333300000000000000000033000000333333000000000000000030ff0000ffffffff000000000000000030ff3000ffffffffbfffbbff30ff30333033000030f3303300000000000000003030000030330000000000000000000030ff0000ffffffff000000000000000030ff3000fffffffffdffbfffffffffff30bf0000bafffbbf000000000000000030bf0000faffbbbb30ff000030bf000030ff0000f9ffffff003000000000000030ff3000fffffffff0ffb0ffb8fffdff3033000030f3303300000000000000003030000030330000000000000000000030ff0000b9ffffff000000000000000030ff3000fbfffffff0ffb0ffb0fff0ff3033000030f33333000000000000000030330000303333330000000000000000f0ff0000ffffffff3033000000300000fffff0fbffffffffffffffffffffffffb0ff0000b0ffffbf0000000000000000303c0000303f0000b0bf0000b0ff0000fbfff7b2fffffffffeff0000f8fbf9b8fffffffffffffffffffffffffffffffffffff0bffffffffffefffbbbfffffffffffffffffffffffffffffffffffffffff0ff0000b9ffffff3033000000000000bcfffefbfffffffffbffffbbfeffffffb0ff0000f0ffffbb0000000000000000303c0000303f0000303f0000303f0000b0ff0000f8ffffffb0bb0000b0b00000b0ff0000baffffffb0ff0000f0fff0b0b0ff0000b8ffbbffb0ff0000a0b00000b0ff0000bdffbffff0bf0000b0ff0000f6ffffa8ffffffffbeff0ea7f0f0b0b0fffff9ffffffffffffffffffffffffffb0fff008fffffffffcff00b0bdb7b9f0f0ffb0e1f7fff3beb9ffb1a3f0ffb3bbffffffbffffffffff9fffffeffffffbffffffffffffffffffffffffffffffffffffff7effffffffffffffff2fffffffffffffffbffffffffffffffffffffffffbbff2500ffffffffbdff0000f0b0b8bffefffffbffffffffffffffffffffffffbfffbb0bfbfffffffbff0000b2b10030bfffffbefffffffffeffffbafffffbfffeffbcfafffffffffcffbdfefefff0bafffff6bffffffffffffffffffffffffffdfffcfefffffffffffff0b0fcfffff0ffffbfffffffffffffffffaefffffffff0ff2006ffffffff0030000000000000bffffcfbfffffffffffffdffffffffffb0ff6000f0ffffff0000000000000000303c0000303f0000b0ffa000b0fffcb2faffb0a0ffffffffffffbffefbbfb0fbfffffffffffffffffffffefffffffffff0fffdfffffffffff0fff0b9fffffffffffff6ffffffffffffffffffffffffffb0ff6100fdffffff0030000000000000fefff0bafffffffffffffebffeffffffbcff2000fdffffff0000000000000000303c0000303f00000000000000300000b0ffb0a0fdffffffbbff30ffb0b0b5b0befff0beffffffffbdffffffffffffffb0ffbaa0bffffbffb0bfb3a0b0f1f0b0b9ffb0aabaffbbbfb8ffb0aab8fffabbf2ff2000ffffffffb0ff0000b0b00000fcfffdfffffffffffdffb8ffffffffffb0ff3000b0fffffff0f00000f0f00000b0ff0000b0ff0000f0ff0000b0ff0000f8fff0f0ffffffffbfff00f0f0ffbdbcfbfffffffffffffffbfffeffffffffffbffffafbffffffffbdffbffffffffffffbfff0ffffffffffffffffbffffffffff2ff2002ffffffffbfff0000b0b50000fefffdfffffffffffffffeffffffffffb0ff20a0fffffffff9b80000b0f00000b8ff0000f0ff0000b0ff0000b0ff0000f0ffb0b0fffffffff0ff0cb0f4ffb0b2bdffbfbffffffffffffffefffffffffff3fffff0fffffffffaffeca0b0f0f0f0ffffb0bbfffffffffffffefffffffabfb0ff0000ffffffff0030000000000000fffff8ffffffffffffffffffffffffff0000000000ff0003000000000000000000000000000000000000000000000000f0ffb000ffffffffb0ff0000f0bef0f0fffffbfffffffffffbfffffffffffffff0fff00ffffffffff0fff000fffffffffffffaffffffffffffffffffffffffffb0ff0000bfffffff0030000000000000b0ff0000ffffffffb9ffbdbbb0fff0ff000000000030000000000000000000000000000000000000000000000000000000ff000000ffff00000000000000000000ff000000ffffff0000000000000000b0bf0000baffbbbb0030000000000000b0bf0000feffffffb0bf0000b0ff0000f0ff0000ffffffffb0bf0000b0b00000fffffbfffffffffffffffffffffffffff0ff0000fbffffff00000000b0b00000b0be0000f0fff0baf0ff0000b0bf0000bcffb1faffffffffbaffb0aebfbffbbbfffffffffffffffffffffffffffffffff0fff00ffffffffff0fff000fffffffffefffabffffffffffffffefbffffffffb0ff0000ffffffffb0bf0000b0b0b0fbfffff2fffffffffffffffafffffffffff0ff0000fbffffffb0ff0000b0b00000fbfffeaefffffffffaffbbbefeffbffff0ffb000fffffffff0ff0000f0f0b0f0fefff6bffffffffffffffffffffffffff0fff000fffffffff0fff000f0f0b0f0fbfffbfbffffffffffffbfffffffffffb0ff0000ffffffff0030000000000000b0ffb00bffffffffffffb8ffffffffff0000000000ff0030000000000000000000300000000000000000000000000000b0ffb000ffffffffb0bf0000f0bef0b0fbfffbffffffffffffffffffffffffffb0ffb00fffffffffb0ffb000f0ffb0fff0ffb0a0ffffffffb0fff0baffffffffb0ff0000b9ffffff0030000000000000f0ff0000bfffffffb0bfb0bbb0fff0bf000000000000000000000000000000000030000000000000000000000000000000ff000000ffff00000000000000000000ff000000ffffff00000000000000000030000000300030000000000000000000300000003300000000000000000000b0ff0000ffffffffb0ff0000b0f00000f0ffb00ffffffffffbfffffff0fff0ffb0bf0000b0ffbbbb00000000b0b00000f0be0000b0bf0000b0bf0000b0bf0000b0ffb000fbffffffb0ff0000b0bab0a0b0fff0aefffffffffbffbefffffffffff0bfb00ebffffbffb0bfb000b0fbf0faf0bff0b0bffffffbf0bff0eaf0fff0ffb0ff0000fcffffffb0bf0000b0b00000b0ffb000ffffffffb0ffb0ffb8ffb8ffb0bf0000b0ffbbbbb0b00000b0f00000b0fe0000b0bf0000b0bf0000f0ff0000b0ff0000bbffffffb0bb0000b0b00000b0ffb000ffffffffb0ffb0fff0fff0ffb0ff0000baffbbffb0bf0000f0b00000b0bfb000b9fffbffb0fff000b0ffb0bab0ff0000ffffffff0030000000000000fffffffffffffffffffffbffffffffff30ff0000b0ffffbb0000000000000000303c0000303f00000000000000000000f0fff000fbffffffb0ff0000f0fbf0b0fffffffffffffffffffffffffffffffff0fff00ffffffffff0fff000fffffffffffffeffffffffffffffffbfffffffffb0ff0000fbffffff0030000000000000f0ff0000ffffffffbdffb9bfbafff9ff30300000303c00000000000000000000303c0000303f00000000000000000000b0ff0000bafffffb0000000000000000b0ff0000f9ffffff0000000000000000b0ff0000f0ffffbf0000000000000000b0ff0000f0fffbbb0000000000000000b0ff0000ffffffffb0ff0000f0b00000fffffbfbffffffffffffffffffffffffb0ff0000fbffffff00000000b0f00000f0ff0000b0bff0baf0ff0000b0bf0000f0fff00bffffffffb0fff000fefffbbbfffffffffffffffffffffffffffffffff0fff00ffffffffff0fff000fffffffffffffbeffffffffffbfffbfffffffffff0ff0000fbfffffff0ff0000b0b0b0bbbeffb6fffffffffffffffbffffffffffb0ff0000fbfffffff0ff0000b0b00000baffb2aafbffffffbbffbafafbffbbfff0ffb000fbfffffff0ff0000b0f0b0b0bbffbffefffffffffffffbfffbfffffff0fff000fffffffff0ffa000b0f0b0b0faffb6fbffffffffffffbeffffffffffb0ff0000ffffffff0030000000000000f8fff0afffffffffbffffbffffffffff30ff0000b0fffbbb0000000000000000303c0000303f00000000000000000000f0fff000fbfffffff0ff0000b0fbf0f0fffffbfffffffffffffffcffffffffffb0ffb00fffffffffb0fff000fffffffff8ffb0bfffffffffb8fff0bfffffffffb0ff0000bbffffff0030000000000000f0ff0000fffffffffbffbdfbfcffbdff30bf000030ff00000000000000000000303c0000303f0000000000000000000030ff0000b8ffffbb000000000000000030ff0000b8ffffff000000000000000030ff0000faffbbbf000000000000000030ff0000b9fffbbf0000000000000000f0ff0000ffffffffb0bf0000f0b00000f8fff0abfffffffffbfffaffffffffffb0ff0000b0ffffff00000000b0b00000b0bf0000f0ff0000b0bf0000b0bf0000f0ffb000ffffffffb0ff0000f0fbf0b0f9fffafffffffffffffffbfffffffffff0ffb00bffffffffb0fff000fffffffff8fff0fffffffffff8fff0abffffffffb0ff0000ffffffffb0bf0000b0b00000f0ffb000ffffffffbdfff9ffffffbfffb0ff0000f0ffffffb0b00000b0b00000b0fe0000b0ff0000b0bf0000b0ff0000f0ffb000ffffffffb0ff0000b0b0a0b0f0ffb000fffffffffbffb8fffffffbffb0ffb000ffffffffb0ff0000b0f0b0b0b0ffb000ffffffffb0ffb000b0ffb0fbb0ff0000ffffffff0000000000000000fffff2ffffffffffffffffffffffffff0000000000ff0000000000000000000000000000000000000000000000000000f8fff0f0fffffffff8ff0000fafff0f0fffffffffffffffffffffffffffffffffafffdbffffffffffafff0a0fffffffffffffbfffffffffffffffbffffffffff0033000000ff00f00000000000000000003f0000ffffffff0033003000ff00ff000000000000000000000000000000000000000000000000000000000000000000330000000f300000000000000000000003000000ff033000000000000000000000000000000000000000000000000000000000003000000000000000000000b0ff0000ffffffff30bf000000000000fffffbffffffffffffffffffffffffffb0ff0000ffffffff000000000000000030bf000030bf3030f0ff0000b0ff0000feffb0fafffffffffbfff0febbfffbbffffffffffffffffffbfffbfffffffffff9fff0bffffffffffdfffabefffffffffafffffffffffffffffffbfffffffffffcff0000ffffffffb8ff00000000b8befffffffbffffffffffffffffffffffffb8ff0000ffffffffb8bf000000000000baffffbbfbffffffbaffbffbffffffffb0fff0b0fffffffff0bfa0b0b0f0b0b0fffffbfffffffffffffffffffbffffffb0ffb0a0ffffffffb0ffe0a0b0b0b0b0fbfffefffffffffffeffbbffffffffff30ff0000fbffffff0000000000000000b0ff3000ffffffffb9ffb8ffffffffff0000000000ff000000000000000000000000000000000000000000000000000030ff0000bbffffff0000000000000000fffffffffffffffffffff9ffffffffffb0ff3000fbffffffb0ff3000b0ffb0bb30ff0000ffffffff30ff0000ffffffff0003000030c330330000000000000000003f000030ff300330300000003030030000000000000000000000000000000000300000000000000000000000000000000c0000003330000000000000000000000f00000000303000000000000000000030000000030000000000000000000000300000003000000000000000000000000f0000faffffff0000000000000000303c0000ffffffffb9ffb8ff303330030000000030000030000000000000000000000000003300000000000000000000303f0000fbffffff0000000000000000303f0000ffffffffb9ffb8ffffffffff303300003000333300300000000000003000000030303033003000000030000030ff000030ff33ff003000000000000030ff300033ff33ff30ff30ff30ff30ff0000000000f3000000000000000000000000000030300000000000000000000030ff000030ff33ff000000000000000030ff300033ff33ff30ff30ff30ff30ff3033000030f33333000000000000000030330000303333330000000000000000b0ff0000ffffffff0000000000000000fffffeffffffffffffffffffffffffff30ff000030ffff330000000000000000303c0000303f00000000000000000000fbfff0a0fffffffffeff0000f8fff0b0fbfffffffffffffffbfffffffffffffffffff0bffffffffffffffbf0fffffffffffffeffffffffffffffffffffffffffb0ff0000b9ffffff0000000000000000b8ffb0aaffffffffb9ffb8bfbaffb8ff00300000000000000000000000000000303c0000303f0000000000000000000030ff000030ffff30000000000000000030ff000030ffffff30ff000030ff303030ff000030ffbbff000000000000000030ff000030ffbbbb0000000000000000f0ffb000ffffffffb0ff0000b0b0b0b0fffffafffffffffffbffffffffffffffb0ffb000ffffffffb0bf0000b0b0b0b0f0fff0e0b0ffb0fff0fff0e0f0fff0b0fffff7eafffffffffbfffbfefbfffffffffffffffffffffffffffffffffffffffffff3fffffffffffdfff6f7fffffffffffffffbfffffffffffffffeffffffffb9ff0000ffffffffb9bf00000000b8fffffffffbffffffffffffffffffffffffffff0000fbfffffff8ff000000000000bfffffaefbffffffbeffbffbfbfffffffbfff0b0fffffffff8fff0b0b0b0b0b0fafff2fffffffffffffffffffbfffffffbfff0b0ffffffffbafff0e0f0f0b0f0feffbefbfffffffffeffffbeffffffffb0ff0000ffffffff0000000000000000fdffb0fffffffffffdffbbffffffffffb0ff0000f0fffffb0000000000000000303c0000303f0000b0ff0000b0fff0b0f0ffb0a0ffffffffb0ff00a0f0bfb0b0fffffbffffffffffbbffffffffffffffb0fff0afffffffffb0fff0a0ffffffffbafff6bfffffffffb9fffdfaffffffffb0ff0000f9ffffff0030000000000000b9fff0beffffffffb9ffbcfbfefffbffb0ff0000b0ffffff0000000000000000303c0000303f00000000000000000000b0ffb0a0f9ffffffb0bf00a0b0b0b0b0ffffb7bafbffffffbbffbebbfbffbfffb0ffb0a0bbffffffb0bfa0a0b0b0b0b0b0ffb0a0faffffbfb0ffb0a0b8fffabbb0ff0000ffffffff30bf000000000000f8ffb0fbfffffffff9ffbffffffffffff0ff0000b0ffffff0000000000000000b0ff0000b0ff0000b0bf0000b0bf0000b0ffb0f0fffffffff0ff00b0f0fbb0f0ffffbefffffffffffbffffffffffffffb0ffb0afffffffffb0fff0b0fffffffffcfff2eefffffffffeffb9faffffffffb0ff0000fbffffff30bf000000000000f8fffffbffffffffbffff9fffffffbffb0ff0000f0ffffff303000000000000030ff000030ff000030ff000030ff0000f0ffb0b0fbffffffb0ff00a0b0b0b0b0fafffbfeffffffffb9ffbbfffffffbffb0ffb0a0ffffffffb0ffa0a0b0f0b0f0bcffbabaffffffffb8ffb8bbfcfffafb30ff0000ffffffff0000000000000000fafff0fafffffffffffffaffffffffff0000000000ff0030000000000000000000000000000000000000000000000000b0ff0000ffffffffb0ff00000000b0b0fbfffbfffffffffffbfffffffffffffff0fff00ffffffffff0fff000ffffffffbaffbaaaffffffffbaffbaaaffffffff003f0000000f30f3000000000000000000030000ffffffff303c003000ff30f300000000003000000000000000000000003000000000000000000000000000000000000000ff300000000000000000000003000000f033030000000000000000000000000003000000000000000000000000000000000000000000000000000030ff0000ffffffff303c000000000000f8fff0fafffffffffffffeffffffffff303f000030ff33330000000000000000303c0000303f303030330000303f0000b8ffb0aaffffffffb8ffb0aababbbabafffffffffffffffffffffffffffffffff0fff00ffffffffff0fff000fffffffffafffaaafffffffffafffaaaffffffffb0ff0000ffffffffb0bf00000000b0babaffb2baffffffffbbffbaffffffffffb0ff0000ffffffffb0bf000000000000b0ff0000ffffffffb0ff0000b0ffb0ffb0ff0000fbffffffb0bf000030300000baffb2baffffffffbbffbaffffffffffb0ff0000ffffffffb0bf000030303030baffb2aaffffffffbaffbaaaffffffff30ff0000bafffbff003000000000000030ff3000ffffffffb9ffb8ff30ff30ff0000000000ff000000000000000000000030000000000000000000000000000030ff0000baffffff000000000000000030ff3000ffffffffb9ffb8ffb8ffb8ff30ff000030ff33ff30ff000030ff303330ff000030ff33ff30ff000030ff30ff00000000000030330000000000000000303c000000c00003303000000000300000000000000000000000000000000000000000000000000000000000000000000003000000ff33000000000000000000000c0000000300f300000000000000000000000000000030000000000000000000000000003000000000000000000000303c0000fbffffff0000000000000000303f3000ffffffffb9ffb8ff303f3000000000000000000000000000000000003000000030300000000000000000000030030000fbffffff0000000000000000003f0000ffffffffb9ffb8fffffffbff3033000000303003003000000000000030030000000300030030000000300000003f000030ff33f300000000000000000030300033ff33c3303330ff30ff30f300030000003330000000000000000000000000000000000000300000000000000030000000ff00f300000000000000003033000000ff33ff00c30000300000303003000000c0000000000000000000000003000000003330003000000000000030ff0000fbffffff0000000000000000fffff0feffffffffffffffffffffffff303f000030ff30330000000000000000303c0000303f0000000000000000000030ff0000fbffffff30ff000000003030fffffbfffffffffffffffffffffffffff0fff00ffffffffff0fff000ffffffff30ff0000fbffffff30ff000030ff30ff30ff000030ff33ff000000000000000030ff0000ffff33ff30ff303030ff30ff00000000003000000000000000000000303c0000303f0000000000000000000030ff000030ff3330000000000000000030ff000030ff33ff0000000000000000303f000030ff33330000000000000000303f0000303f3333000000000000000030ff0000fbffffff303c000000000000fffff0fbfffffffffbffffffffffffff303f000030ff30330000000000000000303c0000303f3030303300003030000030ff0000fbffffff30ff000030303030fffffffffffffffffbfffffffffffffff0fff00ffffffffff0fff000fffffffffbfffbfbfffffffffbfffaffffffffff30ff000030ff33ff303c00000000303030ff3000ffff33ff30ff30ff30ff30ff303f000030ff30333030000000000000303c0000303f3030303300003030303030ff000030ff33ff303f00003030000030ff300033ff33ff30ff30ff30ff30ff30ff000030ff33ff303f00003030303030ff000030ff33ff303f0000303f303030ff0000fbffffff0000000000000000b0ff3000ffffffffb9ffb8ffffffffff303f000030ff30330000000000000000303c0000303f0000000000000000000030ff0000fbffffff30ff000000000000bbffb9ffffffffffb9ffb8ffffffffff30ff0000ffffffff30ff0000ffffffff30ff3000ffffffff30ff3000ffffffff30ff000030ff33ff000000000000000030ff0000ffff33ff30ff303030ff30ff303c0000303f00000000000000000000303c0000303f0000000000000000000030ff000030ff3330000000000000000030ff000030ff33ff0000000000000000303f000030ff33330000000000000000303f0000303f3333000000000000000030ff0000fbffffff0030000000000000b0ff3000ffffffffb9ffb8ffffffffff303f000030ff30330000000000000000303c0000303f0000003000000030000030ff0000fbffffff30ff000000000000b0ffb0ffffffffffb9ffb8ffffffffffb0ff0000ffffffffb0ff0000ffffffffb0ff0000ffffffffb0ff0000ffffffff30ff000030ff33ff000000000000000030ff3000ffff33ff30ff30ff30ff30ff303f000030ff30330000000000000000303c0000303f0000003000000030000030ff000030ff33ff303f00000000000030ff300033ff33ff30ff30ff30ff30ff303f000030ff3333303f000000000000303f000030ff3333303f0000303f303030ff0000ffffffff0000000000000000fffff0ffffffffffffffffffffffffff0000000000ff0003000000000000000000000000003000000000000000000000fafff0f3fffffffff8ff0000fafbf0f0fffffffffffffffffffffffffffffffffafffcbffffffffffefff0ebfffffffffffffffffffffffffffffbffffffffff00ff0000b0ffffff000000000000000030ff0000ffffffffb0ffb0bb30ff30ff000000000030000000000000000000000030000000000000000000000000000000ff000000ffff00000000000000000000ff000000ffffff00000000000000003000000030030000000000000000000000300000303330300000000000000000b0ff0000ffffffff30bf000000000000fffff0ffffffffffffffffffffffffffb0ff0000ffffffff000000000000000030bf000030bf3030b0ff0000b0ff0000feffb6bafffffffff8ffb0bebbfffbbefffffffffffffffffbfffffffffffffffdfffabffffffffffcffffbbfffffffffbfffefffffffffffbfffbfffffffffffcff0000ffffffffb9ff00000000babeffffbffbfffffffffffffaffffffffffb8ff0000ffffffffb8ff000000000000baffbfaafbffffffbfffbbbafbfffbffb0ffb0a0fbffffffb0bfa0a0b0b0b0b0fffff2ffffffffffffffbbffffffffffb0ffb0a0ffffffffb0bfa0a0b0b0b0b0baffb2aaffffffffbaffbaaaffffffff30ff0000ffffffff0000000000000000b0ffb00affffffffb9ffb8ffffffffff0000000000ff000000000000000000000030000000000000000000000000000030ff0000ffffffff0030000000000000fbffffffffffffffb9ffb8ffffffffffb0ffb00bffffffffb0ffb000b0ffb0bbb0ffb000ffffffffb0ffb000ffffffff303f000000ff33330000000000000000303f000030ff33030030003000303030000000000000000000000000000000000000000000000000000000000000000000ff000000ffff00000000000000000000ff000000ffffff0000000000000000003000000030333000000000000000000030000000030000000000000000000030ff0000ffffffff003000000000000030ff3000ffffffffb9ffb8ff30ff30333030000000f3003300000000000000000000000000330000000000000000000030ff0000fbffffff003000000000000030ff3000ffffffffb9ffb8ffffffffff3033000030f3333300000000000000003033000030333030003000003030000030ff0000b0ffffff003000000000000030ff3000ffffffff30ff30ff30ff30ff000300000033300000000000000000000030000000300000000000000000000030ff0000b0ffffff000000000000000030ff0000bbffffffb0ffb0ffb0ffb0ff0033000000f33030000000000000000030330000303330300000000000000000b0ff0000ffffffff0030000000000000fffff0fbffffffffffffffffffffffff30ff000030ffff330000000000000000303c0000303f00000000000000000000f8fffcb2fffffffffeff0000b9fbf0b2fffffbfffffffffffbfffffffffffffffffff0bffffffffffefff3aefffffffffffffeffffffffffffffffffffffffffb0ff0000b9ffffff0000000000000000b8ffb0aaffffffffb9ffb8bbbaffb8ff00300000000000000000000000000000303c0000303f0000000000000000000030ff000030ffff30000000000000000030ff000030ffffff30ff000030ff303030ff000030ffbbff000000000000000030ff000030ffbbbb0000000000000000b0ff0000fbffffffb0bf00000000b0b0fffff0fffffffffffbffffffffffffffb0ff0000ffffffffb0bf000000000000b0ffb0a0b0ffb0bab0ffb0a0b0ffb0b0ffffffbaffffffffb9fff7febbffffbffffffffffffffffffffffffffffffffffefff0affffffffffdfffef2fffffffffffffffbfffffffffffffbffffffffffb9ff0000ffffffffb8bf00000000b8bfffffffffffffffffbfffbbffffffffffbeff0000fffffffff8ff000000000000bafffbbefbffffffbefffefefbfffbfff8ffb0a2fffffffffbbfa0a6bab0b0b2fefffabffffffffffffffffffbfffffffbfff0f2ffffffffbafff0a0f6ffbffbbefff7fffffffffffeffffabfbffffffb0ff0000ffffffff0030000000000000b8ffb0baffffffffb9ffb8ffffffffffb0ff0000b0ffffbb0000000000000000303c0000303f0000b0ff0000b0ffb0b0b0ffb0a0ffffffffb0ff00a0b0bbb0b0fffffbffffffffffb9ffb8ffffffffffb0ffb0abffffffffb0ffb0a0ffffffffb8ffb0aaffffffffb8ffb8aaffffffffb0ff0000b9ffffff0030000000000000b8ffb0baffffffffb9ffb8bbbaffbbffb0ff0000b0ffbbbb0000000000000000303c0000303f00000000000000000000b0ffb0a0b9ffffbbb0bf00a0b0b0b0b0b8ffb0babbffffffb9ffb8bbbaffbbbbb0ffb0a0b8ffbbffb0bfa0a0b0b0b0b0b0ffb0a0b8ffbbbbb0ffb0a0b8ffb8bbb0ff0000ffffffff30bf000000000000b8ffb0baffffffffb9ffb8ffffffffffb0ff0000b0ffffff0000000000000000b0ff0000b0ff0000b0bf0000b0bf0000b0ffb0a0ffffffffb0ff00a0b0bbb0b0b9ffb8ffffffffffb9ffb8ffffffffffb0ffb0abffffffffb0ffb0a0ffffffffb8ffb0aaffffffffb8ffb8aaffffffffb0ff0000fbffffff30bf000000000000b8ffb0baffffffffb9ffb8fffbfffbffb0ff0000b0ffffff303000000000000030ff000030ff000030ff000030ff0000b0ffb0a0ffffffffb0bf00a0b0b0b0b0b8ffb0baffffffffb9ffb8fffbfffbffb0ffb0a0b8ffffffb0bfa0a0b0b0b0b0b8ffb0aab8ffffffb8ffb0aab8ffb8bbb0ff0000ffffffff0000000000000000fffff0fefffffffffffffbffffffffff0000000000ff0000000000000000000000000000003000000000000000000000f0ff3000ffffffffb0ff00003030b0b0fffffbfffffffffffbfffffffffffffff0fff00ffffffffff0fff000ffffffffbfffbefffffffffffbffbabbffffffff00ff0000b0ffffff000000000000000030ff0000ffffffffb0ffb0bb30ff30ff000000000030000000000000000000000000000000000000000000000000000000ff000000ffff00000000000000000000ff000000ffffff00000000000000000000000030030030000000000000000000000000003333300000000000000000b0ff0000ffffffff303c000000000000fffff0fffffffffffbffffffffffffffb0ff0000fbffffff0000000000000000303c0000303f3030303f0000303f0000b8fff0aaffffffffb8ffb0aefbfbfbbbfffffffffffffffffffffffffffffffff0fff00ffffffffff0fff000fffffffffbfffbabfffffffffbfffeffffffffffb0ff0000fbffffffb0bf00000000b0babbfff2fafffffffffffffaffffffffffb0ff0000fbffffffb0bf000000000000baffb2aaffffffffbaffbabbfbffbbffb0ff3000fbffffffb0bf0000b0b0b0b0fefffabffffffffffbfffbffffffffffb0ff3000ffffffffb0ff000030303030fafff2bbffffffffbaffbabbffffffff30ff0000fbffffff0000000000000000b0ffb00affffffffb9ffb8ffffffffff0000000000ff003000000000000000000030000000000000000000000000000030ff0000ffffffff0000000000000000fbffffffffffffffb9ffb8ffffffffffb0ffb00bffffffffb0ffb000b0ffb0bbb0ffb000ffffffffb0ffb000ffffffff30ff000030ffff33000000000000000030ff000030ffffff0030003000303033000000000000000000000000000000000030000000000000000000000000000000ff000000ffff00000000000000000000ff000000ffffff0000000000000000003000000000003000000000000000000030000000030000000000000000000030ff0000fbffffff003000000000000030ff3000ffffffffb9ffb8ff30ff30330000000000f3303000000000000000000030000030330000000000000000000030ff0000fbffffff003000000000000030ff3000ffffffffb9ffb8ffffffffff3003000030f3330300300000000000003000000000333333003000003000000030ff0000b0ffffff003000000000000030ff3000ffffffff30ff30ff30ff30ff303000000033003000000000000000000030000000330000000000000000000030ff0000b0ffffff003000000000000030ff3000bbffffffb0ffb0ffb0ffb0ff0033000030f3303000300000000000003033000000333330000000000000000030ff0000ffffffff0000000000000000fffff0fffffffffffffffbffffffffff30bf000030ffbb330000000000000000303c0000303f00000000000000000000f0ff3000ffffffffb0ff00003030b0b0fffffbfffffffffffffffffffffffffff0fff00ffffffffff0fff000ffffffffffffbefbfffffffffffffaabffffffff30ff0000b9ffffff003000000000000030ff0000ffffffffb9ffb8bbb8ffb8ff00000000003000000000000000000000303c0000303f0000000000000000000030ff000030ffff30000000000000000030ff000030ffffff000000000000000030bf000030ff3333000000000000000030bf000030ffbbbb0000000000000000b0ff0000ffffffff303c000000000000fffff0fbfffffffffbffffffffffffffb0ff0000ffffffff0000000000000000303c0000303f3030303f0000303f0000b0ffb00affffffffb0ffb000fbfbfbbafffffffffffffffffbfffffffffffffff0fff00ffffffffff0fff000fffffffffbfffffbfffffffffbfffeffffffffffb0ff0000fbffffffb0bf00000000b0bafffff2bbfffffffffbffbaffffffffffb0ff0000fbffffffb0bf000000000000beffb2aefbffffffbffffaaafbffbfffb0ff3000fbffffffb0bf0000b0b0b0b0bbfffafbfffffffffbfffaffffffffffb0ff3000fbffffffb0bf000030303030faffb2bbfbffffffbafffaabffffffffb0ff0000ffffffff0000000000000000b0ffb00affffffffb9ffb8ffffffffff30bf000030ffbb330000000000000000303c0000303f00000000000000000000b0ff0000fbffffffb0ff000000000000fffffbffffffffffb9ffb8ffffffffffb0ffb00bffffffffb0ffb000ffffffffb0ffb0aaffffffffb0ffb000ffffffff30ff0000b9ffffff003000000000000030ff0000ffffffffb9ffb8bbb8ffb8ff303c0000303f00000000000000000000303c0000303f0000000000000000000030ff000030ffff30000000000000000030ff000030ffffff000000000000000030bf000030ff3333000000000000000030bf000030ffbbbb000000000000000030ff0000ffffffff303c000000000000b0ffb00affffffffb9ffb8ffffffffff30ff000030ffffff0000000000000000303c0000303f000030300000303f0000b0ff0000fbffffffb0ff000000000000b9ffb8ffffffffffb9ffb8ffffffffffb0ffb00bffffffffb0ffb000ffffffffb0ffb0aaffffffffb0ffb000ffffffffb0ff0000b9ffffff303c000000000000b0ffb000ffffffffb9ffb8ffbbffb8ff30ff000030ffffff0000000000000000303c0000303f000030300000303f000030ff0000b9ffffff303f000000000000b0ffb000ffffffffb9ffb8ffbbffb8ffb0ff0000b8ffffff303f00000000000030ff0000b8ffffffb0ff000030ffb039
private def good (w : BitVec 18) : Bool := edgeCheck mask w

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block0 : Certificate mask good 0 256 113 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1 : Certificate mask good 256 256 144 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block2 : Certificate mask good 512 256 62 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block3 : Certificate mask good 768 256 143 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block4 : Certificate mask good 1024 256 191 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block5 : Certificate mask good 1280 256 167 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block6 : Certificate mask good 1536 256 62 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block7 : Certificate mask good 1792 256 153 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block8 : Certificate mask good 2048 256 58 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block9 : Certificate mask good 2304 256 66 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block10 : Certificate mask good 2560 256 28 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block11 : Certificate mask good 2816 256 130 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block12 : Certificate mask good 3072 256 191 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block13 : Certificate mask good 3328 256 173 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block14 : Certificate mask good 3584 256 43 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block15 : Certificate mask good 3840 256 148 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block16 : Certificate mask good 4096 256 173 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block17 : Certificate mask good 4352 256 186 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block18 : Certificate mask good 4608 256 161 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block19 : Certificate mask good 4864 256 179 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block20 : Certificate mask good 5120 256 224 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block21 : Certificate mask good 5376 256 215 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block22 : Certificate mask good 5632 256 77 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block23 : Certificate mask good 5888 256 171 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block24 : Certificate mask good 6144 256 58 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block25 : Certificate mask good 6400 256 66 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block26 : Certificate mask good 6656 256 16 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block27 : Certificate mask good 6912 256 130 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block28 : Certificate mask good 7168 256 220 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block29 : Certificate mask good 7424 256 194 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block30 : Certificate mask good 7680 256 43 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block31 : Certificate mask good 7936 256 165 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block32 : Certificate mask good 8192 256 34 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block33 : Certificate mask good 8448 256 125 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block34 : Certificate mask good 8704 256 16 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block35 : Certificate mask good 8960 256 123 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block36 : Certificate mask good 9216 256 38 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block37 : Certificate mask good 9472 256 144 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block38 : Certificate mask good 9728 256 18 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block39 : Certificate mask good 9984 256 128 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block40 : Certificate mask good 10240 256 8 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block41 : Certificate mask good 10496 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block42 : Certificate mask good 10752 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block43 : Certificate mask good 11008 256 80 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block44 : Certificate mask good 11264 256 175 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block45 : Certificate mask good 11520 256 162 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block46 : Certificate mask good 11776 256 12 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block47 : Certificate mask good 12032 256 146 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block48 : Certificate mask good 12288 256 177 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block49 : Certificate mask good 12544 256 188 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block50 : Certificate mask good 12800 256 158 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block51 : Certificate mask good 13056 256 179 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block52 : Certificate mask good 13312 256 221 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block53 : Certificate mask good 13568 256 227 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block54 : Certificate mask good 13824 256 76 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block55 : Certificate mask good 14080 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block56 : Certificate mask good 14336 256 16 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block57 : Certificate mask good 14592 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block58 : Certificate mask good 14848 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block59 : Certificate mask good 15104 256 117 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block60 : Certificate mask good 15360 256 219 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block61 : Certificate mask good 15616 256 193 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block62 : Certificate mask good 15872 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block63 : Certificate mask good 16128 256 165 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block64 : Certificate mask good 16384 256 158 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block65 : Certificate mask good 16640 256 179 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block66 : Certificate mask good 16896 256 82 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block67 : Certificate mask good 17152 256 158 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block68 : Certificate mask good 17408 256 202 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block69 : Certificate mask good 17664 256 190 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block70 : Certificate mask good 17920 256 80 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block71 : Certificate mask good 18176 256 161 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block72 : Certificate mask good 18432 256 146 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block73 : Certificate mask good 18688 256 165 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block74 : Certificate mask good 18944 256 48 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block75 : Certificate mask good 19200 256 144 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block76 : Certificate mask good 19456 256 202 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block77 : Certificate mask good 19712 256 196 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block78 : Certificate mask good 19968 256 78 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block79 : Certificate mask good 20224 256 154 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block80 : Certificate mask good 20480 256 223 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block81 : Certificate mask good 20736 256 209 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block82 : Certificate mask good 20992 256 174 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block83 : Certificate mask good 21248 256 192 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block84 : Certificate mask good 21504 256 242 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block85 : Certificate mask good 21760 256 245 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block86 : Certificate mask good 22016 256 121 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block87 : Certificate mask good 22272 256 181 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block88 : Certificate mask good 22528 256 66 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block89 : Certificate mask good 22784 256 90 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block90 : Certificate mask good 23040 256 16 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block91 : Certificate mask good 23296 256 139 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block92 : Certificate mask good 23552 256 244 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block93 : Certificate mask good 23808 256 216 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block94 : Certificate mask good 24064 256 46 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block95 : Certificate mask good 24320 256 168 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block96 : Certificate mask good 24576 256 30 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block97 : Certificate mask good 24832 256 121 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block98 : Certificate mask good 25088 256 12 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block99 : Certificate mask good 25344 256 123 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block100 : Certificate mask good 25600 256 44 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block101 : Certificate mask good 25856 256 144 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block102 : Certificate mask good 26112 256 18 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block103 : Certificate mask good 26368 256 129 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block104 : Certificate mask good 26624 256 14 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block105 : Certificate mask good 26880 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block106 : Certificate mask good 27136 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block107 : Certificate mask good 27392 256 58 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block108 : Certificate mask good 27648 256 175 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block109 : Certificate mask good 27904 256 164 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block110 : Certificate mask good 28160 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block111 : Certificate mask good 28416 256 147 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block112 : Certificate mask good 28672 256 181 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block113 : Certificate mask good 28928 256 196 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block114 : Certificate mask good 29184 256 167 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block115 : Certificate mask good 29440 256 194 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block116 : Certificate mask good 29696 256 244 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block117 : Certificate mask good 29952 256 233 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block118 : Certificate mask good 30208 256 87 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block119 : Certificate mask good 30464 256 176 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block120 : Certificate mask good 30720 256 18 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block121 : Certificate mask good 30976 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block122 : Certificate mask good 31232 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block123 : Certificate mask good 31488 256 117 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block124 : Certificate mask good 31744 256 243 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block125 : Certificate mask good 32000 256 218 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block126 : Certificate mask good 32256 256 12 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block127 : Certificate mask good 32512 256 166 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block128 : Certificate mask good 32768 256 80 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block129 : Certificate mask good 33024 256 116 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block130 : Certificate mask good 33280 256 42 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block131 : Certificate mask good 33536 256 112 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block132 : Certificate mask good 33792 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block133 : Certificate mask good 34048 256 162 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block134 : Certificate mask good 34304 256 42 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block135 : Certificate mask good 34560 256 145 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block136 : Certificate mask good 34816 256 50 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block137 : Certificate mask good 35072 256 58 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block138 : Certificate mask good 35328 256 28 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block139 : Certificate mask good 35584 256 104 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block140 : Certificate mask good 35840 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block141 : Certificate mask good 36096 256 167 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block142 : Certificate mask good 36352 256 38 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block143 : Certificate mask good 36608 256 143 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block144 : Certificate mask good 36864 256 100 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block145 : Certificate mask good 37120 256 120 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block146 : Certificate mask good 37376 256 60 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block147 : Certificate mask good 37632 256 122 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block148 : Certificate mask good 37888 256 222 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block149 : Certificate mask good 38144 256 186 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block150 : Certificate mask good 38400 256 52 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block151 : Certificate mask good 38656 256 169 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block152 : Certificate mask good 38912 256 50 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block153 : Certificate mask good 39168 256 58 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block154 : Certificate mask good 39424 256 16 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block155 : Certificate mask good 39680 256 104 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block156 : Certificate mask good 39936 256 171 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block157 : Certificate mask good 40192 256 182 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block158 : Certificate mask good 40448 256 38 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block159 : Certificate mask good 40704 256 164 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block160 : Certificate mask good 40960 256 16 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block161 : Certificate mask good 41216 256 50 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block162 : Certificate mask good 41472 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block163 : Certificate mask good 41728 256 84 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block164 : Certificate mask good 41984 256 26 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block165 : Certificate mask good 42240 256 129 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block166 : Certificate mask good 42496 256 6 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block167 : Certificate mask good 42752 256 114 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block168 : Certificate mask good 43008 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block169 : Certificate mask good 43264 256 24 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block170 : Certificate mask good 43520 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block171 : Certificate mask good 43776 256 22 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block172 : Certificate mask good 44032 256 120 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block173 : Certificate mask good 44288 256 132 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block174 : Certificate mask good 44544 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block175 : Certificate mask good 44800 256 129 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block176 : Certificate mask good 45056 256 168 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block177 : Certificate mask good 45312 256 169 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block178 : Certificate mask good 45568 256 129 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block179 : Certificate mask good 45824 256 174 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block180 : Certificate mask good 46080 256 212 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block181 : Certificate mask good 46336 256 219 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block182 : Certificate mask good 46592 256 58 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block183 : Certificate mask good 46848 256 166 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block184 : Certificate mask good 47104 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block185 : Certificate mask good 47360 256 22 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block186 : Certificate mask good 47616 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block187 : Certificate mask good 47872 256 76 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block188 : Certificate mask good 48128 256 208 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block189 : Certificate mask good 48384 256 185 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block190 : Certificate mask good 48640 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block191 : Certificate mask good 48896 256 160 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block192 : Certificate mask good 49152 256 181 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block193 : Certificate mask good 49408 256 192 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block194 : Certificate mask good 49664 256 83 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block195 : Certificate mask good 49920 256 171 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block196 : Certificate mask good 50176 256 217 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block197 : Certificate mask good 50432 256 208 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block198 : Certificate mask good 50688 256 81 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block199 : Certificate mask good 50944 256 168 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block200 : Certificate mask good 51200 256 157 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block201 : Certificate mask good 51456 256 184 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block202 : Certificate mask good 51712 256 52 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block203 : Certificate mask good 51968 256 153 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block204 : Certificate mask good 52224 256 218 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block205 : Certificate mask good 52480 256 204 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block206 : Certificate mask good 52736 256 81 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block207 : Certificate mask good 52992 256 162 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block208 : Certificate mask good 53248 256 210 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block209 : Certificate mask good 53504 256 208 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block210 : Certificate mask good 53760 256 178 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block211 : Certificate mask good 54016 256 196 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block212 : Certificate mask good 54272 256 248 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block213 : Certificate mask good 54528 256 248 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block214 : Certificate mask good 54784 256 147 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block215 : Certificate mask good 55040 256 195 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block216 : Certificate mask good 55296 256 66 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block217 : Certificate mask good 55552 256 90 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block218 : Certificate mask good 55808 256 16 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block219 : Certificate mask good 56064 256 140 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block220 : Certificate mask good 56320 256 245 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block221 : Certificate mask good 56576 256 214 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block222 : Certificate mask good 56832 256 46 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block223 : Certificate mask good 57088 256 170 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block224 : Certificate mask good 57344 256 42 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block225 : Certificate mask good 57600 256 108 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block226 : Certificate mask good 57856 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block227 : Certificate mask good 58112 256 110 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block228 : Certificate mask good 58368 256 34 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block229 : Certificate mask good 58624 256 136 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block230 : Certificate mask good 58880 256 8 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block231 : Certificate mask good 59136 256 107 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block232 : Certificate mask good 59392 256 8 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block233 : Certificate mask good 59648 256 16 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block234 : Certificate mask good 59904 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block235 : Certificate mask good 60160 256 44 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block236 : Certificate mask good 60416 256 161 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block237 : Certificate mask good 60672 256 166 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block238 : Certificate mask good 60928 256 8 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block239 : Certificate mask good 61184 256 143 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block240 : Certificate mask good 61440 256 199 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block241 : Certificate mask good 61696 256 205 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block242 : Certificate mask good 61952 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block243 : Certificate mask good 62208 256 195 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block244 : Certificate mask good 62464 256 241 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block245 : Certificate mask good 62720 256 236 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block246 : Certificate mask good 62976 256 88 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block247 : Certificate mask good 63232 256 179 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block248 : Certificate mask good 63488 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block249 : Certificate mask good 63744 256 24 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block250 : Certificate mask good 64000 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block251 : Certificate mask good 64256 256 76 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block252 : Certificate mask good 64512 256 238 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block253 : Certificate mask good 64768 256 216 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block254 : Certificate mask good 65024 256 8 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block255 : Certificate mask good 65280 256 168 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block256 : Certificate mask good 65536 256 151 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block257 : Certificate mask good 65792 256 174 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block258 : Certificate mask good 66048 256 93 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block259 : Certificate mask good 66304 256 165 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block260 : Certificate mask good 66560 256 208 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block261 : Certificate mask good 66816 256 199 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block262 : Certificate mask good 67072 256 86 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block263 : Certificate mask good 67328 256 176 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block264 : Certificate mask good 67584 256 74 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block265 : Certificate mask good 67840 256 74 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block266 : Certificate mask good 68096 256 33 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block267 : Certificate mask good 68352 256 143 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block268 : Certificate mask good 68608 256 207 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block269 : Certificate mask good 68864 256 202 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block270 : Certificate mask good 69120 256 48 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block271 : Certificate mask good 69376 256 162 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block272 : Certificate mask good 69632 256 195 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block273 : Certificate mask good 69888 256 193 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block274 : Certificate mask good 70144 256 166 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block275 : Certificate mask good 70400 256 192 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block276 : Certificate mask good 70656 256 224 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block277 : Certificate mask good 70912 256 222 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block278 : Certificate mask good 71168 256 102 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block279 : Certificate mask good 71424 256 187 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block280 : Certificate mask good 71680 256 74 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block281 : Certificate mask good 71936 256 80 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block282 : Certificate mask good 72192 256 24 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block283 : Certificate mask good 72448 256 141 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block284 : Certificate mask good 72704 256 226 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block285 : Certificate mask good 72960 256 204 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block286 : Certificate mask good 73216 256 49 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block287 : Certificate mask good 73472 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block288 : Certificate mask good 73728 256 130 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block289 : Certificate mask good 73984 256 148 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block290 : Certificate mask good 74240 256 88 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block291 : Certificate mask good 74496 256 149 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block292 : Certificate mask good 74752 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block293 : Certificate mask good 75008 256 182 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block294 : Certificate mask good 75264 256 79 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block295 : Certificate mask good 75520 256 167 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block296 : Certificate mask good 75776 256 12 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block297 : Certificate mask good 76032 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block298 : Certificate mask good 76288 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block299 : Certificate mask good 76544 256 126 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block300 : Certificate mask good 76800 256 188 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block301 : Certificate mask good 77056 256 199 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block302 : Certificate mask good 77312 256 12 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block303 : Certificate mask good 77568 256 154 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block304 : Certificate mask good 77824 256 203 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block305 : Certificate mask good 78080 256 198 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block306 : Certificate mask good 78336 256 175 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block307 : Certificate mask good 78592 256 192 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block308 : Certificate mask good 78848 256 222 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block309 : Certificate mask good 79104 256 231 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block310 : Certificate mask good 79360 256 101 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block311 : Certificate mask good 79616 256 187 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block312 : Certificate mask good 79872 256 99 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block313 : Certificate mask good 80128 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block314 : Certificate mask good 80384 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block315 : Certificate mask good 80640 256 135 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block316 : Certificate mask good 80896 256 226 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block317 : Certificate mask good 81152 256 202 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block318 : Certificate mask good 81408 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block319 : Certificate mask good 81664 256 170 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block320 : Certificate mask good 81920 256 211 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block321 : Certificate mask good 82176 256 210 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block322 : Certificate mask good 82432 256 109 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block323 : Certificate mask good 82688 256 195 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block324 : Certificate mask good 82944 256 243 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block325 : Certificate mask good 83200 256 220 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block326 : Certificate mask good 83456 256 101 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block327 : Certificate mask good 83712 256 183 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block328 : Certificate mask good 83968 256 169 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block329 : Certificate mask good 84224 256 203 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block330 : Certificate mask good 84480 256 61 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block331 : Certificate mask good 84736 256 164 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block332 : Certificate mask good 84992 256 238 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block333 : Certificate mask good 85248 256 232 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block334 : Certificate mask good 85504 256 89 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block335 : Certificate mask good 85760 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block336 : Certificate mask good 86016 256 233 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block337 : Certificate mask good 86272 256 234 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block338 : Certificate mask good 86528 256 200 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block339 : Certificate mask good 86784 256 207 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block340 : Certificate mask good 87040 256 250 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block341 : Certificate mask good 87296 256 251 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block342 : Certificate mask good 87552 256 176 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block343 : Certificate mask good 87808 256 219 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block344 : Certificate mask good 88064 256 115 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block345 : Certificate mask good 88320 256 125 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block346 : Certificate mask good 88576 256 67 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block347 : Certificate mask good 88832 256 166 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block348 : Certificate mask good 89088 256 247 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block349 : Certificate mask good 89344 256 223 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block350 : Certificate mask good 89600 256 72 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block351 : Certificate mask good 89856 256 175 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block352 : Certificate mask good 90112 256 42 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block353 : Certificate mask good 90368 256 128 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block354 : Certificate mask good 90624 256 30 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block355 : Certificate mask good 90880 256 136 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block356 : Certificate mask good 91136 256 90 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block357 : Certificate mask good 91392 256 148 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block358 : Certificate mask good 91648 256 30 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block359 : Certificate mask good 91904 256 131 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block360 : Certificate mask good 92160 256 32 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block361 : Certificate mask good 92416 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block362 : Certificate mask good 92672 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block363 : Certificate mask good 92928 256 74 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block364 : Certificate mask good 93184 256 185 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block365 : Certificate mask good 93440 256 194 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block366 : Certificate mask good 93696 256 20 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block367 : Certificate mask good 93952 256 156 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block368 : Certificate mask good 94208 256 243 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block369 : Certificate mask good 94464 256 238 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block370 : Certificate mask good 94720 256 196 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block371 : Certificate mask good 94976 256 221 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block372 : Certificate mask good 95232 256 247 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block373 : Certificate mask good 95488 256 238 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block374 : Certificate mask good 95744 256 106 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block375 : Certificate mask good 96000 256 193 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block376 : Certificate mask good 96256 256 40 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block377 : Certificate mask good 96512 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block378 : Certificate mask good 96768 256 6 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block379 : Certificate mask good 97024 256 129 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block380 : Certificate mask good 97280 256 249 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block381 : Certificate mask good 97536 256 226 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block382 : Certificate mask good 97792 256 20 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block383 : Certificate mask good 98048 256 170 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block384 : Certificate mask good 98304 256 48 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block385 : Certificate mask good 98560 256 102 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block386 : Certificate mask good 98816 256 20 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block387 : Certificate mask good 99072 256 108 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block388 : Certificate mask good 99328 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block389 : Certificate mask good 99584 256 161 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block390 : Certificate mask good 99840 256 16 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block391 : Certificate mask good 100096 256 146 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block392 : Certificate mask good 100352 256 26 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block393 : Certificate mask good 100608 256 52 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block394 : Certificate mask good 100864 256 6 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block395 : Certificate mask good 101120 256 90 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block396 : Certificate mask good 101376 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block397 : Certificate mask good 101632 256 166 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block398 : Certificate mask good 101888 256 24 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block399 : Certificate mask good 102144 256 144 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block400 : Certificate mask good 102400 256 86 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block401 : Certificate mask good 102656 256 112 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block402 : Certificate mask good 102912 256 28 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block403 : Certificate mask good 103168 256 116 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block404 : Certificate mask good 103424 256 223 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block405 : Certificate mask good 103680 256 178 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block406 : Certificate mask good 103936 256 36 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block407 : Certificate mask good 104192 256 168 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block408 : Certificate mask good 104448 256 24 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block409 : Certificate mask good 104704 256 52 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block410 : Certificate mask good 104960 256 6 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block411 : Certificate mask good 105216 256 98 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block412 : Certificate mask good 105472 256 169 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block413 : Certificate mask good 105728 256 178 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block414 : Certificate mask good 105984 256 18 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block415 : Certificate mask good 106240 256 162 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block416 : Certificate mask good 106496 256 14 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block417 : Certificate mask good 106752 256 78 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block418 : Certificate mask good 107008 256 12 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block419 : Certificate mask good 107264 256 84 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block420 : Certificate mask good 107520 256 20 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block421 : Certificate mask good 107776 256 127 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block422 : Certificate mask good 108032 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block423 : Certificate mask good 108288 256 110 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block424 : Certificate mask good 108544 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block425 : Certificate mask good 108800 256 12 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block426 : Certificate mask good 109056 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block427 : Certificate mask good 109312 256 16 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block428 : Certificate mask good 109568 256 98 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block429 : Certificate mask good 109824 256 120 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block430 : Certificate mask good 110080 256 6 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block431 : Certificate mask good 110336 256 115 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block432 : Certificate mask good 110592 256 175 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block433 : Certificate mask good 110848 256 179 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block434 : Certificate mask good 111104 256 130 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block435 : Certificate mask good 111360 256 179 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block436 : Certificate mask good 111616 256 223 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block437 : Certificate mask good 111872 256 231 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block438 : Certificate mask good 112128 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block439 : Certificate mask good 112384 256 167 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block440 : Certificate mask good 112640 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block441 : Certificate mask good 112896 256 20 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block442 : Certificate mask good 113152 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block443 : Certificate mask good 113408 256 80 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block444 : Certificate mask good 113664 256 217 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block445 : Certificate mask good 113920 256 188 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block446 : Certificate mask good 114176 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block447 : Certificate mask good 114432 256 163 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block448 : Certificate mask good 114688 256 192 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block449 : Certificate mask good 114944 256 198 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block450 : Certificate mask good 115200 256 97 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block451 : Certificate mask good 115456 256 183 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block452 : Certificate mask good 115712 256 232 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block453 : Certificate mask good 115968 256 225 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block454 : Certificate mask good 116224 256 93 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block455 : Certificate mask good 116480 256 181 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block456 : Certificate mask good 116736 256 175 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block457 : Certificate mask good 116992 256 192 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block458 : Certificate mask good 117248 256 53 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block459 : Certificate mask good 117504 256 158 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block460 : Certificate mask good 117760 256 231 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block461 : Certificate mask good 118016 256 223 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block462 : Certificate mask good 118272 256 86 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block463 : Certificate mask good 118528 256 173 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block464 : Certificate mask good 118784 256 235 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block465 : Certificate mask good 119040 256 227 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block466 : Certificate mask good 119296 256 191 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block467 : Certificate mask good 119552 256 210 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block468 : Certificate mask good 119808 256 239 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block469 : Certificate mask good 120064 256 246 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block470 : Certificate mask good 120320 256 173 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block471 : Certificate mask good 120576 256 205 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block472 : Certificate mask good 120832 256 77 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block473 : Certificate mask good 121088 256 98 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block474 : Certificate mask good 121344 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block475 : Certificate mask good 121600 256 162 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block476 : Certificate mask good 121856 256 251 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block477 : Certificate mask good 122112 256 229 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block478 : Certificate mask good 122368 256 49 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block479 : Certificate mask good 122624 256 174 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block480 : Certificate mask good 122880 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block481 : Certificate mask good 123136 256 104 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block482 : Certificate mask good 123392 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block483 : Certificate mask good 123648 256 98 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block484 : Certificate mask good 123904 256 22 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block485 : Certificate mask good 124160 256 138 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block486 : Certificate mask good 124416 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block487 : Certificate mask good 124672 256 111 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block488 : Certificate mask good 124928 256 6 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block489 : Certificate mask good 125184 256 24 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block490 : Certificate mask good 125440 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block491 : Certificate mask good 125696 256 36 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block492 : Certificate mask good 125952 256 159 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block493 : Certificate mask good 126208 256 163 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block494 : Certificate mask good 126464 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block495 : Certificate mask good 126720 256 143 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block496 : Certificate mask good 126976 256 232 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block497 : Certificate mask good 127232 256 242 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block498 : Certificate mask good 127488 256 178 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block499 : Certificate mask good 127744 256 216 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block500 : Certificate mask good 128000 256 252 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block501 : Certificate mask good 128256 256 242 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block502 : Certificate mask good 128512 256 113 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block503 : Certificate mask good 128768 256 199 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block504 : Certificate mask good 129024 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block505 : Certificate mask good 129280 256 32 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block506 : Certificate mask good 129536 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block507 : Certificate mask good 129792 256 80 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block508 : Certificate mask good 130048 256 244 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block509 : Certificate mask good 130304 256 231 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block510 : Certificate mask good 130560 256 6 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block511 : Certificate mask good 130816 256 168 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block512 : Certificate mask good 131072 256 94 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block513 : Certificate mask good 131328 256 116 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block514 : Certificate mask good 131584 256 46 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block515 : Certificate mask good 131840 256 118 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block516 : Certificate mask good 132096 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block517 : Certificate mask good 132352 256 153 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block518 : Certificate mask good 132608 256 44 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block519 : Certificate mask good 132864 256 138 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block520 : Certificate mask good 133120 256 34 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block521 : Certificate mask good 133376 256 62 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block522 : Certificate mask good 133632 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block523 : Certificate mask good 133888 256 104 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block524 : Certificate mask good 134144 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block525 : Certificate mask good 134400 256 166 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block526 : Certificate mask good 134656 256 26 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block527 : Certificate mask good 134912 256 134 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block528 : Certificate mask good 135168 256 163 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block529 : Certificate mask good 135424 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block530 : Certificate mask good 135680 256 159 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block531 : Certificate mask good 135936 256 173 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block532 : Certificate mask good 136192 256 224 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block533 : Certificate mask good 136448 256 209 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block534 : Certificate mask good 136704 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block535 : Certificate mask good 136960 256 168 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block536 : Certificate mask good 137216 256 36 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block537 : Certificate mask good 137472 256 62 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block538 : Certificate mask good 137728 256 6 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block539 : Certificate mask good 137984 256 102 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block540 : Certificate mask good 138240 256 220 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block541 : Certificate mask good 138496 256 187 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block542 : Certificate mask good 138752 256 22 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block543 : Certificate mask good 139008 256 165 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block544 : Certificate mask good 139264 256 16 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block545 : Certificate mask good 139520 256 106 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block546 : Certificate mask good 139776 256 12 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block547 : Certificate mask good 140032 256 114 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block548 : Certificate mask good 140288 256 44 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block549 : Certificate mask good 140544 256 135 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block550 : Certificate mask good 140800 256 12 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block551 : Certificate mask good 141056 256 115 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block552 : Certificate mask good 141312 256 8 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block553 : Certificate mask good 141568 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block554 : Certificate mask good 141824 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block555 : Certificate mask good 142080 256 68 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block556 : Certificate mask good 142336 256 150 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block557 : Certificate mask good 142592 256 157 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block558 : Certificate mask good 142848 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block559 : Certificate mask good 143104 256 133 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block560 : Certificate mask good 143360 256 169 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block561 : Certificate mask good 143616 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block562 : Certificate mask good 143872 256 151 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block563 : Certificate mask good 144128 256 168 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block564 : Certificate mask good 144384 256 221 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block565 : Certificate mask good 144640 256 223 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block566 : Certificate mask good 144896 256 61 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block567 : Certificate mask good 145152 256 167 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block568 : Certificate mask good 145408 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block569 : Certificate mask good 145664 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block570 : Certificate mask good 145920 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block571 : Certificate mask good 146176 256 104 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block572 : Certificate mask good 146432 256 219 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block573 : Certificate mask good 146688 256 184 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block574 : Certificate mask good 146944 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block575 : Certificate mask good 147200 256 164 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block576 : Certificate mask good 147456 256 106 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block577 : Certificate mask good 147712 256 144 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block578 : Certificate mask good 147968 256 72 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block579 : Certificate mask good 148224 256 141 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block580 : Certificate mask good 148480 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block581 : Certificate mask good 148736 256 164 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block582 : Certificate mask good 148992 256 72 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block583 : Certificate mask good 149248 256 142 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block584 : Certificate mask good 149504 256 72 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block585 : Certificate mask good 149760 256 96 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block586 : Certificate mask good 150016 256 30 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block587 : Certificate mask good 150272 256 118 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block588 : Certificate mask good 150528 256 176 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block589 : Certificate mask good 150784 256 177 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block590 : Certificate mask good 151040 256 44 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block591 : Certificate mask good 151296 256 134 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block592 : Certificate mask good 151552 256 223 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block593 : Certificate mask good 151808 256 209 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block594 : Certificate mask good 152064 256 174 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block595 : Certificate mask good 152320 256 192 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block596 : Certificate mask good 152576 256 242 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block597 : Certificate mask good 152832 256 245 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block598 : Certificate mask good 153088 256 88 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block599 : Certificate mask good 153344 256 170 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block600 : Certificate mask good 153600 256 54 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block601 : Certificate mask good 153856 256 82 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block602 : Certificate mask good 154112 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block603 : Certificate mask good 154368 256 110 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block604 : Certificate mask good 154624 256 244 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block605 : Certificate mask good 154880 256 216 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block606 : Certificate mask good 155136 256 38 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block607 : Certificate mask good 155392 256 165 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block608 : Certificate mask good 155648 256 8 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block609 : Certificate mask good 155904 256 98 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block610 : Certificate mask good 156160 256 8 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block611 : Certificate mask good 156416 256 108 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block612 : Certificate mask good 156672 256 26 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block613 : Certificate mask good 156928 256 135 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block614 : Certificate mask good 157184 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block615 : Certificate mask good 157440 256 118 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block616 : Certificate mask good 157696 256 12 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block617 : Certificate mask good 157952 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block618 : Certificate mask good 158208 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block619 : Certificate mask good 158464 256 50 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block620 : Certificate mask good 158720 256 152 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block621 : Certificate mask good 158976 256 157 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block622 : Certificate mask good 159232 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block623 : Certificate mask good 159488 256 136 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block624 : Certificate mask good 159744 256 132 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block625 : Certificate mask good 160000 256 179 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block626 : Certificate mask good 160256 256 167 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block627 : Certificate mask good 160512 256 194 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block628 : Certificate mask good 160768 256 244 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block629 : Certificate mask good 161024 256 233 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block630 : Certificate mask good 161280 256 74 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block631 : Certificate mask good 161536 256 168 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block632 : Certificate mask good 161792 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block633 : Certificate mask good 162048 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block634 : Certificate mask good 162304 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block635 : Certificate mask good 162560 256 104 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block636 : Certificate mask good 162816 256 243 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block637 : Certificate mask good 163072 256 218 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block638 : Certificate mask good 163328 256 6 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block639 : Certificate mask good 163584 256 166 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block640 : Certificate mask good 163840 256 22 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block641 : Certificate mask good 164096 256 68 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block642 : Certificate mask good 164352 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block643 : Certificate mask good 164608 256 82 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block644 : Certificate mask good 164864 256 164 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block645 : Certificate mask good 165120 256 130 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block646 : Certificate mask good 165376 256 6 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block647 : Certificate mask good 165632 256 116 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block648 : Certificate mask good 165888 256 12 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block649 : Certificate mask good 166144 256 14 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block650 : Certificate mask good 166400 256 6 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block651 : Certificate mask good 166656 256 66 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block652 : Certificate mask good 166912 256 166 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block653 : Certificate mask good 167168 256 144 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block654 : Certificate mask good 167424 256 16 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block655 : Certificate mask good 167680 256 130 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block656 : Certificate mask good 167936 256 78 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block657 : Certificate mask good 168192 256 96 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block658 : Certificate mask good 168448 256 20 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block659 : Certificate mask good 168704 256 86 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block660 : Certificate mask good 168960 256 220 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block661 : Certificate mask good 169216 256 165 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block662 : Certificate mask good 169472 256 22 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block663 : Certificate mask good 169728 256 160 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block664 : Certificate mask good 169984 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block665 : Certificate mask good 170240 256 32 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block666 : Certificate mask good 170496 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block667 : Certificate mask good 170752 256 46 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block668 : Certificate mask good 171008 256 160 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block669 : Certificate mask good 171264 256 173 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block670 : Certificate mask good 171520 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block671 : Certificate mask good 171776 256 157 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block672 : Certificate mask good 172032 256 8 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block673 : Certificate mask good 172288 256 38 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block674 : Certificate mask good 172544 256 6 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block675 : Certificate mask good 172800 256 38 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block676 : Certificate mask good 173056 256 16 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block677 : Certificate mask good 173312 256 96 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block678 : Certificate mask good 173568 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block679 : Certificate mask good 173824 256 94 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block680 : Certificate mask good 174080 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block681 : Certificate mask good 174336 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block682 : Certificate mask good 174592 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block683 : Certificate mask good 174848 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block684 : Certificate mask good 175104 256 76 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block685 : Certificate mask good 175360 256 84 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block686 : Certificate mask good 175616 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block687 : Certificate mask good 175872 256 70 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block688 : Certificate mask good 176128 256 132 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block689 : Certificate mask good 176384 256 149 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block690 : Certificate mask good 176640 256 116 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block691 : Certificate mask good 176896 256 146 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block692 : Certificate mask good 177152 256 196 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block693 : Certificate mask good 177408 256 182 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block694 : Certificate mask good 177664 256 18 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block695 : Certificate mask good 177920 256 161 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block696 : Certificate mask good 178176 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block697 : Certificate mask good 178432 256 18 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block698 : Certificate mask good 178688 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block699 : Certificate mask good 178944 256 66 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block700 : Certificate mask good 179200 256 186 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block701 : Certificate mask good 179456 256 179 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block702 : Certificate mask good 179712 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block703 : Certificate mask good 179968 256 152 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block704 : Certificate mask good 180224 256 181 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block705 : Certificate mask good 180480 256 192 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block706 : Certificate mask good 180736 256 77 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block707 : Certificate mask good 180992 256 168 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block708 : Certificate mask good 181248 256 217 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block709 : Certificate mask good 181504 256 208 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block710 : Certificate mask good 181760 256 67 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block711 : Certificate mask good 182016 256 163 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block712 : Certificate mask good 182272 256 132 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block713 : Certificate mask good 182528 256 167 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block714 : Certificate mask good 182784 256 42 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block715 : Certificate mask good 183040 256 151 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block716 : Certificate mask good 183296 256 218 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block717 : Certificate mask good 183552 256 204 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block718 : Certificate mask good 183808 256 73 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block719 : Certificate mask good 184064 256 162 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block720 : Certificate mask good 184320 256 210 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block721 : Certificate mask good 184576 256 208 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block722 : Certificate mask good 184832 256 178 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block723 : Certificate mask good 185088 256 196 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block724 : Certificate mask good 185344 256 248 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block725 : Certificate mask good 185600 256 248 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block726 : Certificate mask good 185856 256 147 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block727 : Certificate mask good 186112 256 195 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block728 : Certificate mask good 186368 256 60 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block729 : Certificate mask good 186624 256 78 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block730 : Certificate mask good 186880 256 8 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block731 : Certificate mask good 187136 256 115 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block732 : Certificate mask good 187392 256 245 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block733 : Certificate mask good 187648 256 212 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block734 : Certificate mask good 187904 256 30 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block735 : Certificate mask good 188160 256 169 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block736 : Certificate mask good 188416 256 8 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block737 : Certificate mask good 188672 256 18 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block738 : Certificate mask good 188928 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block739 : Certificate mask good 189184 256 36 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block740 : Certificate mask good 189440 256 22 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block741 : Certificate mask good 189696 256 98 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block742 : Certificate mask good 189952 256 6 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block743 : Certificate mask good 190208 256 64 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block744 : Certificate mask good 190464 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block745 : Certificate mask good 190720 256 16 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block746 : Certificate mask good 190976 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block747 : Certificate mask good 191232 256 32 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block748 : Certificate mask good 191488 256 144 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block749 : Certificate mask good 191744 256 154 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block750 : Certificate mask good 192000 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block751 : Certificate mask good 192256 256 126 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block752 : Certificate mask good 192512 256 199 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block753 : Certificate mask good 192768 256 205 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block754 : Certificate mask good 193024 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block755 : Certificate mask good 193280 256 195 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block756 : Certificate mask good 193536 256 241 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block757 : Certificate mask good 193792 256 236 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block758 : Certificate mask good 194048 256 80 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block759 : Certificate mask good 194304 256 170 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block760 : Certificate mask good 194560 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block761 : Certificate mask good 194816 256 14 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block762 : Certificate mask good 195072 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block763 : Certificate mask good 195328 256 60 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block764 : Certificate mask good 195584 256 238 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block765 : Certificate mask good 195840 256 216 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block766 : Certificate mask good 196096 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block767 : Certificate mask good 196352 256 165 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block768 : Certificate mask good 196608 256 151 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block769 : Certificate mask good 196864 256 174 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block770 : Certificate mask good 197120 256 93 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block771 : Certificate mask good 197376 256 165 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block772 : Certificate mask good 197632 256 208 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block773 : Certificate mask good 197888 256 199 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block774 : Certificate mask good 198144 256 86 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block775 : Certificate mask good 198400 256 176 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block776 : Certificate mask good 198656 256 74 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block777 : Certificate mask good 198912 256 74 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block778 : Certificate mask good 199168 256 33 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block779 : Certificate mask good 199424 256 141 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block780 : Certificate mask good 199680 256 207 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block781 : Certificate mask good 199936 256 202 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block782 : Certificate mask good 200192 256 48 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block783 : Certificate mask good 200448 256 160 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block784 : Certificate mask good 200704 256 195 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block785 : Certificate mask good 200960 256 193 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block786 : Certificate mask good 201216 256 166 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block787 : Certificate mask good 201472 256 192 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block788 : Certificate mask good 201728 256 224 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block789 : Certificate mask good 201984 256 222 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block790 : Certificate mask good 202240 256 102 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block791 : Certificate mask good 202496 256 187 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block792 : Certificate mask good 202752 256 74 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block793 : Certificate mask good 203008 256 80 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block794 : Certificate mask good 203264 256 24 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block795 : Certificate mask good 203520 256 139 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block796 : Certificate mask good 203776 256 226 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block797 : Certificate mask good 204032 256 204 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block798 : Certificate mask good 204288 256 49 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block799 : Certificate mask good 204544 256 170 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block800 : Certificate mask good 204800 256 130 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block801 : Certificate mask good 205056 256 148 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block802 : Certificate mask good 205312 256 88 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block803 : Certificate mask good 205568 256 149 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block804 : Certificate mask good 205824 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block805 : Certificate mask good 206080 256 182 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block806 : Certificate mask good 206336 256 79 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block807 : Certificate mask good 206592 256 167 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block808 : Certificate mask good 206848 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block809 : Certificate mask good 207104 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block810 : Certificate mask good 207360 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block811 : Certificate mask good 207616 256 126 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block812 : Certificate mask good 207872 256 188 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block813 : Certificate mask good 208128 256 199 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block814 : Certificate mask good 208384 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block815 : Certificate mask good 208640 256 154 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block816 : Certificate mask good 208896 256 203 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block817 : Certificate mask good 209152 256 198 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block818 : Certificate mask good 209408 256 175 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block819 : Certificate mask good 209664 256 192 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block820 : Certificate mask good 209920 256 222 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block821 : Certificate mask good 210176 256 231 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block822 : Certificate mask good 210432 256 101 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block823 : Certificate mask good 210688 256 187 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block824 : Certificate mask good 210944 256 99 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block825 : Certificate mask good 211200 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block826 : Certificate mask good 211456 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block827 : Certificate mask good 211712 256 135 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block828 : Certificate mask good 211968 256 226 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block829 : Certificate mask good 212224 256 202 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block830 : Certificate mask good 212480 256 14 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block831 : Certificate mask good 212736 256 170 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block832 : Certificate mask good 212992 256 211 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block833 : Certificate mask good 213248 256 210 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block834 : Certificate mask good 213504 256 109 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block835 : Certificate mask good 213760 256 195 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block836 : Certificate mask good 214016 256 243 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block837 : Certificate mask good 214272 256 220 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block838 : Certificate mask good 214528 256 101 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block839 : Certificate mask good 214784 256 183 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block840 : Certificate mask good 215040 256 169 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block841 : Certificate mask good 215296 256 203 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block842 : Certificate mask good 215552 256 61 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block843 : Certificate mask good 215808 256 164 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block844 : Certificate mask good 216064 256 238 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block845 : Certificate mask good 216320 256 232 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block846 : Certificate mask good 216576 256 89 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block847 : Certificate mask good 216832 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block848 : Certificate mask good 217088 256 233 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block849 : Certificate mask good 217344 256 234 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block850 : Certificate mask good 217600 256 200 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block851 : Certificate mask good 217856 256 207 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block852 : Certificate mask good 218112 256 250 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block853 : Certificate mask good 218368 256 251 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block854 : Certificate mask good 218624 256 176 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block855 : Certificate mask good 218880 256 219 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block856 : Certificate mask good 219136 256 115 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block857 : Certificate mask good 219392 256 125 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block858 : Certificate mask good 219648 256 67 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block859 : Certificate mask good 219904 256 166 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block860 : Certificate mask good 220160 256 247 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block861 : Certificate mask good 220416 256 223 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block862 : Certificate mask good 220672 256 72 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block863 : Certificate mask good 220928 256 175 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block864 : Certificate mask good 221184 256 28 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block865 : Certificate mask good 221440 256 128 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block866 : Certificate mask good 221696 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block867 : Certificate mask good 221952 256 136 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block868 : Certificate mask good 222208 256 88 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block869 : Certificate mask good 222464 256 148 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block870 : Certificate mask good 222720 256 20 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block871 : Certificate mask good 222976 256 131 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block872 : Certificate mask good 223232 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block873 : Certificate mask good 223488 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block874 : Certificate mask good 223744 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block875 : Certificate mask good 224000 256 50 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block876 : Certificate mask good 224256 256 185 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block877 : Certificate mask good 224512 256 194 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block878 : Certificate mask good 224768 256 18 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block879 : Certificate mask good 225024 256 156 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block880 : Certificate mask good 225280 256 243 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block881 : Certificate mask good 225536 256 238 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block882 : Certificate mask good 225792 256 196 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block883 : Certificate mask good 226048 256 221 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block884 : Certificate mask good 226304 256 247 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block885 : Certificate mask good 226560 256 238 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block886 : Certificate mask good 226816 256 106 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block887 : Certificate mask good 227072 256 193 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block888 : Certificate mask good 227328 256 22 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block889 : Certificate mask good 227584 256 56 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block890 : Certificate mask good 227840 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block891 : Certificate mask good 228096 256 127 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block892 : Certificate mask good 228352 256 249 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block893 : Certificate mask good 228608 256 226 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block894 : Certificate mask good 228864 256 14 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block895 : Certificate mask good 229120 256 170 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block896 : Certificate mask good 229376 256 26 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block897 : Certificate mask good 229632 256 102 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block898 : Certificate mask good 229888 256 12 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block899 : Certificate mask good 230144 256 104 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block900 : Certificate mask good 230400 256 166 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block901 : Certificate mask good 230656 256 152 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block902 : Certificate mask good 230912 256 14 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block903 : Certificate mask good 231168 256 132 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block904 : Certificate mask good 231424 256 18 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block905 : Certificate mask good 231680 256 30 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block906 : Certificate mask good 231936 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block907 : Certificate mask good 232192 256 58 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block908 : Certificate mask good 232448 256 168 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block909 : Certificate mask good 232704 256 158 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block910 : Certificate mask good 232960 256 16 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block911 : Certificate mask good 233216 256 134 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block912 : Certificate mask good 233472 256 74 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block913 : Certificate mask good 233728 256 88 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block914 : Certificate mask good 233984 256 28 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block915 : Certificate mask good 234240 256 100 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block916 : Certificate mask good 234496 256 223 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block917 : Certificate mask good 234752 256 177 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block918 : Certificate mask good 235008 256 30 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block919 : Certificate mask good 235264 256 165 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block920 : Certificate mask good 235520 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block921 : Certificate mask good 235776 256 40 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block922 : Certificate mask good 236032 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block923 : Certificate mask good 236288 256 62 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block924 : Certificate mask good 236544 256 164 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block925 : Certificate mask good 236800 256 175 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block926 : Certificate mask good 237056 256 14 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block927 : Certificate mask good 237312 256 151 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block928 : Certificate mask good 237568 256 8 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block929 : Certificate mask good 237824 256 34 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block930 : Certificate mask good 238080 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block931 : Certificate mask good 238336 256 54 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block932 : Certificate mask good 238592 256 30 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block933 : Certificate mask good 238848 256 100 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block934 : Certificate mask good 239104 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block935 : Certificate mask good 239360 256 88 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block936 : Certificate mask good 239616 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block937 : Certificate mask good 239872 256 30 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block938 : Certificate mask good 240128 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block939 : Certificate mask good 240384 256 20 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block940 : Certificate mask good 240640 256 64 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block941 : Certificate mask good 240896 256 102 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block942 : Certificate mask good 241152 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block943 : Certificate mask good 241408 256 100 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block944 : Certificate mask good 241664 256 166 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block945 : Certificate mask good 241920 256 172 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block946 : Certificate mask good 242176 256 129 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block947 : Certificate mask good 242432 256 173 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block948 : Certificate mask good 242688 256 223 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block949 : Certificate mask good 242944 256 231 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block950 : Certificate mask good 243200 256 24 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block951 : Certificate mask good 243456 256 162 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block952 : Certificate mask good 243712 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block953 : Certificate mask good 243968 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block954 : Certificate mask good 244224 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block955 : Certificate mask good 244480 256 52 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block956 : Certificate mask good 244736 256 217 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block957 : Certificate mask good 244992 256 185 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block958 : Certificate mask good 245248 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block959 : Certificate mask good 245504 256 161 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block960 : Certificate mask good 245760 256 192 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block961 : Certificate mask good 246016 256 198 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block962 : Certificate mask good 246272 256 97 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block963 : Certificate mask good 246528 256 183 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block964 : Certificate mask good 246784 256 232 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block965 : Certificate mask good 247040 256 225 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block966 : Certificate mask good 247296 256 93 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block967 : Certificate mask good 247552 256 181 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block968 : Certificate mask good 247808 256 175 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block969 : Certificate mask good 248064 256 192 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block970 : Certificate mask good 248320 256 53 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block971 : Certificate mask good 248576 256 158 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block972 : Certificate mask good 248832 256 231 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block973 : Certificate mask good 249088 256 223 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block974 : Certificate mask good 249344 256 86 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block975 : Certificate mask good 249600 256 173 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block976 : Certificate mask good 249856 256 235 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block977 : Certificate mask good 250112 256 227 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block978 : Certificate mask good 250368 256 191 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block979 : Certificate mask good 250624 256 210 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block980 : Certificate mask good 250880 256 239 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block981 : Certificate mask good 251136 256 246 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block982 : Certificate mask good 251392 256 173 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block983 : Certificate mask good 251648 256 205 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block984 : Certificate mask good 251904 256 77 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block985 : Certificate mask good 252160 256 98 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block986 : Certificate mask good 252416 256 10 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block987 : Certificate mask good 252672 256 162 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block988 : Certificate mask good 252928 256 251 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block989 : Certificate mask good 253184 256 229 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block990 : Certificate mask good 253440 256 49 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block991 : Certificate mask good 253696 256 174 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block992 : Certificate mask good 253952 256 12 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block993 : Certificate mask good 254208 256 36 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block994 : Certificate mask good 254464 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block995 : Certificate mask good 254720 256 24 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block996 : Certificate mask good 254976 256 32 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block997 : Certificate mask good 255232 256 124 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block998 : Certificate mask good 255488 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block999 : Certificate mask good 255744 256 76 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1000 : Certificate mask good 256000 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1001 : Certificate mask good 256256 256 8 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1002 : Certificate mask good 256512 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1003 : Certificate mask good 256768 256 28 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1004 : Certificate mask good 257024 256 122 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1005 : Certificate mask good 257280 256 159 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1006 : Certificate mask good 257536 256 0 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1007 : Certificate mask good 257792 256 114 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1008 : Certificate mask good 258048 256 232 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1009 : Certificate mask good 258304 256 242 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1010 : Certificate mask good 258560 256 178 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1011 : Certificate mask good 258816 256 216 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1012 : Certificate mask good 259072 256 252 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1013 : Certificate mask good 259328 256 242 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1014 : Certificate mask good 259584 256 113 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1015 : Certificate mask good 259840 256 199 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1016 : Certificate mask good 260096 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1017 : Certificate mask good 260352 256 22 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1018 : Certificate mask good 260608 256 2 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1019 : Certificate mask good 260864 256 48 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1020 : Certificate mask good 261120 256 244 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1021 : Certificate mask good 261376 256 231 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1022 : Certificate mask good 261632 256 4 := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem block1023 : Certificate mask good 261888 256 169 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem certificate : Certificate mask good 0 (2 ^ 18) 124174 :=
  (join (join (join (join (join (join (join (join (join (join block0 block1) (join block2 block3))
                (join (join block4 block5) (join block6 block7)))
              (join (join (join block8 block9) (join block10 block11))
                (join (join block12 block13) (join block14 block15))))
            (join (join (join (join block16 block17) (join block18 block19))
                (join (join block20 block21) (join block22 block23)))
              (join (join (join block24 block25) (join block26 block27))
                (join (join block28 block29) (join block30 block31)))))
          (join (join (join (join (join block32 block33) (join block34 block35))
                (join (join block36 block37) (join block38 block39)))
              (join (join (join block40 block41) (join block42 block43))
                (join (join block44 block45) (join block46 block47))))
            (join (join (join (join block48 block49) (join block50 block51))
                (join (join block52 block53) (join block54 block55)))
              (join (join (join block56 block57) (join block58 block59))
                (join (join block60 block61) (join block62 block63))))))
        (join (join (join (join (join (join block64 block65) (join block66 block67))
                (join (join block68 block69) (join block70 block71)))
              (join (join (join block72 block73) (join block74 block75))
                (join (join block76 block77) (join block78 block79))))
            (join (join (join (join block80 block81) (join block82 block83))
                (join (join block84 block85) (join block86 block87)))
              (join (join (join block88 block89) (join block90 block91))
                (join (join block92 block93) (join block94 block95)))))
          (join (join (join (join (join block96 block97) (join block98 block99))
                (join (join block100 block101) (join block102 block103)))
              (join (join (join block104 block105) (join block106 block107))
                (join (join block108 block109) (join block110 block111))))
            (join (join (join (join block112 block113) (join block114 block115))
                (join (join block116 block117) (join block118 block119)))
              (join (join (join block120 block121) (join block122 block123))
                (join (join block124 block125) (join block126 block127)))))))
      (join (join (join (join (join (join (join block128 block129) (join block130 block131))
                (join (join block132 block133) (join block134 block135)))
              (join (join (join block136 block137) (join block138 block139))
                (join (join block140 block141) (join block142 block143))))
            (join (join (join (join block144 block145) (join block146 block147))
                (join (join block148 block149) (join block150 block151)))
              (join (join (join block152 block153) (join block154 block155))
                (join (join block156 block157) (join block158 block159)))))
          (join (join (join (join (join block160 block161) (join block162 block163))
                (join (join block164 block165) (join block166 block167)))
              (join (join (join block168 block169) (join block170 block171))
                (join (join block172 block173) (join block174 block175))))
            (join (join (join (join block176 block177) (join block178 block179))
                (join (join block180 block181) (join block182 block183)))
              (join (join (join block184 block185) (join block186 block187))
                (join (join block188 block189) (join block190 block191))))))
        (join (join (join (join (join (join block192 block193) (join block194 block195))
                (join (join block196 block197) (join block198 block199)))
              (join (join (join block200 block201) (join block202 block203))
                (join (join block204 block205) (join block206 block207))))
            (join (join (join (join block208 block209) (join block210 block211))
                (join (join block212 block213) (join block214 block215)))
              (join (join (join block216 block217) (join block218 block219))
                (join (join block220 block221) (join block222 block223)))))
          (join (join (join (join (join block224 block225) (join block226 block227))
                (join (join block228 block229) (join block230 block231)))
              (join (join (join block232 block233) (join block234 block235))
                (join (join block236 block237) (join block238 block239))))
            (join (join (join (join block240 block241) (join block242 block243))
                (join (join block244 block245) (join block246 block247)))
              (join (join (join block248 block249) (join block250 block251))
                (join (join block252 block253) (join block254 block255))))))))
    (join (join (join (join (join (join (join (join block256 block257) (join block258 block259))
                (join (join block260 block261) (join block262 block263)))
              (join (join (join block264 block265) (join block266 block267))
                (join (join block268 block269) (join block270 block271))))
            (join (join (join (join block272 block273) (join block274 block275))
                (join (join block276 block277) (join block278 block279)))
              (join (join (join block280 block281) (join block282 block283))
                (join (join block284 block285) (join block286 block287)))))
          (join (join (join (join (join block288 block289) (join block290 block291))
                (join (join block292 block293) (join block294 block295)))
              (join (join (join block296 block297) (join block298 block299))
                (join (join block300 block301) (join block302 block303))))
            (join (join (join (join block304 block305) (join block306 block307))
                (join (join block308 block309) (join block310 block311)))
              (join (join (join block312 block313) (join block314 block315))
                (join (join block316 block317) (join block318 block319))))))
        (join (join (join (join (join (join block320 block321) (join block322 block323))
                (join (join block324 block325) (join block326 block327)))
              (join (join (join block328 block329) (join block330 block331))
                (join (join block332 block333) (join block334 block335))))
            (join (join (join (join block336 block337) (join block338 block339))
                (join (join block340 block341) (join block342 block343)))
              (join (join (join block344 block345) (join block346 block347))
                (join (join block348 block349) (join block350 block351)))))
          (join (join (join (join (join block352 block353) (join block354 block355))
                (join (join block356 block357) (join block358 block359)))
              (join (join (join block360 block361) (join block362 block363))
                (join (join block364 block365) (join block366 block367))))
            (join (join (join (join block368 block369) (join block370 block371))
                (join (join block372 block373) (join block374 block375)))
              (join (join (join block376 block377) (join block378 block379))
                (join (join block380 block381) (join block382 block383)))))))
      (join (join (join (join (join (join (join block384 block385) (join block386 block387))
                (join (join block388 block389) (join block390 block391)))
              (join (join (join block392 block393) (join block394 block395))
                (join (join block396 block397) (join block398 block399))))
            (join (join (join (join block400 block401) (join block402 block403))
                (join (join block404 block405) (join block406 block407)))
              (join (join (join block408 block409) (join block410 block411))
                (join (join block412 block413) (join block414 block415)))))
          (join (join (join (join (join block416 block417) (join block418 block419))
                (join (join block420 block421) (join block422 block423)))
              (join (join (join block424 block425) (join block426 block427))
                (join (join block428 block429) (join block430 block431))))
            (join (join (join (join block432 block433) (join block434 block435))
                (join (join block436 block437) (join block438 block439)))
              (join (join (join block440 block441) (join block442 block443))
                (join (join block444 block445) (join block446 block447))))))
        (join (join (join (join (join (join block448 block449) (join block450 block451))
                (join (join block452 block453) (join block454 block455)))
              (join (join (join block456 block457) (join block458 block459))
                (join (join block460 block461) (join block462 block463))))
            (join (join (join (join block464 block465) (join block466 block467))
                (join (join block468 block469) (join block470 block471)))
              (join (join (join block472 block473) (join block474 block475))
                (join (join block476 block477) (join block478 block479)))))
          (join (join (join (join (join block480 block481) (join block482 block483))
                (join (join block484 block485) (join block486 block487)))
              (join (join (join block488 block489) (join block490 block491))
                (join (join block492 block493) (join block494 block495))))
            (join (join (join (join block496 block497) (join block498 block499))
                (join (join block500 block501) (join block502 block503)))
              (join (join (join block504 block505) (join block506 block507))
                (join (join block508 block509) (join block510 block511)))))))))
  (join (join (join (join (join (join (join (join (join block512 block513) (join block514 block515))
                (join (join block516 block517) (join block518 block519)))
              (join (join (join block520 block521) (join block522 block523))
                (join (join block524 block525) (join block526 block527))))
            (join (join (join (join block528 block529) (join block530 block531))
                (join (join block532 block533) (join block534 block535)))
              (join (join (join block536 block537) (join block538 block539))
                (join (join block540 block541) (join block542 block543)))))
          (join (join (join (join (join block544 block545) (join block546 block547))
                (join (join block548 block549) (join block550 block551)))
              (join (join (join block552 block553) (join block554 block555))
                (join (join block556 block557) (join block558 block559))))
            (join (join (join (join block560 block561) (join block562 block563))
                (join (join block564 block565) (join block566 block567)))
              (join (join (join block568 block569) (join block570 block571))
                (join (join block572 block573) (join block574 block575))))))
        (join (join (join (join (join (join block576 block577) (join block578 block579))
                (join (join block580 block581) (join block582 block583)))
              (join (join (join block584 block585) (join block586 block587))
                (join (join block588 block589) (join block590 block591))))
            (join (join (join (join block592 block593) (join block594 block595))
                (join (join block596 block597) (join block598 block599)))
              (join (join (join block600 block601) (join block602 block603))
                (join (join block604 block605) (join block606 block607)))))
          (join (join (join (join (join block608 block609) (join block610 block611))
                (join (join block612 block613) (join block614 block615)))
              (join (join (join block616 block617) (join block618 block619))
                (join (join block620 block621) (join block622 block623))))
            (join (join (join (join block624 block625) (join block626 block627))
                (join (join block628 block629) (join block630 block631)))
              (join (join (join block632 block633) (join block634 block635))
                (join (join block636 block637) (join block638 block639)))))))
      (join (join (join (join (join (join (join block640 block641) (join block642 block643))
                (join (join block644 block645) (join block646 block647)))
              (join (join (join block648 block649) (join block650 block651))
                (join (join block652 block653) (join block654 block655))))
            (join (join (join (join block656 block657) (join block658 block659))
                (join (join block660 block661) (join block662 block663)))
              (join (join (join block664 block665) (join block666 block667))
                (join (join block668 block669) (join block670 block671)))))
          (join (join (join (join (join block672 block673) (join block674 block675))
                (join (join block676 block677) (join block678 block679)))
              (join (join (join block680 block681) (join block682 block683))
                (join (join block684 block685) (join block686 block687))))
            (join (join (join (join block688 block689) (join block690 block691))
                (join (join block692 block693) (join block694 block695)))
              (join (join (join block696 block697) (join block698 block699))
                (join (join block700 block701) (join block702 block703))))))
        (join (join (join (join (join (join block704 block705) (join block706 block707))
                (join (join block708 block709) (join block710 block711)))
              (join (join (join block712 block713) (join block714 block715))
                (join (join block716 block717) (join block718 block719))))
            (join (join (join (join block720 block721) (join block722 block723))
                (join (join block724 block725) (join block726 block727)))
              (join (join (join block728 block729) (join block730 block731))
                (join (join block732 block733) (join block734 block735)))))
          (join (join (join (join (join block736 block737) (join block738 block739))
                (join (join block740 block741) (join block742 block743)))
              (join (join (join block744 block745) (join block746 block747))
                (join (join block748 block749) (join block750 block751))))
            (join (join (join (join block752 block753) (join block754 block755))
                (join (join block756 block757) (join block758 block759)))
              (join (join (join block760 block761) (join block762 block763))
                (join (join block764 block765) (join block766 block767))))))))
    (join (join (join (join (join (join (join (join block768 block769) (join block770 block771))
                (join (join block772 block773) (join block774 block775)))
              (join (join (join block776 block777) (join block778 block779))
                (join (join block780 block781) (join block782 block783))))
            (join (join (join (join block784 block785) (join block786 block787))
                (join (join block788 block789) (join block790 block791)))
              (join (join (join block792 block793) (join block794 block795))
                (join (join block796 block797) (join block798 block799)))))
          (join (join (join (join (join block800 block801) (join block802 block803))
                (join (join block804 block805) (join block806 block807)))
              (join (join (join block808 block809) (join block810 block811))
                (join (join block812 block813) (join block814 block815))))
            (join (join (join (join block816 block817) (join block818 block819))
                (join (join block820 block821) (join block822 block823)))
              (join (join (join block824 block825) (join block826 block827))
                (join (join block828 block829) (join block830 block831))))))
        (join (join (join (join (join (join block832 block833) (join block834 block835))
                (join (join block836 block837) (join block838 block839)))
              (join (join (join block840 block841) (join block842 block843))
                (join (join block844 block845) (join block846 block847))))
            (join (join (join (join block848 block849) (join block850 block851))
                (join (join block852 block853) (join block854 block855)))
              (join (join (join block856 block857) (join block858 block859))
                (join (join block860 block861) (join block862 block863)))))
          (join (join (join (join (join block864 block865) (join block866 block867))
                (join (join block868 block869) (join block870 block871)))
              (join (join (join block872 block873) (join block874 block875))
                (join (join block876 block877) (join block878 block879))))
            (join (join (join (join block880 block881) (join block882 block883))
                (join (join block884 block885) (join block886 block887)))
              (join (join (join block888 block889) (join block890 block891))
                (join (join block892 block893) (join block894 block895)))))))
      (join (join (join (join (join (join (join block896 block897) (join block898 block899))
                (join (join block900 block901) (join block902 block903)))
              (join (join (join block904 block905) (join block906 block907))
                (join (join block908 block909) (join block910 block911))))
            (join (join (join (join block912 block913) (join block914 block915))
                (join (join block916 block917) (join block918 block919)))
              (join (join (join block920 block921) (join block922 block923))
                (join (join block924 block925) (join block926 block927)))))
          (join (join (join (join (join block928 block929) (join block930 block931))
                (join (join block932 block933) (join block934 block935)))
              (join (join (join block936 block937) (join block938 block939))
                (join (join block940 block941) (join block942 block943))))
            (join (join (join (join block944 block945) (join block946 block947))
                (join (join block948 block949) (join block950 block951)))
              (join (join (join block952 block953) (join block954 block955))
                (join (join block956 block957) (join block958 block959))))))
        (join (join (join (join (join (join block960 block961) (join block962 block963))
                (join (join block964 block965) (join block966 block967)))
              (join (join (join block968 block969) (join block970 block971))
                (join (join block972 block973) (join block974 block975))))
            (join (join (join (join block976 block977) (join block978 block979))
                (join (join block980 block981) (join block982 block983)))
              (join (join (join block984 block985) (join block986 block987))
                (join (join block988 block989) (join block990 block991)))))
          (join (join (join (join (join block992 block993) (join block994 block995))
                (join (join block996 block997) (join block998 block999)))
              (join (join (join block1000 block1001) (join block1002 block1003))
                (join (join block1004 block1005) (join block1006 block1007))))
            (join (join (join (join block1008 block1009) (join block1010 block1011))
                (join (join block1012 block1013) (join block1014 block1015)))
              (join (join (join block1016 block1017) (join block1018 block1019))
                (join (join block1020 block1021) (join block1022 block1023))))))))))

theorem indepNum18_lower : 124174 ≤ OMA.S_oeis_a006946.indepNum 18 :=
  DeBruijnProjectModel.indepNum_lower (witness_safe (good_at certificate)) (witness_card certificate)

end DeBruijnOrder18

namespace OMA.R_oeis_a006946_R2_H1_R1

open OMA.S_oeis_a006946

private theorem necklaces19 : binaryNecklaces 19 = 27596 := by decide +kernel

/-- Exact sizes at orders 18 and 19, from the checked witness and the general upper bound. -/
theorem eighteen_nineteen : indepNum 18 = 124174 ∧ indepNum 19 = 248347 := by
  have lift : 2 * indepNum 18 ≤ indepNum 19 + 1 :=
    DeBruijnOddFiniteLift.one_step_lower (n := 18) (by decide)
  have lower := DeBruijnOrder18.indepNum18_lower
  have upper := DeBruijnOddUpper.upper_bound 19 (by decide) (by decide)
  rw [necklaces19, show 2 ^ 19 = (524288 : ℕ) by decide] at upper
  exact ⟨by omega, by omega⟩

/-- Prime odd orders have no proper nonconstant rotation periods. -/
def H1 : Prop := ∀ n : ℕ, 21 ≤ n → n.Prime →
  2 ^ n + 2 ≤ 2 * indepNum n + binaryNecklaces n

/-- Composite odd orders can also have shorter nonconstant rotation orbits. -/
def H2 : Prop := ∀ n : ℕ, 21 ≤ n → Odd n → ¬ n.Prime →
  2 ^ n + 2 ≤ 2 * indepNum n + binaryNecklaces n

theorem main : H1 → H2 → OMA.R_oeis_a006946_R2.H1 := by
  intro prime composite n positive odd
  apply le_antisymm (DeBruijnOddUpper.upper_bound n positive odd)
  by_cases nineteen : n = 19
  · subst n
    rw [eighteen_nineteen.2, necklaces19]
    decide
  by_cases small : n ≤ 17
  · exact DeBruijnOddFiniteMain.finite_lower (fun _ h => DeBruijnOddFiniteLift.one_step_lower h)
      DeBruijnSmallLower.indepNum2_lower DeBruijnSmallLower.indepNum4_lower
      DeBruijnSmallLower.indepNum6_lower DeBruijnSmallLower.indepNum8_lower
      DeBruijnSmallLower.indepNum10_lower DeBruijnSmallLower.indepNum12_lower
      DeBruijnLower14.indepNum14_lower DeBruijnOrder16.indepNum16_lower positive odd small
  · have large : 21 ≤ n := by obtain ⟨k, hk⟩ := odd; omega
    by_cases p : n.Prime
    · exact prime n large p
    · exact composite n large odd p

end OMA.R_oeis_a006946_R2_H1_R1

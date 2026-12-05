import OMAReductions.R_oeis_a006946_R2

/-!
# Independence number of the binary de Bruijn graph at odd orders

For n = 2h+1, color each (n−1)-bit word u using the imaginary part of its
Fourier coefficient at frequency h. The n-words going from a positive prefix
to a negative suffix form an independent set. It excludes both nonconstant
neighbors of the all-one word, so that word can be added.

Count the cut by cyclic rotations. Along a nonzero Fourier orbit the angle
advances by 2πh/n. Lifting half-plane colors to integer half-turns proves
that there is exactly one monochromatic edge, with either choice on the axis.
For vanishing coefficients, the omitted bit is uniquely determined by the
remaining n−1 bits. This permits an alternating coloring of the projected
zero orbits with at most one monochromatic edge per orbit. The necklace
count, balance of the two cut directions, and the sharp upper bound now
give 2 * indepNum n + binaryNecklaces n = 2^n + 2.

Upper inequality: Lichiardopol, Discrete Mathematics 306 (2006),
https://doi.org/10.1016/j.disc.2005.10.032.
The Lean upper bound and necklace identification below are adapted from
@BulletproofXXII's note #505395 and PR #120579 (commit e757c08d14a548e209c46a2662265c29f0eb0a85).
The Fourier construction was published by Ragnar Groot Koerkamp in October
2026, crediting Bryce Kille (https://curiouscoding.nl/posts/optimal-sampling/).
For the previously published statement for simple graphs, see @honggyu420:
https://github.com/honggyu420/open-math-agents/blob/83845f9828c85eab4cafc9dee85a71b7bd637c01/research/debruijn-independence/odd-proof.md
This file supplies a Lean formalization of that known result.
Source: https://oeis.org/A006946
-- Credit: @liquidk
-/
-- uses note #505395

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


namespace OddBruijn
abbrev rotation := DeBruijnOddRuns.rotate
noncomputable abbrev orbitLabel {n : ℕ} [NeZero n] := @DeBruijnOrbitIdentification.label n _
theorem exists_rot_of_label_eq {n : ℕ} [NeZero n] {w v : Fin n → Bool}
    (he : orbitLabel w = orbitLabel v) : ∃ k : Fin n, (rotation n ^ k.val) v = w :=
  DeBruijnOrbitIdentification.label_eq_exists_rotation he

theorem labels_card (n : ℕ) [NeZero n] :
    Fintype.card (Bool ⊕ DeBruijnOrbitIdentification.Factors n) = OMA.S_oeis_a006946.binaryNecklaces n := by
  classical
  rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_coe, Nat.add_comm]
  exact DeBruijnOrbitIdentification.cycles_eq_necklaces _
end OddBruijn

namespace OddBruijn
open OMA.S_oeis_a006946 OMA.R_oeis_a006946_R2

abbrev Word (n : ℕ) := Fin n → Bool

def wordPrefix {n : ℕ} (w : Word (n+1)) : Word n := fun i => w i.castSucc
def suffix {n : ℕ} (w : Word (n+1)) : Word n := fun i => w i.succ
def ones (n : ℕ) : Word n := fun _ => true

def missingFirst (n : ℕ) : Word (n+1) := Fin.cases false (fun _ => true)
def missingLast (n : ℕ) : Word (n+1) := Fin.lastCases false (fun _ => true)

def cut {n : ℕ} (c : Word n → Bool) : Finset (Word (n+1)) :=
  Finset.univ.filter (fun w => c (wordPrefix w) = true ∧ c (suffix w) = false)

@[simp] lemma mem_cut {n} {c : Word n → Bool} {w} :
    w ∈ cut c ↔ c (wordPrefix w) = true ∧ c (suffix w) = false := by simp [cut]

lemma shift_iff {n : ℕ} {u v : Word (n+1)} : shiftsTo u v ↔ suffix u = wordPrefix v := by
  constructor
  · intro h
    funext i
    exact h i.val (by have := i.isLt; omega)
  · intro h i hi
    exact congrFun h ⟨i,by omega⟩

lemma cut_independent {n : ℕ} (c : Word n → Bool) : isIndependent (cut c) := by
  intro u hu v hv huv
  obtain ⟨pu,su⟩ := mem_cut.mp hu
  obtain ⟨pv,sv⟩ := mem_cut.mp hv
  rcases huv.2 with h | h
  · rw [shift_iff.mp h,pv] at su
    contradiction
  · rw [shift_iff.mp h,pu] at sv
    contradiction

lemma ones_not_mem_cut {n : ℕ} (c : Word n → Bool) : ones (n+1) ∉ cut c := by
  intro h
  obtain ⟨ha,hb⟩ := mem_cut.mp h
  change c (ones n) = true at ha
  change c (ones n) = false at hb
  simp_all

/-- An incoming nonconstant neighbor of the all-one word begins with zero.
Its prefix has exactly that zero. -/
lemma prefix_of_shift_into_ones {m : ℕ} {w : Word (m+2)} (hne : w ≠ ones _)
    (h : shiftsTo w (ones _)) : wordPrefix w = missingFirst m := by
  have hs : suffix w = ones (m+1) := shift_iff.mp h
  have h0 : w 0 = false := by
    cases hv : w 0
    · rfl
    · apply False.elim ∘ hne
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hv
      · exact congrFun hs j
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h0
  · simpa [missingFirst,wordPrefix,suffix,ones] using congrFun hs j.castSucc

/-- An outgoing nonconstant neighbor of the all-one word ends with zero.
Its suffix has exactly that zero. -/
lemma suffix_of_shift_out_of_ones {m : ℕ} {w : Word (m+2)} (hne : w ≠ ones _)
    (h : shiftsTo (ones _) w) : suffix w = missingLast m := by
  have hp : wordPrefix w = ones (m+1) := (shift_iff.mp h).symm
  have hl : w (Fin.last (m+1)) = false := by
    cases hv : w (Fin.last (m+1))
    · rfl
    · apply False.elim ∘ hne
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · exact hv
      · exact congrFun hp j
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [missingLast,suffix] using hl
  · simpa [missingLast,suffix,wordPrefix,ones] using congrFun hp j.succ

/-- Adjoining the all-one word to a directed cut preserves independence
under two explicit boundary colors. -/
lemma cut_insert_independent {m : ℕ} (c : Word (m+1) → Bool)
    (hfirst : c (missingFirst m) = false) (hlast : c (missingLast m) = true) :
    isIndependent (insert (ones (m+2)) (cut c)) := by
  have safe {w} (hw : w ∈ cut c) : ¬ deBruijnAdj w (ones _) := by
    intro ⟨hne,hs⟩
    obtain ⟨cp,cs⟩ := mem_cut.mp hw
    rcases hs with hs | hs
    · rw [prefix_of_shift_into_ones hne hs,hfirst] at cp
      contradiction
    · rw [suffix_of_shift_out_of_ones hne hs,hlast] at cs
      contradiction
  intro u hu v hv huv
  rcases Finset.mem_insert.mp hu with rfl | hu
  · rcases Finset.mem_insert.mp hv with rfl | hv
    · exact huv.1 rfl
    · exact safe hv ⟨huv.1.symm,huv.2.symm⟩
  · rcases Finset.mem_insert.mp hv with rfl | hv
    · exact safe hu huv
    · exact cut_independent c _ hu _ hv huv

lemma cut_plus_one_le {m : ℕ} (c : Word (m+1) → Bool)
    (hfirst : c (missingFirst m) = false) (hlast : c (missingLast m) = true) :
    (cut c).card + 1 ≤ indepNum (m+2) := by
  have h := le_independence (cut_insert_independent c hfirst hlast)
  rwa [Finset.card_insert_of_notMem (ones_not_mem_cut c)] at h

lemma formula_one : 2 * indepNum 1 + binaryNecklaces 1 = 2^1 + 2 := by
  obtain ⟨S,hS,hc⟩ := maximum_exists 1
  have hub : S.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    by_contra hn
    exact hS _ hu _ hv ⟨hn,Or.inl (by intro i hi; omega)⟩
  have single : isIndependent ({ones 1} : Finset (Word 1)) := by
    intro u hu v hv h
    simp only [Finset.mem_singleton] at hu hv
    exact h.1 (hu.trans hv.symm)
  have hlow := le_independence single
  simp only [Finset.card_singleton] at hlow
  have hN : binaryNecklaces 1 = 2 := by decide
  omega

end OddBruijn

namespace OddBruijn
open OMA.S_oeis_a006946 DeBruijnOddChain

def Mono {n : ℕ} (c : Word n → Bool) (w : Word (n+1)) : Prop :=
  c (wordPrefix w) = c (suffix w)

/-- Distinct monochrome words have distinct rotation necklaces. -/
def UniqueMono {n : ℕ} (c : Word n → Bool) : Prop :=
  ∀ (w : Word (n+1)) (k : Fin (n+1)), Mono c w → Mono c ((rotation (n+1) ^ k.val) w) →
    (rotation (n+1) ^ k.val) w = w

lemma prefix_rotate {n : ℕ} (w : Word (n+1)) : wordPrefix (rotation (n+1) w) = suffix w :=
  (shift_iff.mp (shifts_rotate w)).symm

/-- Counting directed transitions and ties. Rotation balances the two directions. -/
theorem cut_balance {n : ℕ} (c : Word n → Bool) :
    2 * (cut c).card + (Finset.univ.filter (fun w : Word (n+1) => c (wordPrefix w) = c (suffix w))).card = 2 ^ (n+1) := by
  classical
  let p := fun w : Word (n+1) => c (wordPrefix w)
  let s := fun w : Word (n+1) => c (suffix w)
  have same : (∑ w, (if s w = true then 1 else 0 : ℕ)) =
      ∑ w, (if p w = true then 1 else 0 : ℕ) := by
    simpa only [p, s, prefix_rotate] using
      Equiv.sum_comp (rotation (n+1)) (fun w : Word (n+1) => if c (wordPrefix w) = true then (1 : ℕ) else 0)
  have localBalance (w : Word (n+1)) :
    2 * (if p w = true ∧ s w = false then 1 else 0 : ℕ) + (if p w = s w then 1 else 0) +
      (if s w = true then 1 else 0) = 1 + (if p w = true then 1 else 0) := by
    cases p w <;> cases s w <;> decide
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun w _ => localBalance w)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, same,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at total
  have h := Nat.add_right_cancel total
  simpa only [p,s,cut,Finset.sum_boole,Nat.cast_id,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin] using h

/-- Each monochrome rotation edge labels a different necklace. Constant words are
included in both the domain and the orbit count. -/
theorem mono_le_necklaces {n : ℕ} (c : Word n → Bool) (hu : UniqueMono c) :
    (Finset.univ.filter (fun w : Word (n+1) => c (wordPrefix w) = c (suffix w))).card ≤
      binaryNecklaces (n+1) := by
  classical
  let M := Finset.univ.filter (fun w : Word (n+1) => c (wordPrefix w) = c (suffix w))
  let L := fun w : M => orbitLabel w.val
  have inj : Function.Injective L := by
    intro a b hab
    obtain ⟨k,hk⟩ := exists_rot_of_label_eq hab
    have ha : Mono c a.val := (Finset.mem_filter.mp a.property).2
    have hb : Mono c b.val := (Finset.mem_filter.mp b.property).2
    apply Subtype.ext
    have h := hu b.val k hb (hk ▸ ha)
    exact hk.symm.trans h
  have hc := Fintype.card_le_of_injective L inj
  rwa [Fintype.card_coe,labels_card] at hc

theorem formula_from_coloring {m : ℕ} (ho : Odd (m+2)) (c : Word (m+1) → Bool)
    (hf : c (missingFirst m) = false) (hl : c (missingLast m) = true)
    (hu : UniqueMono c) :
    2 * indepNum (m+2) + binaryNecklaces (m+2) = 2 ^ (m+2) + 2 := by
  have ub := DeBruijnOddUpper.upper_bound (m+2) (by omega) ho
  have lo := cut_plus_one_le c hf hl
  have bal := cut_balance c
  have tie := mono_le_necklaces c hu
  change 2 * (cut c).card + _ = 2 ^ (m+2) at bal
  change _ ≤ binaryNecklaces (m+2) at tie
  omega

theorem odd_from_colorings
    (h : ∀ m : ℕ, Odd (m+2) → ∃ c : Word (m+1) → Bool,
      c (missingFirst m) = false ∧ c (missingLast m) = true ∧ UniqueMono c) :
    OMA.R_oeis_a006946_R2.H1 := by
  rintro (_ | _ | m) hn ho
  · omega
  · exact formula_one
  · obtain ⟨c,hf,hl,hu⟩ := h m ho
    exact formula_from_coloring ho c hf hl hu

end OddBruijn

namespace DeBruijnGeometry

/-- In units of π, a colored point belongs to the closed unit interval indexed by an
integer of the corresponding parity. An integral phase allows either color. -/
lemma colored_interval (x : ℝ) (c : Bool)
    (hp : 0 < Real.sin (Real.pi * x) → c = true)
    (hm : Real.sin (Real.pi * x) < 0 → c = false) :
    ∃ m : ℤ, (m : ℝ) ≤ x ∧ x ≤ (m : ℝ) + 1 ∧ (c = true ↔ Even m) := by
  let m := ⌊x⌋
  have hlo : (m : ℝ) ≤ x := Int.floor_le _
  have hhi : x < (m : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases h : c = true ↔ Even m
  · exact ⟨m, hlo, hhi.le, h⟩
  have hx : x = (m : ℝ) := by
    by_contra hne
    have hu := lt_of_le_of_ne hlo (Ne.symm hne)
    have hsin : 0 < Real.sin (Real.pi * (x - m)) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos (by linarith)) (by nlinarith only [Real.pi_pos, mul_lt_mul_of_pos_left hhi Real.pi_pos])
    have heq : Real.sin (Real.pi * x) = (-1 : ℝ) ^ m * Real.sin (Real.pi * (x - m)) := by
      convert Real.sin_add_int_mul_pi (Real.pi * (x - m)) m using 2
      ring
    rcases Int.even_or_odd m with hev | hod
    · rw [hev.neg_one_zpow, one_mul] at heq
      exact h ⟨fun _ => hev, fun _ => hp (heq ▸ hsin)⟩
    · rw [hod.neg_one_zpow, neg_one_mul] at heq
      have hc := hm (by linarith)
      exact h (by simp [hc, Int.not_even_iff_odd.mpr hod])
  refine ⟨m - 1, ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · simp only [Int.even_iff] at h ⊢
    cases c <;> simp_all <;> omega

/-- A regular (2h+1)-gon viewed in steps of h crosses a line through its center
on every edge except one. Ties at vertices on the line may be colored either way. -/
theorem polygon_equal_edges (h : ℕ) (hh : 0 < h) (u : ℝ) (c : ℕ → Bool)
    (period : c (2*h+1) = c 0)
    (hp : ∀ k : ℕ, 0 < Real.sin (Real.pi * (u + k * ((2*(h:ℝ))/(2*h+1)))) → c k = true)
    (hm : ∀ k : ℕ, Real.sin (Real.pi * (u + k * ((2*(h:ℝ))/(2*h+1)))) < 0 → c k = false) :
    ((Finset.range (2*h+1)).filter fun k => c k = c (k+1)).card = 1 := by
  let n := 2*h+1
  let d : ℝ := (2*h)/(2*h+1 : ℝ)
  let x (k : ℕ) : ℝ := u + k*d
  choose m hlo hhi hcolor using fun k => colored_interval (x k) (c k) (hp k) (hm k)
  have hden : 0 < 2*(h : ℝ)+1 := by positivity
  have hd0 : 0 < d := div_pos (by positivity) hden
  have hd1 : d < 1 := (div_lt_one hden).mpr (by linarith)
  have hstep (k : ℕ) : x (k+1) = x k + d := by simp [x, add_mul, add_assoc]
  have hend : x n = x 0 + 2*(h : ℝ) := by
    simp [x, n, d]
    field_simp
  have step (k : ℕ) : m (k+1) = m k ∨ m (k+1) = m k + 1 := by
    have hl := hlo k
    have hr := hhi k
    have hl' := hlo (k+1)
    have hr' := hhi (k+1)
    rw [hstep] at hl' hr'
    have h1 : m k < m (k+1) + 1 := by exact_mod_cast (show (m k : ℝ) < (m (k+1) : ℝ) + 1 by linarith)
    have h2 : m (k+1) < m k + 2 := by exact_mod_cast (show (m (k+1) : ℝ) < (m k : ℝ) + 2 by linarith)
    omega
  have hsame (j k : ℕ) : c j = c k ↔ (m j % 2 = 0 ↔ m k % 2 = 0) := by
    rw [← Int.even_iff, ← Int.even_iff, ← hcolor, ← hcolor]
    cases c j <;> cases c k <;> simp
  have endLift : m n = m 0 + 2 * (h : ℤ) := by
    have hl := hlo 0
    have hr := hhi 0
    have hl' := hlo n
    have hr' := hhi n
    rw [hend] at hl' hr'
    have low : m 0 + 2*(h : ℤ) ≤ m n + 1 := by exact_mod_cast (show (m 0 : ℝ) + 2*(h : ℝ) ≤ (m n : ℝ) + 1 by linarith)
    have high : m n ≤ m 0 + 2*(h : ℤ) + 1 := by exact_mod_cast (show (m n : ℝ) ≤ (m 0 : ℝ) + 2*(h : ℝ) + 1 by linarith)
    have hp := (hsame n 0).mp period
    omega
  have count (j : ℕ) : (((Finset.range j).filter fun k => c k = c (k+1)).card : ℤ) + (m j - m 0) = j := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain h | h := step j
      · have hc : c j = c (j+1) := (hsame _ _).mpr (by rw [h])
        have hn : j ∉ (Finset.range j).filter (fun k => c k = c (k+1)) := by simp
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hc, Finset.card_insert_of_notMem hn]
        push_cast
        omega
      · have hc : c j ≠ c (j+1) := fun he => by
          have := (hsame _ _).mp he
          omega
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hc]
        push_cast
        omega
  have hc := count n
  rw [endLift] at hc
  dsimp [n] at hc ⊢
  omega

/-- The unique monochromatic edge of a regular odd polygon determines its index. -/
lemma polygon_mono_index {n : ℕ} {c : ℕ → Bool}
    (hone : ((Finset.range n).filter fun k => c k = c (k+1)).card = 1)
    {j k : ℕ} (hj : j < n) (hk : k < n)
    (hcj : c j = c (j+1)) (hck : c k = c (k+1)) : j = k :=
  Finset.card_le_one.mp hone.le j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hcj⟩)
    k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hck⟩)

end DeBruijnGeometry

namespace DeBruijnPhase

/-- The real phase advances towards the opposite half-plane on a regular necklace.
Reflecting the argument in π/2 lets the rotation use a positive step. -/
theorem reflected_phase (v : ℕ → ℂ) (d : ℝ)
    (step : ∀ k, v (k+1) * Complex.exp ((d : ℂ) * Complex.I) = v k) (k : ℕ) :
    (v k).im = ‖v 0‖ * Real.sin (Real.pi - (v 0).arg + (k:ℝ)*d) := by
  have polar (i : ℕ) : v i = (‖v 0‖ : ℂ) *
      Complex.exp ((((v 0).arg - (i:ℝ)*d : ℝ) : ℂ) * Complex.I) := by
    induction i with
    | zero => simp
    | succ i ih =>
      apply mul_right_cancel₀ (Complex.exp_ne_zero ((d:ℂ) * Complex.I))
      rw [step, ih, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
  rw [polar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im]
  congr 1
  rw [show Real.pi - (v 0).arg + (k:ℝ)*d =
    Real.pi - ((v 0).arg - (k:ℝ)*d) by ring, Real.sin_pi_sub]

end DeBruijnPhase

namespace DeBruijnPhase

theorem regular_orbit (h : ℕ) (hh : 0 < h) {W U : Type*} [Finite W]
    (r : Equiv.Perm W) (state : W → U) (score : U → ℝ) (v : W → ℂ)
    (period : r ^ (2*h+1) = 1)
    (rot : ∀ w, v (r w) * Complex.exp
      (((Real.pi * (2*(h:ℝ)/(2*h+1)) : ℝ) : ℂ)*Complex.I) = v w)
    (im : ∀ w, score (state w) = (v w).im) :
    ∀ c : U → Bool, (∀ u, 0 < score u → c u = true) →
      (∀ u, score u < 0 → c u = false) →
      ∀ x y, ¬ v x = 0 → r.SameCycle x y →
        c (state x) = c (state (r x)) → c (state y) = c (state (r y)) → x = y := by
  intro c pos neg x y hx orbit eqx eqy
  let n := 2*h+1
  let d : ℝ := 2*(h:ℝ)/(2*h+1)
  let seq (k : ℕ) := (r ^ k) x
  let colors (k : ℕ) := c (state (seq k))
  have seq_succ (k) : seq (k+1) = r (seq k) := by
    simp only [seq, pow_succ', Equiv.Perm.mul_apply]
  have seq_zero : seq 0 = x := rfl
  have seq_per : seq n = seq 0 := by simp [seq, n, period]
  let phase : ℝ := (Real.pi - (v x).arg) / Real.pi
  have scale_pos : 0 < ‖v x‖ := norm_pos_iff.mpr hx
  have phases (k : ℕ) :
      score (state (seq k)) = ‖v x‖ * Real.sin (Real.pi * (phase + k * d)) := by
    rw [im, reflected_phase (fun k => v (seq k)) (Real.pi * d) (fun k => by
      rw [seq_succ]; exact rot _) k]
    rw [seq_zero]
    congr 2
    dsimp [phase]
    field_simp [Real.pi_ne_zero]
  have unique := DeBruijnGeometry.polygon_equal_edges h hh phase colors
    (by change c (state (seq n)) = c (state (seq 0)); rw [seq_per])
    (fun k ht => pos _ (by rw [phases]; exact mul_pos scale_pos ht))
    (fun k ht => neg _ (by rw [phases]; exact mul_neg_of_pos_of_neg scale_pos ht))
  obtain ⟨i,hi⟩ := orbit.exists_nat_pow_eq
  let j := i % n
  have hj : j < n := Nat.mod_lt _ (by dsimp [n]; omega)
  have sq : seq j = y := by
    have pe : r ^ j = r ^ i := calc
      r ^ j = r ^ (i % n + n * (i / n)) := by rw [pow_add, pow_mul, period, one_pow, mul_one]
      _ = r ^ i := congrArg (r ^ ·) (Nat.mod_add_div i n)
    exact (congrArg (fun f : Equiv.Perm W => f x) pe).trans hi
  let edges := (Finset.range n).filter fun k => colors k = colors (k+1)
  have mem (k : ℕ) (hk : k < n) (eq : c (state (seq k)) = c (state (r (seq k)))) :
      k ∈ edges :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, by simpa only [colors,seq_succ] using eq⟩
  have zero_mem := mem 0 (by dsimp [n]; omega) (by simpa only [seq_zero] using eqx)
  have j_mem := mem j hj (by simpa only [sq] using eqy)
  have card : edges.card ≤ 1 := unique.le
  have hj0 : 0 = j := Finset.card_le_one.mp card 0 zero_mem j j_mem
  exact (congrArg seq hj0).trans sq

end DeBruijnPhase

namespace DeBruijnFourier

noncomputable def coeff {n : ℕ} (z : ℂ) (w : Fin n → Bool) : ℂ :=
  ∑ j : Fin n, if w j then z ^ j.val else 0

noncomputable def score {m : ℕ} (z : ℂ) (u : Fin m → Bool) : ℂ :=
  ∑ j : Fin m, if u j then z ^ (j.val + 1) else 0

theorem coeff_split {m : ℕ} (z : ℂ) (w : Fin (m+1) → Bool) :
    coeff z w = (if w 0 then 1 else 0) + score z (fun j => w j.succ) := by
  rw [coeff, Fin.sum_univ_succ]
  simp [score, Fin.val_succ]

theorem score_im_suffix {m : ℕ} (z : ℂ) (w : Fin (m+1) → Bool) :
    (score z (fun j => w j.succ)).im = (coeff z w).im := by
  rw [coeff_split]
  cases w 0 <;> simp

theorem zero_suffix_injective {m : ℕ} {z : ℂ} {w v : Fin (m+1) → Bool}
    (hw : coeff z w = 0) (hv : coeff z v = 0)
    (eq : (fun j : Fin m => w j.succ) = fun j => v j.succ) : w = v := by
  rw [coeff_split, eq] at hw
  rw [coeff_split] at hv
  have heads : w 0 = v 0 := by
    by_contra ne
    cases ha : w 0 <;> cases hb : v 0 <;> simp_all
  funext i
  exact Fin.cases heads (fun j => congrFun eq j) i

theorem coeff_rotate_mul {m : ℕ} {z : ℂ} (hz : z^(m+1) = 1)
    (w : Fin (m+1) → Bool) :
    coeff z (fun i => w (finRotate (m+1) i)) * z = coeff z w := by
  rw [coeff, Fin.sum_univ_castSucc, add_mul, Finset.sum_mul, coeff_split, score]
  have rot (i : Fin m) : finRotate (m+1) i.castSucc = i.succ :=
    finRotate_of_lt i.isLt
  simp only [rot, finRotate_last, Fin.val_castSucc, Fin.val_last]
  have term (i : Fin m) :
      (if w i.succ then z ^ i.val else 0) * z = if w i.succ then z^(i.val+1) else 0 := by
    cases w i.succ <;> simp [pow_succ]
  simp_rw [term]
  rw [add_comm]
  congr 1
  cases w 0 <;> simp [← pow_succ, hz]

theorem score_true {m : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z (m+1)) (hm : 0 < m) :
    score z (fun _ : Fin m => true) = -1 := by
  have ge : coeff z (fun _ : Fin (m+1) => true) = 0 := by
    simpa [coeff, Fin.sum_univ_eq_sum_range] using hz.geom_sum_eq_zero (by omega)
  rw [coeff_split] at ge
  simpa using (eq_neg_of_add_eq_zero_left (by simpa [add_comm] using ge :
      score z (fun _ : Fin m => true) + 1 = 0))

theorem score_hole {m : ℕ} (z : ℂ) (i : Fin m) :
    score z (fun j => decide (j ≠ i)) = score z (fun _ : Fin m => true) - z^(i.val+1) := by
  apply eq_sub_iff_add_eq.mpr
  unfold score
  simp only [decide_eq_true_eq, ite_not, ite_true]
  calc
    _ = (∑ j : Fin m, ((if j = i then 0 else z^(j.val+1)) + (if j = i then z^(j.val+1) else 0))) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = _ := Finset.sum_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]

theorem incoming_score_neg {m : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z (m+2))
    (him : 0 < z.im) :
    (score z (fun j : Fin (m+1) => decide (j ≠ 0))).im < 0 := by
  rw [score_hole, score_true hz (by omega)]
  simpa using him

theorem outgoing_score_pos {m : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z (m+2))
    (him : 0 < z.im) :
    0 < (score z (fun j : Fin (m+1) => decide (j ≠ Fin.last m))).im := by
  rw [score_hole, score_true hz (by omega), Fin.val_last]
  have hne := hz.ne_zero (by omega)
  have e : z^(m+1) = z⁻¹ := by
    apply mul_right_cancel₀ hne
    rw [← pow_succ, hz.pow_eq_one, inv_mul_cancel₀ hne]
  rw [e, Complex.sub_im, Complex.inv_im]
  simp only [Complex.neg_im, Complex.one_im, neg_zero, zero_sub, neg_div, neg_neg]
  exact div_pos him (Complex.normSq_pos.mpr hne)

noncomputable def root (h : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((h : ℂ) / (↑(2*h+1 : ℕ) : ℂ)))

theorem primitive_root (h : ℕ) : IsPrimitiveRoot (root h) (2*h+1) :=
  Complex.isPrimitiveRoot_exp_of_coprime h _ (by omega)
    ((Nat.coprime_mul_right_add_right h 1 2).mpr (Nat.coprime_one_right _))

theorem root_as_angle (h : ℕ) :
    root h = Complex.exp (((2 * Real.pi * h / (2*h+1 : ℝ) : ℝ) : ℂ) * Complex.I) := by
  unfold root
  congr 1
  push_cast
  ring

theorem root_im_pos {h : ℕ} (hh : 0 < h) : 0 < (root h).im := by
  rw [root_as_angle, Complex.exp_ofReal_mul_I_im]
  have pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [Real.pi_pos]

end DeBruijnFourier

namespace DeBruijnFourier

theorem root_as_step (h : ℕ) :
    root h = Complex.exp (((Real.pi * (2*h / (2*h+1) : ℝ) : ℝ) : ℂ) * Complex.I) := by
  rw [root_as_angle]
  congr 3
  ring

end DeBruijnFourier

namespace DeBruijnTieColors

/-- In a finite permutation one can alternate two colors on every cycle except at a
single designated edge. This also applies to cycles of length one. -/
theorem exists_cycle_coloring {W : Type*} [Finite W] (r : Equiv.Perm W) :
    ∃ c : W → Bool, ∀ x y, r.SameCycle x y →
      c x = c (r x) → c y = c (r y) → x = y := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid r)
  let label : W → Q := fun w => Quotient.mk _ w
  let rep : W → W := fun w => (label w).out
  have rep_eq {x y : W} (h : r.SameCycle x y) : rep x = rep y :=
    congrArg Quotient.out (Quotient.sound h : label x = label y)
  have connected (x : W) : r.SameCycle (rep x) x := by
    exact Quotient.exact (Quotient.out_eq (label x))
  have reach (x : W) : ∃ k : ℕ, (r ^ k) (rep x) = x :=
    (connected x).exists_nat_pow_eq
  let pos : W → ℕ := fun x => Nat.find (reach x)
  have at_pos (x : W) : (r ^ pos x) (rep x) = x := Nat.find_spec (reach x)
  have next_pos (x : W) (hn : r x ≠ rep x) : pos (r x) = pos x + 1 := by
    have hre : rep (r x) = rep x := rep_eq (by simp [Equiv.Perm.SameCycle.rfl])
    have step (k : ℕ) (v : W) : (r ^ (k + 1)) v = r ((r ^ k) v) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    have ub : pos (r x) ≤ pos x + 1 := Nat.find_min' (reach (r x)) (by
      rw [hre, step, at_pos])
    have nonzero : pos (r x) ≠ 0 := by
      intro hz
      have e := at_pos (r x)
      rw [hz, pow_zero, hre] at e
      exact hn e.symm
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
    have e := at_pos (r x)
    rw [hj, hre, step] at e
    have lb : pos x ≤ j := Nat.find_min' (reach x) (r.injective e)
    omega
  let color : W → Bool := fun x => decide (pos x % 2 = 0)
  have last (x : W) (he : color x = color (r x)) : r x = rep x := by
    by_contra hn
    have h := next_pos x hn
    change decide (pos x % 2 = 0) = decide (pos (r x) % 2 = 0) at he
    simp only [decide_eq_decide] at he
    omega
  exact ⟨color,fun x y h hx hy =>
    r.injective ((last x hx).trans ((rep_eq h).trans (last y hy).symm))⟩

/-- The color of a projected state can be prescribed by its unique zero-coefficient
word. Outside that subset it keeps an arbitrary initial coloring. -/
theorem extend_projected_colors {W U : Type*} (zero : W → Prop) (state : W → U)
    (inj : Set.InjOn state {w | zero w}) (special : W → Bool) (base : U → Bool) :
    ∃ c : U → Bool,
      (∀ w, zero w → c (state w) = special w) ∧
      (∀ u, (∀ w, zero w → state w ≠ u) → c u = base u) := by
  classical
  let c := fun u : U => if h : ∃ w, zero w ∧ state w = u then special h.choose else base u
  refine ⟨c,?_,?_⟩
  · intro w hw
    have hex : ∃ v, zero v ∧ state v = state w := ⟨w,hw,rfl⟩
    exact (dif_pos hex).trans (congrArg special (inj hex.choose_spec.1 hw hex.choose_spec.2))
  · intro u hu
    exact dif_neg (by rintro ⟨w,hw,e⟩; exact hu w hw e)


/-- Glue the two colorings: a signed state may be changed only on the axis.
The zero-coefficient rotations then alternate around their own disjoint cycles. -/
theorem color_orbits {W U : Type*} [Finite W] (r : Equiv.Perm W)
    (state : W → U) (score : U → ℝ) (zero : W → Prop)
    (invariant : ∀ {x y}, r.SameCycle x y → zero x → zero y)
    (injective : Set.InjOn state {w | zero w})
    (on_axis : ∀ x, zero x → score (state x) = 0)
    (regular : ∀ c : U → Bool,
      (∀ u, 0 < score u → c u = true) → (∀ u, score u < 0 → c u = false) →
      ∀ x y, ¬ zero x → r.SameCycle x y →
        c (state x) = c (state (r x)) → c (state y) = c (state (r y)) → x = y) :
    ∃ c : U → Bool, (∀ u, 0 < score u → c u = true) ∧
      (∀ u, score u < 0 → c u = false) ∧ ∀ x y, r.SameCycle x y →
        c (state x) = c (state (r x)) → c (state y) = c (state (r y)) → x = y := by
  classical
  obtain ⟨special, hs⟩ := exists_cycle_coloring r
  obtain ⟨c, hc, base⟩ := extend_projected_colors zero state injective special
    (fun u => decide (0 < score u))
  have away {u : U} (hu : score u ≠ 0) :
      c u = decide (0 < score u) :=
    base u (by rintro w hw rfl; exact hu (on_axis w hw))
  have positive (u) (hu : 0 < score u) : c u = true := by
    rw [away (ne_of_gt hu)]
    exact decide_eq_true hu
  have negative (u) (hu : score u < 0) : c u = false := by
    rw [away (ne_of_lt hu)]
    exact decide_eq_false (not_lt.mpr hu.le)
  refine ⟨c, positive, negative, ?_⟩
  intro x y hxy hx hy
  by_cases hz : zero x
  · have zy := invariant hxy hz
    have stable (w) (hw : zero w) : zero (r w) :=
      invariant ((Equiv.Perm.SameCycle.refl r w).apply_right) hw
    exact hs x y hxy ((hc x hz).symm.trans (hx.trans (hc (r x) (stable x hz))))
      ((hc y zy).symm.trans (hy.trans (hc (r y) (stable y zy))))
  · exact regular c positive negative x y hz hxy hx hy

end DeBruijnTieColors

namespace OddBruijn
open DeBruijnFourier

lemma unique_of_suffix_edges {n : ℕ} (c : Word n → Bool)
    (edges : ∀ x y, (rotation (n+1)).SameCycle x y →
      c (suffix x) = c (suffix (rotation (n+1) x)) →
      c (suffix y) = c (suffix (rotation (n+1) y)) → x = y) : UniqueMono c := by
  let r := rotation (n+1)
  have monoPrev (w : Word (n+1)) (h : Mono c w) :
      c (suffix (r.symm w)) = c (suffix (r (r.symm w))) := by
    have link := prefix_rotate (r.symm w)
    change wordPrefix (r (r.symm w)) = suffix (r.symm w) at link
    rw [← link, Equiv.apply_symm_apply]
    exact h
  intro w k hw hv
  let v := (r ^ k.val) w
  have same : r.SameCycle (r.symm w) (r.symm v) := by
    simpa [v] using Equiv.Perm.SameCycle.refl r w
  have eq := edges (r.symm w) (r.symm v) same (monoPrev _ hw) (monoPrev _ hv)
  exact (r.symm.injective eq).symm

lemma missingFirst_eq (m : ℕ) : missingFirst m = fun j => decide (j ≠ 0) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [missingFirst]

lemma missingLast_eq (m : ℕ) : missingLast m = fun j => decide (j ≠ Fin.last m) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [missingLast, Fin.castSucc_ne_last]

/-- The Fourier coloring yields a maximum independent set at every odd order. -/
theorem odd_independence : OMA.R_oeis_a006946_R2.H1 := by
  apply odd_from_colorings
  intro m ho
  obtain ⟨h,he⟩ := ho
  have hn : m+2 = 2*h+1 := by omega
  have hh : 0 < h := by omega
  let z := root h
  let r := rotation (m+2)
  let s := fun u : Word (m+1) => (score z u).im
  let v := fun w : Word (m+2) => coeff z w
  have hz : IsPrimitiveRoot z (m+2) := hn ▸ primitive_root h
  have rot (w) : v (r w) * z = v w := coeff_rotate_mul hz.pow_eq_one w
  have imag (w) : s (suffix w) = (v w).im := score_im_suffix z w
  have period : r ^ (2*h+1) = 1 := hn ▸ DeBruijnOddRuns.rotate_pow_length (m+2)
  have rotExp (w) : v (r w) * Complex.exp (((Real.pi*(2*(h:ℝ)/(2*h+1)) : ℝ):ℂ)*Complex.I) = v w := by
    rw [← root_as_step]
    exact rot w
  have stable {x y} (hxy : r.SameCycle x y) (hx : v x = 0) : v y = 0 := by
    obtain ⟨k,rfl⟩ := hxy.exists_nat_pow_eq
    clear hxy
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (mul_eq_zero.mp ((rot _).trans ih)).resolve_right (hz.ne_zero (by omega))
  have inj : Set.InjOn suffix {w : Word (m+2) | v w = 0} :=
    fun _ hx _ hy e => zero_suffix_injective hx hy e
  have axis (w) (hw : v w = 0) : s (suffix w) = 0 := by rw [imag, hw, Complex.zero_im]
  obtain ⟨c,cp,cn,ce⟩ := DeBruijnTieColors.color_orbits r suffix s (fun w => v w = 0)
    stable inj axis (DeBruijnPhase.regular_orbit h hh r suffix s v period rotExp imag)
  refine ⟨c, cn _ ?_, cp _ ?_, unique_of_suffix_edges c ce⟩
  · rw [missingFirst_eq]
    exact incoming_score_neg hz (root_im_pos hh)
  · rw [missingLast_eq]
    exact outgoing_score_pos hz (root_im_pos hh)

end OddBruijn

theorem OMA.solution : OMA.R_oeis_a006946_R2.H1 := OddBruijn.odd_independence

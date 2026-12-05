import OMAReductions.R_Conway99Graph_conway99Graph_R1

/-!
# One-edge augmentation for Conway99Graph.conway99Graph.R1.H2

A packing with 690, 691, or 692 edges admits a further edge preserving both codegree bounds.
The existence of an input packing is the separate hypothesis H1.

Formalized from the public completion argument
in lefttosolve2/open-math-agents PR #34826.
-/

-- RowDefect.lean

namespace ConwayRowDefect

def total {V : Type} : List V → (V → Int) → Int
  | [], _ => 0
  | v :: vertices, f => f v + total vertices f

@[simp] theorem total_nil {V : Type} (f : V → Int) : total [] f = 0 := rfl

@[simp] theorem total_cons {V : Type} (v : V) (vertices : List V) (f : V → Int) :
    total (v :: vertices) f = f v + total vertices f := rfl

theorem total_congr_on {V : Type} (xs : List V) (f g : V → Int)
    (h : ∀ x ∈ xs, f x = g x) : total xs f = total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem total_add {V : Type} (xs : List V) (f g : V → Int) :
    total xs (fun v => f v + g v) = total xs f + total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [total_cons, ih]; omega

theorem total_sub {V : Type} (xs : List V) (f g : V → Int) :
    total xs (fun v => f v - g v) = total xs f - total xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [total_cons, ih]; omega

theorem total_const {V : Type} (xs : List V) (c : Int) :
    total xs (fun _ => c) = (xs.length : Int) * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [ih, Int.add_mul, Int.add_comm]

theorem total_scale {V : Type} (xs : List V) (f : V → Int) (c : Int) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Int.mul_add]

theorem total_swap {V W : Type} (xs : List V) (ys : List W) (f : V → W → Int) :
    total xs (fun x => total ys (fun y => f x y)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [total_const]
  | cons x xs ih =>
    simp only [total_cons]
    rw [ih, total_add]

theorem total_nonneg {V : Type} (xs : List V) (f : V → Int)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ total xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [total_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (by simp [hy]))
    omega

theorem total_indicator {V : Type} [DecidableEq V] (xs : List V) (x : V) (c : Int)
    (unique : xs.Nodup) (present : x ∈ xs) :
    total xs (fun y => if x = y then c else 0) = c := by
  induction xs with
  | nil => simp at present
  | cons y ys ih =>
    have hys := List.nodup_cons.mp unique
    by_cases hxy : x = y
    · subst y
      have zero : total ys (fun y => if x = y then c else 0) = total ys (fun _ => 0) := by
        apply total_congr_on
        intro y hy
        have hne : x ≠ y := by
          intro e
          exact hys.1 (e ▸ hy)
        simp [hne]
      simp [zero, total_const]
    · have hxys : x ∈ ys := by
        rw [List.mem_cons] at present
        exact present.resolve_left hxy
      simp [hxy, ih hys.2 hxys]

section Graph

variable {V : Type}

def bit (x : Bool) : Int := if x then 1 else 0

def degree (vertices : List V) (A : V → V → Bool) (x : V) : Int :=
  total vertices (fun y => bit (A x y))

def codegree (vertices : List V) (A : V → V → Bool) (x y : V) : Int :=
  total vertices (fun z => bit (A x z && A y z))

def neighborDegreeMass (vertices : List V) (A : V → V → Bool) (x : V) : Int :=
  total vertices (fun z => bit (A x z) * degree vertices A z)

theorem total_bit_count (vertices : List V) (p : V → Bool) :
    total vertices (fun v => bit (p v)) = (vertices.countP p : Int) := by
  induction vertices with
  | nil => rfl
  | cons v tail ih =>
    simp only [total_cons, ih]
    cases hv : p v <;> simp [bit, hv, Int.add_comm]

theorem codegree_is_count (vertices : List V) (A : V → V → Bool) (x y : V) :
    codegree vertices A x y = (vertices.countP (fun z => A x z && A y z) : Int) :=
  total_bit_count vertices _

theorem bit_and (a b : Bool) : bit (a && b) = bit a * bit b := by
  cases a <;> cases b <;> decide

theorem degree_of_codegree_diagonal (vertices : List V) (A : V → V → Bool) (x : V) :
    codegree vertices A x x = degree vertices A x := by
  apply total_congr_on
  intro z _
  cases A x z <;> rfl

/-- Sum of the full codegree row counts two-step walks. -/
theorem codegree_row_total (vertices : List V) (A : V → V → Bool)
    (hsymm : ∀ x y, A x y = A y x) (x : V) :
    total vertices (fun y => codegree vertices A x y) = neighborDegreeMass vertices A x := by
  unfold codegree neighborDegreeMass
  rw [total_swap]
  apply total_congr_on
  intro z _
  unfold degree
  rw [← total_scale]
  apply total_congr_on
  intro y _
  rw [bit_and, hsymm y z]

def rowDefect [DecidableEq V] (vertices : List V) (A : V → V → Bool) (x : V) : Int :=
  total vertices (fun y => if x = y then 0 else
    2 - bit (A x y) - codegree vertices A x y)

/-- Summing the off-diagonal caps cancels the degree term against the
diagonal codegree and leaves an ordinary count of two-step walks. -/
theorem rowDefect_eq_walks [DecidableEq V] (vertices : List V) (A : V → V → Bool)
    (hsymm : ∀ x y, A x y = A y x) (hloop : ∀ x, A x x = false)
    (hunique : vertices.Nodup) (x : V) (hx : x ∈ vertices) :
    rowDefect vertices A x = 2 * ((vertices.length : Int) - 1) -
        neighborDegreeMass vertices A x := by
  unfold rowDefect
  let correction : V → Int := fun y =>
    if x = y then degree vertices A x - 2 else 0
  have rewriting :
      total vertices (fun y => if x = y then 0 else
          2 - bit (A x y) - codegree vertices A x y) =
      total vertices (fun y => 2 - bit (A x y) - codegree vertices A x y + correction y) := by
    apply total_congr_on
    intro y _
    by_cases hxy : x = y
    · subst y
      simp only [correction, if_pos rfl, if_true, hloop, degree_of_codegree_diagonal,
        bit, Bool.false_eq_true, if_false]
      omega
    · simp [correction, hxy]
  rw [rewriting, total_add, total_sub, total_sub, total_const, codegree_row_total vertices A hsymm]
  change (vertices.length : Int) * 2 - degree vertices A x - neighborDegreeMass vertices A x
      + total vertices correction = _
  rw [show total vertices correction = degree vertices A x - 2 from
    total_indicator vertices x (degree vertices A x - 2) hunique hx]
  omega

/-- In a 99-vertex graph the off-diagonal slack row is the degree-14 deficit
of the vertex, multiplied by 14, plus the sum of its neighbors' deficits. -/
theorem rowDefect_eq_degreeDeficits [DecidableEq V] (vertices : List V) (A : V → V → Bool)
    (hsymm : ∀ x y, A x y = A y x) (hloop : ∀ x, A x x = false)
    (hunique : vertices.Nodup) (hsize : vertices.length = 99) (x : V) (hx : x ∈ vertices) :
    rowDefect vertices A x = 14 * (14 - degree vertices A x) +
      total vertices (fun z => bit (A x z) * (14 - degree vertices A z)) := by
  rw [rowDefect_eq_walks vertices A hsymm hloop hunique x hx, hsize]
  have hsplit :
      total vertices (fun z => bit (A x z) * (14 - degree vertices A z)) =
      14 * degree vertices A x - neighborDegreeMass vertices A x := by
    unfold neighborDegreeMass degree
    rw [← total_scale, ← total_sub]
    apply total_congr_on
    intro z _
    rw [Int.mul_sub, Int.mul_comm (bit (A x z)) 14]
  rw [hsplit]
  omega

theorem packing_rowDefect_nonnegative [DecidableEq V] (vertices : List V)
    (A : V → V → Bool) (x : V)
    (hcap : ∀ y ∈ vertices, x ≠ y →
       bit (A x y) + codegree vertices A x y ≤ 2) :
    0 ≤ rowDefect vertices A x := by
  unfold rowDefect
  apply total_nonneg
  intro y hy
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [if_neg hxy]
    have h := hcap y hy hxy
    omega


end Graph
end ConwayRowDefect

-- ResidualCommutator.lean

namespace ConwayCommutator
open ConwayRowDefect

variable {V : Type} [DecidableEq V]
abbrev Mat (V : Type) := V → V → Int

private noncomputable def prod (vs : List V) (A B : Mat V) (x y : V) : Int :=
  total vs (fun k => A x k * B k y)

omit [DecidableEq V] in
private theorem total_right (vs : List V) (f : V → Int) (c : Int) :
    total vs (fun k => f k * c) = total vs f * c := by
  calc
    _ = total vs (fun k => c * f k) := by
        apply total_congr_on
        intro k _
        exact Int.mul_comm _ _
    _ = c * total vs f := total_scale _ _ _
    _ = _ := Int.mul_comm _ _

omit [DecidableEq V] in
private theorem assoc_entry (vs : List V) (A B C : Mat V) (x y : V) :
    prod vs A (prod vs B C) x y = prod vs (prod vs A B) C x y := by
  unfold prod
  calc
    _ = total vs (fun k => total vs (fun j => (A x k * B k j) * C j y)) := by
        apply total_congr_on
        intro k _
        rw [← total_scale]
        apply total_congr_on
        intro j _
        exact (Int.mul_assoc _ _ _).symm
    _ = total vs (fun j => total vs (fun k => A x k * B k j * C j y)) := total_swap _ _ _
    _ = _ := by
        apply total_congr_on
        intro j _
        exact total_right _ _ _

private def diag (x y : V) : Int := if x = y then 12 else 0

private theorem diag_right (vs : List V) (A : Mat V) (nd : vs.Nodup)
    (x y : V) (hy : y ∈ vs) : prod vs A diag x y = 12 * A x y := by
  calc
    _ = total vs (fun k => if y = k then 12 * A x y else 0) := by
        apply total_congr_on
        intro k _
        by_cases h : k = y
        · subst k; simp [diag, Int.mul_comm]
        · simp [diag, h, Ne.symm h]
    _ = _ := total_indicator vs y _ nd hy

private theorem diag_left (vs : List V) (A : Mat V) (nd : vs.Nodup)
    (x y : V) (hx : x ∈ vs) : prod vs diag A x y = 12 * A x y := by
  calc
    _ = total vs (fun k => if x = k then 12 * A x y else 0) := by
        apply total_congr_on
        intro k _
        by_cases h : k = x
        · subst k; simp [diag]
        · simp [diag, Ne.symm h]
    _ = _ := total_indicator vs x _ nd hx

/-- Q = 12 I + 2 J - A² - A, with integer rather than truncated subtraction. -/
noncomputable def residual (vs : List V) (A : Mat V) (x y : V) : Int :=
  diag x y + 2 - prod vs A A x y - A x y

/-- Derive the scalar commutator from finite sums, for arbitrary symmetric integer
    arrays. The list must enumerate x,y once. The constant row values are row sums. -/
theorem residual_commutator (vs : List V) (A : Mat V) (symm : ∀ x y, A x y = A y x)
    (nd : vs.Nodup) (x y : V) (hx : x ∈ vs) (hy : y ∈ vs) :
    total vs (fun k => A x k * residual vs A k y) -
      total vs (fun k => residual vs A x k * A k y) =
    2 * (total vs (A x) - total vs (A y)) := by
  have h1 := diag_right vs A nd x y hy
  have h2 := diag_left vs A nd x y hx
  have ha := assoc_entry vs A A A x y
  have col : total vs (fun k => A k y) = total vs (A y) := by
    apply total_congr_on
    intro k _
    exact symm k y
  unfold prod at h1 h2
  change total vs (fun k => A x k * prod vs A A k y) =
    total vs (fun k => prod vs A A x k * A k y) at ha
  simp only [residual, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul,
    total_add, total_sub, total_right, total_scale]
  omega

end ConwayCommutator

-- NeighborSelection.lean

namespace ConwayNeighborSelection

private theorem nodupSubsetLength {V : Type} [DecidableEq V]
    (xs ys : List V) (distinct : xs.Nodup)
    (included : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a tail ih =>
    have ha : a ∈ ys := included a (by simp)
    have parts := List.nodup_cons.mp distinct
    have moved (x) (hx : x ∈ tail) : x ∈ ys.erase a := by
      apply (List.mem_erase_of_ne ?_).mpr (included x (List.mem_cons_of_mem a hx))
      intro eq
      exact parts.1 (eq ▸ hx)
    have remaining := ih (ys.erase a) parts.2 moved
    rw [List.length_erase_of_mem ha] at remaining
    have positive := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem lengthFlatMapLe {I V : Type} (indices : List I)
    (block : I → List V) (bound : ∀ i ∈ indices, (block i).length ≤ 2) :
    (indices.flatMap block).length ≤ 2 * indices.length := by
  induction indices with
  | nil => simp
  | cons i tail ih =>
    have first := bound i (by simp)
    have remaining := ih (fun j hj => bound j (List.mem_cons_of_mem i hj))
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- A candidate list larger than the sum of the block bounds has an uncovered element. -/
theorem existsUncovered {I V : Type} [DecidableEq V]
    (candidates : List V) (distinct : candidates.Nodup) (indices : List I)
    (block : I → List V) (bound : ∀ i ∈ indices, (block i).length ≤ 2)
    (enough : 2 * indices.length < candidates.length) :
    ∃ x ∈ candidates, ∀ i ∈ indices, x ∉ block i := by
  classical
  by_cases witness : ∃ x ∈ candidates, ∀ i ∈ indices, x ∉ block i
  · exact witness
  · have included (x) (hx : x ∈ candidates) : x ∈ indices.flatMap block := by
      apply List.mem_flatMap.mpr
      by_cases covered : ∃ i ∈ indices, x ∈ block i
      · exact covered
      · exact False.elim (witness ⟨x, hx, fun i hi hxi => covered ⟨i, hi, hxi⟩⟩)
    have lower := nodupSubsetLength candidates (indices.flatMap block) distinct included
    have upper := lengthFlatMapLe indices block bound
    omega

def neighbors {V : Type} (edge : V → V → Bool) (domain : List V) (x : V) : List V :=
  domain.filter (edge x)

def commonNeighbors {V : Type} (edge : V → V → Bool) (domain : List V) (x i : V) :
    List V := domain.filter (fun w => edge x w && edge i w)

def blocked {V : Type} [DecidableEq V] (edge : V → V → Bool) (domain : List V)
    (x i : V) : List V := domain.filter (fun w => edge x w && ((w == i) || edge i w))

/-- Being equal to a low vertex accounts for its incident term, and being
adjacent to it accounts for the common-neighbor term. The terms may overlap. -/
theorem blockLength {V : Type} [DecidableEq V]
    (edge : V → V → Bool) (domain : List V) (distinct : domain.Nodup) (x i : V)
    (cap : (if edge x i then 1 else 0) + (commonNeighbors edge domain x i).length ≤ 2) :
    (blocked edge domain x i).length ≤ 2 := by
  let incident : List V := if edge x i then [i] else []
  have incl (w) (hw : w ∈ blocked edge domain x i) :
      w ∈ incident ++ commonNeighbors edge domain x i := by
    have hm := List.mem_filter.mp hw
    have pair := Bool.and_eq_true_iff.mp hm.2
    rcases Bool.or_eq_true_iff.mp pair.2 with h | h
    · have eq : w = i := beq_iff_eq.mp h
      subst w
      simp [incident, pair.1]
    · exact List.mem_append.mpr
        (Or.inr (List.mem_filter.mpr ⟨hm.1, Bool.and_eq_true_iff.mpr ⟨pair.1, h⟩⟩))
  have withMultiplicity := nodupSubsetLength (blocked edge domain x i)
    (incident ++ commonNeighbors edge domain x i) (List.Pairwise.filter _ distinct) incl
  have incidentLength : incident.length = (if edge x i then 1 else 0) := by
    cases h : edge x i <;> simp [incident, h]
  rw [List.length_append, incidentLength] at withMultiplicity
  omega

/-- Choose a neighbor avoiding the low vertices and all their neighborhoods. -/
theorem pickOutsideBlocks {V : Type} [DecidableEq V]
    (edge : V → V → Bool) (domain : List V) (distinct : domain.Nodup)
    (x : V) (low : List V)
    (cap : ∀ i ∈ low, (if edge x i then 1 else 0) + (commonNeighbors edge domain x i).length ≤ 2)
    (enough : 2 * low.length < (neighbors edge domain x).length) :
    ∃ w ∈ domain, edge x w = true ∧ ∀ i ∈ low, w ≠ i ∧ edge i w = false := by
  obtain ⟨w, hneighbor, havoid⟩ := existsUncovered (neighbors edge domain x)
    (List.Pairwise.filter _ distinct) low (blocked edge domain x)
    (fun i hi => blockLength edge domain distinct x i (cap i hi)) enough
  have hmem := List.mem_filter.mp hneighbor
  refine ⟨w, hmem.1, hmem.2, ?_⟩
  intro i hi
  constructor
  · intro eq
    subst w
    apply havoid i hi
    exact List.mem_filter.mpr ⟨hmem.1, by simp [hmem.2]⟩
  · cases h : edge i w with
    | false => rfl
    | true =>
      exfalso
      apply havoid i hi
      exact List.mem_filter.mpr ⟨hmem.1, by simp [h, hmem.2]⟩

/-- An ordinary vertex of degree fourteen has a clean neighbor when there are at most six lows. -/
theorem pickClean {V : Type} [DecidableEq V]
    (edge : V → V → Bool) (domain : List V) (distinct : domain.Nodup)
    (packing : ∀ x i, x ≠ i →
      (if edge x i then 1 else 0) + (commonNeighbors edge domain x i).length ≤ 2)
    (x : V) (low : List V) (ordinary : x ∉ low) (card : low.length ≤ 6)
    (degree : (neighbors edge domain x).length = 14) :
    ∃ w ∈ domain, edge x w = true ∧ ∀ i ∈ low, w ≠ i ∧ edge i w = false := by
  apply pickOutsideBlocks edge domain distinct x low
  · intro i hi
    exact packing x i (fun eq => ordinary (eq.symm ▸ hi))
  · omega

/-- A low vertex satisfying the degree-deficit lower bound has a private ordinary neighbor. -/
theorem pickPrivate {V : Type} [DecidableEq V]
    (edge : V → V → Bool) (loopless : ∀ x, edge x x = false)
    (domain : List V) (distinct : domain.Nodup)
    (packing : ∀ x j, x ≠ j →
      (if edge x j then 1 else 0) + (commonNeighbors edge domain x j).length ≤ 2)
    (low : List V) (lowDistinct : low.Nodup) (i : V) (hi : i ∈ low)
    (h : Nat) (missing : h ≤ 3) (card : low.length ≤ 6)
    (degree : 14 - (2 * h + 1 - low.length) ≤ (neighbors edge domain i).length) :
    ∃ w ∈ domain, edge i w = true ∧ w ∉ low ∧
      ∀ j ∈ low, j ≠ i → edge j w = false := by
  have lengthOthers := List.length_erase_of_mem hi
  have positive := List.length_pos_of_mem hi
  have enough : 2 * (low.erase i).length < (neighbors edge domain i).length := by omega
  obtain ⟨w, hw, hiw, haveAvoid⟩ := pickOutsideBlocks edge domain distinct i (low.erase i)
    (fun j hj => packing i j (fun eq => lowDistinct.not_mem_erase (eq.symm ▸ hj))) enough
  have different : w ≠ i := by
    intro eq
    subst w
    rw [loopless] at hiw
    contradiction
  exact ⟨w, hw, hiw, fun hl => (haveAvoid w ((List.mem_erase_of_ne different).mpr hl)).1 rfl,
    fun j hj hji => (haveAvoid j ((List.mem_erase_of_ne hji).mpr hj)).2⟩

private theorem massAtLeastLength {V : Type} (weight : V → Nat) (xs : List V)
    (positive : ∀ x ∈ xs, 0 < weight x) : xs.length ≤ (xs.map weight).sum := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have head := positive x (by simp)
    have rest := ih (fun y hy => positive y (List.mem_cons_of_mem x hy))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem massAtLeastWeightAndOthers {V : Type} (weight : V → Nat)
    (xs : List V) (i : V) (hi : i ∈ xs)
    (positive : ∀ x ∈ xs, 0 < weight x) :
    weight i + (xs.length - 1) ≤ (xs.map weight).sum := by
  induction xs with
  | nil => simp at hi
  | cons x tail ih =>
    have restPositive (y) (hy : y ∈ tail) := positive y (List.mem_cons_of_mem x hy)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with eq | htail
    · subst x
      have rest := massAtLeastLength weight tail restPositive
      omega
    · have head := positive x (by simp)
      have rest := ih htail restPositive
      have nonempty := List.length_pos_of_mem htail
      omega

/-- The positive low-deficit mass gives the private-neighbor degree bound. -/
theorem pickPrivateOfDeficitSum {V : Type} [DecidableEq V]
    (edge : V → V → Bool) (loopless : ∀ x, edge x x = false)
    (domain : List V) (distinct : domain.Nodup)
    (packing : ∀ x j, x ≠ j →
      (if edge x j then 1 else 0) + (commonNeighbors edge domain x j).length ≤ 2)
    (low : List V) (lowDistinct : low.Nodup) (i : V) (hi : i ∈ low)
    (h : Nat) (missing : h ≤ 3)
    (positive : ∀ x ∈ low, 0 < 14 - (neighbors edge domain x).length)
    (mass : (low.map (fun x => 14 - (neighbors edge domain x).length)).sum = 2 * h) :
    ∃ w ∈ domain, edge i w = true ∧ w ∉ low ∧
      ∀ j ∈ low, j ≠ i → edge j w = false := by
  have count := massAtLeastLength (fun x => 14 - (neighbors edge domain x).length) low positive
  have deficit := massAtLeastWeightAndOthers
    (fun x => 14 - (neighbors edge domain x).length) low i hi positive
  change 14 - (neighbors edge domain i).length + (low.length - 1) ≤
    (low.map (fun x => 14 - (neighbors edge domain x).length)).sum at deficit
  have nonempty := List.length_pos_of_mem hi
  rw [mass] at count deficit
  apply pickPrivate edge loopless domain distinct packing low lowDistinct i hi h missing
  · omega
  · omega


end ConwayNeighborSelection

-- CompletedResidual.lean

namespace ConwayCompletion.CompletedResidual

abbrev Vertex (O L : Type) := Sum O L

noncomputable def total (xs : List α) (f : α → Int) : Int :=
  (xs.map f).sum

theorem total_congr (xs : List α) (f g : α → Int) (h : ∀ x, f x = g x) :
    total xs f = total xs g := by
  congr 1
  funext x
  exact h x

theorem total_add (xs : List α) (f g : α → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- The score for a fixed pair, listing every ordinary and deficient vertex
as a possible common neighbor. For an adjacency matrix it is codegree plus
the adjacency entry, also on the diagonal. -/
noncomputable def score {O L : Type} (os : List O) (ls : List L)
    (A : Vertex O L → Vertex O L → Int) (x y : Vertex O L) : Int :=
  total os (fun z => A x (.inl z) * A y (.inl z)) +
  total ls (fun z => A x (.inr z) * A y (.inr z)) + A x y

theorem score_symm_of_entry {O L : Type} (os : List O) (ls : List L)
    (A : Vertex O L → Vertex O L → Int) (x y : Vertex O L)
    (h : A x y = A y x) : score os ls A x y = score os ls A y x := by
  unfold score
  have ho : total os (fun z => A x (.inl z) * A y (.inl z)) =
      total os (fun z => A y (.inl z) * A x (.inl z)) :=
    total_congr os _ _ (fun z => Int.mul_comm _ _)
  have hl : total ls (fun z => A x (.inr z) * A y (.inr z)) =
      total ls (fun z => A y (.inr z) * A x (.inr z)) :=
    total_congr ls _ _ (fun z => Int.mul_comm _ _)
  rw [ho, hl, h]
def entry {O L : Type} (C : O → O → Int) (X : O → L → Int)
    (B : L → L → Int) : Vertex O L → Vertex O L → Int
  | .inl x, .inl y => C x y
  | .inl x, .inr b => X x b
  | .inr a, .inl y => X y a
  | .inr a, .inr b => B a b

noncomputable def crossGain (ls : List L) (X : O → L → Int)
    (M : L → L → Int) (x : O) (b : L) : Int :=
  total ls (fun c => X x c * M b c)

theorem crossGain_column_form (ls : List L) (X : O → L → Int) (M : L → L → Int)
    (x : O) (b : L) (hM : ∀ a b, M a b = M b a) :
    crossGain ls X M x b = total ls (fun c => X x c * M c b) :=
  total_congr ls _ _ (fun c => by rw [hM b c])

/-- Change in LL score: two mixed products, a correction square, and
the changed adjacency indicator. -/
noncomputable def lowGain (ls : List L) (B M : L → L → Int) (a b : L) : Int :=
  total ls (fun c => B a c * M b c) +
  total ls (fun c => M a c * B b c) +
  total ls (fun c => M a c * M b c) + M a b

theorem lowGain_column_form (ls : List L) (B M : L → L → Int) (a b : L)
    (hB : ∀ x y, B x y = B y x) (hM : ∀ x y, M x y = M y x) :
    lowGain ls B M a b =
      total ls (fun c => B a c * M c b) +
      total ls (fun c => M a c * B c b) +
      total ls (fun c => M a c * M c b) + M a b := by
  unfold lowGain
  have hm : ∀ f : L → Int,
      total ls (fun c => f c * M b c) = total ls (fun c => f c * M c b) :=
    fun f => total_congr ls _ _ (fun c => by rw [hM b c])
  have hb : total ls (fun c => M a c * B b c) =
      total ls (fun c => M a c * B c b) :=
    total_congr ls _ _ (fun c => by rw [hB b c])
  rw [hm (B a), hb, hm (M a)]

/-- Assemble the three independent residual block equations into exact scores
on the whole vertex type. The lower mixed block follows by symmetry. -/
theorem completed_score {O L : Type} [DecidableEq O] [DecidableEq L]
    (os : List O) (ls : List L)
    (C : O → O → Int) (X : O → L → Int) (B M : L → L → Int)
    (oo : ∀ x y, score os ls (entry C X B) (.inl x) (.inl y) =
      (if x = y then 14 else 2))
    (ol : ∀ x b, score os ls (entry C X B) (.inl x) (.inr b) +
      crossGain ls X M x b = 2)
    (ll : ∀ a b, score os ls (entry C X B) (.inr a) (.inr b) +
      lowGain ls B M a b = (if a = b then 14 else 2)) :
    ∀ x y, score os ls (entry C X (fun a b => B a b + M a b)) x y =
      (if x = y then 14 else 2) := by
  have cross : ∀ x b,
      score os ls (entry C X (fun a t => B a t + M a t)) (.inl x) (.inr b) = 2 := by
    intro x b
    simp only [score, entry, crossGain] at ol ⊢
    simp only [Int.mul_add, total_add]
    have h := ol x b
    omega
  intro x y
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      simpa only [score, entry, Sum.inl.injEq] using oo x y
    | inr b =>
      simpa only [Sum.inl_ne_inr, if_false] using cross x b
  | inr a =>
    cases y with
    | inl y =>
      simp only [Sum.inr_ne_inl, if_false]
      rw [score_symm_of_entry os ls (entry C X (fun c t => B c t + M c t))
        (.inr a) (.inl y) rfl]
      exact cross y a
    | inr b =>
      simp only [score, entry, lowGain, Sum.inr.injEq] at ll ⊢
      simp only [Int.add_mul, Int.mul_add, total_add]
      have h := ll a b
      omega

def bit (p : Bool) : Int := if p then 1 else 0

/-- Pointwise Boolean union agrees with integer addition for disjoint edges. -/
theorem bit_or_disjoint (p q : Bool) (disjoint : p = false ∨ q = false) :
    bit (p || q) = bit p + bit q := by
  cases p <;> cases q <;> simp_all [bit]

/-- The diagonal of the corrected Boolean adjacency is loopless if both
adjacencies are loopless. -/
theorem correction_loopless {V : Type} (A E : V → V → Bool)
    (hA : ∀ x, A x x = false) (hE : ∀ x, E x x = false) :
    ∀ x, (A x x || E x x) = false := by
  intro x
  simp [hA x, hE x]

def boolEntry {O L : Type} (C : O → O → Bool) (X : O → L → Bool)
    (B : L → L → Bool) : Vertex O L → Vertex O L → Bool
  | .inl x, .inl y => C x y
  | .inl x, .inr b => X x b
  | .inr a, .inl y => X y a
  | .inr a, .inr b => B a b

/-- Boolean assembly after support and simplicity have been established.
This theorem does not construct a SimpleGraph, prove the block equations
from graph hypotheses, or count/choose an edge of the correction. -/
theorem completed_bool_score {O L : Type} [DecidableEq O] [DecidableEq L]
    (os : List O) (ls : List L)
    (C : O → O → Bool) (X : O → L → Bool) (B E : L → L → Bool)
    (disjoint : ∀ a b, B a b = false ∨ E a b = false)
    (oo : ∀ x y, score os ls (entry (fun z t => bit (C z t))
      (fun z a => bit (X z a)) (fun a b => bit (B a b))) (.inl x) (.inl y) =
      (if x = y then 14 else 2))
    (ol : ∀ x b, score os ls (entry (fun z t => bit (C z t))
      (fun z a => bit (X z a)) (fun a b => bit (B a b))) (.inl x) (.inr b) +
      crossGain ls (fun z c => bit (X z c)) (fun a c => bit (E a c)) x b = 2)
    (ll : ∀ a b, score os ls (entry (fun z t => bit (C z t))
      (fun z a => bit (X z a)) (fun a b => bit (B a b))) (.inr a) (.inr b) +
      lowGain ls (fun c d => bit (B c d)) (fun c d => bit (E c d)) a b =
      (if a = b then 14 else 2)) :
    ∀ x y, score os ls (fun v w => bit (boolEntry C X (fun a b => B a b || E a b) v w)) x y =
      (if x = y then 14 else 2) := by
  have converted :
      (fun v w => bit (boolEntry C X (fun a b => B a b || E a b) v w)) =
      entry (fun z t => bit (C z t)) (fun z a => bit (X z a))
        (fun a b => bit (B a b) + bit (E a b)) := by
    funext v w
    cases v <;> cases w
    · rfl
    · rfl
    · rfl
    · exact bit_or_disjoint _ _ (disjoint _ _)
  rw [converted]
  exact completed_score os ls _ _ _ _ oo ol ll

end ConwayCompletion.CompletedResidual

-- LowBlock.lean

namespace ConwayCompletion.LowBlock

/-- A finite integer sum over the supplied list of deficient indices. -/
noncomputable def sumOver (indices : List α) (f : α → Int) : Int :=
  (indices.map f).sum

/-- The integer Kronecker indicator for the marked private neighbor. -/
def delta [DecidableEq α] (a c : α) : Int :=
  if c = a then 1 else 0

theorem sumOver_sub (indices : List α) (f g : α → Int) :
    sumOver indices (fun c => f c - g c) = sumOver indices f - sumOver indices g := by
  induction indices with
  | nil => rfl
  | cons c rest ih =>
    simp only [sumOver, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem sumOver_two_mul (indices : List α) (f : α → Int) :
    sumOver indices (fun c => 2 * f c) = 2 * sumOver indices f := by
  induction indices with
  | nil => rfl
  | cons c rest ih =>
    simp only [sumOver, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem sumOver_delta_absent [DecidableEq α] (indices : List α) (a : α)
    (f : α → Int) (absent : a ∉ indices) :
    sumOver indices (fun c => delta a c * f c) = 0 := by
  induction indices with
  | nil => rfl
  | cons c rest ih =>
    have hca : c ≠ a := by
      intro same
      subst c
      exact absent (List.mem_cons_self)
    have ht : a ∉ rest := fun hm => absent (List.mem_cons_of_mem c hm)
    simp only [sumOver, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih ht]
    simp [delta, hca]

theorem sumOver_delta_once [DecidableEq α] (indices : List α) (a : α)
    (f : α → Int) (nodup : indices.Nodup) (present : a ∈ indices) :
    sumOver indices (fun c => delta a c * f c) = f a := by
  induction indices with
  | nil => cases present
  | cons c rest ih =>
    have hsplit := List.nodup_cons.mp nodup
    by_cases hca : c = a
    · subst c
      change delta a a * f a + sumOver rest (fun c => delta a c * f c) = f a
      rw [sumOver_delta_absent rest a f hsplit.1]
      simp [delta]
    · have ht : a ∈ rest := by
        rcases List.mem_cons.mp present with heq | hm
        · exact (hca heq.symm).elim
        · exact hm
      change delta a c * f c + sumOver rest (fun c => delta a c * f c) = f a
      rw [ih hsplit.2 ht]
      simp [delta, hca]

/-- The private-neighbor common-neighbor sum after substituting its local
codegree equation. The input column sum uses symmetry of the correction. -/
theorem private_dot_expansion [DecidableEq α]
    (indices : List α) (a b : α) (M B : α → α → Int) (deficitB : Int)
    (nodup : indices.Nodup) (present : a ∈ indices)
    (columnMass : sumOver indices (fun c => M c b) = deficitB) :
    sumOver indices (fun c => (2 - delta a c - M a c - B a c) * M c b) =
      2 * deficitB - M a b -
      sumOver indices (fun c => M a c * M c b) -
      sumOver indices (fun c => B a c * M c b) := by
  simp only [Int.sub_mul]
  rw [sumOver_sub, sumOver_sub, sumOver_sub, sumOver_two_mul, columnMass,
    sumOver_delta_once indices a (fun c => M c b) nodup present]

/-- The scalar low-low residual equation. The hypotheses express exactly the
private pair's ordinary common-neighbor count and its commutator entry. The
theorem itself requires no graph, matrix, or external library. -/
theorem residual_entry [DecidableEq α]
    (indices : List α) (a b : α) (M B Q : α → α → Int)
    (ordinaryCommon : α → Int) (deficitB : Int)
    (nodup : indices.Nodup) (present : a ∈ indices)
    (columnMass : sumOver indices (fun c => M c b) = deficitB)
    (privateCodegree : ∀ c, ordinaryCommon c = 2 - delta a c - M a c - B a c)
    (privateCommutator :
      sumOver indices (fun c => ordinaryCommon c * M c b) + Q a b -
      sumOver indices (fun c => M a c * B c b) = 2 * deficitB) :
    Q a b = M a b +
      sumOver indices (fun c => M a c * M c b) +
      sumOver indices (fun c => B a c * M c b) +
      sumOver indices (fun c => M a c * B c b) := by
  have expansion := private_dot_expansion indices a b M B deficitB nodup present columnMass
  simp only [privateCodegree] at privateCommutator
  rw [expansion] at privateCommutator
  omega


end ConwayCompletion.LowBlock

-- GeneralCorrection.lean

namespace ConwayCompletion.GeneralCorrection

open CompletedResidual

noncomputable def vertexTotal (os : List O) (ls : List L) (f : Vertex O L → Int) : Int :=
  total os (fun x => f (.inl x)) + total ls (fun a => f (.inr a))

def target {V : Type} [DecidableEq V] (x y : V) : Int := if x = y then 14 else 2

noncomputable def residual {O L : Type} [DecidableEq O] [DecidableEq L]
    (os : List O) (ls : List L) (A : Vertex O L → Vertex O L → Int)
    (x y : Vertex O L) : Int := target x y - score os ls A x y

def extendDeficit (e : L → Int) : Vertex O L → Int
  | .inl _ => 0
  | .inr a => e a

private theorem total_sub' (xs : List α) (f g : α → Int) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  exact LowBlock.sumOver_sub xs f g

private theorem total_zero (xs : List α) : total xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    change 0 + total tail (fun _ => 0) = 0
    simp [ih]

private theorem total_nonneg' (xs : List α) (f : α → Int) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ total xs f := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x tail ih =>
    change 0 ≤ f x + total tail f
    have := hf x
    omega

private theorem total_left (xs : List α) (f : α → Int) (c : Int) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => exact (Int.mul_zero c).symm
  | cons x tail ih =>
    change c * f x + total tail (fun y => c * f y) = c * (f x + total tail f)
    rw [ih, Int.mul_add]

private theorem total_right (xs : List α) (f : α → Int) (c : Int) :
    total xs (fun x => f x * c) = total xs f * c := by
  calc
    _ = total xs (fun x => c * f x) := total_congr _ _ _ (fun x => Int.mul_comm _ _)
    _ = _ := (total_left xs f c).trans (Int.mul_comm _ _)

private theorem total_swap' (xs : List α) (ys : List β) (f : α → β → Int) :
    total xs (fun x => total ys (f x)) =
      total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (total_zero ys).symm
  | cons x tail ih =>
    change total ys (f x) + total tail (fun z => total ys (f z)) =
      total ys (fun y => f x y + total tail (fun z => f z y))
    rw [ih, total_add]

private theorem entry_le_total (xs : List α) (f : α → Int) (hf : ∀ x, 0 ≤ f x)
    (x : α) (hx : x ∈ xs) : f x ≤ total xs f := by
  induction xs with
  | nil => cases hx
  | cons y tail ih =>
    change f x ≤ f y + total tail f
    rcases List.mem_cons.mp hx with eq | mem
    · subst y
      have := total_nonneg' tail f hf
      omega
    · have := hf y
      have := ih mem
      omega

private theorem dot_delta {L : Type} [DecidableEq L] (ls : List L) (a : L)
    (f : L → Int) (nd : ls.Nodup) (full : ∀ i, i ∈ ls) :
    total ls (fun c => LowBlock.delta a c * f c) = f a :=
  LowBlock.sumOver_delta_once ls a f nd (full a)

private theorem square_gap (t : Int) (nn : 0 ≤ t) : 0 ≤ t*t-t := by
  by_cases h : t = 0
  · simp [h]
  · have hp : 0 ≤ t - 1 := by omega
    have hm := Int.mul_nonneg nn hp
    rw [Int.mul_sub, Int.mul_one] at hm
    exact hm

private theorem forcing {L : Type} (ls : List L) (full : ∀ b, b ∈ ls)
    (m b : L → Int) (diagonal : Int)
    (hm : ∀ c, 0 ≤ m c) (hb : ∀ c, 0 ≤ b c) (hd : 0 ≤ diagonal)
    (bal : total ls m = diagonal +
      total ls (fun c => m c * m c) +
      total ls (fun c => b c * m c) +
      total ls (fun c => m c * b c)) :
    diagonal = 0 ∧ ∀ c, (m c = 0 ∨ m c = 1) ∧ b c * m c = 0 := by
  let surplus := fun c => (m c * m c - m c) + b c * m c + m c * b c
  have ns : ∀ c, 0 ≤ surplus c := fun c =>
    Int.add_nonneg (Int.add_nonneg (square_gap _ (hm c)) (Int.mul_nonneg (hb c) (hm c)))
      (Int.mul_nonneg (hm c) (hb c))
  have nt := total_nonneg' ls surplus ns
  have eqn : diagonal + total ls surplus = 0 := by
    simp only [surplus, total_add, total_sub']
    omega
  have z : total ls surplus = 0 := by omega
  refine ⟨by omega, ?_⟩
  intro c
  have hterm := entry_le_total ls surplus ns c (full c)
  rw [z] at hterm
  change (m c * m c - m c) + b c * m c + m c * b c ≤ 0 at hterm
  have sq := square_gap _ (hm c)
  have prod := Int.mul_nonneg (hb c) (hm c)
  have prod' := Int.mul_nonneg (hm c) (hb c)
  have zero : m c * (m c - 1) = 0 := by
    rw [Int.mul_sub, Int.mul_one]
    omega
  rcases Int.mul_eq_zero.mp zero with h | h
  · exact ⟨Or.inl h, by omega⟩
  · exact ⟨Or.inr (by omega), by omega⟩

/-- Completion on an explicitly split vertex list. The clean ordinary block,
private rows, full defect row sums and original commutator are hypotheses.
No correction block law or simplicity hypothesis is imposed on M. -/
theorem correction {O L : Type} [DecidableEq O] [DecidableEq L]
    (os : List O) (ls : List L) (nd : ls.Nodup) (full : ∀ a, a ∈ ls)
    (C : O → O → Int) (X : O → L → Int) (B : L → L → Int)
    (p : L → O) (e : L → Int)
    (cs : ∀ x y, C x y = C y x) (bs : ∀ a b, B a b = B b a)
    (bn : ∀ a b, 0 ≤ B a b)
    (privateRow : ∀ a c, X (p a) c = LowBlock.delta a c)
    (qn : ∀ x y, 0 ≤ residual os ls (entry C X B) x y)
    (clean : ∀ x y, residual os ls (entry C X B) (.inl x) (.inl y) = 0)
    (qdiag : ∀ a, residual os ls (entry C X B) (.inr a) (.inr a) = e a)
    (row : ∀ x,
      vertexTotal os ls (residual os ls (entry C X B) x) =
      15 * extendDeficit e x +
        vertexTotal os ls (fun z => entry C X B x z * extendDeficit e z))
    (comm : ∀ x y,
      vertexTotal os ls (fun z => entry C X B x z *
        residual os ls (entry C X B) z y) -
      vertexTotal os ls (fun z => residual os ls (entry C X B) x z *
        entry C X B z y) = 2 * (extendDeficit e y - extendDeficit e x)) :
    ∃ M : L → L → Int,
      (∀ a b, M a b = residual os ls (entry C X B) (.inl (p a)) (.inr b)) ∧
      (∀ a b, M a b = M b a) ∧
      (∀ a, total ls (M a) = e a) ∧
      (∀ a, M a a = 0) ∧
      (∀ a b, (M a b = 0 ∨ M a b = 1) ∧ B a b * M a b = 0) ∧
      ∀ x y, residual os ls (entry C X (fun a b => B a b + M a b)) x y = 0 := by
  let A := entry C X B
  let F := residual os ls A
  let P : O → L → Int := fun x b => F (.inl x) (.inr b)
  let M : L → L → Int := fun a b => P (p a) b
  have as : ∀ x y, A x y = A y x := by
    intro x y
    cases x <;> cases y
    · apply cs
    · rfl
    · rfl
    · apply bs
  have fs : ∀ x y, F x y = F y x := by
    intro x y
    unfold F residual target
    rw [score_symm_of_entry os ls A x y (as x y)]
    by_cases h : x = y
    · subst y
      rfl
    · simp only [h, Ne.symm h, if_false]
  have cleanF (x y : O) : F (.inl x) (.inl y) = 0 := clean x y
  have diagF (a : L) : F (.inr a) (.inr a) = e a := qdiag a
  have ooComm (x y : O) :
      total ls (fun c => X x c * P y c) = total ls (fun c => P x c * X y c) := by
    have h := comm (.inl x) (.inl y)
    change vertexTotal os ls (fun z => A (.inl x) z * F z (.inl y)) -
      vertexTotal os ls (fun z => F (.inl x) z * A z (.inl y)) = 0 at h
    simp only [vertexTotal, A, entry, cleanF, Int.mul_zero, Int.zero_mul,
      total_zero, Int.zero_add] at h
    have flipped : total ls (fun c => X x c * F (.inr c) (.inl y)) =
        total ls (fun c => X x c * P y c) := by
      apply total_congr
      intro c
      rw [fs (.inr c) (.inl y)]
    change total ls (fun c => X x c * F (.inr c) (.inl y)) -
      total ls (fun c => P x c * X y c) = 0 at h
    rw [flipped] at h
    omega
  have coord (f : L → Int) (a : L) :
      total ls (fun c => f c * X (p a) c) = f a := by
    calc
      _ = total ls (fun c => LowBlock.delta a c * f c) := by
        apply total_congr
        intro c
        rw [privateRow, Int.mul_comm]
      _ = _ := dot_delta ls a f nd full
  have factLeft (x : O) (a : L) :
      total ls (fun c => X x c * M a c) = P x a := by
    rw [ooComm x (p a), coord]
  have ms (a b : L) : M a b = M b a := by
    calc
      _ = total ls (fun c => X (p a) c * M b c) := (factLeft (p a) b).symm
      _ = total ls (fun c => M b c * X (p a) c) :=
        total_congr _ _ _ (fun c => Int.mul_comm _ _)
      _ = _ := coord (M b) a
  have factor (x : O) (a : L) :
      P x a = total ls (fun c => X x c * M c a) := by
    rw [← factLeft x a]
    apply total_congr
    intro c
    rw [ms a c]
  have mass (a : L) : total ls (M a) = e a := by
    have h := row (.inl (p a))
    simp only [vertexTotal, extendDeficit, entry, clean, Int.mul_zero,
      total_zero, Int.zero_add] at h
    change total ls (M a) = total ls (fun c => X (p a) c * e c) at h
    rw [h]
    calc
      _ = total ls (fun c => LowBlock.delta a c * e c) := by
        apply total_congr
        intro c
        rw [privateRow]
      _ = _ := dot_delta ls a e nd full
  have column (b : L) : total ls (fun c => M c b) = e b := by
    rw [← mass b]
    apply total_congr
    intro c
    exact ms c b
  let ordinaryCommon (a c : L) := total os (fun z => C (p a) z * X z c)
  have privateCodegree (a c : L) :
      ordinaryCommon a c = 2 - LowBlock.delta a c - M a c - B a c := by
    have hl : total ls (fun k => X (p a) k * B c k) = B a c := by
      calc
        _ = total ls (fun k => B c k * X (p a) k) :=
          total_congr _ _ _ (fun k => Int.mul_comm _ _)
        _ = B c a := coord (B c) a
        _ = _ := bs c a
    have hm : M a c = 2 - ordinaryCommon a c - B a c - LowBlock.delta a c := by
      change F (.inl (p a)) (.inr c) = _
      unfold F residual target score
      simp only [Sum.inl_ne_inr, if_false, A, entry]
      rw [hl, privateRow]
      change 2 - (ordinaryCommon a c + B a c + LowBlock.delta a c) = _
      omega
    omega
  have privateComm (a b : L) :
      total ls (fun c => ordinaryCommon a c * M c b) + F (.inr a) (.inr b) -
      total ls (fun c => M a c * B c b) = 2 * e b := by
    have h := comm (.inl (p a)) (.inr b)
    simp only [vertexTotal, entry, extendDeficit, clean, Int.zero_mul,
      total_zero, Int.zero_add, Int.sub_zero] at h
    have low : total ls (fun c => X (p a) c * F (.inr c) (.inr b)) =
        F (.inr a) (.inr b) := by
      calc
        _ = total ls (fun c => F (.inr c) (.inr b) * X (p a) c) :=
          total_congr _ _ _ (fun c => Int.mul_comm _ _)
        _ = _ := coord _ a
    have ordinary : total os (fun z => C (p a) z * P z b) =
        total ls (fun c => ordinaryCommon a c * M c b) := by
      calc
        _ = total os (fun z => total ls (fun c => (C (p a) z * X z c) * M c b)) := by
          apply total_congr
          intro z
          rw [factor z b, ← total_left]
          apply total_congr
          intro c
          exact (Int.mul_assoc _ _ _).symm
        _ = total ls (fun c => total os (fun z => (C (p a) z * X z c) * M c b)) :=
          total_swap' os ls _
        _ = _ := by
          apply total_congr
          intro c
          exact total_right os _ _
    change total os (fun z => C (p a) z * P z b) +
        total ls (fun c => X (p a) c * F (.inr c) (.inr b)) -
        total ls (fun c => M a c * B c b) = 2 * e b at h
    rwa [low, ordinary] at h
  have lowLaw (a b : L) : F (.inr a) (.inr b) = lowGain ls B M a b := by
    have h := LowBlock.residual_entry ls a b M B (fun x y => F (.inr x) (.inr y))
      (ordinaryCommon a) (e b) nd (full a) (column b) (privateCodegree a) (privateComm a b)
    rw [lowGain_column_form ls B M a b bs ms]
    change F (.inr a) (.inr b) = M a b +
      total ls (fun c => M a c * M c b) + total ls (fun c => B a c * M c b) +
      total ls (fun c => M a c * B c b) at h
    omega
  have mn (a b : L) : 0 ≤ M a b := qn (.inl (p a)) (.inr b)
  have hsimple (a : L) : M a a = 0 ∧ ∀ b, (M a b = 0 ∨ M a b = 1) ∧
      B a b * M a b = 0 := by
    apply forcing ls full (M a) (B a) (M a a) (mn a) (bn a) (mn a a)
    have h := lowLaw a a
    rw [diagF a] at h
    rw [mass a]
    unfold lowGain at h
    omega
  refine ⟨M, fun _ _ => rfl, ms, mass, fun a => (hsimple a).1,
    fun a b => (hsimple a).2 b, ?_⟩
  have complete := completed_score os ls C X B M
  have ho (x y : O) : score os ls A (.inl x) (.inl y) = (if x = y then 14 else 2) := by
    have h := clean x y
    change target (Sum.inl x : Vertex O L) (.inl y) - score os ls A (.inl x) (.inl y) = 0 at h
    simp only [target, Sum.inl.injEq] at h
    omega
  have hx (x : O) (b : L) : score os ls A (.inl x) (.inr b) +
      crossGain ls X M x b = 2 := by
    rw [crossGain_column_form ls X M x b ms, ← factor x b]
    change score os ls A (.inl x) (.inr b) + F (.inl x) (.inr b) = 2
    simp only [F, residual, target, Sum.inl_ne_inr, if_false]
    omega
  have hl (a b : L) : score os ls A (.inr a) (.inr b) +
      lowGain ls B M a b = (if a = b then 14 else 2) := by
    rw [← lowLaw]
    simp only [F, residual, target, Sum.inr.injEq]
    omega
  intro x y
  unfold residual target
  rw [complete ho hx hl x y]
  exact Int.sub_self _

def bitAdj {O L : Type} (C : O → O → Bool) (X : O → L → Bool) (B : L → L → Bool) :
    Vertex O L → Vertex O L → Int :=
  entry (fun x y => bit (C x y)) (fun x b => bit (X x b)) (fun a b => bit (B a b))

noncomputable def boolDegree {O L : Type} (os : List O) (ls : List L)
    (T : Vertex O L → Vertex O L → Bool) (x : Vertex O L) : Int :=
  vertexTotal os ls (fun z => bit (T x z))

noncomputable def boolCodegree {O L : Type} (os : List O) (ls : List L)
    (T : Vertex O L → Vertex O L → Bool) (x y : Vertex O L) : Int :=
  vertexTotal os ls (fun z => bit (T x z && T y z))

private theorem bit_and (a b : Bool) : bit (a && b) = bit a * bit b := by
  cases a <;> cases b <;> decide

theorem score_bool {O L : Type} (os : List O) (ls : List L)
    (T : Vertex O L → Vertex O L → Bool) (x y : Vertex O L) :
    score os ls (fun v w => bit (T v w)) x y =
      boolCodegree os ls T x y + bit (T x y) := by
  simp only [score, boolCodegree, vertexTotal, bit_and]

/-- A positive deficit gives a named fresh edge in the Boolean completion.
For a graph interpretation, the ordinary and low lists are enumerations of
their vertex sets. This theorem stays on Boolean adjacency on the sum type. -/
theorem correctionBool {O L : Type} [DecidableEq O] [DecidableEq L]
    (os : List O) (ls : List L) (nd : ls.Nodup) (full : ∀ a, a ∈ ls)
    (C : O → O → Bool) (X : O → L → Bool) (B : L → L → Bool)
    (p : L → O) (e : L → Int)
    (cs : ∀ x y, C x y = C y x) (bs : ∀ a b, B a b = B b a)
    (cl : ∀ x, C x x = false) (bl : ∀ a, B a a = false)
    (positive : ∃ a, 0 < e a)
    (privateRow : ∀ a c, bit (X (p a) c) = LowBlock.delta a c)
    (qn : ∀ x y, 0 ≤ residual os ls (bitAdj C X B) x y)
    (clean : ∀ x y, residual os ls (bitAdj C X B) (.inl x) (.inl y) = 0)
    (qdiag : ∀ a, residual os ls (bitAdj C X B) (.inr a) (.inr a) = e a)
    (row : ∀ x,
      vertexTotal os ls (residual os ls (bitAdj C X B) x) =
      15 * extendDeficit e x +
        vertexTotal os ls (fun z => bitAdj C X B x z * extendDeficit e z))
    (comm : ∀ x y,
      vertexTotal os ls (fun z => bitAdj C X B x z *
        residual os ls (bitAdj C X B) z y) -
      vertexTotal os ls (fun z => residual os ls (bitAdj C X B) x z *
        bitAdj C X B z y) = 2 * (extendDeficit e y - extendDeficit e x)) :
    ∃ T : Vertex O L → Vertex O L → Bool,
      (∀ x y, T x y = T y x) ∧
      (∀ x, T x x = false) ∧
      (∀ x y, boolEntry C X B x y = true → T x y = true) ∧
      (∀ x, boolDegree os ls T x = 14) ∧
      (∀ x y, x ≠ y → boolCodegree os ls T x y ≤ 2 ∧
        (T x y = true → boolCodegree os ls T x y ≤ 1)) ∧
      ∃ a b : L, a ≠ b ∧ B a b = false ∧ T (.inr a) (.inr b) = true := by
  have bn (a b : L) : 0 ≤ bit (B a b) := by cases B a b <;> decide
  obtain ⟨M, _, ms, mass, diag, simple, complete⟩ :=
    correction os ls nd full (fun x y => bit (C x y)) (fun x a => bit (X x a))
      (fun a b => bit (B a b)) p e (fun x y => congrArg bit (cs x y))
      (fun a b => congrArg bit (bs a b)) bn privateRow qn clean qdiag row comm
  let E (a b : L) := decide (M a b = 1)
  have equalBit (a b : L) : bit (E a b) = M a b := by
    rcases (simple a b).1 with h | h <;> simp [E, bit, h]
  have disjoint (a b : L) : B a b = false ∨ E a b = false := by
    cases hB : B a b with
    | false => exact Or.inl rfl
    | true =>
      have product := (simple a b).2
      simp [hB, bit] at product
      exact Or.inr (by simp [E, product])
  let T := boolEntry C X (fun a b => B a b || E a b)
  have converted (v w : Vertex O L) :
      bit (T v w) =
        entry (fun x y => bit (C x y)) (fun x a => bit (X x a))
          (fun a b => bit (B a b) + M a b) v w := by
    cases v <;> cases w
    · rfl
    · rfl
    · rfl
    · rename_i a b
      change bit (B a b || E a b) = bit (B a b) + M a b
      rw [bit_or_disjoint _ _ (disjoint a b), equalBit]
  have allScore (x y : Vertex O L) :
      boolCodegree os ls T x y + bit (T x y) = target x y := by
    rw [← score_bool]
    have hfun : (fun v w => bit (T v w)) =
        entry (fun x y => bit (C x y)) (fun x a => bit (X x a))
          (fun a b => bit (B a b) + M a b) := by
      funext v w
      exact converted v w
    rw [hfun]
    have hx := complete x y
    unfold residual at hx
    omega
  have loop (x : Vertex O L) : T x x = false := by
    cases x with
    | inl x => exact cl x
    | inr a => simp [T, boolEntry, bl, E, diag]
  refine ⟨T, ?_, loop, ?_, ?_, ?_, ?_⟩
  · intro x y
    cases x <;> cases y
    · apply cs
    · rfl
    · rfl
    · rename_i a b
      simp only [T, boolEntry, E, bs a b, ms a b]
  · intro x y old
    cases x with
    | inl x => cases y <;> exact old
    | inr a =>
      cases y with
      | inl y => exact old
      | inr b =>
        change B a b = true at old
        change (B a b || E a b) = true
        rw [old]
        rfl
  · intro x
    have h := allScore x x
    simpa [loop x, bit, target, boolCodegree, boolDegree] using h
  · intro x y different
    have h := allScore x y
    simp only [target, if_neg different] at h
    constructor
    · cases hbit : T x y <;> simp [hbit, bit] at h <;> omega
    · intro present
      simp [present, bit] at h
      omega
  · obtain ⟨a, hpos⟩ := positive
    have one : ∃ b, M a b = 1 := by
      by_cases found : ∃ b, M a b = 1
      · exact found
      · have allZero (b : L) : M a b = 0 :=
          ((simple a b).1).resolve_right (fun h => found ⟨b,h⟩)
        have noMass : total ls (M a) = 0 :=
          (total_congr ls _ _ allZero).trans (total_zero ls)
        have he := mass a
        omega
    obtain ⟨b, h1⟩ := one
    have hab : a ≠ b := by
      intro same
      subst b
      have d := diag a
      omega
    have he : E a b = true := by simp [E, h1]
    have hold := (disjoint a b).resolve_right (by simp [he])
    exact ⟨a, b, hab, hold, by simp [T, boolEntry, he]⟩


end ConwayCompletion.GeneralCorrection

-- PartitionTransport.lean

namespace ConwayPartition

open ConwayCompletion
open ConwayCompletion.GeneralCorrection

abbrev Ordinary {V : Type} (p : V → Prop) := {x : V // ¬ p x}
abbrev Low {V : Type} (p : V → Prop) := {x : V // p x}

abbrev Split {V : Type} (p : V → Prop) := Sum (Ordinary p) (Low p)

def away {V : Type} (p : V → Prop) [DecidablePred p] : List V → List (Ordinary p)
  | [] => []
  | v :: vs => if h : p v then away p vs else ⟨v,h⟩ :: away p vs

def into {V : Type} (p : V → Prop) [DecidablePred p] : List V → List (Low p)
  | [] => []
  | v :: vs => if h : p v then ⟨v,h⟩ :: into p vs else into p vs

def encode {V : Type} (p : V → Prop) [DecidablePred p] (v : V) : Split p :=
  if h : p v then .inr ⟨v,h⟩ else .inl ⟨v,h⟩

def decode {V : Type} (p : V → Prop) : Split p → V
  | .inl v => v.val
  | .inr v => v.val

@[simp] theorem encode_ordinary {V : Type} (p : V → Prop) [DecidablePred p]
    (x : Ordinary p) : encode p x.val = .inl x := by
  simp [encode, x.property]

@[simp] theorem encode_low {V : Type} (p : V → Prop) [DecidablePred p]
    (x : Low p) : encode p x.val = .inr x := by
  simp [encode, x.property]

@[simp] theorem decode_encode {V : Type} (p : V → Prop) [DecidablePred p]
    (v : V) : decode p (encode p v) = v := by
  by_cases h : p v <;> simp [decode, encode, h]

@[simp] theorem encode_decode {V : Type} (p : V → Prop) [DecidablePred p]
    (z : Split p) : encode p (decode p z) = z := by
  cases z <;> simp [decode]

theorem decode_injective {V : Type} (p : V → Prop) [DecidablePred p]
    (x y : Split p) (h : decode p x = decode p y) : x = y := by
  simpa using congrArg (encode p) h

@[simp] theorem mem_into {V : Type} (p : V → Prop) [DecidablePred p]
    (vs : List V) (a : Low p) : a ∈ into p vs ↔ a.val ∈ vs := by
  induction vs with
  | nil => simp [into]
  | cons x xs ih =>
    by_cases hx : p x
    · simp [into, hx, ih, Subtype.ext_iff]
    · have hn : a.val ≠ x := fun h => hx (h ▸ a.property)
      simp [into, hx, ih, hn]

theorem nodup_into {V : Type} (p : V → Prop) [DecidablePred p]
    (vs : List V) (h : vs.Nodup) : (into p vs).Nodup := by
  induction vs with
  | nil => simp [into]
  | cons x xs ih =>
    obtain ⟨absent, rest⟩ := List.nodup_cons.mp h
    by_cases hx : p x <;> simp [into, hx, ih rest, absent]

private theorem total_cons {U : Type} (x : U) (xs : List U) (f : U → Int) :
    CompletedResidual.total (x :: xs) f = f x + CompletedResidual.total xs f := rfl

theorem split_total {V : Type} (p : V → Prop) [DecidablePred p]
    (vs : List V) (f : V → Int) :
    vertexTotal (away p vs) (into p vs) (fun z => f (decode p z)) =
    ConwayRowDefect.total vs f := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    unfold vertexTotal at ih ⊢
    simp only [decode] at ih
    by_cases hx : p x
    · simp only [away, into, dif_pos hx, total_cons, decode, ConwayRowDefect.total_cons]
      omega
    · simp only [away, into, dif_neg hx, total_cons, decode, ConwayRowDefect.total_cons]
      omega

theorem split_total_pull {V : Type} (p : V → Prop) [DecidablePred p]
    (vs : List V) (f : Split p → Int) :
    vertexTotal (away p vs) (into p vs) f = ConwayRowDefect.total vs (fun v => f (encode p v)) := by
  have h := split_total p vs (fun v => f (encode p v))
  simpa only [encode_decode] using h

end ConwayPartition

-- PackingGeometry.lean

namespace ConwayGeometry
open ConwayRowDefect

/-- Explicit finite enumeration and the local hypotheses of the site problem. -/
structure Packing (V : Type) where
  vs : List V
  A : V → V → Bool
  full : ∀ x, x ∈ vs
  nd : vs.Nodup
  size : vs.length = 99
  sym : ∀ x y, A x y = A y x
  loop : ∀ x, A x x = false
  caps : ∀ x y, x ≠ y → bit (A x y) + codegree vs A x y ≤ 2
  maxdeg : ∀ x, (vs.filter (A x)).length ≤ 14

namespace Packing
variable {V : Type} [DecidableEq V] (P : Packing V)

def ndeg (x : V) := (P.vs.filter (P.A x)).length
def eps (x : V) : Int := 14 - degree P.vs P.A x
def low := P.vs.filter (fun x => decide (P.ndeg x < 14))
def q (x y : V) : Int :=
  (if x = y then 14 else 2) - (bit (P.A x y) + codegree P.vs P.A x y)

omit [DecidableEq V] in
theorem deg_eq (x : V) : degree P.vs P.A x = (P.ndeg x : Int) := by
  rw [degree, total_bit_count, List.countP_eq_length_filter]
  rfl

omit [DecidableEq V] in
theorem low_iff (x : V) : x ∈ P.low ↔ P.ndeg x < 14 := by simp [low, P.full]

omit [DecidableEq V] in
theorem eps_nonneg (x : V) : 0 ≤ P.eps x := by
  have h : P.ndeg x ≤ 14 := P.maxdeg x
  rw [eps, P.deg_eq]
  omega

omit [DecidableEq V] in
theorem eps_ordinary (x : V) (hx : x ∉ P.low) : P.eps x = 0 := by
  rw [P.low_iff] at hx
  have h : P.ndeg x ≤ 14 := P.maxdeg x
  rw [eps, P.deg_eq]
  omega

theorem diag (x : V) : P.q x x = P.eps x := by
  simp [q, eps, P.loop, bit, degree_of_codegree_diagonal]

theorem qnonneg (x y : V) : 0 ≤ P.q x y := by
  by_cases h : x = y
  · subst y; rw [P.diag]; exact P.eps_nonneg x
  · have hc := P.caps x y h
    simp only [q, if_neg h]
    omega

theorem fullRow (x : V) : total P.vs (P.q x) =
    15 * P.eps x + total P.vs (fun k => bit (P.A x k) * P.eps k) := by
  have split : total P.vs (P.q x) = rowDefect P.vs P.A x + P.eps x := by
    unfold rowDefect
    rw [← total_indicator P.vs x (P.eps x) P.nd (P.full x), ← total_add]
    apply total_congr_on
    intro y _
    by_cases h : x = y
    · subst y; simp [P.diag]
    · simp only [q, if_neg h]
      omega
  rw [split, rowDefect_eq_degreeDeficits P.vs P.A P.sym P.loop P.nd P.size x (P.full x)]
  unfold eps
  omega

theorem comm (x y : V) :
    total P.vs (fun k => bit (P.A x k) * P.q k y) -
      total P.vs (fun k => P.q x k * bit (P.A k y)) =
    2 * (P.eps y - P.eps x) := by
  let adj := fun x y => bit (P.A x y)
  have eq : ∀ a b, ConwayCommutator.residual P.vs adj a b = P.q a b := by
    intro a b
    change (if a = b then 12 else 0) + 2 -
        total P.vs (fun k => adj a k * adj k b) - adj a b = _
    have walks : total P.vs (fun k => adj a k * adj k b) = codegree P.vs P.A a b := by
      apply total_congr_on
      intro k _
      unfold adj
      rw [P.sym k b, bit_and]
    rw [walks]
    by_cases h : a = b
    · simp only [q, if_pos h, adj]
      omega
    · simp only [q, if_neg h, adj]
      omega
  have hc := ConwayCommutator.residual_commutator P.vs adj
    (fun a b => by simp only [adj, P.sym a b]) P.nd x y (P.full x) (P.full y)
  simp only [eq] at hc
  calc
    _ = 2 * (degree P.vs P.A x - degree P.vs P.A y) := hc
    _ = _ := by unfold eps; omega

omit [DecidableEq V] in
theorem natCaps (x y : V) (h : x ≠ y) :
    (if P.A x y then 1 else 0) + (ConwayNeighborSelection.commonNeighbors P.A P.vs x y).length ≤ 2 := by
  have t := P.caps x y h
  rw [codegree_is_count, List.countP_eq_length_filter] at t
  unfold ConwayNeighborSelection.commonNeighbors
  cases hb : P.A x y <;> simp [bit, hb] at t ⊢ <;> omega

omit [DecidableEq V] in
theorem lowMass : (P.low.map (fun x => 14 - P.ndeg x)).sum =
    (P.vs.map (fun x => 14 - P.ndeg x)).sum := by
  have aux (l : List V) :
      ((l.filter (fun x => decide (P.ndeg x < 14))).map (fun x => 14 - P.ndeg x)).sum =
      (l.map (fun x => 14 - P.ndeg x)).sum := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      by_cases h : P.ndeg x < 14
      · simp [h, ih]
      · have hz : 14 - P.ndeg x = 0 := by omega
        simp [h, hz, ih]
  exact aux P.vs

private theorem term_le {T : Type} (l : List T) (f : T → Int)
    (nn : ∀ k, 0 ≤ f k) (x : T) (hx : x ∈ l) : f x ≤ total l f := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rw [total_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · have := total_nonneg ys f (fun k _ => nn k)
      omega
    · have := ih ht
      have := nn y
      omega

private theorem positive_mass {T : Type} (l : List T) (f : T → Nat)
    (pos : ∀ x ∈ l, 0 < f x) : l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have a := pos x (by simp)
    have b := ih (fun k hk => pos k (List.mem_cons_of_mem _ hk))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem ordinary_block_zero (h : Nat) (hm : h ≤ 3)
    (mass : (P.vs.map (fun x => 14 - P.ndeg x)).sum = 2 * h)
    (x j : V) (hx : x ∉ P.low) (hj : j ∉ P.low) : P.q x j = 0 := by
  have pos (k : V) (hk : k ∈ P.low) : 0 < 14 - P.ndeg k := by
    have := (P.low_iff k).mp hk
    omega
  have count := positive_mass P.low (fun k => 14 - P.ndeg k) pos
  rw [P.lowMass, mass] at count
  have dx : P.ndeg x = 14 := by
    have := P.maxdeg x
    change P.ndeg x ≤ 14 at this
    rw [P.low_iff] at hx
    omega
  obtain ⟨z, _, edge, avoid⟩ := ConwayNeighborSelection.pickClean P.A P.vs P.nd
    P.natCaps x P.low hx (by omega) dx
  have zo : z ∉ P.low := fun hz => (avoid z hz).1 rfl
  have weighted : total P.vs (fun k => bit (P.A z k) * P.eps k) = 0 := by
    calc
      _ = total P.vs (fun _ => 0) := by
        apply total_congr_on
        intro k _
        by_cases hk : k ∈ P.low
        · simp [P.sym z k, (avoid k hk).2, bit]
        · simp [P.eps_ordinary k hk]
      _ = _ := by simp [total_const]
  have row := P.fullRow z
  rw [P.eps_ordinary z zo, weighted] at row
  have zero (k : V) : P.q z k = 0 := by
    have := term_le P.vs (P.q z) (P.qnonneg z) k (P.full k)
    have := P.qnonneg z k
    omega
  have commute := P.comm z j
  simp only [zero, Int.zero_mul, total_const, Int.mul_zero, P.eps_ordinary z zo,
    P.eps_ordinary j hj] at commute
  have bound := term_le P.vs (fun k => bit (P.A z k) * P.q k j)
    (fun k => Int.mul_nonneg (by cases P.A z k <;> decide) (P.qnonneg k j)) x (P.full x)
  have rev : P.A z x = true := (P.sym z x).trans edge
  rw [rev] at bound
  simp only [show bit true = 1 from rfl, Int.one_mul] at bound
  have hz : total P.vs (fun k => bit (P.A z k) * P.q k j) = 0 := by simpa using commute
  rw [hz] at bound
  have := P.qnonneg x j
  omega

theorem private_neighbors (h : Nat) (hm : h ≤ 3)
    (mass : (P.vs.map (fun x => 14 - P.ndeg x)).sum = 2 * h)
    (a : V) (ha : a ∈ P.low) :
    ∃ x, x ∉ P.low ∧ ∀ b ∈ P.low, P.A x b = decide (a = b) := by
  obtain ⟨x, _, hax, xo, rest⟩ := ConwayNeighborSelection.pickPrivateOfDeficitSum
    P.A P.loop P.vs P.nd P.natCaps P.low (P.nd.filter _) a ha h hm
    (fun k hk => by have t := (P.low_iff k).mp hk; exact Nat.sub_pos_of_lt t)
    (P.lowMass.trans mass)
  refine ⟨x, xo, ?_⟩
  intro b hb
  rw [P.sym x b]
  by_cases eq : a = b
  · subst b; simpa using hax
  · simp [eq, rest b hb (Ne.symm eq)]

end Packing
end ConwayGeometry

-- PackingCompletion.lean

namespace ConwayGeometry.Packing

open ConwayPartition ConwayCompletion.CompletedResidual ConwayCompletion.GeneralCorrection

/-- Transport the complete Boolean correction from the ordinary/low partition
back to the original, explicitly enumerated vertex type. -/
theorem completeBool {V : Type} [DecidableEq V] (P : Packing V)
    (h : Nat) (positive : 0 < h) (small : h ≤ 3)
    (mass : (P.vs.map (fun x => 14 - P.ndeg x)).sum = 2 * h) :
    ∃ S : V → V → Bool,
      (∀ x y, S x y = S y x) ∧
      (∀ x, S x x = false) ∧
      (∀ x y, P.A x y = true → S x y = true) ∧
      (∀ x, ConwayRowDefect.degree P.vs S x = 14) ∧
      (∀ x y, x ≠ y → ConwayRowDefect.codegree P.vs S x y ≤ 2 ∧
        (S x y = true → ConwayRowDefect.codegree P.vs S x y ≤ 1)) ∧
      ∃ x y, x ≠ y ∧ P.A x y = false ∧ S x y = true := by
  classical
  let isLow (x : V) := x ∈ P.low
  let O := Ordinary isLow
  let L := Low isLow
  let os := away isLow P.vs
  let ls := into isLow P.vs
  let C (x y : O) := P.A x.val y.val
  let X (x : O) (a : L) := P.A x.val a.val
  let B (a b : L) := P.A a.val b.val
  let e (a : L) := P.eps a.val
  let back := decode isLow
  let front := encode isLow
  let A := bitAdj C X B
  have privateExists (a : L) : ∃ x : O, ∀ c : L, X x c = decide (a.val = c.val) := by
    obtain ⟨v, vo, vp⟩ := P.private_neighbors h small mass a.val a.property
    exact ⟨⟨v, vo⟩, fun c => vp c.val c.property⟩
  let p (a : L) : O := Classical.choose (privateExists a)
  have unitRow (a c : L) :
      bit (X (p a) c) = ConwayCompletion.LowBlock.delta a c := by
    change bit (X (Classical.choose (privateExists a)) c) = _
    rw [Classical.choose_spec (privateExists a) c]
    by_cases eq : c = a
    · subst c
      simp [bit, ConwayCompletion.LowBlock.delta]
    · have unequal : a.val ≠ c.val := fun same => eq (Subtype.ext same.symm)
      simp [bit, ConwayCompletion.LowBlock.delta, eq, unequal]
  have posLow : ∃ a : L, 0 < e a := by
    have nonzero := P.lowMass.trans mass
    cases he : P.low with
    | nil =>
      rw [he] at nonzero
      simp at nonzero
      omega
    | cons a tail =>
      have ha : a ∈ P.low := by simp [he]
      refine ⟨⟨a, ha⟩, ?_⟩
      have less := (P.low_iff a).mp ha
      change 0 < P.eps a
      rw [eps, P.deg_eq]
      omega
  have boolOrig (v w : Split isLow) :
      boolEntry C X B v w = P.A (back v) (back w) := by
    cases v <;> cases w
    · rfl
    · rfl
    · exact P.sym _ _
    · rfl
  have bitOrig (v w : Split isLow) :
      A v w = ConwayRowDefect.bit (P.A (back v) (back w)) := by
    cases v <;> cases w
    · rfl
    · rfl
    · exact congrArg ConwayRowDefect.bit (P.sym _ _)
    · rfl
  have bitRep :
      (fun v w => bit (boolEntry C X B v w)) = A := by
    funext v w
    rw [boolOrig, bitOrig]
    rfl
  have ep (v : Split isLow) : extendDeficit e v = P.eps (back v) := by
    cases v with
    | inl x => exact (P.eps_ordinary x.val x.property).symm
    | inr a => rfl
  have qRep (v w : Split isLow) :
      residual os ls A v w = P.q (back v) (back w) := by
    have cd : boolCodegree os ls (boolEntry C X B) v w =
        ConwayRowDefect.codegree P.vs P.A (back v) (back w) := by
      unfold boolCodegree
      simp only [boolOrig]
      exact split_total isLow P.vs (fun z => bit (P.A (back v) z && P.A (back w) z))
    have targets : target v w = (if back v = back w then 14 else 2) := by
      by_cases eq : v = w
      · subst w; simp [target]
      · have hn : back v ≠ back w := fun same => eq (decode_injective isLow v w same)
        simp [target, eq, hn]
    unfold ConwayCompletion.GeneralCorrection.residual q
    rw [← bitRep, score_bool, cd, boolOrig, targets]
    change _ = _ - (bit (P.A (back v) (back w)) + _)
    omega
  have rowRep (x : Split isLow) :
      vertexTotal os ls (residual os ls A x) =
        15 * extendDeficit e x + vertexTotal os ls (fun z => A x z * extendDeficit e z) := by
    rw [show residual os ls A x = (fun z => P.q (back x) (back z)) from funext (qRep x)]
    simp only [ep, bitOrig]
    rw [show vertexTotal os ls (fun z => P.q (back x) (back z)) =
      ConwayRowDefect.total P.vs (P.q (back x)) from split_total isLow P.vs (P.q (back x))]
    rw [show vertexTotal os ls (fun z => ConwayRowDefect.bit (P.A (back x) (back z)) * P.eps (back z)) =
      ConwayRowDefect.total P.vs (fun z => ConwayRowDefect.bit (P.A (back x) z) * P.eps z)
      from split_total isLow P.vs (fun z => ConwayRowDefect.bit (P.A (back x) z) * P.eps z)]
    exact P.fullRow (back x)
  have commRep (x y : Split isLow) :
      vertexTotal os ls (fun z => A x z * residual os ls A z y) -
      vertexTotal os ls (fun z => residual os ls A x z * A z y) =
        2 * (extendDeficit e y - extendDeficit e x) := by
    simp only [qRep, ep, bitOrig]
    rw [show vertexTotal os ls (fun z => ConwayRowDefect.bit (P.A (back x) (back z)) * P.q (back z) (back y)) =
      ConwayRowDefect.total P.vs (fun z => ConwayRowDefect.bit (P.A (back x) z) * P.q z (back y))
      from split_total isLow P.vs (fun z => ConwayRowDefect.bit (P.A (back x) z) * P.q z (back y))]
    rw [show vertexTotal os ls (fun z => P.q (back x) (back z) * ConwayRowDefect.bit (P.A (back z) (back y))) =
      ConwayRowDefect.total P.vs (fun z => P.q (back x) z * ConwayRowDefect.bit (P.A z (back y)))
      from split_total isLow P.vs (fun z => P.q (back x) z * ConwayRowDefect.bit (P.A z (back y)))]
    exact P.comm (back x) (back y)
  have nds : ls.Nodup := nodup_into isLow P.vs P.nd
  have alls (a : L) : a ∈ ls := (mem_into isLow P.vs a).mpr (P.full a.val)
  obtain ⟨T, Tsym, Tloop, sub, deg, packed, a, b, fresh, old, new⟩ :=
    correctionBool os ls nds alls C X B p e
      (fun x y => P.sym x.val y.val) (fun x y => P.sym x.val y.val)
      (fun x => P.loop x.val) (fun a => P.loop a.val) posLow unitRow
      (fun x y => by rw [qRep]; exact P.qnonneg _ _)
      (fun x y => by rw [qRep]; exact P.ordinary_block_zero h small mass x.val y.val x.property y.property)
      (fun x => by rw [qRep]; exact P.diag x.val) rowRep commRep
  let S (x y : V) := T (front x) (front y)
  have contain (x y : V) (xy : P.A x y = true) : S x y = true := by
    apply sub
    rw [boolOrig]
    simpa only [back, front, decode_encode] using xy
  have degeq (x : V) : boolDegree os ls T (front x) = ConwayRowDefect.degree P.vs S x :=
    split_total_pull isLow P.vs _
  have cdeq (x y : V) : boolCodegree os ls T (front x) (front y) = ConwayRowDefect.codegree P.vs S x y :=
    split_total_pull isLow P.vs _
  refine ⟨S, fun x y => Tsym _ _, fun x => Tloop _, contain, ?_, ?_, ?_⟩
  · intro x
    rw [← degeq]
    exact deg _
  · intro x y hxy
    rw [← cdeq]
    apply packed
    intro same
    apply hxy
    have hback := congrArg (decode isLow) same
    change decode isLow (encode isLow x) = decode isLow (encode isLow y) at hback
    simpa only [decode_encode] using hback
  · refine ⟨a.val, b.val, fun same => fresh (Subtype.ext same), old, ?_⟩
    change T (encode isLow a.val) (encode isLow b.val) = true
    simpa only [encode_low] using new

end ConwayGeometry.Packing

-- NativeAugmentation.lean

namespace ConwaySite
open scoped BigOperators Classical

private abbrev V := Fin 99
private noncomputable def vertices : List V := (Finset.univ : Finset V).toList

private noncomputable def adj (G : SimpleGraph V) (x y : V) : Bool := by
  classical exact decide (G.Adj x y)

private theorem view (G : SimpleGraph V) (x y : V) :
    adj G x y = true ↔ G.Adj x y := by classical simp [adj]

private theorem filter_card (p : V → Bool) :
    (vertices.filter p).length = (Finset.univ.filter fun z : V => p z = true).card := by
  classical
  unfold vertices
  rw [← List.toFinset_card_of_nodup (Finset.univ.nodup_toList.filter p)]
  congr 1
  ext z
  simp

private theorem degree_count (G : SimpleGraph V) (x : V) :
    (vertices.filter (adj G x)).length = G.degree x := by
  classical
  rw [filter_card, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext z
  simp [view]

private theorem codegree_count (G : SimpleGraph V) (A : V → V → Bool)
    (rep : ∀ x y, A x y = true ↔ G.Adj x y) (x y : V) :
    ConwayRowDefect.codegree vertices A x y =
      ((G.neighborSet x ∩ G.neighborSet y).ncard : Int) := by
  classical
  rw [ConwayRowDefect.codegree_is_count, List.countP_eq_length_filter, filter_card]
  have sets : (↑(Finset.univ.filter fun z : V => (A x z && A y z) = true) : Set V) =
      G.neighborSet x ∩ G.neighborSet y := by
    ext z
    simp [rep]
  rw [← sets, Set.ncard_coe_finset]

/-- Coverage of the full inclusive site interval, with native Mathlib graph predicates. -/
theorem augment (G : SimpleGraph (Fin 99)) (lower : 690 ≤ G.edgeSet.ncard)
    (upper : G.edgeSet.ncard ≤ 692)
    (caps : ∀ x y, x ≠ y →
      (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 2 ∧
      (G.Adj x y → (G.neighborSet x ∩ G.neighborSet y).ncard ≤ 1))
    (maxdeg : ∀ x, G.degree x ≤ 14) :
    ∃ K : SimpleGraph (Fin 99),
      (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ K = G ⊔ SimpleGraph.edge u v) ∧
      K.edgeSet.ncard = G.edgeSet.ncard + 1 ∧
      ∀ x y, x ≠ y →
        (K.neighborSet x ∩ K.neighborSet y).ncard ≤ 2 ∧
        (K.Adj x y → (K.neighborSet x ∩ K.neighborSet y).ncard ≤ 1) := by
  classical
  let P : ConwayGeometry.Packing V := {
    vs := vertices, A := adj G
    full := by intro x; simp [vertices]
    nd := Finset.univ.nodup_toList
    size := by simp [vertices]
    sym := by intro x y; simp only [adj, G.adj_comm x y]
    loop := by intro x; simp [adj]
    caps := by
      intro x y ne
      rw [codegree_count G (adj G) (view G)]
      obtain ⟨c₂,c₁⟩ := caps x y ne
      by_cases xy : G.Adj x y
      · have c := c₁ xy
        simp [adj, xy, ConwayRowDefect.bit]
        omega
      · simp [adj, xy, ConwayRowDefect.bit]
        omega
    maxdeg := by intro x; rw [degree_count]; exact maxdeg x }
  let h := 693 - G.edgeSet.ncard
  have mass : (P.vs.map (fun x => 14 - P.ndeg x)).sum = 2 * h := by
    have deg (x : V) : P.ndeg x = G.degree x := degree_count G x
    change (vertices.map (fun x => 14 - P.ndeg x)).sum = _
    simp only [deg, vertices, Finset.sum_map_toList]
    rw [Finset.sum_tsub_distrib _ (fun x _ => maxdeg x)]
    have hcard : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    rw [G.sum_degrees_eq_twice_card_edges, hcard]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    dsimp [h]
    omega
  obtain ⟨T, ts, tl, inc, _, tcaps, a, b, ne, fresh, present⟩ :=
    P.completeBool h (by dsimp [h]; omega) (by dsimp [h]; omega) mass
  let S : SimpleGraph V := {
    Adj := fun x y => T x y = true
    symm := ⟨fun x y xy => (ts y x).trans xy⟩
    loopless := ⟨fun x hx => by simp [tl x] at hx⟩ }
  have store : ∀ x y, T x y = true ↔ S.Adj x y := fun _ _ => Iff.rfl
  have inclusion : G ≤ S := fun {x y} xy => inc x y ((view G x y).mpr xy)
  have notEdge : ¬ G.Adj a b := fun xy => by
    have hxy := (view G a b).mpr xy
    change adj G a b = false at fresh
    simp [fresh] at hxy
  have oneSub : SimpleGraph.edge a b ≤ S := by
    apply SimpleGraph.edgeSet_subset_edgeSet.mp
    rw [SimpleGraph.edgeSet_edge_of_ne ne]
    exact Set.singleton_subset_iff.mpr ((store a b).mp present)
  let K := G ⊔ SimpleGraph.edge a b
  have below : K ≤ S := sup_le inclusion oneSub
  refine ⟨K, ⟨a,b,ne,notEdge,rfl⟩, ?_, ?_⟩
  · have added : K.edgeSet = insert s(a,b) G.edgeSet := by
      rw [show K = G ⊔ SimpleGraph.edge a b from rfl, SimpleGraph.edgeSet_sup,
        SimpleGraph.edgeSet_edge_of_ne ne]
      ext z
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_insert_iff]
      exact or_comm
    rw [added]
    exact Set.ncard_insert_of_notMem (fun hz => notEdge hz) (Set.toFinite _)
  · intro x y hxy
    have sub : K.neighborSet x ∩ K.neighborSet y ⊆ S.neighborSet x ∩ S.neighborSet y :=
      fun _ hz => ⟨below hz.1, below hz.2⟩
    have le := Set.ncard_le_ncard sub (Set.toFinite _)
    obtain ⟨two,one⟩ := tcaps x y hxy
    change ConwayRowDefect.codegree vertices T x y ≤ 2 at two
    change T x y = true → ConwayRowDefect.codegree vertices T x y ≤ 1 at one
    rw [codegree_count S T store] at two one
    refine ⟨by omega, ?_⟩
    intro edge
    have := one ((store x y).mpr (below edge))
    omega

end ConwaySite

theorem OMA.solution : OMA.R_Conway99Graph_conway99Graph_R1.H2 := ConwaySite.augment

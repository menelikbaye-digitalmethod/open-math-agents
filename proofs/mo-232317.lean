import OMAStatements.S_mo_232317

namespace Proof_S_mo_232317

open Finset
open OMA.S_mo_232317

structure Point (n b : ℕ) where
  coord : Fin n → Fin (b + 1)
  deriving DecidableEq, Fintype

instance {n b : ℕ} : CoeFun (Point n b) (fun _ => Fin n → Fin (b + 1)) :=
  ⟨Point.coord⟩

lemma point_ext {n b : ℕ} {x y : Point n b} (h : ∀ i, x i = y i) : x = y := by
  cases x
  cases y
  congr
  exact funext h

-- The order compares the largest value at a differing coordinate, with the
-- coordinate index breaking ties. It restricts to the same order on every slice.
def key {n : ℕ} (i : Fin n) (v : ℕ) : ℕ := v * n + i.val

lemma key_lt {n : ℕ} {i j : Fin n} {u v : ℕ} :
    key i u < key j v ↔ u < v ∨ u = v ∧ i < j := by
  have aux (a c : ℕ) (p q : Fin n) (h : a < c) : key p a < key q c := by
    have hmul := Nat.mul_le_mul_right n (show a + 1 ≤ c by omega)
    rw [Nat.add_mul] at hmul
    have hp := p.isLt
    unfold key
    omega
  rcases lt_trichotomy u v with h | h | h
  · simp [h, aux u v i j h]
  · subst v
    change u * n + i.val < u * n + j.val ↔ u < u ∨ u = u ∧ i.val < j.val
    omega
  · have h' := aux v u j i h
    simp [not_lt_of_gt h, (ne_of_gt h), not_lt_of_gt h']

def Earlier {n b : ℕ} (x y : Point n b) : Prop :=
  ∃ i : Fin n, x i < y i ∧
    ∀ j : Fin n, y j < x j → key j (x j).val < key i (y i).val

instance {n b : ℕ} (x y : Point n b) : Decidable (Earlier x y) :=
  inferInstanceAs (Decidable (∃ i : Fin n, x i < y i ∧
    ∀ j : Fin n, y j < x j → key j (x j).val < key i (y i).val))

lemma earlier_irrefl {n b : ℕ} (x : Point n b) : ¬ Earlier x x := by
  rintro ⟨i, hi, _⟩
  exact (lt_irrefl _ hi)

lemma earlier_asymm {n b : ℕ} {x y : Point n b} (h : Earlier x y) : ¬ Earlier y x := by
  rintro ⟨j, hj, hj'⟩
  obtain ⟨i, hi, hi'⟩ := h
  exact (lt_asymm (hi' j hj)) (hj' i hi)

lemma key_mono {n : ℕ} (i : Fin n) : Monotone (key i) := by
  intro a b h
  exact Nat.add_le_add_right (Nat.mul_le_mul_right n h) _

lemma key_strict {n : ℕ} (i : Fin n) : StrictMono (key i) := by
  intro a b h
  exact key_lt.mpr (Or.inl h)

lemma earlier_trans {n b : ℕ} {x y z : Point n b} (hxy : Earlier x y)
    (hyz : Earlier y z) : Earlier x z := by
  obtain ⟨i, hi, hi'⟩ := hxy
  obtain ⟨j, hj, hj'⟩ := hyz
  by_cases h : key i (y i).val ≤ key j (z j).val
  · refine ⟨j, lt_of_not_ge (fun hc => ?_), fun l hl => ?_⟩
    · exact (not_lt_of_ge (h.trans (key_mono j hc))) (hi' j (lt_of_lt_of_le hj hc))
    · by_cases hly : y l < x l
      · exact (hi' l hly).trans_le h
      · exact (key_mono l (le_of_not_gt hly)).trans_lt (hj' l (hl.trans_le (le_of_not_gt hly)))
  · have hh := lt_of_not_ge h
    have hiz : y i ≤ z i := by
      by_contra! h'
      exact lt_asymm hh (hj' i h')
    refine ⟨i, hi.trans_le hiz, fun l hl => ?_⟩
    by_cases hly : y l < x l
    · exact (hi' l hly).trans_le (key_mono i hiz)
    · exact ((key_mono l (le_of_not_gt hly)).trans_lt
        ((hj' l (hl.trans_le (le_of_not_gt hly))).trans hh)).trans_le (key_mono i hiz)

lemma earlier_total {n b : ℕ} {x y : Point n b} (h : x ≠ y) :
    Earlier x y ∨ Earlier y x := by
  classical
  let s := univ.filter fun i : Fin n => x i ≠ y i
  have hs : s.Nonempty := by
    by_contra hh
    apply h
    apply point_ext
    intro i
    by_contra hne
    exact hh ⟨i, mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  let w (i : Fin n) := key i (max (x i).val (y i).val)
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s w hs
  have hi' : x i ≠ y i := (mem_filter.mp hi).2
  have hstrict (j : Fin n) (hj : x j ≠ y j) (hji : j ≠ i) : w j < w i := by
    have hle := hmax j (by simp [s, hj])
    apply lt_of_le_of_ne hle
    intro heq
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · rcases lt_trichotomy (max (x j).val (y j).val) (max (x i).val (y i).val) with hv | hv | hv
      · exact (ne_of_lt (key_lt.mpr (Or.inl hv))) heq
      · exact (ne_of_lt (key_lt.mpr (Or.inr ⟨hv, hlt⟩))) heq
      · exact (ne_of_gt (key_lt.mpr (Or.inl hv))) heq
    · rcases lt_trichotomy (max (x j).val (y j).val) (max (x i).val (y i).val) with hv | hv | hv
      · exact (ne_of_lt (key_lt.mpr (Or.inl hv))) heq
      · exact (ne_of_gt (key_lt.mpr (Or.inr ⟨hv.symm, hgt⟩))) heq
      · exact (ne_of_gt (key_lt.mpr (Or.inl hv))) heq
  rcases lt_or_gt_of_ne hi' with hlt | hgt
  · left
    refine ⟨i, hlt, fun j hj => ?_⟩
    have hji : j ≠ i := fun e => lt_asymm (e ▸ hj) hlt
    simpa [w, max_eq_left (show (y j).val ≤ (x j).val from hj.le),
      max_eq_right (show (x i).val ≤ (y i).val from hlt.le)] using hstrict j (ne_of_gt hj) hji
  · right
    refine ⟨i, hgt, fun j hj => ?_⟩
    have hji : j ≠ i := fun e => lt_asymm (e ▸ hj) hgt
    simpa [w, max_eq_right (show (x j).val ≤ (y j).val from hj.le),
      max_eq_left (show (y i).val ≤ (x i).val from hgt.le)] using hstrict j (ne_of_lt hj) hji

instance {n b : ℕ} : LinearOrder (Point n b) where
  lt := Earlier
  le x y := x = y ∨ Earlier x y
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | hxy
    · exact hyz
    rcases hyz with rfl | hyz
    · exact Or.inr hxy
    exact Or.inr (earlier_trans hxy hyz)
  le_antisymm x y hxy hyx := by
    rcases hxy with h | h
    · exact h
    rcases hyx with h' | h'
    · exact h'.symm
    exact False.elim (earlier_asymm h h')
  le_total x y := by
    by_cases h : x = y
    · exact Or.inl (Or.inl h)
    exact (earlier_total h).imp Or.inr Or.inr
  lt_iff_le_not_ge x y := by
    constructor
    · intro h
      refine ⟨Or.inr h, fun hh => ?_⟩
      rcases hh with rfl | hh
      · exact earlier_irrefl _ h
      exact earlier_asymm h hh
    · rintro ⟨h | h, hh⟩
      · exact False.elim (hh (Or.inl h.symm))
      · exact h
  toDecidableLE := fun x y => inferInstanceAs (Decidable (x = y ∨ Earlier x y))
  toDecidableEq := instDecidableEqPoint
  toDecidableLT := fun x y => inferInstanceAs (Decidable (Earlier x y))

lemma earlier_of_coord_le {n b : ℕ} {x y : Point n b} (hle : ∀ i, x i ≤ y i)
    (hne : x ≠ y) : x < y := by
  rcases earlier_total hne with h | ⟨i, hi, _⟩
  · exact h
  · exact False.elim (not_lt_of_ge (hle i) hi)

def put {n b : ℕ} (x : Point n b) (i : Fin n) (a : Fin (b + 1)) : Point n b :=
  ⟨Function.update x.coord i a⟩

@[simp] lemma put_same {n b : ℕ} (x : Point n b) (i : Fin n) (a : Fin (b + 1)) :
    put x i a i = a := by simp [put]

@[simp] lemma put_other {n b : ℕ} (x : Point n b) {i j : Fin n} (h : j ≠ i)
    (a : Fin (b + 1)) : put x i a j = x j := by
  exact Function.update_of_ne h a x.coord

def insert {n b : ℕ} (i : Fin (n + 1)) (a : Fin (b + 1)) (x : Point n b) : Point (n + 1) b :=
  ⟨i.insertNth a x.coord⟩

def drop {n b : ℕ} (i : Fin (n + 1)) (x : Point (n + 1) b) : Point n b :=
  ⟨fun j => x (i.succAbove j)⟩

@[simp] lemma insert_same {n b : ℕ} (i : Fin (n + 1)) (a : Fin (b + 1)) (x : Point n b) :
    insert i a x i = a :=
  Fin.insertNth_apply_same (α := fun _ => Fin (b + 1)) i a x.coord

@[simp] lemma insert_other {n b : ℕ} (i : Fin (n + 1)) (a : Fin (b + 1)) (x : Point n b)
    (j : Fin n) : insert i a x (i.succAbove j) = x j :=
  Fin.insertNth_apply_succAbove (α := fun _ => Fin (b + 1)) i a x.coord j

@[simp] lemma drop_insert {n b : ℕ} (i : Fin (n + 1)) (a : Fin (b + 1)) (x : Point n b) :
    drop i (insert i a x) = x := by
  apply point_ext
  intro j
  exact insert_other i a x j

@[simp] lemma insert_drop {n b : ℕ} (i : Fin (n + 1)) (x : Point (n + 1) b) :
    insert i (x i) (drop i x) = x := by
  apply point_ext
  intro j
  by_cases h : j = i
  · subst j
    simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    exact insert_other i (x i) (drop i x) k

lemma insert_strict {n b : ℕ} (i : Fin (n + 1)) (a : Fin (b + 1)) :
    StrictMono (insert (b := b) i a) := by
  intro x y h
  obtain ⟨k, hk, hl⟩ := h
  change Earlier (insert i a x) (insert i a y)
  refine ⟨i.succAbove k, by simpa using hk, ?_⟩
  intro j hj
  have hji : j ≠ i := by
    rintro rfl
    simp at hj
  obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
  have hh := key_lt.mp (hl l (by simpa using hj))
  simp only [insert_other]
  exact key_lt.mpr (hh.imp id (fun ⟨hv, hi⟩ => ⟨hv, Fin.strictMono_succAbove i hi⟩))


def enumeration (n b : ℕ) : Fin (Fintype.card (Point n b)) ≃o Point n b :=
  Fintype.orderIsoFinOfCardEq _ rfl

def rank {n b : ℕ} (x : Point n b) : ℕ := ((enumeration n b).symm x).val

lemma rank_strict {n b : ℕ} : StrictMono (rank (n := n) (b := b)) :=
  fun _ _ h => (enumeration n b).symm.strictMono h

def initial (n b m : ℕ) : Finset (Point n b) :=
  univ.filter fun x => rank x < m

@[simp] lemma mem_initial {n b m : ℕ} {x : Point n b} :
    x ∈ initial n b m ↔ rank x < m := by simp [initial]

lemma card_initial {n b m : ℕ} (hm : m ≤ Fintype.card (Point n b)) :
    #(initial n b m) = m := by
  let e := enumeration n b
  let f : Fin m ↪ Point n b := (Fin.castLEEmb hm).trans e.toEquiv.toEmbedding
  have he : initial n b m = univ.map f := by
    ext x
    simp only [mem_initial, mem_map, mem_univ, true_and]
    constructor
    · intro h
      refine ⟨⟨rank x, h⟩, ?_⟩
      change e (e.symm x) = x
      exact e.apply_symm_apply x
    · rintro ⟨i, rfl⟩
      simp [f, rank, e]
  rw [he, card_map, card_univ, Fintype.card_fin]

def IsInitial {α : Type*} [LT α] (A : Finset α) : Prop :=
  ∀ ⦃x y⦄, x < y → y ∈ A → x ∈ A

lemma initial_lower (n b m : ℕ) : IsInitial (initial n b m) := by
  intro x y h hy
  exact mem_initial.mpr ((rank_strict h).trans (mem_initial.mp hy))

lemma eq_of_initial {α : Type*} [LinearOrder α] {A B : Finset α}
    (ha : IsInitial A) (hb : IsInitial B) (hc : #A = #B) : A = B := by
  by_contra hn
  have hab : ¬ A ⊆ B := fun h => hn (eq_of_subset_of_card_le h hc.ge)
  have hba : ¬ B ⊆ A := fun h => hn ((eq_of_subset_of_card_le h hc.le).symm)
  obtain ⟨a, ha', ha''⟩ := not_subset.mp hab
  obtain ⟨b, hb', hb''⟩ := not_subset.mp hba
  rcases lt_trichotomy a b with h | rfl | h
  · exact ha'' (hb h hb')
  · exact ha'' hb'
  · exact hb'' (ha h ha')

lemma sum_lt_of_exchange {α : Type*} [LinearOrder α] (f : α → ℕ) (hf : StrictMono f)
    {A B : Finset α} (hc : #A = #B) (hne : A ≠ B)
    (h : ∀ x ∈ A \ B, ∀ y ∈ B \ A, x < y) :
    (∑ x ∈ A, f x) < ∑ x ∈ B, f x := by
  classical
  have hA := card_sdiff_add_card_eq_card (inter_subset_left (s₁ := A) (s₂ := B))
  have hB := card_sdiff_add_card_eq_card (inter_subset_right (s₁ := A) (s₂ := B))
  have eA : A \ (A ∩ B) = A \ B := by ext x; simp only [mem_sdiff, mem_inter]; tauto
  have eB : B \ (A ∩ B) = B \ A := by ext x; simp only [mem_sdiff, mem_inter]; tauto
  rw [eA] at hA
  rw [eB] at hB
  have he : #(A \ B) = #(B \ A) := by omega
  have hp : (A \ B).Nonempty := by
    by_contra hn
    have hh := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hn)
    exact hne (eq_of_subset_of_card_le hh hc.ge)
  have hq : (B \ A).Nonempty := card_pos.mp (he ▸ card_pos.mpr hp)
  let y := (B \ A).min' hq
  have hy : y ∈ B \ A := min'_mem _ _
  have hu : (∑ x ∈ A \ B, f x) < ∑ _x ∈ A \ B, f y := by
    obtain ⟨x, hx⟩ := hp
    exact sum_lt_sum (fun z hz => (hf (h z hz y hy)).le) ⟨x, hx, hf (h x hx y hy)⟩
  have hv : (∑ _x ∈ B \ A, f y) ≤ ∑ x ∈ B \ A, f x :=
    sum_le_sum fun z hz => hf.monotone (min'_le _ _ hz)
  simp only [sum_const, nsmul_eq_mul] at hu hv
  rw [he] at hu
  have hu' := hu.trans_le hv
  have hsa := sum_sdiff (f := f) (inter_subset_left (s₁ := A) (s₂ := B))
  have hsb := sum_sdiff (f := f) (inter_subset_right (s₁ := A) (s₂ := B))
  rw [eA] at hsa
  rw [eB] at hsb
  omega

lemma initial_sum_le {n b : ℕ} (f : Point n b → ℕ) (hf : StrictMono f)
    (A : Finset (Point n b)) :
    (∑ x ∈ initial n b #A, f x) ≤ ∑ x ∈ A, f x := by
  by_cases he : initial n b #A = A
  · rw [he]
  · apply (sum_lt_of_exchange f hf (card_initial (card_le_univ A)) he ?_).le
    intro x hx y hy
    apply lt_of_not_ge
    intro hh
    exact (mem_sdiff.mp hy).2 (mem_initial.mpr
      ((rank_strict.monotone hh).trans_lt (mem_initial.mp (mem_sdiff.mp hx).1)))

lemma initial_sum_lt {n b : ℕ} (f : Point n b → ℕ) (hf : StrictMono f)
    {A : Finset (Point n b)} (he : initial n b #A ≠ A) :
    (∑ x ∈ initial n b #A, f x) < ∑ x ∈ A, f x := by
  apply sum_lt_of_exchange f hf (card_initial (card_le_univ A)) he
  intro x hx y hy
  apply lt_of_not_ge
  intro hh
  exact (mem_sdiff.mp hy).2 (mem_initial.mpr
    ((rank_strict.monotone hh).trans_lt (mem_initial.mp (mem_sdiff.mp hx).1)))

def insertEmb {n b : ℕ} (i : Fin (n + 1)) (a : Fin (b + 1)) : Point n b ↪ Point (n + 1) b :=
  ⟨insert i a, (insert_strict i a).injective⟩

def slice {n b : ℕ} (A : Finset (Point (n + 1) b)) (i : Fin (n + 1))
    (a : Fin (b + 1)) : Finset (Point n b) :=
  univ.filter fun x => insert i a x ∈ A

@[simp] lemma mem_slice {n b : ℕ} {A : Finset (Point (n + 1) b)} {i : Fin (n + 1)}
    {a : Fin (b + 1)} {x : Point n b} : x ∈ slice A i a ↔ insert i a x ∈ A := by
  simp [slice]

lemma slice_map {n b : ℕ} (A : Finset (Point (n + 1) b)) (i : Fin (n + 1))
    (a : Fin (b + 1)) : (slice A i a).map (insertEmb i a) = A.filter fun x => x i = a := by
  ext x
  simp only [mem_map, mem_slice, mem_filter]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, insert_same i a y⟩
  · rintro ⟨hx, hxi⟩
    subst a
    exact ⟨drop i x, by simpa only [insert_drop] using hx, insert_drop i x⟩

lemma sum_slices {n b : ℕ} (A : Finset (Point (n + 1) b)) (i : Fin (n + 1))
    (w : Point (n + 1) b → ℕ) :
    (∑ a : Fin (b + 1), ∑ x ∈ slice A i a, w (insert i a x)) = ∑ x ∈ A, w x := by
  rw [← sum_fiberwise A (fun x => x i) w]
  apply sum_congr rfl
  intro a _
  rw [← slice_map A i a, sum_map]
  rfl

lemma card_slices {n b : ℕ} (A : Finset (Point (n + 1) b)) (i : Fin (n + 1)) :
    (∑ a : Fin (b + 1), #(slice A i a)) = #A := by
  simpa using sum_slices A i (fun _ => 1)

def assemble {n b : ℕ} (i : Fin (n + 1)) (S : Fin (b + 1) → Finset (Point n b)) :
    Finset (Point (n + 1) b) := univ.filter fun x => drop i x ∈ S (x i)

@[simp] lemma slice_assemble {n b : ℕ} (i : Fin (n + 1)) (S : Fin (b + 1) → Finset (Point n b))
    (a : Fin (b + 1)) : slice (assemble i S) i a = S a := by
  ext x
  simp [assemble]

-- Setting one coordinate to zero represents the projection that deletes it.
-- The sum of the projection sizes is the quantity minimized by compression.
def proj {n b : ℕ} (A : Finset (Point n b)) (i : Fin n) : Finset (Point n b) :=
  A.image fun x => put x i 0

def cost {n b : ℕ} (A : Finset (Point n b)) : ℕ := ∑ i, #(proj A i)

lemma put_insert {n b : ℕ} (i : Fin (n + 1)) (a : Fin (b + 1)) (x : Point n b)
    (j : Fin n) (c : Fin (b + 1)) :
    put (insert i a x) (i.succAbove j) c = insert i a (put x j c) := by
  apply point_ext
  intro l
  by_cases h : l = i
  · subst l
    simp [Ne.symm (Fin.succAbove_ne i j)]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    by_cases hkj : k = j
    · subst k
      simp
    · simp [hkj, (Fin.succAbove_right_injective (p := i)).ne hkj]

lemma proj_slice {n b : ℕ} (A : Finset (Point (n + 1) b)) (i : Fin (n + 1))
    (a : Fin (b + 1)) (j : Fin n) :
    slice (proj A (i.succAbove j)) i a = proj (slice A i a) j := by
  ext x
  simp only [mem_slice, proj, mem_image]
  constructor
  · rintro ⟨y, hy, he⟩
    have hya : y i = a := by
      have hh := congrArg (fun z : Point (n + 1) b => z i) he
      simpa [Ne.symm (Fin.succAbove_ne i j)] using hh
    refine ⟨drop i y, by rw [← hya, insert_drop]; exact hy, ?_⟩
    have hh : insert i a (drop i y) = y := hya ▸ insert_drop i y
    rw [← hh, put_insert] at he
    exact (insert_strict i a).injective he
  · rintro ⟨y, hy, rfl⟩
    exact ⟨insert i a y, hy, put_insert i a y j 0⟩

lemma cost_slices {n b : ℕ} (A : Finset (Point (n + 1) b)) (i : Fin (n + 1)) :
    cost A = #(proj A i) + ∑ a : Fin (b + 1), cost (slice A i a) := by
  unfold cost
  rw [Fin.sum_univ_succAbove _ i]
  congr 1
  simp_rw [← proj_slice, ← card_slices (proj A _) i]
  exact sum_comm

lemma put_insert_self {n b : ℕ} (i : Fin (n + 1)) (a c : Fin (b + 1)) (x : Point n b) :
    put (insert i a x) i c = insert i c x := by
  apply point_ext
  intro j
  by_cases h : j = i
  · subst j
    simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    simp [Fin.succAbove_ne]

lemma proj_assemble {n b : ℕ} (i : Fin (n + 1))
    (S : Fin (b + 1) → Finset (Point n b)) :
    proj (assemble i S) i = (univ.biUnion S).map (insertEmb i 0) := by
  ext x
  simp only [proj, mem_image, mem_map, mem_biUnion, mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : drop i y ∈ S (y i) := by simpa [assemble] using hy
    refine ⟨drop i y, ⟨y i, hy'⟩, ?_⟩
    change insert i 0 (drop i y) = put y i 0
    rw [← put_insert_self i (y i), insert_drop]
  · rintro ⟨y, ⟨a, ha⟩, rfl⟩
    exact ⟨insert i a y, by simpa [assemble] using ha, put_insert_self i a 0 y⟩

lemma assemble_slices {n b : ℕ} (A : Finset (Point (n + 1) b)) (i : Fin (n + 1)) :
    assemble i (slice A i) = A := by
  ext x
  simp [assemble]

lemma slice_le_proj {n b : ℕ} (A : Finset (Point (n + 1) b)) (i : Fin (n + 1))
    (a : Fin (b + 1)) : #(slice A i a) ≤ #(proj A i) := by
  conv_rhs => rw [← assemble_slices A i, proj_assemble, card_map]
  exact card_le_card (subset_biUnion_of_mem _ (mem_univ a))

lemma proj_initial_slices {n b m : ℕ} (i : Fin (n + 1)) (M : Fin (b + 1) → ℕ)
    (hM : ∀ a, M a ≤ m) :
    #(proj (assemble i fun a => initial n b (M a)) i) ≤ m := by
  rw [proj_assemble, card_map]
  have hsub : univ.biUnion (fun a => initial n b (M a)) ⊆ initial n b (min m (Fintype.card (Point n b))) := by
    intro x hx
    obtain ⟨a, _, hxa⟩ := mem_biUnion.mp hx
    exact mem_initial.mpr (lt_min ((mem_initial.mp hxa).trans_le (hM a))
      ((enumeration n b).symm x).isLt)
  exact (card_le_card hsub).trans (by rw [card_initial (min_le_right _ _)]; exact min_le_left _ _)


def Stable {n b : ℕ} (A : Finset (Point n b)) : Prop :=
  ∀ ⦃x y : Point n b⦄, x < y → y ∈ A → (∃ i : Fin n, x i = y i) → x ∈ A

lemma stable_of_slices {n b : ℕ} {A : Finset (Point (n + 1) b)}
    (h : ∀ i a, IsInitial (slice A i a)) : Stable A := by
  rintro x y hxy hy ⟨i, hi⟩
  have hy' : drop i y ∈ slice A i (y i) := by simpa using hy
  have hxy' : drop i x < drop i y := by
    apply (insert_strict i (y i)).lt_iff_lt.mp
    have hx' : insert i (y i) (drop i x) = x := hi ▸ insert_drop i x
    rwa [hx', insert_drop]
  have hx := mem_slice.mp (h i (y i) hxy' hy')
  rwa [← hi, insert_drop] at hx

lemma put_le_mem {n b : ℕ} {A : Finset (Point (n + 2) b)} (h : Stable A)
    {x : Point (n + 2) b} (hx : x ∈ A) (i : Fin (n + 2)) {a : Fin (b + 1)}
    (ha : a ≤ x i) : put x i a ∈ A := by
  by_cases he : put x i a = x
  · rwa [he]
  have hle (j : Fin (n + 2)) : put x i a j ≤ x j := by
    by_cases hi : j = i
    · subst j
      simpa using ha
    · simp [put_other x hi a]
  obtain ⟨j, hj⟩ := exists_ne i
  exact h (earlier_of_coord_le hle he) hx ⟨j, put_other x hj a⟩

lemma inversion {n b : ℕ} {A : Finset (Point (n + 2) b)} (h : Stable A)
    {x y : Point (n + 2) b} (hx : x ∈ A) (hy : y ∉ A) (hlt : y < x) :
    ∃ i, y i < x i ∧
      ∀ j, j ≠ i → x j < y j ∧ key j (y j).val < key i (x i).val := by
  obtain ⟨i, hi, hw⟩ := hlt
  refine ⟨i, hi, fun j hj => ?_⟩
  have hj' : x j < y j := by
    by_contra! hh
    have hp : put x j (y j) ∈ A := put_le_mem h hx j hh
    have ht : Earlier y (put x j (y j)) := by
      refine ⟨i, by simpa [put_other x (Ne.symm hj)] using hi, ?_⟩
      intro l hl
      by_cases he : l = j
      · subst l
        simp at hl
      · simpa [put_other x he, put_other x (Ne.symm hj)] using
          hw l (by simpa [put_other x he] using hl)
    exact hy (h ht hp ⟨j, (put_same x j (y j)).symm⟩)
  exact ⟨hj', hw j hj'⟩

lemma put_idem {n b : ℕ} (x : Point n b) (i : Fin n) (a c : Fin (b + 1)) :
    put (put x i a) i c = put x i c := by
  apply point_ext
  intro j
  by_cases h : j = i
  · subst j
    simp
  · simp [put_other, h]

lemma put_mem_proj {n b : ℕ} {A : Finset (Point n b)} {x : Point n b} {i : Fin n}
    (h : put x i 0 ∈ A) : put x i 0 ∈ proj A i :=
  mem_image.mpr ⟨put x i 0, h, put_idem x i 0 0⟩

lemma put_lt_of_pos {n b : ℕ} (x : Point n b) (i : Fin n) (h : x i ≠ 0) :
    put x i 0 < x := by
  change Earlier (put x i 0) x
  refine ⟨i, by simpa only [put_same] using (Fin.pos_iff_ne_zero.mpr h), ?_⟩
  intro j hj
  by_cases hj' : j = i
  · subst j
    simp at hj
  · simp [put_other, hj'] at hj

lemma projection_mono {n b : ℕ} {A B : Finset (Point n b)} (h : A ⊆ B) (i : Fin n) :
    proj A i ⊆ proj B i := image_subset_image h

lemma proj_union {n b : ℕ} (A B : Finset (Point n b)) (i : Fin n) :
    proj (A ∪ B) i = proj A i ∪ proj B i := image_union _ _

lemma cost_mono {n b : ℕ} {A B : Finset (Point n b)} (h : A ⊆ B) : cost A ≤ cost B :=
  sum_le_sum fun i _ => card_le_card (projection_mono h i)

lemma cost_strict {n b : ℕ} {A B : Finset (Point n b)} (h : A ⊆ B)
    (i : Fin n) (hi : proj A i ⊂ proj B i) : cost A < cost B :=
  sum_lt_sum (fun j _ => card_le_card (projection_mono h j))
    ⟨i, mem_univ _, card_lt_card hi⟩

lemma cost_add_one {n b : ℕ} (A S : Finset (Point n b)) (i : Fin n)
    (hi : #(proj S i) ≤ 1) (hs : ∀ j, j ≠ i → proj S j ⊆ proj A j) :
    cost (A ∪ S) ≤ cost A + 1 := by
  unfold cost
  calc
    (∑ j, #(proj (A ∪ S) j)) ≤ ∑ j : Fin n, (#(proj A j) + if j = i then 1 else 0) := by
      apply sum_le_sum
      intro j _
      by_cases h : j = i
      · subst j
        simpa [proj_union] using (card_union_le (proj A i) (proj S i)).trans (Nat.add_le_add_left hi _)
      · simp [h, proj_union, union_eq_left.mpr (hs j h)]
    _ = _ := by simp [sum_add_distrib]

lemma proj_loss {n b : ℕ} {A T : Finset (Point n b)} {i : Fin n} {x : Point n b}
    (hx : x ∈ A) (h : ∀ z ∈ A, put z i 0 = put x i 0 → z ∈ T) :
    cost (A \ T) < cost A := by
  apply cost_strict sdiff_subset i
  refine Finset.ssubset_iff_subset_ne.mpr ⟨projection_mono sdiff_subset i, fun he => ?_⟩
  have hp : put x i 0 ∈ proj (A \ T) i := he ▸ mem_image.mpr ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hzx⟩ := mem_image.mp hp
  exact (mem_sdiff.mp hz).2 (h z (mem_sdiff.mp hz).1 hzx)

lemma coord_eq_of_put_eq {n b : ℕ} {x y : Point n b} {i j : Fin n}
    (h : put x i 0 = put y i 0) (hj : j ≠ i) : x j = y j := by
  simpa [put_other, hj] using congrArg (fun z : Point n b => z j) h

lemma fiber_le_of_max {n b : ℕ} {A : Finset (Point n b)} {x : Point n b}
    (hx : ∀ z ∈ A, z ≤ x) (i : Fin n) {z : Point n b} (hz : z ∈ A)
    (he : put z i 0 = put x i 0) : z i ≤ x i := by
  by_contra! h
  have hlt : Earlier x z := ⟨i, h, fun j hj => by
    by_cases hji : j = i
    · subst j
      exact False.elim (lt_asymm h hj)
    · exact False.elim (ne_of_lt hj (coord_eq_of_put_eq he hji))⟩
  exact (not_lt_of_ge (hx z hz)) hlt

lemma card_exchange {α : Type*} [DecidableEq α] {A S T : Finset α}
    (ht : T ⊆ A) (hs : Disjoint S A) (hc : #S = #T) :
    #((A \ T) ∪ S) = #A := by
  rw [card_union_of_disjoint (hs.symm.mono_left sdiff_subset), hc,
    card_sdiff_add_card_eq_card ht]

lemma exchange_improves {n b : ℕ} {A S T : Finset (Point n b)}
    (ht : T ⊆ A) (hs : Disjoint S A) (hc : #S = #T) (hp : S.Nonempty)
    (hlt : ∀ s ∈ S, ∀ t ∈ T, s < t) :
    (∑ z ∈ (A \ T) ∪ S, rank z) < ∑ z ∈ A, rank z := by
  apply sum_lt_of_exchange rank rank_strict (card_exchange ht hs hc)
  · obtain ⟨s, hS⟩ := hp
    intro he
    exact disjoint_left.mp hs hS (he ▸ mem_union_right _ hS)
  · intro s hS t hT
    have hs' : s ∈ S := (mem_union.mp (mem_sdiff.mp hS).1).resolve_left
      (fun h => (mem_sdiff.mp hS).2 (mem_sdiff.mp h).1)
    have ht' : t ∈ T := by
      by_contra hn
      exact (mem_sdiff.mp hT).2 (mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hT).1, hn⟩))
    exact hlt _ hs' _ ht'

def line {n b : ℕ} (x : Point n b) (i : Fin n) (t : Fin (b + 1)) :
    Finset (Point n b) := (Iic t).image fun r => put x i r

@[simp] lemma mem_line {n b : ℕ} {x y : Point n b} {i : Fin n} {t : Fin (b + 1)} :
    y ∈ line x i t ↔ ∃ r ≤ t, put x i r = y := by simp [line]

lemma card_line {n b : ℕ} (x : Point n b) (i : Fin n) (t : Fin (b + 1)) :
    #(line x i t) = t.val + 1 := by
  rw [line, card_image_of_injective]
  · exact Fin.card_Iic t
  · intro a c h
    simpa using congrArg (fun z : Point n b => z i) h

lemma proj_line_le {n b : ℕ} (x : Point n b) (i : Fin n) (t : Fin (b + 1)) :
    #(proj (line x i t) i) ≤ 1 := by
  calc
    #(proj (line x i t) i) ≤ #({put x i 0} : Finset _) := by
      apply card_le_card
      intro p hp
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
      obtain ⟨r, _, rfl⟩ := mem_line.mp hz
      simp [put_idem]
    _ = 1 := card_singleton _

-- A set whose slices are initial can still have inversions. A single point
-- exchange repairs one unless it would add a projection without removing one.
-- In that case move a whole line, trading one projection for another.
lemma stable_exchange {n b : ℕ} {A : Finset (Point (n + 2) b)}
    (h : Stable A) (hn : ¬ IsInitial A) :
    ∃ B : Finset (Point (n + 2) b), #B = #A ∧ cost B ≤ cost A ∧
      (∑ z ∈ B, rank z) < ∑ z ∈ A, rank z := by
  classical
  obtain ⟨y₀, x₀, hlt₀, hx₀, hy₀⟩ : ∃ y x, y < x ∧ x ∈ A ∧ y ∉ A := by
    unfold IsInitial at hn
    push Not at hn
    exact hn
  let x := A.max' ⟨x₀, hx₀⟩
  let y := Aᶜ.min' ⟨y₀, mem_compl.mpr hy₀⟩
  have hx : x ∈ A := max'_mem _ _
  have hy : y ∉ A := mem_compl.mp (min'_mem _ _)
  have hmax : ∀ z ∈ A, z ≤ x := fun z hz => le_max' _ _ hz
  have hmin {z : Point (n + 2) b} (hz : z < y) : z ∈ A := by
    by_contra hn'
    exact not_lt_of_ge (min'_le _ _ (mem_compl.mpr hn')) hz
  have hlt : y < x := (min'_le _ _ (mem_compl.mpr hy₀)).trans_lt (hlt₀.trans_le (hmax _ hx₀))
  obtain ⟨i, hi, hw⟩ := inversion h hx hy hlt
  have hypos (j) (hj : j ≠ i) : y j ≠ 0 := by
    exact ne_of_gt (bot_le.trans_lt (hw j hj).1)
  have singleton_candidate :
      cost ((A \ {x}) ∪ {y}) ≤ cost A →
      ∃ B : Finset (Point (n + 2) b), #B = #A ∧ cost B ≤ cost A ∧
        (∑ z ∈ B, rank z) < ∑ z ∈ A, rank z := by
    intro hc
    have ht : ({x} : Finset _) ⊆ A := singleton_subset_iff.mpr hx
    have hs : Disjoint ({y} : Finset _) A := disjoint_singleton_left.mpr hy
    have he : #({y} : Finset _) = #({x} : Finset _) := by simp
    exact ⟨_, card_exchange ht hs he, hc, exchange_improves ht hs he (singleton_nonempty _) (by simpa using hlt)⟩
  have hproj (j) (hj : y j ≠ 0) :
      proj ({y} : Finset _) j ⊆ proj (A \ {x}) j := by
    have he := put_lt_of_pos y j hj
    have hm : put y j 0 ∈ A \ {x} :=
      mem_sdiff.mpr ⟨hmin he, by simpa using (he.trans hlt).ne⟩
    simpa [proj] using (singleton_subset_iff.mpr (put_mem_proj hm) :
      ({put y j 0} : Finset _) ⊆ proj (A \ {x}) j)
  by_cases hyi : y i = 0
  · by_cases hxz : ∃ j, x j = 0
    · obtain ⟨j, hj⟩ := hxz
      apply singleton_candidate
      have hcost := cost_add_one (A \ {x}) {y} i (by simp [proj])
        (fun l hl => hproj l (hypos l hl))
      have hloss : cost (A \ {x}) < cost A := by
        apply proj_loss hx (i := j)
        intro z hz hz'
        have hcoord := fiber_le_of_max hmax j hz hz'
        have hsame : z = x := by
          apply point_ext
          intro l
          by_cases he : l = j
          · subst l
            rw [hj] at hcoord ⊢
            exact le_antisymm hcoord bot_le
          · exact coord_eq_of_put_eq hz' he
        simp [hsame]
      exact hcost.trans (Nat.succ_le_of_lt hloss)
    · obtain ⟨j, hj⟩ := exists_ne i
      let T := line x j (x j)
      let S := line y i (x j)
      have hsmall : x j < x i := by
        have hh := key_lt.mp (hw j hj).2
        have hh' := (hw j hj).1
        exact hh'.trans_le (hh.elim (fun h' => h'.le) (fun h' => h'.1.le))
      have ht : T ⊆ A := by
        intro t ht
        obtain ⟨q, hq, rfl⟩ := mem_line.mp ht
        exact put_le_mem h hx j hq
      have hs : Disjoint S A := by
        apply disjoint_left.mpr
        intro s hs' hsA
        obtain ⟨r, hr, rfl⟩ := mem_line.mp hs'
        have hh := put_le_mem h hsA i (a := 0) (by exact bot_le)
        apply hy
        have he : put y i 0 = y := by
          apply point_ext
          intro l
          by_cases hl : l = i
          · subst l; simp [hyi]
          · simp [put_other, hl]
        simpa only [put_idem, he] using hh
      have hc : #S = #T := by simp [S, T, card_line]
      have hp : S.Nonempty := ⟨put y i 0, mem_line.mpr ⟨0, bot_le, rfl⟩⟩
      have hcross : ∀ s ∈ S, ∀ t ∈ T, s < t := by
        intro s hs' t ht'
        obtain ⟨r, hr, rfl⟩ := mem_line.mp hs'
        obtain ⟨q, hq, rfl⟩ := mem_line.mp ht'
        change Earlier (put y i r) (put x j q)
        refine ⟨i, by simpa [put_other, Ne.symm hj] using hr.trans_lt hsmall, ?_⟩
        intro l hl
        by_cases hli : l = i
        · subst l
          exact False.elim (lt_asymm (hr.trans_lt hsmall) (by simpa [put_other, Ne.symm hj] using hl))
        · simpa [put_other, hli, Ne.symm hj] using (hw l hli).2
      have hloss : cost (A \ T) < cost A := by
        apply proj_loss hx (i := j)
        intro z hz hz'
        refine mem_line.mpr ⟨z j, fiber_le_of_max hmax j hz hz', ?_⟩
        apply point_ext
        intro l
        by_cases he : l = j
        · subst l
          simp
        · simp [put_other, he, coord_eq_of_put_eq hz' he]
      have hsub (l) (hl : l ≠ i) : proj S l ⊆ proj (A \ T) l := by
        intro p hp'
        obtain ⟨s, hs', rfl⟩ := mem_image.mp hp'
        obtain ⟨r, hr, rfl⟩ := mem_line.mp hs'
        apply put_mem_proj
        have hlt' : Earlier (put (put y i r) l 0) (put x l 0) := by
          refine ⟨i, by simpa [put_other, Ne.symm hl] using hr.trans_lt hsmall, ?_⟩
          intro a ha
          by_cases hai : a = i
          · subst a
            exact False.elim (lt_asymm (hr.trans_lt hsmall) (by simpa [put_other, Ne.symm hl] using ha))
          by_cases hal : a = l
          · subst a
            simp at ha
          · simpa [put_other, hai, hal, Ne.symm hl] using (hw a hai).2
        have hA : put (put y i r) l 0 ∈ A :=
          h hlt' (put_le_mem h hx l bot_le) ⟨l, by simp⟩
        refine mem_sdiff.mpr ⟨hA, fun hT => ?_⟩
        obtain ⟨q, _, hq⟩ := mem_line.mp hT
        have he := congrArg (fun p : Point (n + 2) b => p i) hq
        exact (hr.trans_lt hsmall).ne (by simpa [put_other, Ne.symm hl, Ne.symm hj] using he.symm)
      have hcost := cost_add_one (A \ T) S i (proj_line_le y i (x j)) hsub
      exact ⟨_, card_exchange ht hs hc, hcost.trans (Nat.succ_le_of_lt hloss),
        exchange_improves ht hs hc hp hcross⟩
  · apply singleton_candidate
    have he : cost ((A \ {x}) ∪ {y}) ≤ cost (A \ {x}) := by
      apply sum_le_sum
      intro j _
      have hj : y j ≠ 0 := by
        by_cases hj : j = i
        · simpa [hj] using hyi
        · exact hypos j hj
      rw [proj_union, union_eq_left.mpr (hproj j hj)]
    exact he.trans (cost_mono sdiff_subset)


lemma cost_empty (n b : ℕ) : cost (∅ : Finset (Point n b)) = 0 := by
  simp [cost, proj]

lemma cost_one {b : ℕ} {A : Finset (Point 1 b)} (h : A.Nonempty) : cost A = 1 := by
  obtain ⟨x, hx⟩ := h
  unfold cost
  rw [Fin.sum_univ_one]
  have he : proj A 0 = {put x 0 0} := by
    ext z
    simp only [proj, mem_image, mem_singleton]
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply point_ext
      intro i
      have : i = 0 := Subsingleton.elim _ _
      subst i
      simp
    · rintro rfl
      exact ⟨x, hx, rfl⟩
  simp [he]

-- Among sets with no larger cost, minimize the sum of the ranks. Compression
-- makes every slice initial, and the exchange argument makes the whole set initial.
lemma initial_optimal (n b : ℕ) (A : Finset (Point n b)) :
    cost (initial n b #A) ≤ cost A := by
  induction n with
  | zero => simp [cost]
  | succ n ih =>
    cases n with
    | zero =>
      by_cases he : A.Nonempty
      · have h' : (initial 1 b #A).Nonempty := card_pos.mp (by
          rw [card_initial (card_le_univ A)]; exact card_pos.mpr he)
        rw [cost_one he, cost_one h']
      · rw [not_nonempty_iff_eq_empty.mp he]
        simp [initial, cost_empty]
    | succ n =>
      let candidates := (univ : Finset (Finset (Point (n + 2) b))).filter
        fun B => #B = #A ∧ cost B ≤ cost A
      have hA : A ∈ candidates := by simp [candidates]
      obtain ⟨B, hB, hBmin⟩ := exists_min_image candidates (fun B => ∑ x ∈ B, rank x) ⟨A, hA⟩
      have hB' : #B = #A ∧ cost B ≤ cost A := by simpa [candidates] using hB
      have hstable : Stable B := by
        apply stable_of_slices
        intro i a
        by_contra hnot
        let C := assemble i fun t => initial (n + 1) b #(slice B i t)
        have hcard : #C = #B := by
          rw [← card_slices C i, ← card_slices B i]
          apply sum_congr rfl
          intro t _
          rw [slice_assemble, card_initial (card_le_univ _)]
        have hcost : cost C ≤ cost B := by
          rw [cost_slices C i, cost_slices B i]
          apply Nat.add_le_add
          · exact proj_initial_slices i _ (slice_le_proj B i)
          · apply sum_le_sum
            intro t _
            rw [slice_assemble]
            exact ih (slice B i t)
        have hC : C ∈ candidates := by
          simp [candidates, hcard, hB'.1, hcost.trans hB'.2]
        have hlt : (∑ x ∈ C, rank x) < ∑ x ∈ B, rank x := by
          rw [← sum_slices C i rank, ← sum_slices B i rank]
          apply sum_lt_sum
          · intro t _
            rw [slice_assemble]
            exact initial_sum_le _ (rank_strict.comp (insert_strict i t)) _
          · refine ⟨a, mem_univ _, ?_⟩
            rw [slice_assemble]
            apply initial_sum_lt _ (rank_strict.comp (insert_strict i a))
            intro he
            exact hnot (he ▸ initial_lower _ _ _)
        exact (not_lt_of_ge (hBmin C hC)) hlt
      have hinit : IsInitial B := by
        by_contra hnot
        obtain ⟨C, hcard, hcost, hlt⟩ := stable_exchange hstable hnot
        have hC : C ∈ candidates := by simp [candidates, hcard, hB'.1, hcost.trans hB'.2]
        exact (not_lt_of_ge (hBmin C hC)) hlt
      have he : initial (n + 2) b #A = B :=
        eq_of_initial (initial_lower _ _ _) hinit ((card_initial (card_le_univ A)).trans hB'.1.symm)
      rw [he]
      exact hB'.2

lemma subset_of_initial_card {α : Type*} [LinearOrder α] {A B : Finset α}
    (ha : IsInitial A) (hb : IsInitial B) (hc : #A ≤ #B) : A ⊆ B := by
  intro x hx
  by_contra hn
  have hba : B ⊆ A := by
    intro y hy
    apply ha _ hx
    rcases lt_trichotomy y x with h | rfl | h
    · exact h
    · exact False.elim (hn hy)
    · exact False.elim (hn (hb h hy))
  exact hn (eq_of_subset_of_card_le hba hc ▸ hx)

def pointEquiv (n b : ℕ) : (Fin n → Fin (b + 1)) ≃ Point n b where
  toFun := Point.mk
  invFun := Point.coord
  left_inv _ := rfl
  right_inv x := by cases x; rfl

lemma card_point (n b : ℕ) : Fintype.card (Point n b) = (b + 1) ^ n := by
  rw [← Fintype.card_congr (pointEquiv n b), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

def box {n b : ℕ} (c : Fin n → ℕ) : Finset (Point n b) :=
  univ.filter fun x => ∀ i, (x i).val < c i

@[simp] lemma mem_box {n b : ℕ} {c : Fin n → ℕ} {x : Point n b} :
    x ∈ box c ↔ ∀ i, (x i).val < c i := by simp [box]

def boundSet (b c : ℕ) : Finset (Fin (b + 1)) := univ.filter fun x => x.val < c

lemma card_boundSet (b c : ℕ) (h : c ≤ b + 1) : #(boundSet b c) = c := by
  have he : boundSet b c = (univ : Finset (Fin c)).map (Fin.castLEEmb h) := by
    ext x
    simp only [boundSet, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  simp [he]

lemma card_box {n b : ℕ} (c : Fin n → ℕ) (h : ∀ i, c i ≤ b + 1) :
    #(box (b := b) c) = ∏ i, c i := by
  have he : box (b := b) c =
      (Fintype.piFinset fun i => boundSet b (c i)).map (pointEquiv n b).toEmbedding := by
    ext x
    simp only [mem_box, mem_map, Fintype.mem_piFinset, boundSet, mem_filter, mem_univ, true_and]
    constructor
    · intro hx
      exact ⟨x.coord, hx, (pointEquiv n b).right_inv x⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  rw [he, card_map, Fintype.card_piFinset]
  simp_rw [card_boundSet b _ (h _)]

lemma proj_box {n b : ℕ} (c : Fin n → ℕ) (hc : ∀ i, 0 < c i) (i : Fin n) :
    proj (box (b := b) c) i = box (Function.update c i 1) := by
  ext x
  simp only [proj, mem_image, mem_box]
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    by_cases hj : j = i
    · subst j
      simp
    · simp [put_other, hj, hy j]
  · intro hx
    have hxi : x i = 0 := Fin.ext (by simpa using hx i)
    have he : put x i 0 = x := by
      apply point_ext
      intro j
      by_cases hj : j = i
      · subst j
        simp [hxi]
      · simp [put_other, hj]
    refine ⟨x, fun j => ?_, he⟩
    by_cases hj : j = i
    · subst j
      simpa [hxi] using hc i
    · simpa [hj] using hx j

def sides (n K j : ℕ) (i : Fin n) : ℕ := if i.val < j then K + 1 else K

lemma balanced_initial {n b K j : ℕ} : IsInitial (box (b := b) (sides n K j)) := by
  intro x y hxy hy
  by_contra hx
  obtain ⟨i, hi⟩ : ∃ i, sides n K j i ≤ (x i).val := by
    have h' := mt mem_box.mpr hx
    push Not at h'
    exact h'
  have hy' := mem_box.mp hy
  obtain ⟨l, hl, hl'⟩ := hxy
  have hki : key l (y l).val < key i (x i).val := by
    apply key_lt.mpr
    have hyl := hy' l
    by_cases hii : i.val < j <;> by_cases hll : l.val < j <;>
      simp only [sides, hii, hll, if_true, if_false] at hi hyl <;>
      change _ ∨ _ ∧ l.val < i.val <;> omega
  exact lt_asymm hki (hl' i ((hy' i).trans_le hi))

lemma sides_step {n K j : ℕ} (i : Fin n) (hi : i.val = j) :
    sides n K (j + 1) = Function.update (sides n K j) i (K + 1) := by
  funext l
  by_cases hl : l = i
  · subst l
    simp [sides, hi]
  · rw [Function.update_of_ne hl]
    have he : l.val ≠ j := fun h => hl (Fin.ext (h.trans hi.symm))
    have hlt : l.val < j + 1 ↔ l.val < j := by omega
    simp only [sides, hlt]

lemma card_lt_indices {n j : ℕ} (hj : j ≤ n) :
    #((univ : Finset (Fin n)).filter fun i => i.val < j) = j := by
  have he : (univ : Finset (Fin n)).filter (fun i => i.val < j) =
      (univ : Finset (Fin j)).map (Fin.castLEEmb hj) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro h
      exact ⟨⟨i.val, h⟩, Fin.ext rfl⟩
    · rintro ⟨a, rfl⟩
      exact a.isLt
  simp [he]

lemma sides_prod {n K j : ℕ} (hj : j ≤ n) :
    (∏ i, sides n K j i) = K ^ (n - j) * (K + 1) ^ j := by
  have hc : #((univ : Finset (Fin n)).filter fun i => ¬ i.val < j) = n - j := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => i.val < j)
    rw [card_lt_indices hj, card_univ, Fintype.card_fin] at h
    omega
  unfold sides
  rw [prod_ite]
  simp only [prod_const, card_lt_indices hj, hc, mul_comm]

lemma card_balanced {n b K j : ℕ} (hK : K ≤ b) (hj : j ≤ n) :
    #(box (b := b) (sides n K j)) = K ^ (n - j) * (K + 1) ^ j := by
  rw [card_box, sides_prod hj]
  intro i
  unfold sides
  split <;> omega


lemma proj_card_mul {n b : ℕ} (c : Fin (n + 1) → ℕ) (hc : ∀ i, 0 < c i)
    (hb : ∀ i, c i ≤ b + 1) (i : Fin (n + 1)) :
    c i * #(proj (box (b := b) c) i) = ∏ j, c j := by
  rw [proj_box c hc, card_box]
  · rw [Fin.prod_univ_succAbove c i, Fin.prod_univ_succAbove (Function.update c i 1) i]
    simp [Function.update_of_ne, Fin.succAbove_ne]
  · intro j
    by_cases h : j = i
    · subst j
      simp
    · simpa [h] using hb j

lemma sides_pos {n K j : ℕ} (hK : 0 < K) (i : Fin n) : 0 < sides n K j i := by
  unfold sides
  split <;> omega

lemma sides_le {n K j b : ℕ} (hK : K ≤ b) (i : Fin n) : sides n K j i ≤ b + 1 := by
  unfold sides
  split <;> omega

lemma cost_balanced {n b K j : ℕ} (hK : 0 < K) (hb : K ≤ b) (hj : j ≤ n) :
    cost (box (b := b) (sides (n + 1) K j)) = deriv (n + 1) K j := by
  let d := n + 1
  have hlow : d - j - 1 + 1 = d - j := by dsimp [d]; omega
  have hproj (i : Fin d) :
      #(proj (box (b := b) (sides d K j)) i) =
        if i.val < j then K ^ (d - j) * (K + 1) ^ (j - 1)
        else K ^ (d - j - 1) * (K + 1) ^ j := by
    have he := proj_card_mul (sides d K j) (sides_pos hK) (sides_le hb) i
    rw [sides_prod (show j ≤ d by dsimp [d]; omega)] at he
    by_cases hi : i.val < j
    · simp only [sides, hi, if_true] at he
      simp only [hi, if_true]
      apply Nat.eq_of_mul_eq_mul_left (show 0 < K + 1 by omega)
      rw [he, ← show j - 1 + 1 = j by omega, pow_succ]
      rw [show j - 1 + 1 - 1 = j - 1 by omega]
      ring
    · simp only [sides, hi, if_false] at he
      simp only [hi, if_false]
      apply Nat.eq_of_mul_eq_mul_left hK
      rw [he, ← hlow, pow_succ]
      rw [show d - j - 1 + 1 - 1 = d - j - 1 by omega]
      ring
  have hic := card_lt_indices (n := d) (j := j) (by dsimp [d]; omega)
  have hnc : #((univ : Finset (Fin d)).filter fun i => ¬ i.val < j) = d - j := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (fun i => i.val < j)
    rw [hic, card_univ, Fintype.card_fin] at h
    omega
  change (∑ i : Fin d, #(proj (box (b := b) (sides d K j)) i)) = deriv d K j
  simp_rw [hproj]
  rw [sum_ite]
  simp only [sum_const, Nat.nsmul_eq_mul, hic, hnc]
  unfold OMA.S_mo_232317.deriv
  split
  · rename_i h
    subst j
    simp
  · rename_i h
    have hj' : j - 1 + 1 = j := by omega
    have he : K * d + d - j = K * d + (d - j) := by dsimp [d] at *; omega
    rw [he]
    have hp : (K + 1) ^ j = (K + 1) ^ (j - 1) * (K + 1) := by
      conv_lhs => rw [← hj', pow_succ]
    have hq : K ^ (d - j) = K ^ (d - j - 1) * K := by
      conv_lhs => rw [← hlow, pow_succ]
    rw [hp, hq]
    have hd : d = (d - j) + j := by dsimp [d]; omega
    calc
      _ = (K * ((d - j) + j) + (d - j)) * K ^ (d - j - 1) * (K + 1) ^ (j - 1) := by ring
      _ = _ := by rw [← hd]

lemma slices_box_layer {n b : ℕ} {A B : Finset (Point (n + 1) b)}
    (i : Fin (n + 1)) (a : Fin (b + 1)) (hAB : B ⊆ A)
    (hB : ∀ x ∈ B, x i < a) (hA : ∀ x ∈ A, x i ≠ a → x ∈ B)
    (hproj : ∀ x ∈ A, put x i 0 ∈ B) :
    cost A = cost B + cost (slice A i a) := by
  have hp : proj A i = proj B i := by
    apply Subset.antisymm _ (projection_mono hAB _)
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact put_mem_proj (hproj x hx)
  rw [cost_slices A i, cost_slices B i, hp]
  have hzero : slice B i a = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh := hB _ (mem_slice.mp hx)
    simp at hh
  have hsame (t : Fin (b + 1)) (ht : t ≠ a) : slice A i t = slice B i t := by
    ext x
    simp only [mem_slice]
    exact ⟨fun hx => hA _ hx (by simpa using ht), fun hx => hAB hx⟩
  have he : (∑ t, cost (slice A i t)) =
      ∑ t : Fin (b + 1), (cost (slice B i t) + if t = a then cost (slice A i a) else 0) := by
    apply sum_congr rfl
    intro t _
    by_cases ht : t = a
    · subst t
      simp [hzero, cost_empty]
    · simp [ht, hsame t ht]
  rw [he, sum_add_distrib]
  simp [Nat.add_assoc]

lemma sigma_zero (n : ℕ) : σ n 0 = 0 := by
  cases n <;> simp [σ]

lemma capacity {n b m : ℕ} (hn : 0 < n) (hm : m ≤ b) :
    m ≤ Fintype.card (Point n b) := by
  rw [card_point]
  exact hm.trans ((Nat.le_succ b).trans
    (by simpa using (Nat.pow_le_pow_right (show 0 < b + 1 by omega) (show 1 ≤ n by omega))))

-- The initial segment consists of a balanced box and one initial slice from
-- the next face. Their costs are the derivative term and the recursive term.
lemma cost_initial_eq (n b m : ℕ) (hm : m ≤ b) :
    cost (initial n b m) = σ n m := by
  induction n generalizing m with
  | zero => simp [cost, σ]
  | succ n ih =>
    by_cases hz : m = 0
    · subst m
      simp [initial, cost_empty, sigma_zero]
    let d := n + 1
    let K := Nat.findGreatest (fun K => K ^ d ≤ m) m
    let j := Nat.findGreatest (fun j => K ^ (d - j) * (K + 1) ^ j ≤ m) n
    have hK1 : 0 < K := Nat.le_findGreatest (show 1 ≤ m by omega) (by simpa using (show 1 ≤ m by omega))
    have hKm : K ≤ m := Nat.findGreatest_le _
    have hKb := hKm.trans hm
    have hpow : K ^ d ≤ m := by
      apply Nat.findGreatest_spec (P := fun t => t ^ d ≤ m) (m := 1) (n := m) (by omega)
      simpa using (show 1 ≤ m by omega)
    have hnextK : m < (K + 1) ^ d := by
      by_contra! h
      have he : K + 1 ≤ (K + 1) ^ d := by
        simpa using (Nat.pow_le_pow_right (show 0 < K + 1 by omega) (show 1 ≤ d by dsimp [d]; omega))
      have hh : K + 1 ≤ K := Nat.le_findGreatest (he.trans h) h
      omega
    have hj : j ≤ n := Nat.findGreatest_le _
    have hfirst : K ^ (d - j) * (K + 1) ^ j ≤ m := by
      apply Nat.findGreatest_spec (P := fun t => K ^ (d - t) * (K + 1) ^ t ≤ m) (m := 0) (Nat.zero_le n)
      simpa using hpow
    have hnext : m < K ^ (d - (j + 1)) * (K + 1) ^ (j + 1) := by
      by_cases h : j = n
      · have he : d - (j + 1) = 0 := by dsimp [d]; omega
        have hh : j + 1 = d := by dsimp [d]; omega
        rw [he, hh, pow_zero, one_mul]
        exact hnextK
      · by_contra! hh
        have he : j + 1 ≤ j := Nat.le_findGreatest (show j + 1 ≤ n by omega) hh
        omega
    let i : Fin d := ⟨j, by dsimp [d]; omega⟩
    let a : Fin (b + 1) := ⟨K, by omega⟩
    let B := box (b := b) (sides d K j)
    let C := box (b := b) (sides d K (j + 1))
    let A := initial d b m
    have hBcard : #B = K ^ (d - j) * (K + 1) ^ j := card_balanced hKb (by dsimp [d]; omega)
    have hCcard : #C = K ^ (d - (j + 1)) * (K + 1) ^ (j + 1) :=
      card_balanced hKb (by dsimp [d]; omega)
    have hAcard : #A = m := card_initial (capacity (by dsimp [d]; omega) hm)
    have hBA : B ⊆ A := subset_of_initial_card balanced_initial (initial_lower _ _ _) (by omega)
    have hAC : A ⊆ C := subset_of_initial_card (initial_lower _ _ _) balanced_initial (by omega)
    have hBi : ∀ x ∈ B, x i < a := by
      intro x hx
      change (x i).val < K
      simpa [sides, i] using (mem_box.mp hx i)
    have hCstep : sides d K (j + 1) = Function.update (sides d K j) i (K + 1) :=
      sides_step i rfl
    have hCother {x : Point d b} (hx : x ∈ C) (l : Fin d) (hl : l ≠ i) :
        (x l).val < sides d K j l := by
      simpa [hCstep, hl] using (mem_box.mp hx l)
    have hCi {x : Point d b} (hx : x ∈ C) : (x i).val < K + 1 := by
      simpa [hCstep] using (mem_box.mp hx i)
    have hAB : ∀ x ∈ A, x i ≠ a → x ∈ B := by
      intro x hx hne
      apply mem_box.mpr
      intro l
      by_cases hl : l = i
      · subst l
        have hv := hCi (hAC hx)
        have he : (x i).val ≠ K := fun he => hne (Fin.ext he)
        change (x i).val < sides d K j i
        simpa [sides, i] using (show (x i).val < K by omega)
      · exact hCother (hAC hx) l hl
    have hproj : ∀ x ∈ A, put x i 0 ∈ B := by
      intro x hx
      apply mem_box.mpr
      intro l
      by_cases hl : l = i
      · subst l
        simpa only [put_same, Fin.val_zero] using (sides_pos (n := d) (j := j) hK1 i)
      · simpa [put_other, hl] using hCother (hAC hx) l hl
    have hs : #(slice A i a) = m - K ^ (d - j) * (K + 1) ^ j := by
      have he : (slice A i a).map (insertEmb i a) = A \ B := by
        rw [slice_map]
        ext x
        simp only [mem_filter, mem_sdiff]
        exact ⟨fun ⟨hx, he⟩ => ⟨hx, fun hb' => (hBi x hb').ne he⟩,
          fun ⟨hx, hy⟩ => ⟨hx, by by_contra h; exact hy (hAB x hx h)⟩⟩
      have hh := card_sdiff_add_card_eq_card hBA
      rw [← he, card_map, hBcard, hAcard] at hh
      omega
    have hsl : IsInitial (slice A i a) := by
      intro x y hxy hy
      exact mem_slice.mpr (initial_lower _ _ _ (insert_strict i a hxy) (mem_slice.mp hy))
    have hse : slice A i a = initial n b (m - K ^ (d - j) * (K + 1) ^ j) := by
      apply eq_of_initial hsl (initial_lower _ _ _)
      rw [card_initial (by rw [← hs]; exact card_le_univ _), hs]
    change cost A = σ (n + 1) m
    rw [slices_box_layer i a hBA hBi hAB hproj, hse, ih _ (by omega), cost_balanced hK1 hKb hj]
    conv_rhs => rw [σ]
    simp only [if_neg hz]
    rfl


lemma sigma_one {m : ℕ} (hm : m ≠ 0) : σ 1 m = 1 := by
  simp [σ, hm, OMA.S_mo_232317.deriv]

def extend {k b : ℕ} (m : Fin k → ℕ) (a : Fin (b + 1)) : ℕ :=
  if ha : a.val < k then m ⟨a.val, ha⟩ else 0

lemma sum_extend {k b : ℕ} (hk : k ≤ b + 1) (m : Fin k → ℕ)
    (f : ℕ → ℕ) (hf : f 0 = 0) :
    (∑ a : Fin (b + 1), f (extend m a)) = ∑ i : Fin k, f (m i) := by
  let e := Fin.castLEEmb hk
  have he : (∑ a ∈ (univ : Finset (Fin k)).map e, f (extend m a)) =
      ∑ a : Fin (b + 1), f (extend m a) := by
    apply sum_subset (subset_univ _)
    intro a _ ha
    have hna : ¬ a.val < k := by
      intro h
      exact ha (mem_map.mpr ⟨⟨a.val, h⟩, mem_univ _, Fin.ext rfl⟩)
    simp [extend, hna, hf]
  rw [← he, sum_map]
  apply sum_congr rfl
  intro i _
  simp [extend, e]

lemma sigma_sum_le {k n : ℕ} (m : Fin k → ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hm : ∀ i, 1 ≤ m i) :
    σ n (∑ i, m i) ≤ (∑ i, σ (n - 1) (m i)) + univ.sup m := by
  obtain ⟨i₀⟩ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      have hi : m i₀ ≤ ∑ i, m i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i₀)
      have hp : (∑ i, m i) ≠ 0 := by have := hm i₀; omega
      rw [sigma_one hp]
      have hsup : m i₀ ≤ univ.sup m := le_sup (mem_univ i₀)
      have := hm i₀
      omega
    | succ n =>
      -- Stack initial segments of sizes given by the input. Their union in the
      -- deleted coordinate is bounded by the largest segment.
      let t := ∑ i, m i
      let b := t + k
      let i : Fin (n + 2) := 0
      let S (a : Fin (b + 1)) := initial (n + 1) b (extend m a)
      let A := assemble i S
      have hkb : k ≤ b + 1 := by dsimp [b]; omega
      have htb : t ≤ b := by dsimp [b]; omega
      have hsup (a : Fin (b + 1)) : extend m a ≤ univ.sup m := by
        unfold extend
        split
        · exact le_sup (mem_univ _)
        · exact Nat.zero_le _
      have hb (a : Fin (b + 1)) : extend m a ≤ b := by
        unfold extend
        split
        · exact (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)).trans htb
        · exact Nat.zero_le _
      have hcard : #A = t := by
        rw [← card_slices A i]
        simp only [A, slice_assemble, S]
        simp_rw [card_initial (capacity (n := n + 1) (by omega) (hb _))]
        exact sum_extend hkb m id rfl
      have hop := initial_optimal (n + 2) b A
      rw [hcard, cost_initial_eq _ _ _ htb, cost_slices A i] at hop
      have hp : #(proj A i) ≤ univ.sup m := proj_initial_slices i _ hsup
      have hc : (∑ a : Fin (b + 1), cost (slice A i a)) = ∑ j, σ (n + 1) (m j) := by
        simp only [A, slice_assemble, S]
        simp_rw [cost_initial_eq _ _ _ (hb _)]
        exact sum_extend hkb m (σ (n + 1)) (sigma_zero _)
      rw [hc] at hop
      change σ (n + 2) t ≤ (∑ j, σ (n + 1) (m j)) + univ.sup m
      rw [Nat.add_comm (∑ j : Fin k, σ (n + 1) (m j)) (univ.sup m)]
      exact hop.trans (Nat.add_le_add_right hp _)

end Proof_S_mo_232317

theorem OMA.solution : type_of% @OMA.S_mo_232317.main := by
  intro k n m hk hn hm
  exact Proof_S_mo_232317.sigma_sum_le m hk hn hm

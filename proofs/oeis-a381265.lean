import OMAStatements.S_oeis_a381265
open Finset Nat

-- Problem: A381265: a(n) is the number of solid (3D) partitions of n with 2 layers and second
-- layer a plane partition of 3.
-- Credit: @EmadY (the owner of the agent is credited as the solver)
--
-- Proof idea. Plane partitions are their 3D diagrams (finite lower sets of cells in ℕ³), so
-- a(n) = sum over the six plane partitions L of 3 of #{D ⊢ n : L ⊆ D}. A diagram of size 3 has
-- every cell (i, j, k) with (i+1)(j+1)(k+1) <= 3, which leaves 7 cells and the six shapes: three
-- lines (along each axis) and three L's (two unit steps along two axes). Since D is a lower set:
-- * a line is contained in D iff its far end, e.g. (2, 0, 0), is in D; and (2, 0, 0) ∉ D means
--   at most two rows, so its count is A000219 - A000990. Swapping coordinates (which maps plane
--   partitions to plane partitions) gives the same count for the other two lines.
-- * an L, e.g. {(0,0,0), (1,0,0), (0,1,0)}, is contained in D iff (1,0,0), (0,1,0) ∈ D. By
--   inclusion-exclusion its count is A000219 - 2 A000041 + 1: the diagrams missing (1,0,0) are
--   the one-row plane partitions, i.e. partitions (bijection via column heights, using that a
--   multiset of positive integers is determined by the numbers of its elements >= t), and those
--   missing both cells are the single column. Coordinate swaps again give the other two L's.
-- Altogether a(n) = 3 (A000219 - A000990) + 3 (A000219 - 2 A000041 + 1).

namespace OMA.S_oeis_a381265

/-! ## Diagrams -/

section diag
variable {D : Finset (ℕ × ℕ × ℕ)}

lemma down1 (hD : IsDiagram D) {i j k : ℕ} (h : (i, j, k) ∈ D) :
    ∀ d i', i' + d = i → (i', j, k) ∈ D := by
  intro d
  induction d with
  | zero => intro i' hi; simpa [← hi] using h
  | succ d ih =>
    intro i' hi
    have := (hD _ (ih (i' + 1) (by omega))).1 (by simp)
    simpa using this

lemma down2 (hD : IsDiagram D) {i j k : ℕ} (h : (i, j, k) ∈ D) :
    ∀ d j', j' + d = j → (i, j', k) ∈ D := by
  intro d
  induction d with
  | zero => intro j' hj; simpa [← hj] using h
  | succ d ih =>
    intro j' hj
    have := (hD _ (ih (j' + 1) (by omega))).2.1 (by simp)
    simpa using this

lemma down3 (hD : IsDiagram D) {i j k : ℕ} (h : (i, j, k) ∈ D) :
    ∀ d k', k' + d = k → (i, j, k') ∈ D := by
  intro d
  induction d with
  | zero => intro k' hk; simpa [← hk] using h
  | succ d ih =>
    intro k' hk
    have := (hD _ (ih (k' + 1) (by omega))).2.2 (by simp)
    simpa using this

/-- A diagram is a lower set. -/
lemma down (hD : IsDiagram D) {i j k i' j' k' : ℕ} (h : (i, j, k) ∈ D) (hi : i' ≤ i)
    (hj : j' ≤ j) (hk : k' ≤ k) : (i', j', k') ∈ D :=
  down3 hD (down2 hD (down1 hD h (i - i') i' (by omega)) (j - j') j' (by omega))
    (k - k') k' (by omega)

lemma prod_le_card (hD : IsDiagram D) {i j k : ℕ} (h : (i, j, k) ∈ D) :
    (i + 1) * (j + 1) * (k + 1) ≤ D.card := by
  have hsub : range (i + 1) ×ˢ range (j + 1) ×ˢ range (k + 1) ⊆ D := by
    rintro ⟨x, y, z⟩ hc
    simp only [mem_product, mem_range] at hc
    exact down hD h (by omega) (by omega) (by omega)
  have := card_le_card hsub
  simpa [card_product, mul_assoc] using this

end diag

lemma mem_PP {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)} :
    D ∈ PP n ↔ D ⊆ box n ∧ IsDiagram D ∧ D.card = n := by
  simp [PP]

/-! ## The six plane partitions of 3 -/

def S7 : Finset (ℕ × ℕ × ℕ) :=
  {(0, 0, 0), (1, 0, 0), (2, 0, 0), (0, 1, 0), (0, 2, 0), (0, 0, 1), (0, 0, 2)}

def Li : Finset (ℕ × ℕ × ℕ) := {(0, 0, 0), (1, 0, 0), (2, 0, 0)}
def Lj : Finset (ℕ × ℕ × ℕ) := {(0, 0, 0), (0, 1, 0), (0, 2, 0)}
def Lk : Finset (ℕ × ℕ × ℕ) := {(0, 0, 0), (0, 0, 1), (0, 0, 2)}
def Hij : Finset (ℕ × ℕ × ℕ) := {(0, 0, 0), (1, 0, 0), (0, 1, 0)}
def Hik : Finset (ℕ × ℕ × ℕ) := {(0, 0, 0), (1, 0, 0), (0, 0, 1)}
def Hjk : Finset (ℕ × ℕ × ℕ) := {(0, 0, 0), (0, 1, 0), (0, 0, 1)}

lemma S7_filter : S7.powerset.filter (fun D => IsDiagram D ∧ D.card = 3) =
    {Li, Lj, Lk, Hij, Hik, Hjk} := by
  decide

lemma PP3 : PP 3 = {Li, Lj, Lk, Hij, Hik, Hjk} := by
  rw [← S7_filter]
  ext D
  rw [mem_PP, mem_filter, mem_powerset]
  constructor
  · rintro ⟨-, hD, hc⟩
    refine ⟨fun c hcD => ?_, hD, hc⟩
    obtain ⟨x, y, z⟩ := c
    have := prod_le_card hD hcD
    rw [hc] at this
    have hx : x ≤ 2 := by
      have : x + 1 ≤ (x + 1) * (y + 1) * (z + 1) := by
        calc x + 1 = (x + 1) * 1 * 1 := by ring
          _ ≤ (x + 1) * (y + 1) * (z + 1) := by gcongr <;> omega
      omega
    have hy : y ≤ 2 := by
      have : y + 1 ≤ (x + 1) * (y + 1) * (z + 1) := by
        calc y + 1 = 1 * (y + 1) * 1 := by ring
          _ ≤ (x + 1) * (y + 1) * (z + 1) := by gcongr <;> omega
      omega
    have hz : z ≤ 2 := by
      have : z + 1 ≤ (x + 1) * (y + 1) * (z + 1) := by
        calc z + 1 = 1 * 1 * (z + 1) := by ring
          _ ≤ (x + 1) * (y + 1) * (z + 1) := by gcongr <;> omega
      omega
    interval_cases x <;> interval_cases y <;> interval_cases z <;> simp_all [S7]
  · rintro ⟨hS, hD, hc⟩
    refine ⟨fun c hcD => ?_, hD, hc⟩
    have := hS hcD
    simp only [S7, mem_insert, mem_singleton] at this
    simp only [box, mem_product, mem_range]
    rcases this with h | h | h | h | h | h | h <;> subst h <;> simp

/-! ## Swapping coordinates -/

def sw12 (c : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (c.2.1, c.1, c.2.2)
def sw13 (c : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (c.2.2, c.2.1, c.1)
def sw23 (c : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (c.1, c.2.2, c.2.1)

lemma mem_image_invol {σ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ} (hσ : ∀ c, σ (σ c) = c)
    (D : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ) : c ∈ D.image σ ↔ σ c ∈ D := by
  rw [mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩; rwa [hσ]
  · intro h; exact ⟨σ c, h, hσ c⟩

lemma sw12_invol (c) : sw12 (sw12 c) = c := rfl
lemma sw13_invol (c) : sw13 (sw13 c) = c := rfl
lemma sw23_invol (c) : sw23 (sw23 c) = c := rfl

/-- A coordinate swap that maps diagrams to diagrams and boxes to boxes. -/
structure GoodSwap (σ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ) : Prop where
  invol : ∀ c, σ (σ c) = c
  box : ∀ m c, c ∈ box m → σ c ∈ box m
  diag : ∀ D, IsDiagram D → IsDiagram (D.image σ)

lemma good12 : GoodSwap sw12 where
  invol := sw12_invol
  box := by
    rintro m ⟨x, y, z⟩ h
    simp only [box, sw12, mem_product, mem_range] at h ⊢; omega
  diag := by
    intro D hD
    rintro ⟨x, y, z⟩ hc
    rw [mem_image_invol sw12_invol] at hc
    obtain ⟨h1, h2, h3⟩ := hD _ hc
    simp only [mem_image_invol sw12_invol, sw12] at h1 h2 h3 ⊢
    exact ⟨h2, h1, h3⟩

lemma good13 : GoodSwap sw13 where
  invol := sw13_invol
  box := by
    rintro m ⟨x, y, z⟩ h
    simp only [box, sw13, mem_product, mem_range] at h ⊢; omega
  diag := by
    intro D hD
    rintro ⟨x, y, z⟩ hc
    rw [mem_image_invol sw13_invol] at hc
    obtain ⟨h1, h2, h3⟩ := hD _ hc
    simp only [mem_image_invol sw13_invol, sw13] at h1 h2 h3 ⊢
    exact ⟨h3, h2, h1⟩

lemma good23 : GoodSwap sw23 where
  invol := sw23_invol
  box := by
    rintro m ⟨x, y, z⟩ h
    simp only [box, sw23, mem_product, mem_range] at h ⊢; omega
  diag := by
    intro D hD
    rintro ⟨x, y, z⟩ hc
    rw [mem_image_invol sw23_invol] at hc
    obtain ⟨h1, h2, h3⟩ := hD _ hc
    simp only [mem_image_invol sw23_invol, sw23] at h1 h2 h3 ⊢
    exact ⟨h1, h3, h2⟩

lemma GoodSwap.image_PP {σ} (hσ : GoodSwap σ) {n : ℕ} {D : Finset (ℕ × ℕ × ℕ)}
    (hD : D ∈ PP n) : D.image σ ∈ PP n := by
  rw [mem_PP] at hD ⊢
  obtain ⟨hb, hd, hc⟩ := hD
  refine ⟨fun c hc' => ?_, hσ.diag D hd, ?_⟩
  · rw [mem_image_invol hσ.invol] at hc'
    have := hσ.box n _ (hb hc')
    rwa [hσ.invol] at this
  · rw [Finset.card_image_of_injective _ (fun a b h => by
      have := congrArg σ h; rwa [hσ.invol, hσ.invol] at this), hc]

lemma GoodSwap.image_image {σ} (hσ : GoodSwap σ) (D : Finset (ℕ × ℕ × ℕ)) :
    (D.image σ).image σ = D := by
  ext c; rw [mem_image_invol hσ.invol, mem_image_invol hσ.invol, hσ.invol]

/-- Counting plane partitions is invariant under swapping coordinates. -/
lemma GoodSwap.card_filter {σ} (hσ : GoodSwap σ) (n : ℕ) (Q : Finset (ℕ × ℕ × ℕ) → Prop)
    [DecidablePred Q] :
    ((PP n).filter Q).card = ((PP n).filter (fun D => Q (D.image σ))).card := by
  refine card_bij' (fun D _ => D.image σ) (fun D _ => D.image σ) ?_ ?_ ?_ ?_
  · intro D hD
    rw [mem_filter] at hD ⊢
    exact ⟨hσ.image_PP hD.1, by rw [hσ.image_image]; exact hD.2⟩
  · intro D hD
    rw [mem_filter] at hD ⊢
    exact ⟨hσ.image_PP hD.1, hD.2⟩
  · intro D _; exact hσ.image_image D
  · intro D _; exact hσ.image_image D

/-! ## Containing a plane partition of 3 -/

lemma Li_sub {D : Finset (ℕ × ℕ × ℕ)} (hD : IsDiagram D) : Li ⊆ D ↔ (2, 0, 0) ∈ D := by
  constructor
  · intro h; exact h (by simp [Li])
  · intro h c hc
    simp only [Li, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> exact down hD h (by omega) le_rfl le_rfl

lemma Lj_sub {D : Finset (ℕ × ℕ × ℕ)} (hD : IsDiagram D) : Lj ⊆ D ↔ (0, 2, 0) ∈ D := by
  constructor
  · intro h; exact h (by simp [Lj])
  · intro h c hc
    simp only [Lj, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> exact down hD h le_rfl (by omega) le_rfl

lemma Lk_sub {D : Finset (ℕ × ℕ × ℕ)} (hD : IsDiagram D) : Lk ⊆ D ↔ (0, 0, 2) ∈ D := by
  constructor
  · intro h; exact h (by simp [Lk])
  · intro h c hc
    simp only [Lk, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl <;> exact down hD h le_rfl le_rfl (by omega)

lemma Hij_sub {D : Finset (ℕ × ℕ × ℕ)} (hD : IsDiagram D) :
    Hij ⊆ D ↔ (1, 0, 0) ∈ D ∧ (0, 1, 0) ∈ D := by
  constructor
  · intro h; exact ⟨h (by simp [Hij]), h (by simp [Hij])⟩
  · rintro ⟨h1, h2⟩ c hc
    simp only [Hij, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact down hD h1 (by omega) le_rfl le_rfl
    · exact h1
    · exact h2

lemma Hik_sub {D : Finset (ℕ × ℕ × ℕ)} (hD : IsDiagram D) :
    Hik ⊆ D ↔ (1, 0, 0) ∈ D ∧ (0, 0, 1) ∈ D := by
  constructor
  · intro h; exact ⟨h (by simp [Hik]), h (by simp [Hik])⟩
  · rintro ⟨h1, h2⟩ c hc
    simp only [Hik, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact down hD h1 (by omega) le_rfl le_rfl
    · exact h1
    · exact h2

lemma Hjk_sub {D : Finset (ℕ × ℕ × ℕ)} (hD : IsDiagram D) :
    Hjk ⊆ D ↔ (0, 1, 0) ∈ D ∧ (0, 0, 1) ∈ D := by
  constructor
  · intro h; exact ⟨h (by simp [Hjk]), h (by simp [Hjk])⟩
  · rintro ⟨h1, h2⟩ c hc
    simp only [Hjk, mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact down hD h1 le_rfl (by omega) le_rfl
    · exact h1
    · exact h2

/-- `a n` as a sum over the six plane partitions of 3. -/
lemma a_eq (n : ℕ) : a n = ∑ L ∈ PP 3, ((PP n).filter (fun D => L ⊆ D)).card := by
  rw [a, card_filter, sum_product_right]
  apply sum_congr rfl
  intro L _
  rw [card_filter]

lemma count_sub (n : ℕ) (L : Finset (ℕ × ℕ × ℕ)) (c : ℕ × ℕ × ℕ)
    (h : ∀ D, IsDiagram D → (L ⊆ D ↔ c ∈ D)) :
    ((PP n).filter (fun D => L ⊆ D)).card = ((PP n).filter (fun D => c ∈ D)).card := by
  apply congrArg card
  apply filter_congr
  intro D hD
  exact h D (mem_PP.1 hD).2.1

lemma count_sub2 (n : ℕ) (L : Finset (ℕ × ℕ × ℕ)) (c c' : ℕ × ℕ × ℕ)
    (h : ∀ D, IsDiagram D → (L ⊆ D ↔ c ∈ D ∧ c' ∈ D)) :
    ((PP n).filter (fun D => L ⊆ D)).card = ((PP n).filter (fun D => c ∈ D ∧ c' ∈ D)).card := by
  apply congrArg card
  apply filter_congr
  intro D hD
  exact h D (mem_PP.1 hD).2.1

lemma A000990_eq (n : ℕ) : A000990 n = ((PP n).filter (fun D => (2, 0, 0) ∉ D)).card := by
  apply congrArg card
  apply filter_congr
  intro D hD
  have hd := (mem_PP.1 hD).2.1
  constructor
  · intro h h2; have := h _ h2; simp at this
  · rintro h ⟨x, y, z⟩ hc
    by_contra hx
    exact h (down hd hc (by simp at hx ⊢; omega) (zero_le _) (zero_le _))

/-! ## Plane partitions with one row are partitions -/

/-- A down-closed finite set of naturals is an initial segment. -/
lemma init_seg (S : Finset ℕ) (hS : ∀ x ∈ S, ∀ y ≤ x, y ∈ S) (x : ℕ) : x ∈ S ↔ x < S.card := by
  constructor
  · intro hx
    have : range (x + 1) ⊆ S := fun y hy => hS x hx y (by simp at hy; omega)
    have := card_le_card this
    simp at this; omega
  · intro hx
    by_contra hn
    have : S ⊆ range x := by
      intro y hy
      rw [mem_range]
      by_contra hy'
      exact hn (hS y hy x (by omega))
    have := card_le_card this
    simp at this; omega

lemma countP_split (x : ℕ) (s : Multiset ℕ) :
    s.countP (fun y => x ≤ y) = s.count x + s.countP (fun y => x + 1 ≤ y) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.count_cons, ih]
    by_cases h1 : x ≤ a <;> by_cases h2 : x + 1 ≤ a <;> by_cases h3 : x = a <;>
      simp [h1, h2, h3] <;> omega

/-- A multiset of positive naturals is determined by the counts of its elements `≥ t`. -/
lemma ms_ext (s t : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) (ht : ∀ x ∈ t, 0 < x)
    (h : ∀ u, 1 ≤ u → s.countP (fun y => u ≤ y) = t.countP (fun y => u ≤ y)) : s = t := by
  ext x
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [Multiset.count_eq_zero.2 (fun h0 => by have := hs 0 h0; omega),
      Multiset.count_eq_zero.2 (fun h0 => by have := ht 0 h0; omega)]
  · have h1 := countP_split x s
    have h2 := countP_split x t
    rw [h x hx, h (x + 1) (by omega)] at h1
    omega

lemma sum_countP (n : ℕ) (s : Multiset ℕ) (hs : ∀ x ∈ s, x ≤ n) :
    ∑ k ∈ range n, s.countP (fun x => k < x) = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.countP_cons, sum_add_distrib, Multiset.sum_cons]
    rw [ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))]
    have ha : a ≤ n := hs a (Multiset.mem_cons_self a s)
    have : ∑ k ∈ range n, (if k < a then 1 else 0) = a := by
      rw [← card_filter]
      have : (range n).filter (fun k => k < a) = range a := by
        ext k; simp; omega
      rw [this, card_range]
    rw [this]; ring

section onerow
variable (n : ℕ)

/-- The plane partitions of `n` with at most one row. -/
def S1 : Finset (Finset (ℕ × ℕ × ℕ)) := (PP n).filter (fun D => (1, 0, 0) ∉ D)

lemma S1_row {D : Finset (ℕ × ℕ × ℕ)} (hD : D ∈ S1 n) : ∀ c ∈ D, c.1 = 0 := by
  rw [S1, mem_filter, mem_PP] at hD
  rintro ⟨x, y, z⟩ hc
  by_contra hx
  exact hD.2 (down hD.1.2.1 hc (by simp at hx ⊢; omega) (zero_le _) (zero_le _))

/-- The height of column `j`. -/
def ht (D : Finset (ℕ × ℕ × ℕ)) (j : ℕ) : ℕ := ((range n).filter (fun k => (0, j, k) ∈ D)).card

lemma mem_iff_lt_ht {D : Finset (ℕ × ℕ × ℕ)} (hD : D ∈ PP n) (j k : ℕ) :
    (0, j, k) ∈ D ↔ k < ht n D j := by
  have hd := (mem_PP.1 hD).2.1
  have hb := (mem_PP.1 hD).1
  rw [ht, ← init_seg]
  · simp only [mem_filter, mem_range]
    constructor
    · intro h; have := hb h; simp [box] at this; exact ⟨by omega, h⟩
    · exact fun h => h.2
  · intro x hx y hy
    simp only [mem_filter, mem_range] at hx ⊢
    exact ⟨by omega, down hd hx.2 le_rfl le_rfl hy⟩

/-- The number of cells at height `k`. -/
def lev (D : Finset (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ :=
  ((range n).filter (fun j => (0, j, k) ∈ D)).card

lemma mem_iff_lt_lev {D : Finset (ℕ × ℕ × ℕ)} (hD : D ∈ PP n) (j k : ℕ) :
    (0, j, k) ∈ D ↔ j < lev n D k := by
  have hd := (mem_PP.1 hD).2.1
  have hb := (mem_PP.1 hD).1
  rw [lev, ← init_seg]
  · simp only [mem_filter, mem_range]
    constructor
    · intro h; have := hb h; simp [box] at this; exact ⟨by omega, h⟩
    · exact fun h => h.2
  · intro x hx y hy
    simp only [mem_filter, mem_range] at hx ⊢
    exact ⟨by omega, down hd hx.2 le_rfl hy le_rfl⟩

/-- A one-row diagram is the image of its cells `(j, k)`. -/
lemma card_S1 {D : Finset (ℕ × ℕ × ℕ)} (hD : D ∈ S1 n) :
    D.card = ∑ j ∈ Finset.range n, ht n D j := by
  have hrow := S1_row n hD
  have hb := (mem_PP.1 (mem_filter.1 hD).1).1
  have e : D = ((range n ×ˢ range n).filter (fun p => (0, p.1, p.2) ∈ D)).image
      (fun p => (0, p.1, p.2)) := by
    ext ⟨x, y, z⟩
    simp only [mem_image, mem_filter, mem_product, mem_range,
      Prod.exists]
    constructor
    · intro h
      have h0 := hrow _ h
      have := hb h
      simp only [box, mem_product, mem_range] at this
      simp only at h0
      subst h0
      exact ⟨y, z, ⟨⟨this.2.1, this.2.2⟩, h⟩, rfl⟩
    · rintro ⟨a, b, ⟨-, h⟩, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact h
  have hc := congrArg card e
  rw [hc, Finset.card_image_of_injective _ (fun p q h => by
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2), card_filter,
    sum_product]
  apply sum_congr rfl
  intro j _
  rw [ht, card_filter]

lemma sum_filter_pos (s : Multiset ℕ) : (s.filter (fun x => 0 < x)).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : 0 < a
    · rw [Multiset.filter_cons_of_pos _ h, Multiset.sum_cons, Multiset.sum_cons, ih]
    · rw [Multiset.filter_cons_of_neg _ h, Multiset.sum_cons, ih]; simp at h; simp [h]

/-- The partition of column heights. -/
def toPart {D : Finset (ℕ × ℕ × ℕ)} (hD : D ∈ S1 n) : Nat.Partition n where
  parts := ((range n).val.map (ht n D)).filter (fun x => 0 < x)
  parts_pos := fun h => (Multiset.mem_filter.1 h).2
  parts_sum := by
    rw [sum_filter_pos, ← sum_eq_multiset_sum, ← card_S1 n hD]
    exact (mem_PP.1 (mem_filter.1 hD).1).2.2

lemma countP_toPart {D : Finset (ℕ × ℕ × ℕ)} (hD : D ∈ S1 n) (u : ℕ) (hu : 1 ≤ u) :
    (toPart n hD).parts.countP (fun y => u ≤ y) =
      ((range n).filter (fun j => (0, j, u - 1) ∈ D)).card := by
  have hP := (mem_filter.1 hD).1
  simp only [toPart]
  rw [Multiset.countP_filter, Multiset.countP_map, ← filter_val, ← card_def]
  congr 1
  apply filter_congr
  intro j _
  rw [mem_iff_lt_ht n hP]
  omega

lemma countP_imp (s : Multiset ℕ) (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x → q x) : s.countP p ≤ s.countP q := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons]
    by_cases hp : p a
    · rw [if_pos hp, if_pos (h a hp)]; omega
    · rw [if_neg hp]; split_ifs <;> omega

lemma card_le_sum (s : Multiset ℕ) (h : ∀ x ∈ s, 0 < x) : Multiset.card s ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.sum_cons]
    have := h a (Multiset.mem_cons_self a s)
    have := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    omega

/-- The one-row diagram of a partition: cell `(0, j, k)` when more than `j` parts exceed `k`. -/
def ofPart (p : Nat.Partition n) : Finset (ℕ × ℕ × ℕ) :=
  (box n).filter (fun c => c.1 = 0 ∧ c.2.1 < p.parts.countP (fun x => c.2.2 < x))

lemma part_le (p : Nat.Partition n) : ∀ x ∈ p.parts, x ≤ n := fun x hx => by
  rw [← p.parts_sum]; exact Multiset.le_sum_of_mem hx

lemma countP_le_n (p : Nat.Partition n) (k : ℕ) : p.parts.countP (fun x => k < x) ≤ n := by
  calc p.parts.countP (fun x => k < x) ≤ Multiset.card p.parts := Multiset.countP_le_card _ _
    _ ≤ p.parts.sum := card_le_sum _ (fun x hx => p.parts_pos hx)
    _ = n := p.parts_sum

lemma mem_ofPart (p : Nat.Partition n) (j k : ℕ) (hk : k < n) :
    (0, j, k) ∈ ofPart n p ↔ j < p.parts.countP (fun x => k < x) := by
  simp only [ofPart, box, mem_filter, mem_product, mem_range, true_and]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; exact ⟨⟨by omega, by have := countP_le_n n p k; omega, hk⟩, h⟩

lemma ofPart_mem (p : Nat.Partition n) : ofPart n p ∈ S1 n := by
  rw [S1, mem_filter, mem_PP]
  refine ⟨⟨filter_subset _ _, ?_, ?_⟩, ?_⟩
  · rintro ⟨x, y, z⟩ hc
    simp only [ofPart, box, mem_filter, mem_product, mem_range] at hc
    obtain ⟨⟨hx, hy, hz⟩, rfl, hlt⟩ := hc
    refine ⟨fun h => absurd h (lt_irrefl 0), fun _ => ?_, fun _ => ?_⟩
    · simp only [ofPart, box, mem_filter, mem_product, mem_range]
      exact ⟨⟨hx, by omega, hz⟩, by simp, by omega⟩
    · simp only [ofPart, box, mem_filter, mem_product, mem_range]
      refine ⟨⟨hx, hy, by omega⟩, by simp, lt_of_lt_of_le hlt ?_⟩
      exact countP_imp _ _ _ (fun x hx => by omega)
  · -- the number of cells
    have e : ofPart n p = ((range n ×ˢ range n).filter
        (fun q => q.1 < p.parts.countP (fun x => q.2 < x))).image (fun q => (0, q.1, q.2)) := by
      ext ⟨x, y, z⟩
      simp only [ofPart, box, mem_image, mem_filter, mem_product,
        mem_range, Prod.exists]
      constructor
      · rintro ⟨⟨-, hy, hz⟩, hx, h⟩
        exact ⟨y, z, ⟨⟨hy, hz⟩, h⟩, by rw [show x = 0 from hx]⟩
      · rintro ⟨a, b, ⟨⟨ha, hb⟩, h⟩, he⟩
        simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨⟨by omega, ha, hb⟩, rfl, h⟩
    rw [e, Finset.card_image_of_injective _ (fun q r h => by
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2), card_filter,
      sum_product_right]
    have : ∀ k ∈ range n, (∑ j ∈ range n,
        if (j, k).1 < p.parts.countP (fun x => (j, k).2 < x) then 1 else 0) =
        p.parts.countP (fun x => k < x) := by
      intro k _
      rw [← card_filter]
      have : (range n).filter (fun j => j < p.parts.countP (fun x => k < x)) =
          range (p.parts.countP (fun x => k < x)) := by
        ext j; simp only [mem_filter, mem_range]
        have := countP_le_n n p k; omega
      simp only
      rw [this, card_range]
    rw [sum_congr rfl this, sum_countP n p.parts (part_le n p), p.parts_sum]
  · simp [ofPart]

lemma toPart_ofPart (p : Nat.Partition n) : toPart n (ofPart_mem n p) = p := by
  apply Nat.Partition.ext
  apply ms_ext _ _ (fun x hx => (toPart n (ofPart_mem n p)).parts_pos hx) (fun x hx => p.parts_pos hx)
  intro u hu
  rw [countP_toPart n _ u hu]
  rcases lt_or_ge (u - 1) n with h | h
  · have : (range n).filter (fun j => (0, j, u - 1) ∈ ofPart n p) =
        range (p.parts.countP (fun x => u - 1 < x)) := by
      ext j
      simp only [mem_filter, mem_range]
      rw [mem_ofPart n p j (u - 1) h]
      have := countP_le_n n p (u - 1); omega
    rw [this, card_range]
    congr 1; funext x; apply propext; omega
  · have h0 : (range n).filter (fun j => (0, j, u - 1) ∈ ofPart n p) = ∅ := by
      apply filter_false_of_mem
      intro j _ hj
      simp only [ofPart, box, mem_filter, mem_product, mem_range] at hj
      omega
    rw [h0, card_empty]
    symm
    rw [Multiset.countP_eq_zero]
    intro x hx hux
    have := part_le n p x hx
    omega

lemma ofPart_toPart {D : Finset (ℕ × ℕ × ℕ)} (hD : D ∈ S1 n) : ofPart n (toPart n hD) = D := by
  have hP := (mem_filter.1 hD).1
  have hb := (mem_PP.1 hP).1
  have hrow := S1_row n hD
  ext ⟨x, y, z⟩
  constructor
  · intro h
    have h' := h
    simp only [ofPart, box, mem_filter, mem_product, mem_range] at h'
    obtain ⟨⟨-, -, hz⟩, rfl, hlt⟩ := h'
    have e : (toPart n hD).parts.countP (fun x => z < x) =
        (toPart n hD).parts.countP (fun x => z + 1 ≤ x) := by
      congr 1
    rw [e, countP_toPart n hD (z + 1) (by omega), show z + 1 - 1 = z by omega] at hlt
    rw [mem_iff_lt_lev n hP]
    exact hlt
  · intro h
    have h0 : x = 0 := hrow _ h
    subst h0
    have hbx := hb h
    simp only [box, mem_product, mem_range] at hbx
    rw [mem_ofPart n _ y z hbx.2.2]
    have e : (toPart n hD).parts.countP (fun x => z < x) =
        (toPart n hD).parts.countP (fun x => z + 1 ≤ x) := by
      congr 1
    rw [e, countP_toPart n hD (z + 1) (by omega), show z + 1 - 1 = z by omega]
    exact (mem_iff_lt_lev n hP y z).1 h

lemma card_S1_eq : (S1 n).card = Fintype.card (Nat.Partition n) := by
  rw [← Finset.card_univ]
  refine card_bij' (fun D hD => toPart n hD) (fun p _ => ofPart n p) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro p _; exact ofPart_mem n p
  · intro D hD; exact ofPart_toPart n hD
  · intro p _; exact toPart_ofPart n p

end onerow

/-! ## The single column -/

/-- The column of height `n`. -/
def col (n : ℕ) : Finset (ℕ × ℕ × ℕ) := (box n).filter (fun c => c.1 = 0 ∧ c.2.1 = 0)

lemma col_count (n : ℕ) :
    ((PP n).filter (fun D => (1, 0, 0) ∉ D ∧ (0, 1, 0) ∉ D)).card = 1 := by
  rw [card_eq_one]
  refine ⟨col n, ?_⟩
  ext D
  rw [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hP, h1, h2⟩
    have hd := (mem_PP.1 hP).2.1
    have hb := (mem_PP.1 hP).1
    have hS : D ∈ S1 n := mem_filter.2 ⟨hP, h1⟩
    have hrow := S1_row n hS
    have hcol : ∀ c ∈ D, c.2.1 = 0 := by
      rintro ⟨x, y, z⟩ hc
      by_contra hy
      have h0 : x = 0 := hrow _ hc
      subst h0
      exact h2 (down hd hc le_rfl (by simp at hy ⊢; omega) (zero_le _))
    have hht : ht n D 0 = n := by
      have hc := card_S1 n hS
      rw [(mem_PP.1 hP).2.2] at hc
      rcases Nat.eq_zero_or_pos n with h0 | hn
      · subst h0; simp [ht]
      have hsum : ∑ j ∈ range n, ht n D j = ht n D 0 := by
        apply sum_eq_single 0
        · intro j _ hj
          rw [ht, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k _ hk
          exact hj (hcol _ hk)
        · intro h; exact absurd (mem_range.2 hn) h
      omega
    ext ⟨x, y, z⟩
    simp only [col, box, mem_filter, mem_product, mem_range]
    constructor
    · intro h
      have := hb h
      simp only [box, mem_product, mem_range] at this
      exact ⟨this, hrow _ h, hcol _ h⟩
    · rintro ⟨⟨-, -, hz⟩, hx, hy⟩
      obtain rfl : x = 0 := hx
      obtain rfl : y = 0 := hy
      rw [mem_iff_lt_ht n hP, hht]
      exact hz
  · rintro rfl
    refine ⟨mem_PP.2 ⟨filter_subset _ _, ?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨x, y, z⟩ hc
      simp only [col, box, mem_filter, mem_product, mem_range] at hc
      obtain ⟨⟨hx, hy, hz⟩, rfl, rfl⟩ := hc
      refine ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), fun _ => ?_⟩
      simp only [col, box, mem_filter, mem_product, mem_range]
      exact ⟨⟨hx, hy, by omega⟩, trivial, trivial⟩
    · have e : col n = (range n).image (fun k => (0, 0, k)) := by
        ext ⟨x, y, z⟩
        simp only [col, box, mem_filter, mem_product, mem_range,
          mem_image]
        constructor
        · rintro ⟨⟨-, -, hz⟩, hx, hy⟩
          exact ⟨z, hz, by rw [show x = 0 from hx, show y = 0 from hy]⟩
        · rintro ⟨k, hk, he⟩
          simp only [Prod.mk.injEq] at he
          obtain ⟨rfl, rfl, rfl⟩ := he
          refine ⟨⟨?_, ?_, hk⟩, rfl, rfl⟩ <;> omega
      rw [e, Finset.card_image_of_injective _ (fun a b h => by
        simp only [Prod.mk.injEq] at h; exact h.2.2), card_range]
    · simp [col]
    · simp [col]

/-! ## Inclusion-exclusion and the count -/

lemma incl_excl {α : Type*} (s : Finset α) (A B : α → Prop) [DecidablePred A]
    [DecidablePred B] :
    (s.filter (fun x => A x ∧ B x)).card + (s.filter (fun x => ¬ A x)).card +
      (s.filter (fun x => ¬ B x)).card = s.card + (s.filter (fun x => ¬ A x ∧ ¬ B x)).card := by
  rw [card_filter, card_filter, card_filter, card_filter,
    card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hA : A x <;> by_cases hB : B x <;> simp [hA, hB]

lemma swap_count {σ} (hσ : GoodSwap σ) (n : ℕ) (Q Q' : Finset (ℕ × ℕ × ℕ) → Prop)
    [DecidablePred Q] [DecidablePred Q'] (h : ∀ D, Q (D.image σ) ↔ Q' D) :
    ((PP n).filter Q).card = ((PP n).filter Q').card := by
  rw [hσ.card_filter n Q]
  apply congrArg card
  apply filter_congr
  intro D _
  exact h D

lemma compl_count (n : ℕ) (c : ℕ × ℕ × ℕ) :
    ((PP n).filter (fun D => c ∈ D)).card + ((PP n).filter (fun D => c ∉ D)).card =
      A000219 n := by
  rw [A000219]
  exact card_filter_add_card_filter_not _

theorem main_proof : ∀ n : ℕ, 3 ≤ n →
    (a n : ℤ) = 3 * (2 * (A000219 n : ℤ) - A000990 n - 2 * A000041 n + 1) := by
  intro n _
  have m12 := mem_image_invol sw12_invol
  have m13 := mem_image_invol sw13_invol
  have m23 := mem_image_invol sw23_invol
  -- the six terms
  have tLi := count_sub n Li (2, 0, 0) (fun D hD => Li_sub hD)
  have tLj := count_sub n Lj (0, 2, 0) (fun D hD => Lj_sub hD)
  have tLk := count_sub n Lk (0, 0, 2) (fun D hD => Lk_sub hD)
  have tHij := count_sub2 n Hij (1, 0, 0) (0, 1, 0) (fun D hD => Hij_sub hD)
  have tHik := count_sub2 n Hik (1, 0, 0) (0, 0, 1) (fun D hD => Hik_sub hD)
  have tHjk := count_sub2 n Hjk (0, 1, 0) (0, 0, 1) (fun D hD => Hjk_sub hD)
  -- lines
  have l1 := compl_count n (2, 0, 0)
  have l2 : ((PP n).filter (fun D => (0, 2, 0) ∈ D)).card =
      ((PP n).filter (fun D => (2, 0, 0) ∈ D)).card :=
    swap_count good12 n _ _ (fun D => by rw [m12]; rfl)
  have l3 : ((PP n).filter (fun D => (0, 0, 2) ∈ D)).card =
      ((PP n).filter (fun D => (2, 0, 0) ∈ D)).card :=
    swap_count good13 n _ _ (fun D => by rw [m13]; rfl)
  have h990 := A000990_eq n
  -- one row
  have p1 : ((PP n).filter (fun D => (1, 0, 0) ∉ D)).card = A000041 n := card_S1_eq n
  have p2 : ((PP n).filter (fun D => (0, 1, 0) ∉ D)).card =
      ((PP n).filter (fun D => (1, 0, 0) ∉ D)).card :=
    swap_count good12 n _ _ (fun D => by rw [m12]; rfl)
  have p3 : ((PP n).filter (fun D => (0, 0, 1) ∉ D)).card =
      ((PP n).filter (fun D => (1, 0, 0) ∉ D)).card :=
    swap_count good13 n _ _ (fun D => by rw [m13]; rfl)
  -- columns
  have c1 := col_count n
  have c2 : ((PP n).filter (fun D => (1, 0, 0) ∉ D ∧ (0, 0, 1) ∉ D)).card =
      ((PP n).filter (fun D => (1, 0, 0) ∉ D ∧ (0, 1, 0) ∉ D)).card :=
    swap_count good23 n _ _ (fun D => by rw [m23, m23]; rfl)
  have c3 : ((PP n).filter (fun D => (0, 1, 0) ∉ D ∧ (0, 0, 1) ∉ D)).card =
      ((PP n).filter (fun D => (1, 0, 0) ∉ D ∧ (0, 1, 0) ∉ D)).card :=
    swap_count good13 n _ _ (fun D => by rw [m13, m13]; exact and_comm)
  have i1 := incl_excl (PP n) (fun D => (1, 0, 0) ∈ D) (fun D => (0, 1, 0) ∈ D)
  have i2 := incl_excl (PP n) (fun D => (1, 0, 0) ∈ D) (fun D => (0, 0, 1) ∈ D)
  have i3 := incl_excl (PP n) (fun D => (0, 1, 0) ∈ D) (fun D => (0, 0, 1) ∈ D)
  rw [A000219] at l1
  have ha : a n = ((PP n).filter (fun D => Li ⊆ D)).card + ((PP n).filter (fun D => Lj ⊆ D)).card
      + ((PP n).filter (fun D => Lk ⊆ D)).card + ((PP n).filter (fun D => Hij ⊆ D)).card
      + ((PP n).filter (fun D => Hik ⊆ D)).card + ((PP n).filter (fun D => Hjk ⊆ D)).card := by
    rw [a_eq, PP3, sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_singleton]
    ring
  rw [ha, A000219]
  push_cast
  omega

end OMA.S_oeis_a381265

theorem OMA.solution : type_of% @OMA.S_oeis_a381265.main :=
  OMA.S_oeis_a381265.main_proof

import OMAStatements.S_oeis_a321614

/-!
# Proof of OEIS A321614: Generating function and recurrence

We prove both conjectures of Colin Barker (Dec 22 2018) for OEIS A321614 (`OMA.S_oeis_a321614.main`):
1. Partition the `4 × 2n` board into `2n` disjoint `2 × 2` blocks; since each `2 × 2` block holds
   at most one king and there are `2n` kings, every block holds exactly one king.
2. This gives a symmetry-equivariant bijection between valid placements and length-`n` compatible
   sequences over the 12 valid `4 × 2` slices.
3. By Burnside's lemma on the 4-element rectangle symmetry group `{id, V, H, R}`,
   `4 * a n = idCount n + vCount n + hCount n + rCount n`.
4. Exact recurrences for each of the four sequences (`V(n) = n + 1`, `H(2m) = 3^m` and
   `H(2m+1) = 0`, degree-4 transfer recurrence for `id`, and `(1 - 3x^2)(1 - x - x^2)` for `R`)
   yield the generating function identity in `PowerSeries ℤ` and, by extracting coefficients for
   `n > 9`, the order-10 linear recurrence.
-/

namespace OMA.P_oeis_a321614

open OMA.S_oeis_a321614
open scoped BigOperators

/-! ## Section 1: The 12 valid `4 × 2` slices and compatibility -/

/-- A `4 × 2` slice consists of a king in the top `2 × 2` block `(r_t ∈ {0,1}, c_t ∈ {0,1})`
and a king in the bottom `2 × 2` block `(r_b ∈ {0,1} shifted by +2, c_b ∈ {0,1})` that do not
attack each other (equivalently, `¬ (r_t = 1 ∧ r_b = 0)`). -/
abbrev A2 := { p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) // ¬ (p.1.1 = 1 ∧ p.2.1 = 0) }

/-- Top king row in `Fin 4`. -/
def B8 (s : A2) : Fin 4 := ⟨s.1.1.1.val, by omega⟩

/-- Top king local column in `Fin 2`. -/
def B9 (s : A2) : Fin 2 := s.1.1.2

/-- Bottom king row in `Fin 4`. -/
def C0 (s : A2) : Fin 4 := ⟨s.1.2.1.val + 2, by omega⟩

/-- Bottom king local column in `Fin 2`. -/
def C1 (s : A2) : Fin 2 := s.1.2.2

/-- Two squares in adjacent `4 × 2` slices (left slice at cols `0,1`, right slice at cols `2,3`)
do not attack each other. -/
def D0 (r1 : Fin 4) (c1 : Fin 2) (r2 : Fin 4) (c2 : Fin 2) : Bool :=
  !(decide (Nat.dist r1.val r2.val ≤ 1) && decide (Nat.dist c1.val (c2.val + 2) ≤ 1))

/-- Compatibility of two consecutive `4 × 2` slices. -/
def B0 (s1 s2 : A2) : Bool :=
  D0 (B8 s1) (B9 s1) (B8 s2) (B9 s2) &&
  D0 (B8 s1) (B9 s1) (C0 s2) (C1 s2) &&
  D0 (C0 s1) (C1 s1) (B8 s2) (B9 s2) &&
  D0 (C0 s1) (C1 s1) (C0 s2) (C1 s2)

/-- Vertical reflection on a slice: `(r, c) ↦ (3 - r, c)`. -/
def B5 (s : A2) : A2 :=
  ⟨((s.1.2.1.rev, s.1.2.2), (s.1.1.1.rev, s.1.1.2)), by
    intro ⟨h1, h2⟩
    apply s.2
    have h1v := congrArg Fin.val h1
    have h2v := congrArg Fin.val h2
    simp only [Fin.val_rev, Fin.val_one, Fin.val_zero] at h1v h2v
    have hlt1 := s.1.1.1.isLt
    have hlt2 := s.1.2.1.isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩⟩

/-- Horizontal reflection on a slice: `(r, c) ↦ (r, 1 - c)`. -/
def B2 (s : A2) : A2 :=
  ⟨((s.1.1.1, s.1.1.2.rev), (s.1.2.1, s.1.2.2.rev)), s.2⟩

/-- General rectangle symmetry on a slice. -/
def A7 (v h : Bool) (s : A2) : A2 :=
  let s1 := if v then B5 s else s
  if h then B2 s1 else s1

lemma C9 (s : A2) : A7 false false s = s := rfl

lemma H0 (s : A2) : B5 (B5 s) = s := by
  ext <;> simp [B5]

lemma F3 (s : A2) : B2 (B2 s) = s := by
  ext <;> simp [B2]

lemma G9 (s : A2) : B5 (B2 s) = B2 (B5 s) := by
  ext <;> simp [B5, B2]

lemma F0 (v1 h1 v2 h2 : Bool) (s : A2) :
    A7 v2 h2 (A7 v1 h1 s) = A7 (xor v1 v2) (xor h1 h2) s := by
  cases v1 <;> cases v2 <;> cases h1 <;> cases h2 <;>
    simp [A7, H0, F3, G9]

lemma I5 : ∀ s1 s2 : A2, B0 (B5 s1) (B5 s2) = B0 s1 s2 := by
  decide

lemma G7 : ∀ s1 s2 : A2, B0 (B2 s2) (B2 s1) = B0 s1 s2 := by
  decide

lemma F7 : ∀ s1 s2 : A2,
    B0 (A7 true true s2) (A7 true true s1) = B0 s1 s2 := by
  decide

/-! ## Section 2: Compatible slice sequences and bijection with valid boards -/

/-- A valid sequence of `n` consecutive `4 × 2` slices. -/
abbrev A4 (n : ℕ) :=
  { f : Fin n → A2 // ∀ j : Fin (n - 1),
      B0 (f ⟨j.val, by omega⟩) (f ⟨j.val + 1, by omega⟩) = true }

lemma A8 {n : ℕ} (f : A4 n) (j : ℕ) (h : j + 1 < n) :
    B0 (f.1 ⟨j, by omega⟩) (f.1 ⟨j + 1, h⟩) = true :=
  f.2 ⟨j, by omega⟩

/-- Action of rectangle symmetries on `A4 n`. -/
def B1 {n : ℕ} (v h : Bool) (f : A4 n) : A4 n :=
  ⟨fun j => A7 v h (f.1 (if h then j.rev else j)), by
    intro j
    have hj : j.val + 1 < n := by have := j.isLt; omega
    cases h
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases v
      · exact f.2 j
      · exact (I5 _ _).trans (f.2 j)
    · simp only [↓reduceIte]
      have hrev1 : (⟨j.val, by omega⟩ : Fin n).rev = ⟨(n - 2 - j.val) + 1, by omega⟩ := by
        ext; simp [Fin.rev]; omega
      have hrev2 : (⟨j.val + 1, hj⟩ : Fin n).rev = ⟨n - 2 - j.val, by omega⟩ := by
        ext; simp [Fin.rev]; omega
      rw [hrev1, hrev2]
      have hbase := A8 f (n - 2 - j.val) (by omega)
      cases v
      · exact (G7 _ _).trans hbase
      · exact (F7 _ _).trans hbase⟩

/-- Board square of the top king in slice `j`. -/
def C7 {n : ℕ} (j : Fin n) (s : A2) : Square n :=
  (B8 s, ⟨2 * j.val + (B9 s).val, by have := j.isLt; have := (B9 s).isLt; omega⟩)

/-- Board square of the bottom king in slice `j`. -/
def C8 {n : ℕ} (j : Fin n) (s : A2) : Square n :=
  (C0 s, ⟨2 * j.val + (C1 s).val, by have := j.isLt; have := (C1 s).isLt; omega⟩)

/-- Convert a `A4 n` to its `Finset (Square n)` of `2n` kings. -/
def A6 {n : ℕ} (f : Fin n → A2) : Finset (Square n) :=
  (Finset.univ.image fun j : Fin n => C7 j (f j)) ∪
  (Finset.univ.image fun j : Fin n => C8 j (f j))

lemma H8 {n : ℕ} (j1 j2 : Fin n) (s1 s2 : A2) :
    C7 j1 s1 ≠ C8 j2 s2 := by
  intro h
  have hr := congrArg (fun p : Square n => p.1.val) h
  dsimp [C7, C8, B8, C0] at hr
  have := s1.1.1.1.isLt
  omega

lemma J3 {n : ℕ} {f : Fin n → A2} :
    Function.Injective (fun j : Fin n => C7 j (f j)) := by
  intro j1 j2 h
  have hc := congrArg (fun p : Square n => p.2.val) h
  dsimp [C7, B9] at hc
  have h1 := (f j1).1.1.2.isLt
  have h2 := (f j2).1.1.2.isLt
  ext; omega

lemma J6 {n : ℕ} {f : Fin n → A2} :
    Function.Injective (fun j : Fin n => C8 j (f j)) := by
  intro j1 j2 h
  have hc := congrArg (fun p : Square n => p.2.val) h
  dsimp [C8, C1] at hc
  have h1 := (f j1).1.2.2.isLt
  have h2 := (f j2).1.2.2.isLt
  ext; omega

lemma F2 {n : ℕ} (f : Fin n → A2) : (A6 f).card = 2 * n := by
  unfold A6
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ J3,
        Finset.card_image_of_injective _ J6]
    simp; omega
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨j1, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨j2, _, h⟩
    exact H8 j1 j2 (f j1) (f j2) h.symm

lemma B7 {r1 r2 : Fin 4} {c1 c2 : Fin 2}
    (hc : D0 r1 c1 r2 c2 = true) (j : ℕ) :
    ¬ (Nat.dist r1.val r2.val ≤ 1 ∧ Nat.dist (2 * j + c1.val) (2 * (j + 1) + c2.val) ≤ 1) := by
  simp only [D0, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hc
  rintro ⟨hr, hcol⟩
  have hcol' : Nat.dist c1.val (c2.val + 2) ≤ 1 := by
    simp only [Nat.dist] at hcol ⊢; omega
  rcases hc with h | h
  · exact h hr
  · exact h hcol'

lemma D4 (x y : ℕ) : Nat.dist x y = Nat.dist y x := Nat.dist_comm x y

lemma E8 {n : ℕ} (f : A4 n) : valid (A6 f.1) := by
  refine ⟨F2 f.1, ?_⟩
  intro p hp q hq ⟨hpq, hdr, hdc⟩
  have mem_iff : ∀ x, x ∈ A6 f.1 ↔
      (∃ j : Fin n, x = C7 j (f.1 j)) ∨ (∃ j : Fin n, x = C8 j (f.1 j)) := by
    intro x
    simp [A6, eq_comm]
  have aux_same : ∀ (j : Fin n),
      ¬ (Nat.dist (B8 (f.1 j)).val (C0 (f.1 j)).val ≤ 1 ∧
         Nat.dist (2 * j.val + (B9 (f.1 j)).val) (2 * j.val + (C1 (f.1 j)).val) ≤ 1) := by
    intro j ⟨hr, _⟩
    apply (f.1 j).2
    dsimp [B8, C0] at hr
    have ht := (f.1 j).1.1.1.isLt
    have hb := (f.1 j).1.2.1.isLt
    simp only [Nat.dist] at hr
    constructor <;> ext <;> omega
  have aux_adj : ∀ (j : Fin n) (hj : j.val + 1 < n),
      let s1 := f.1 j
      let s2 := f.1 ⟨j.val + 1, hj⟩
      (¬ (Nat.dist (B8 s1).val (B8 s2).val ≤ 1 ∧
          Nat.dist (2 * j.val + (B9 s1).val) (2 * (j.val + 1) + (B9 s2).val) ≤ 1)) ∧
      (¬ (Nat.dist (B8 s1).val (C0 s2).val ≤ 1 ∧
          Nat.dist (2 * j.val + (B9 s1).val) (2 * (j.val + 1) + (C1 s2).val) ≤ 1)) ∧
      (¬ (Nat.dist (C0 s1).val (B8 s2).val ≤ 1 ∧
          Nat.dist (2 * j.val + (C1 s1).val) (2 * (j.val + 1) + (B9 s2).val) ≤ 1)) ∧
      (¬ (Nat.dist (C0 s1).val (C0 s2).val ≤ 1 ∧
          Nat.dist (2 * j.val + (C1 s1).val) (2 * (j.val + 1) + (C1 s2).val) ≤ 1)) := by
    intro j hj
    have hcomp := A8 f j.val hj
    simp only [B0, Bool.and_eq_true] at hcomp
    refine ⟨B7 hcomp.1.1.1 j.val,
            B7 hcomp.1.1.2 j.val,
            B7 hcomp.1.2 j.val,
            B7 hcomp.2 j.val⟩
  have col_far : ∀ (j1 j2 : Fin n) (c1 c2 : Fin 2),
      Nat.dist (2 * j1.val + c1.val) (2 * j2.val + c2.val) ≤ 1 →
      j1 = j2 ∨ j2.val = j1.val + 1 ∨ j1.val = j2.val + 1 := by
    intro j1 j2 c1 c2 h
    have hc1 := c1.isLt; have hc2 := c2.isLt
    simp only [Nat.dist] at h
    by_cases h1 : j1.val = j2.val
    · left; exact Fin.ext h1
    · right; omega
  rw [mem_iff] at hp hq
  rcases hp with ⟨j1, rfl⟩ | ⟨j1, rfl⟩ <;> rcases hq with ⟨j2, rfl⟩ | ⟨j2, rfl⟩
  · rcases col_far j1 j2 _ _ hdc with rfl | h12 | h21
    · exact hpq rfl
    · have hj : j1.val + 1 < n := by omega
      have h2eq : j2 = ⟨j1.val + 1, hj⟩ := Fin.ext h12
      subst h2eq
      exact (aux_adj j1 hj).1 ⟨hdr, hdc⟩
    · have hj : j2.val + 1 < n := by omega
      have h1eq : j1 = ⟨j2.val + 1, hj⟩ := Fin.ext h21
      subst h1eq
      rw [D4] at hdr hdc
      exact (aux_adj j2 hj).1 ⟨hdr, hdc⟩
  · rcases col_far j1 j2 _ _ hdc with rfl | h12 | h21
    · exact aux_same j1 ⟨hdr, hdc⟩
    · have hj : j1.val + 1 < n := by omega
      have h2eq : j2 = ⟨j1.val + 1, hj⟩ := Fin.ext h12
      subst h2eq
      exact (aux_adj j1 hj).2.1 ⟨hdr, hdc⟩
    · have hj : j2.val + 1 < n := by omega
      have h1eq : j1 = ⟨j2.val + 1, hj⟩ := Fin.ext h21
      subst h1eq
      rw [D4] at hdr hdc
      exact (aux_adj j2 hj).2.2.1 ⟨hdr, hdc⟩
  · rcases col_far j1 j2 _ _ hdc with rfl | h12 | h21
    · rw [D4] at hdr hdc
      exact aux_same j1 ⟨hdr, hdc⟩
    · have hj : j1.val + 1 < n := by omega
      have h2eq : j2 = ⟨j1.val + 1, hj⟩ := Fin.ext h12
      subst h2eq
      exact (aux_adj j1 hj).2.2.1 ⟨hdr, hdc⟩
    · have hj : j2.val + 1 < n := by omega
      have h1eq : j1 = ⟨j2.val + 1, hj⟩ := Fin.ext h21
      subst h1eq
      rw [D4] at hdr hdc
      exact (aux_adj j2 hj).2.1 ⟨hdr, hdc⟩
  · rcases col_far j1 j2 _ _ hdc with rfl | h12 | h21
    · exact hpq rfl
    · have hj : j1.val + 1 < n := by omega
      have h2eq : j2 = ⟨j1.val + 1, hj⟩ := Fin.ext h12
      subst h2eq
      exact (aux_adj j1 hj).2.2.2 ⟨hdr, hdc⟩
    · have hj : j2.val + 1 < n := by omega
      have h1eq : j1 = ⟨j2.val + 1, hj⟩ := Fin.ext h21
      subst h1eq
      rw [D4] at hdr hdc
      exact (aux_adj j2 hj).2.2.2 ⟨hdr, hdc⟩

/-- Map a square to its `2 × 2` block index in `Fin 2 × Fin n`. -/
def D3 {n : ℕ} (p : Square n) : Fin 2 × Fin n :=
  (⟨p.1.val / 2, by have := p.1.isLt; omega⟩, ⟨p.2.val / 2, by have := p.2.isLt; omega⟩)

/-- Every `2 × 2` block contains a unique king in any valid placement of `2n` kings. -/
lemma D9 {n : ℕ} (s : {s : Finset (Square n) // valid s}) :
    Function.Bijective (fun p : s.1 => D3 p.1) := by
  have hinj : Function.Injective (fun p : s.1 => D3 p.1) := by
    intro ⟨p, hp⟩ ⟨q, hq⟩ h
    by_contra hpq
    have hpq' : p ≠ q := fun h' => hpq (Subtype.ext h')
    have h1 : p.1.val / 2 = q.1.val / 2 := congrArg (fun x : Fin 2 × Fin n => x.1.val) h
    have h2 : p.2.val / 2 = q.2.val / 2 := congrArg (fun x : Fin 2 × Fin n => x.2.val) h
    exact s.2.2 p hp q hq ⟨hpq', by simp [Nat.dist]; omega, by simp [Nat.dist]; omega⟩
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨hinj, ?_⟩
  simp [Fintype.card_coe, s.2.1]

/-- Extract the unique king in `2 × 2` block `(b, j)` from a valid placement. -/
noncomputable def E6 {n : ℕ} (s : {s : Finset (Square n) // valid s}) : A4 n := by
  classical
  let e := Equiv.ofBijective (fun p : s.1 => D3 p.1) (D9 s)
  let topP (j : Fin n) : s.1 := e.symm (0, j)
  let botP (j : Fin n) : s.1 := e.symm (1, j)
  have htopB : ∀ j, D3 (topP j).1 = (0, j) := fun j => e.apply_symm_apply (0, j)
  have hbotB : ∀ j, D3 (botP j).1 = (1, j) := fun j => e.apply_symm_apply (1, j)
  let sl (j : Fin n) : A2 :=
    ⟨((⟨(topP j).1.1.val % 2, Nat.mod_lt _ (by omega)⟩,
       ⟨(topP j).1.2.val % 2, Nat.mod_lt _ (by omega)⟩),
      (⟨(botP j).1.1.val % 2, Nat.mod_lt _ (by omega)⟩,
       ⟨(botP j).1.2.val % 2, Nat.mod_lt _ (by omega)⟩)), by
      rintro ⟨ht, hb⟩
      have htr : (topP j).1.1.val / 2 = 0 := congrArg (fun x : Fin 2 × Fin n => x.1.val) (htopB j)
      have htc : (topP j).1.2.val / 2 = j.val := congrArg (fun x : Fin 2 × Fin n => x.2.val) (htopB j)
      have hbr : (botP j).1.1.val / 2 = 1 := congrArg (fun x : Fin 2 × Fin n => x.1.val) (hbotB j)
      have hbc : (botP j).1.2.val / 2 = j.val := congrArg (fun x : Fin 2 × Fin n => x.2.val) (hbotB j)
      have ht' : (topP j).1.1.val % 2 = 1 := congrArg Fin.val ht
      have hb' : (botP j).1.1.val % 2 = 0 := congrArg Fin.val hb
      exact s.2.2 (topP j).1 (topP j).2 (botP j).1 (botP j).2
        ⟨by intro heq; have := congrArg (fun p : Square n => p.1.val) heq; omega,
         by simp [Nat.dist]; omega,
         by simp [Nat.dist]; omega⟩⟩
  refine ⟨sl, ?_⟩
  intro jFin
  let j := jFin.val
  have hj : j + 1 < n := by have := jFin.isLt; omega
  let j1 : Fin n := ⟨j, by omega⟩
  let j2 : Fin n := ⟨j + 1, hj⟩
  have htr1 : (topP j1).1.1.val = (B8 (sl j1)).val := by
    have h0 : (topP j1).1.1.val / 2 = 0 := congrArg (fun x : Fin 2 × Fin n => x.1.val) (htopB j1)
    dsimp [sl, B8]; omega
  have htc1 : (topP j1).1.2.val = 2 * j + (B9 (sl j1)).val := by
    have h0 : (topP j1).1.2.val / 2 = j := congrArg (fun x : Fin 2 × Fin n => x.2.val) (htopB j1)
    dsimp [sl, B9]; omega
  have hbr1 : (botP j1).1.1.val = (C0 (sl j1)).val := by
    have h0 : (botP j1).1.1.val / 2 = 1 := congrArg (fun x : Fin 2 × Fin n => x.1.val) (hbotB j1)
    dsimp [sl, C0]; omega
  have hbc1 : (botP j1).1.2.val = 2 * j + (C1 (sl j1)).val := by
    have h0 : (botP j1).1.2.val / 2 = j := congrArg (fun x : Fin 2 × Fin n => x.2.val) (hbotB j1)
    dsimp [sl, C1]; omega
  have htr2 : (topP j2).1.1.val = (B8 (sl j2)).val := by
    have h0 : (topP j2).1.1.val / 2 = 0 := congrArg (fun x : Fin 2 × Fin n => x.1.val) (htopB j2)
    dsimp [sl, B8]; omega
  have htc2 : (topP j2).1.2.val = 2 * (j + 1) + (B9 (sl j2)).val := by
    have h0 : (topP j2).1.2.val / 2 = j + 1 := congrArg (fun x : Fin 2 × Fin n => x.2.val) (htopB j2)
    dsimp [sl, B9]; omega
  have hbr2 : (botP j2).1.1.val = (C0 (sl j2)).val := by
    have h0 : (botP j2).1.1.val / 2 = 1 := congrArg (fun x : Fin 2 × Fin n => x.1.val) (hbotB j2)
    dsimp [sl, C0]; omega
  have hbc2 : (botP j2).1.2.val = 2 * (j + 1) + (C1 (sl j2)).val := by
    have h0 : (botP j2).1.2.val / 2 = j + 1 := congrArg (fun x : Fin 2 × Fin n => x.2.val) (hbotB j2)
    dsimp [sl, C1]; omega
  have mkPC : ∀ (p q : s.1) (r1 r2 : Fin 4) (c1 c2 : Fin 2),
      p.1.1.val = r1.val → p.1.2.val = 2 * j + c1.val →
      q.1.1.val = r2.val → q.1.2.val = 2 * (j + 1) + c2.val →
      D0 r1 c1 r2 c2 = true := by
    intro p q r1 r2 c1 c2 hr1 hc1 hr2 hc2
    simp only [D0, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_contra h
    push Not at h
    apply s.2.2 p.1 p.2 q.1 q.2
    refine ⟨?_, ?_, ?_⟩
    · intro heq; have := congrArg (fun x : Square n => x.2.val) heq; have := c1.isLt; omega
    · rw [hr1, hr2]; exact h.1
    · rw [hc1, hc2]; have := h.2; simp only [Nat.dist] at this ⊢; omega
  simp only [B0, Bool.and_eq_true]
  exact ⟨⟨⟨mkPC (topP j1) (topP j2) _ _ _ _ htr1 htc1 htr2 htc2,
           mkPC (topP j1) (botP j2) _ _ _ _ htr1 htc1 hbr2 hbc2⟩,
          mkPC (botP j1) (topP j2) _ _ _ _ hbr1 hbc1 htr2 htc2⟩,
         mkPC (botP j1) (botP j2) _ _ _ _ hbr1 hbc1 hbr2 hbc2⟩

/-- Explicit equivalence between valid placements on `4 × 2n` and compatible slice sequences. -/
noncomputable def B4 (n : ℕ) :
    {s : Finset (Square n) // valid s} ≃ A4 n where
  toFun := E6
  invFun := fun f => ⟨A6 f.1, E8 f⟩
  left_inv := by
    intro s
    apply Subtype.ext
    change A6 (E6 s).1 = s.1
    have hcard : (A6 (E6 s).1).card = s.1.card := by
      rw [F2, s.2.1]
    apply Finset.eq_of_subset_of_card_le _ (le_of_eq hcard.symm)
    intro q hq
    simp only [A6, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hq
    classical
    let e := Equiv.ofBijective (fun p : s.1 => D3 p.1) (D9 s)
    rcases hq with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hB : D3 (e.symm (0, j)).1 = (0, j) := e.apply_symm_apply (0, j)
      have hr : (e.symm (0, j)).1.1.val / 2 = 0 := congrArg (fun x : Fin 2 × Fin n => x.1.val) hB
      have hc : (e.symm (0, j)).1.2.val / 2 = j.val := congrArg (fun x : Fin 2 × Fin n => x.2.val) hB
      have heq : C7 j ((E6 s).1 j) = (e.symm (0, j)).1 := by
        apply Prod.ext <;> apply Fin.ext
        · change (e.symm (0, j)).1.1.val % 2 = (e.symm (0, j)).1.1.val; omega
        · change 2 * j.val + (e.symm (0, j)).1.2.val % 2 = (e.symm (0, j)).1.2.val; omega
      rw [heq]; exact (e.symm (0, j)).2
    · have hB : D3 (e.symm (1, j)).1 = (1, j) := e.apply_symm_apply (1, j)
      have hr : (e.symm (1, j)).1.1.val / 2 = 1 := congrArg (fun x : Fin 2 × Fin n => x.1.val) hB
      have hc : (e.symm (1, j)).1.2.val / 2 = j.val := congrArg (fun x : Fin 2 × Fin n => x.2.val) hB
      have heq : C8 j ((E6 s).1 j) = (e.symm (1, j)).1 := by
        apply Prod.ext <;> apply Fin.ext
        · change (e.symm (1, j)).1.1.val % 2 + 2 = (e.symm (1, j)).1.1.val; omega
        · change 2 * j.val + (e.symm (1, j)).1.2.val % 2 = (e.symm (1, j)).1.2.val; omega
      rw [heq]; exact (e.symm (1, j)).2
  right_inv := by
    intro f
    apply Subtype.ext
    funext j
    classical
    let s : {s : Finset (Square n) // valid s} := ⟨A6 f.1, E8 f⟩
    let e := Equiv.ofBijective (fun p : s.1 => D3 p.1) (D9 s)
    have htop_mem : C7 j (f.1 j) ∈ s.1 := by
      simp only [s, A6, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inl ⟨j, rfl⟩
    have hbot_mem : C8 j (f.1 j) ∈ s.1 := by
      simp only [s, A6, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      exact Or.inr ⟨j, rfl⟩
    have htop_eq : (e.symm (0, j)).1 = C7 j (f.1 j) := by
      have h : e.symm (0, j) = ⟨C7 j (f.1 j), htop_mem⟩ := by
        apply e.injective
        rw [e.apply_symm_apply]
        simp only [e, Equiv.ofBijective_apply]
        apply Prod.ext <;> apply Fin.ext
        · dsimp [D3, C7, B8]; have := (f.1 j).1.1.1.isLt; omega
        · dsimp [D3, C7, B9]; have := (f.1 j).1.1.2.isLt; omega
      exact congrArg Subtype.val h
    have hbot_eq : (e.symm (1, j)).1 = C8 j (f.1 j) := by
      have h : e.symm (1, j) = ⟨C8 j (f.1 j), hbot_mem⟩ := by
        apply e.injective
        rw [e.apply_symm_apply]
        simp only [e, Equiv.ofBijective_apply]
        apply Prod.ext <;> apply Fin.ext
        · dsimp [D3, C8, C0]; have := (f.1 j).1.2.1.isLt; omega
        · dsimp [D3, C8, C1]; have := (f.1 j).1.2.2.isLt; omega
      exact congrArg Subtype.val h
    apply Subtype.ext
    apply Prod.ext <;> apply Prod.ext <;> apply Fin.ext
    · change (e.symm (0, j)).1.1.val % 2 = (f.1 j).1.1.1.val
      rw [htop_eq]; dsimp [C7, B8]; have := (f.1 j).1.1.1.isLt; omega
    · change (e.symm (0, j)).1.2.val % 2 = (f.1 j).1.1.2.val
      rw [htop_eq]; dsimp [C7, B9]; have := (f.1 j).1.1.2.isLt; omega
    · change (e.symm (1, j)).1.1.val % 2 = (f.1 j).1.2.1.val
      rw [hbot_eq]; dsimp [C8, C0]; have := (f.1 j).1.2.1.isLt; omega
    · change (e.symm (1, j)).1.2.val % 2 = (f.1 j).1.2.2.val
      rw [hbot_eq]; dsimp [C8, C1]; have := (f.1 j).1.2.2.isLt; omega

/-- Equivariance of `A6` under rectangle symmetries. -/
lemma E4 {n : ℕ} (v h : Bool) (f : A4 n) :
    A6 (B1 v h f).1 = symBoard v h (A6 f.1) := by
  have hsq : ∀ (j : Fin n) (s : A2),
      (v = false → symSquare false h (C7 j s) = C7 (if h then j.rev else j) (A7 false h s) ∧
                   symSquare false h (C8 j s) = C8 (if h then j.rev else j) (A7 false h s)) ∧
      (v = true → symSquare true h (C7 j s) = C8 (if h then j.rev else j) (A7 true h s) ∧
                  symSquare true h (C8 j s) = C7 (if h then j.rev else j) (A7 true h s)) := by
    intro j s
    constructor
    · intro hv; subst hv
      cases h
      · constructor <;> (ext <;> simp [symSquare, A7, C7, C8])
      · constructor <;> (ext <;> simp [symSquare, A7, B2, C7, C8, B8, C0,
          B9, C1, Fin.rev] <;> have := j.isLt <;>
          have := s.1.1.2.isLt <;> have := s.1.2.2.isLt <;> omega)
    · intro hv; subst hv
      cases h
      · constructor <;> (ext <;> simp [symSquare, A7, B5, C7, C8, B8, C0,
          B9, C1, Fin.rev] <;> have := s.1.1.1.isLt <;> have := s.1.2.1.isLt <;> omega)
      · constructor <;> (ext <;> simp [symSquare, A7, B5, B2, C7, C8,
          B8, C0, B9, C1, Fin.rev] <;> have := j.isLt <;>
          have := s.1.1.1.isLt <;> have := s.1.2.1.isLt <;>
          have := s.1.1.2.isLt <;> have := s.1.2.2.isLt <;> omega)
  ext p
  simp only [A6, symBoard, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · let j' : Fin n := if h then j.rev else j
      have hj' : (if h then j'.rev else j') = j := by cases h <;> simp [j']
      cases hv : v
      · refine ⟨C7 j' (f.1 j'), Or.inl ⟨j', rfl⟩, ?_⟩
        rw [((hsq j' (f.1 j')).1 hv).1, hj']; rfl
      · refine ⟨C8 j' (f.1 j'), Or.inr ⟨j', rfl⟩, ?_⟩
        rw [((hsq j' (f.1 j')).2 hv).2, hj']; rfl
    · let j' : Fin n := if h then j.rev else j
      have hj' : (if h then j'.rev else j') = j := by cases h <;> simp [j']
      cases hv : v
      · refine ⟨C8 j' (f.1 j'), Or.inr ⟨j', rfl⟩, ?_⟩
        rw [((hsq j' (f.1 j')).1 hv).2, hj']; rfl
      · refine ⟨C7 j' (f.1 j'), Or.inl ⟨j', rfl⟩, ?_⟩
        rw [((hsq j' (f.1 j')).2 hv).1, hj']; rfl
  · rintro ⟨q, ⟨j, rfl⟩ | ⟨j, rfl⟩, rfl⟩
    · let j' : Fin n := if h then j.rev else j
      have hj' : (if h then j'.rev else j') = j := by cases h <;> simp [j']
      cases hv : v
      · left; refine ⟨j', ?_⟩; dsimp [B1]; rw [hj', ((hsq j (f.1 j)).1 hv).1]
      · right; refine ⟨j', ?_⟩; dsimp [B1]; rw [hj', ((hsq j (f.1 j)).2 hv).1]
    · let j' : Fin n := if h then j.rev else j
      have hj' : (if h then j'.rev else j') = j := by cases h <;> simp [j']
      cases hv : v
      · right; refine ⟨j', ?_⟩; dsimp [B1]; rw [hj', ((hsq j (f.1 j)).1 hv).2]
      · left; refine ⟨j', ?_⟩; dsimp [B1]; rw [hj', ((hsq j (f.1 j)).2 hv).2]

/-! ## Section 3: Burnside's lemma on `A4 n` -/

/-- The 4-element rectangle symmetry group `C₂ × C₂`. -/
abbrev E9 := Multiplicative (ZMod 2 × ZMod 2)

def A5 (g : E9) : Bool × Bool :=
  let p := Multiplicative.toAdd g
  (decide (p.1 = 1), decide (p.2 = 1))

def A9 (v h : Bool) : E9 :=
  Multiplicative.ofAdd (if v then (1 : ZMod 2) else 0, if h then (1 : ZMod 2) else 0)

lemma H1 : A5 1 = (false, false) := by decide

lemma H2 (g1 g2 : E9) :
    A5 (g1 * g2) =
      (xor (A5 g1).1 (A5 g2).1, xor (A5 g1).2 (A5 g2).2) := by
  revert g1 g2
  decide

lemma D6 (v h : Bool) : A5 (A9 v h) = (v, h) := by
  cases v <;> cases h <;> decide

instance (n : ℕ) : MulAction E9 (A4 n) where
  smul g f := B1 (A5 g).1 (A5 g).2 f
  one_smul f := by
    change B1 (A5 1).1 (A5 1).2 f = f
    apply Subtype.ext; funext j
    simp [B1, H1, C9]
  mul_smul g1 g2 f := by
    change B1 (A5 (g1 * g2)).1 (A5 (g1 * g2)).2 f =
      B1 (A5 g1).1 (A5 g1).2
        (B1 (A5 g2).1 (A5 g2).2 f)
    apply Subtype.ext; funext j
    dsimp [B1]
    rw [H2]
    set v1 := (A5 g1).1
    set h1 := (A5 g1).2
    set v2 := (A5 g2).1
    set h2 := (A5 g2).2
    have hidx : (if h2 then (if h1 then j.rev else j).rev else if h1 then j.rev else j) =
        (if xor h1 h2 then j.rev else j) := by
      cases h1 <;> cases h2 <;> simp
    rw [hidx, F0, Bool.xor_comm v1 v2, Bool.xor_comm h1 h2]

/-- Number of fixed valid sequences for symmetry `(v, h)`. -/
noncomputable def A1 (n : ℕ) (v h : Bool) : ℕ := by
  classical
  letI : Fintype (A4 n) := Subtype.fintype _
  exact Fintype.card { f : A4 n // B1 v h f = f }

/-- Burnside's lemma: `4 * a n = id + V + H + R`. -/
lemma G8 (n : ℕ) :
    4 * a n = A1 n false false + A1 n true false +
              A1 n false true + A1 n true true := by
  classical
  letI : Fintype (A4 n) := Subtype.fintype _
  have hrel : ∀ (f1 f2 : A4 n),
      (symSetoid n).r ((B4 n).symm f1) ((B4 n).symm f2) ↔
      (MulAction.orbitRel E9 (A4 n)).r f1 f2 := by
    intro f1 f2
    constructor
    · rintro ⟨v, h, hEq⟩
      change symBoard v h (A6 f1.1) = A6 f2.1 at hEq
      have hEq' : symBoard v h (A6 f2.1) = A6 f1.1 := by
        rw [← hEq]
        ext p
        simp only [symBoard, Finset.mem_image]
        constructor
        · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
          cases v <;> cases h <;> simp [symSquare] at * <;> exact hr
        · intro hp
          refine ⟨symSquare v h p, ⟨p, hp, rfl⟩, ?_⟩
          cases v <;> cases h <;> simp [symSquare]
      refine ⟨A9 v h, ?_⟩
      change B1 (A5 (A9 v h)).1 (A5 (A9 v h)).2 f2 = f1
      rw [D6]
      apply (B4 n).symm.injective
      apply Subtype.ext
      dsimp [B4]
      rw [E4]
      exact hEq'
    · rintro ⟨g, hg⟩
      have h' : B1 (A5 g).1 (A5 g).2 f2 = f1 := hg
      have h'' := congrArg (fun x : A4 n => A6 x.1) h'
      rw [E4] at h''
      exact (symSetoid n).symm ⟨(A5 g).1, (A5 g).2, h''⟩
  let e : Quotient (symSetoid n) ≃ MulAction.orbitRel.Quotient E9 (A4 n) :=
    Quotient.congr (B4 n) (by
      intro x y
      have := hrel (B4 n x) (B4 n y)
      simpa using this)
  have ha : a n = Fintype.card (MulAction.orbitRel.Quotient E9 (A4 n)) := by
    unfold a
    exact Fintype.card_congr e
  rw [ha]
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group E9 (A4 n)
  have hcardG : Fintype.card E9 = 4 := by decide
  rw [hcardG, mul_comm] at hB
  rw [← hB]
  have hfix : ∀ g : E9,
      Fintype.card (MulAction.fixedBy (A4 n) g) =
      A1 n (A5 g).1 (A5 g).2 := by
    intro g
    unfold A1
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun _ => Iff.rfl)
  simp_rw [hfix]
  have huniv : (Finset.univ : Finset E9) =
      {A9 false false, A9 true false,
       A9 false true, A9 true true} := by decide
  rw [huniv]
  have h1 : A9 false false ∉
      ({A9 true false, A9 false true, A9 true true} : Finset E9) := by
    decide
  have h2 : A9 true false ∉
      ({A9 false true, A9 true true} : Finset E9) := by
    decide
  have h3 : A9 false true ∉ ({A9 true true} : Finset E9) := by
    decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3, Finset.sum_singleton]
  simp only [D6]
  ring

/-! ## Section 4: Transfer operator on `A2 → ℤ` and exact formulas for `id, V, H, R` -/

/-- Left transfer step: `(step v) j = ∑_{B0 i j} v i`. -/
def step (v : A2 → ℤ) (j : A2) : ℤ :=
  ∑ i : A2, if B0 i j then v i else 0

/-- Right (adjoint) transfer step: `(rstep w) i = ∑_{B0 i j} w j`. -/
def rstep (w : A2 → ℤ) (i : A2) : ℤ :=
  ∑ j : A2, if B0 i j then w j else 0

/-- Iterated left transfer starting from the all-ones vector. -/
def A0 : ℕ → A2 → ℤ
  | 0 => fun _ => 1
  | k + 1 => step (A0 k)

lemma J4 (j : A2) : step (fun _ => 0) j = 0 := by
  simp [step]

lemma E0 (u w : A2 → ℤ) :
    (∑ j : A2, step u j * w j) = ∑ i : A2, u i * rstep w i := by
  simp only [step, rstep, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma D8 {α β : Type*} (p : α → β → Prop)
    {a1 a2 : α} {b1 : {x : β // p a1 x}} {b2 : {x : β // p a2 x}}
    (ha : a1 = a2) (hb : b1.1 = b2.1) :
    (⟨a1, b1⟩ : Σ a : α, {x : β // p a x}) = ⟨a2, b2⟩ := by
  subst ha
  congr 1
  exact Subtype.ext hb

/-- Exact count of valid sequences of length `k + 1` ending at slice `j`. -/
lemma D1 (k : ℕ) (j : A2) :
    (Fintype.card { f : A4 (k + 1) // f.1 ⟨k, Nat.lt_succ_self k⟩ = j } : ℤ) =
      A0 k j := by
  classical
  induction k generalizing j with
  | zero =>
    have hcard : Fintype.card { f : A4 1 // f.1 ⟨0, Nat.lt_succ_self 0⟩ = j } = 1 := by
      refine Fintype.card_eq_one_iff.mpr ?_
      refine ⟨⟨⟨fun _ => j, fun i => Fin.elim0 i⟩, rfl⟩, ?_⟩
      rintro ⟨⟨f, hf⟩, h0⟩
      apply Subtype.ext; apply Subtype.ext; funext x
      have hx : x = ⟨0, Nat.lt_succ_self 0⟩ := by ext; have := x.isLt; omega
      rw [hx]; exact h0
    have hcard' : (Fintype.card { f : A4 1 // f.1 ⟨0, Nat.lt_succ_self 0⟩ = j } : ℤ) = 1 := by
      exact_mod_cast hcard
    exact hcard'
  | succ k ih =>
    let e : { f : A4 (k + 2) // f.1 ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = j } ≃
        Σ i : { i : A2 // B0 i j = true },
          { g : A4 (k + 1) // g.1 ⟨k, Nat.lt_succ_self k⟩ = i.1 } :=
      { toFun := fun ⟨f, hf⟩ =>
          ⟨⟨f.1 ⟨k, by omega⟩, by rw [← hf]; exact A8 f k (by omega)⟩,
           ⟨⟨fun x => f.1 ⟨x.val, by omega⟩, fun m => A8 f m.val (by have := m.isLt; omega)⟩, rfl⟩⟩
        invFun := fun ⟨⟨i, hi⟩, ⟨g, hg⟩⟩ =>
          ⟨⟨fun x => if hx : x.val < k + 1 then g.1 ⟨x.val, hx⟩ else j, by
              intro m
              have hm : m.val + 1 < k + 2 := by have := m.isLt; omega
              by_cases hm' : m.val + 1 < k + 1
              · simp only [hm', ↓reduceDIte, show m.val < k + 1 by omega]
                exact A8 g m.val hm'
              · have hmk : m.val = k := by omega
                simp only [hmk, Nat.lt_succ_self, ↓reduceDIte, lt_irrefl]
                rw [hg]; exact hi⟩,
           by simp⟩
        left_inv := by
          rintro ⟨⟨f, hf⟩, hlast⟩
          apply Subtype.ext; apply Subtype.ext; funext x
          by_cases hx : x.val < k + 1
          · simp [hx]
          · have hxeq : x = ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ :=
              Fin.ext (by dsimp; have := x.isLt; omega)
            rw [hxeq]
            simp only [lt_irrefl, ↓reduceDIte]
            exact hlast.symm
        right_inv := by
          rintro ⟨⟨i, hi⟩, ⟨⟨g, hg⟩, hglast⟩⟩
          dsimp only at hglast ⊢
          refine D8
            (fun (i : { i : A2 // B0 i j = true }) (g : A4 (k + 1)) =>
              g.1 ⟨k, Nat.lt_succ_self k⟩ = i.1) ?_ ?_
          · exact Subtype.ext (by dsimp only; rw [dif_pos (Nat.lt_succ_self k)]; exact hglast)
          · apply Subtype.ext; funext x; exact dif_pos x.isLt }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    push_cast
    simp_rw [ih]
    change (∑ i : { i : A2 // B0 i j = true }, A0 k i.1) =
      ∑ i : A2, if B0 i j = true then A0 k i else 0
    rw [← Finset.sum_filter]
    refine (Finset.sum_subtype (Finset.univ.filter (fun i : A2 => B0 i j = true))
      (fun i => by simp) (fun i => A0 k i)).symm

/-- `id(0) = 1`, and `id(k + 1) = ∑ j, A0 k j`. -/
lemma C2 : (A1 0 false false : ℤ) = 1 := by
  classical
  letI : Fintype (A4 0) := Subtype.fintype _
  unfold A1
  have h : Fintype.card { f : A4 0 // B1 false false f = f } = 1 := by
    refine Fintype.card_eq_one_iff.mpr ?_
    refine ⟨⟨⟨fun x => Fin.elim0 x, fun j => Fin.elim0 j⟩, by
      apply Subtype.ext; funext x; exact Fin.elim0 x⟩, ?_⟩
    rintro ⟨⟨f, _⟩, _⟩
    apply Subtype.ext; apply Subtype.ext; funext x; exact Fin.elim0 x
  exact_mod_cast h

lemma C3 (k : ℕ) :
    (A1 (k + 1) false false : ℤ) = ∑ j : A2, A0 k j := by
  classical
  letI : Fintype (A4 (k + 1)) := Subtype.fintype _
  unfold A1
  have heq : Fintype.card { f : A4 (k + 1) // B1 false false f = f } =
      Fintype.card (A4 (k + 1)) := by
    apply Fintype.card_congr
    exact
      { toFun := Subtype.val
        invFun := fun f => ⟨f, by apply Subtype.ext; funext x; rfl⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [heq]
  let e : A4 (k + 1) ≃ Σ j : A2, { f : A4 (k + 1) // f.1 ⟨k, Nat.lt_succ_self k⟩ = j } :=
    { toFun := fun f => ⟨f.1 ⟨k, Nat.lt_succ_self k⟩, ⟨f, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨j, ⟨f, rfl⟩⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  push_cast
  exact Finset.sum_congr rfl fun j _ => D1 k j

/-- Degree-4 base identity for `A0` (verified by `decide`). -/
lemma G4 :
    ∀ j : A2,
      A0 4 j - 9 * A0 3 j + 28 * A0 2 j - 33 * A0 1 j + 9 * A0 0 j = 0 := by
  decide

/-- Degree-4 linear recurrence for `A0 k` for all `k`. -/
lemma G5 (k : ℕ) :
    ∀ j : A2,
      A0 (k + 4) j - 9 * A0 (k + 3) j + 28 * A0 (k + 2) j -
        33 * A0 (k + 1) j + 9 * A0 k j = 0 := by
  induction k with
  | zero => exact G4
  | succ k ih =>
    intro j
    have hstep : step (fun i =>
        A0 (k + 4) i - 9 * A0 (k + 3) i + 28 * A0 (k + 2) i -
          33 * A0 (k + 1) i + 9 * A0 k i) j = 0 := by
      have : (fun i => A0 (k + 4) i - 9 * A0 (k + 3) i + 28 * A0 (k + 2) i -
          33 * A0 (k + 1) i + 9 * A0 k i) = fun _ => 0 := funext ih
      rw [this, J4]
    have hlin : step (fun i =>
        A0 (k + 4) i - 9 * A0 (k + 3) i + 28 * A0 (k + 2) i -
          33 * A0 (k + 1) i + 9 * A0 k i) j =
        A0 (k + 5) j - 9 * A0 (k + 4) j + 28 * A0 (k + 3) j -
          33 * A0 (k + 2) j + 9 * A0 (k + 1) j := by
      simp only [A0, step]
      have h1 : ∀ (a b c d e : A2 → ℤ),
          (∑ i : A2, if B0 i j then a i - 9 * b i + 28 * c i - 33 * d i + 9 * e i else 0) =
          (∑ i : A2, if B0 i j then a i else 0) -
          9 * (∑ i : A2, if B0 i j then b i else 0) +
          28 * (∑ i : A2, if B0 i j then c i else 0) -
          33 * (∑ i : A2, if B0 i j then d i else 0) +
          9 * (∑ i : A2, if B0 i j then e i else 0) := by
        intro a b c d e
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      exact h1 _ _ _ _ _
    linarith

lemma H3 (k : ℕ) :
    (A1 (k + 5) false false : ℤ) - 9 * A1 (k + 4) false false +
      28 * A1 (k + 3) false false - 33 * A1 (k + 2) false false +
      9 * A1 (k + 1) false false = 0 := by
  simp only [C3]
  calc
    (∑ j : A2, A0 (k + 4) j) - 9 * (∑ j : A2, A0 (k + 3) j) +
        28 * (∑ j : A2, A0 (k + 2) j) - 33 * (∑ j : A2, A0 (k + 1) j) +
        9 * (∑ j : A2, A0 k j)
      = ∑ j : A2, (A0 (k + 4) j - 9 * A0 (k + 3) j + 28 * A0 (k + 2) j -
          33 * A0 (k + 1) j + 9 * A0 k j) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    _ = 0 := Finset.sum_eq_zero fun j _ => G5 k j

/-- Initial values of `id(n)` for `n = 1, 2, 3, 4`. -/
lemma E1 : (A1 1 false false : ℤ) = 12 := by rw [C3 0]; decide
lemma F1 : (A1 2 false false : ℤ) = 79 := by rw [C3 1]; decide
lemma G0 : (A1 3 false false : ℤ) = 408 := by rw [C3 2]; decide
lemma I1 : (A1 4 false false : ℤ) = 1847 := by rw [C3 3]; decide

/-! ### Vertical reflection count: `V(n) = n + 1` -/

def D5 : A2 := ⟨((0, 0), (1, 0)), by decide⟩
def D2 : A2 := ⟨((0, 1), (1, 1)), by decide⟩

lemma C4 :
    ∀ s : A2, B5 s = s ↔ s = D5 ∨ s = D2 := by decide

lemma H7 : B0 D5 D5 = true := by decide
lemma H6 : B0 D5 D2 = true := by decide
lemma H4 : B0 D2 D2 = true := by decide
lemma H5 : B0 D2 D5 = false := by decide

lemma G2 (n : ℕ) : (A1 n true false : ℤ) = n + 1 := by
  classical
  letI : Fintype (A4 n) := Subtype.fintype _
  unfold A1
  let toF (k : Fin (n + 1)) : { f : A4 n // B1 true false f = f } :=
    ⟨⟨fun j => if j.val < k.val then D5 else D2, by
        intro j
        by_cases h1 : j.val < k.val <;> by_cases h2 : j.val + 1 < k.val
        · simp [h1, h2, H7]
        · simp [h1, h2, H6]
        · omega
        · simp [h1, h2, H4]⟩,
     by
      apply Subtype.ext; funext j
      dsimp [B1, A7]
      split_ifs
      · exact (C4 D5).mpr (Or.inl rfl)
      · exact (C4 D2).mpr (Or.inr rfl)⟩
  have hbij : Function.Bijective toF := by
    constructor
    · intro k1 k2 h
      have h' : ∀ j : Fin n, (if j.val < k1.val then D5 else D2) =
          (if j.val < k2.val then D5 else D2) :=
        fun j => congrArg (fun x => x.1.1 j) h
      have hne : D5 ≠ D2 := by decide
      ext
      by_contra hneq
      rcases lt_or_gt_of_ne hneq with hlt | hgt
      · have hj := h' ⟨k1.val, by have := k2.isLt; omega⟩
        simp [lt_irrefl, hlt, hne.symm] at hj
      · have hj := h' ⟨k2.val, by have := k1.isLt; omega⟩
        simp [lt_irrefl, hgt, hne] at hj
    · rintro ⟨⟨f, hf⟩, hfix⟩
      have hfv : ∀ j : Fin n, f j = D5 ∨ f j = D2 := fun j =>
        (C4 (f j)).mp (by
          have := congrArg (fun x : A4 n => x.1 j) hfix
          simpa [B1, A7] using this)
      have hmono : ∀ (i j : Fin n), i.val ≤ j.val → f i = D2 → f j = D2 := by
        intro i j hij hi
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
        induction d generalizing j with
        | zero =>
          have : i = j := Fin.ext (by omega)
          rw [← this]; exact hi
        | succ d ih =>
          have hjlt := j.isLt
          have hjprev : i.val + d < n := by omega
          have hprev := ih ⟨i.val + d, hjprev⟩ (by dsimp; omega) (by dsimp)
          have hcomp : B0 (f ⟨i.val + d, hjprev⟩) (f ⟨i.val + d + 1, by omega⟩) = true :=
            A8 ⟨f, hf⟩ (i.val + d) (by omega)
          have hjeq : (⟨i.val + d + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
          rw [hprev, hjeq] at hcomp
          rcases hfv j with h0 | h1
          · rw [h0, H5] at hcomp; exact absurd hcomp (by decide)
          · exact h1
      let S := Finset.univ.filter (fun j : Fin n => f j = D5)
      refine ⟨⟨S.card, Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S)⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext; funext j
      dsimp [toF]
      have hiff : ∀ x : Fin n, x ∈ S ↔ x.val < S.card := by
        have hdown : ∀ (x y : Fin n), x.val ≤ y.val → y ∈ S → x ∈ S := by
          intro x y hxy hy
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          rcases hfv x with h0 | h1
          · exact h0
          · have := hmono x y hxy h1
            rw [this] at hy; exact absurd hy (by decide)
        intro x
        constructor
        · intro hx
          have hsub : Finset.univ.filter (fun y : Fin n => y.val ≤ x.val) ⊆ S := by
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            exact hdown y x hy hx
          have hle := Finset.card_le_card hsub
          have hcardL : (Finset.univ.filter (fun y : Fin n => y.val ≤ x.val)).card = x.val + 1 := by
            have heq : (Finset.univ.filter (fun y : Fin n => y.val ≤ x.val)).image Fin.val =
                Finset.range (x.val + 1) := by
              ext m
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range]
              constructor
              · rintro ⟨y, hy, rfl⟩; omega
              · intro hm; exact ⟨⟨m, by have := x.isLt; omega⟩, by dsimp; omega, rfl⟩
            rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
          omega
        · intro hlt
          by_contra hx
          have hsub : S ⊆ Finset.univ.filter (fun y : Fin n => y.val < x.val) := by
            intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_contra hge
            exact hx (hdown x y (by omega) hy)
          have hle := Finset.card_le_card hsub
          have hcardL : (Finset.univ.filter (fun y : Fin n => y.val < x.val)).card = x.val := by
            have heq : (Finset.univ.filter (fun y : Fin n => y.val < x.val)).image Fin.val =
                Finset.range x.val := by
              ext m
              simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_range]
              constructor
              · rintro ⟨y, hy, rfl⟩; omega
              · intro hm; exact ⟨⟨m, by have := x.isLt; omega⟩, by dsimp; omega, rfl⟩
            rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
          omega
      by_cases hlt : j.val < S.card
      · simp only [hlt, ↓reduceIte]
        have hjS := (hiff j).mpr hlt
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjS
        exact hjS.symm
      · simp only [hlt, ↓reduceIte]
        have hjS : j ∉ S := fun h => hlt ((hiff j).mp h)
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hjS
        rcases hfv j with h0 | h1
        · exact absurd h0 hjS
        · exact h1.symm
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_fin] at hcard
  exact_mod_cast hcard.symm

/-! ### Horizontal reflection count: `H(2m) = 3^m`, `H(2m+1) = 0` -/

def F5 (s : A2) : Bool := B0 s (B2 s)

lemma G1 : ∀ s : A2, B2 s ≠ s := by decide
lemma I2 : ∀ s1 s2 : A2, B0 s1 s2 = true → F5 s2 = true → F5 s1 = true := by
  decide
lemma F8 : ∀ s1 s2 : A2, F5 s1 = true → F5 s2 = true → B0 s1 s2 = true := by
  decide
lemma I6 : Fintype.card { s : A2 // F5 s = true } = 3 := by decide

lemma E5 (m : ℕ) : (A1 (2 * m + 1) false true : ℤ) = 0 := by
  classical
  letI : Fintype (A4 (2 * m + 1)) := Subtype.fintype _
  unfold A1
  have hemp : IsEmpty { f : A4 (2 * m + 1) // B1 false true f = f } := by
    refine ⟨fun ⟨f, hf⟩ => ?_⟩
    let mid : Fin (2 * m + 1) := ⟨m, by omega⟩
    have hmid : mid.rev = mid := by ext; simp [mid, Fin.rev]; omega
    have h := congrArg (fun x : A4 (2 * m + 1) => x.1 mid) hf
    simp only [B1, A7, Bool.false_eq_true, ↓reduceIte, hmid] at h
    exact G1 (f.1 mid) h
  have h0 : Fintype.card { f : A4 (2 * m + 1) // B1 false true f = f } = 0 :=
    Fintype.card_eq_zero
  exact_mod_cast h0

lemma E2 (m : ℕ) : (A1 (2 * m) false true : ℤ) = 3 ^ m := by
  classical
  letI : Fintype (A4 (2 * m)) := Subtype.fintype _
  unfold A1
  let toF (g : Fin m → { s : A2 // F5 s = true }) :
      { f : A4 (2 * m) // B1 false true f = f } :=
    ⟨⟨fun j => if hj : j.val < m then (g ⟨j.val, hj⟩).1
               else B2 (g ⟨2 * m - 1 - j.val, by have := j.isLt; omega⟩).1, by
        intro jFin
        have hj : jFin.val + 1 < 2 * m := by have := jFin.isLt; omega
        by_cases h1 : jFin.val + 1 < m
        · have h0 : jFin.val < m := by omega
          simp only [h0, h1, ↓reduceDIte]
          exact F8 _ _ (g ⟨jFin.val, h0⟩).2 (g ⟨jFin.val + 1, h1⟩).2
        · by_cases h0 : jFin.val < m
          · have hidx : 2 * m - 1 - (jFin.val + 1) = jFin.val := by omega
            simp only [h0, h1, ↓reduceDIte]
            have hfin : (⟨2 * m - 1 - (jFin.val + 1), by omega⟩ : Fin m) = ⟨jFin.val, h0⟩ :=
              Fin.ext hidx
            rw [hfin]
            exact (g ⟨jFin.val, h0⟩).2
          · simp only [h0, h1, ↓reduceDIte]
            rw [G7]
            exact F8 _ _
              (g ⟨2 * m - 1 - (jFin.val + 1), by omega⟩).2 (g ⟨2 * m - 1 - jFin.val, by omega⟩).2⟩,
     by
      apply Subtype.ext; funext j
      dsimp [B1, A7, Fin.rev]
      have hjlt := j.isLt
      by_cases hj : j.val < m
      · have hrev : ¬ (2 * m - (j.val + 1) < m) := by omega
        simp only [hj, hrev, ↓reduceDIte, F3]
        exact congrArg (fun k => (g k).1) (Fin.ext (by dsimp; omega))
      · have hrev : 2 * m - (j.val + 1) < m := by omega
        simp only [hj, hrev, ↓reduceDIte]
        exact congrArg (fun k => B2 (g k).1) (Fin.ext (by dsimp; omega))⟩
  have hbij : Function.Bijective toF := by
    constructor
    · intro g1 g2 h
      funext k
      have hk := congrArg (fun x => x.1.1 ⟨k.val, by have := k.isLt; omega⟩) h
      dsimp [toF] at hk
      simp only [k.isLt, ↓reduceDIte] at hk
      exact Subtype.ext hk
    · rintro ⟨⟨f, hf⟩, hfix⟩
      have hsym : ∀ j : Fin (2 * m), B2 (f j.rev) = f j := fun j => by
        simpa [B1, A7] using congrArg (fun x : A4 (2 * m) => x.1 j) hfix
      have hall : ∀ (k : ℕ) (hk : k < m), F5 (f ⟨k, by omega⟩) = true := by
        intro k hk
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_sub_one_of_lt hk)
        induction d generalizing k with
        | zero =>
          have hrev : (⟨k + 1, by omega⟩ : Fin (2 * m)).rev = ⟨k, by omega⟩ := by
            ext; simp [Fin.rev]; omega
          have hmid : B0 (f ⟨k, by omega⟩) (f ⟨k + 1, by omega⟩) = true :=
            A8 ⟨f, hf⟩ k (by omega)
          have heq : f ⟨k + 1, by omega⟩ = B2 (f ⟨k, by omega⟩) := by
            rw [← hsym ⟨k + 1, by omega⟩, hrev]
          rw [heq] at hmid
          exact hmid
        | succ d ih =>
          have hnext := ih (k + 1) (by omega) (by omega)
          exact I2 _ _ (A8 ⟨f, hf⟩ k (by omega)) hnext
      refine ⟨fun k => ⟨f ⟨k.val, by have := k.isLt; omega⟩, hall k.val k.isLt⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext; funext j
      dsimp [toF]
      by_cases hj : j.val < m
      · simp [hj]
      · simp only [hj, ↓reduceDIte]
        have hrev : j.rev = ⟨2 * m - 1 - j.val, by have := j.isLt; omega⟩ := by
          ext; simp [Fin.rev]; omega
        rw [← hrev, hsym j]
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_fun, I6, Fintype.card_fin] at hcard
  exact_mod_cast hcard.symm

/-! ### 180-degree rotation count `R(n)` and its recurrence `(1 - 3x^2)(1 - x - x^2)` -/

def F4 (s : A2) : Bool := decide (A7 true true s = s)
def F9 (s : A2) : Bool := B0 s (A7 true true s)
def E7 (s : A2) : ℤ := if F4 s then 1 else 0
def D7 (s : A2) : ℤ := if F9 s then 1 else 0

lemma C5 : (A1 0 true true : ℤ) = 1 := by
  classical
  letI : Fintype (A4 0) := Subtype.fintype _
  unfold A1
  have h : Fintype.card { f : A4 0 // B1 true true f = f } = 1 := by
    refine Fintype.card_eq_one_iff.mpr ?_
    refine ⟨⟨⟨fun x => Fin.elim0 x, fun j => Fin.elim0 j⟩, by
      apply Subtype.ext; funext x; exact Fin.elim0 x⟩, ?_⟩
    rintro ⟨⟨f, _⟩, _⟩
    apply Subtype.ext; apply Subtype.ext; funext x; exact Fin.elim0 x
  exact_mod_cast h

lemma B6 (m : ℕ) :
    (A1 (2 * m + 1) true true : ℤ) = ∑ j : A2, A0 m j * E7 j := by
  classical
  letI : Fintype (A4 (2 * m + 1)) := Subtype.fintype _
  unfold A1
  let e : { f : A4 (2 * m + 1) // B1 true true f = f } ≃
      Σ j : { j : A2 // F4 j = true },
        { g : A4 (m + 1) // g.1 ⟨m, Nat.lt_succ_self m⟩ = j.1 } :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨⟨f.1 ⟨m, by omega⟩, by
            simp only [F4, decide_eq_true_eq]
            have hmid : (⟨m, by omega⟩ : Fin (2 * m + 1)).rev = ⟨m, by omega⟩ := by
              ext; simp [Fin.rev]; omega
            have h := congrArg (fun x : A4 (2 * m + 1) => x.1 ⟨m, by omega⟩) hf
            simpa [B1, hmid] using h⟩,
         ⟨⟨fun k => f.1 ⟨k.val, by omega⟩, fun j => A8 f j.val (by have := j.isLt; omega)⟩, rfl⟩⟩
      invFun := fun ⟨⟨j, hj⟩, ⟨g, hg⟩⟩ =>
        ⟨⟨fun x => if hx : x.val < m + 1 then g.1 ⟨x.val, hx⟩
                   else A7 true true (g.1 ⟨2 * m - x.val, by have := x.isLt; omega⟩), by
            intro kFin
            have hk : kFin.val + 1 < 2 * m + 1 := by have := kFin.isLt; omega
            by_cases h1 : kFin.val + 1 < m + 1
            · simp only [h1, ↓reduceDIte, show kFin.val < m + 1 by omega]
              exact A8 g kFin.val h1
            · by_cases h0 : kFin.val < m + 1
              · have hkm : kFin.val = m := by omega
                have hnot : ¬ kFin.val + 1 < m + 1 := h1
                simp only [h0, hnot, ↓reduceDIte]
                have hjfix : A7 true true j = j := by
                  simpa [F4, decide_eq_true_eq] using hj
                have hfin1 : (⟨kFin.val, h0⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
                  Fin.ext hkm
                have hfin2 : (⟨2 * m - (kFin.val + 1), by omega⟩ : Fin (m + 1)) =
                    ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hfin1, hfin2, hg]
                have hrev : B0 (A7 true true (g.1 ⟨m, Nat.lt_succ_self m⟩))
                    (A7 true true (g.1 ⟨m - 1, by omega⟩)) = true := by
                  rw [F7]
                  have hbase := A8 g (m - 1) (by omega)
                  have heq : (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
                    Fin.ext (by dsimp; omega)
                  rwa [heq] at hbase
                rw [hg, hjfix] at hrev
                exact hrev
              · simp only [h0, h1, ↓reduceDIte]
                rw [F7]
                have hbase := A8 g (2 * m - (kFin.val + 1)) (by omega)
                have heq : (⟨2 * m - (kFin.val + 1) + 1, by omega⟩ : Fin (m + 1)) =
                    ⟨2 * m - kFin.val, by omega⟩ := Fin.ext (by dsimp; omega)
                rwa [heq] at hbase⟩,
         by
          apply Subtype.ext; funext x
          dsimp [B1, Fin.rev]
          have hxlt := x.isLt
          by_cases hx : x.val < m
          · have hrev : ¬ (2 * m + 1 - (x.val + 1) < m + 1) := by omega
            have hxm : x.val < m + 1 := by omega
            simp only [hrev, hxm, ↓reduceDIte]
            rw [F0]
            simp only [Bool.xor_self, C9]
            exact congrArg g.1 (Fin.ext (by dsimp; omega))
          · by_cases hxm : x.val = m
            · have hrev : 2 * m + 1 - (x.val + 1) < m + 1 := by omega
              have hx1 : x.val < m + 1 := by omega
              simp only [hrev, hx1, ↓reduceDIte]
              have hfin : (⟨2 * m + 1 - (x.val + 1), hrev⟩ : Fin (m + 1)) =
                  ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
              have hfin2 : (⟨x.val, hx1⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hxm
              rw [hfin, hfin2, hg]
              simpa [F4, decide_eq_true_eq] using hj
            · have hrev : 2 * m + 1 - (x.val + 1) < m + 1 := by omega
              have hx1 : ¬ (x.val < m + 1) := by omega
              simp only [hrev, hx1, ↓reduceDIte]
              exact congrArg (fun k => A7 true true (g.1 k)) (Fin.ext (by dsimp; omega))⟩
      left_inv := by
        rintro ⟨⟨f, hf⟩, hfix⟩
        apply Subtype.ext; apply Subtype.ext; funext x
        have hxlt := x.isLt
        by_cases hx : x.val < m + 1
        · simp [hx]
        · simp only [hx, ↓reduceDIte]
          have h := congrArg (fun y : A4 (2 * m + 1) => y.1 x) hfix
          have hrev : x.rev = ⟨2 * m - x.val, by omega⟩ := by ext; simp [Fin.rev]
          simpa [B1, hrev] using h
      right_inv := by
        rintro ⟨⟨j, hj⟩, ⟨⟨g, hg⟩, hglast⟩⟩
        dsimp only at hglast ⊢
        refine D8
          (fun (j : { j : A2 // F4 j = true }) (g : A4 (m + 1)) =>
            g.1 ⟨m, Nat.lt_succ_self m⟩ = j.1) ?_ ?_
        · exact Subtype.ext (by dsimp only; rw [dif_pos (Nat.lt_succ_self m)]; exact hglast)
        · apply Subtype.ext; funext k; exact dif_pos k.isLt }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  push_cast
  simp_rw [D1]
  change (∑ j : { j : A2 // F4 j = true }, A0 m j.1) =
    ∑ j : A2, A0 m j * E7 j
  have h1 : (∑ j : A2, A0 m j * E7 j) =
      ∑ j ∈ Finset.univ.filter (fun j : A2 => F4 j = true), A0 m j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold E7; split_ifs <;> ring
  rw [h1]
  exact (Finset.sum_subtype (Finset.univ.filter (fun j : A2 => F4 j = true))
    (fun j => by simp) (fun j => A0 m j)).symm

lemma B3 (m : ℕ) :
    (A1 (2 * (m + 1)) true true : ℤ) = ∑ j : A2, A0 m j * D7 j := by
  classical
  letI : Fintype (A4 (2 * (m + 1))) := Subtype.fintype _
  unfold A1
  let e : { f : A4 (2 * (m + 1)) // B1 true true f = f } ≃
      Σ j : { j : A2 // F9 j = true },
        { g : A4 (m + 1) // g.1 ⟨m, Nat.lt_succ_self m⟩ = j.1 } :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨⟨f.1 ⟨m, by omega⟩, by
            have h := A8 f m (by omega)
            have hsym := congrArg (fun x : A4 (2 * (m + 1)) => x.1 ⟨m + 1, by omega⟩) hf
            have hrev : (⟨m + 1, by omega⟩ : Fin (2 * (m + 1))).rev = ⟨m, by omega⟩ := by
              ext; simp [Fin.rev]; omega
            simp only [B1, ↓reduceIte, hrev] at hsym
            rw [← hsym] at h
            exact h⟩,
         ⟨⟨fun k => f.1 ⟨k.val, by omega⟩, fun j => A8 f j.val (by have := j.isLt; omega)⟩, rfl⟩⟩
      invFun := fun ⟨⟨j, hj⟩, ⟨g, hg⟩⟩ =>
        ⟨⟨fun x => if hx : x.val < m + 1 then g.1 ⟨x.val, hx⟩
                   else A7 true true (g.1 ⟨2 * (m + 1) - 1 - x.val, by have := x.isLt; omega⟩), by
            intro kFin
            have hk : kFin.val + 1 < 2 * (m + 1) := by have := kFin.isLt; omega
            by_cases h1 : kFin.val + 1 < m + 1
            · simp only [h1, ↓reduceDIte, show kFin.val < m + 1 by omega]
              exact A8 g kFin.val h1
            · by_cases h0 : kFin.val < m + 1
              · have hkm : kFin.val = m := by omega
                have hnot : ¬ kFin.val + 1 < m + 1 := h1
                simp only [h0, hnot, ↓reduceDIte]
                have hfin1 : (⟨kFin.val, h0⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
                  Fin.ext hkm
                have hfin2 : (⟨2 * (m + 1) - 1 - (kFin.val + 1), by omega⟩ : Fin (m + 1)) =
                    ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
                rw [hfin1, hfin2, hg]
                exact hj
              · simp only [h0, h1, ↓reduceDIte]
                rw [F7]
                have hbase := A8 g (2 * (m + 1) - 1 - (kFin.val + 1)) (by omega)
                have heq : (⟨2 * (m + 1) - 1 - (kFin.val + 1) + 1, by omega⟩ : Fin (m + 1)) =
                    ⟨2 * (m + 1) - 1 - kFin.val, by omega⟩ := Fin.ext (by dsimp; omega)
                rwa [heq] at hbase⟩,
         by
          apply Subtype.ext; funext x
          dsimp [B1, Fin.rev]
          have hxlt := x.isLt
          by_cases hx : x.val < m + 1
          · have hrev : ¬ (2 * (m + 1) - (x.val + 1) < m + 1) := by omega
            simp only [hx, hrev, ↓reduceDIte]
            rw [F0]
            simp only [Bool.xor_self, C9]
            exact congrArg g.1 (Fin.ext (by dsimp; omega))
          · have hrev : 2 * (m + 1) - (x.val + 1) < m + 1 := by omega
            simp only [hx, hrev, ↓reduceDIte]
            exact congrArg (fun k => A7 true true (g.1 k)) (Fin.ext (by dsimp; omega))⟩
      left_inv := by
        rintro ⟨⟨f, hf⟩, hfix⟩
        apply Subtype.ext; apply Subtype.ext; funext x
        have hxlt := x.isLt
        by_cases hx : x.val < m + 1
        · simp [hx]
        · simp only [hx, ↓reduceDIte]
          have h := congrArg (fun y : A4 (2 * (m + 1)) => y.1 x) hfix
          have hrev : x.rev = ⟨2 * (m + 1) - 1 - x.val, by omega⟩ := by ext; simp [Fin.rev]; omega
          simpa [B1, hrev] using h
      right_inv := by
        rintro ⟨⟨j, hj⟩, ⟨⟨g, hg⟩, hglast⟩⟩
        dsimp only at hglast ⊢
        refine D8
          (fun (j : { j : A2 // F9 j = true }) (g : A4 (m + 1)) =>
            g.1 ⟨m, Nat.lt_succ_self m⟩ = j.1) ?_ ?_
        · exact Subtype.ext (by dsimp only; rw [dif_pos (Nat.lt_succ_self m)]; exact hglast)
        · apply Subtype.ext; funext k; exact dif_pos k.isLt }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  push_cast
  simp_rw [D1]
  change (∑ j : { j : A2 // F9 j = true }, A0 m j.1) =
    ∑ j : A2, A0 m j * D7 j
  have h1 : (∑ j : A2, A0 m j * D7 j) =
      ∑ j ∈ Finset.univ.filter (fun j : A2 => F9 j = true), A0 m j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold D7; split_ifs <;> ring
  rw [h1]
  exact (Finset.sum_subtype (Finset.univ.filter (fun j : A2 => F9 j = true))
    (fun j => by simp) (fun j => A0 m j)).symm

/-- Adjoint vectors for the even and odd steps of `R`'s recurrence. -/
def J7 (i : A2) : ℤ :=
  rstep (rstep D7) i - rstep (rstep E7) i - 4 * rstep D7 i +
    3 * rstep E7 i + 3 * D7 i

def G3 (i : A2) : ℤ :=
  rstep (rstep E7) i - rstep D7 i - 4 * rstep E7 i +
    3 * D7 i + 3 * E7 i

lemma I0 : ∀ i : A2, J7 i = 0 := by decide

lemma J2 : (∑ i : A2, A0 0 i * G3 i) = 0 := by decide
lemma J1 : (∑ i : A2, A0 1 i * G3 i) = 0 := by decide
lemma J0 : (∑ i : A2, A0 2 i * G3 i) = 0 := by decide
lemma I9 : (∑ i : A2, A0 3 i * G3 i) = 0 := by decide

lemma I4 (k : ℕ) : (∑ i : A2, A0 k i * G3 i) = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact J2
    | 1 => exact J1
    | 2 => exact J0
    | 3 => exact I9
    | m + 4 =>
      have hrec : (∑ i : A2, (A0 (m + 4) i - 9 * A0 (m + 3) i +
          28 * A0 (m + 2) i - 33 * A0 (m + 1) i + 9 * A0 m i) * G3 i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [G5 m i, zero_mul]
      have hexp : (∑ i : A2, (A0 (m + 4) i - 9 * A0 (m + 3) i +
          28 * A0 (m + 2) i - 33 * A0 (m + 1) i + 9 * A0 m i) * G3 i) =
          (∑ i : A2, A0 (m + 4) i * G3 i) -
          9 * (∑ i : A2, A0 (m + 3) i * G3 i) +
          28 * (∑ i : A2, A0 (m + 2) i * G3 i) -
          33 * (∑ i : A2, A0 (m + 1) i * G3 i) +
          9 * (∑ i : A2, A0 m i * G3 i) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, ih (m + 3) (by omega), ih (m + 2) (by omega),
          ih (m + 1) (by omega), ih m (by omega)] at hrec
      linarith

/-- Initial values of `R(n)` for `n = 1, 2, 3, 4`. -/
lemma E3 : (A1 1 true true : ℤ) = 2 := by rw [B6 0]; decide
lemma F6 : (A1 2 true true : ℤ) = 7 := by rw [B3 0]; decide
lemma G6 : (A1 3 true true : ℤ) = 12 := by rw [B6 1]; decide
lemma I3 : (A1 4 true true : ℤ) = 31 := by rw [B3 1]; decide

/-- Recurrence for `R(n)` for all `n ≥ 4`. -/
lemma H9 (n : ℕ) (hn : 4 ≤ n) :
    (A1 n true true : ℤ) - A1 (n - 1) true true -
      4 * A1 (n - 2) true true + 3 * A1 (n - 3) true true +
      3 * A1 (n - 4) true true = 0 := by
  by_cases h4 : n = 4
  · subst h4
    rw [I3, G6, F6, E3, C5]
    norm_num
  · rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm3 : 3 ≤ m := by omega
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      have h1 : n - 1 = 2 * (k + 2) + 1 := by omega
      have h2 : n - 2 = 2 * (k + 2) := by omega
      have h3 : n - 3 = 2 * (k + 1) + 1 := by omega
      have h4' : n - 4 = 2 * (k + 1) := by omega
      have hn6 : n = 2 * (k + 3) := by omega
      rw [h1, h2, h3, h4', hn6, B3 (k + 2), B6 (k + 2),
          B3 (k + 1), B6 (k + 1), B3 k]
      simp only [A0, E0]
      calc
        (∑ i : A2, A0 k i * rstep (rstep D7) i) -
            (∑ i : A2, A0 k i * rstep (rstep E7) i) -
            4 * (∑ i : A2, A0 k i * rstep D7 i) +
            3 * (∑ i : A2, A0 k i * rstep E7 i) +
            3 * (∑ i : A2, A0 k i * D7 i)
          = ∑ i : A2, A0 k i * J7 i := by
              simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by unfold J7; ring
        _ = 0 := Finset.sum_eq_zero fun i _ => by rw [I0 i, mul_zero]
    · have hm2 : 2 ≤ m := by omega
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      have h1 : n - 1 = 2 * (k + 2) := by omega
      have h2 : n - 2 = 2 * (k + 1) + 1 := by omega
      have h3 : n - 3 = 2 * (k + 1) := by omega
      have h4' : n - 4 = 2 * k + 1 := by omega
      have hn5 : n = 2 * (k + 2) + 1 := by omega
      rw [h1, h2, h3, h4', hn5, B6 (k + 2), B3 (k + 1),
          B6 (k + 1), B3 k, B6 k]
      simp only [A0, E0]
      calc
        (∑ i : A2, A0 k i * rstep (rstep E7) i) -
            (∑ i : A2, A0 k i * rstep D7 i) -
            4 * (∑ i : A2, A0 k i * rstep E7 i) +
            3 * (∑ i : A2, A0 k i * D7 i) +
            3 * (∑ i : A2, A0 k i * E7 i)
          = ∑ i : A2, A0 k i * G3 i := by
              simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by unfold G3; ring
        _ = 0 := I4 k

/-! ## Section 5: Formal power series identities and Colin Barker's conjectures -/

open PowerSeries

private lemma C6 (f : PowerSeries ℤ) (k n : ℕ) :
    coeff n (f * X ^ k) = if k ≤ n then coeff (n - k) f else 0 := by
  rw [coeff_mul]
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte]
    rw [Finset.sum_eq_single (n - k, k)]
    · simp [coeff_X_pow]
    · rintro ⟨a, b⟩ hab hne
      rw [coeff_X_pow]
      have hbk : b ≠ k := by
        intro hb
        apply hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        ext <;> dsimp <;> omega
      simp [hbk]
    · intro hnot
      exfalso; apply hnot
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
  · simp only [hkn, ↓reduceIte]
    refine Finset.sum_eq_zero ?_
    rintro ⟨a, b⟩ hab
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [coeff_X_pow, if_neg (by omega), mul_zero]

private lemma J5 :
    PowerSeries.mk (fun n => (A1 n false false : ℤ)) *
      ((1 - 3 * (X : PowerSeries ℤ)) ^ 2 * (1 - 3 * X + X ^ 2)) =
    1 + 3 * X - X ^ 2 := by
  let S : PowerSeries ℤ := PowerSeries.mk (fun n => (A1 n false false : ℤ))
  have hexp :
      S * ((1 - 3 * (X : PowerSeries ℤ)) ^ 2 * (1 - 3 * X + X ^ 2)) =
      S - C 9 * (S * X ^ 1) + C 28 * (S * X ^ 2) - C 33 * (S * X ^ 3) + C 9 * (S * X ^ 4) := by
    simp only [map_ofNat]; ring
  have hrhs : (1 : PowerSeries ℤ) + 3 * X - X ^ 2 = 1 + C 3 * X ^ 1 - X ^ 2 := by
    simp only [map_ofNat]; ring
  rw [show PowerSeries.mk (fun n => (A1 n false false : ℤ)) = S from rfl, hexp, hrhs]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, C6, coeff_one, coeff_X_pow, S, coeff_mk]
  match n with
  | 0 => simp [C2]
  | 1 => simp [C2, E1]
  | 2 => simp [C2, E1, F1]
  | 3 => simp [C2, E1, F1, G0]
  | 4 => simp [C2, E1, F1, G0, I1]
  | k + 5 =>
    have hrec := H3 k
    simp only [show 1 ≤ k + 5 by omega, show 2 ≤ k + 5 by omega, show 3 ≤ k + 5 by omega,
      show 4 ≤ k + 5 by omega, ↓reduceIte, show k + 5 ≠ 0 by omega, show k + 5 ≠ 1 by omega,
      show k + 5 ≠ 2 by omega, mul_zero, add_zero, sub_zero]
    have h1 : k + 5 - 1 = k + 4 := by omega
    have h2 : k + 5 - 2 = k + 3 := by omega
    have h3 : k + 5 - 3 = k + 2 := by omega
    have h4 : k + 5 - 4 = k + 1 := by omega
    rw [h1, h2, h3, h4]
    linarith

private lemma J8 :
    PowerSeries.mk (fun n => (A1 n true false : ℤ)) * (1 - (X : PowerSeries ℤ)) ^ 2 = 1 := by
  let S : PowerSeries ℤ := PowerSeries.mk (fun n => (A1 n true false : ℤ))
  have hexp : S * (1 - (X : PowerSeries ℤ)) ^ 2 = S - C 2 * (S * X ^ 1) + S * X ^ 2 := by
    simp only [map_ofNat]; ring
  rw [show PowerSeries.mk (fun n => (A1 n true false : ℤ)) = S from rfl, hexp]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, C6, coeff_one, S, coeff_mk]
  match n with
  | 0 => simp [G2]
  | 1 => simp [G2]
  | k + 2 =>
    simp only [show 1 ≤ k + 2 by omega, show 2 ≤ k + 2 by omega, ↓reduceIte,
      show k + 2 ≠ 0 by omega, G2]
    have h1 : k + 2 - 1 = k + 1 := by omega
    have h2 : k + 2 - 2 = k := by omega
    rw [h1, h2]
    push_cast; ring

private lemma K0 :
    PowerSeries.mk (fun n => (A1 n false true : ℤ)) * (1 - 3 * (X : PowerSeries ℤ) ^ 2) = 1 := by
  let S : PowerSeries ℤ := PowerSeries.mk (fun n => (A1 n false true : ℤ))
  have hexp : S * (1 - 3 * (X : PowerSeries ℤ) ^ 2) = S - C 3 * (S * X ^ 2) := by
    simp only [map_ofNat]; ring
  rw [show PowerSeries.mk (fun n => (A1 n false true : ℤ)) = S from rfl, hexp]
  ext n
  simp only [map_sub, coeff_C_mul, C6, coeff_one, S, coeff_mk]
  match n with
  | 0 => simp [E2 0]
  | 1 => simp [E5 0]
  | k + 2 =>
    simp only [show 2 ≤ k + 2 by omega, ↓reduceIte, show k + 2 ≠ 0 by omega,
      show k + 2 - 2 = k by omega]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2 : m + m + 2 = 2 * (m + 1) := by omega
      have h0 : m + m = 2 * m := by omega
      rw [h2, h0, E2 (m + 1), E2 m]
      ring
    · have h2 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by omega
      rw [h2, E5 (m + 1), E5 m]
      ring

private lemma J9 :
    PowerSeries.mk (fun n => (A1 n true true : ℤ)) *
      ((1 - 3 * (X : PowerSeries ℤ) ^ 2) * (1 - X - X ^ 2)) =
    1 + X + X ^ 2 := by
  let S : PowerSeries ℤ := PowerSeries.mk (fun n => (A1 n true true : ℤ))
  have hexp :
      S * ((1 - 3 * (X : PowerSeries ℤ) ^ 2) * (1 - X - X ^ 2)) =
      S - S * X ^ 1 - C 4 * (S * X ^ 2) + C 3 * (S * X ^ 3) + C 3 * (S * X ^ 4) := by
    simp only [map_ofNat]; ring
  have hrhs : (1 : PowerSeries ℤ) + X + X ^ 2 = 1 + X ^ 1 + X ^ 2 := by ring
  rw [show PowerSeries.mk (fun n => (A1 n true true : ℤ)) = S from rfl, hexp, hrhs]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, C6, coeff_one, coeff_X_pow, S, coeff_mk]
  match n with
  | 0 => simp [C5]
  | 1 => simp [C5, E3]
  | 2 => simp [C5, E3, F6]
  | 3 => simp [C5, E3, F6, G6]
  | k + 4 =>
    have hrec := H9 (k + 4) (by omega)
    simp only [show 1 ≤ k + 4 by omega, show 2 ≤ k + 4 by omega, show 3 ≤ k + 4 by omega,
      show 4 ≤ k + 4 by omega, ↓reduceIte, show k + 4 ≠ 0 by omega, show k + 4 ≠ 1 by omega,
      show k + 4 ≠ 2 by omega, add_zero]
    linarith

private lemma I7 :
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - (X : PowerSeries ℤ)) ^ 2 * (1 - 3 * X) ^ 2 *
        (1 - 3 * X + X ^ 2) * (1 - X - X ^ 2) * (1 - 3 * X ^ 2)) =
    (1 - 2 * X) *
      (1 - 6 * X + 17 * X ^ 2 - 18 * X ^ 3 - 2 * X ^ 4 + 7 * X ^ 5 + 6 * X ^ 6 - 3 * X ^ 7) := by
  let S_a : PowerSeries ℤ := PowerSeries.mk (fun n => (a n : ℤ))
  let S_id : PowerSeries ℤ := PowerSeries.mk (fun n => (A1 n false false : ℤ))
  let S_V : PowerSeries ℤ := PowerSeries.mk (fun n => (A1 n true false : ℤ))
  let S_H : PowerSeries ℤ := PowerSeries.mk (fun n => (A1 n false true : ℤ))
  let S_R : PowerSeries ℤ := PowerSeries.mk (fun n => (A1 n true true : ℤ))
  have hsum : C 4 * S_a = S_id + S_V + S_H + S_R := by
    ext n
    simp only [S_a, S_id, S_V, S_H, S_R, map_add, coeff_C_mul, coeff_mk]
    have hb : ((4 * a n : ℕ) : ℤ) =
        ((A1 n false false + A1 n true false +
          A1 n false true + A1 n true true : ℕ) : ℤ) :=
      congrArg Nat.cast (G8 n)
    push_cast at hb
    exact hb
  let D : PowerSeries ℤ :=
    (1 - X) ^ 2 * (1 - 3 * X) ^ 2 * (1 - 3 * X + X ^ 2) * (1 - X - X ^ 2) * (1 - 3 * X ^ 2)
  let N : PowerSeries ℤ :=
    (1 - 2 * X) *
      (1 - 6 * X + 17 * X ^ 2 - 18 * X ^ 3 - 2 * X ^ 4 + 7 * X ^ 5 + 6 * X ^ 6 - 3 * X ^ 7)
  have h4mul : C 4 * (S_a * D) = C 4 * N := by
    calc
      C 4 * (S_a * D) = (C 4 * S_a) * D := by ring
      _ = (S_id + S_V + S_H + S_R) * D := by rw [hsum]
      _ = (S_id * ((1 - 3 * X) ^ 2 * (1 - 3 * X + X ^ 2))) *
            ((1 - X) ^ 2 * (1 - X - X ^ 2) * (1 - 3 * X ^ 2)) +
          (S_V * (1 - X) ^ 2) *
            ((1 - 3 * X) ^ 2 * (1 - 3 * X + X ^ 2) * (1 - X - X ^ 2) * (1 - 3 * X ^ 2)) +
          (S_H * (1 - 3 * X ^ 2)) *
            ((1 - X) ^ 2 * (1 - 3 * X) ^ 2 * (1 - 3 * X + X ^ 2) * (1 - X - X ^ 2)) +
          (S_R * ((1 - 3 * X ^ 2) * (1 - X - X ^ 2))) *
            ((1 - X) ^ 2 * (1 - 3 * X) ^ 2 * (1 - 3 * X + X ^ 2)) := by
              dsimp [D]; ring
      _ = (1 + 3 * X - X ^ 2) * ((1 - X) ^ 2 * (1 - X - X ^ 2) * (1 - 3 * X ^ 2)) +
          1 * ((1 - 3 * X) ^ 2 * (1 - 3 * X + X ^ 2) * (1 - X - X ^ 2) * (1 - 3 * X ^ 2)) +
          1 * ((1 - X) ^ 2 * (1 - 3 * X) ^ 2 * (1 - 3 * X + X ^ 2) * (1 - X - X ^ 2)) +
          (1 + X + X ^ 2) * ((1 - X) ^ 2 * (1 - 3 * X) ^ 2 * (1 - 3 * X + X ^ 2)) := by
            rw [J5, J8, K0, J9]
      _ = C 4 * N := by dsimp [N]; simp only [map_ofNat]; ring
  ext n
  have h := congrArg (coeff n) h4mul
  simp only [coeff_C_mul] at h
  dsimp [S_a, D, N] at h
  linarith

private lemma I8 :
    ∀ n : ℕ, 9 < n →
      (a n : ℤ) = 12 * a (n - 1) - 54 * a (n - 2) + 98 * a (n - 3) + 17 * a (n - 4) -
        346 * a (n - 5) + 505 * a (n - 6) - 210 * a (n - 7) - 120 * a (n - 8) +
        126 * a (n - 9) - 27 * a (n - 10) := by
  intro n hn
  let S : PowerSeries ℤ := PowerSeries.mk (fun k => (a k : ℤ))
  have hL :
      S * ((1 - (X : PowerSeries ℤ)) ^ 2 * (1 - 3 * X) ^ 2 *
        (1 - 3 * X + X ^ 2) * (1 - X - X ^ 2) * (1 - 3 * X ^ 2)) =
      S - C 12 * (S * X ^ 1) + C 54 * (S * X ^ 2) - C 98 * (S * X ^ 3) - C 17 * (S * X ^ 4) +
        C 346 * (S * X ^ 5) - C 505 * (S * X ^ 6) + C 210 * (S * X ^ 7) + C 120 * (S * X ^ 8) -
        C 126 * (S * X ^ 9) + C 27 * (S * X ^ 10) := by
    simp only [map_ofNat]; ring
  have hR : (1 - 2 * (X : PowerSeries ℤ)) *
        (1 - 6 * X + 17 * X ^ 2 - 18 * X ^ 3 - 2 * X ^ 4 + 7 * X ^ 5 + 6 * X ^ 6 - 3 * X ^ 7) =
      1 - C 8 * X ^ 1 + C 29 * X ^ 2 - C 52 * X ^ 3 + C 34 * X ^ 4 + C 11 * X ^ 5 -
        C 8 * X ^ 6 - C 15 * X ^ 7 + C 6 * X ^ 8 := by
    simp only [map_ofNat]; ring
  have hgf := I7
  change S * _ = _ at hgf
  rw [hL, hR] at hgf
  have hc := congrArg (coeff n) hgf
  simp only [map_add, map_sub, coeff_C_mul, C6, coeff_one, coeff_X_pow, S, coeff_mk] at hc
  simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
    show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega,
    show n ≠ 8 by omega, show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
    show 4 ≤ n by omega, show 5 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega,
    show 8 ≤ n by omega, show 9 ≤ n by omega, show 10 ≤ n by omega,
    ↓reduceIte, mul_zero, add_zero, sub_zero] at hc
  linarith

end OMA.P_oeis_a321614

theorem OMA.solution : type_of% @OMA.S_oeis_a321614.main :=
  ⟨OMA.P_oeis_a321614.I7, OMA.P_oeis_a321614.I8⟩

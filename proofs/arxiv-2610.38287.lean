import OMAStatements.S_arxiv_2610_38287

open scoped BigOperators

namespace OMA.P_arxiv_2610_38287

open OMA.S_arxiv_2610_38287

/-! ### Section 1: Arithmetic of `roundedMidpoint` and `WithTop ℝ` helpers -/

private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

private lemma roundedMidpoint_eq_cases (wantOdd : Bool) (s : ℤ) :
    (s % 2 = 0 → roundedMidpoint wantOdd s = s / 2) ∧
    (s % 2 = 1 → (s / 2) % 2 = (if wantOdd then 1 else 0) → roundedMidpoint wantOdd s = s / 2) ∧
    (s % 2 = 1 → (s / 2) % 2 ≠ (if wantOdd then 1 else 0) → roundedMidpoint wantOdd s = s / 2 + 1) := by
  cases wantOdd
  · refine ⟨fun h => by simp [roundedMidpoint, h], fun h1 h2 => by simp [roundedMidpoint, h1, h2],
      fun h1 h2 => ?_⟩
    have h2' : (s / 2) % 2 = 1 := by simp at h2; omega
    simp [roundedMidpoint, h1, h2']
  · refine ⟨fun h => by simp [roundedMidpoint, h], fun h1 h2 => by simp [roundedMidpoint, h1, h2],
      fun h1 h2 => ?_⟩
    have h2' : (s / 2) % 2 = 0 := by simp at h2; omega
    simp [roundedMidpoint, h1, h2']

private lemma roundedMidpoint_true_spec (s : ℤ) :
    (s % 2 = 0 ∧ roundedMidpoint true s = s / 2) ∨
    (s % 2 = 1 ∧ (s / 2) % 2 = 1 ∧ roundedMidpoint true s = s / 2) ∨
    (s % 2 = 1 ∧ (s / 2) % 2 = 0 ∧ roundedMidpoint true s = s / 2 + 1) := by
  have h := roundedMidpoint_eq_cases true s
  by_cases h0 : s % 2 = 0
  · left; exact ⟨h0, h.1 h0⟩
  · have h1 : s % 2 = 1 := by omega
    by_cases h2 : (s / 2) % 2 = 1
    · right; left; exact ⟨h1, h2, h.2.1 h1 (by simpa using h2)⟩
    · right; right; exact ⟨h1, by omega, h.2.2 h1 (by simpa using h2)⟩

private lemma roundedMidpoint_false_spec (s : ℤ) :
    (s % 2 = 0 ∧ roundedMidpoint false s = s / 2) ∨
    (s % 2 = 1 ∧ (s / 2) % 2 = 0 ∧ roundedMidpoint false s = s / 2) ∨
    (s % 2 = 1 ∧ (s / 2) % 2 = 1 ∧ roundedMidpoint false s = s / 2 + 1) := by
  have h := roundedMidpoint_eq_cases false s
  by_cases h0 : s % 2 = 0
  · left; exact ⟨h0, h.1 h0⟩
  · have h1 : s % 2 = 1 := by omega
    by_cases h2 : (s / 2) % 2 = 0
    · right; left; exact ⟨h1, h2, h.2.1 h1 (by simpa using h2)⟩
    · right; right; exact ⟨h1, by omega, h.2.2 h1 (by simpa using h2)⟩

private lemma roundedMidpoint_add (s : ℤ) :
    roundedMidpoint true s + roundedMidpoint false s = s := by
  rcases roundedMidpoint_true_spec s with ⟨h0, ht⟩ | ⟨h1, h2, ht⟩ | ⟨h1, h2, ht⟩ <;>
  rcases roundedMidpoint_false_spec s with ⟨g0, hf⟩ | ⟨g1, g2, hf⟩ | ⟨g1, g2, hf⟩ <;>
  omega

private lemma roundedMidpoint_even (b : Bool) (k : ℤ) :
    roundedMidpoint b (2 * k) = k := by
  have h := (roundedMidpoint_eq_cases b (2 * k)).1 (by omega)
  omega

private lemma roundedMidpoint_in_012 (b : Bool) (u v : ℤ)
    (hu : 0 ≤ u ∧ u ≤ 2) (hv : 0 ≤ v ∧ v ≤ 2) :
    0 ≤ roundedMidpoint b (u + v) ∧ roundedMidpoint b (u + v) ≤ 2 := by
  cases b
  · rcases roundedMidpoint_false_spec (u + v) with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega
  · rcases roundedMidpoint_true_spec (u + v) with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega

private lemma roundedMidpoint_odd_absorb (u v : ℤ)
    (hu : 0 ≤ u ∧ u ≤ 2) (hv : 0 ≤ v ∧ v ≤ 2) :
    (u = 1 ∨ v = 1 → roundedMidpoint true (u + v) = 1) ∧
    (u = 0 ∧ v = 0 → roundedMidpoint true (u + v) = 0) ∧
    (u = 2 ∧ v = 2 → roundedMidpoint true (u + v) = 2) ∧
    ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) → roundedMidpoint true (u + v) = 1) := by
  rcases roundedMidpoint_true_spec (u + v) with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> omega

private lemma roundedMidpoint_maj_eq (x y w : ℤ)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hw : w = 0 ∨ w = 1) :
    roundedMidpoint false ((x + y) + roundedMidpoint false ((x + y) + 2 * w)) =
      2 * (if x + y + w ≥ 2 then 1 else 0) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hw with rfl | rfl <;>
    simp [roundedMidpoint]

private lemma rounding_relations_scalar (x y : ℤ) :
    let z := x + y
    let a1 := roundedMidpoint true (2 * x + z)
    let a2 := roundedMidpoint false (2 * x + z)
    let b1 := roundedMidpoint true (z + 2 * y)
    let b2 := roundedMidpoint false (z + 2 * y)
    let r1 := roundedMidpoint true (a2 + b1)
    let r2 := roundedMidpoint false (a2 + b1)
    let s1 := roundedMidpoint true (a1 + b2)
    let s2 := roundedMidpoint false (a1 + b2)
    r1 = z ∧ s1 = z ∧ r2 % 2 = 0 ∧ s2 % 2 = 0 ∧ r2 + s2 = 2 * z ∧
      -2 < z - r2 ∧ z - r2 < 2 ∧ -2 < z - s2 ∧ z - s2 < 2 := by
  dsimp only
  set z := x + y
  set a1 := roundedMidpoint true (2 * x + z)
  set a2 := roundedMidpoint false (2 * x + z)
  set b1 := roundedMidpoint true (z + 2 * y)
  set b2 := roundedMidpoint false (z + 2 * y)
  have ha1 := roundedMidpoint_true_spec (2 * x + z)
  have ha2 := roundedMidpoint_false_spec (2 * x + z)
  have hb1 := roundedMidpoint_true_spec (z + 2 * y)
  have hb2 := roundedMidpoint_false_spec (z + 2 * y)
  have hr1 := roundedMidpoint_true_spec (a2 + b1)
  have hr2 := roundedMidpoint_false_spec (a2 + b1)
  have hs1 := roundedMidpoint_true_spec (a1 + b2)
  have hs2 := roundedMidpoint_false_spec (a1 + b2)
  have hab : a1 + a2 = 2 * x + z ∧ b1 + b2 = z + 2 * y :=
    ⟨roundedMidpoint_add _, roundedMidpoint_add _⟩
  by_cases hz : z % 2 = 0
  · have ha1e : a1 = (2 * x + z) / 2 := by rcases ha1 with ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
    have ha2e : a2 = (2 * x + z) / 2 := by rcases ha2 with ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
    have hb1e : b1 = (z + 2 * y) / 2 := by rcases hb1 with ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
    have hb2e : b2 = (z + 2 * y) / 2 := by rcases hb2 with ⟨_, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega
    have hsum1 : a2 + b1 = 2 * z := by omega
    have hsum2 : a1 + b2 = 2 * z := by omega
    rw [hsum1, hsum2, roundedMidpoint_even, roundedMidpoint_even]
    omega
  · have hz1 : z % 2 = 1 := by omega
    have ha_odd : a1 % 2 = 1 ∧ a2 % 2 = 0 ∧ (a1 - a2 = 1 ∨ a2 - a1 = 1) := by
      rcases ha1 with ⟨h, _⟩ | ⟨_, h2, h⟩ | ⟨_, h2, h⟩ <;>
      rcases ha2 with ⟨g, _⟩ | ⟨_, g2, g⟩ | ⟨_, g2, g⟩ <;> omega
    have hb_odd : b1 % 2 = 1 ∧ b2 % 2 = 0 ∧ (b1 - b2 = 1 ∨ b2 - b1 = 1) := by
      rcases hb1 with ⟨h, _⟩ | ⟨_, h2, h⟩ | ⟨_, h2, h⟩ <;>
      rcases hb2 with ⟨g, _⟩ | ⟨_, g2, g⟩ | ⟨_, g2, g⟩ <;> omega
    have hsum : (a2 + b1) + (a1 + b2) = 4 * z := by omega
    have hdiff : (a2 + b1) - 2 * z = 1 ∨ (a2 + b1) - 2 * z = -1 := by omega
    have hdiff2 : (a1 + b2) - 2 * z = 1 ∨ (a1 + b2) - 2 * z = -1 := by omega
    rcases hr1 with ⟨h, _⟩ | ⟨_, h2, hr1e⟩ | ⟨_, h2, hr1e⟩ <;>
    rcases hr2 with ⟨g, _⟩ | ⟨_, g2, hr2e⟩ | ⟨_, g2, hr2e⟩ <;>
    rcases hs1 with ⟨k, _⟩ | ⟨_, k2, hs1e⟩ | ⟨_, k2, hs1e⟩ <;>
    rcases hs2 with ⟨m, _⟩ | ⟨_, m2, hs2e⟩ | ⟨_, m2, hs2e⟩ <;>
    omega

private lemma quarter_cube_relations (s : ℤ) :
    let z := s / 4
    let p := roundedMidpoint true s
    let q := roundedMidpoint false s
    2 * z ≤ p ∧ p ≤ 2 * z + 2 ∧ 2 * z ≤ q ∧ q ≤ 2 * z + 2 ∧
      p + q = s ∧
      (s % 4 = 0 → p = 2 * z ∧ q = 2 * z) ∧
      (s % 4 = 1 → p = 2 * z + 1 ∧ q = 2 * z) ∧
      (s % 4 = 2 → p = 2 * z + 1 ∧ q = 2 * z + 1) ∧
      (s % 4 = 3 → p = 2 * z + 1 ∧ q = 2 * z + 2) := by
  dsimp only
  rcases roundedMidpoint_true_spec s with ⟨_, ht⟩ | ⟨_, _, ht⟩ | ⟨_, _, ht⟩ <;>
  rcases roundedMidpoint_false_spec s with ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, _, hf⟩ <;>
  omega

private lemma withTop_add_le_coe_left_ne_top {a b : WithTop ℝ} {r : ℝ}
    (h : a + b ≤ (r : WithTop ℝ)) : a ≠ ⊤ := by
  intro ha; rw [ha, WithTop.top_add] at h
  exact WithTop.coe_ne_top (top_unique h)

private lemma withTop_add_le_coe_right_ne_top {a b : WithTop ℝ} {r : ℝ}
    (h : a + b ≤ (r : WithTop ℝ)) : b ≠ ⊤ := by
  intro hb; rw [hb, WithTop.add_top] at h
  exact WithTop.coe_ne_top (top_unique h)

private noncomputable def valOf {α : Type*} (f : α → WithTop ℝ) (y : α) : ℝ :=
  match f y with
  | ⊤ => 0
  | (r : ℝ) => r

private lemma valOf_coe {α : Type*} {f : α → WithTop ℝ} {y : α} {r : ℝ}
    (h : f y = (r : WithTop ℝ)) : valOf f y = r := by
  simp [valOf, h]

private lemma coe_valOf_of_ne_top {α : Type*} {f : α → WithTop ℝ} {y : α}
    (h : f y ≠ ⊤) : (valOf f y : WithTop ℝ) = f y := by
  rcases WithTop.ne_top_iff_exists.mp h with ⟨r, hr⟩
  rw [← hr, valOf_coe hr.symm]

/-! ### Section 2: Finite-box compactness, `localValues` attainment, and `localUJ → Extendable` -/

private noncomputable def nbhd {n : ℕ} (x : RealPoint n) : Finset (LatticePoint n) := by
  classical
  exact (Fintype.piFinset fun i : Fin n => Finset.Icc ⌊x i⌋ (⌊x i⌋ + 1)).filter
    fun y => ∀ i : Fin n, |x i - (y i : ℝ)| < 1

private lemma mem_nbhd_iff {n : ℕ} {x : RealPoint n} {y : LatticePoint n} :
    y ∈ nbhd x ↔ ∀ i : Fin n, |x i - (y i : ℝ)| < 1 := by
  classical
  simp only [nbhd, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h i
  have hi := abs_lt.mp (h i)
  have hfl : (⌊x i⌋ : ℝ) ≤ x i := Int.floor_le (x i)
  have hfl1 : x i < (⌊x i⌋ : ℝ) + 1 := Int.lt_floor_add_one (x i)
  constructor
  · have : ((⌊x i⌋ - 1 : ℤ) : ℝ) < (y i : ℝ) := by push_cast; linarith
    have : ⌊x i⌋ - 1 < y i := by exact_mod_cast this
    omega
  · have : (y i : ℝ) < ((⌊x i⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
    have : y i < ⌊x i⌋ + 2 := by exact_mod_cast this
    omega

private def Feasible {n : ℕ} (B : Finset (LatticePoint n))
    (f : LatticePoint n → WithTop ℝ) (x : RealPoint n) : Set (B → ℝ) :=
  {a | (∀ y, 0 ≤ a y) ∧ (∀ y, f y.1 = ⊤ → a y = 0) ∧
    (∑ y : B, a y) = 1 ∧ (∑ y : B, a y • realPoint y.1) = x}

private lemma isCompact_feasible {n : ℕ} (B : Finset (LatticePoint n))
    (f : LatticePoint n → WithTop ℝ) (x : RealPoint n) :
    IsCompact (Feasible B f x) := by
  have hbox : IsCompact (Set.pi Set.univ fun (_ : B) => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : Feasible B f x ⊆ Set.pi Set.univ fun (_ : B) => Set.Icc (0 : ℝ) 1 := by
    intro a ha y _
    refine ⟨ha.1 y, ?_⟩
    have hle : a y ≤ ∑ z : B, a z :=
      Finset.single_le_sum (fun z _ => ha.1 z) (Finset.mem_univ y)
    linarith [ha.2.2.1]
  have hclosed : IsClosed (Feasible B f x) := by
    have h1 : IsClosed {a : B → ℝ | ∀ y, 0 ≤ a y} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun y => isClosed_le continuous_const (continuous_apply y)
    have h2 : IsClosed {a : B → ℝ | ∀ y, f y.1 = ⊤ → a y = 0} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun y => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply y) continuous_const
    have h3 : IsClosed {a : B → ℝ | (∑ y : B, a y) = 1} :=
      isClosed_eq (continuous_finsetSum _ fun y _ => continuous_apply y) continuous_const
    have h4 : IsClosed {a : B → ℝ | (∑ y : B, a y • realPoint y.1) = x} :=
      isClosed_eq
        (continuous_finsetSum _ fun y _ => (continuous_apply y).smul continuous_const)
        continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  exact hbox.of_isClosed_subset hclosed hsub

private noncomputable def linObj {n : ℕ} (B : Finset (LatticePoint n))
    (f : LatticePoint n → WithTop ℝ) (a : B → ℝ) : ℝ :=
  ∑ y : B, a y * valOf f y.1

private lemma continuous_linObj {n : ℕ} (B : Finset (LatticePoint n))
    (f : LatticePoint n → WithTop ℝ) : Continuous (linObj B f) :=
  continuous_finsetSum _ fun y _ => (continuous_apply y).mul continuous_const

private lemma finset_sum_subtype_filter {α β : Type*} [AddCommMonoid β] [DecidableEq α]
    (S : Finset α) (P : S → Prop) [DecidablePred P]
    [DecidablePred fun x => ∃ hx : x ∈ S, P ⟨x, hx⟩]
    (f : S → β) (h0 : ∀ y : S, ¬ P y → f y = 0) :
    (∑ y ∈ S.filter (fun x => ∃ hx : x ∈ S, P ⟨x, hx⟩),
      if hx : y ∈ S then f ⟨y, hx⟩ else 0) = ∑ y : S, f y := by
  rw [Finset.sum_filter, ← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hp : P y
  · simp [y.2, hp]
  · simp [y.2, hp, h0 y hp]

private lemma localValues_eq_image_feasible {n : ℕ}
    (f : LatticePoint n → WithTop ℝ) (x : RealPoint n) :
    localValues f x = linObj (nbhd x) f '' Feasible (nbhd x) f x := by
  classical
  ext r
  constructor
  · rintro ⟨supp, a, v, hsupp, hsum1, hsumx, rfl⟩
    let a' : nbhd x → ℝ := fun y => if y.1 ∈ supp then a y.1 else 0
    have hsub : supp ⊆ nbhd x := fun y hy => mem_nbhd_iff.mpr (hsupp y hy).2.2
    refine ⟨a', ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro y; dsimp only [a']; split_ifs with h
      · exact le_of_lt (hsupp y.1 h).1
      · exact le_refl 0
    · intro y htop; dsimp only [a']; split_ifs with h
      · exfalso; rw [(hsupp y.1 h).2.1] at htop; exact WithTop.coe_ne_top htop
      · rfl
    · calc ∑ y : nbhd x, a' y
          = ∑ y ∈ nbhd x, (if y ∈ supp then a y else 0) := by
              rw [← Finset.sum_coe_sort (nbhd x)]
        _ = ∑ y ∈ supp, a y := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
        _ = 1 := hsum1
    · calc ∑ y : nbhd x, a' y • realPoint y.1
          = ∑ y ∈ nbhd x, (if y ∈ supp then a y • realPoint y else 0) := by
              rw [← Finset.sum_coe_sort (nbhd x)]
              refine Finset.sum_congr rfl fun y _ => ?_
              dsimp only [a']; split_ifs <;> simp
        _ = ∑ y ∈ supp, a y • realPoint y := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
        _ = x := hsumx
    · calc linObj (nbhd x) f a'
          = ∑ y ∈ nbhd x, (if y ∈ supp then a y * valOf f y else 0) := by
              unfold linObj
              rw [← Finset.sum_coe_sort (nbhd x)]
              refine Finset.sum_congr rfl fun y _ => ?_
              dsimp only [a']; split_ifs <;> simp
        _ = ∑ y ∈ supp, a y * valOf f y := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]
        _ = ∑ y ∈ supp, a y * v y :=
              Finset.sum_congr rfl fun y hy => by rw [valOf_coe (hsupp y hy).2.1]
  · rintro ⟨a, ha, rfl⟩
    let supp : Finset (LatticePoint n) :=
      (nbhd x).filter fun y => ∃ hy : y ∈ nbhd x, 0 < a ⟨y, hy⟩
    let aext : LatticePoint n → ℝ := fun y => if hy : y ∈ nbhd x then a ⟨y, hy⟩ else 0
    refine ⟨supp, aext, valOf f, ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp only [supp, Finset.mem_filter] at hy
      rcases hy with ⟨hyn, _, hpos⟩
      refine ⟨?_, ?_, mem_nbhd_iff.mp hyn⟩
      · simp [aext, hyn, hpos]
      · have hnt : f y ≠ ⊤ := fun htop => by linarith [ha.2.1 ⟨y, hyn⟩ htop]
        exact (coe_valOf_of_ne_top hnt).symm
    · calc ∑ y ∈ supp, aext y
          = ∑ y : nbhd x, a y := by
              dsimp only [supp, aext]
              exact finset_sum_subtype_filter (nbhd x) (fun y => 0 < a y) a
                (fun y h => le_antisymm (not_lt.mp h) (ha.1 y))
        _ = 1 := ha.2.2.1
    · calc ∑ y ∈ supp, aext y • realPoint y
          = ∑ y ∈ supp, (if hy : y ∈ nbhd x then a ⟨y, hy⟩ • realPoint y else 0) :=
              Finset.sum_congr rfl fun y _ => by dsimp only [aext]; split_ifs <;> simp
        _ = ∑ y : nbhd x, a y • realPoint y.1 := by
              dsimp only [supp]
              exact finset_sum_subtype_filter (nbhd x) (fun y => 0 < a y) (fun y => a y • realPoint y.1)
                (fun y h => by rw [le_antisymm (not_lt.mp h) (ha.1 y), zero_smul])
        _ = x := ha.2.2.2
    · calc linObj (nbhd x) f a
          = ∑ y ∈ supp, (if hy : y ∈ nbhd x then a ⟨y, hy⟩ * valOf f y else 0) := by
              unfold linObj; dsimp only [supp]
              exact (finset_sum_subtype_filter (nbhd x) (fun y => 0 < a y) (fun y => a y * valOf f y.1)
                (fun y h => by rw [le_antisymm (not_lt.mp h) (ha.1 y), zero_mul])).symm
        _ = ∑ y ∈ supp, aext y * valOf f y :=
              Finset.sum_congr rfl fun y _ => by dsimp only [aext]; split_ifs <;> simp

private lemma localValues_bddBelow {n : ℕ}
    (f : LatticePoint n → WithTop ℝ) (x : RealPoint n) :
    BddBelow (localValues f x) := by
  rw [localValues_eq_image_feasible]
  exact ((isCompact_feasible (nbhd x) f x).image (continuous_linObj (nbhd x) f)).bddBelow

private lemma localExtension_le_of_mem {n : ℕ}
    {f : LatticePoint n → WithTop ℝ} {x : RealPoint n} {r : ℝ}
    (hr : r ∈ localValues f x) : localExtension f x ≤ (r : WithTop ℝ) := by
  classical
  unfold localExtension
  rw [if_pos ⟨r, hr⟩]
  exact WithTop.coe_le_coe.mpr (csInf_le (localValues_bddBelow f x) hr)

private lemma localExtension_attained {n : ℕ}
    {f : LatticePoint n → WithTop ℝ} {x : RealPoint n} {r : ℝ}
    (h : localExtension f x = (r : WithTop ℝ)) :
    r ∈ localValues f x ∧ ∀ s ∈ localValues f x, r ≤ s := by
  classical
  have hne : (localValues f x).Nonempty := by
    by_contra hne
    unfold localExtension at h
    rw [if_neg hne] at h
    exact WithTop.top_ne_coe h
  have hreq : sInf (localValues f x) = r := by
    unfold localExtension at h
    rw [if_pos hne] at h
    exact WithTop.coe_injective h
  have hne' : (Feasible (nbhd x) f x).Nonempty := by
    rw [localValues_eq_image_feasible] at hne
    exact hne.of_image
  obtain ⟨a₀, ha₀, hmin⟩ := (isCompact_feasible (nbhd x) f x).exists_isMinOn hne'
    (continuous_linObj (nbhd x) f).continuousOn
  have hmem : linObj (nbhd x) f a₀ ∈ localValues f x := by
    rw [localValues_eq_image_feasible]; exact ⟨a₀, ha₀, rfl⟩
  have hle : ∀ s ∈ localValues f x, linObj (nbhd x) f a₀ ≤ s := by
    intro s hs
    rw [localValues_eq_image_feasible] at hs
    rcases hs with ⟨a, ha, rfl⟩
    exact hmin ha
  have heq : linObj (nbhd x) f a₀ = r := by
    rw [← hreq]
    exact le_antisymm (le_csInf hne hle) (csInf_le (localValues_bddBelow f x) hmem)
  rw [← heq]
  exact ⟨hmem, hle⟩

private lemma localExtension_le_iff {n : ℕ}
    {f : LatticePoint n → WithTop ℝ} {x : RealPoint n} {r : ℝ} :
    localExtension f x ≤ (r : WithTop ℝ) ↔ ∃ s ∈ localValues f x, s ≤ r := by
  constructor
  · intro h
    have hnt : localExtension f x ≠ ⊤ := by
      intro htop; rw [htop] at h; exact WithTop.coe_ne_top (top_unique h)
    rcases WithTop.ne_top_iff_exists.mp hnt with ⟨s, hs⟩
    rw [← hs] at h
    exact ⟨s, (localExtension_attained hs.symm).1, WithTop.coe_le_coe.mp h⟩
  · rintro ⟨s, hs, hsr⟩
    exact (localExtension_le_of_mem hs).trans (WithTop.coe_le_coe.mpr hsr)

private lemma localExtension_at_int {n : ℕ}
    (f : LatticePoint n → WithTop ℝ) (x : LatticePoint n) :
    localExtension f (realPoint x) = f x := by
  classical
  have hnbhd : ∀ y : LatticePoint n, (∀ i : Fin n, |(x i : ℝ) - (y i : ℝ)| < 1) ↔ y = x := by
    intro y
    constructor
    · intro h; funext i
      have hi := abs_lt.mp (h i)
      have h1 : (y i : ℝ) < ((x i + 1 : ℤ) : ℝ) := by push_cast; linarith
      have h2 : ((x i - 1 : ℤ) : ℝ) < (y i : ℝ) := by push_cast; linarith
      have h1' : y i < x i + 1 := by exact_mod_cast h1
      have h2' : x i - 1 < y i := by exact_mod_cast h2
      omega
    · rintro rfl i; simp
  cases hfx : f x with
  | top =>
    unfold localExtension
    rw [if_neg]
    rintro ⟨r, supp, a, v, hsupp, hsum1, -, -⟩
    have hne : supp.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum1
      norm_num at hsum1
    rcases hne with ⟨y, hy⟩
    have hyx : y = x := (hnbhd y).mp (hsupp y hy).2.2
    have hfy := (hsupp y hy).2.1
    rw [hyx, hfx] at hfy
    exact WithTop.top_ne_coe hfy
  | coe r =>
    have hset : localValues f (realPoint x) = {r} := by
      ext s
      constructor
      · rintro ⟨supp, a, v, hsupp, hsum1, -, rfl⟩
        have hsub : supp ⊆ {x} := fun y hy => Finset.mem_singleton.mpr ((hnbhd y).mp (hsupp y hy).2.2)
        have hne : supp.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum1
          norm_num at hsum1
        have hsupp_eq : supp = {x} := Finset.Subset.antisymm hsub
          (Finset.singleton_subset_iff.mpr (by
            rcases hne with ⟨y, hy⟩; rwa [Finset.mem_singleton.mp (hsub hy)] at hy))
        subst hsupp_eq
        simp only [Finset.sum_singleton] at hsum1 ⊢
        have hv : v x = r := WithTop.coe_injective ((hsupp x (Finset.mem_singleton_self x)).2.1.symm.trans hfx)
        rw [hsum1, hv, one_mul]; rfl
      · intro hs
        rw [Set.mem_singleton_iff.mp hs]
        refine ⟨{x}, fun _ => 1, fun _ => r, ?_, by simp, by simp, by simp⟩
        intro y hy
        rw [Finset.mem_singleton.mp hy]
        exact ⟨by norm_num, hfx, (hnbhd x).mpr rfl⟩
    unfold localExtension
    rw [hset, if_pos (Set.singleton_nonempty r), csInf_singleton]

private lemma localUJ_implies_extendable {n : ℕ} {f : LatticePoint n → WithTop ℝ}
    (h : UJConvex (fun x : LatticePoint n => localExtension f (fun i => (x i : ℝ) / 2))) :
    Extendable f := by
  refine ⟨fun x => localExtension f (fun i => (x i : ℝ) / 2), h, fun x => ?_⟩
  dsimp only
  have hpt : (fun i : Fin n => ((2 * x i : ℤ) : ℝ) / 2) = realPoint x := by
    funext i; simp [realPoint]
  rw [hpt, localExtension_at_int]

/-! ### Section 3: `Extendable f → IntegrallyConvex f` (Appendix A.1 + MMTT squared-norm descent) -/

private lemma extendable_implies_globalWeakDMC {n : ℕ} {f : LatticePoint n → WithTop ℝ}
    (hext : Extendable f) :
    ∀ x y : LatticePoint n,
      localExtension f (fun i => ((x i + y i : ℤ) : ℝ) / 2) +
        localExtension f (fun i => ((x i + y i : ℤ) : ℝ) / 2) ≤ f x + f y := by
  rcases hext with ⟨g, hUJ, hgf⟩
  intro x y
  by_cases hfx : f x = ⊤
  · rw [hfx, WithTop.top_add]; exact le_top
  by_cases hfy : f y = ⊤
  · rw [hfy, WithTop.add_top]; exact le_top
  rcases WithTop.ne_top_iff_exists.mp hfx with ⟨vx, hvx⟩
  rcases WithTop.ne_top_iff_exists.mp hfy with ⟨vy, hvy⟩
  let x2 : LatticePoint n := fun i => 2 * x i
  let y2 : LatticePoint n := fun i => 2 * y i
  let z : LatticePoint n := fun i => x i + y i
  have hgx : g x2 = (vx : WithTop ℝ) := by rw [hgf x, ← hvx]
  have hgy : g y2 = (vy : WithTop ℝ) := by rw [hgf y, ← hvy]
  have h1 := hUJ x2 y2
  have h1_mid : (fun i => roundedMidpoint true (x2 i + y2 i)) = z ∧
      (fun i => roundedMidpoint false (x2 i + y2 i)) = z := by
    constructor
    · funext i; dsimp only [x2, y2, z]
      have h2 : 2 * x i + 2 * y i = 2 * (x i + y i) := by ring
      rw [h2, roundedMidpoint_even]
    · funext i; dsimp only [x2, y2, z]
      have h2 : 2 * x i + 2 * y i = 2 * (x i + y i) := by ring
      rw [h2, roundedMidpoint_even]
  rw [h1_mid.1, h1_mid.2, hgx, hgy] at h1
  have hgz_nt : g z ≠ ⊤ := withTop_add_le_coe_left_ne_top (by norm_cast at h1 ⊢)
  rcases WithTop.ne_top_iff_exists.mp hgz_nt with ⟨vz, hvz⟩
  let a1 : LatticePoint n := fun i => roundedMidpoint true (x2 i + z i)
  let a2 : LatticePoint n := fun i => roundedMidpoint false (x2 i + z i)
  let b1 : LatticePoint n := fun i => roundedMidpoint true (z i + y2 i)
  let b2 : LatticePoint n := fun i => roundedMidpoint false (z i + y2 i)
  have h2 := hUJ x2 z
  have h3 := hUJ z y2
  have h4 := hUJ a2 b1
  have h5 := hUJ a1 b2
  have ha1_nt : g a1 ≠ ⊤ := withTop_add_le_coe_left_ne_top (by
    rw [hgx, ← hvz] at h2; exact_mod_cast h2)
  have ha2_nt : g a2 ≠ ⊤ := withTop_add_le_coe_right_ne_top (by
    rw [hgx, ← hvz] at h2; exact_mod_cast h2)
  have hb1_nt : g b1 ≠ ⊤ := withTop_add_le_coe_left_ne_top (by
    rw [← hvz, hgy] at h3; exact_mod_cast h3)
  have hb2_nt : g b2 ≠ ⊤ := withTop_add_le_coe_right_ne_top (by
    rw [← hvz, hgy] at h3; exact_mod_cast h3)
  rcases WithTop.ne_top_iff_exists.mp ha1_nt with ⟨va1, hva1⟩
  rcases WithTop.ne_top_iff_exists.mp ha2_nt with ⟨va2, hva2⟩
  rcases WithTop.ne_top_iff_exists.mp hb1_nt with ⟨vb1, hvb1⟩
  rcases WithTop.ne_top_iff_exists.mp hb2_nt with ⟨vb2, hvb2⟩
  let u : LatticePoint n := fun i => roundedMidpoint false (a2 i + b1 i) / 2
  let w : LatticePoint n := fun i => roundedMidpoint false (a1 i + b2 i) / 2
  have hr1 : (fun i => roundedMidpoint true (a2 i + b1 i)) = z := by
    funext i; exact (rounding_relations_scalar (x i) (y i)).1
  have hs1 : (fun i => roundedMidpoint true (a1 i + b2 i)) = z := by
    funext i; exact (rounding_relations_scalar (x i) (y i)).2.1
  have hr2 : (fun i => roundedMidpoint false (a2 i + b1 i)) = fun i => 2 * u i := by
    funext i
    have hmod := (rounding_relations_scalar (x i) (y i)).2.2.1
    dsimp only [u, a2, b1, x2, y2, z] at hmod ⊢
    omega
  have hs2 : (fun i => roundedMidpoint false (a1 i + b2 i)) = fun i => 2 * w i := by
    funext i
    have hmod := (rounding_relations_scalar (x i) (y i)).2.2.2.1
    dsimp only [w, a1, b2, x2, y2, z] at hmod ⊢
    omega
  rw [hr1, hr2, hgf u] at h4
  rw [hs1, hs2, hgf w] at h5
  have hfu_nt : f u ≠ ⊤ := withTop_add_le_coe_right_ne_top (by
    rw [← hva2, ← hvb1] at h4; exact_mod_cast h4)
  have hfw_nt : f w ≠ ⊤ := withTop_add_le_coe_right_ne_top (by
    rw [← hva1, ← hvb2] at h5; exact_mod_cast h5)
  rcases WithTop.ne_top_iff_exists.mp hfu_nt with ⟨vu, hvu⟩
  rcases WithTop.ne_top_iff_exists.mp hfw_nt with ⟨vw, hvw⟩
  have h2r : va1 + va2 ≤ vx + vz := by
    rw [hgx, ← hvz, ← hva1, ← hva2] at h2; exact_mod_cast h2
  have h3r : vb1 + vb2 ≤ vz + vy := by
    rw [← hvz, hgy, ← hvb1, ← hvb2] at h3; exact_mod_cast h3
  have h4r : vz + vu ≤ va2 + vb1 := by
    rw [← hvz, ← hvu, ← hva2, ← hvb1] at h4; exact_mod_cast h4
  have h5r : vz + vw ≤ va1 + vb2 := by
    rw [← hvz, ← hvw, ← hva1, ← hvb2] at h5; exact_mod_cast h5
  have hsum : vu + vw ≤ vx + vy := by linarith
  have huw_sum : ∀ i, u i + w i = z i := by
    intro i
    have hrel := (rounding_relations_scalar (x i) (y i)).2.2.2.2.1
    have h2u : 2 * u i = roundedMidpoint false (a2 i + b1 i) := (congrFun hr2 i).symm
    have h2w : 2 * w i = roundedMidpoint false (a1 i + b2 i) := (congrFun hs2 i).symm
    dsimp only [a1, a2, b1, b2, x2, y2, z] at h2u h2w hrel ⊢
    omega
  have hu_nbhd : ∀ i, |((z i : ℝ) / 2) - (u i : ℝ)| < 1 := by
    intro i
    have hrel := rounding_relations_scalar (x i) (y i)
    have h2u : 2 * u i = roundedMidpoint false (a2 i + b1 i) := (congrFun hr2 i).symm
    have h1 : (-2 : ℤ) < z i - 2 * u i := by rw [h2u]; exact hrel.2.2.2.2.2.1
    have h2' : z i - 2 * u i < 2 := by rw [h2u]; exact hrel.2.2.2.2.2.2.1
    have h1r : (-2 : ℝ) < (z i : ℝ) - 2 * (u i : ℝ) := by exact_mod_cast h1
    have h2r : (z i : ℝ) - 2 * (u i : ℝ) < 2 := by exact_mod_cast h2'
    rw [abs_lt]; constructor <;> linarith
  have hw_nbhd : ∀ i, |((z i : ℝ) / 2) - (w i : ℝ)| < 1 := by
    intro i
    have hrel := rounding_relations_scalar (x i) (y i)
    have h2w : 2 * w i = roundedMidpoint false (a1 i + b2 i) := (congrFun hs2 i).symm
    have h1 : (-2 : ℤ) < z i - 2 * w i := by rw [h2w]; exact hrel.2.2.2.2.2.2.2.1
    have h2' : z i - 2 * w i < 2 := by rw [h2w]; exact hrel.2.2.2.2.2.2.2.2
    have h1r : (-2 : ℝ) < (z i : ℝ) - 2 * (w i : ℝ) := by exact_mod_cast h1
    have h2r : (z i : ℝ) - 2 * (w i : ℝ) < 2 := by exact_mod_cast h2'
    rw [abs_lt]; constructor <;> linarith
  have hmem : (vu + vw) / 2 ∈ localValues f (fun i => ((z i : ℝ) / 2)) := by
    classical
    by_cases huw : u = w
    · refine ⟨{u}, fun _ => 1, valOf f, ?_, by simp, ?_, ?_⟩
      · intro q hq; rw [Finset.mem_singleton.mp hq]
        exact ⟨by norm_num, (coe_valOf_of_ne_top hfu_nt).symm, hu_nbhd⟩
      · funext i; simp only [Finset.sum_singleton, one_smul, realPoint]
        have hzu : u i + u i = z i := by have := huw_sum i; rwa [← huw] at this
        have : (z i : ℝ) = (u i : ℝ) + (u i : ℝ) := by exact_mod_cast hzu.symm
        linarith
      · simp only [Finset.sum_singleton, one_mul]
        have hvw_eq : vw = vu := WithTop.coe_injective (hvw.trans (by rw [← huw, ← hvu]))
        rw [valOf_coe hvu.symm, hvw_eq]; ring
    · refine ⟨{u, w}, fun _ => 1 / 2, valOf f, ?_, ?_, ?_, ?_⟩
      · intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact ⟨by norm_num, (coe_valOf_of_ne_top hfu_nt).symm, hu_nbhd⟩
        · rw [Finset.mem_singleton.mp hq]
          exact ⟨by norm_num, (coe_valOf_of_ne_top hfw_nt).symm, hw_nbhd⟩
      · rw [Finset.sum_pair huw]; norm_num
      · funext i
        rw [Finset.sum_pair huw]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, realPoint]
        have : (u i : ℝ) + (w i : ℝ) = (z i : ℝ) := by exact_mod_cast huw_sum i
        linarith
      · rw [Finset.sum_pair huw, valOf_coe hvu.symm, valOf_coe hvw.symm]; ring
  have hle : localExtension f (fun i => ((z i : ℝ) / 2)) ≤ (((vu + vw) / 2 : ℝ) : WithTop ℝ) :=
    localExtension_le_of_mem hmem
  calc localExtension f (fun i => ((x i + y i : ℤ) : ℝ) / 2) +
        localExtension f (fun i => ((x i + y i : ℤ) : ℝ) / 2)
      = localExtension f (fun i => ((z i : ℝ) / 2)) +
        localExtension f (fun i => ((z i : ℝ) / 2)) := rfl
    _ ≤ (((vu + vw) / 2 : ℝ) : WithTop ℝ) + (((vu + vw) / 2 : ℝ) : WithTop ℝ) :=
          add_le_add hle hle
    _ = ((vu + vw : ℝ) : WithTop ℝ) := by norm_cast; ring_nf
    _ ≤ ((vx + vy : ℝ) : WithTop ℝ) := WithTop.coe_le_coe.mpr hsum
    _ = f x + f y := by rw [← hvx, ← hvy]; norm_cast

private def sqNormInt {n : ℕ} (y : LatticePoint n) : ℝ :=
  ∑ i : Fin n, ((y i : ℝ) ^ 2)

private lemma globalWeakDMC_diam_le_one {n : ℕ} {f : LatticePoint n → WithTop ℝ}
    (hDMC : ∀ x y : LatticePoint n,
      localExtension f (fun i => ((x i + y i : ℤ) : ℝ) / 2) +
        localExtension f (fun i => ((x i + y i : ℤ) : ℝ) / 2) ≤ f x + f y)
    {lo hi : LatticePoint n} {x : RealPoint n}
    (b : (Fintype.piFinset fun i : Fin n => Finset.Icc (lo i) (hi i)) → ℝ)
    (hbFeas : b ∈ Feasible (Fintype.piFinset fun i : Fin n => Finset.Icc (lo i) (hi i)) f x)
    (hLmin : ∀ a ∈ Feasible (Fintype.piFinset fun i : Fin n => Finset.Icc (lo i) (hi i)) f x,
      linObj _ f b ≤ linObj _ f a)
    (hbPhiMin : ∀ a ∈ Feasible (Fintype.piFinset fun i : Fin n => Finset.Icc (lo i) (hi i)) f x,
      linObj _ f a = linObj _ f b →
      (∑ y : Fintype.piFinset fun i : Fin n => Finset.Icc (lo i) (hi i), b y * sqNormInt y.1) ≤
        ∑ y : Fintype.piFinset fun i : Fin n => Finset.Icc (lo i) (hi i), a y * sqNormInt y.1) :
    ∀ u v : Fintype.piFinset fun i : Fin n => Finset.Icc (lo i) (hi i),
      0 < b u → 0 < b v → ∀ i : Fin n, |u.1 i - v.1 i| ≤ 1 := by
  classical
  let B := Fintype.piFinset fun i : Fin n => Finset.Icc (lo i) (hi i)
  let phi : (B → ℝ) → ℝ := fun a => ∑ y : B, a y * sqNormInt y.1
  intro u v hbu hbv i0
  by_contra hfar
  push Not at hfar
  have hfar2 : 2 ≤ |u.1 i0 - v.1 i0| := by omega
  let m : RealPoint n := fun i => ((u.1 i + v.1 i : ℤ) : ℝ) / 2
  have hfu_nt : f u.1 ≠ ⊤ := fun htop => by linarith [hbFeas.2.1 u htop]
  have hfv_nt : f v.1 ≠ ⊤ := fun htop => by linarith [hbFeas.2.1 v htop]
  have hdmc := hDMC u.1 v.1
  have hm_nt : localExtension f m ≠ ⊤ := by
    have hdmc' : localExtension f m + localExtension f m ≤
        ((valOf f u.1 + valOf f v.1 : ℝ) : WithTop ℝ) := by
      simpa only [← coe_valOf_of_ne_top hfu_nt, ← coe_valOf_of_ne_top hfv_nt, WithTop.coe_add] using hdmc
    exact withTop_add_le_coe_left_ne_top hdmc'
  rcases WithTop.ne_top_iff_exists.mp hm_nt with ⟨rm, hrm⟩
  have hrm_le : 2 * rm ≤ valOf f u.1 + valOf f v.1 := by
    have hfu := coe_valOf_of_ne_top hfu_nt
    have hfv := coe_valOf_of_ne_top hfv_nt
    rw [← hrm, ← hfu, ← hfv] at hdmc
    have : rm + rm ≤ valOf f u.1 + valOf f v.1 := by
      rw [← WithTop.coe_add, ← WithTop.coe_add] at hdmc
      exact WithTop.coe_le_coe.mp hdmc
    linarith
  have hm_mem : rm ∈ localValues f m := (localExtension_attained hrm.symm).1
  rw [localValues_eq_image_feasible] at hm_mem
  rcases hm_mem with ⟨c, hcFeas, hcVal⟩
  have hnbhd_sub : nbhd m ⊆ B := by
    intro w hw
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have huB := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp u.2 i)
    have hvB := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp v.2 i)
    have hwi := abs_lt.mp (mem_nbhd_iff.mp hw i)
    have hlo_r : (lo i : ℝ) ≤ m i := by
      dsimp only [m]
      have : (lo i : ℝ) ≤ (u.1 i : ℝ) := by exact_mod_cast huB.1
      have : (lo i : ℝ) ≤ (v.1 i : ℝ) := by exact_mod_cast hvB.1
      push_cast; linarith
    have hhi_r : m i ≤ (hi i : ℝ) := by
      dsimp only [m]
      have : (u.1 i : ℝ) ≤ (hi i : ℝ) := by exact_mod_cast huB.2
      have : (v.1 i : ℝ) ≤ (hi i : ℝ) := by exact_mod_cast hvB.2
      push_cast; linarith
    have h1 : ((lo i - 1 : ℤ) : ℝ) < (w i : ℝ) := by push_cast; linarith
    have h2 : (w i : ℝ) < ((hi i + 1 : ℤ) : ℝ) := by push_cast; linarith
    have h1' : lo i - 1 < w i := by exact_mod_cast h1
    have h2' : w i < hi i + 1 := by exact_mod_cast h2
    omega
  have huv_ne : u ≠ v := by
    intro heq; rw [heq] at hfar2; simp at hfar2
  let eps : ℝ := min (b u) (b v)
  have heps : 0 < eps := lt_min hbu hbv
  let cB : B → ℝ := fun y => if hy : y.1 ∈ nbhd m then c ⟨y.1, hy⟩ else 0
  have hcB_sum : ∀ (F : LatticePoint n → ℝ),
      (∑ y : B, cB y * F y.1) = ∑ w : nbhd m, c w * F w.1 := by
    intro F
    calc ∑ y : B, cB y * F y.1
        = ∑ y ∈ B, (if hy : y ∈ nbhd m then c ⟨y, hy⟩ * F y else 0) := by
            rw [← Finset.sum_coe_sort B]
            refine Finset.sum_congr rfl fun y _ => by dsimp only [cB]; split_ifs <;> simp
      _ = ∑ y ∈ nbhd m, (if hy : y ∈ nbhd m then c ⟨y, hy⟩ * F y else 0) := by
            refine (Finset.sum_subset hnbhd_sub ?_).symm
            intro y _ hy; simp [hy]
      _ = ∑ w : nbhd m, c w * F w.1 := by
            rw [← Finset.sum_coe_sort (nbhd m)]
            refine Finset.sum_congr rfl fun y _ => by simp [y.2]
  let b' : B → ℝ := fun y =>
    b y - (if y = u then eps else 0) - (if y = v then eps else 0) + 2 * eps * cB y
  have hb'_feas : b' ∈ Feasible B f x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y
      have hc0 : 0 ≤ cB y := by dsimp only [cB]; split_ifs with h; exact hcFeas.1 ⟨y.1, h⟩; exact le_refl 0
      dsimp only [b']
      by_cases hyu : y = u
      · rw [hyu] at hc0 ⊢; simp only [ite_true, if_neg huv_ne]
        have : eps ≤ b u := min_le_left _ _
        nlinarith
      · by_cases hyv : y = v
        · rw [hyv] at hc0 ⊢; simp only [ite_true, if_neg (Ne.symm huv_ne)]
          have : eps ≤ b v := min_le_right _ _
          nlinarith
        · simp only [if_neg hyu, if_neg hyv]
          have : 0 ≤ b y := hbFeas.1 y
          nlinarith
    · intro y htop
      have hby : b y = 0 := hbFeas.2.1 y htop
      have hyu : y ≠ u := fun h => by rw [h] at hby; linarith
      have hyv : y ≠ v := fun h => by rw [h] at hby; linarith
      have hc0 : cB y = 0 := by
        dsimp only [cB]; split_ifs with h
        · exact hcFeas.2.1 ⟨y.1, h⟩ htop
        · rfl
      simp [b', hby, hyu, hyv, hc0]
    · have h1 : (∑ y : B, cB y) = 1 := by
        have := hcB_sum (fun _ => 1)
        simp only [mul_one] at this
        rw [this, hcFeas.2.2.1]
      calc ∑ y : B, b' y
          = (∑ y : B, b y) - (∑ y : B, if y = u then eps else 0) -
            (∑ y : B, if y = v then eps else 0) + 2 * eps * (∑ y : B, cB y) := by
              simp only [b', Finset.sum_add_distrib, Finset.sum_sub_distrib,
                Finset.mul_sum, mul_assoc]
        _ = 1 - eps - eps + 2 * eps * 1 := by
              rw [hbFeas.2.2.1, h1, Finset.sum_ite_eq', Finset.sum_ite_eq']
              simp
        _ = 1 := by ring
    · funext i
      have h1 : (∑ y : B, cB y * (y.1 i : ℝ)) = m i := by
        rw [hcB_sum (fun y => (y i : ℝ))]
        have := congrFun hcFeas.2.2.2 i
        simpa [realPoint] using this
      have h2 : (∑ y : B, b y * (y.1 i : ℝ)) = x i := by
        have := congrFun hbFeas.2.2.2 i
        simpa [realPoint] using this
      have hm_eq : 2 * m i = (u.1 i : ℝ) + (v.1 i : ℝ) := by
        dsimp only [m]; push_cast; ring
      have hsum_i : (∑ y : B, b' y * (y.1 i : ℝ)) = x i := by
        calc ∑ y : B, b' y * (y.1 i : ℝ)
            = (∑ y : B, b y * (y.1 i : ℝ)) -
              (∑ y : B, (if y = u then eps else 0) * (y.1 i : ℝ)) -
              (∑ y : B, (if y = v then eps else 0) * (y.1 i : ℝ)) +
              2 * eps * (∑ y : B, cB y * (y.1 i : ℝ)) := by
                simp only [b', sub_mul, add_mul, Finset.sum_add_distrib,
                  Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
          _ = x i - eps * (u.1 i : ℝ) - eps * (v.1 i : ℝ) + 2 * eps * m i := by
                rw [h2, h1]
                have hu_s : (∑ y : B, (if y = u then eps else 0) * (y.1 i : ℝ)) = eps * (u.1 i : ℝ) := by
                  simp
                have hv_s : (∑ y : B, (if y = v then eps else 0) * (y.1 i : ℝ)) = eps * (v.1 i : ℝ) := by
                  simp
                rw [hu_s, hv_s]
          _ = x i := by nlinarith
      simpa [realPoint] using hsum_i
  have hb'_L : linObj B f b' = linObj B f b := by
    have hle : linObj B f b' ≤ linObj B f b := by
      have h1 : (∑ y : B, cB y * valOf f y.1) = rm := by
        rw [hcB_sum (valOf f), ← hcVal]; rfl
      have hdiff : linObj B f b' - linObj B f b =
          eps * (2 * rm - valOf f u.1 - valOf f v.1) := by
        unfold linObj
        calc (∑ y : B, b' y * valOf f y.1) - (∑ y : B, b y * valOf f y.1)
            = -(∑ y : B, (if y = u then eps else 0) * valOf f y.1) -
              (∑ y : B, (if y = v then eps else 0) * valOf f y.1) +
              2 * eps * (∑ y : B, cB y * valOf f y.1) := by
                simp only [b', sub_mul, add_mul, Finset.sum_add_distrib,
                  Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
                ring
          _ = -eps * valOf f u.1 - eps * valOf f v.1 + 2 * eps * rm := by
                rw [h1]; simp
          _ = eps * (2 * rm - valOf f u.1 - valOf f v.1) := by ring
      nlinarith
    exact le_antisymm hle (hLmin b' hb'_feas)
  have hphi_lt : phi b' < phi b := by
    have hdiff : phi b' - phi b =
        eps * (2 * (∑ w : nbhd m, c w * sqNormInt w.1) - sqNormInt u.1 - sqNormInt v.1) := by
      dsimp only [phi]
      rw [← hcB_sum sqNormInt]
      calc (∑ y : B, b' y * sqNormInt y.1) - (∑ y : B, b y * sqNormInt y.1)
          = -(∑ y : B, (if y = u then eps else 0) * sqNormInt y.1) -
            (∑ y : B, (if y = v then eps else 0) * sqNormInt y.1) +
            2 * eps * (∑ y : B, cB y * sqNormInt y.1) := by
              simp only [b', sub_mul, add_mul, Finset.sum_add_distrib,
                Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
              ring
        _ = -eps * sqNormInt u.1 - eps * sqNormInt v.1 + 2 * eps * (∑ y : B, cB y * sqNormInt y.1) := by
              simp
        _ = eps * (2 * (∑ y : B, cB y * sqNormInt y.1) - sqNormInt u.1 - sqNormInt v.1) := by ring
    have hcoord : ∀ i : Fin n,
        2 * (∑ w : nbhd m, c w * ((w.1 i : ℝ) ^ 2)) ≤ (u.1 i : ℝ) ^ 2 + (v.1 i : ℝ) ^ 2 := by
      intro i
      have hcw : ∀ w : nbhd m, (w.1 i - m i) ^ 2 ≤ ((u.1 i - v.1 i : ℝ) / 2) ^ 2 := by
        intro w
        have hwi := abs_lt.mp (mem_nbhd_iff.mp w.2 i)
        have h2wi_lo : (-2 : ℤ) < u.1 i + v.1 i - 2 * w.1 i := by
          have : (-2 : ℝ) < ((u.1 i + v.1 i - 2 * w.1 i : ℤ) : ℝ) := by
            dsimp only [m] at hwi; push_cast at hwi ⊢; linarith
          exact_mod_cast this
        have h2wi_hi : u.1 i + v.1 i - 2 * w.1 i < 2 := by
          have : ((u.1 i + v.1 i - 2 * w.1 i : ℤ) : ℝ) < 2 := by
            dsimp only [m] at hwi; push_cast at hwi ⊢; linarith
          exact_mod_cast this
        have hint : (2 * w.1 i - (u.1 i + v.1 i)) ^ 2 ≤ (u.1 i - v.1 i) ^ 2 := by
          by_cases hev : (u.1 i + v.1 i) % 2 = 0
          · have : 2 * w.1 i = u.1 i + v.1 i := by omega
            rw [this, sub_self]; positivity
          · have h1 : (2 * w.1 i - (u.1 i + v.1 i)) ^ 2 = 1 := by
              have hcases : 2 * w.1 i - (u.1 i + v.1 i) = 1 ∨
                  2 * w.1 i - (u.1 i + v.1 i) = -1 := by omega
              rcases hcases with h | h <;> rw [h] <;> norm_num
            have h2 : 1 ≤ (u.1 i - v.1 i) ^ 2 := by
              have hne : u.1 i - v.1 i ≠ 0 := by omega
              rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
            omega
        have hreal : ((2 * w.1 i - (u.1 i + v.1 i) : ℤ) : ℝ) ^ 2 ≤
            ((u.1 i - v.1 i : ℤ) : ℝ) ^ 2 := by exact_mod_cast hint
        dsimp only [m]; push_cast at hreal ⊢; linarith
      have hsum_w : (∑ w : nbhd m, c w * (w.1 i : ℝ)) = m i := by
        have := congrFun hcFeas.2.2.2 i; simpa [realPoint] using this
      have hexpand : ∑ w : nbhd m, c w * ((w.1 i : ℝ) ^ 2) =
          (m i) ^ 2 + ∑ w : nbhd m, c w * ((w.1 i - m i) ^ 2) := by
        calc ∑ w : nbhd m, c w * ((w.1 i : ℝ) ^ 2)
            = ∑ w : nbhd m, (c w * (m i) ^ 2 + 2 * m i * (c w * (w.1 i : ℝ)) -
                2 * (m i) ^ 2 * c w + c w * (w.1 i - m i) ^ 2) :=
                Finset.sum_congr rfl fun w _ => by ring
          _ = (∑ w : nbhd m, c w) * (m i) ^ 2 + 2 * m i * (∑ w : nbhd m, c w * (w.1 i : ℝ)) -
                2 * (m i) ^ 2 * (∑ w : nbhd m, c w) +
                ∑ w : nbhd m, c w * (w.1 i - m i) ^ 2 := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  ← Finset.sum_mul, ← Finset.mul_sum]
          _ = (m i) ^ 2 + ∑ w : nbhd m, c w * (w.1 i - m i) ^ 2 := by
                rw [hcFeas.2.2.1, hsum_w]; ring
      have hbd : ∑ w : nbhd m, c w * (w.1 i - m i) ^ 2 ≤ ((u.1 i - v.1 i : ℝ) / 2) ^ 2 := by
        calc ∑ w : nbhd m, c w * (w.1 i - m i) ^ 2
            ≤ ∑ w : nbhd m, c w * ((u.1 i - v.1 i : ℝ) / 2) ^ 2 :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hcw w) (hcFeas.1 w)
          _ = ((u.1 i - v.1 i : ℝ) / 2) ^ 2 := by rw [← Finset.sum_mul, hcFeas.2.2.1, one_mul]
      have hid : (u.1 i : ℝ) ^ 2 + (v.1 i : ℝ) ^ 2 =
          2 * (m i) ^ 2 + 2 * ((u.1 i - v.1 i : ℝ) / 2) ^ 2 := by
        dsimp only [m]; push_cast; ring
      linarith
    have hstrict : 2 * (∑ w : nbhd m, c w * ((w.1 i0 : ℝ) ^ 2)) <
        (u.1 i0 : ℝ) ^ 2 + (v.1 i0 : ℝ) ^ 2 := by
      have hcw : ∀ w : nbhd m, (w.1 i0 - m i0) ^ 2 ≤ ((u.1 i0 - v.1 i0 : ℝ) / 2) ^ 2 - 3 / 4 := by
        intro w
        have hwi := abs_lt.mp (mem_nbhd_iff.mp w.2 i0)
        have h2wi_lo : (-2 : ℤ) < u.1 i0 + v.1 i0 - 2 * w.1 i0 := by
          have : (-2 : ℝ) < ((u.1 i0 + v.1 i0 - 2 * w.1 i0 : ℤ) : ℝ) := by
            dsimp only [m] at hwi; push_cast at hwi ⊢; linarith
          exact_mod_cast this
        have h2wi_hi : u.1 i0 + v.1 i0 - 2 * w.1 i0 < 2 := by
          have : ((u.1 i0 + v.1 i0 - 2 * w.1 i0 : ℤ) : ℝ) < 2 := by
            dsimp only [m] at hwi; push_cast at hwi ⊢; linarith
          exact_mod_cast this
        have hint : (2 * w.1 i0 - (u.1 i0 + v.1 i0)) ^ 2 + 3 ≤ (u.1 i0 - v.1 i0) ^ 2 := by
          have hsq1 : (2 * w.1 i0 - (u.1 i0 + v.1 i0)) ^ 2 ≤ 1 := by
            have hcases : 2 * w.1 i0 - (u.1 i0 + v.1 i0) = -1 ∨
                2 * w.1 i0 - (u.1 i0 + v.1 i0) = 0 ∨
                2 * w.1 i0 - (u.1 i0 + v.1 i0) = 1 := by omega
            rcases hcases with h | h | h <;> rw [h] <;> norm_num
          have hsq2 : 4 ≤ (u.1 i0 - v.1 i0) ^ 2 := by
            have hcases : 2 ≤ u.1 i0 - v.1 i0 ∨ 2 ≤ -(u.1 i0 - v.1 i0) := le_abs.mp hfar2
            rcases hcases with h | h <;> nlinarith
          omega
        have hreal : ((2 * w.1 i0 - (u.1 i0 + v.1 i0) : ℤ) : ℝ) ^ 2 + 3 ≤
            ((u.1 i0 - v.1 i0 : ℤ) : ℝ) ^ 2 := by exact_mod_cast hint
        dsimp only [m]; push_cast at hreal ⊢; linarith
      have hsum_w : (∑ w : nbhd m, c w * (w.1 i0 : ℝ)) = m i0 := by
        have := congrFun hcFeas.2.2.2 i0; simpa [realPoint] using this
      have hexpand : ∑ w : nbhd m, c w * ((w.1 i0 : ℝ) ^ 2) =
          (m i0) ^ 2 + ∑ w : nbhd m, c w * ((w.1 i0 - m i0) ^ 2) := by
        calc ∑ w : nbhd m, c w * ((w.1 i0 : ℝ) ^ 2)
            = ∑ w : nbhd m, (c w * (m i0) ^ 2 + 2 * m i0 * (c w * (w.1 i0 : ℝ)) -
                2 * (m i0) ^ 2 * c w + c w * (w.1 i0 - m i0) ^ 2) :=
                Finset.sum_congr rfl fun w _ => by ring
          _ = (∑ w : nbhd m, c w) * (m i0) ^ 2 + 2 * m i0 * (∑ w : nbhd m, c w * (w.1 i0 : ℝ)) -
                2 * (m i0) ^ 2 * (∑ w : nbhd m, c w) +
                ∑ w : nbhd m, c w * (w.1 i0 - m i0) ^ 2 := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                  ← Finset.sum_mul, ← Finset.mul_sum]
          _ = (m i0) ^ 2 + ∑ w : nbhd m, c w * (w.1 i0 - m i0) ^ 2 := by
                rw [hcFeas.2.2.1, hsum_w]; ring
      have hbd : ∑ w : nbhd m, c w * (w.1 i0 - m i0) ^ 2 ≤
          ((u.1 i0 - v.1 i0 : ℝ) / 2) ^ 2 - 3 / 4 := by
        calc ∑ w : nbhd m, c w * (w.1 i0 - m i0) ^ 2
            ≤ ∑ w : nbhd m, c w * (((u.1 i0 - v.1 i0 : ℝ) / 2) ^ 2 - 3 / 4) :=
              Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hcw w) (hcFeas.1 w)
          _ = ((u.1 i0 - v.1 i0 : ℝ) / 2) ^ 2 - 3 / 4 := by
              rw [← Finset.sum_mul, hcFeas.2.2.1, one_mul]
      have hid : (u.1 i0 : ℝ) ^ 2 + (v.1 i0 : ℝ) ^ 2 =
          2 * (m i0) ^ 2 + 2 * ((u.1 i0 - v.1 i0 : ℝ) / 2) ^ 2 := by
        dsimp only [m]; push_cast; ring
      linarith
    have htot : 2 * (∑ w : nbhd m, c w * sqNormInt w.1) < sqNormInt u.1 + sqNormInt v.1 := by
      have hlhs : 2 * (∑ w : nbhd m, c w * sqNormInt w.1) =
          ∑ i : Fin n, 2 * (∑ w : nbhd m, c w * (w.1 i : ℝ) ^ 2) := by
        simp only [sqNormInt, Finset.mul_sum]
        rw [Finset.sum_comm]
      have hrhs : sqNormInt u.1 + sqNormInt v.1 =
          ∑ i : Fin n, ((u.1 i : ℝ) ^ 2 + (v.1 i : ℝ) ^ 2) := by
        simp only [sqNormInt, Finset.sum_add_distrib]
      rw [hlhs, hrhs]
      exact Finset.sum_lt_sum (fun i _ => hcoord i) ⟨i0, Finset.mem_univ i0, hstrict⟩
    nlinarith
  have hge : phi b ≤ phi b' := hbPhiMin b' hb'_feas hb'_L
  linarith

private lemma globalWeakDMC_implies_convex_comb {n : ℕ} {f : LatticePoint n → WithTop ℝ}
    (hDMC : ∀ x y : LatticePoint n,
      localExtension f (fun i => ((x i + y i : ℤ) : ℝ) / 2) +
        localExtension f (fun i => ((x i + y i : ℤ) : ℝ) / 2) ≤ f x + f y)
    {S : Finset (LatticePoint n)} {a v : LatticePoint n → ℝ}
    (hS : ∀ y ∈ S, 0 ≤ a y ∧ f y = (v y : WithTop ℝ))
    (hsum1 : (∑ y ∈ S, a y) = 1) :
    localExtension f (∑ y ∈ S, a y • realPoint y) ≤
      ((∑ y ∈ S, a y * v y : ℝ) : WithTop ℝ) := by
  classical
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hsum1
    norm_num at hsum1
  let lo : LatticePoint n := fun i =>
    (S.image fun y => y i).min' (hSne.image _)
  let hi : LatticePoint n := fun i =>
    (S.image fun y => y i).max' (hSne.image _)
  let B : Finset (LatticePoint n) :=
    Fintype.piFinset fun i : Fin n => Finset.Icc (lo i) (hi i)
  have hSB : S ⊆ B := by
    intro y hy
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    exact ⟨Finset.min'_le (S.image fun y => y i) _ (Finset.mem_image_of_mem _ hy),
           Finset.le_max' (S.image fun y => y i) _ (Finset.mem_image_of_mem _ hy)⟩
  let x : RealPoint n := ∑ y ∈ S, a y • realPoint y
  let a0 : B → ℝ := fun y => if y.1 ∈ S then a y.1 else 0
  have ha0 : a0 ∈ Feasible B f x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y; dsimp only [a0]; split_ifs with h
      · exact (hS y.1 h).1
      · exact le_refl 0
    · intro y htop; dsimp only [a0]; split_ifs with h
      · exfalso; rw [(hS y.1 h).2] at htop; exact WithTop.coe_ne_top htop
      · rfl
    · calc ∑ y : B, a0 y
          = ∑ y ∈ B, (if y ∈ S then a y else 0) := by rw [← Finset.sum_coe_sort B]
        _ = ∑ y ∈ S, a y := by rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSB]
        _ = 1 := hsum1
    · calc ∑ y : B, a0 y • realPoint y.1
          = ∑ y ∈ B, (if y ∈ S then a y • realPoint y else 0) := by
              rw [← Finset.sum_coe_sort B]
              refine Finset.sum_congr rfl fun y _ => by dsimp only [a0]; split_ifs <;> simp
        _ = ∑ y ∈ S, a y • realPoint y := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSB]
        _ = x := rfl
  have ha0_val : linObj B f a0 = ∑ y ∈ S, a y * v y := by
    unfold linObj
    dsimp only [a0]
    rw [Finset.sum_coe_sort B (fun y => (if y ∈ S then a y else 0) * valOf f y)]
    calc ∑ y ∈ B, (if y ∈ S then a y else 0) * valOf f y
        = ∑ y ∈ B, if y ∈ S then a y * valOf f y else 0 :=
            Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
      _ = ∑ y ∈ S, a y * valOf f y := by
            rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hSB]
      _ = ∑ y ∈ S, a y * v y :=
            Finset.sum_congr rfl fun y hy => by rw [valOf_coe (hS y hy).2]
  have hcomp : IsCompact (Feasible B f x) := isCompact_feasible B f x
  obtain ⟨aMin, haMin, hLmin⟩ := hcomp.exists_isMinOn ⟨a0, ha0⟩
    (continuous_linObj B f).continuousOn
  let Lstar : ℝ := linObj B f aMin
  let Kstar : Set (B → ℝ) := {b ∈ Feasible B f x | linObj B f b = Lstar}
  have hKstar_comp : IsCompact Kstar :=
    hcomp.of_isClosed_subset
      ((isCompact_feasible B f x).isClosed.inter
        (isClosed_eq (continuous_linObj B f) continuous_const))
      (fun _ hb => hb.1)
  let phi : (B → ℝ) → ℝ := fun b => ∑ y : B, b y * sqNormInt y.1
  have hphi_cont : Continuous phi :=
    continuous_finsetSum _ fun y _ => (continuous_apply y).mul continuous_const
  obtain ⟨b, ⟨hbFeas, hbL⟩, hbPhiMin⟩ := hKstar_comp.exists_isMinOn
    ⟨aMin, haMin, rfl⟩ hphi_cont.continuousOn
  have hdiam : ∀ u v : B, 0 < b u → 0 < b v → ∀ i : Fin n, |u.1 i - v.1 i| ≤ 1 :=
    globalWeakDMC_diam_le_one hDMC b hbFeas (fun a ha => hbL.symm ▸ hLmin ha)
      (fun a ha hLa => hbPhiMin ⟨ha, hLa.trans hbL⟩)
  -- Now supp(b) ⊆ nbhd x!
  have hsupp_nbhd : ∀ u : B, 0 < b u → ∀ i : Fin n, |x i - (u.1 i : ℝ)| < 1 := by
    intro u hbu i
    have hxi : x i = ∑ w : B, b w * (w.1 i : ℝ) := by
      have := congrFun hbFeas.2.2.2 i; simpa [realPoint] using this.symm
    have hdiff_eq : x i - (u.1 i : ℝ) = ∑ w : B, b w * ((w.1 i : ℝ) - (u.1 i : ℝ)) := by
      rw [hxi]
      calc (∑ w : B, b w * (w.1 i : ℝ)) - (u.1 i : ℝ)
          = (∑ w : B, b w * (w.1 i : ℝ)) - (∑ w : B, b w) * (u.1 i : ℝ) := by
              rw [hbFeas.2.2.1, one_mul]
        _ = ∑ w : B, b w * ((w.1 i : ℝ) - (u.1 i : ℝ)) := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun w _ => by ring
    rw [hdiff_eq, abs_lt]
    constructor
    · have hle : ∀ w : B, (-1 : ℝ) * b w ≤ b w * ((w.1 i : ℝ) - (u.1 i : ℝ)) := by
        intro w
        by_cases hbw : 0 < b w
        · have hd := abs_le.mp (hdiam u w hbu hbw i)
          have h1 : (-1 : ℤ) ≤ w.1 i - u.1 i := by omega
          have h1r : (-1 : ℝ) ≤ (w.1 i : ℝ) - (u.1 i : ℝ) := by exact_mod_cast h1
          nlinarith
        · have h0 : b w = 0 := le_antisymm (not_lt.mp hbw) (hbFeas.1 w)
          rw [h0]; simp
      have hstrict : (-1 : ℝ) * b u < b u * ((u.1 i : ℝ) - (u.1 i : ℝ)) := by linarith
      calc (-1 : ℝ) = ∑ w : B, (-1 : ℝ) * b w := by
              rw [← Finset.mul_sum, hbFeas.2.2.1, mul_one]
        _ < ∑ w : B, b w * ((w.1 i : ℝ) - (u.1 i : ℝ)) :=
              Finset.sum_lt_sum (fun w _ => hle w) ⟨u, Finset.mem_univ u, hstrict⟩
    · have hle : ∀ w : B, b w * ((w.1 i : ℝ) - (u.1 i : ℝ)) ≤ 1 * b w := by
        intro w
        by_cases hbw : 0 < b w
        · have hd := abs_le.mp (hdiam u w hbu hbw i)
          have h1 : w.1 i - u.1 i ≤ 1 := by omega
          have h1r : (w.1 i : ℝ) - (u.1 i : ℝ) ≤ 1 := by exact_mod_cast h1
          nlinarith
        · have h0 : b w = 0 := le_antisymm (not_lt.mp hbw) (hbFeas.1 w)
          rw [h0]; simp
      have hstrict : b u * ((u.1 i : ℝ) - (u.1 i : ℝ)) < 1 * b u := by linarith
      calc ∑ w : B, b w * ((w.1 i : ℝ) - (u.1 i : ℝ))
          < ∑ w : B, 1 * b w :=
              Finset.sum_lt_sum (fun w _ => hle w) ⟨u, Finset.mem_univ u, hstrict⟩
        _ = 1 := by rw [← Finset.mul_sum, hbFeas.2.2.1, mul_one]
  -- Conclude linObj B f b ∈ localValues f x and ≤ ∑ a * v
  have hmem : linObj B f b ∈ localValues f x := by
    let supp : Finset (LatticePoint n) := B.filter fun y => ∃ hy : y ∈ B, 0 < b ⟨y, hy⟩
    let bext : LatticePoint n → ℝ := fun y => if hy : y ∈ B then b ⟨y, hy⟩ else 0
    refine ⟨supp, bext, valOf f, ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp only [supp, Finset.mem_filter] at hy
      rcases hy with ⟨hyB, _, hpos⟩
      have hnt : f y ≠ ⊤ := fun htop => by linarith [hbFeas.2.1 ⟨y, hyB⟩ htop]
      exact ⟨by simp [bext, hyB, hpos], (coe_valOf_of_ne_top hnt).symm,
        hsupp_nbhd ⟨y, hyB⟩ hpos⟩
    · calc ∑ y ∈ supp, bext y
          = ∑ y : B, b y := by
              dsimp only [supp, bext]
              exact finset_sum_subtype_filter B (fun y => 0 < b y) b
                (fun y h => le_antisymm (not_lt.mp h) (hbFeas.1 y))
        _ = 1 := hbFeas.2.2.1
    · calc ∑ y ∈ supp, bext y • realPoint y
          = ∑ y ∈ supp, (if hy : y ∈ B then b ⟨y, hy⟩ • realPoint y else 0) :=
              Finset.sum_congr rfl fun y _ => by dsimp only [bext]; split_ifs <;> simp
        _ = ∑ y : B, b y • realPoint y.1 := by
              dsimp only [supp]
              exact finset_sum_subtype_filter B (fun y => 0 < b y) (fun y => b y • realPoint y.1)
                (fun y h => by rw [le_antisymm (not_lt.mp h) (hbFeas.1 y), zero_smul])
        _ = x := hbFeas.2.2.2
    · calc linObj B f b
          = ∑ y ∈ supp, (if hy : y ∈ B then b ⟨y, hy⟩ * valOf f y else 0) := by
              unfold linObj; dsimp only [supp]
              exact (finset_sum_subtype_filter B (fun y => 0 < b y) (fun y => b y * valOf f y.1)
                (fun y h => by rw [le_antisymm (not_lt.mp h) (hbFeas.1 y), zero_mul])).symm
        _ = ∑ y ∈ supp, bext y * valOf f y :=
              Finset.sum_congr rfl fun y _ => by dsimp only [bext]; split_ifs <;> simp
  have hle_a0 : linObj B f b ≤ ∑ y ∈ S, a y * v y := by
    rw [hbL, ← ha0_val]; exact hLmin ha0
  exact (localExtension_le_of_mem hmem).trans (WithTop.coe_le_coe.mpr hle_a0)

private lemma extendable_implies_integrallyConvex {n : ℕ} {f : LatticePoint n → WithTop ℝ}
    (hext : Extendable f) : IntegrallyConvex f := by
  classical
  have hDMC := extendable_implies_globalWeakDMC hext
  intro p hp q hq α β hα hβ hαβ
  rcases localExtension_le_iff.mp hp with ⟨rp, hrp, hrp_le⟩
  rcases localExtension_le_iff.mp hq with ⟨rq, hrq, hrq_le⟩
  rcases hrp with ⟨Sp, ap, vp, hSp, hSp1, hSpx, rfl⟩
  rcases hrq with ⟨Sq, aq, vq, hSq, hSq1, hSqx, rfl⟩
  let S : Finset (LatticePoint n) := Sp ∪ Sq
  let a : LatticePoint n → ℝ := fun y =>
    α * (if y ∈ Sp then ap y else 0) + β * (if y ∈ Sq then aq y else 0)
  have hS : ∀ y ∈ S, 0 ≤ a y ∧ f y = (valOf f y : WithTop ℝ) := by
    intro y hy
    constructor
    · dsimp only [a]
      have h1 : 0 ≤ (if y ∈ Sp then ap y else 0) := by
        split_ifs with h; exact le_of_lt (hSp y h).1; exact le_refl 0
      have h2 : 0 ≤ (if y ∈ Sq then aq y else 0) := by
        split_ifs with h; exact le_of_lt (hSq y h).1; exact le_refl 0
      nlinarith
    · rcases Finset.mem_union.mp hy with h | h
      · rw [(hSp y h).2.1, valOf_coe (hSp y h).2.1]
      · rw [(hSq y h).2.1, valOf_coe (hSq y h).2.1]
  have hsum1 : (∑ y ∈ S, a y) = 1 := by
    simp only [a, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ y ∈ S, if y ∈ Sp then ap y else 0) = 1 := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left, hSp1]
    have h2 : (∑ y ∈ S, if y ∈ Sq then aq y else 0) = 1 := by
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_right, hSq1]
    rw [h1, h2]; linarith
  have hsumx : (∑ y ∈ S, a y • realPoint y) = α • p.1 + β • q.1 := by
    simp only [a, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    have h1 : (∑ y ∈ S, (if y ∈ Sp then ap y else 0) • realPoint y) = p.1 := by
      calc ∑ y ∈ S, (if y ∈ Sp then ap y else 0) • realPoint y
          = ∑ y ∈ S, if y ∈ Sp then ap y • realPoint y else 0 :=
              Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
        _ = ∑ y ∈ Sp, ap y • realPoint y := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left]
        _ = p.1 := hSpx
    have h2 : (∑ y ∈ S, (if y ∈ Sq then aq y else 0) • realPoint y) = q.1 := by
      calc ∑ y ∈ S, (if y ∈ Sq then aq y else 0) • realPoint y
          = ∑ y ∈ S, if y ∈ Sq then aq y • realPoint y else 0 :=
              Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
        _ = ∑ y ∈ Sq, aq y • realPoint y := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_right]
        _ = q.1 := hSqx
    rw [h1, h2]
  have hsumv : (∑ y ∈ S, a y * valOf f y) =
      α * (∑ y ∈ Sp, ap y * vp y) + β * (∑ y ∈ Sq, aq y * vq y) := by
    simp only [a, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (∑ y ∈ S, (if y ∈ Sp then ap y else 0) * valOf f y) = ∑ y ∈ Sp, ap y * vp y := by
      calc ∑ y ∈ S, (if y ∈ Sp then ap y else 0) * valOf f y
          = ∑ y ∈ S, if y ∈ Sp then ap y * valOf f y else 0 :=
              Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
        _ = ∑ y ∈ Sp, ap y * valOf f y := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_left]
        _ = ∑ y ∈ Sp, ap y * vp y :=
              Finset.sum_congr rfl fun y hy => by rw [valOf_coe (hSp y hy).2.1]
    have h2 : (∑ y ∈ S, (if y ∈ Sq then aq y else 0) * valOf f y) = ∑ y ∈ Sq, aq y * vq y := by
      calc ∑ y ∈ S, (if y ∈ Sq then aq y else 0) * valOf f y
          = ∑ y ∈ S, if y ∈ Sq then aq y * valOf f y else 0 :=
              Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
        _ = ∑ y ∈ Sq, aq y * valOf f y := by
              rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr Finset.subset_union_right]
        _ = ∑ y ∈ Sq, aq y * vq y :=
              Finset.sum_congr rfl fun y hy => by rw [valOf_coe (hSq y hy).2.1]
    rw [h1, h2]
  have hcomb := globalWeakDMC_implies_convex_comb hDMC hS hsum1
  rw [hsumx, hsumv] at hcomb
  show localExtension f (α • p.1 + β • q.1) ≤ ((α * p.2 + β * q.2 : ℝ) : WithTop ℝ)
  exact hcomb.trans (WithTop.coe_le_coe.mpr (by nlinarith))

/-! ### Section 4: Unit-cube convex closure, Carathéodory + Exact Farkas, and `localUJ → allD` -/

private def cornerReal {n : ℕ} (c : Corner n) : RealPoint n :=
  fun i => ((c i).val : ℝ)

private def cornerLattice {n : ℕ} (z : LatticePoint n) (c : Corner n) : LatticePoint n :=
  fun i => z i + ((c i).val : ℤ)

private def CubeFeasible {n : ℕ} (h : Corner n → WithTop ℝ) (x : RealPoint n) :
    Set (Corner n → ℝ) :=
  {a | (∀ c, 0 ≤ a c) ∧ (∀ c, h c = ⊤ → a c = 0) ∧
    (∑ c : Corner n, a c) = 1 ∧ (∑ c : Corner n, a c • cornerReal c) = x}

private noncomputable def cubeLinObj {n : ℕ} (h : Corner n → WithTop ℝ)
    (a : Corner n → ℝ) : ℝ :=
  ∑ c : Corner n, a c * valOf h c

private lemma isCompact_cubeFeasible {n : ℕ} (h : Corner n → WithTop ℝ) (x : RealPoint n) :
    IsCompact (CubeFeasible h x) := by
  have hbox : IsCompact (Set.pi Set.univ fun (_ : Corner n) => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : CubeFeasible h x ⊆ Set.pi Set.univ fun (_ : Corner n) => Set.Icc (0 : ℝ) 1 := by
    intro a ha c _
    refine ⟨ha.1 c, ?_⟩
    have hle : a c ≤ ∑ d : Corner n, a d :=
      Finset.single_le_sum (fun d _ => ha.1 d) (Finset.mem_univ c)
    linarith [ha.2.2.1]
  have hclosed : IsClosed (CubeFeasible h x) := by
    have h1 : IsClosed {a : Corner n → ℝ | ∀ c, 0 ≤ a c} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun c => isClosed_le continuous_const (continuous_apply c)
    have h2 : IsClosed {a : Corner n → ℝ | ∀ c, h c = ⊤ → a c = 0} := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun c => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply c) continuous_const
    have h3 : IsClosed {a : Corner n → ℝ | (∑ c : Corner n, a c) = 1} :=
      isClosed_eq (continuous_finsetSum _ fun c _ => continuous_apply c) continuous_const
    have h4 : IsClosed {a : Corner n → ℝ | (∑ c : Corner n, a c • cornerReal c) = x} :=
      isClosed_eq
        (continuous_finsetSum _ fun c _ => (continuous_apply c).smul continuous_const)
        continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  exact hbox.of_isClosed_subset hclosed hsub

private lemma continuous_cubeLinObj {n : ℕ} (h : Corner n → WithTop ℝ) :
    Continuous (cubeLinObj h) :=
  continuous_finsetSum _ fun c _ => (continuous_apply c).mul continuous_const

private noncomputable def cubeExt {n : ℕ} (h : Corner n → WithTop ℝ)
    (x : RealPoint n) : WithTop ℝ := by
  classical
  exact if (CubeFeasible h x).Nonempty
    then (sInf (cubeLinObj h '' CubeFeasible h x) : ℝ) else ⊤

private lemma cubeExt_eq_localExtension {n : ℕ}
    (f : LatticePoint n → WithTop ℝ) (z : LatticePoint n) (x : RealPoint n)
    (hx : ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) :
    cubeExt (atCorner f z) x = localExtension f (realPoint z + x) := by
  classical
  have hvals : cubeLinObj (atCorner f z) '' CubeFeasible (atCorner f z) x =
      localValues f (realPoint z + x) := by
    rw [localValues_eq_image_feasible]
    ext r
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hnbhd_c : ∀ c : Corner n, 0 < a c → cornerLattice z c ∈ nbhd (realPoint z + x) := by
        intro c hpos
        rw [mem_nbhd_iff]
        intro i
        have hxi : x i = ∑ d : Corner n, a d * ((d i).val : ℝ) := by
          have := congrFun ha.2.2.2 i; simpa [cornerReal] using this.symm
        have hdiff : (realPoint z + x) i - ((cornerLattice z c i : ℤ) : ℝ) =
            x i - ((c i).val : ℝ) := by
          simp only [Pi.add_apply, realPoint, cornerLattice]; push_cast; ring
        rw [hdiff, abs_lt]
        have hci : (c i).val = 0 ∨ (c i).val = 1 := by omega
        rcases hci with h0 | h1
        · rw [h0]; norm_num
          constructor
          · linarith [(hx i).1]
          · have hle : ∀ d : Corner n, a d * ((d i).val : ℝ) ≤ a d := by
              intro d
              have hd : ((d i).val : ℝ) ≤ 1 := by exact_mod_cast (by omega : (d i).val ≤ 1)
              nlinarith [ha.1 d]
            have hst : a c * ((c i).val : ℝ) < a c := by rw [h0]; simp [hpos]
            calc x i = ∑ d : Corner n, a d * ((d i).val : ℝ) := hxi
              _ < ∑ d : Corner n, a d := Finset.sum_lt_sum (fun d _ => hle d) ⟨c, Finset.mem_univ c, hst⟩
              _ = 1 := ha.2.2.1
        · rw [h1]; norm_num
          constructor
          · have hge : ∀ d : Corner n, 0 ≤ a d * ((d i).val : ℝ) := by
              intro d
              have hd : (0 : ℝ) ≤ ((d i).val : ℝ) := by positivity
              exact mul_nonneg (ha.1 d) hd
            have hst : 0 < a c * ((c i).val : ℝ) := by rw [h1]; simp [hpos]
            have hpos_x : 0 < x i := by
              rw [hxi]
              calc (0 : ℝ) = ∑ _ : Corner n, (0 : ℝ) := by simp
                _ < ∑ d : Corner n, a d * ((d i).val : ℝ) :=
                    Finset.sum_lt_sum (fun d _ => hge d) ⟨c, Finset.mem_univ c, hst⟩
            linarith
          · linarith [(hx i).2]
      let b : nbhd (realPoint z + x) → ℝ := fun y =>
        if hy : ∀ i : Fin n, 0 ≤ y.1 i - z i ∧ y.1 i - z i < 2
        then a (fun i => ⟨(y.1 i - z i).toNat, by
          have := hy i; omega⟩)
        else 0
      have hc_inj : Function.Injective (cornerLattice z) := by
        intro c1 c2 heq; funext i
        have := congrFun heq i
        dsimp only [cornerLattice] at this
        exact Fin.ext (by omega)
      have hb_at : ∀ c : Corner n, ∀ hy : cornerLattice z c ∈ nbhd (realPoint z + x),
          b ⟨cornerLattice z c, hy⟩ = a c := by
        intro c hy
        have hcond : ∀ i, 0 ≤ cornerLattice z c i - z i ∧ cornerLattice z c i - z i < 2 := by
          intro i; dsimp only [cornerLattice]; omega
        simp only [b, dif_pos hcond]
        congr 1; funext i; apply Fin.ext; dsimp only [cornerLattice]; omega
      have hb_zero_other : ∀ y : nbhd (realPoint z + x),
          (∀ c : Corner n, cornerLattice z c ≠ y.1) → b y = 0 := by
        intro y hno
        dsimp only [b]
        split_ifs with hy
        · exfalso
          let c : Corner n := fun i => ⟨(y.1 i - z i).toNat, by have := hy i; omega⟩
          apply hno c; funext i; dsimp only [cornerLattice, c]
          have := hy i; omega
        · rfl
      have hsum_eq : ∀ (F : LatticePoint n → ℝ),
          (∑ y : nbhd (realPoint z + x), b y * F y.1) =
            ∑ c : Corner n, a c * F (cornerLattice z c) := by
        intro F
        have hpos_img : ∀ c : Corner n, a c * F (cornerLattice z c) =
            if hy : cornerLattice z c ∈ nbhd (realPoint z + x)
            then b ⟨cornerLattice z c, hy⟩ * F (cornerLattice z c) else 0 := by
          intro c
          split_ifs with hy
          · rw [hb_at c hy]
          · have h0 : a c = 0 := by
              by_contra hne
              have hpos : 0 < a c := lt_of_le_of_ne (ha.1 c) (Ne.symm hne)
              exact hy (hnbhd_c c hpos)
            simp [h0]
        calc ∑ y : nbhd (realPoint z + x), b y * F y.1
            = ∑ y ∈ nbhd (realPoint z + x),
                if hy : y ∈ nbhd (realPoint z + x) then b ⟨y, hy⟩ * F y else 0 := by
                  rw [← Finset.sum_coe_sort (nbhd (realPoint z + x))]
                  refine Finset.sum_congr rfl fun y _ => by simp
          _ = ∑ y ∈ nbhd (realPoint z + x) ∩ (Finset.univ.image (cornerLattice z)),
                if hy : y ∈ nbhd (realPoint z + x) then b ⟨y, hy⟩ * F y else 0 := by
                  refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
                  intro y hy hnot
                  simp only [Finset.mem_inter, hy, true_and, Finset.mem_image, Finset.mem_univ,
                    true_and, not_exists] at hnot
                  simp [hy, hb_zero_other ⟨y, hy⟩ hnot]
          _ = ∑ y ∈ Finset.univ.image (cornerLattice z),
                if hy : y ∈ nbhd (realPoint z + x) then b ⟨y, hy⟩ * F y else 0 := by
                  refine Finset.sum_subset Finset.inter_subset_right ?_
                  intro y hy hnot
                  have hy2 : y ∉ nbhd (realPoint z + x) := by
                    intro h; exact hnot (Finset.mem_inter.mpr ⟨h, hy⟩)
                  simp [hy2]
          _ = ∑ c : Corner n,
                if hy : cornerLattice z c ∈ nbhd (realPoint z + x)
                then b ⟨cornerLattice z c, hy⟩ * F (cornerLattice z c) else 0 := by
                  rw [Finset.sum_image (fun c1 _ c2 _ h => hc_inj h)]
          _ = ∑ c : Corner n, a c * F (cornerLattice z c) :=
                Finset.sum_congr rfl fun c _ => (hpos_img c).symm
      refine ⟨b, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro y; dsimp only [b]; split_ifs with hy
        · exact ha.1 _
        · exact le_refl 0
      · intro y htop; dsimp only [b]; split_ifs with hy
        · apply ha.2.1
          show f (cornerLattice z _) = ⊤
          have heq : cornerLattice z (fun i => ⟨(y.1 i - z i).toNat, by have := hy i; omega⟩) = y.1 := by
            funext i; dsimp only [cornerLattice]; have := hy i; omega
          rw [heq]; exact htop
        · rfl
      · have := hsum_eq (fun _ => 1)
        simp only [mul_one] at this
        rw [this, ha.2.2.1]
      · funext i
        have := hsum_eq (fun y => (y i : ℝ))
        have hx_i : (∑ c : Corner n, a c * ((c i).val : ℝ)) = x i := by
          have := congrFun ha.2.2.2 i; simpa [cornerReal] using this
        have hcalc : (∑ c : Corner n, a c * ((cornerLattice z c i : ℤ) : ℝ)) = (z i : ℝ) + x i := by
          calc ∑ c : Corner n, a c * ((cornerLattice z c i : ℤ) : ℝ)
              = ∑ c : Corner n, (a c * (z i : ℝ) + a c * ((c i).val : ℝ)) :=
                  Finset.sum_congr rfl fun c _ => by dsimp only [cornerLattice]; push_cast; ring
            _ = (∑ c : Corner n, a c) * (z i : ℝ) + ∑ c : Corner n, a c * ((c i).val : ℝ) := by
                  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            _ = (z i : ℝ) + x i := by rw [ha.2.2.1, one_mul, hx_i]
        simpa [realPoint] using this.trans hcalc
      · exact hsum_eq (valOf f)
    · rintro ⟨b, hb, rfl⟩
      have hnbhd_in_cube : ∀ y ∈ nbhd (realPoint z + x),
          ∀ i : Fin n, 0 ≤ y i - z i ∧ y i - z i < 2 := by
        intro y hy i
        have hi := abs_lt.mp (mem_nbhd_iff.mp hy i)
        simp only [Pi.add_apply, realPoint] at hi
        have h1 : (-1 : ℝ) < ((y i - z i : ℤ) : ℝ) := by push_cast; linarith [(hx i).1]
        have h2 : ((y i - z i : ℤ) : ℝ) < 2 := by push_cast; linarith [(hx i).2]
        have h1' : -1 < y i - z i := by exact_mod_cast h1
        have h2' : y i - z i < 2 := by exact_mod_cast h2
        omega
      let a : Corner n → ℝ := fun c =>
        if hc : cornerLattice z c ∈ nbhd (realPoint z + x) then b ⟨cornerLattice z c, hc⟩ else 0
      have hc_inj : Function.Injective (cornerLattice z) := by
        intro c1 c2 heq; funext i
        have := congrFun heq i; dsimp only [cornerLattice] at this
        exact Fin.ext (by omega)
      have hnbhd_sub : nbhd (realPoint z + x) ⊆ Finset.univ.image (cornerLattice z) := by
        intro y hy
        rw [Finset.mem_image]
        have hcond := hnbhd_in_cube y hy
        refine ⟨fun i => ⟨(y i - z i).toNat, by have := hcond i; omega⟩, Finset.mem_univ _, ?_⟩
        funext i; dsimp only [cornerLattice]; have := hcond i; omega
      have hsum_eq : ∀ (F : LatticePoint n → ℝ),
          (∑ c : Corner n, a c * F (cornerLattice z c)) =
            ∑ y : nbhd (realPoint z + x), b y * F y.1 := by
        intro F
        calc ∑ c : Corner n, a c * F (cornerLattice z c)
            = ∑ c : Corner n,
                if hc : cornerLattice z c ∈ nbhd (realPoint z + x)
                then b ⟨cornerLattice z c, hc⟩ * F (cornerLattice z c) else 0 :=
                  Finset.sum_congr rfl fun c _ => by dsimp only [a]; split_ifs <;> simp
          _ = ∑ y ∈ Finset.univ.image (cornerLattice z),
                if hy : y ∈ nbhd (realPoint z + x) then b ⟨y, hy⟩ * F y else 0 := by
                  rw [Finset.sum_image (fun c1 _ c2 _ h => hc_inj h)]
          _ = ∑ y ∈ nbhd (realPoint z + x),
                if hy : y ∈ nbhd (realPoint z + x) then b ⟨y, hy⟩ * F y else 0 := by
                  refine (Finset.sum_subset hnbhd_sub ?_).symm
                  intro y _ hnot; simp [hnot]
          _ = ∑ y : nbhd (realPoint z + x), b y * F y.1 := by
                rw [← Finset.sum_coe_sort (nbhd (realPoint z + x))]
                refine Finset.sum_congr rfl fun y _ => by simp
      refine ⟨a, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · intro c; dsimp only [a]; split_ifs with hc; exact hb.1 ⟨_, hc⟩; exact le_refl 0
      · intro c htop; dsimp only [a]; split_ifs with hc
        · exact hb.2.1 ⟨_, hc⟩ htop
        · rfl
      · have := hsum_eq (fun _ => 1)
        simp only [mul_one] at this
        rw [this, hb.2.2.1]
      · funext i
        have h1 := hsum_eq (fun y => (y i : ℝ))
        have h2 : (∑ y : nbhd (realPoint z + x), b y * (y.1 i : ℝ)) = (z i : ℝ) + x i := by
          have := congrFun hb.2.2.2 i; simpa [realPoint] using this
        have h3 : (∑ c : Corner n, a c * ((cornerLattice z c i : ℤ) : ℝ)) =
            (z i : ℝ) + ∑ c : Corner n, a c * ((c i).val : ℝ) := by
          have hsum1 : (∑ c : Corner n, a c) = 1 := by
            have := hsum_eq (fun _ => 1); simp only [mul_one] at this; rw [this, hb.2.2.1]
          calc ∑ c : Corner n, a c * ((cornerLattice z c i : ℤ) : ℝ)
              = ∑ c : Corner n, (a c * (z i : ℝ) + a c * ((c i).val : ℝ)) :=
                  Finset.sum_congr rfl fun c _ => by dsimp only [cornerLattice]; push_cast; ring
            _ = (∑ c : Corner n, a c) * (z i : ℝ) + ∑ c : Corner n, a c * ((c i).val : ℝ) := by
                  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            _ = (z i : ℝ) + ∑ c : Corner n, a c * ((c i).val : ℝ) := by rw [hsum1, one_mul]
        have hres : (∑ c : Corner n, a c * ((c i).val : ℝ)) = x i := by linarith
        simpa [cornerReal] using hres
      · exact hsum_eq (valOf f)
  unfold cubeExt localExtension
  by_cases hne : (CubeFeasible (atCorner f z) x).Nonempty
  · have hne' : (localValues f (realPoint z + x)).Nonempty := by
      rw [← hvals]; exact hne.image _
    rw [if_pos hne, if_pos hne', hvals]
  · have hne' : ¬ (localValues f (realPoint z + x)).Nonempty := by
      rw [← hvals]; intro h; exact hne h.of_image
    rw [if_neg hne, if_neg hne']

private lemma cubeExt_bddBelow {n : ℕ} (h : Corner n → WithTop ℝ) (x : RealPoint n) :
    BddBelow (cubeLinObj h '' CubeFeasible h x) :=
  ((isCompact_cubeFeasible h x).image (continuous_cubeLinObj h)).bddBelow

private lemma cubeExt_le_of_mem {n : ℕ} {h : Corner n → WithTop ℝ} {x : RealPoint n}
    {a : Corner n → ℝ} (ha : a ∈ CubeFeasible h x) :
    cubeExt h x ≤ (cubeLinObj h a : WithTop ℝ) := by
  classical
  unfold cubeExt
  rw [if_pos ⟨a, ha⟩]
  exact WithTop.coe_le_coe.mpr (csInf_le (cubeExt_bddBelow h x) ⟨a, ha, rfl⟩)

private lemma cubeExt_attained {n : ℕ} {h : Corner n → WithTop ℝ} {x : RealPoint n} {r : ℝ}
    (hr : cubeExt h x = (r : WithTop ℝ)) :
    ∃ a ∈ CubeFeasible h x, cubeLinObj h a = r ∧
      ∀ b ∈ CubeFeasible h x, r ≤ cubeLinObj h b := by
  classical
  have hne : (CubeFeasible h x).Nonempty := by
    by_contra hne; unfold cubeExt at hr; rw [if_neg hne] at hr; exact WithTop.top_ne_coe hr
  have hreq : sInf (cubeLinObj h '' CubeFeasible h x) = r := by
    unfold cubeExt at hr; rw [if_pos hne] at hr; exact WithTop.coe_injective hr
  obtain ⟨a₀, ha₀, hmin⟩ := (isCompact_cubeFeasible h x).exists_isMinOn hne
    (continuous_cubeLinObj h).continuousOn
  have heq : cubeLinObj h a₀ = r := by
    rw [← hreq]
    refine le_antisymm (le_csInf (hne.image _) ?_) (csInf_le (cubeExt_bddBelow h x) ⟨a₀, ha₀, rfl⟩)
    rintro _ ⟨b, hb, rfl⟩; exact hmin hb
  exact ⟨a₀, ha₀, heq, fun b hb => heq ▸ hmin hb⟩

private lemma cubeExt_at_corner {n : ℕ} (h : Corner n → WithTop ℝ) (c : Corner n) :
    cubeExt h (cornerReal c) = h c := by
  classical
  have huniq : ∀ a ∈ CubeFeasible h (cornerReal c), a = fun d => if d = c then 1 else 0 := by
    intro a ha
    have hzero : ∀ d : Corner n, d ≠ c → a d = 0 := by
      intro d hdc
      obtain ⟨i, hi⟩ : ∃ i, d i ≠ c i := by
        by_contra hall; push Not at hall; exact hdc (funext hall)
      have hxi : (∑ e : Corner n, a e * ((e i).val : ℝ)) = ((c i).val : ℝ) := by
        have := congrFun ha.2.2.2 i; simpa [cornerReal] using this
      have hci : (c i).val = 0 ∨ (c i).val = 1 := by omega
      rcases hci with h0 | h1
      · have hdi : (d i).val = 1 := by omega
        have hsum0 : (∑ e : Corner n, a e * ((e i).val : ℝ)) = 0 := by rw [hxi, h0]; simp
        have hterm : a d * ((d i).val : ℝ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => mul_nonneg (ha.1 e) (by positivity))).mp
            hsum0 d (Finset.mem_univ d)
        rw [hdi] at hterm; simpa using hterm
      · have hdi : (d i).val = 0 := by omega
        have hsum0 : (∑ e : Corner n, a e * (1 - ((e i).val : ℝ))) = 0 := by
          calc ∑ e : Corner n, a e * (1 - ((e i).val : ℝ))
              = (∑ e : Corner n, a e) - ∑ e : Corner n, a e * ((e i).val : ℝ) := by
                  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
            _ = 1 - 1 := by rw [ha.2.2.1, hxi, h1]; norm_num
            _ = 0 := by ring
        have hnn : ∀ e : Corner n, 0 ≤ a e * (1 - ((e i).val : ℝ)) := fun e => by
          have he1 : (e i).val ≤ 1 := by omega
          have he1r : ((e i).val : ℝ) ≤ 1 := by exact_mod_cast he1
          exact mul_nonneg (ha.1 e) (by linarith)
        have hterm : a d * (1 - ((d i).val : ℝ)) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => hnn e)).mp hsum0 d (Finset.mem_univ d)
        rw [hdi] at hterm; simpa using hterm
    funext d
    by_cases hdc : d = c
    · subst hdc
      have := ha.2.2.1
      rw [Finset.sum_eq_single d (fun e _ he => hzero e he) (by simp)] at this
      simp [this]
    · simp [hdc, hzero d hdc]
  cases hhc : h c with
  | top =>
    unfold cubeExt; rw [if_neg]
    rintro ⟨a, ha⟩
    have haeq := huniq a ha
    have h0 := ha.2.1 c hhc
    rw [haeq] at h0; norm_num at h0
  | coe r =>
    have hmem : (fun d => if d = c then (1 : ℝ) else 0) ∈ CubeFeasible h (cornerReal c) := by
      refine ⟨fun d => by dsimp only; split_ifs <;> norm_num, fun d htop => ?_, by simp, by simp⟩
      have hdc : d ≠ c := fun heq => by rw [heq, hhc] at htop; exact WithTop.coe_ne_top htop
      simp [hdc]
    have himg : cubeLinObj h '' CubeFeasible h (cornerReal c) = {r} := by
      ext s; constructor
      · rintro ⟨a, ha, rfl⟩
        rw [huniq a ha]; simp [cubeLinObj, valOf_coe hhc]
      · intro hs; rw [Set.mem_singleton_iff] at hs; subst hs
        refine ⟨fun d => if d = c then 1 else 0, hmem, ?_⟩
        simp [cubeLinObj, valOf_coe hhc]
    unfold cubeExt
    rw [if_pos ⟨_, hmem⟩, himg, csInf_singleton]

private def CubeUJ {n : ℕ} (h : Corner n → WithTop ℝ) : Prop :=
  ∀ u v : LatticePoint n, (∀ i, 0 ≤ u i ∧ u i ≤ 2) → (∀ i, 0 ≤ v i ∧ v i ≤ 2) →
    cubeExt h (fun i => (roundedMidpoint true (u i + v i) : ℝ) / 2) +
      cubeExt h (fun i => (roundedMidpoint false (u i + v i) : ℝ) / 2) ≤
      cubeExt h (fun i => (u i : ℝ) / 2) + cubeExt h (fun i => (v i : ℝ) / 2)

private lemma localUJ_implies_cubeUJ {n : ℕ} {f : LatticePoint n → WithTop ℝ}
    (hUJ : UJConvex (fun x : LatticePoint n => localExtension f (fun i => (x i : ℝ) / 2)))
    (z : LatticePoint n) : CubeUJ (atCorner f z) := by
  intro u v hu hv
  let u' : LatticePoint n := fun i => 2 * z i + u i
  let v' : LatticePoint n := fun i => 2 * z i + v i
  have hstep := hUJ u' v'
  dsimp only at hstep
  have hshift : ∀ b : Bool, ∀ i : Fin n,
      roundedMidpoint b (u' i + v' i) = 2 * z i + roundedMidpoint b (u i + v i) := by
    intro b i; dsimp only [u', v']
    cases b
    · rcases roundedMidpoint_false_spec (2 * z i + u i + (2 * z i + v i)) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;>
      rcases roundedMidpoint_false_spec (u i + v i) with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> omega
    · rcases roundedMidpoint_true_spec (2 * z i + u i + (2 * z i + v i)) with ⟨_, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;>
      rcases roundedMidpoint_true_spec (u i + v i) with ⟨_, h2⟩ | ⟨_, _, h2⟩ | ⟨_, _, h2⟩ <;> omega
  have hpt : ∀ w : LatticePoint n, (∀ i, 0 ≤ w i ∧ w i ≤ 2) →
      localExtension f (fun i => ((2 * z i + w i : ℤ) : ℝ) / 2) =
        cubeExt (atCorner f z) (fun i => (w i : ℝ) / 2) := by
    intro w hw
    have heq : (fun i : Fin n => ((2 * z i + w i : ℤ) : ℝ) / 2) =
        realPoint z + fun i => (w i : ℝ) / 2 := by
      funext i; simp only [Pi.add_apply, realPoint]; push_cast; ring
    rw [heq, ← cubeExt_eq_localExtension f z]
    intro i
    have h1 : (0 : ℝ) ≤ (w i : ℝ) := by exact_mod_cast (hw i).1
    have h2 : (w i : ℝ) ≤ 2 := by exact_mod_cast (hw i).2
    constructor <;> linarith
  have h1 : (fun i => (roundedMidpoint true (u' i + v' i) : ℝ) / 2) =
      fun i => ((2 * z i + roundedMidpoint true (u i + v i) : ℤ) : ℝ) / 2 := by
    funext i; rw [hshift true i]
  have h2 : (fun i => (roundedMidpoint false (u' i + v' i) : ℝ) / 2) =
      fun i => ((2 * z i + roundedMidpoint false (u i + v i) : ℤ) : ℝ) / 2 := by
    funext i; rw [hshift false i]
  rw [h1, h2, hpt _ (fun i => roundedMidpoint_in_012 true _ _ (hu i) (hv i)),
      hpt _ (fun i => roundedMidpoint_in_012 false _ _ (hu i) (hv i)),
      hpt u hu, hpt v hv] at hstep
  exact hstep

/-! #### Baker-Pixley, majority-closedness, and relative opposite pair -/

private def majBit (a b c : Fin 2) : Fin 2 :=
  ⟨if a.val + b.val + c.val ≥ 2 then 1 else 0, by split_ifs <;> omega⟩

private def majCorner {n : ℕ} (x y w : Corner n) : Corner n :=
  fun i => majBit (x i) (y i) (w i)

private lemma baker_pixley_finset {n : ℕ} {X : Set (Corner n)}
    (hmaj : ∀ x ∈ X, ∀ y ∈ X, ∀ w ∈ X, majCorner x y w ∈ X)
    (hne : X.Nonempty)
    {t : Corner n} (hpair : ∀ i j : Fin n, ∃ x ∈ X, x i = t i ∧ x j = t j) :
    ∀ S : Finset (Fin n), ∃ x ∈ X, ∀ i ∈ S, x i = t i := by
  classical
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h m ih =>
    by_cases hm0 : m = 0
    · rcases hne with ⟨x, hx⟩
      refine ⟨x, hx, fun i hi => ?_⟩
      have hS0 : S = ∅ := Finset.card_eq_zero.mp (hcard.trans hm0)
      rw [hS0] at hi; exact False.elim (Finset.notMem_empty i hi)
    by_cases hm1 : m = 1
    · obtain ⟨i0, rfl⟩ := Finset.card_eq_one.mp (hcard.trans hm1)
      rcases hpair i0 i0 with ⟨x, hx, hi0, _⟩
      exact ⟨x, hx, fun i hi => by rw [Finset.mem_singleton.mp hi]; exact hi0⟩
    by_cases hm2 : m = 2
    · obtain ⟨i1, i2, -, rfl⟩ := Finset.card_eq_two.mp (hcard.trans hm2)
      rcases hpair i1 i2 with ⟨x, hx, h1, h2⟩
      refine ⟨x, hx, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact h1
      · rw [Finset.mem_singleton.mp hi]; exact h2
    have hm3 : 3 ≤ m := by omega
    have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i1, hi1⟩ := hS_ne
    have hS1_ne : (S.erase i1).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi1]; omega)
    obtain ⟨i2, hi2'⟩ := hS1_ne
    have hi2 : i2 ∈ S := Finset.mem_of_mem_erase hi2'
    have h12 : i2 ≠ i1 := Finset.ne_of_mem_erase hi2'
    have hS2_ne : ((S.erase i1).erase i2).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi2', Finset.card_erase_of_mem hi1]; omega)
    obtain ⟨i3, hi3''⟩ := hS2_ne
    have hi3 : i3 ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi3'')
    have h32 : i3 ≠ i2 := Finset.ne_of_mem_erase hi3''
    have h31 : i3 ≠ i1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi3'')
    obtain ⟨x1, hx1, h1⟩ := ih (S.erase i1).card (by rw [Finset.card_erase_of_mem hi1]; omega) (S.erase i1) rfl
    obtain ⟨x2, hx2, h2⟩ := ih (S.erase i2).card (by rw [Finset.card_erase_of_mem hi2]; omega) (S.erase i2) rfl
    obtain ⟨x3, hx3, h3⟩ := ih (S.erase i3).card (by rw [Finset.card_erase_of_mem hi3]; omega) (S.erase i3) rfl
    refine ⟨majCorner x1 x2 x3, hmaj x1 hx1 x2 hx2 x3 hx3, fun i hi => ?_⟩
    by_cases h_i1 : i = i1
    · rw [h_i1]
      have e2 : x2 i1 = t i1 := h2 i1 (Finset.mem_erase.mpr ⟨h12.symm, hi1⟩)
      have e3 : x3 i1 = t i1 := h3 i1 (Finset.mem_erase.mpr ⟨h31.symm, hi1⟩)
      apply Fin.ext; dsimp only [majCorner, majBit]; rw [e2, e3]; split_ifs <;> omega
    · by_cases h_i2 : i = i2
      · rw [h_i2]
        have e1 : x1 i2 = t i2 := h1 i2 (Finset.mem_erase.mpr ⟨h12, hi2⟩)
        have e3 : x3 i2 = t i2 := h3 i2 (Finset.mem_erase.mpr ⟨h32.symm, hi2⟩)
        apply Fin.ext; dsimp only [majCorner, majBit]; rw [e1, e3]; split_ifs <;> omega
      · have e1 : x1 i = t i := h1 i (Finset.mem_erase.mpr ⟨h_i1, hi⟩)
        have e2 : x2 i = t i := h2 i (Finset.mem_erase.mpr ⟨h_i2, hi⟩)
        apply Fin.ext; dsimp only [majCorner, majBit]; rw [e1, e2]; split_ifs <;> omega

private lemma baker_pixley {n : ℕ} {X : Set (Corner n)}
    (hmaj : ∀ x ∈ X, ∀ y ∈ X, ∀ w ∈ X, majCorner x y w ∈ X)
    (hne : X.Nonempty)
    {t : Corner n} (hpair : ∀ i j : Fin n, ∃ x ∈ X, x i = t i ∧ x j = t j) :
    t ∈ X := by
  obtain ⟨x, hx, hxt⟩ := baker_pixley_finset hmaj hne hpair Finset.univ
  have : x = t := funext fun i => hxt i (Finset.mem_univ i)
  rwa [← this]

private noncomputable def nonConstCoords {n : ℕ} (X : Set (Corner n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => ∃ x ∈ X, ∃ y ∈ X, x i ≠ y i

private lemma mem_nonConstCoords_iff {n : ℕ} {X : Set (Corner n)} {i : Fin n} :
    i ∈ nonConstCoords X ↔ ∃ x ∈ X, ∃ y ∈ X, x i ≠ y i := by
  classical
  simp [nonConstCoords]

private noncomputable def relCenter {n : ℕ} (X : Set (Corner n)) : RealPoint n := by
  classical
  exact fun i =>
    if i ∈ nonConstCoords X then (1 : ℝ) / 2
    else if ∃ x ∈ X, x i = 1 then 1 else 0

private def flipBit (b : Fin 2) : Fin 2 := ⟨1 - b.val, by omega⟩

private noncomputable def relOpp {n : ℕ} (X : Set (Corner n)) (x : Corner n) : Corner n := by
  classical
  exact fun i => if i ∈ nonConstCoords X then flipBit (x i) else x i

private lemma rel_opp_from_maj_and_center {n : ℕ} {X : Set (Corner n)}
    (hmaj : ∀ x ∈ X, ∀ y ∈ X, ∀ w ∈ X, majCorner x y w ∈ X)
    {a : Corner n → ℝ} (ha0 : ∀ c, 0 ≤ a c) (haX : ∀ c, 0 < a c → c ∈ X)
    (hsum1 : (∑ c : Corner n, a c) = 1)
    (hcenter : (∑ c : Corner n, a c • cornerReal c) = relCenter X) :
    ∃ d ∈ X, relOpp X d ∈ X := by
  classical
  obtain ⟨d, hdpos⟩ : ∃ d : Corner n, 0 < a d := by
    by_contra hall; push Not at hall
    have h0 : (∑ c : Corner n, a c) = 0 :=
      Finset.sum_eq_zero fun c _ => le_antisymm (hall c) (ha0 c)
    linarith
  have hdX : d ∈ X := haX d hdpos
  refine ⟨d, hdX, baker_pixley hmaj ⟨d, hdX⟩ fun i j => ?_⟩
  have hconst : ∀ k : Fin n, k ∉ nonConstCoords X → ∀ x ∈ X, x k = d k := by
    intro k hk x hx
    simp only [nonConstCoords, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
      not_and, not_not] at hk
    exact hk x hx d hdX
  by_cases hi : i ∈ nonConstCoords X
  · by_cases hj : j ∈ nonConstCoords X
    · -- Both i, j non-constant: marginal symmetry p(1-u, 1-v) = p(u, v)
      let p : Fin 2 → Fin 2 → ℝ := fun u v =>
        ∑ c ∈ Finset.univ.filter (fun c : Corner n => c i = u ∧ c j = v), a c
      have htot : p 0 0 + p 0 1 + p 1 0 + p 1 1 = 1 := by
        rw [← hsum1]
        have hpart : ∀ c : Corner n,
            a c = (if c i = 0 ∧ c j = 0 then a c else 0) +
                  (if c i = 0 ∧ c j = 1 then a c else 0) +
                  (if c i = 1 ∧ c j = 0 then a c else 0) +
                  (if c i = 1 ∧ c j = 1 then a c else 0) := by
          intro c
          rcases fin2_cases (c i) with h1 | h1 <;> rcases fin2_cases (c j) with h2 | h2 <;> simp [h1, h2]
        calc p 0 0 + p 0 1 + p 1 0 + p 1 1
            = ∑ c : Corner n, ((if c i = 0 ∧ c j = 0 then a c else 0) +
                (if c i = 0 ∧ c j = 1 then a c else 0) +
                (if c i = 1 ∧ c j = 0 then a c else 0) +
                (if c i = 1 ∧ c j = 1 then a c else 0)) := by
              simp only [p, Finset.sum_filter, Finset.sum_add_distrib]
          _ = ∑ c : Corner n, a c := Finset.sum_congr rfl fun c _ => (hpart c).symm
      have hmi : p 1 0 + p 1 1 = 1 / 2 := by
        have hci := congrFun hcenter i
        simp only [relCenter, if_pos hi, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cornerReal] at hci
        rw [← hci]
        have hpart : ∀ c : Corner n,
            a c * ((c i).val : ℝ) =
              (if c i = 1 ∧ c j = 0 then a c else 0) + (if c i = 1 ∧ c j = 1 then a c else 0) := by
          intro c
          rcases fin2_cases (c i) with h1 | h1 <;> rcases fin2_cases (c j) with h2 | h2 <;> simp [h1, h2]
        simp only [p, Finset.sum_filter, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => (hpart c).symm
      have hmj : p 0 1 + p 1 1 = 1 / 2 := by
        have hcj := congrFun hcenter j
        simp only [relCenter, if_pos hj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cornerReal] at hcj
        rw [← hcj]
        have hpart : ∀ c : Corner n,
            a c * ((c j).val : ℝ) =
              (if c i = 0 ∧ c j = 1 then a c else 0) + (if c i = 1 ∧ c j = 1 then a c else 0) := by
          intro c
          rcases fin2_cases (c i) with h1 | h1 <;> rcases fin2_cases (c j) with h2 | h2 <;> simp [h1, h2]
        simp only [p, Finset.sum_filter, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ => (hpart c).symm
      have hsym : p (flipBit (d i)) (flipBit (d j)) = p (d i) (d j) := by
        rcases fin2_cases (d i) with h1 | h1 <;> rcases fin2_cases (d j) with h2 | h2 <;>
          (simp only [h1, h2, flipBit]; norm_num; linarith)
      have hp_pos : 0 < p (d i) (d j) := by
        have hmem : d ∈ Finset.univ.filter (fun c : Corner n => c i = d i ∧ c j = d j) := by simp
        have hle : a d ≤ p (d i) (d j) :=
          Finset.single_le_sum (fun c _ => ha0 c) hmem
        linarith
      have hp_opp_pos : 0 < p (flipBit (d i)) (flipBit (d j)) := hsym ▸ hp_pos
      obtain ⟨w, hwmem, hwpos⟩ : ∃ w ∈ Finset.univ.filter
          (fun c : Corner n => c i = flipBit (d i) ∧ c j = flipBit (d j)), 0 < a w := by
        by_contra hall; push Not at hall
        have h0 : p (flipBit (d i)) (flipBit (d j)) = 0 :=
          Finset.sum_eq_zero fun c hc => le_antisymm (hall c hc) (ha0 c)
        linarith
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwmem
      exact ⟨w, haX w hwpos, by simp [relOpp, hi, hwmem.1], by simp [relOpp, hj, hwmem.2]⟩
    · -- i ∈ I, j ∉ I
      have hi_mem : i ∈ nonConstCoords X := hi
      simp only [nonConstCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases hi with ⟨x1, hx1, x2, hx2, hne⟩
      have hpick : ∃ w ∈ X, w i = flipBit (d i) := by
        by_cases h1 : x1 i = flipBit (d i)
        · exact ⟨x1, hx1, h1⟩
        · refine ⟨x2, hx2, ?_⟩
          have hx1d : x1 i = d i := by
            have := (x1 i).isLt; have := (d i).isLt
            apply Fin.ext; dsimp only [flipBit] at h1
            have : (x1 i).val ≠ 1 - (d i).val := fun hv => h1 (Fin.ext hv)
            omega
          apply Fin.ext; dsimp only [flipBit]
          have hx2ne : (x2 i).val ≠ (x1 i).val := fun hv => hne (Fin.ext hv.symm)
          rw [hx1d] at hx2ne
          have := (x2 i).isLt; have := (d i).isLt; omega
      rcases hpick with ⟨w, hwX, hwi⟩
      exact ⟨w, hwX, by simp [relOpp, hwi, hi_mem],
        by simp [relOpp, hj, hconst j hj w hwX]⟩
  · by_cases hj : j ∈ nonConstCoords X
    · have hj_mem : j ∈ nonConstCoords X := hj
      simp only [nonConstCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rcases hj with ⟨x1, hx1, x2, hx2, hne⟩
      have hpick : ∃ w ∈ X, w j = flipBit (d j) := by
        by_cases h1 : x1 j = flipBit (d j)
        · exact ⟨x1, hx1, h1⟩
        · refine ⟨x2, hx2, ?_⟩
          have hx1d : x1 j = d j := by
            have := (x1 j).isLt; have := (d j).isLt
            apply Fin.ext; dsimp only [flipBit] at h1
            have : (x1 j).val ≠ 1 - (d j).val := fun hv => h1 (Fin.ext hv)
            omega
          apply Fin.ext; dsimp only [flipBit]
          have hx2ne : (x2 j).val ≠ (x1 j).val := fun hv => hne (Fin.ext hv.symm)
          rw [hx1d] at hx2ne
          have := (x2 j).isLt; have := (d j).isLt; omega
      rcases hpick with ⟨w, hwX, hwj⟩
      exact ⟨w, hwX, by simp [relOpp, hi, hconst i hi w hwX],
        by simp [relOpp, hwj, hj_mem]⟩
    · exact ⟨d, hdX, by simp [relOpp, hi], by simp [relOpp, hj]⟩

/-! #### From closure of `{u ∈ {0,1,2}^n | u/2 ∈ conv(A)}` under `odd_mid` and `even_mid` to maj + center -/

private lemma cube_mid_closed_props {n : ℕ} {A : Set (Corner n)} (hAne : A.Nonempty)
    (hclosed : ∀ u v : LatticePoint n, (∀ i, 0 ≤ u i ∧ u i ≤ 2) → (∀ i, 0 ≤ v i ∧ v i ≤ 2) →
      (∃ a : Corner n → ℝ, (∀ c, 0 ≤ a c) ∧ (∀ c, 0 < a c → c ∈ A) ∧
        (∑ c, a c) = 1 ∧ (∑ c, a c • cornerReal c) = fun i => (u i : ℝ) / 2) →
      (∃ a : Corner n → ℝ, (∀ c, 0 ≤ a c) ∧ (∀ c, 0 < a c → c ∈ A) ∧
        (∑ c, a c) = 1 ∧ (∑ c, a c • cornerReal c) = fun i => (v i : ℝ) / 2) →
      (∃ a : Corner n → ℝ, (∀ c, 0 ≤ a c) ∧ (∀ c, 0 < a c → c ∈ A) ∧
        (∑ c, a c) = 1 ∧ (∑ c, a c • cornerReal c) =
          fun i => (roundedMidpoint true (u i + v i) : ℝ) / 2) ∧
      (∃ a : Corner n → ℝ, (∀ c, 0 ≤ a c) ∧ (∀ c, 0 < a c → c ∈ A) ∧
        (∑ c, a c) = 1 ∧ (∑ c, a c • cornerReal c) =
          fun i => (roundedMidpoint false (u i + v i) : ℝ) / 2)) :
    (∀ x ∈ A, ∀ y ∈ A, ∀ w ∈ A, majCorner x y w ∈ A) ∧
    (∃ a : Corner n → ℝ, (∀ c, 0 ≤ a c) ∧ (∀ c, 0 < a c → c ∈ A) ∧
      (∑ c, a c) = 1 ∧ (∑ c, a c • cornerReal c) = relCenter A) := by
  classical
  let indA : Corner n → WithTop ℝ := fun c => if c ∈ A then (0 : ℝ) else ⊤
  have hmem_corner : ∀ c : Corner n,
      (∃ a : Corner n → ℝ, (∀ d, 0 ≤ a d) ∧ (∀ d, 0 < a d → d ∈ A) ∧
        (∑ d, a d) = 1 ∧ (∑ d, a d • cornerReal d) = fun i => ((2 * (c i).val : ℤ) : ℝ) / 2) ↔
      c ∈ A := by
    intro c
    have hpt : (fun i : Fin n => ((2 * (c i).val : ℤ) : ℝ) / 2) = cornerReal c := by
      funext i; simp [cornerReal]
    rw [hpt]
    constructor
    · rintro ⟨a, ha0, haA, h1, hsum⟩
      have hfeas : a ∈ CubeFeasible indA (cornerReal c) := by
        refine ⟨ha0, fun d htop => ?_, h1, hsum⟩
        have hd : d ∉ A := by
          intro hdA; simp [indA, hdA] at htop
        by_contra hne
        exact hd (haA d (lt_of_le_of_ne (ha0 d) (Ne.symm hne)))
      have hle := cubeExt_le_of_mem hfeas
      rw [cubeExt_at_corner] at hle
      by_contra hcA
      simp only [indA, if_neg hcA] at hle
      exact WithTop.coe_ne_top (top_unique hle)
    · intro hcA
      refine ⟨fun d => if d = c then 1 else 0,
        fun d => by dsimp only; split_ifs <;> norm_num,
        fun d hpos => by dsimp only at hpos; split_ifs at hpos with h; rwa [h]; norm_num at hpos,
        by simp, by simp⟩
  constructor
  · intro x hx y hy w hw
    let u0 : LatticePoint n := fun i => 2 * ((x i).val : ℤ)
    let v0 : LatticePoint n := fun i => 2 * ((y i).val : ℤ)
    let w0 : LatticePoint n := fun i => 2 * ((w i).val : ℤ)
    have hu0 : ∀ i, 0 ≤ u0 i ∧ u0 i ≤ 2 := fun i => by dsimp only [u0]; omega
    have hv0 : ∀ i, 0 ≤ v0 i ∧ v0 i ≤ 2 := fun i => by dsimp only [v0]; omega
    have hw0 : ∀ i, 0 ≤ w0 i ∧ w0 i ≤ 2 := fun i => by dsimp only [w0]; omega
    have hx' := (hmem_corner x).mpr hx
    have hy' := (hmem_corner y).mpr hy
    have hw' := (hmem_corner w).mpr hw
    have hxy := (hclosed u0 v0 hu0 hv0 hx' hy').1
    let p1 : LatticePoint n := fun i => roundedMidpoint true (u0 i + v0 i)
    have hp1_eq : ∀ i, p1 i = ((x i).val : ℤ) + ((y i).val : ℤ) := fun i => by
      dsimp only [p1, u0, v0]
      have : 2 * ((x i).val : ℤ) + 2 * ((y i).val : ℤ) = 2 * (((x i).val : ℤ) + ((y i).val : ℤ)) := by ring
      rw [this, roundedMidpoint_even]
    have hp1_b : ∀ i, 0 ≤ p1 i ∧ p1 i ≤ 2 := fun i => roundedMidpoint_in_012 true _ _ (hu0 i) (hv0 i)
    have hp2 := (hclosed p1 w0 hp1_b hw0 hxy hw').2
    let p2 : LatticePoint n := fun i => roundedMidpoint false (p1 i + w0 i)
    have hp2_b : ∀ i, 0 ≤ p2 i ∧ p2 i ≤ 2 := fun i => roundedMidpoint_in_012 false _ _ (hp1_b i) (hw0 i)
    have hp3 := (hclosed p1 p2 hp1_b hp2_b hxy hp2).2
    have hp3_eq : (fun i : Fin n => (roundedMidpoint false (p1 i + p2 i) : ℝ) / 2) =
        fun i => ((2 * ((majCorner x y w i).val : ℤ) : ℤ) : ℝ) / 2 := by
      funext i
      congr 1
      have hmaj_i := roundedMidpoint_maj_eq ((x i).val : ℤ) ((y i).val : ℤ) ((w i).val : ℤ)
        (by omega) (by omega) (by omega)
      have heq_int : roundedMidpoint false (p1 i + p2 i) = 2 * ((majCorner x y w i).val : ℤ) := by
        dsimp only [p2, w0]; rw [hp1_eq i, hmaj_i]
        dsimp only [majCorner, majBit]; split_ifs <;> omega
      exact_mod_cast heq_int
    rw [hp3_eq] at hp3
    exact (hmem_corner (majCorner x y w)).mp hp3
  · -- Fold odd_mid over finite set A to reach relCenter A
    let Afin : Finset (Corner n) := Finset.univ.filter fun c => c ∈ A
    have hAfin_ne : Afin.Nonempty := by
      rcases hAne with ⟨c, hc⟩; exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
    have hfold : ∀ S : Finset (Corner n), S.Nonempty → (∀ c ∈ S, c ∈ A) →
        ∃ u : LatticePoint n, (∀ i, 0 ≤ u i ∧ u i ≤ 2) ∧
          (∀ i, (∃ c ∈ S, ∃ d ∈ S, c i ≠ d i) → u i = 1) ∧
          (∀ i, (∀ c ∈ S, ∀ d ∈ S, c i = d i) → ∀ c ∈ S, u i = 2 * ((c i).val : ℤ)) ∧
          (∃ a : Corner n → ℝ, (∀ c, 0 ≤ a c) ∧ (∀ c, 0 < a c → c ∈ A) ∧
            (∑ c, a c) = 1 ∧ (∑ c, a c • cornerReal c) = fun i => (u i : ℝ) / 2) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro hne; exact False.elim (Finset.not_nonempty_empty hne)
      | @insert c S hcS ih =>
        intro _ hSA
        by_cases hSempty : S = ∅
        · subst hSempty
          refine ⟨fun i => 2 * ((c i).val : ℤ), fun i => by dsimp only; have hlt : (c i).val < 2 := (c i).isLt; omega, ?_, ?_,
            (hmem_corner c).mpr (hSA c (Finset.mem_singleton_self c))⟩
          · intro i ⟨x, hx, y, hy, hxy⟩
            rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
            exact False.elim (hxy rfl)
          · intro i _ x hx; rw [Finset.mem_singleton.mp hx]
        · have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSempty
          obtain ⟨u, huB, huDiff, huSame, huRep⟩ := ih hSne (fun d hd => hSA d (Finset.mem_insert_of_mem hd))
          let v : LatticePoint n := fun i => 2 * ((c i).val : ℤ)
          have hvB : ∀ i, 0 ≤ v i ∧ v i ≤ 2 := fun i => by dsimp only [v]; omega
          have hvRep := (hmem_corner c).mpr (hSA c (Finset.mem_insert_self c S))
          have hmid := (hclosed u v huB hvB huRep hvRep).1
          refine ⟨fun i => roundedMidpoint true (u i + v i),
            fun i => roundedMidpoint_in_012 true _ _ (huB i) (hvB i), ?_, ?_, hmid⟩
          · intro i ⟨x, hx, y, hy, hxy⟩
            have hab := roundedMidpoint_odd_absorb (u i) (v i) (huB i) (hvB i)
            by_cases hSdiff : ∃ a ∈ S, ∃ b ∈ S, a i ≠ b i
            · exact hab.1 (Or.inl (huDiff i hSdiff))
            · push Not at hSdiff
              obtain ⟨d0, hd0⟩ := hSne
              have hu_val : u i = 2 * ((d0 i).val : ℤ) := huSame i hSdiff d0 hd0
              have hcd : c i ≠ d0 i := by
                intro heq
                have hx' : x i = d0 i := by
                  rcases Finset.mem_insert.mp hx with rfl | hxS
                  · exact heq
                  · exact hSdiff x hxS d0 hd0
                have hy' : y i = d0 i := by
                  rcases Finset.mem_insert.mp hy with rfl | hyS
                  · exact heq
                  · exact hSdiff y hyS d0 hd0
                exact hxy (hx'.trans hy'.symm)
              have hcases : (u i = 0 ∧ v i = 2) ∨ (u i = 2 ∧ v i = 0) := by
                rw [hu_val]; dsimp only [v]
                have : (c i).val ≠ (d0 i).val := fun hv => hcd (Fin.ext hv)
                omega
              exact hab.2.2.2 hcases
          · intro i hsame x hx
            dsimp only
            have hab := roundedMidpoint_odd_absorb (u i) (v i) (huB i) (hvB i)
            obtain ⟨d0, hd0⟩ := hSne
            have hu_val : u i = 2 * ((d0 i).val : ℤ) :=
              huSame i (fun a ha b hb => hsame a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)) d0 hd0
            have hcd : c i = d0 i := hsame c (Finset.mem_insert_self c S) d0 (Finset.mem_insert_of_mem hd0)
            have hxc : x i = c i := hsame x hx c (Finset.mem_insert_self c S)
            rw [hxc, hu_val, ← hcd]
            dsimp only [v]
            have hcval : (c i).val = 0 ∨ (c i).val = 1 := by omega
            rcases hcval with h0 | h1
            · rw [h0]; simp [roundedMidpoint]
            · rw [h1]; simp [roundedMidpoint]
    obtain ⟨u, _, huDiff, huSame, ⟨a, ha0, haA, h1, hsum⟩⟩ :=
      hfold Afin hAfin_ne (fun c hc => (Finset.mem_filter.mp hc).2)
    refine ⟨a, ha0, haA, h1, ?_⟩
    rw [hsum]; funext i
    by_cases hi : i ∈ nonConstCoords A
    · simp only [relCenter, if_pos hi]
      have hdiff : ∃ c ∈ Afin, ∃ d ∈ Afin, c i ≠ d i := by
        simp only [nonConstCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rcases hi with ⟨c, hc, d, hd, hne⟩
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩,
               d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩, hne⟩
      rw [huDiff i hdiff]; norm_num
    · simp only [relCenter, if_neg hi]
      have hsame : ∀ c ∈ Afin, ∀ d ∈ Afin, c i = d i := by
        intro c hc d hd
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          ⟨c, (Finset.mem_filter.mp hc).2, d, (Finset.mem_filter.mp hd).2, hne⟩⟩)
      obtain ⟨c0, hc0⟩ := hAfin_ne
      have hu_val := huSame i hsame c0 hc0
      rw [hu_val]
      by_cases h1e : ∃ x ∈ A, x i = 1
      · rw [if_pos h1e]
        rcases h1e with ⟨x, hxA, hxi⟩
        have hc0x : c0 i = x i := hsame c0 hc0 x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxA⟩)
        rw [hc0x, hxi]; norm_num
      · rw [if_neg h1e]
        have hc0_0 : (c0 i).val = 0 := by
          by_contra hne
          have h1 : c0 i = 1 := Fin.ext (by omega)
          exact h1e ⟨c0, (Finset.mem_filter.mp hc0).2, h1⟩
        rw [hc0_0]; norm_num

/-! #### Carathéodory's Conic Lemma & Exact Farkas for `cubeExt` -/

private def finCone {E : Type*} [AddCommMonoid E] [Module ℝ E] (S : Finset E) : Set E :=
  {v | ∃ c : S → ℝ, (∀ s, 0 ≤ c s) ∧ (∑ s : S, c s • s.1) = v}

private lemma caratheodory_cone {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Finset E) {v : E} (hv : v ∈ finCone S) :
    ∃ I : Finset E, I ⊆ S ∧ LinearIndependent ℝ (fun s : I => s.1) ∧ v ∈ finCone I := by
  classical
  let P : ℕ → Prop := fun k => ∃ T : Finset E, T ⊆ S ∧ T.card = k ∧ v ∈ finCone T
  have hP : ∃ k, P k := ⟨S.card, S, Finset.Subset.refl S, rfl, hv⟩
  let k0 := Nat.find hP
  obtain ⟨T, hTS, hTcard, ⟨c, hc0, hcsum⟩⟩ := Nat.find_spec hP
  have hmin : ∀ T' : Finset E, T' ⊆ S → v ∈ finCone T' → T.card ≤ T'.card := by
    intro T' hT'S hv'
    rw [hTcard]; exact Nat.find_min' hP ⟨T', hT'S, rfl, hv'⟩
  have hcpos : ∀ s : T, 0 < c s := by
    intro s
    by_contra hle
    have h0 : c s = 0 := le_antisymm (not_lt.mp hle) (hc0 s)
    let T' : Finset E := T.erase s.1
    have hT'S : T' ⊆ S := (Finset.erase_subset _ _).trans hTS
    have hv' : v ∈ finCone T' := by
      refine ⟨fun t => c ⟨t.1, Finset.mem_of_mem_erase t.2⟩, fun t => hc0 _, ?_⟩
      rw [← hcsum]
      calc ∑ t : T', c ⟨t.1, Finset.mem_of_mem_erase t.2⟩ • t.1
          = ∑ x ∈ T', if hx : x ∈ T then c ⟨x, hx⟩ • x else 0 := by
              rw [← Finset.sum_coe_sort T' (fun x => if hx : x ∈ T then c ⟨x, hx⟩ • x else 0)]
              refine Finset.sum_congr rfl fun x _ => by
                have hxT : x.1 ∈ T := Finset.mem_of_mem_erase x.2
                simp [hxT]
        _ = ∑ x ∈ T, if hx : x ∈ T then c ⟨x, hx⟩ • x else 0 := by
              refine Finset.sum_subset (Finset.erase_subset s.1 T) ?_
              intro x hx hx'
              have hxs : x = s.1 := by
                by_contra hne; exact hx' (Finset.mem_erase.mpr ⟨hne, hx⟩)
              subst hxs; simp [hx, h0]
        _ = ∑ t : T, c t • t.1 := by
              rw [← Finset.sum_coe_sort T (fun x => if hx : x ∈ T then c ⟨x, hx⟩ • x else 0)]
              refine Finset.sum_congr rfl fun x _ => by simp [x.2]
    have hle_card := hmin T' hT'S hv'
    have hlt_card : T'.card < T.card := Finset.card_erase_lt_of_mem s.2
    omega
  refine ⟨T, hTS, ?_, ⟨c, hc0, hcsum⟩⟩
  by_contra hdep
  rw [Fintype.not_linearIndependent_iff] at hdep
  rcases hdep with ⟨d, hdsum, ⟨s0, hs0⟩⟩
  obtain ⟨d', hd'sum, s1, hs1pos⟩ : ∃ d' : T → ℝ, (∑ s : T, d' s • s.1) = 0 ∧ ∃ s1 : T, 0 < d' s1 := by
    rcases lt_or_gt_of_ne hs0 with hlt | hgt
    · refine ⟨fun s => -d s, ?_, s0, by linarith⟩
      simp only [neg_smul, Finset.sum_neg_distrib, hdsum, neg_zero]
    · exact ⟨d, hdsum, s0, hgt⟩
  let posSet : Finset T := Finset.univ.filter fun s => 0 < d' s
  have hpos_ne : posSet.Nonempty := ⟨s1, Finset.mem_filter.mpr ⟨Finset.mem_univ s1, hs1pos⟩⟩
  obtain ⟨sStar, hsStar_mem, hsStar_min⟩ :=
    Finset.exists_min_image posSet (fun s => c s / d' s) hpos_ne
  have hsStar_dpos : 0 < d' sStar := (Finset.mem_filter.mp hsStar_mem).2
  let t : ℝ := c sStar / d' sStar
  have ht_pos : 0 < t := div_pos (hcpos sStar) hsStar_dpos
  let c' : T → ℝ := fun s => c s - t * d' s
  have hc'0 : ∀ s : T, 0 ≤ c' s := by
    intro s
    by_cases hds : 0 < d' s
    · have hle : t ≤ c s / d' s := hsStar_min s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hds⟩)
      have hmul : t * d' s ≤ c s := (le_div_iff₀ hds).mp hle
      dsimp only [c']; linarith
    · have hle : d' s ≤ 0 := not_lt.mp hds
      dsimp only [c']; nlinarith [hcpos s]
  have hc'star : c' sStar = 0 := by
    dsimp only [c', t]; field_simp [ne_of_gt hsStar_dpos]; ring
  have hc'sum : (∑ s : T, c' s • s.1) = v := by
    calc ∑ s : T, c' s • s.1
        = (∑ s : T, c s • s.1) - t • (∑ s : T, d' s • s.1) := by
            simp only [c', sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      _ = v := by rw [hcsum, hd'sum, smul_zero, sub_zero]
  let T' : Finset E := T.erase sStar.1
  have hv' : v ∈ finCone T' := by
    refine ⟨fun s => c' ⟨s.1, Finset.mem_of_mem_erase s.2⟩, fun s => hc'0 _, ?_⟩
    rw [← hc'sum]
    calc ∑ s : T', c' ⟨s.1, Finset.mem_of_mem_erase s.2⟩ • s.1
        = ∑ x ∈ T', if hx : x ∈ T then c' ⟨x, hx⟩ • x else 0 := by
            rw [← Finset.sum_coe_sort T' (fun x => if hx : x ∈ T then c' ⟨x, hx⟩ • x else 0)]
            refine Finset.sum_congr rfl fun x _ => by
              have hxT : x.1 ∈ T := Finset.mem_of_mem_erase x.2; simp [hxT]
      _ = ∑ x ∈ T, if hx : x ∈ T then c' ⟨x, hx⟩ • x else 0 := by
            refine Finset.sum_subset (Finset.erase_subset sStar.1 T) ?_
            intro x hx hx'
            have hxs : x = sStar.1 := by
              by_contra hne; exact hx' (Finset.mem_erase.mpr ⟨hne, hx⟩)
            subst hxs; simp [hx, hc'star]
      _ = ∑ s : T, c' s • s.1 := by
            rw [← Finset.sum_coe_sort T (fun x => if hx : x ∈ T then c' ⟨x, hx⟩ • x else 0)]
            refine Finset.sum_congr rfl fun x _ => by simp [x.2]
  have hle_card := hmin T' ((Finset.erase_subset _ _).trans hTS) hv'
  have hlt_card : T'.card < T.card := Finset.card_erase_lt_of_mem sStar.2
  omega

private lemma isClosed_finCone {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [T2Space E] [FiniteDimensional ℝ E] (S : Finset E) :
    IsClosed (finCone S) := by
  classical
  let indFams : Finset (Finset E) :=
    S.powerset.filter fun I : Finset E => LinearIndependent ℝ (fun s : ↥I => s.1)
  have hunion : finCone S = ⋃ I ∈ indFams, finCone I := by
    ext v; constructor
    · intro hv
      obtain ⟨I, hIS, hInd, hvI⟩ := caratheodory_cone S hv
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIS, hInd⟩) hvI
    · intro hv
      rcases Set.mem_iUnion₂.mp hv with ⟨I, hI, ⟨c, hc0, rfl⟩⟩
      have hIS : I ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
      refine ⟨fun s => if hs : s.1 ∈ I then c ⟨s.1, hs⟩ else 0,
        fun s => by dsimp only; split_ifs with hs; exact hc0 ⟨s.1, hs⟩; exact le_refl 0, ?_⟩
      calc ∑ s : S, (if hs : s.1 ∈ I then c ⟨s.1, hs⟩ else 0) • s.1
          = ∑ x ∈ S, if hx : x ∈ I then c ⟨x, hx⟩ • x else 0 := by
              rw [← Finset.sum_coe_sort S (fun x => if hx : x ∈ I then c ⟨x, hx⟩ • x else 0)]
              refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
        _ = ∑ x ∈ I, if hx : x ∈ I then c ⟨x, hx⟩ • x else 0 := by
              refine (Finset.sum_subset hIS ?_).symm
              intro x _ hxI; simp [hxI]
        _ = ∑ s : I, c s • s.1 := by
              rw [← Finset.sum_coe_sort I (fun x => if hx : x ∈ I then c ⟨x, hx⟩ • x else 0)]
              refine Finset.sum_congr rfl fun x _ => by simp [x.2]
  rw [hunion]
  refine Set.Finite.isClosed_biUnion (Finset.finite_toSet indFams) fun I hI => ?_
  have hInd : LinearIndependent ℝ (fun s : ↥I => s.1) := (Finset.mem_filter.mp hI).2
  let L : (I → ℝ) →ₗ[ℝ] E :=
    { toFun := fun c => ∑ s : I, c s • s.1
      map_add' := fun c1 c2 => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [mul_smul, Finset.smul_sum] }
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have h0 := Fintype.linearIndependent_iff.mp hInd c hc
    exact funext h0
  have hclosedEmb := LinearMap.isClosedEmbedding_of_injective hker
  have horth : IsClosed {c : I → ℝ | ∀ s : I, 0 ≤ c s} := by
    simpa only [Set.ofPred_forall] using
      isClosed_iInter fun s => isClosed_le continuous_const (continuous_apply s)
  have himg : finCone I = L '' {c : I → ℝ | ∀ s : I, 0 ≤ c s} := rfl
  rw [himg]
  exact hclosedEmb.isClosedMap _ horth

private lemma convex_finCone {E : Type*} [AddCommMonoid E] [Module ℝ E] (S : Finset E) :
    Convex ℝ (finCone S) := by
  rintro v1 ⟨c1, hc1, rfl⟩ v2 ⟨c2, hc2, rfl⟩ a b ha hb _
  refine ⟨fun s => a * c1 s + b * c2 s, fun s => by nlinarith [hc1 s, hc2 s], ?_⟩
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

private def dotReal {n : ℕ} (p x : RealPoint n) : ℝ :=
  ∑ i : Fin n, p i * x i

private def tiltFunc {n : ℕ} (h : Corner n → WithTop ℝ) (p : RealPoint n) :
    Corner n → WithTop ℝ :=
  fun c => h c + ((-(dotReal p (cornerReal c)) : ℝ) : WithTop ℝ)

private lemma exact_farkas_cube {n : ℕ} {h : Corner n → WithTop ℝ} {x : RealPoint n} {r : ℝ}
    (hr : cubeExt h x = (r : WithTop ℝ)) :
    ∃ p : RealPoint n, ∀ c : Corner n,
      ((r - dotReal p x : ℝ) : WithTop ℝ) ≤ tiltFunc h p c := by
  classical
  have ⟨_, _, _, hmin⟩ := cubeExt_attained hr
  let E := RealPoint n × ℝ
  let domFin : Finset (Corner n) := Finset.univ.filter fun c => h c ≠ ⊤
  let gens : Finset E :=
    insert ((0 : RealPoint n), (1 : ℝ)) (domFin.image fun c => (cornerReal c - x, valOf h c - r))
  have hnotmem : ((0 : RealPoint n), (-1 : ℝ)) ∉ finCone gens := by
    rintro ⟨coeff, hcoeff0, hsum⟩
    let mu : ℝ := coeff ⟨(0, 1), Finset.mem_insert_self _ _⟩
    let rest : Finset E := gens.erase (0, 1)
    have hrest_sub : rest ⊆ domFin.image fun c => (cornerReal c - x, valOf h c - r) := by
      intro s hs
      have hs1 := Finset.mem_erase.mp hs
      rcases Finset.mem_insert.mp hs1.2 with h0 | h1
      · exact False.elim (hs1.1 h0)
      · exact h1
    -- For each s ∈ rest, pick a witness c(s) ∈ domFin
    have hwit : ∀ s ∈ rest, ∃ c ∈ domFin, (cornerReal c - x, valOf h c - r) = s := by
      intro s hs
      have := hrest_sub hs
      rcases Finset.mem_image.mp this with ⟨c, hc, hcs⟩
      exact ⟨c, hc, hcs⟩
    choose pick hpick_mem hpick_eq using hwit
    let lam : Corner n → ℝ := fun c =>
      ∑ s : gens, if hs : s.1 ∈ rest then (if pick s.1 hs = c then coeff s else 0) else 0
    have hlam0 : ∀ c, 0 ≤ lam c := fun c =>
      Finset.sum_nonneg fun s _ => by split_ifs <;> [exact hcoeff0 s; exact le_refl 0; exact le_refl 0]
    have hlam_top : ∀ c, h c = ⊤ → lam c = 0 := by
      intro c htop
      refine Finset.sum_eq_zero fun s _ => ?_
      split_ifs with hs heq
      · exfalso; have hmem := hpick_mem s.1 hs
        rw [heq] at hmem
        exact (Finset.mem_filter.mp hmem).2 htop
      · rfl
      · rfl
    have hsum_fst : (∑ c : Corner n, lam c • (cornerReal c - x)) = 0 := by
      have h1 : (∑ s : gens, coeff s • s.1.1) = 0 := by
        have := congrArg Prod.fst hsum
        rw [Prod.fst_sum] at this
        exact this
      calc ∑ c : Corner n, lam c • (cornerReal c - x)
          = ∑ s : gens, ∑ c : Corner n,
              (if hs : s.1 ∈ rest then (if pick s.1 hs = c then coeff s else 0) else 0) •
                (cornerReal c - x) := by
            simp only [lam, Finset.sum_smul]; rw [Finset.sum_comm]
        _ = ∑ s : gens, coeff s • s.1.1 := by
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hs : s.1 ∈ rest
            · simp only [dif_pos hs]
              rw [Finset.sum_eq_single (pick s.1 hs)]
              · have hp : cornerReal (pick s.1 hs) - x = s.1.1 := congrArg Prod.fst (hpick_eq s.1 hs)
                simp [hp]
              · intro c _ hc; simp [Ne.symm hc]
              · simp
            · have hs0 : s.1 = (0, 1) := by
                by_contra hne; exact hs (Finset.mem_erase.mpr ⟨hne, s.2⟩)
              simp only [dif_neg hs, zero_smul, Finset.sum_const_zero]
              rw [hs0]; simp
        _ = 0 := h1
    have hsum_snd : (∑ c : Corner n, lam c * (valOf h c - r)) + mu = -1 := by
      have h2 : (∑ s : gens, coeff s * s.1.2) = -1 := by
        have := congrArg Prod.snd hsum
        rw [Prod.snd_sum] at this
        exact this
      have hmu_eq : (∑ s : gens, if s.1 = (0, 1) then coeff s * s.1.2 else 0) = mu := by
        rw [Finset.sum_eq_single ⟨(0, 1), Finset.mem_insert_self _ _⟩]
        · simp [mu]
        · intro s _ hs
          have : s.1 ≠ (0, 1) := fun h => hs (Subtype.ext h)
          simp [this]
        · simp
      calc (∑ c : Corner n, lam c * (valOf h c - r)) + mu
          = (∑ s : gens, ∑ c : Corner n,
              (if hs : s.1 ∈ rest then (if pick s.1 hs = c then coeff s else 0) else 0) *
                (valOf h c - r)) + mu := by
            simp only [lam, Finset.sum_mul]; rw [Finset.sum_comm]
        _ = (∑ s : gens, if s.1 ∈ rest then coeff s * s.1.2 else 0) +
            (∑ s : gens, if s.1 = (0, 1) then coeff s * s.1.2 else 0) := by
            rw [hmu_eq]; congr 1
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hs : s.1 ∈ rest
            · simp only [dif_pos hs, if_pos hs]
              rw [Finset.sum_eq_single (pick s.1 hs)]
              · have hp : valOf h (pick s.1 hs) - r = s.1.2 := congrArg Prod.snd (hpick_eq s.1 hs)
                simp [hp]
              · intro c _ hc; simp [Ne.symm hc]
              · simp
            · simp [hs]
        _ = ∑ s : gens, coeff s * s.1.2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun s _ => ?_
            by_cases hs : s.1 = (0, 1)
            · have hnr : s.1 ∉ rest := by dsimp only [rest]; rw [hs]; exact Finset.notMem_erase _ _
              rw [if_neg hnr, if_pos hs, zero_add]
            · have hr' : s.1 ∈ rest := Finset.mem_erase.mpr ⟨hs, s.2⟩
              rw [if_pos hr', if_neg hs, add_zero]
        _ = -1 := h2
    let Lam : ℝ := ∑ c : Corner n, lam c
    have hmu0 : 0 ≤ mu := hcoeff0 _
    by_cases hLam0 : Lam = 0
    · have hall0 : ∀ c, lam c = 0 := fun c =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hlam0 d)).mp hLam0 c (Finset.mem_univ c)
      have h0 : (∑ c : Corner n, lam c * (valOf h c - r)) = 0 :=
        Finset.sum_eq_zero fun c _ => by simp [hall0 c]
      linarith
    · have hLam_pos : 0 < Lam :=
        lt_of_le_of_ne (Finset.sum_nonneg fun c _ => hlam0 c) (Ne.symm hLam0)
      let a : Corner n → ℝ := fun c => lam c / Lam
      have ha : a ∈ CubeFeasible h x := by
        refine ⟨fun c => div_nonneg (hlam0 c) (le_of_lt hLam_pos),
          fun c htop => by simp [a, hlam_top c htop], ?_, ?_⟩
        · dsimp only [a]; rw [← Finset.sum_div]; exact div_self hLam0
        · funext i
          have hi := congrFun hsum_fst i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply] at hi
          have h1 : (∑ c : Corner n, lam c * cornerReal c i) = Lam * x i := by
            have : (∑ c : Corner n, lam c * (cornerReal c i - x i)) =
                (∑ c : Corner n, lam c * cornerReal c i) - Lam * x i := by
              simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Lam]
            linarith
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a]
          calc ∑ c : Corner n, lam c / Lam * cornerReal c i
              = (∑ c : Corner n, lam c * cornerReal c i) / Lam := by
                  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => by ring
            _ = x i := by rw [h1]; field_simp [hLam0]
      have hval_lt : cubeLinObj h a < r := by
        have h1 : cubeLinObj h a - r = (∑ c : Corner n, lam c * (valOf h c - r)) / Lam := by
          unfold cubeLinObj
          calc (∑ c : Corner n, (lam c / Lam) * valOf h c) - r
              = (∑ c : Corner n, (lam c / Lam) * valOf h c) - (∑ c : Corner n, lam c / Lam) * r := by
                  rw [← Finset.sum_div, div_self hLam0, one_mul]
            _ = (∑ c : Corner n, lam c * (valOf h c - r)) / Lam := by
                  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
                  refine Finset.sum_congr rfl fun c _ => by ring
        have hnum : (∑ c : Corner n, lam c * (valOf h c - r)) ≤ -1 := by linarith
        have hneg : (∑ c : Corner n, lam c * (valOf h c - r)) / Lam < 0 :=
          div_neg_of_neg_of_pos (by linarith) hLam_pos
        linarith
      linarith [hmin a ha]
  obtain ⟨φ, u, hu_lt, hu_gt⟩ :=
    geometric_hahn_banach_point_closed (convex_finCone gens) (isClosed_finCone gens) hnotmem
  have hzero_mem : (0 : E) ∈ finCone gens :=
    ⟨fun _ => 0, fun _ => le_refl 0, by simp⟩
  have hu_neg : u < 0 := by
    have := hu_gt 0 hzero_mem; rwa [map_zero] at this
  have hα_pos : 0 < φ (0, 1) := by
    have hneg : φ (0, -1) = -φ (0, 1) := by
      have : ((0 : RealPoint n), (-1 : ℝ)) = -((0 : RealPoint n), (1 : ℝ)) := by ext <;> simp
      rw [this, map_neg]
    linarith
  have hφ_nonneg : ∀ v ∈ finCone gens, 0 ≤ φ v := by
    intro v hv
    by_contra hlt; push Not at hlt
    let t : ℝ := (|u| + 1) / (-φ v)
    have ht_pos : 0 < t := div_pos (by positivity) (by linarith)
    have htv : t • v ∈ finCone gens := by
      rcases hv with ⟨c, hc0, rfl⟩
      exact ⟨fun s => t * c s, fun s => mul_nonneg (le_of_lt ht_pos) (hc0 s), by
        simp [mul_smul, Finset.smul_sum]⟩
    have h1 := hu_gt (t • v) htv
    rw [map_smul, smul_eq_mul] at h1
    have h2 : t * φ v = -(|u| + 1) := by
      dsimp only [t]; field_simp [ne_of_lt hlt]
    have h3 : -|u| ≤ u := neg_abs_le u
    linarith
  let α : ℝ := φ (0, 1)
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  let p : RealPoint n := fun i => -(φ (Pi.single i 1, 0)) / α
  have hφ_formula : ∀ (y : RealPoint n) (t : ℝ),
      φ (y, t) = α * (t - dotReal p y) := by
    intro y t
    have hdecomp : (y, t) = (∑ i : Fin n, y i • ((Pi.single i (1 : ℝ) : RealPoint n), (0 : ℝ))) +
        t • ((0 : RealPoint n), (1 : ℝ)) := by
      apply Prod.ext
      · funext i
        rw [Prod.fst_add, Prod.fst_sum]
        simp [Pi.single_apply]
      · rw [Prod.snd_add, Prod.snd_sum]
        simp
    rw [hdecomp, map_add, map_sum, map_smul, smul_eq_mul]
    simp only [map_smul, smul_eq_mul, dotReal, p]
    rw [mul_sub, Finset.mul_sum]
    have hterm : ∀ i : Fin n, α * (-(φ (Pi.single i 1, 0)) / α * y i) = -(y i * φ (Pi.single i 1, 0)) := by
      intro i; field_simp [hα_ne]
    have hsum_term : (∑ i : Fin n, α * (-(φ (Pi.single i 1, 0)) / α * y i)) =
        -(∑ i : Fin n, y i * φ (Pi.single i 1, 0)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => hterm i
    rw [hsum_term]
    dsimp only [α]; ring
  refine ⟨p, fun c => ?_⟩
  cases hhc : h c with
  | top => simp [tiltFunc, hhc]
  | coe vc =>
    have hc_dom : c ∈ domFin := Finset.mem_filter.mpr ⟨Finset.mem_univ c, by rw [hhc]; exact WithTop.coe_ne_top⟩
    have hv_mem : (cornerReal c - x, valOf h c - r) ∈ finCone gens := by
      have hg : (cornerReal c - x, valOf h c - r) ∈ gens :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hc_dom)
      refine ⟨fun s => if s.1 = (cornerReal c - x, valOf h c - r) then 1 else 0,
        fun s => by dsimp only; split_ifs <;> norm_num, ?_⟩
      rw [Finset.sum_eq_single ⟨_, hg⟩]
      · simp
      · intro s _ hs; have : s.1 ≠ _ := fun h => hs (Subtype.ext h); simp [this]
      · simp
    have h0 := hφ_nonneg _ hv_mem
    rw [hφ_formula] at h0
    have h1 : 0 ≤ (valOf h c - r) - dotReal p (cornerReal c - x) := by nlinarith
    have hdot : dotReal p (cornerReal c - x) = dotReal p (cornerReal c) - dotReal p x := by
      simp only [dotReal, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hdot, valOf_coe hhc] at h1
    simp only [tiltFunc, hhc]
    norm_cast
    linarith

/-! #### Argmin sets, common reflection `T`, coordinate tilting, and Murota Thm 7.17 -/

private noncomputable def minTilt {n : ℕ} (h : Corner n → WithTop ℝ)
    (hne : ∃ c, h c ≠ ⊤) (p : RealPoint n) : ℝ := by
  classical
  let dom : Finset (Corner n) := Finset.univ.filter fun c => h c ≠ ⊤
  have hdom : dom.Nonempty := by
    rcases hne with ⟨c, hc⟩; exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
  exact (dom.image fun c => valOf h c - dotReal p (cornerReal c)).min' (hdom.image _)

private noncomputable def argminTilt {n : ℕ} (h : Corner n → WithTop ℝ)
    (hne : ∃ c, h c ≠ ⊤) (p : RealPoint n) : Set (Corner n) :=
  {c | h c ≠ ⊤ ∧ valOf h c - dotReal p (cornerReal c) = minTilt h hne p}

private lemma minTilt_le {n : ℕ} {h : Corner n → WithTop ℝ} {hne : ∃ c, h c ≠ ⊤}
    (p : RealPoint n) {c : Corner n} (hc : h c ≠ ⊤) :
    minTilt h hne p ≤ valOf h c - dotReal p (cornerReal c) := by
  classical
  unfold minTilt
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩))

private lemma argminTilt_nonempty {n : ℕ} {h : Corner n → WithTop ℝ} {hne : ∃ c, h c ≠ ⊤}
    (p : RealPoint n) : (argminTilt h hne p).Nonempty := by
  classical
  let dom : Finset (Corner n) := Finset.univ.filter fun c => h c ≠ ⊤
  have hdom : dom.Nonempty := by
    rcases hne with ⟨c, hc⟩; exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
  have hmem := Finset.min'_mem (dom.image fun c => valOf h c - dotReal p (cornerReal c)) (hdom.image _)
  rcases Finset.mem_image.mp hmem with ⟨c, hc, hce⟩
  exact ⟨c, (Finset.mem_filter.mp hc).2, hce⟩

private lemma cubeExt_tilt {n : ℕ} (h : Corner n → WithTop ℝ) (p x : RealPoint n) :
    cubeExt (tiltFunc h p) x = cubeExt h x + ((-(dotReal p x) : ℝ) : WithTop ℝ) := by
  classical
  have hfeas : CubeFeasible (tiltFunc h p) x = CubeFeasible h x := by
    ext a
    simp only [CubeFeasible, tiltFunc, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨h1, fun c htop => h2 c ?_, h3, h4⟩
    · cases hhc : h c with
      | top => simp
      | coe r => exfalso; rw [hhc] at htop; exact WithTop.coe_ne_top htop
    · cases hhc : h c with
      | top => rfl
      | coe r => simp [hhc] at htop
  have hobj : ∀ a ∈ CubeFeasible h x,
      cubeLinObj (tiltFunc h p) a = cubeLinObj h a - dotReal p x := by
    intro a ha
    unfold cubeLinObj
    have hterm : ∀ c : Corner n, a c * valOf (tiltFunc h p) c =
        a c * valOf h c - a c * dotReal p (cornerReal c) := by
      intro c
      cases hhc : h c with
      | top => rw [ha.2.1 c hhc]; simp
      | coe r =>
        have ht : tiltFunc h p c = ((r - dotReal p (cornerReal c) : ℝ) : WithTop ℝ) := by
          simp only [tiltFunc, hhc, ← WithTop.coe_add, sub_eq_add_neg]
        rw [valOf_coe ht, valOf_coe hhc]; ring
    calc ∑ c : Corner n, a c * valOf (tiltFunc h p) c
        = (∑ c : Corner n, a c * valOf h c) - ∑ c : Corner n, a c * dotReal p (cornerReal c) := by
            simp only [hterm, Finset.sum_sub_distrib]
      _ = (∑ c : Corner n, a c * valOf h c) - dotReal p x := by
            congr 1
            simp only [dotReal, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hxi := congrFun ha.2.2.2 i
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxi
            rw [← hxi, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => by ring
  unfold cubeExt
  rw [hfeas]
  by_cases hne : (CubeFeasible h x).Nonempty
  · rw [if_pos hne, if_pos hne]
    norm_cast
    have himg : cubeLinObj (tiltFunc h p) '' CubeFeasible h x =
        (fun r => r + (-dotReal p x)) '' (cubeLinObj h '' CubeFeasible h x) := by
      ext s; constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨cubeLinObj h a, ⟨a, ha, rfl⟩, by rw [hobj a ha]; ring⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact ⟨a, ha, by rw [hobj a ha]; ring⟩
    rw [himg]
    have hbdd := cubeExt_bddBelow h x
    have hne' := hne.image (cubeLinObj h)
    refine le_antisymm ?_ ?_
    · have h1 : ∀ y ∈ cubeLinObj h '' CubeFeasible h x,
          sInf ((fun r => r + -dotReal p x) '' (cubeLinObj h '' CubeFeasible h x)) - (-dotReal p x) ≤ y := by
        intro y hy
        have hle : sInf ((fun r => r + -dotReal p x) '' (cubeLinObj h '' CubeFeasible h x)) ≤ y + -dotReal p x :=
          csInf_le (by rcases hbdd with ⟨m, hm⟩; exact ⟨m + -dotReal p x, by rintro _ ⟨z, hz, rfl⟩; linarith [hm hz]⟩)
            ⟨y, hy, rfl⟩
        linarith
      linarith [le_csInf hne' h1]
    · refine le_csInf (hne'.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      linarith [csInf_le hbdd hy]
  · rw [if_neg hne, if_neg hne, WithTop.top_add]

private lemma cubeUJ_tilt {n : ℕ} {h : Corner n → WithTop ℝ} (hUJ : CubeUJ h) (p : RealPoint n) :
    CubeUJ (tiltFunc h p) := by
  intro u v hu hv
  rw [cubeExt_tilt, cubeExt_tilt, cubeExt_tilt, cubeExt_tilt]
  have hbase := hUJ u v hu hv
  have hsum_dot :
      dotReal p (fun i => (roundedMidpoint true (u i + v i) : ℝ) / 2) +
        dotReal p (fun i => (roundedMidpoint false (u i + v i) : ℝ) / 2) =
      dotReal p (fun i => (u i : ℝ) / 2) + dotReal p (fun i => (v i : ℝ) / 2) := by
    simp only [dotReal, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hadd : ((roundedMidpoint true (u i + v i) : ℝ) +
        (roundedMidpoint false (u i + v i) : ℝ)) = (u i : ℝ) + (v i : ℝ) := by
      exact_mod_cast roundedMidpoint_add (u i + v i)
    calc p i * ((roundedMidpoint true (u i + v i) : ℝ) / 2) +
          p i * ((roundedMidpoint false (u i + v i) : ℝ) / 2)
        = p i * (((roundedMidpoint true (u i + v i) : ℝ) +
            (roundedMidpoint false (u i + v i) : ℝ)) / 2) := by ring
      _ = p i * (((u i : ℝ) + (v i : ℝ)) / 2) := by rw [hadd]
      _ = p i * ((u i : ℝ) / 2) + p i * ((v i : ℝ) / 2) := by ring
  have hc_eq :
      ((-(dotReal p (fun i => (roundedMidpoint true (u i + v i) : ℝ) / 2)) : ℝ) : WithTop ℝ) +
        ((-(dotReal p (fun i => (roundedMidpoint false (u i + v i) : ℝ) / 2)) : ℝ) : WithTop ℝ) =
      ((-(dotReal p (fun i => (u i : ℝ) / 2)) : ℝ) : WithTop ℝ) +
        ((-(dotReal p (fun i => (v i : ℝ) / 2)) : ℝ) : WithTop ℝ) := by
    rw [← WithTop.coe_add, ← WithTop.coe_add]; congr 1; linarith
  calc cubeExt h (fun i => (roundedMidpoint true (u i + v i) : ℝ) / 2) +
        ((-(dotReal p (fun i => (roundedMidpoint true (u i + v i) : ℝ) / 2)) : ℝ) : WithTop ℝ) +
        (cubeExt h (fun i => (roundedMidpoint false (u i + v i) : ℝ) / 2) +
        ((-(dotReal p (fun i => (roundedMidpoint false (u i + v i) : ℝ) / 2)) : ℝ) : WithTop ℝ))
      = (cubeExt h (fun i => (roundedMidpoint true (u i + v i) : ℝ) / 2) +
        cubeExt h (fun i => (roundedMidpoint false (u i + v i) : ℝ) / 2)) +
        (((-(dotReal p (fun i => (roundedMidpoint true (u i + v i) : ℝ) / 2)) : ℝ) : WithTop ℝ) +
        ((-(dotReal p (fun i => (roundedMidpoint false (u i + v i) : ℝ) / 2)) : ℝ) : WithTop ℝ)) := by
          ac_rfl
    _ ≤ (cubeExt h (fun i => (u i : ℝ) / 2) + cubeExt h (fun i => (v i : ℝ) / 2)) +
        (((-(dotReal p (fun i => (u i : ℝ) / 2)) : ℝ) : WithTop ℝ) +
        ((-(dotReal p (fun i => (v i : ℝ) / 2)) : ℝ) : WithTop ℝ)) := by
          rw [hc_eq]; exact add_le_add hbase (le_refl _)
    _ = cubeExt h (fun i => (u i : ℝ) / 2) +
        ((-(dotReal p (fun i => (u i : ℝ) / 2)) : ℝ) : WithTop ℝ) +
        (cubeExt h (fun i => (v i : ℝ) / 2) +
        ((-(dotReal p (fun i => (v i : ℝ) / 2)) : ℝ) : WithTop ℝ)) := by
          ac_rfl

private lemma cubeExt_tilt_ge_minTilt {n : ℕ} {h : Corner n → WithTop ℝ}
    {hne : ∃ c, h c ≠ ⊤} (p x : RealPoint n) :
    (minTilt h hne p : WithTop ℝ) ≤ cubeExt (tiltFunc h p) x := by
  classical
  unfold cubeExt
  split_ifs with hfeas
  · norm_cast
    refine le_csInf (hfeas.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    unfold cubeLinObj
    calc minTilt h hne p = ∑ c : Corner n, a c * minTilt h hne p := by
            rw [← Finset.sum_mul, ha.2.2.1, one_mul]
      _ ≤ ∑ c : Corner n, a c * valOf (tiltFunc h p) c := by
            refine Finset.sum_le_sum fun c _ => ?_
            by_cases hc : h c = ⊤
            · have htop : tiltFunc h p c = ⊤ := by simp [tiltFunc, hc]
              rw [ha.2.1 c htop]; simp
            · have hval : valOf (tiltFunc h p) c = valOf h c - dotReal p (cornerReal c) := by
                rcases WithTop.ne_top_iff_exists.mp hc with ⟨vc, hvc⟩
                have ht : tiltFunc h p c = ((vc - dotReal p (cornerReal c) : ℝ) : WithTop ℝ) := by
                  simp only [tiltFunc, ← hvc, ← WithTop.coe_add, sub_eq_add_neg]
                rw [valOf_coe ht, valOf_coe hvc.symm]
              rw [hval]
              exact mul_le_mul_of_nonneg_left (minTilt_le p hc) (ha.1 c)
  · exact le_top

private lemma cubeExt_tilt_eq_minTilt_iff {n : ℕ} {h : Corner n → WithTop ℝ}
    {hne : ∃ c, h c ≠ ⊤} (p x : RealPoint n) :
    cubeExt (tiltFunc h p) x = (minTilt h hne p : WithTop ℝ) ↔
      ∃ a : Corner n → ℝ, (∀ c, 0 ≤ a c) ∧ (∀ c, 0 < a c → c ∈ argminTilt h hne p) ∧
        (∑ c, a c) = 1 ∧ (∑ c, a c • cornerReal c) = x := by
  constructor
  · intro heq
    obtain ⟨a, ha, hval, _⟩ := cubeExt_attained heq
    refine ⟨a, ha.1, ?_, ha.2.2.1, ha.2.2.2⟩
    intro c hcpos
    have hnt : h c ≠ ⊤ := by
      intro htop
      have htop' : tiltFunc h p c = ⊤ := by simp [tiltFunc, htop]
      linarith [ha.2.1 c htop']
    refine ⟨hnt, ?_⟩
    have hle_all : ∀ d : Corner n, 0 ≤ a d * (valOf (tiltFunc h p) d - minTilt h hne p) := by
      intro d
      by_cases hd : h d = ⊤
      · rw [ha.2.1 d (by simp [tiltFunc, hd])]; simp
      · have hvd : valOf (tiltFunc h p) d = valOf h d - dotReal p (cornerReal d) := by
          rcases WithTop.ne_top_iff_exists.mp hd with ⟨vd, hvd⟩
          have ht : tiltFunc h p d = ((vd - dotReal p (cornerReal d) : ℝ) : WithTop ℝ) := by
            simp only [tiltFunc, ← hvd, ← WithTop.coe_add, sub_eq_add_neg]
          rw [valOf_coe ht, valOf_coe hvd.symm]
        rw [hvd]
        exact mul_nonneg (ha.1 d) (sub_nonneg.mpr (minTilt_le p hd))
    have hsum0 : (∑ d : Corner n, a d * (valOf (tiltFunc h p) d - minTilt h hne p)) = 0 := by
      calc ∑ d : Corner n, a d * (valOf (tiltFunc h p) d - minTilt h hne p)
          = cubeLinObj (tiltFunc h p) a - (∑ d : Corner n, a d) * minTilt h hne p := by
              unfold cubeLinObj; simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = 0 := by rw [hval, ha.2.2.1, one_mul, sub_self]
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => hle_all d)).mp hsum0 c (Finset.mem_univ c)
    have hvc : valOf (tiltFunc h p) c = valOf h c - dotReal p (cornerReal c) := by
      rcases WithTop.ne_top_iff_exists.mp hnt with ⟨vc, hvc⟩
      have ht : tiltFunc h p c = ((vc - dotReal p (cornerReal c) : ℝ) : WithTop ℝ) := by
        simp only [tiltFunc, ← hvc, ← WithTop.coe_add, sub_eq_add_neg]
      rw [valOf_coe ht, valOf_coe hvc.symm]
    rw [hvc] at hterm
    have hsub0 : valOf h c - dotReal p (cornerReal c) - minTilt h hne p = 0 :=
      (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hcpos)
    linarith
  · rintro ⟨a, ha0, haA, h1, hsum⟩
    have hfeas : a ∈ CubeFeasible (tiltFunc h p) x := by
      refine ⟨ha0, fun c htop => ?_, h1, hsum⟩
      by_contra hne0
      have hcA := haA c (lt_of_le_of_ne (ha0 c) (Ne.symm hne0))
      rcases WithTop.ne_top_iff_exists.mp hcA.1 with ⟨vc, hvc⟩
      simp only [tiltFunc, ← hvc] at htop
      exact WithTop.coe_ne_top (by exact_mod_cast htop)
    have hval : cubeLinObj (tiltFunc h p) a = minTilt h hne p := by
      unfold cubeLinObj
      calc ∑ c : Corner n, a c * valOf (tiltFunc h p) c
          = ∑ c : Corner n, a c * minTilt h hne p := by
              refine Finset.sum_congr rfl fun c _ => ?_
              by_cases hc : 0 < a c
              · have hcA := haA c hc
                rcases WithTop.ne_top_iff_exists.mp hcA.1 with ⟨vc, hvc⟩
                have ht : tiltFunc h p c = ((vc - dotReal p (cornerReal c) : ℝ) : WithTop ℝ) := by
                  simp only [tiltFunc, ← hvc, ← WithTop.coe_add, sub_eq_add_neg]
                rw [valOf_coe ht, ← valOf_coe hvc.symm, hcA.2]
              · have h0 : a c = 0 := le_antisymm (not_lt.mp hc) (ha0 c)
                simp [h0]
        _ = minTilt h hne p := by rw [← Finset.sum_mul, h1, one_mul]
    exact le_antisymm (hval ▸ cubeExt_le_of_mem hfeas) (cubeExt_tilt_ge_minTilt p x)

private lemma argminTilt_maj_and_center {n : ℕ} {h : Corner n → WithTop ℝ}
    {hne : ∃ c, h c ≠ ⊤} (hUJ : CubeUJ h) (p : RealPoint n) :
    (∀ x ∈ argminTilt h hne p, ∀ y ∈ argminTilt h hne p, ∀ w ∈ argminTilt h hne p,
      majCorner x y w ∈ argminTilt h hne p) ∧
    (∃ a : Corner n → ℝ, (∀ c, 0 ≤ a c) ∧ (∀ c, 0 < a c → c ∈ argminTilt h hne p) ∧
      (∑ c, a c) = 1 ∧ (∑ c, a c • cornerReal c) = relCenter (argminTilt h hne p)) := by
  have hUJp := cubeUJ_tilt hUJ p
  refine cube_mid_closed_props (argminTilt_nonempty p) fun u v hu hv huA hvA => ?_
  have huEq := (cubeExt_tilt_eq_minTilt_iff p _).mpr huA
  have hvEq := (cubeExt_tilt_eq_minTilt_iff p _).mpr hvA
  have hstep := hUJp u v hu hv
  rw [huEq, hvEq] at hstep
  have h1ge := cubeExt_tilt_ge_minTilt (hne := hne) p (fun i => (roundedMidpoint true (u i + v i) : ℝ) / 2)
  have h2ge := cubeExt_tilt_ge_minTilt (hne := hne) p (fun i => (roundedMidpoint false (u i + v i) : ℝ) / 2)
  have hstep' : cubeExt (tiltFunc h p) (fun i => (roundedMidpoint true (u i + v i) : ℝ) / 2) +
      cubeExt (tiltFunc h p) (fun i => (roundedMidpoint false (u i + v i) : ℝ) / 2) ≤
      ((minTilt h hne p + minTilt h hne p : ℝ) : WithTop ℝ) := by
    simpa only [WithTop.coe_add] using hstep
  have h1nt := withTop_add_le_coe_left_ne_top hstep'
  have h2nt := withTop_add_le_coe_right_ne_top hstep'
  rcases WithTop.ne_top_iff_exists.mp h1nt with ⟨r1, hr1⟩
  rcases WithTop.ne_top_iff_exists.mp h2nt with ⟨r2, hr2⟩
  rw [← hr1] at h1ge hstep'
  rw [← hr2] at h2ge hstep'
  have hr1ge : minTilt h hne p ≤ r1 := WithTop.coe_le_coe.mp h1ge
  have hr2ge : minTilt h hne p ≤ r2 := WithTop.coe_le_coe.mp h2ge
  have hsumle : r1 + r2 ≤ minTilt h hne p + minTilt h hne p := by
    rw [← WithTop.coe_add] at hstep'; exact WithTop.coe_le_coe.mp hstep'
  have hr1eq : r1 = minTilt h hne p := by linarith
  have hr2eq : r2 = minTilt h hne p := by linarith
  exact ⟨(cubeExt_tilt_eq_minTilt_iff p _).mp (hr1.symm.trans (by rw [hr1eq])),
         (cubeExt_tilt_eq_minTilt_iff p _).mp (hr2.symm.trans (by rw [hr2eq]))⟩

private def flipCorner {n : ℕ} (T : Finset (Fin n)) (c : Corner n) : Corner n :=
  fun i => if i ∈ T then flipBit (c i) else c i

private lemma flipCorner_invol {n : ℕ} (T : Finset (Fin n)) (c : Corner n) :
    flipCorner T (flipCorner T c) = c := by
  funext i; dsimp only [flipCorner]
  by_cases hi : i ∈ T
  · rw [if_pos hi, if_pos hi]
    rcases fin2_cases (c i) with h | h <;> simp [h, flipBit]
  · rw [if_neg hi, if_neg hi]

private lemma flipCorner_maj {n : ℕ} (T : Finset (Fin n)) (x y w : Corner n) :
    flipCorner T (majCorner x y w) =
      majCorner (flipCorner T x) (flipCorner T y) (flipCorner T w) := by
  funext i; dsimp only [flipCorner, majCorner]
  by_cases hi : i ∈ T
  · rw [if_pos hi, if_pos hi, if_pos hi, if_pos hi]
    rcases fin2_cases (x i) with hx | hx <;>
    rcases fin2_cases (y i) with hy | hy <;>
    rcases fin2_cases (w i) with hw | hw <;>
    simp [hx, hy, hw, majBit, flipBit]
  · rw [if_neg hi, if_neg hi, if_neg hi, if_neg hi]

private lemma argmin_extend_to_full_coords {n : ℕ} {h : Corner n → WithTop ℝ}
    {hne : ∃ c, h c ≠ ⊤} (p : RealPoint n) :
    ∃ p' : RealPoint n, argminTilt h hne p ⊆ argminTilt h hne p' ∧
      nonConstCoords (argminTilt h hne p') = nonConstCoords {c | h c ≠ ⊤} := by
  classical
  let X : Set (Corner n) := {c | h c ≠ ⊤}
  have hsubI : ∀ q : RealPoint n, nonConstCoords (argminTilt h hne q) ⊆ nonConstCoords X := by
    intro q i hi
    simp only [nonConstCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, hx.1, y, hy.1, hxy⟩
  have hind : ∀ k : ℕ, ∀ q : RealPoint n,
      (nonConstCoords X \ nonConstCoords (argminTilt h hne q)).card = k →
      ∃ p' : RealPoint n, argminTilt h hne q ⊆ argminTilt h hne p' ∧
        nonConstCoords (argminTilt h hne p') = nonConstCoords X := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro q hk
      by_cases hk0 : k = 0
      · refine ⟨q, Set.Subset.refl _, Finset.Subset.antisymm (hsubI q) ?_⟩
        have hdiff := Finset.card_eq_zero.mp (hk.trans hk0)
        exact Finset.sdiff_eq_empty_iff_subset.mp hdiff
      have hdiff_ne : (nonConstCoords X \ nonConstCoords (argminTilt h hne q)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨i0, hi0⟩ := hdiff_ne
      have hi0X : i0 ∈ nonConstCoords X := (Finset.mem_sdiff.mp hi0).1
      have hi0A : i0 ∉ nonConstCoords (argminTilt h hne q) := (Finset.mem_sdiff.mp hi0).2
      obtain ⟨c0, hc0⟩ := argminTilt_nonempty (hne := hne) q
      have hconstA : ∀ c ∈ argminTilt h hne q, c i0 = c0 i0 := by
        intro c hc
        by_contra hne_i
        exact hi0A (Finset.mem_filter.mpr ⟨Finset.mem_univ i0, ⟨c, hc, c0, hc0, hne_i⟩⟩)
      -- Pick other value in X at i0
      have hother : ∃ c1 ∈ X, c1 i0 ≠ c0 i0 := by
        simp only [nonConstCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hi0X
        rcases hi0X with ⟨x, hx, y, hy, hxy⟩
        by_cases h1 : x i0 ≠ c0 i0
        · exact ⟨x, hx, h1⟩
        · push Not at h1; exact ⟨y, hy, fun h2 => hxy (h1.trans h2.symm)⟩
      let Sother : Finset (Corner n) :=
        Finset.univ.filter fun c => h c ≠ ⊤ ∧ c i0 ≠ c0 i0
      have hSother_ne : Sother.Nonempty := by
        rcases hother with ⟨c1, hc1, hne1⟩
        exact ⟨c1, Finset.mem_filter.mpr ⟨Finset.mem_univ c1, hc1, hne1⟩⟩
      let gap : Corner n → ℝ := fun c => valOf h c - dotReal q (cornerReal c) - minTilt h hne q
      obtain ⟨cStar, hcStar_mem, hcStar_min⟩ := Finset.exists_min_image Sother gap hSother_ne
      have hcStar_X : h cStar ≠ ⊤ := (Finset.mem_filter.mp hcStar_mem).2.1
      have hcStar_ne : cStar i0 ≠ c0 i0 := (Finset.mem_filter.mp hcStar_mem).2.2
      have ht_pos : 0 < gap cStar := by
        have hge : 0 ≤ gap cStar := sub_nonneg.mpr (minTilt_le q hcStar_X)
        by_contra hle
        have h0 : gap cStar = 0 := le_antisymm (not_lt.mp hle) hge
        have hmem : cStar ∈ argminTilt h hne q := ⟨hcStar_X, by dsimp only [gap] at h0; linarith⟩
        exact hcStar_ne (hconstA cStar hmem)
      let t : ℝ := gap cStar
      -- Tilt q along coordinate i0
      have hc0_cases : (c0 i0).val = 0 ∨ (c0 i0).val = 1 := by omega
      obtain ⟨q1, hAq_sub, hcStar_in⟩ : ∃ q1 : RealPoint n,
          argminTilt h hne q ⊆ argminTilt h hne q1 ∧ cStar ∈ argminTilt h hne q1 := by
        rcases hc0_cases with h0 | h1
        · -- c0 i0 = 0, Sother has c i0 = 1: increase q i0 by t
          let q1 : RealPoint n := fun i => if i = i0 then q i + t else q i
          have hdot1 : ∀ c : Corner n, dotReal q1 (cornerReal c) =
              dotReal q (cornerReal c) + t * ((c i0).val : ℝ) := by
            intro c; simp only [dotReal, cornerReal, q1]
            calc ∑ i : Fin n, (if i = i0 then q i + t else q i) * ((c i).val : ℝ)
                = ∑ i : Fin n, (q i * ((c i).val : ℝ) +
                    if i = i0 then t * ((c i).val : ℝ) else 0) :=
                    Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
              _ = (∑ i : Fin n, q i * ((c i).val : ℝ)) + t * ((c i0).val : ℝ) := by
                    rw [Finset.sum_add_distrib]; simp
          have hge_all : ∀ c : Corner n, h c ≠ ⊤ →
              minTilt h hne q ≤ valOf h c - dotReal q1 (cornerReal c) := by
            intro c hc
            rw [hdot1]
            by_cases hci : c i0 = c0 i0
            · rw [hci, h0]; norm_num; exact minTilt_le q hc
            · have hci1 : (c i0).val = 1 := by
                have : (c i0).val ≠ (c0 i0).val := fun hv => hci (Fin.ext hv)
                omega
              rw [hci1]; norm_num
              have hgm := hcStar_min c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, hci⟩)
              dsimp only [t, gap] at hgm ⊢; linarith
          have hmin1 : minTilt h hne q1 = minTilt h hne q := by
            refine le_antisymm ?_ ?_
            · have := minTilt_le (hne := hne) q1 hc0.1
              rw [hdot1, h0] at this; norm_num at this; linarith [hc0.2]
            · obtain ⟨d, hd⟩ := argminTilt_nonempty (hne := hne) q1
              rw [← hd.2]; exact hge_all d hd.1
          refine ⟨q1, ?_, ?_⟩
          · intro c hc
            refine ⟨hc.1, ?_⟩
            rw [hdot1, hconstA c hc, h0, hmin1]; norm_num; exact hc.2
          · refine ⟨hcStar_X, ?_⟩
            have hcs1 : (cStar i0).val = 1 := by
              have : (cStar i0).val ≠ (c0 i0).val := fun hv => hcStar_ne (Fin.ext hv)
              omega
            rw [hdot1, hcs1, hmin1]; dsimp only [t, gap]; norm_num; ring
        · -- c0 i0 = 1, Sother has c i0 = 0: decrease q i0 by t
          let q1 : RealPoint n := fun i => if i = i0 then q i - t else q i
          have hdot1 : ∀ c : Corner n, dotReal q1 (cornerReal c) =
              dotReal q (cornerReal c) - t * ((c i0).val : ℝ) := by
            intro c; simp only [dotReal, cornerReal, q1]
            calc ∑ i : Fin n, (if i = i0 then q i - t else q i) * ((c i).val : ℝ)
                = ∑ i : Fin n, (q i * ((c i).val : ℝ) -
                    if i = i0 then t * ((c i).val : ℝ) else 0) :=
                    Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
              _ = (∑ i : Fin n, q i * ((c i).val : ℝ)) - t * ((c i0).val : ℝ) := by
                    rw [Finset.sum_sub_distrib]; simp
          have hge_all : ∀ c : Corner n, h c ≠ ⊤ →
              minTilt h hne q + t ≤ valOf h c - dotReal q1 (cornerReal c) := by
            intro c hc
            rw [hdot1]
            by_cases hci : c i0 = c0 i0
            · rw [hci, h1]; norm_num; linarith [minTilt_le (hne := hne) q hc]
            · have hci0 : (c i0).val = 0 := by
                have : (c i0).val ≠ (c0 i0).val := fun hv => hci (Fin.ext hv)
                omega
              rw [hci0]; norm_num
              have hgm := hcStar_min c (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, hci⟩)
              dsimp only [t, gap] at hgm ⊢; linarith
          have hmin1 : minTilt h hne q1 = minTilt h hne q + t := by
            refine le_antisymm ?_ ?_
            · have := minTilt_le (hne := hne) q1 hc0.1
              rw [hdot1, h1] at this; norm_num at this; linarith [hc0.2]
            · obtain ⟨d, hd⟩ := argminTilt_nonempty (hne := hne) q1
              rw [← hd.2]; exact hge_all d hd.1
          refine ⟨q1, ?_, ?_⟩
          · intro c hc
            refine ⟨hc.1, ?_⟩
            rw [hdot1, hconstA c hc, h1, hmin1]; norm_num; linarith [hc.2]
          · refine ⟨hcStar_X, ?_⟩
            have hcs0 : (cStar i0).val = 0 := by
              have : (cStar i0).val ≠ (c0 i0).val := fun hv => hcStar_ne (Fin.ext hv)
              omega
            rw [hdot1, hcs0, hmin1]; dsimp only [t, gap]; norm_num
      have hI_inc : nonConstCoords (argminTilt h hne q) ⊆ nonConstCoords (argminTilt h hne q1) := by
        intro i hi
        simp only [nonConstCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hi with ⟨x, hx, y, hy, hxy⟩
        exact ⟨x, hAq_sub hx, y, hAq_sub hy, hxy⟩
      have hi0_in : i0 ∈ nonConstCoords (argminTilt h hne q1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i0, ⟨cStar, hcStar_in, c0, hAq_sub hc0, hcStar_ne⟩⟩
      have hss : nonConstCoords X \ nonConstCoords (argminTilt h hne q1) ⊂
          nonConstCoords X \ nonConstCoords (argminTilt h hne q) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hI_inc, ?_⟩
        intro heq
        have : i0 ∈ nonConstCoords X \ nonConstCoords (argminTilt h hne q1) := by
          rw [heq]; exact hi0
        exact (Finset.mem_sdiff.mp this).2 hi0_in
      have hlt : (nonConstCoords X \ nonConstCoords (argminTilt h hne q1)).card < k := by
        rw [← hk]; exact Finset.card_lt_card hss
      obtain ⟨p', hsub', hfull'⟩ := ih _ hlt q1 rfl
      exact ⟨p', hAq_sub.trans hsub', hfull'⟩
  exact hind _ p rfl

private lemma submodular_from_lattice_argmins {n : ℕ} {g : Corner n → WithTop ℝ}
    (hne : ∃ c, g c ≠ ⊤)
    (hlat : ∀ p : RealPoint n, ∀ x ∈ argminTilt g hne p, ∀ y ∈ argminTilt g hne p,
      (fun i => min (x i) (y i)) ∈ argminTilt g hne p ∧
      (fun i => max (x i) (y i)) ∈ argminTilt g hne p) :
    ∀ x y : Corner n,
      g (fun i => min (x i) (y i)) + g (fun i => max (x i) (y i)) ≤ g x + g y := by
  classical
  intro x y
  by_cases hx : g x = ⊤
  · rw [hx, WithTop.top_add]; exact le_top
  by_cases hy : g y = ⊤
  · rw [hy, WithTop.add_top]; exact le_top
  let m : RealPoint n := fun i => (((x i).val : ℝ) + ((y i).val : ℝ)) / 2
  have hm_feas : (fun c : Corner n => (if c = x then (1 : ℝ) / 2 else 0) +
      (if c = y then (1 : ℝ) / 2 else 0)) ∈ CubeFeasible g m := by
    refine ⟨fun c => by dsimp only; split_ifs <;> norm_num, fun c htop => ?_, ?_, ?_⟩
    · have hcx : c ≠ x := fun h => hx (h ▸ htop)
      have hcy : c ≠ y := fun h => hy (h ▸ htop)
      simp [hcx, hcy]
    · simp only [Finset.sum_add_distrib]; simp; norm_num
    · funext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
        cornerReal, m]
      simp; ring
  have hm_nt : cubeExt g m ≠ ⊤ := by
    have hle := cubeExt_le_of_mem hm_feas
    intro htop; rw [htop] at hle; exact WithTop.coe_ne_top (top_unique hle)
  rcases WithTop.ne_top_iff_exists.mp hm_nt with ⟨rm, hrm⟩
  obtain ⟨p, hp⟩ := exact_farkas_cube hrm.symm
  have hminp : minTilt g hne p = rm - dotReal p m := by
    refine le_antisymm ?_ ?_
    · obtain ⟨a, ha, hval, _⟩ := cubeExt_attained hrm.symm
      have hge := cubeExt_tilt_ge_minTilt (hne := hne) p m
      rw [cubeExt_tilt, ← hrm] at hge
      have : minTilt g hne p ≤ rm + -dotReal p m := by
        rw [← WithTop.coe_add] at hge; exact WithTop.coe_le_coe.mp hge
      linarith
    · obtain ⟨c, hc⟩ := argminTilt_nonempty (hne := hne) p
      have hpc := hp c
      rcases WithTop.ne_top_iff_exists.mp hc.1 with ⟨vc, hvc⟩
      simp only [tiltFunc, ← hvc] at hpc
      have hreal : rm - dotReal p m ≤ vc - dotReal p (cornerReal c) := by
        have : rm - dotReal p m ≤ vc + -dotReal p (cornerReal c) := by
          rw [← WithTop.coe_add] at hpc; exact WithTop.coe_le_coe.mp hpc
        linarith
      rw [← hc.2, valOf_coe hvc.symm]; exact hreal
  have htilteq : cubeExt (tiltFunc g p) m = (minTilt g hne p : WithTop ℝ) := by
    rw [cubeExt_tilt, ← hrm, hminp, ← WithTop.coe_add, sub_eq_add_neg]
  obtain ⟨a, ha0, haA, ha1, hasum⟩ := (cubeExt_tilt_eq_minTilt_iff p m).mp htilteq
  let S : Finset (Corner n) := Finset.univ.filter fun c => 0 < a c
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : (∑ c : Corner n, a c) = 0 := Finset.sum_eq_zero fun c _ => by
      have : c ∉ S := by rw [hempty]; simp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
      exact le_antisymm this (ha0 c)
    linarith
  have hS_meet_join : ∀ T : Finset (Corner n), T.Nonempty → (∀ c ∈ T, c ∈ argminTilt g hne p) →
      ∃ u ∈ argminTilt g hne p, ∃ v ∈ argminTilt g hne p,
        (∀ i, u i = 0 ↔ ∃ c ∈ T, c i = 0) ∧ (∀ i, v i = 1 ↔ ∃ c ∈ T, c i = 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro hne'; exact False.elim (Finset.not_nonempty_empty hne')
    | @insert c T hcT ih =>
      intro _ hTA
      by_cases hT : T = ∅
      · subst hT
        refine ⟨c, hTA c (Finset.mem_singleton_self c), c, hTA c (Finset.mem_singleton_self c),
          fun i => by simp, fun i => by simp⟩
      · obtain ⟨u, hu, v, hv, huI, hvI⟩ := ih (Finset.nonempty_iff_ne_empty.mpr hT)
          (fun d hd => hTA d (Finset.mem_insert_of_mem hd))
        have hcu := hlat p c (hTA c (Finset.mem_insert_self c T)) u hu
        have hcv := hlat p c (hTA c (Finset.mem_insert_self c T)) v hv
        refine ⟨fun i => min (c i) (u i), hcu.1, fun i => max (c i) (v i), hcv.2, ?_, ?_⟩
        · intro i
          simp only [Finset.mem_insert, exists_eq_or_imp, ← huI i]
          rcases fin2_cases (c i) with hc | hc <;> rcases fin2_cases (u i) with hu' | hu' <;> simp [hc, hu']
        · intro i
          simp only [Finset.mem_insert, exists_eq_or_imp, ← hvI i]
          rcases fin2_cases (c i) with hc | hc <;> rcases fin2_cases (v i) with hv' | hv' <;> simp [hc, hv']
  obtain ⟨u, huA, v, hvA, huI, hvI⟩ :=
    hS_meet_join S hSne (fun c hc => haA c (Finset.mem_filter.mp hc).2)
  have hu_eq : u = fun i => min (x i) (y i) := by
    funext i
    have hmi := congrFun hasum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cornerReal, m] at hmi
    have hiff : (∃ c ∈ S, c i = 0) ↔ min (x i) (y i) = 0 := by
      constructor
      · rintro ⟨c, hcS, hci⟩
        have hcpos : 0 < a c := (Finset.mem_filter.mp hcS).2
        have hlt : (∑ d : Corner n, a d * ((d i).val : ℝ)) < 1 := by
          have hle : ∀ d : Corner n, a d * ((d i).val : ℝ) ≤ a d := fun d => by
            have hd1 : (d i).val ≤ 1 := by omega
            have : ((d i).val : ℝ) ≤ 1 := by exact_mod_cast hd1
            nlinarith [ha0 d]
          have hst : a c * ((c i).val : ℝ) < a c := by rw [hci]; simp [hcpos]
          calc ∑ d : Corner n, a d * ((d i).val : ℝ)
              < ∑ d : Corner n, a d := Finset.sum_lt_sum (fun d _ => hle d) ⟨c, Finset.mem_univ c, hst⟩
            _ = 1 := ha1
        rw [hmi] at hlt
        rcases fin2_cases (x i) with hxi | hxi <;> rcases fin2_cases (y i) with hyi | hyi
        · simp [hxi, hyi]
        · simp [hxi, hyi]
        · simp [hxi, hyi]
        · rw [hxi, hyi] at hlt; exfalso; norm_num at hlt
      · intro hmin0
        by_contra hno; push Not at hno
        have hall1 : ∀ d : Corner n, a d * ((d i).val : ℝ) = a d := by
          intro d
          by_cases hd : 0 < a d
          · have hdi1 : d i = 1 :=
              (fin2_cases (d i)).resolve_left (hno d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩))
            rw [hdi1]; simp
          · have h0 : a d = 0 := le_antisymm (not_lt.mp hd) (ha0 d)
            simp [h0]
        have hsum1 : (∑ d : Corner n, a d * ((d i).val : ℝ)) = 1 := by
          simp only [hall1, ha1]
        rw [hmi] at hsum1
        rcases fin2_cases (x i) with hxi | hxi <;> rcases fin2_cases (y i) with hyi | hyi
        · rw [hxi, hyi] at hsum1; norm_num at hsum1
        · rw [hxi, hyi] at hsum1; norm_num at hsum1
        · rw [hxi, hyi] at hsum1; norm_num at hsum1
        · rw [hxi, hyi] at hmin0; exact absurd hmin0 (by decide)
    have hu0 : u i = 0 ↔ min (x i) (y i) = 0 := (huI i).trans hiff
    rcases fin2_cases (u i) with hui | hui
    · rw [hui, (hu0.mp hui).symm]
    · rcases fin2_cases (min (x i) (y i)) with hm | hm
      · exfalso; have h0 := hu0.mpr hm; rw [hui] at h0; exact absurd h0 (by decide)
      · rw [hui, hm]
  have hv_eq : v = fun i => max (x i) (y i) := by
    funext i
    have hmi := congrFun hasum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cornerReal, m] at hmi
    have hiff : (∃ c ∈ S, c i = 1) ↔ max (x i) (y i) = 1 := by
      constructor
      · rintro ⟨c, hcS, hci⟩
        have hcpos : 0 < a c := (Finset.mem_filter.mp hcS).2
        have hgt : 0 < ∑ d : Corner n, a d * ((d i).val : ℝ) := by
          have hge : ∀ d : Corner n, 0 ≤ a d * ((d i).val : ℝ) := fun d =>
            mul_nonneg (ha0 d) (by positivity)
          have hst : 0 < a c * ((c i).val : ℝ) := by rw [hci]; simp [hcpos]
          calc (0 : ℝ) = ∑ _ : Corner n, (0 : ℝ) := by simp
            _ < ∑ d : Corner n, a d * ((d i).val : ℝ) :=
                Finset.sum_lt_sum (fun d _ => hge d) ⟨c, Finset.mem_univ c, hst⟩
        rw [hmi] at hgt
        rcases fin2_cases (x i) with hxi | hxi <;> rcases fin2_cases (y i) with hyi | hyi
        · rw [hxi, hyi] at hgt; exfalso; norm_num at hgt
        · simp [hxi, hyi]
        · simp [hxi, hyi]
        · simp [hxi, hyi]
      · intro hmax1
        by_contra hno; push Not at hno
        have hall0 : ∀ d : Corner n, a d * ((d i).val : ℝ) = 0 := by
          intro d
          by_cases hd : 0 < a d
          · have hdi0 : d i = 0 :=
              (fin2_cases (d i)).resolve_right (hno d (Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩))
            rw [hdi0]; simp
          · have h0 : a d = 0 := le_antisymm (not_lt.mp hd) (ha0 d)
            simp [h0]
        have hsum0 : (∑ d : Corner n, a d * ((d i).val : ℝ)) = 0 := by
          simp only [hall0, Finset.sum_const_zero]
        rw [hmi] at hsum0
        rcases fin2_cases (x i) with hxi | hxi <;> rcases fin2_cases (y i) with hyi | hyi
        · rw [hxi, hyi] at hmax1; exact absurd hmax1 (by decide)
        · rw [hxi, hyi] at hsum0; norm_num at hsum0
        · rw [hxi, hyi] at hsum0; norm_num at hsum0
        · rw [hxi, hyi] at hsum0; norm_num at hsum0
    have hv1 : v i = 1 ↔ max (x i) (y i) = 1 := (hvI i).trans hiff
    rcases fin2_cases (v i) with hvi | hvi
    · rcases fin2_cases (max (x i) (y i)) with hm | hm
      · rw [hvi, hm]
      · exfalso; have h1 := hv1.mpr hm; rw [hvi] at h1; exact absurd h1 (by decide)
    · rw [hvi, (hv1.mp hvi).symm]
  rw [← hu_eq, ← hv_eq]
  have hgx := coe_valOf_of_ne_top hx
  have hgy := coe_valOf_of_ne_top hy
  have hgu := coe_valOf_of_ne_top huA.1
  have hgv := coe_valOf_of_ne_top hvA.1
  rw [← hgx, ← hgy, ← hgu, ← hgv]
  norm_cast
  have h1 : valOf g u - dotReal p (cornerReal u) ≤ valOf g x - dotReal p (cornerReal x) := by
    rw [huA.2]; exact minTilt_le p hx
  have h2 : valOf g v - dotReal p (cornerReal v) ≤ valOf g y - dotReal p (cornerReal y) := by
    rw [hvA.2]; exact minTilt_le p hy
  have hdot_eq : dotReal p (cornerReal u) + dotReal p (cornerReal v) =
      dotReal p (cornerReal x) + dotReal p (cornerReal y) := by
    simp only [dotReal, ← Finset.sum_add_distrib, cornerReal, hu_eq, hv_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases fin2_cases (x i) with hxi | hxi <;> rcases fin2_cases (y i) with hyi | hyi <;>
      simp [hxi, hyi]
  linarith

private lemma reflected_minmax_eq_maj {n : ℕ} {X : Set (Corner n)}
    (T : Finset (Fin n)) (d dOpp : Corner n)
    (hT : ∀ i, i ∈ T ↔ i ∈ nonConstCoords X ∧ d i = 1)
    (hdX : d ∈ X)
    (hdOpp_nc : ∀ i ∈ nonConstCoords X, dOpp i = flipBit (d i))
    (hdOpp_c : ∀ i ∉ nonConstCoords X, dOpp i = d i)
    {x y : Corner n} (hx : x ∈ X) (hy : y ∈ X) :
    (fun i => if i ∈ T then max (x i) (y i) else min (x i) (y i)) = majCorner x y d ∧
    (fun i => if i ∈ T then min (x i) (y i) else max (x i) (y i)) = majCorner x y dOpp := by
  have hconst : ∀ i ∉ nonConstCoords X, ∀ c ∈ X, c i = d i := by
    intro i hi c hc; by_contra hne_i
    exact hi (mem_nonConstCoords_iff.mpr ⟨c, hc, d, hdX, hne_i⟩)
  constructor
  · funext i; apply Fin.ext
    dsimp only [majCorner, majBit]
    by_cases hi : i ∈ nonConstCoords X
    · by_cases hdi : d i = 1
      · have hiT : i ∈ T := (hT i).mpr ⟨hi, hdi⟩
        rw [if_pos hiT, hdi]
        rcases fin2_cases (x i) with hxi | hxi <;> rcases fin2_cases (y i) with hyi | hyi <;>
          simp [hxi, hyi]
      · have hiT : i ∉ T := fun h => hdi ((hT i).mp h).2
        rw [if_neg hiT]
        have hdi0 : d i = 0 := by rcases fin2_cases (d i) with h | h <;> simp_all
        rw [hdi0]
        rcases fin2_cases (x i) with hxi | hxi <;> rcases fin2_cases (y i) with hyi | hyi <;>
          simp [hxi, hyi]
    · have hiT : i ∉ T := fun h => hi ((hT i).mp h).1
      rw [if_neg hiT, hconst i hi x hx, hconst i hi y hy]
      rcases fin2_cases (d i) with hdi | hdi <;> simp [hdi]
  · funext i; apply Fin.ext
    dsimp only [majCorner, majBit]
    by_cases hi : i ∈ nonConstCoords X
    · rw [hdOpp_nc i hi]
      by_cases hdi : d i = 1
      · have hiT : i ∈ T := (hT i).mpr ⟨hi, hdi⟩
        rw [if_pos hiT, hdi]
        rcases fin2_cases (x i) with hxi | hxi <;> rcases fin2_cases (y i) with hyi | hyi <;>
          simp [hxi, hyi, flipBit]
      · have hiT : i ∉ T := fun h => hdi ((hT i).mp h).2
        rw [if_neg hiT]
        have hdi0 : d i = 0 := by rcases fin2_cases (d i) with h | h <;> simp_all
        rw [hdi0]
        rcases fin2_cases (x i) with hxi | hxi <;> rcases fin2_cases (y i) with hyi | hyi <;>
          simp [hxi, hyi, flipBit]
    · have hiT : i ∉ T := fun h => hi ((hT i).mp h).1
      rw [if_neg hiT, hdOpp_c i hi, hconst i hi x hx, hconst i hi y hy]
      rcases fin2_cases (d i) with hdi | hdi <;> simp [hdi]

private lemma reflected_argmin_to_submodular {n : ℕ} {h : Corner n → WithTop ℝ}
    (hne : ∃ c : Corner n, h c ≠ ⊤) (T : Finset (Fin n))
    (hall_closed : ∀ p : RealPoint n,
      ∀ x ∈ argminTilt h hne p, ∀ y ∈ argminTilt h hne p,
        (fun i => if i ∈ T then max (x i) (y i) else min (x i) (y i)) ∈ argminTilt h hne p ∧
        (fun i => if i ∈ T then min (x i) (y i) else max (x i) (y i)) ∈ argminTilt h hne p) :
    ∀ x y : Corner n,
      h (fun i => if i ∈ T then max (x i) (y i) else min (x i) (y i)) +
        h (fun i => if i ∈ T then min (x i) (y i) else max (x i) (y i)) ≤ h x + h y := by
  let g : Corner n → WithTop ℝ := fun c => h (flipCorner T c)
  have hgne : ∃ c, g c ≠ ⊤ := by
    rcases hne with ⟨c, hc⟩
    exact ⟨flipCorner T c, by dsimp only [g]; rw [flipCorner_invol]; exact hc⟩
  have hglat : ∀ p : RealPoint n, ∀ x ∈ argminTilt g hgne p, ∀ y ∈ argminTilt g hgne p,
      (fun i => min (x i) (y i)) ∈ argminTilt g hgne p ∧
      (fun i => max (x i) (y i)) ∈ argminTilt g hgne p := by
    intro p
    let q : RealPoint n := fun i => if i ∈ T then -p i else p i
    let K : ℝ := ∑ i : Fin n, if i ∈ T then p i else 0
    have hdot_conj : ∀ c : Corner n,
        dotReal p (cornerReal c) = K + dotReal q (cornerReal (flipCorner T c)) := by
      intro c
      simp only [dotReal, K, q, cornerReal, flipCorner, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ T
      · simp only [if_pos hi, flipBit]
        have : ((1 - (c i).val : ℕ) : ℝ) = 1 - ((c i).val : ℝ) := by
          rcases fin2_cases (c i) with hci | hci <;> simp [hci]
        rw [this]; ring
      · simp [hi]
    have hval_conj : ∀ c : Corner n, valOf g c = valOf h (flipCorner T c) := fun _ => rfl
    have hmin_eq : minTilt g hgne p = minTilt h hne q - K := by
      refine le_antisymm ?_ ?_
      · obtain ⟨c, hc⟩ := argminTilt_nonempty (hne := hne) q
        have h1 := minTilt_le (hne := hgne) p (c := flipCorner T c) (by
          dsimp only [g]; rw [flipCorner_invol]; exact hc.1)
        rw [hval_conj, hdot_conj, flipCorner_invol] at h1
        linarith [hc.2]
      · obtain ⟨c, hc⟩ := argminTilt_nonempty (hne := hgne) p
        have h1 := minTilt_le (hne := hne) q (c := flipCorner T c) hc.1
        rw [← hc.2, hval_conj, hdot_conj]
        linarith
    have hmem_iff : ∀ c : Corner n, c ∈ argminTilt g hgne p ↔ flipCorner T c ∈ argminTilt h hne q := by
      intro c
      simp only [argminTilt, Set.mem_ofPred_eq, g, hval_conj, hdot_conj, hmin_eq]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩
    intro x hx y hy
    have hres := hall_closed q (flipCorner T x) ((hmem_iff x).mp hx)
      (flipCorner T y) ((hmem_iff y).mp hy)
    have hmin_id : flipCorner T (fun i => min (x i) (y i)) =
        fun i => if i ∈ T then max (flipCorner T x i) (flipCorner T y i)
                 else min (flipCorner T x i) (flipCorner T y i) := by
      funext i; apply Fin.ext; dsimp only [flipCorner, flipBit]
      split_ifs <;> (rcases fin2_cases (x i) with hxi | hxi <;>
        rcases fin2_cases (y i) with hyi | hyi <;> simp [hxi, hyi])
    have hmax_id : flipCorner T (fun i => max (x i) (y i)) =
        fun i => if i ∈ T then min (flipCorner T x i) (flipCorner T y i)
                 else max (flipCorner T x i) (flipCorner T y i) := by
      funext i; apply Fin.ext; dsimp only [flipCorner, flipBit]
      split_ifs <;> (rcases fin2_cases (x i) with hxi | hxi <;>
        rcases fin2_cases (y i) with hyi | hyi <;> simp [hxi, hyi])
    exact ⟨(hmem_iff _).mpr (hmin_id ▸ hres.1), (hmem_iff _).mpr (hmax_id ▸ hres.2)⟩
  have hsub := submodular_from_lattice_argmins hgne hglat
  intro x y
  have hstep := hsub (flipCorner T x) (flipCorner T y)
  have hmin_id : flipCorner T (fun i => min (flipCorner T x i) (flipCorner T y i)) =
      fun i => if i ∈ T then max (x i) (y i) else min (x i) (y i) := by
    funext i; apply Fin.ext; dsimp only [flipCorner, flipBit]
    split_ifs <;> (rcases fin2_cases (x i) with hxi | hxi <;>
      rcases fin2_cases (y i) with hyi | hyi <;> simp [hxi, hyi])
  have hmax_id : flipCorner T (fun i => max (flipCorner T x i) (flipCorner T y i)) =
      fun i => if i ∈ T then min (x i) (y i) else max (x i) (y i) := by
    funext i; apply Fin.ext; dsimp only [flipCorner, flipBit]
    split_ifs <;> (rcases fin2_cases (x i) with hxi | hxi <;>
      rcases fin2_cases (y i) with hyi | hyi <;> simp [hxi, hyi])
  simpa only [g, hmin_id, hmax_id, flipCorner_invol] using hstep

private lemma cubeUJ_implies_dconvex {n : ℕ} {h : Corner n → WithTop ℝ}
    (hUJ : CubeUJ h) :
    ∃ T : Finset (Fin n), ∀ x y : Corner n,
      h (fun i => if i ∈ T then max (x i) (y i) else min (x i) (y i)) +
        h (fun i => if i ∈ T then min (x i) (y i) else max (x i) (y i)) ≤ h x + h y := by
  classical
  by_cases hne : ∃ c : Corner n, h c ≠ ⊤
  · let X : Set (Corner n) := {c | h c ≠ ⊤}
    -- X itself is {u | cubeExt h (u/2) ≠ ⊤} on corners, closed under odd/even mid
    have hX_props : (∀ x ∈ X, ∀ y ∈ X, ∀ w ∈ X, majCorner x y w ∈ X) ∧
        (∃ a : Corner n → ℝ, (∀ c, 0 ≤ a c) ∧ (∀ c, 0 < a c → c ∈ X) ∧
          (∑ c, a c) = 1 ∧ (∑ c, a c • cornerReal c) = relCenter X) := by
      refine cube_mid_closed_props hne fun u v hu hv huX hvX => ?_
      have hne_iff : ∀ x : RealPoint n,
          (∃ a : Corner n → ℝ, (∀ c, 0 ≤ a c) ∧ (∀ c, 0 < a c → c ∈ X) ∧
            (∑ c, a c) = 1 ∧ (∑ c, a c • cornerReal c) = x) ↔ cubeExt h x ≠ ⊤ := by
        intro x; constructor
        · rintro ⟨a, ha0, haX, h1, hsum⟩
          have hfeas : a ∈ CubeFeasible h x := ⟨ha0, fun c htop => by
            by_contra hne0; exact haX c (lt_of_le_of_ne (ha0 c) (Ne.symm hne0)) htop, h1, hsum⟩
          have hle := cubeExt_le_of_mem hfeas
          intro htop; rw [htop] at hle; exact WithTop.coe_ne_top (top_unique hle)
        · intro hnt
          rcases WithTop.ne_top_iff_exists.mp hnt with ⟨r, hr⟩
          obtain ⟨a, ha, -, -⟩ := cubeExt_attained hr.symm
          exact ⟨a, ha.1, fun c hpos htop => by linarith [ha.2.1 c htop], ha.2.2.1, ha.2.2.2⟩
      have hu_nt := (hne_iff _).mp huX
      have hv_nt := (hne_iff _).mp hvX
      rcases WithTop.ne_top_iff_exists.mp hu_nt with ⟨ru, hru⟩
      rcases WithTop.ne_top_iff_exists.mp hv_nt with ⟨rv, hrv⟩
      have hstep := hUJ u v hu hv
      rw [← hru, ← hrv] at hstep
      exact ⟨(hne_iff _).mpr (withTop_add_le_coe_left_ne_top (by exact_mod_cast hstep)),
             (hne_iff _).mpr (withTop_add_le_coe_right_ne_top (by exact_mod_cast hstep))⟩
    -- Therefore cubeExt h (relCenter X) ≠ ⊤
    let cX : RealPoint n := relCenter X
    have hcX_nt : cubeExt h cX ≠ ⊤ := by
      rcases hX_props.2 with ⟨a, ha0, haX, h1, hsum⟩
      have hfeas : a ∈ CubeFeasible h cX := ⟨ha0, fun c htop => by
        by_contra hne0; exact haX c (lt_of_le_of_ne (ha0 c) (Ne.symm hne0)) htop, h1, hsum⟩
      have hle := cubeExt_le_of_mem hfeas
      intro htop; rw [htop] at hle; exact WithTop.coe_ne_top (top_unique hle)
    rcases WithTop.ne_top_iff_exists.mp hcX_nt with ⟨rcX, hrcX⟩
    -- Define subdifferential P0 = {p | ∀ c ∈ X, valOf h c - ⟨p, c⟩ ≥ rcX - ⟨p, cX⟩}
    let P0 : Set (RealPoint n) :=
      {p | ∀ c : Corner n, h c ≠ ⊤ → rcX - dotReal p cX ≤ valOf h c - dotReal p (cornerReal c)}
    have hP0_iff : ∀ p : RealPoint n, p ∈ P0 ↔
        (∃ a : Corner n → ℝ, (∀ c, 0 ≤ a c) ∧ (∀ c, 0 < a c → c ∈ argminTilt h hne p) ∧
          (∑ c, a c) = 1 ∧ (∑ c, a c • cornerReal c) = cX) := by
      intro p
      rw [← cubeExt_tilt_eq_minTilt_iff p cX, cubeExt_tilt, ← hrcX]
      constructor
      · intro hp
        have hmin_eq : minTilt h hne p = rcX - dotReal p cX := by
          refine le_antisymm ?_ ?_
          · have hge := cubeExt_tilt_ge_minTilt (hne := hne) p cX
            rw [cubeExt_tilt, ← hrcX] at hge
            have : minTilt h hne p ≤ rcX + -dotReal p cX := by exact_mod_cast hge
            linarith
          · obtain ⟨c, hc⟩ := argminTilt_nonempty (hne := hne) p
            rw [← hc.2]; exact hp c hc.1
        rw [hmin_eq, ← WithTop.coe_add, sub_eq_add_neg]
      · intro heq c hc
        have hmin_eq : minTilt h hne p = rcX - dotReal p cX := by
          have : rcX + -dotReal p cX = minTilt h hne p := by
            rw [← WithTop.coe_add] at heq; exact WithTop.coe_injective heq
          linarith
        rw [← hmin_eq]; exact minTilt_le p hc
    -- P0 is nonempty by exact_farkas_cube
    have hP0_ne : P0.Nonempty := by
      obtain ⟨p, hp⟩ := exact_farkas_cube hrcX.symm
      refine ⟨p, fun c hc => ?_⟩
      have hpc := hp c
      rcases WithTop.ne_top_iff_exists.mp hc with ⟨vc, hvc⟩
      simp only [tiltFunc, ← hvc] at hpc
      have : rcX - dotReal p cX ≤ vc + -dotReal p (cornerReal c) := by
        rw [← WithTop.coe_add] at hpc; exact WithTop.coe_le_coe.mp hpc
      rw [valOf_coe hvc.symm]; linarith
    -- For p1, p2 ∈ P0, (p1 + p2)/2 ∈ P0 and argmin((p1+p2)/2) = argmin(p1) ∩ argmin(p2)
    have hP0_inter : ∀ p1 ∈ P0, ∀ p2 ∈ P0,
        ∃ q ∈ P0, argminTilt h hne q = argminTilt h hne p1 ∩ argminTilt h hne p2 := by
      intro p1 hp1 p2 hp2
      let q : RealPoint n := fun i => (p1 i + p2 i) / 2
      have hdot_q : ∀ y : RealPoint n, dotReal q y = (dotReal p1 y + dotReal p2 y) / 2 := by
        intro y; simp only [dotReal, q]
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hqP0 : q ∈ P0 := by
        intro c hc
        rw [hdot_q cX, hdot_q (cornerReal c)]
        linarith [hp1 c hc, hp2 c hc]
      have hmin_of_P0 : ∀ p ∈ P0, minTilt h hne p = rcX - dotReal p cX := by
        intro p hp
        have heq := (cubeExt_tilt_eq_minTilt_iff p cX).mpr ((hP0_iff p).mp hp)
        rw [cubeExt_tilt, ← hrcX] at heq
        have : rcX + -dotReal p cX = minTilt h hne p := by exact_mod_cast heq
        linarith
      refine ⟨q, hqP0, ?_⟩
      ext c
      simp only [argminTilt, Set.mem_inter_iff, Set.mem_ofPred_eq,
        hmin_of_P0 q hqP0, hmin_of_P0 p1 hp1, hmin_of_P0 p2 hp2, hdot_q]
      constructor
      · rintro ⟨hc, hceq⟩
        have h1 := hp1 c hc
        have h2 := hp2 c hc
        exact ⟨⟨hc, by linarith⟩, ⟨hc, by linarith⟩⟩
      · rintro ⟨⟨hc, h1⟩, ⟨_, h2⟩⟩
        exact ⟨hc, by linarith⟩
    -- Take minimum argminTilt over finite family {A_p | p ∈ P0}
    let fam : Finset (Finset (Corner n)) :=
      Finset.univ.filter fun S : Finset (Corner n) =>
        ∃ p ∈ P0, ∀ c : Corner n, c ∈ S ↔ c ∈ argminTilt h hne p
    have hfam_ne : fam.Nonempty := by
      rcases hP0_ne with ⟨p, hp⟩
      refine ⟨Finset.univ.filter (fun c => c ∈ argminTilt h hne p),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp, fun c => by simp⟩⟩
    obtain ⟨Smin, hSmin_mem, hSmin_card⟩ :=
      Finset.exists_min_image fam Finset.card hfam_ne
    obtain ⟨qStar, hqStar_P0, hSmin_eq⟩ := (Finset.mem_filter.mp hSmin_mem).2
    have hqStar_min : ∀ p ∈ P0, argminTilt h hne qStar ⊆ argminTilt h hne p := by
      intro p hp
      obtain ⟨q', hq'P0, hq'eq⟩ := hP0_inter qStar hqStar_P0 p hp
      let S' : Finset (Corner n) := Finset.univ.filter fun c => c ∈ argminTilt h hne q'
      have hS'_mem : S' ∈ fam :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, q', hq'P0, fun c => by simp [S']⟩
      have hS'_sub : S' ⊆ Smin := by
        intro c hc
        rw [hSmin_eq]
        have hc' : c ∈ argminTilt h hne q' := (Finset.mem_filter.mp hc).2
        rw [hq'eq] at hc'
        exact hc'.1
      have hcard_le : Smin.card ≤ S'.card := hSmin_card S' hS'_mem
      have hSeq : S' = Smin := Finset.eq_of_subset_of_card_le hS'_sub hcard_le
      intro c hc
      have hcS' : c ∈ S' := hSeq.symm ▸ (hSmin_eq c).mpr hc
      have hc' : c ∈ argminTilt h hne q' := (Finset.mem_filter.mp hcS').2
      rw [hq'eq] at hc'
      exact hc'.2
    -- Show nonConstCoords (argminTilt qStar) = nonConstCoords X
    have hI_qStar : nonConstCoords (argminTilt h hne qStar) = nonConstCoords X := by
      refine Finset.Subset.antisymm ?_ ?_
      · intro i hi
        simp only [nonConstCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rcases hi with ⟨x, hx, y, hy, hxy⟩; exact ⟨x, hx.1, y, hy.1, hxy⟩
      · intro i hi
        by_contra hnot
        obtain ⟨a, ha0, haA, ha1, hasum⟩ := (hP0_iff qStar).mp hqStar_P0
        obtain ⟨c0, hc0⟩ := argminTilt_nonempty (hne := hne) qStar
        have hconst : ∀ c ∈ argminTilt h hne qStar, c i = c0 i := by
          intro c hc; by_contra hne_i
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨c, hc, c0, hc0, hne_i⟩⟩)
        have hsum_i := congrFun hasum i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cornerReal, cX, relCenter, if_pos hi] at hsum_i
        have hval : (∑ c : Corner n, a c * ((c i).val : ℝ)) = ((c0 i).val : ℝ) := by
          calc ∑ c : Corner n, a c * ((c i).val : ℝ)
              = ∑ c : Corner n, a c * ((c0 i).val : ℝ) := by
                  refine Finset.sum_congr rfl fun c _ => ?_
                  by_cases hc : 0 < a c
                  · rw [hconst c (haA c hc)]
                  · have h0 : a c = 0 := le_antisymm (not_lt.mp hc) (ha0 c)
                    simp [h0]
            _ = ((c0 i).val : ℝ) := by rw [← Finset.sum_mul, ha1, one_mul]
        rw [hval] at hsum_i
        have hc0v : (c0 i).val = 0 ∨ (c0 i).val = 1 := by omega
        rcases hc0v with h0 | h1
        · rw [h0] at hsum_i; norm_num at hsum_i
        · rw [h1] at hsum_i; norm_num at hsum_i
    -- Obtain relative opposite pair d, dOpp in argminTilt qStar
    have hqStar_props := argminTilt_maj_and_center (hne := hne) hUJ qStar
    obtain ⟨d, hd_in, hdOpp_in⟩ :=
      rel_opp_from_maj_and_center hqStar_props.1
        (Classical.choose_spec hqStar_props.2).1
        (Classical.choose_spec hqStar_props.2).2.1
        (Classical.choose_spec hqStar_props.2).2.2.1
        (Classical.choose_spec hqStar_props.2).2.2.2
    let T : Finset (Fin n) := (nonConstCoords X).filter fun i => d i = 1
    -- Show for every p : RealPoint n, flipCorner T '' argminTilt h p is (⊓, ⊔)-closed
    have hall_closed : ∀ p : RealPoint n,
        ∀ x ∈ argminTilt h hne p, ∀ y ∈ argminTilt h hne p,
          (fun i => if i ∈ T then max (x i) (y i) else min (x i) (y i)) ∈ argminTilt h hne p ∧
          (fun i => if i ∈ T then min (x i) (y i) else max (x i) (y i)) ∈ argminTilt h hne p := by
      intro p
      obtain ⟨p', hpSub, hpFull⟩ := argmin_extend_to_full_coords (hne := hne) p
      -- Show p' ∈ P0!
      have hp'_props := argminTilt_maj_and_center (hne := hne) hUJ p'
      have hrc_eq : relCenter (argminTilt h hne p') = cX := by
        funext i
        dsimp only [cX, relCenter]
        by_cases hi : i ∈ nonConstCoords X
        · have hi' : i ∈ nonConstCoords (argminTilt h hne p') := hpFull.symm ▸ hi
          rw [if_pos hi', if_pos hi]
        · have hi' : i ∉ nonConstCoords (argminTilt h hne p') := by rwa [hpFull]
          rw [if_neg hi', if_neg hi]
          obtain ⟨c0, hc0⟩ := argminTilt_nonempty (hne := hne) p'
          have hconstX : ∀ c ∈ X, c i = c0 i := by
            intro c hc; by_contra hne_i
            exact hi (mem_nonConstCoords_iff.mpr ⟨c, hc, c0, hc0.1, hne_i⟩)
          have hiff : (∃ x ∈ argminTilt h hne p', x i = 1) ↔ (∃ x ∈ X, x i = 1) := by
            constructor
            · rintro ⟨x, hx, hxi⟩; exact ⟨x, hx.1, hxi⟩
            · rintro ⟨x, hx, hxi⟩; exact ⟨c0, hc0, (hconstX x hx).symm.trans hxi⟩
          by_cases he : ∃ x ∈ X, x i = 1
          · rw [if_pos (hiff.mpr he), if_pos he]
          · rw [if_neg (fun h => he (hiff.mp h)), if_neg he]
      have hp'_P0 : p' ∈ P0 := by
        rw [hP0_iff]
        rcases hp'_props.2 with ⟨a, ha0, haA, ha1, hasum⟩
        exact ⟨a, ha0, haA, ha1, hasum.trans hrc_eq⟩
      have hd_in_p' : d ∈ argminTilt h hne p' := hqStar_min p' hp'_P0 hd_in
      have hdOpp_in_p' : relOpp (argminTilt h hne qStar) d ∈ argminTilt h hne p' :=
        hqStar_min p' hp'_P0 hdOpp_in
      -- Show argminTilt h p' is closed under T-reflected min/max
      have hT_iff : ∀ i, i ∈ T ↔ i ∈ nonConstCoords X ∧ d i = 1 := fun i => by
        simp [T]
      have hdOpp_nc : ∀ i ∈ nonConstCoords X,
          relOpp (argminTilt h hne qStar) d i = flipBit (d i) := fun i hi => by
        dsimp only [relOpp]; rw [if_pos (hI_qStar.symm ▸ hi)]
      have hdOpp_c : ∀ i ∉ nonConstCoords X,
          relOpp (argminTilt h hne qStar) d i = d i := fun i hi => by
        dsimp only [relOpp]; rw [if_neg (by rwa [hI_qStar])]
      have hp'_closed : ∀ x ∈ argminTilt h hne p', ∀ y ∈ argminTilt h hne p',
          (fun i => if i ∈ T then max (x i) (y i) else min (x i) (y i)) ∈ argminTilt h hne p' ∧
          (fun i => if i ∈ T then min (x i) (y i) else max (x i) (y i)) ∈ argminTilt h hne p' := by
        intro x hx y hy
        obtain ⟨h1, h2⟩ := reflected_minmax_eq_maj T d (relOpp (argminTilt h hne qStar) d)
          hT_iff hd_in.1 hdOpp_nc hdOpp_c hx.1 hy.1
        rw [h1, h2]
        exact ⟨hp'_props.1 x hx y hy d hd_in_p',
               hp'_props.1 x hx y hy (relOpp (argminTilt h hne qStar) d) hdOpp_in_p'⟩
      -- Transfer from argminTilt p' to argminTilt p via linearity on argminTilt p'!
      intro x hx y hy
      let u : Corner n := fun i => if i ∈ T then max (x i) (y i) else min (x i) (y i)
      let v : Corner n := fun i => if i ∈ T then min (x i) (y i) else max (x i) (y i)
      have huv_p' := hp'_closed x (hpSub hx) y (hpSub hy)
      have hdot_uv : ∀ q : RealPoint n,
          dotReal q (cornerReal u) + dotReal q (cornerReal v) =
            dotReal q (cornerReal x) + dotReal q (cornerReal y) := by
        intro q
        simp only [dotReal, ← Finset.sum_add_distrib, cornerReal, u, v]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> (rcases fin2_cases (x i) with hxi | hxi <;>
          rcases fin2_cases (y i) with hyi | hyi <;> simp [hxi, hyi])
      have hval_sum : valOf h u + valOf h v = valOf h x + valOf h y := by
        have h1 := huv_p'.1.2
        have h2 := huv_p'.2.2
        have h3 := (hpSub hx).2
        have h4 := (hpSub hy).2
        have hdp' := hdot_uv p'
        linarith
      have hge_u := minTilt_le (hne := hne) p huv_p'.1.1
      have hge_v := minTilt_le (hne := hne) p huv_p'.2.1
      have hdp := hdot_uv p
      have hx2 := hx.2
      have hy2 := hy.2
      exact ⟨⟨huv_p'.1.1, by linarith⟩, ⟨huv_p'.2.1, by linarith⟩⟩
    exact ⟨T, reflected_argmin_to_submodular hne T hall_closed⟩
  · push Not at hne
    refine ⟨∅, fun x y => ?_⟩
    simp [hne]

private lemma localUJ_implies_allD {n : ℕ} {f : LatticePoint n → WithTop ℝ}
    (hUJ : UJConvex (fun x : LatticePoint n => localExtension f (fun i => (x i : ℝ) / 2))) :
    ∀ z : LatticePoint n, DConvexAt f z :=
  fun z => cubeUJ_implies_dconvex (localUJ_implies_cubeUJ hUJ z)

/-! ### Section 5: `IntegrallyConvex f ∧ allD → localUJ` (Uncrossing + 4-Quarter Chain Formula) -/

private def hammingWeight {n : ℕ} (c : Corner n) : ℝ :=
  ∑ i : Fin n, ((c i).val : ℝ)

private lemma submodular_chain_attained {n : ℕ} {g : Corner n → WithTop ℝ}
    (hsub : ∀ x y : Corner n,
      g (fun i => min (x i) (y i)) + g (fun i => max (x i) (y i)) ≤ g x + g y)
    {x : RealPoint n} {r : ℝ} (hr : cubeExt g x = (r : WithTop ℝ)) :
    ∃ a ∈ CubeFeasible g x, cubeLinObj g a = r ∧
      ∀ u v : Corner n, 0 < a u → 0 < a v →
        (∀ i, u i ≤ v i) ∨ (∀ i, v i ≤ u i) := by
  classical
  obtain ⟨aMin, haMin, hvalMin, hmin⟩ := cubeExt_attained hr
  let Kstar : Set (Corner n → ℝ) := {a ∈ CubeFeasible g x | cubeLinObj g a = r}
  have hKstar_comp : IsCompact Kstar :=
    (isCompact_cubeFeasible g x).of_isClosed_subset
      ((isCompact_cubeFeasible g x).isClosed.inter
        (isClosed_eq (continuous_cubeLinObj g) continuous_const))
      (fun _ ha => ha.1)
  let psi : (Corner n → ℝ) → ℝ := fun a => ∑ c : Corner n, a c * (hammingWeight c) ^ 2
  have hpsi_cont : Continuous psi :=
    continuous_finsetSum _ fun c _ => (continuous_apply c).mul continuous_const
  obtain ⟨a, ⟨haFeas, haVal⟩, haMax⟩ :=
    hKstar_comp.exists_isMaxOn ⟨aMin, haMin, hvalMin⟩ hpsi_cont.continuousOn
  refine ⟨a, haFeas, haVal, fun u v hau hav => ?_⟩
  by_contra hinc
  push Not at hinc
  rcases hinc with ⟨⟨i1, hi1⟩, ⟨i2, hi2⟩⟩
  let uMeet : Corner n := fun i => min (u i) (v i)
  let uJoin : Corner n := fun i => max (u i) (v i)
  have huv_ne : u ≠ v := fun heq => by rw [heq] at hi1; exact lt_irrefl _ hi1
  have hgu_nt : g u ≠ ⊤ := fun htop => by linarith [haFeas.2.1 u htop]
  have hgv_nt : g v ≠ ⊤ := fun htop => by linarith [haFeas.2.1 v htop]
  have hstep := hsub u v
  have hm_nt : g uMeet ≠ ⊤ := by
    apply withTop_add_le_coe_left_ne_top (r := valOf g u + valOf g v)
    rw [← coe_valOf_of_ne_top hgu_nt, ← coe_valOf_of_ne_top hgv_nt] at hstep
    exact_mod_cast hstep
  have hj_nt : g uJoin ≠ ⊤ := by
    apply withTop_add_le_coe_right_ne_top (r := valOf g u + valOf g v)
    rw [← coe_valOf_of_ne_top hgu_nt, ← coe_valOf_of_ne_top hgv_nt] at hstep
    exact_mod_cast hstep
  have hsub_r : valOf g uMeet + valOf g uJoin ≤ valOf g u + valOf g v := by
    rw [← coe_valOf_of_ne_top hgu_nt, ← coe_valOf_of_ne_top hgv_nt,
        ← coe_valOf_of_ne_top hm_nt, ← coe_valOf_of_ne_top hj_nt] at hstep
    exact_mod_cast hstep
  let eps : ℝ := min (a u) (a v)
  have heps : 0 < eps := lt_min hau hav
  let a' : Corner n → ℝ := fun c =>
    a c - (if c = u then eps else 0) - (if c = v then eps else 0) +
      (if c = uMeet then eps else 0) + (if c = uJoin then eps else 0)
  have ha'_feas : a' ∈ CubeFeasible g x := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c; dsimp only [a']
      have h1 : 0 ≤ (if c = uMeet then eps else 0) := by split_ifs <;> linarith
      have h2 : 0 ≤ (if c = uJoin then eps else 0) := by split_ifs <;> linarith
      by_cases hcu : c = u
      · rw [hcu] at h1 h2 ⊢; simp only [ite_true, if_neg huv_ne]
        have : eps ≤ a u := min_le_left _ _
        linarith
      · by_cases hcv : c = v
        · rw [hcv] at h1 h2 ⊢; simp only [ite_true, if_neg (Ne.symm huv_ne)]
          have : eps ≤ a v := min_le_right _ _
          linarith
        · simp only [if_neg hcu, if_neg hcv]; linarith [haFeas.1 c]
    · intro c htop
      have hc0 : a c = 0 := haFeas.2.1 c htop
      have hcu : c ≠ u := fun h => hgu_nt (h ▸ htop)
      have hcv : c ≠ v := fun h => hgv_nt (h ▸ htop)
      have hcm : c ≠ uMeet := fun h => hm_nt (h ▸ htop)
      have hcj : c ≠ uJoin := fun h => hj_nt (h ▸ htop)
      simp [a', hc0, hcu, hcv, hcm, hcj]
    · simp only [a', Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp [haFeas.2.2.1]
    · funext i
      have hxi := congrFun haFeas.2.2.2 i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cornerReal] at hxi ⊢
      have hcoord : ((uMeet i).val : ℝ) + ((uJoin i).val : ℝ) = ((u i).val : ℝ) + ((v i).val : ℝ) := by
        dsimp only [uMeet, uJoin]
        rcases fin2_cases (u i) with hui | hui <;> rcases fin2_cases (v i) with hvi | hvi <;>
          simp [hui, hvi]
      calc ∑ c : Corner n, a' c * ((c i).val : ℝ)
          = (∑ c : Corner n, a c * ((c i).val : ℝ)) -
            eps * ((u i).val : ℝ) - eps * ((v i).val : ℝ) +
            eps * ((uMeet i).val : ℝ) + eps * ((uJoin i).val : ℝ) := by
              simp only [a', add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
              simp
        _ = x i := by rw [hxi]; nlinarith
  have ha'_val : cubeLinObj g a' = r := by
    have hdiff : cubeLinObj g a' - cubeLinObj g a =
        eps * (valOf g uMeet + valOf g uJoin - valOf g u - valOf g v) := by
      unfold cubeLinObj
      simp only [a', add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp; ring
    have hle : cubeLinObj g a' ≤ r := by rw [haVal] at hdiff; nlinarith
    exact le_antisymm hle (hmin a' ha'_feas)
  have hpsi_gt : psi a < psi a' := by
    have hdiff : psi a' - psi a =
        eps * ((hammingWeight uMeet) ^ 2 + (hammingWeight uJoin) ^ 2 -
          (hammingWeight u) ^ 2 - (hammingWeight v) ^ 2) := by
      dsimp only [psi]
      simp only [a', add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp; ring
    have hsum_w : hammingWeight uMeet + hammingWeight uJoin = hammingWeight u + hammingWeight v := by
      simp only [hammingWeight, ← Finset.sum_add_distrib, uMeet, uJoin]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases fin2_cases (u i) with hui | hui <;> rcases fin2_cases (v i) with hvi | hvi <;>
        simp [hui, hvi]
    have hlt_u : hammingWeight uMeet < hammingWeight u := by
      apply Finset.sum_lt_sum
      · intro i _; dsimp only [uMeet]
        rcases fin2_cases (u i) with hui | hui <;> rcases fin2_cases (v i) with hvi | hvi <;>
          simp [hui, hvi]
      · refine ⟨i1, Finset.mem_univ i1, ?_⟩
        dsimp only [uMeet]
        rcases fin2_cases (u i1) with hui | hui <;> rcases fin2_cases (v i1) with hvi | hvi <;>
          simp_all
    have hlt_v : hammingWeight uMeet < hammingWeight v := by
      apply Finset.sum_lt_sum
      · intro i _; dsimp only [uMeet]
        rcases fin2_cases (u i) with hui | hui <;> rcases fin2_cases (v i) with hvi | hvi <;>
          simp [hui, hvi]
      · refine ⟨i2, Finset.mem_univ i2, ?_⟩
        dsimp only [uMeet]
        rcases fin2_cases (u i2) with hui | hui <;> rcases fin2_cases (v i2) with hvi | hvi <;>
          simp_all
    have hsq_pos : 0 < (hammingWeight uMeet) ^ 2 + (hammingWeight uJoin) ^ 2 -
        (hammingWeight u) ^ 2 - (hammingWeight v) ^ 2 := by
      have huJ : hammingWeight uJoin = hammingWeight u + hammingWeight v - hammingWeight uMeet := by
        linarith
      have hid : (hammingWeight uMeet) ^ 2 + (hammingWeight uJoin) ^ 2 -
          (hammingWeight u) ^ 2 - (hammingWeight v) ^ 2 =
          2 * (hammingWeight u - hammingWeight uMeet) * (hammingWeight v - hammingWeight uMeet) := by
        rw [huJ]; ring
      rw [hid]
      have h1 : 0 < hammingWeight u - hammingWeight uMeet := by linarith
      have h2 : 0 < hammingWeight v - hammingWeight uMeet := by linarith
      positivity
    nlinarith
  have hle_max : psi a' ≤ psi a := haMax ⟨ha'_feas, ha'_val⟩
  linarith

private lemma submodular_quarter_midpoint_ineq {n : ℕ} {g : Corner n → WithTop ℝ}
    (hsub : ∀ x y : Corner n,
      g (fun i => min (x i) (y i)) + g (fun i => max (x i) (y i)) ≤ g x + g y)
    {P Q M : RealPoint n}
    (hPQM : ∀ i : Fin n,
      (P i = 0 ∧ Q i = 0 ∧ M i = 0) ∨
      (P i = 1 / 2 ∧ Q i = 0 ∧ M i = 1 / 4) ∨
      (P i = 1 / 2 ∧ Q i = 1 / 2 ∧ M i = 1 / 2) ∨
      (P i = 1 / 2 ∧ Q i = 1 ∧ M i = 3 / 4) ∨
      (P i = 1 ∧ Q i = 1 ∧ M i = 1)) :
    cubeExt g P + cubeExt g Q ≤ cubeExt g M + cubeExt g M := by
  classical
  by_cases hM : cubeExt g M = ⊤
  · rw [hM, WithTop.top_add]; exact le_top
  rcases WithTop.ne_top_iff_exists.mp hM with ⟨rM, hrM⟩
  obtain ⟨a, haFeas, haVal, hchain⟩ := submodular_chain_attained hsub hrM.symm
  -- Define the 4 quarter-level corners c0 ≤ c1 ≤ c2 ≤ c3
  let level : ℝ → Corner n := fun t i => ⟨if t ≤ M i then 1 else 0, by split_ifs <;> omega⟩
  let c0 : Corner n := level 1
  let c1 : Corner n := level (3 / 4)
  let c2 : Corner n := level (1 / 2)
  let c3 : Corner n := level (1 / 4)
  -- For any t ∈ (0, 1], let s(w) = ∑_{v ≥ w} a v (for w ∈ supp(a)); actually even simpler:
  -- Order supp(a) strictly by hammingWeight!
  -- Even cleaner WITHOUT sorting: for each w ∈ supp(a), define
  --   lo(w) = ∑_{v ∈ supp(a), v > w} a v, hi(w) = ∑_{v ∈ supp(a), v ≥ w} a v = lo(w) + a w!
  let S : Finset (Corner n) := Finset.univ.filter fun c => 0 < a c
  have hS_total : ∀ u ∈ S, ∀ v ∈ S, u ≤ v ∨ v ≤ u := fun u hu v hv =>
    hchain u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  let hiS : Corner n → ℝ := fun w => ∑ v ∈ S.filter (fun v => w ≤ v), a v
  let loS : Corner n → ℝ := fun w => ∑ v ∈ S.filter (fun v => w < v), a v
  have hhi_sub_lo : ∀ w ∈ S, hiS w - loS w = a w := by
    intro w hw
    have hsplit : S.filter (fun v => w ≤ v) = insert w (S.filter (fun v => w < v)) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hvS, hwv⟩
        by_cases h : v = w
        · left; exact h
        · right; exact ⟨hvS, lt_of_le_of_ne hwv (Ne.symm h)⟩
      · rintro (hvw | ⟨hvS, hwv⟩)
        · rw [hvw]; exact ⟨hw, le_refl w⟩
        · exact ⟨hvS, le_of_lt hwv⟩
    have hnot : w ∉ S.filter (fun v => w < v) := by simp
    dsimp only [hiS, loS]
    rw [hsplit, Finset.sum_insert hnot]; ring
  -- Key property: for every w ∈ S and every t with loS w < t ≤ hiS w, level t = w!
  have hlevel_eq : ∀ w ∈ S, ∀ t : ℝ, loS w < t → t ≤ hiS w → level t = w := by
    intro w hw t hlo hhi
    funext i
    have hMi : M i = ∑ v ∈ S, a v * ((v i).val : ℝ) := by
      have h1 := congrFun haFeas.2.2.2 i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cornerReal] at h1
      rw [← h1]
      refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
      intro v _ hv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
      have h0 : a v = 0 := le_antisymm hv (haFeas.1 v)
      simp [h0]
    apply Fin.ext
    dsimp only [level]
    have hwi : (w i).val = 0 ∨ (w i).val = 1 := by omega
    rcases hwi with h0 | h1
    · -- w i = 0: every v ∈ S with v i = 1 must satisfy w < v!
      have hM_le_lo : M i ≤ loS w := by
        rw [hMi]
        dsimp only [loS]
        calc ∑ v ∈ S, a v * ((v i).val : ℝ)
            ≤ ∑ v ∈ S, if v ∈ S.filter (fun v => w < v) then a v else 0 := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hv0 : 0 ≤ a v := haFeas.1 v
                by_cases hvi : (v i).val = 1
                · have hlt : w < v := by
                    rcases hS_total w hw v hv with hle | hge
                    · refine lt_of_le_of_ne hle ?_
                      intro heq; rw [← heq] at hvi; omega
                    · exfalso; have := hge i; have : (v i).val ≤ (w i).val := this; omega
                  have hmem : v ∈ S.filter (fun v => w < v) := Finset.mem_filter.mpr ⟨hv, hlt⟩
                  rw [if_pos hmem, hvi]; norm_num
                · have hv0' : (v i).val = 0 := by omega
                  rw [hv0']; simp only [Nat.cast_zero, mul_zero]
                  by_cases hmem : v ∈ S.filter (fun v => w < v) <;> simp [hmem, hv0]
          _ = ∑ v ∈ S.filter (fun v => w < v), a v := by
                rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      have hnt : ¬ (t ≤ M i) := by linarith
      rw [if_neg hnt, h0]
    · -- w i = 1: every v ∈ S with w ≤ v has v i = 1, so hiS w ≤ M i!
      have hhi_le_M : hiS w ≤ M i := by
        rw [hMi]
        dsimp only [hiS]
        calc ∑ v ∈ S.filter (fun v => w ≤ v), a v
            = ∑ v ∈ S, if w ≤ v then a v else 0 := by rw [Finset.sum_filter]
          _ ≤ ∑ v ∈ S, a v * ((v i).val : ℝ) := by
                refine Finset.sum_le_sum fun v hv => ?_
                have hv0 : 0 ≤ a v := haFeas.1 v
                split_ifs with hle
                · have hvi : (v i).val = 1 := by
                    have := hle i; have : (w i).val ≤ (v i).val := this; omega
                  rw [hvi]; norm_num
                · positivity
      have htM : t ≤ M i := le_trans hhi hhi_le_M
      rw [if_pos htM, h1]
  -- Evaluate at the 4 midpoints t ∈ {7/8, 5/8, 3/8, 1/8} and show each interval (loS w, hiS w]
  -- partitions (0, 1]!
  -- First show: for every t ∈ (0, 1], there is a unique w ∈ S with loS w < t ≤ hiS w!
  have hcover : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ w ∈ S, loS w < t ∧ t ≤ hiS w := by
    intro t ht0 ht1
    let above : Finset (Corner n) := S.filter fun w => t ≤ hiS w
    have habove_ne : above.Nonempty := by
      have hSne : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hsum0 : (∑ c : Corner n, a c) = 0 := Finset.sum_eq_zero fun c _ => by
          have : c ∉ S := by rw [hempty]; simp
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
          exact le_antisymm this (haFeas.1 c)
        linarith [haFeas.2.2.1]
      -- Minimum element w0 of the chain S has hiS w0 = ∑_{v ∈ S} a v = 1 ≥ t!
      obtain ⟨w0, hw0, hw0_min⟩ := Finset.exists_min_image S hammingWeight hSne
      have halle : ∀ v ∈ S, w0 ≤ v := by
        intro v hv
        rcases hS_total w0 hw0 v hv with hle | hge
        · exact hle
        · have hle_w := hw0_min v hv
          have heq : v = w0 := by
            by_contra hne
            have hlt : hammingWeight v < hammingWeight w0 := by
              obtain ⟨i, hi⟩ : ∃ i, v i < w0 i := by
                by_contra hall; push Not at hall
                exact hne (le_antisymm hge hall)
              apply Finset.sum_lt_sum
              · intro j _; exact_mod_cast (hge j)
              · exact ⟨i, Finset.mem_univ i, by exact_mod_cast hi⟩
            linarith
          rw [heq]
      have hhi1 : hiS w0 = 1 := by
        dsimp only [hiS]
        have hfilt : S.filter (fun v => w0 ≤ v) = S :=
          Finset.filter_true_of_mem fun v hv => halle v hv
        rw [hfilt, ← haFeas.2.2.1]
        refine Finset.sum_subset (Finset.subset_univ S) fun v _ hv => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
        exact le_antisymm hv (haFeas.1 v)
      exact ⟨w0, Finset.mem_filter.mpr ⟨hw0, hhi1.symm ▸ ht1⟩⟩
    -- Take wMax ∈ above maximizing hammingWeight!
    obtain ⟨w, hw_ab, hw_max⟩ := Finset.exists_max_image above hammingWeight habove_ne
    have hwS : w ∈ S := (Finset.mem_filter.mp hw_ab).1
    have hthi : t ≤ hiS w := (Finset.mem_filter.mp hw_ab).2
    refine ⟨w, hwS, ?_, hthi⟩
    by_cases hgt : (S.filter fun v => w < v).Nonempty
    · obtain ⟨w', hw'_mem, hw'_min⟩ := Finset.exists_min_image (S.filter fun v => w < v) hammingWeight hgt
      have hw'S : w' ∈ S := (Finset.mem_filter.mp hw'_mem).1
      have hww' : w < w' := (Finset.mem_filter.mp hw'_mem).2
      have hfilt_eq : S.filter (fun v => w < v) = S.filter (fun v => w' ≤ v) := by
        ext v; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hvS, hwv⟩
          refine ⟨hvS, ?_⟩
          rcases hS_total w' hw'S v hvS with hle | hge
          · exact hle
          · have hle_w := hw'_min v (Finset.mem_filter.mpr ⟨hvS, hwv⟩)
            have heq : v = w' := by
              by_contra hne
              have hlt : hammingWeight v < hammingWeight w' := by
                obtain ⟨i, hi⟩ : ∃ i, v i < w' i := by
                  by_contra hall; push Not at hall; exact hne (le_antisymm hge hall)
                apply Finset.sum_lt_sum
                · intro j _; exact_mod_cast (hge j)
                · exact ⟨i, Finset.mem_univ i, by exact_mod_cast hi⟩
              linarith
            rw [heq]
        · rintro ⟨hvS, hw'v⟩; exact ⟨hvS, lt_of_lt_of_le hww' hw'v⟩
      have hlo_eq : loS w = hiS w' := by dsimp only [loS, hiS]; rw [hfilt_eq]
      rw [hlo_eq]
      by_contra hle; push Not at hle
      have hw'_ab : w' ∈ above := Finset.mem_filter.mpr ⟨hw'S, hle⟩
      have hmax_le := hw_max w' hw'_ab
      have hlt_w : hammingWeight w < hammingWeight w' := by
        obtain ⟨i, hi⟩ : ∃ i, w i < w' i := by
          by_contra hall; push Not at hall
          exact (ne_of_lt hww') (le_antisymm (le_of_lt hww') hall)
        apply Finset.sum_lt_sum
        · intro j _; exact_mod_cast (le_of_lt hww' j)
        · exact ⟨i, Finset.mem_univ i, by exact_mod_cast hi⟩
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hgt
      have hlo0 : loS w = 0 := by dsimp only [loS]; rw [hgt, Finset.sum_empty]
      linarith
  -- Overlap length of (loS w, hiS w] with (j/4, (j+1)/4] for j ∈ {0, 1, 2, 3}
  let ov : Corner n → Fin 4 → ℝ := fun w j =>
    max 0 (min (hiS w) (((j.val : ℝ) + 1) / 4) - max (loS w) ((j.val : ℝ) / 4))
  -- Check: for every w ∈ S, ∑ j : Fin 4, ov w j = a w
  have hov_sum_j : ∀ w ∈ S, (∑ j : Fin 4, ov w j) = a w := by
    intro w hw
    have hlo0 : 0 ≤ loS w := Finset.sum_nonneg fun v _ => haFeas.1 v
    have hhi1 : hiS w ≤ 1 := by
      dsimp only [hiS]; rw [← haFeas.2.2.1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => haFeas.1 v)
    have hlo_le_hi : loS w ≤ hiS w := by linarith [hhi_sub_lo w hw, (Finset.mem_filter.mp hw).2]
    have h4 : ∀ A B : ℝ, 0 ≤ A → A ≤ B → B ≤ 1 →
        max 0 (min B (1 / 4) - max A 0) +
        max 0 (min B (2 / 4) - max A (1 / 4)) +
        max 0 (min B (3 / 4) - max A (2 / 4)) +
        max 0 (min B (4 / 4) - max A (3 / 4)) = B - A := by
      intro A B hA hAB hB
      -- Elementary telescope: max 0 (min B q - max A p) = clamp(B,p,q) - clamp(A,p,q)!
      have hseg : ∀ p q : ℝ, p ≤ q →
          max 0 (min B q - max A p) = min (max B p) q - min (max A p) q := by
        intro p q hpq
        by_cases h1 : B ≤ p
        · have hA1 : A ≤ p := le_trans hAB h1
          rw [min_eq_left (le_trans h1 hpq), max_eq_right h1, max_eq_right hA1,
              min_eq_left hpq, sub_self, max_eq_left (by linarith)]
        · push Not at h1
          rw [max_eq_left (le_of_lt h1)]
          by_cases h2 : q ≤ A
          · have hB2 : q ≤ B := le_trans h2 hAB
            rw [min_eq_right hB2, max_eq_left (le_trans hpq h2),
                min_eq_right h2, sub_self, max_eq_left (by linarith)]
          · push Not at h2
            rw [min_eq_left (max_le (le_of_lt h2) hpq)]
            have hle : max A p ≤ min B q := max_le (le_min hAB (le_of_lt h2)) (le_min (le_of_lt h1) hpq)
            rw [max_eq_right (sub_nonneg.mpr hle)]
      rw [hseg 0 (1/4) (by norm_num), hseg (1/4) (2/4) (by norm_num),
          hseg (2/4) (3/4) (by norm_num), hseg (3/4) (4/4) (by norm_num)]
      have ht : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
          (min (max x 0) (1 / 4) - 0) +
          (min (max x (1 / 4)) (2 / 4) - 1 / 4) +
          (min (max x (2 / 4)) (3 / 4) - 2 / 4) +
          (min (max x (3 / 4)) (4 / 4) - 3 / 4) = x := by
        intro x hx0 hx1
        have hstep : ∀ a b : ℝ, a ≤ b →
            min (max x a) b - a = if x ≤ a then 0 else if x ≤ b then x - a else b - a := by
          intro a b hab
          split_ifs with hxa hxb
          · rw [max_eq_right hxa, min_eq_left hab, sub_self]
          · rw [max_eq_left (le_of_not_ge hxa), min_eq_left hxb]
          · rw [max_eq_left (le_of_not_ge hxa), min_eq_right (le_of_not_ge hxb)]
        rw [hstep 0 (1/4) (by norm_num), hstep (1/4) (2/4) (by norm_num),
            hstep (2/4) (3/4) (by norm_num), hstep (3/4) (4/4) (by norm_num)]
        split_ifs <;> linarith
      have h1 := ht B (le_trans hA hAB) hB
      have h2 := ht A hA (le_trans hAB hB)
      linarith
    rw [Fin.sum_univ_four]
    dsimp only [ov]
    norm_num
    linarith [h4 (loS w) (hiS w) hlo0 hlo_le_hi hhi1, hhi_sub_lo w hw]
  -- Check: for every j : Fin 4, ∑ w ∈ S, ov w j = 1/4!
  have hov_sum_w : ∀ j : Fin 4, (∑ w ∈ S, ov w j) = 1 / 4 := by
    intro j
    -- Induction on S (finite chain of consecutive intervals covering (0, 1])!
    have hdisj : ∀ u ∈ S, ∀ v ∈ S, u < v → hiS v ≤ loS u := by
      intro u hu v hv huv
      dsimp only [hiS, loS]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => haFeas.1 w)
      intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, lt_of_lt_of_le huv hw.2⟩
    -- Prove by induction on any sub-chain T ⊆ S that sum of max 0 (min (hiS w) b - max (loS w) a)
    -- equals the total length! Better yet: prove directly by induction on k = S.card!
    -- Even cleaner: evaluate for ANY p ≤ q in [0, 1] by sorting S!
    -- Actually, we can telescope on ANY Finset T ⊆ S that is contiguous, by induction on T.card!
    have htelescope : ∀ T : Finset (Corner n), T ⊆ S →
        (∀ x ∈ S, ∀ u ∈ T, ∀ v ∈ T, u ≤ x → x ≤ v → x ∈ T) →
        ∀ p q : ℝ, p ≤ q →
        (T.Nonempty →
          ∃ u0 ∈ T, ∃ u1 ∈ T, (∀ w ∈ T, u0 ≤ w ∧ w ≤ u1) ∧
          (∑ w ∈ T, max 0 (min (hiS w) q - max (loS w) p)) =
            max 0 (min (hiS u0) q - max (loS u1) p)) := by
      intro T
      induction hcard : T.card using Nat.strong_induction_on generalizing T with
      | h k ih =>
        intro hTS hconv p q hpq hTne
        obtain ⟨u0, hu0, hu0_min⟩ := Finset.exists_min_image T hammingWeight hTne
        obtain ⟨u1, hu1, hu1_max⟩ := Finset.exists_max_image T hammingWeight hTne
        have hbounds : ∀ w ∈ T, u0 ≤ w ∧ w ≤ u1 := by
          intro w hw
          constructor
          · rcases hS_total u0 (hTS hu0) w (hTS hw) with hle | hge
            · exact hle
            · have := hu0_min w hw
              have heq : w = u0 := by
                by_contra hne
                have hlt : hammingWeight w < hammingWeight u0 := by
                  obtain ⟨i, hi⟩ : ∃ i, w i < u0 i := by
                    by_contra hall; push Not at hall; exact hne (le_antisymm hge hall)
                  apply Finset.sum_lt_sum
                  · intro r _; exact_mod_cast (hge r)
                  · exact ⟨i, Finset.mem_univ i, by exact_mod_cast hi⟩
                linarith
              rw [heq]
          · rcases hS_total w (hTS hw) u1 (hTS hu1) with hle | hge
            · exact hle
            · have := hu1_max w hw
              have heq : w = u1 := by
                by_contra hne
                have hlt : hammingWeight u1 < hammingWeight w := by
                  obtain ⟨i, hi⟩ : ∃ i, u1 i < w i := by
                    by_contra hall; push Not at hall; exact hne (le_antisymm hall hge)
                  apply Finset.sum_lt_sum
                  · intro r _; exact_mod_cast (hge r)
                  · exact ⟨i, Finset.mem_univ i, by exact_mod_cast hi⟩
                linarith
              rw [heq]
        refine ⟨u0, hu0, u1, hu1, hbounds, ?_⟩
        by_cases h1 : T.card = 1
        · obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp h1
          have hwu0 : u0 = w := Finset.mem_singleton.mp hu0
          have hwu1 : u1 = w := Finset.mem_singleton.mp hu1
          rw [hwu0, hwu1, Finset.sum_singleton]
        · let T' : Finset (Corner n) := T.erase u0
          have hT'ne : T'.Nonempty := Finset.card_pos.mp (by
            have hpos := Finset.card_pos.mpr hTne
            rw [Finset.card_erase_of_mem hu0]; omega)
          have hT'conv : ∀ x ∈ S, ∀ u ∈ T', ∀ v ∈ T', u ≤ x → x ≤ v → x ∈ T' := by
            intro x hx u hu v hv hux hxv
            have hxT := hconv x hx u (Finset.mem_of_mem_erase hu) v (Finset.mem_of_mem_erase hv) hux hxv
            refine Finset.mem_erase.mpr ⟨?_, hxT⟩
            intro hxu0
            rw [hxu0] at hux
            have hu_eq : u = u0 := le_antisymm hux (hbounds u (Finset.mem_of_mem_erase hu)).1
            exact (Finset.ne_of_mem_erase hu) hu_eq
          obtain ⟨v0, hv0, v1, hv1, hvBounds, hsumT'⟩ :=
            ih T'.card (by rw [← hcard, Finset.card_erase_of_mem hu0]; exact Nat.sub_lt (Finset.card_pos.mpr hTne) Nat.zero_lt_one)
              T' rfl ((Finset.erase_subset _ _).trans hTS) hT'conv p q hpq hT'ne
          have hv1_eq : v1 = u1 := by
            have hu1_in : u1 ∈ T' := Finset.mem_erase.mpr ⟨fun heq => by
              have hcard1 : T = {u0} := by
                ext w; simp only [Finset.mem_singleton]
                constructor
                · intro hw; exact le_antisymm (heq ▸ (hbounds w hw).2) (hbounds w hw).1
                · rintro hwu; rw [hwu]; exact hu0
              rw [hcard1, Finset.card_singleton] at h1; exact h1 rfl, hu1⟩
            exact le_antisymm (hbounds v1 (Finset.mem_of_mem_erase hv1)).2 (hvBounds u1 hu1_in).2
          have hu0_lt_v0 : u0 < v0 :=
            lt_of_le_of_ne (hbounds v0 (Finset.mem_of_mem_erase hv0)).1 (Ne.symm (Finset.ne_of_mem_erase hv0))
          have hlo_eq_hi : loS u0 = hiS v0 := by
            dsimp only [loS, hiS]
            congr 1; ext x; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hxS, hu0x⟩
              refine ⟨hxS, ?_⟩
              rcases hS_total v0 (hTS (Finset.mem_of_mem_erase hv0)) x hxS with hle | hge
              · exact hle
              · have hxT := hconv x hxS u0 hu0 v0 (Finset.mem_of_mem_erase hv0) (le_of_lt hu0x) hge
                have hxT' : x ∈ T' := Finset.mem_erase.mpr ⟨ne_of_gt hu0x, hxT⟩
                exact (hvBounds x hxT').1
            · rintro ⟨hxS, hv0x⟩; exact ⟨hxS, lt_of_lt_of_le hu0_lt_v0 hv0x⟩
          have hsplit : ∑ w ∈ T, max 0 (min (hiS w) q - max (loS w) p) =
              max 0 (min (hiS u0) q - max (loS u0) p) +
              ∑ w ∈ T', max 0 (min (hiS w) q - max (loS w) p) := by
            rw [← Finset.add_sum_erase _ _ hu0]
          rw [hsplit, hsumT', hv1_eq, ← hlo_eq_hi]
          have h1' : loS u1 ≤ loS u0 := by
            dsimp only [loS]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun w _ _ => haFeas.1 w)
            intro w hw; simp only [Finset.mem_filter] at hw ⊢
            exact ⟨hw.1, lt_of_le_of_lt (hbounds u1 hu1).1 hw.2⟩
          have h2' : loS u0 ≤ hiS u0 := by linarith [hhi_sub_lo u0 (hTS hu0), (Finset.mem_filter.mp (hTS hu0)).2]
          have hseg : ∀ A B : ℝ, A ≤ B →
              max 0 (min B q - max A p) = min (max B p) q - min (max A p) q := by
            intro A B hAB
            by_cases h1 : B ≤ p
            · have hA1 : A ≤ p := le_trans hAB h1
              rw [min_eq_left (le_trans h1 hpq), max_eq_right h1, max_eq_right hA1,
                  min_eq_left hpq, sub_self, max_eq_left (by linarith)]
            · push Not at h1
              rw [max_eq_left (le_of_lt h1)]
              by_cases h2 : q ≤ A
              · have hB2 : q ≤ B := le_trans h2 hAB
                rw [min_eq_right hB2, max_eq_left (le_trans hpq h2),
                    min_eq_right h2, sub_self, max_eq_left (by linarith)]
              · push Not at h2
                rw [min_eq_left (max_le (le_of_lt h2) hpq)]
                have hle : max A p ≤ min B q :=
                  max_le (le_min hAB (le_of_lt h2)) (le_min (le_of_lt h1) hpq)
                rw [max_eq_right (sub_nonneg.mpr hle)]
          rw [hseg (loS u0) (hiS u0) h2', hseg (loS u1) (loS u0) h1',
              hseg (loS u1) (hiS u0) (le_trans h1' h2')]
          ring
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have h0 : (∑ c : Corner n, a c) = 0 := Finset.sum_eq_zero fun c _ => by
        have : c ∉ S := by rw [hempty]; simp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
        exact le_antisymm this (haFeas.1 c)
      linarith [haFeas.2.2.1]
    obtain ⟨u0, hu0, u1, hu1, hbounds, hsum⟩ :=
      htelescope S (Finset.Subset.refl S) (fun x hx _ _ _ _ _ _ => hx)
        ((j.val : ℝ) / 4) (((j.val : ℝ) + 1) / 4) (by linarith) hSne
    have hhi_u0 : hiS u0 = 1 := by
      dsimp only [hiS]
      have hfilt : S.filter (fun v => u0 ≤ v) = S :=
        Finset.filter_true_of_mem fun v hv => (hbounds v hv).1
      rw [hfilt, ← haFeas.2.2.1]
      refine Finset.sum_subset (Finset.subset_univ S) fun v _ hv => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
      exact le_antisymm hv (haFeas.1 v)
    have hlo_u1 : loS u1 = 0 := by
      dsimp only [loS]
      have hfilt : S.filter (fun v => u1 < v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv hlt; exact not_le_of_gt hlt (hbounds v hv).2
      rw [hfilt, Finset.sum_empty]
    dsimp only [ov]
    rw [hsum, hhi_u0, hlo_u1]
    have hj0 : (0 : ℝ) ≤ (j.val : ℝ) / 4 := by positivity
    have hj1 : ((j.val : ℝ) + 1) / 4 ≤ 1 := by
      have : (j.val : ℝ) ≤ 3 := by exact_mod_cast (by omega : j.val ≤ 3)
      linarith
    rw [min_eq_right hj1, max_eq_right hj0, max_eq_right (by linarith)]
    ring
  -- Map j : Fin 4 to c_j: j=3 → c0, j=2 → c1, j=1 → c2, j=0 → c3!
  let cj : Fin 4 → Corner n := fun j =>
    match j with
    | ⟨0, _⟩ => c3
    | ⟨1, _⟩ => c2
    | ⟨2, _⟩ => c1
    | ⟨3, _⟩ => c0
  have hov_match : ∀ w ∈ S, ∀ j : Fin 4, 0 < ov w j → w = cj j := by
    intro w hw j hpos
    dsimp only [ov] at hpos
    have hlt : max (loS w) ((j.val : ℝ) / 4) < min (hiS w) (((j.val : ℝ) + 1) / 4) := by
      by_contra hle; push Not at hle
      have : max 0 (min (hiS w) (((j.val : ℝ) + 1) / 4) - max (loS w) ((j.val : ℝ) / 4)) = 0 :=
        max_eq_left (by linarith)
      linarith
    let t : ℝ := (max (loS w) ((j.val : ℝ) / 4) + min (hiS w) (((j.val : ℝ) + 1) / 4)) / 2
    have ht_lo : loS w < t := by dsimp only [t]; linarith [le_max_left (loS w) ((j.val : ℝ) / 4)]
    have ht_hi : t ≤ hiS w := by dsimp only [t]; linarith [min_le_left (hiS w) (((j.val : ℝ) + 1) / 4)]
    have ht_j0 : (j.val : ℝ) / 4 < t := by dsimp only [t]; linarith [le_max_right (loS w) ((j.val : ℝ) / 4)]
    have ht_j1 : t < ((j.val : ℝ) + 1) / 4 := by dsimp only [t]; linarith [min_le_right (hiS w) (((j.val : ℝ) + 1) / 4)]
    rw [← hlevel_eq w hw t ht_lo ht_hi]
    funext i; apply Fin.ext
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hPQM i with ⟨-, -, hMi⟩ | ⟨-, -, hMi⟩ | ⟨-, -, hMi⟩ | ⟨-, -, hMi⟩ | ⟨-, -, hMi⟩ <;>
      rcases hj with rfl | rfl | rfl | rfl <;>
      (dsimp only [cj, c0, c1, c2, c3, level]; rw [hMi]; norm_num at ht_j0 ht_j1 ⊢; linarith)
  -- Therefore every cj j ∈ S (so g (cj j) ≠ ⊤)!
  have hcj_in_S : ∀ j : Fin 4, cj j ∈ S := by
    intro j
    obtain ⟨w, hwS, hwpos⟩ : ∃ w ∈ S, 0 < ov w j := by
      by_contra hall; push Not at hall
      have h0 : (∑ w ∈ S, ov w j) = 0 :=
        Finset.sum_eq_zero fun w hw => le_antisymm (hall w hw) (le_max_left _ _)
      linarith [hov_sum_w j]
    rwa [← hov_match w hwS j hwpos]
  have hcj_nt : ∀ j : Fin 4, g (cj j) ≠ ⊤ := fun j htop => by
    have hpos : 0 < a (cj j) := (Finset.mem_filter.mp (hcj_in_S j)).2
    linarith [haFeas.2.1 (cj j) htop]
  -- Exact identity: rM = (1/4) ∑ j, valOf g (cj j)!
  have hrM_eq : rM = (valOf g c0 + valOf g c1 + valOf g c2 + valOf g c3) / 4 := by
    rw [← haVal]
    unfold cubeLinObj
    have hsumS : (∑ c : Corner n, a c * valOf g c) = ∑ w ∈ S, a w * valOf g w := by
      refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm
      intro c _ hc
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hc
      have h0 : a c = 0 := le_antisymm hc (haFeas.1 c)
      simp [h0]
    rw [hsumS]
    calc ∑ w ∈ S, a w * valOf g w
        = ∑ w ∈ S, (∑ j : Fin 4, ov w j) * valOf g w :=
            Finset.sum_congr rfl fun w hw => by rw [hov_sum_j w hw]
      _ = ∑ j : Fin 4, ∑ w ∈ S, ov w j * valOf g w := by
            simp only [Finset.sum_mul]; rw [Finset.sum_comm]
      _ = ∑ j : Fin 4, ∑ w ∈ S, ov w j * valOf g (cj j) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w hw => ?_
            by_cases hpos : 0 < ov w j
            · rw [hov_match w hw j hpos]
            · have h0 : ov w j = 0 := le_antisymm (not_lt.mp hpos) (le_max_left _ _)
              simp [h0]
      _ = ∑ j : Fin 4, (1 / 4) * valOf g (cj j) := by
            refine Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hov_sum_w j]
      _ = (valOf g c0 + valOf g c1 + valOf g c2 + valOf g c3) / 4 := by
            rw [Fin.sum_univ_four]; dsimp only [cj]; simp; ring
  -- Now P = (c0 + c3)/2 and Q = (c1 + c2)/2!
  have hP_le : cubeExt g P ≤ (((valOf g c0 + valOf g c3) / 2 : ℝ) : WithTop ℝ) := by
    let aP : Corner n → ℝ := fun c =>
      (if c = c0 then (1 : ℝ) / 2 else 0) + (if c = c3 then (1 : ℝ) / 2 else 0)
    have haP : aP ∈ CubeFeasible g P := by
      refine ⟨fun c => by dsimp only [aP]; split_ifs <;> norm_num, fun c htop => ?_, ?_, ?_⟩
      · have h0 : c ≠ c0 := fun h => hcj_nt 3 (by change g c0 = ⊤; rwa [← h])
        have h3 : c ≠ c3 := fun h => hcj_nt 0 (by change g c3 = ⊤; rwa [← h])
        simp [aP, h0, h3]
      · simp only [aP, Finset.sum_add_distrib]; simp; norm_num
      · funext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aP, add_mul,
          Finset.sum_add_distrib, cornerReal]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rcases hPQM i with ⟨hP, -, hM⟩ | ⟨hP, -, hM⟩ | ⟨hP, -, hM⟩ | ⟨hP, -, hM⟩ | ⟨hP, -, hM⟩ <;>
          (dsimp only [c0, c3, level]; rw [hP, hM]; norm_num)
    have hval : cubeLinObj g aP = (valOf g c0 + valOf g c3) / 2 := by
      unfold cubeLinObj; simp only [aP, add_mul, Finset.sum_add_distrib]
      simp; ring
    exact hval ▸ cubeExt_le_of_mem haP
  have hQ_le : cubeExt g Q ≤ (((valOf g c1 + valOf g c2) / 2 : ℝ) : WithTop ℝ) := by
    let aQ : Corner n → ℝ := fun c =>
      (if c = c1 then (1 : ℝ) / 2 else 0) + (if c = c2 then (1 : ℝ) / 2 else 0)
    have haQ : aQ ∈ CubeFeasible g Q := by
      refine ⟨fun c => by dsimp only [aQ]; split_ifs <;> norm_num, fun c htop => ?_, ?_, ?_⟩
      · have h1 : c ≠ c1 := fun h => hcj_nt 2 (by change g c1 = ⊤; rwa [← h])
        have h2 : c ≠ c2 := fun h => hcj_nt 1 (by change g c2 = ⊤; rwa [← h])
        simp [aQ, h1, h2]
      · simp only [aQ, Finset.sum_add_distrib]; simp; norm_num
      · funext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aQ, add_mul,
          Finset.sum_add_distrib, cornerReal]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rcases hPQM i with ⟨-, hQ, hM⟩ | ⟨-, hQ, hM⟩ | ⟨-, hQ, hM⟩ | ⟨-, hQ, hM⟩ | ⟨-, hQ, hM⟩ <;>
          (dsimp only [c1, c2, level]; rw [hQ, hM]; norm_num)
    have hval : cubeLinObj g aQ = (valOf g c1 + valOf g c2) / 2 := by
      unfold cubeLinObj; simp only [aQ, add_mul, Finset.sum_add_distrib]
      simp; ring
    exact hval ▸ cubeExt_le_of_mem haQ
  calc cubeExt g P + cubeExt g Q
      ≤ (((valOf g c0 + valOf g c3) / 2 : ℝ) : WithTop ℝ) +
        (((valOf g c1 + valOf g c2) / 2 : ℝ) : WithTop ℝ) := add_le_add hP_le hQ_le
    _ = ((rM + rM : ℝ) : WithTop ℝ) := by norm_cast; rw [hrM_eq]; ring
    _ = cubeExt g M + cubeExt g M := by rw [← hrM]; norm_cast

private def flipReal {n : ℕ} (T : Finset (Fin n)) (x : RealPoint n) : RealPoint n :=
  fun i => if i ∈ T then 1 - x i else x i

private lemma cubeExt_flip {n : ℕ} (h : Corner n → WithTop ℝ) (T : Finset (Fin n))
    (x : RealPoint n) :
    cubeExt (fun c => h (flipCorner T c)) (flipReal T x) = cubeExt h x := by
  classical
  let e : Equiv.Perm (Corner n) := Function.Involutive.toPerm (flipCorner T) (flipCorner_invol T)
  have he : ∀ c : Corner n, e c = flipCorner T c := fun _ => rfl
  have hbij : CubeFeasible (fun c => h (flipCorner T c)) (flipReal T x) =
      (fun a : Corner n → ℝ => fun c => a (flipCorner T c)) '' CubeFeasible h x := by
    ext a
    constructor
    · intro ha
      refine ⟨fun c => a (flipCorner T c), ⟨?_, ?_, ?_, ?_⟩, by funext c; simp [flipCorner_invol]⟩
      · intro c; exact ha.1 _
      · intro c htop; exact ha.2.1 (flipCorner T c) (by dsimp only; rw [flipCorner_invol]; exact htop)
      · rw [← ha.2.2.1]
        exact Equiv.sum_comp e a
      · funext i
        have h1 := congrFun ha.2.2.2 i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cornerReal, flipReal] at h1 ⊢
        have hcomp : (∑ c : Corner n, a (flipCorner T c) * ((c i).val : ℝ)) =
            ∑ c : Corner n, a c * (((flipCorner T c) i).val : ℝ) := by
          have := Equiv.sum_comp e (fun c => a c * (((flipCorner T c) i).val : ℝ))
          simpa only [he, flipCorner_invol] using this
        rw [hcomp]
        by_cases hi : i ∈ T
        · rw [if_pos hi] at h1
          have hsub : ∀ c : Corner n, a c * (((flipCorner T c) i).val : ℝ) =
              a c - a c * ((c i).val : ℝ) := by
            intro c; dsimp only [flipCorner, flipBit]; rw [if_pos hi]
            rcases fin2_cases (c i) with hci | hci <;> simp [hci]
          simp only [hsub, Finset.sum_sub_distrib, ha.2.2.1]
          linarith
        · rw [if_neg hi] at h1
          simpa [flipCorner, hi] using h1
    · rintro ⟨b, hb, rfl⟩
      refine ⟨fun c => hb.1 _, fun c htop => hb.2.1 _ htop, ?_, ?_⟩
      · rw [← hb.2.2.1]
        exact Equiv.sum_comp e b
      · funext i
        have h1 := congrFun hb.2.2.2 i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cornerReal, flipReal] at h1 ⊢
        have hcomp : (∑ c : Corner n, b (flipCorner T c) * ((c i).val : ℝ)) =
            ∑ c : Corner n, b c * (((flipCorner T c) i).val : ℝ) := by
          have := Equiv.sum_comp e (fun c => b c * (((flipCorner T c) i).val : ℝ))
          simpa only [he, flipCorner_invol] using this
        rw [hcomp]
        by_cases hi : i ∈ T
        · rw [if_pos hi]
          have hsub : ∀ c : Corner n, b c * (((flipCorner T c) i).val : ℝ) =
              b c - b c * ((c i).val : ℝ) := by
            intro c; dsimp only [flipCorner, flipBit]; rw [if_pos hi]
            rcases fin2_cases (c i) with hci | hci <;> simp [hci]
          simp only [hsub, Finset.sum_sub_distrib, hb.2.2.1]
          linarith
        · rw [if_neg hi]
          simpa [flipCorner, hi] using h1
  have himg : cubeLinObj (fun c => h (flipCorner T c)) ''
      CubeFeasible (fun c => h (flipCorner T c)) (flipReal T x) =
      cubeLinObj h '' CubeFeasible h x := by
    rw [hbij, Set.image_image]
    ext r; simp only [Set.mem_image]
    constructor <;> rintro ⟨a, ha, rfl⟩ <;> refine ⟨a, ha, ?_⟩
    · unfold cubeLinObj
      exact (Equiv.sum_comp e (fun c => a c * valOf h c)).symm
    · unfold cubeLinObj
      exact Equiv.sum_comp e (fun c => a c * valOf h c)
  unfold cubeExt
  rw [himg, hbij]
  by_cases hne : (CubeFeasible h x).Nonempty
  · rw [if_pos (hne.image _), if_pos hne]
  · have hne' : ¬ ((fun a : Corner n → ℝ => fun c => a (flipCorner T c)) '' CubeFeasible h x).Nonempty :=
      fun h => hne h.of_image
    rw [if_neg hne', if_neg hne]

private lemma integrallyConvex_and_allD_implies_localUJ {n : ℕ}
    {f : LatticePoint n → WithTop ℝ}
    (hIC : IntegrallyConvex f) (hallD : ∀ z : LatticePoint n, DConvexAt f z) :
    UJConvex (fun x : LatticePoint n => localExtension f (fun i => (x i : ℝ) / 2)) := by
  intro u v
  dsimp only
  by_cases hu : localExtension f (fun i => (u i : ℝ) / 2) = ⊤
  · rw [hu, WithTop.top_add]; exact le_top
  by_cases hv : localExtension f (fun i => (v i : ℝ) / 2) = ⊤
  · rw [hv, WithTop.add_top]; exact le_top
  rcases WithTop.ne_top_iff_exists.mp hu with ⟨ru, hru⟩
  rcases WithTop.ne_top_iff_exists.mp hv with ⟨rv, hrv⟩
  -- Midpoint m = (u/2 + v/2)/2 = (u + v)/4
  let m : RealPoint n := fun i => ((u i + v i : ℤ) : ℝ) / 4
  have hm_convex : localExtension f m + localExtension f m ≤
      localExtension f (fun i => (u i : ℝ) / 2) + localExtension f (fun i => (v i : ℝ) / 2) := by
    have hmem := hIC (x := (fun i => (u i : ℝ) / 2, ru)) (by simp [← hru])
      (y := (fun i => (v i : ℝ) / 2, rv)) (by simp [← hrv])
      (a := (1 : ℝ) / 2) (b := (1 : ℝ) / 2) (by norm_num) (by norm_num) (by norm_num)
    have hm_eq : (1 / 2 : ℝ) • (fun i : Fin n => (u i : ℝ) / 2) +
        (1 / 2 : ℝ) • (fun i : Fin n => (v i : ℝ) / 2) = m := by
      funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m]; push_cast; ring
    have hle : localExtension f m ≤ (((1 / 2 : ℝ) * ru + (1 / 2 : ℝ) * rv : ℝ) : WithTop ℝ) := by
      rw [← hm_eq]
      exact hmem
    calc localExtension f m + localExtension f m
        ≤ (((1 / 2 : ℝ) * ru + (1 / 2 : ℝ) * rv : ℝ) : WithTop ℝ) +
          (((1 / 2 : ℝ) * ru + (1 / 2 : ℝ) * rv : ℝ) : WithTop ℝ) := add_le_add hle hle
      _ = ((ru + rv : ℝ) : WithTop ℝ) := by norm_cast; ring_nf
      _ = localExtension f (fun i => (u i : ℝ) / 2) + localExtension f (fun i => (v i : ℝ) / 2) := by
            rw [← hru, ← hrv]; norm_cast
  -- Shift by z i = (u i + v i) / 4 into [0, 1]^n
  let z : LatticePoint n := fun i => (u i + v i) / 4
  let p0 : RealPoint n := fun i => (roundedMidpoint true (u i + v i) : ℝ) / 2 - (z i : ℝ)
  let q0 : RealPoint n := fun i => (roundedMidpoint false (u i + v i) : ℝ) / 2 - (z i : ℝ)
  let m0 : RealPoint n := fun i => m i - (z i : ℝ)
  have hp0_b : ∀ i, 0 ≤ p0 i ∧ p0 i ≤ 1 := by
    intro i
    have hq := quarter_cube_relations (u i + v i)
    have h1 : (2 * z i : ℝ) ≤ (roundedMidpoint true (u i + v i) : ℝ) := by exact_mod_cast hq.1
    have h2 : (roundedMidpoint true (u i + v i) : ℝ) ≤ (2 * z i + 2 : ℝ) := by exact_mod_cast hq.2.1
    dsimp only [p0]; constructor <;> linarith
  have hq0_b : ∀ i, 0 ≤ q0 i ∧ q0 i ≤ 1 := by
    intro i
    have hq := quarter_cube_relations (u i + v i)
    have h1 : (2 * z i : ℝ) ≤ (roundedMidpoint false (u i + v i) : ℝ) := by exact_mod_cast hq.2.2.1
    have h2 : (roundedMidpoint false (u i + v i) : ℝ) ≤ (2 * z i + 2 : ℝ) := by exact_mod_cast hq.2.2.2.1
    dsimp only [q0]; constructor <;> linarith
  have hm0_b : ∀ i, 0 ≤ m0 i ∧ m0 i ≤ 1 := by
    intro i
    have hdiv : 4 * z i ≤ u i + v i ∧ u i + v i ≤ 4 * z i + 3 := by dsimp only [z]; omega
    have h1 : (4 * z i : ℝ) ≤ ((u i + v i : ℤ) : ℝ) := by exact_mod_cast hdiv.1
    have h2 : ((u i + v i : ℤ) : ℝ) ≤ (4 * z i + 3 : ℝ) := by exact_mod_cast hdiv.2
    dsimp only [m0, m]; constructor <;> linarith
  have hp_eq : (fun i => (roundedMidpoint true (u i + v i) : ℝ) / 2) = realPoint z + p0 := by
    funext i; simp [realPoint, p0]
  have hq_eq : (fun i => (roundedMidpoint false (u i + v i) : ℝ) / 2) = realPoint z + q0 := by
    funext i; simp [realPoint, q0]
  have hm_eq' : m = realPoint z + m0 := by funext i; simp [realPoint, m0]
  -- Obtain reflection T from DConvexAt f z
  obtain ⟨T, hT⟩ := hallD z
  let g : Corner n → WithTop ℝ := fun c => atCorner f z (flipCorner T c)
  have hg_sub : ∀ x y : Corner n,
      g (fun i => min (x i) (y i)) + g (fun i => max (x i) (y i)) ≤ g x + g y := by
    intro x y
    have hstep := hT (flipCorner T x) (flipCorner T y)
    have hmin_id : flipCorner T (fun i => min (x i) (y i)) =
        fun i => if i ∈ T then max (flipCorner T x i) (flipCorner T y i)
                 else min (flipCorner T x i) (flipCorner T y i) := by
      funext i; apply Fin.ext; dsimp only [flipCorner, flipBit]
      split_ifs <;> (rcases fin2_cases (x i) with hxi | hxi <;>
        rcases fin2_cases (y i) with hyi | hyi <;> simp [hxi, hyi])
    have hmax_id : flipCorner T (fun i => max (x i) (y i)) =
        fun i => if i ∈ T then min (flipCorner T x i) (flipCorner T y i)
                 else max (flipCorner T x i) (flipCorner T y i) := by
      funext i; apply Fin.ext; dsimp only [flipCorner, flipBit]
      split_ifs <;> (rcases fin2_cases (x i) with hxi | hxi <;>
        rcases fin2_cases (y i) with hyi | hyi <;> simp [hxi, hyi])
    simpa only [g, hmin_id, hmax_id] using hstep
  have hPQM : ∀ i : Fin n,
      (flipReal T p0 i = 0 ∧ flipReal T q0 i = 0 ∧ flipReal T m0 i = 0) ∨
      (flipReal T p0 i = 1 / 2 ∧ flipReal T q0 i = 0 ∧ flipReal T m0 i = 1 / 4) ∨
      (flipReal T p0 i = 1 / 2 ∧ flipReal T q0 i = 1 / 2 ∧ flipReal T m0 i = 1 / 2) ∨
      (flipReal T p0 i = 1 / 2 ∧ flipReal T q0 i = 1 ∧ flipReal T m0 i = 3 / 4) ∨
      (flipReal T p0 i = 1 ∧ flipReal T q0 i = 1 ∧ flipReal T m0 i = 1) := by
    intro i
    have hq := quarter_cube_relations (u i + v i)
    have hrem : (u i + v i) % 4 = 0 ∨ (u i + v i) % 4 = 1 ∨
        (u i + v i) % 4 = 2 ∨ (u i + v i) % 4 = 3 := by omega
    have hdiv : u i + v i = 4 * z i + (u i + v i) % 4 := by dsimp only [z]; omega
    rcases hrem with h0 | h1 | h2 | h3
    · have hrel := hq.2.2.2.2.2.1 h0
      have hp0i : p0 i = 0 := by
        dsimp only [p0]; rw [hrel.1]; push_cast; ring
      have hq0i : q0 i = 0 := by
        dsimp only [q0]; rw [hrel.2]; push_cast; ring
      have hm0i : m0 i = 0 := by
        dsimp only [m0, m]; rw [hdiv, h0]; push_cast; ring
      by_cases hi : i ∈ T
      · right; right; right; right; simp [flipReal, hi, hp0i, hq0i, hm0i]
      · left; simp [flipReal, hi, hp0i, hq0i, hm0i]
    · have hrel := hq.2.2.2.2.2.2.1 h1
      have hp0i : p0 i = 1 / 2 := by
        dsimp only [p0]; rw [hrel.1]; push_cast; ring
      have hq0i : q0 i = 0 := by
        dsimp only [q0]; rw [hrel.2]; push_cast; ring
      have hm0i : m0 i = 1 / 4 := by
        dsimp only [m0, m]; rw [hdiv, h1]; push_cast; ring
      by_cases hi : i ∈ T
      · right; right; right; left; simp [flipReal, hi, hp0i, hq0i, hm0i]; norm_num
      · right; left; simp [flipReal, hi, hp0i, hq0i, hm0i]
    · have hrel := hq.2.2.2.2.2.2.2.1 h2
      have hp0i : p0 i = 1 / 2 := by
        dsimp only [p0]; rw [hrel.1]; push_cast; ring
      have hq0i : q0 i = 1 / 2 := by
        dsimp only [q0]; rw [hrel.2]; push_cast; ring
      have hm0i : m0 i = 1 / 2 := by
        dsimp only [m0, m]; rw [hdiv, h2]; push_cast; ring
      by_cases hi : i ∈ T
      · right; right; left; simp [flipReal, hi, hp0i, hq0i, hm0i]; norm_num
      · right; right; left; simp [flipReal, hi, hp0i, hq0i, hm0i]
    · have hrel := hq.2.2.2.2.2.2.2.2 h3
      have hp0i : p0 i = 1 / 2 := by
        dsimp only [p0]; rw [hrel.1]; push_cast; ring
      have hq0i : q0 i = 1 := by
        dsimp only [q0]; rw [hrel.2]; push_cast; ring
      have hm0i : m0 i = 3 / 4 := by
        dsimp only [m0, m]; rw [hdiv, h3]; push_cast; ring
      by_cases hi : i ∈ T
      · right; left; simp [flipReal, hi, hp0i, hq0i, hm0i]; norm_num
      · right; right; right; left; simp [flipReal, hi, hp0i, hq0i, hm0i]
  have hquarter := submodular_quarter_midpoint_ineq hg_sub hPQM
  rw [cubeExt_flip, cubeExt_flip, cubeExt_flip,
      cubeExt_eq_localExtension f z p0 hp0_b,
      cubeExt_eq_localExtension f z q0 hq0_b,
      cubeExt_eq_localExtension f z m0 hm0_b,
      ← hp_eq, ← hq_eq, ← hm_eq'] at hquarter
  exact hquarter.trans hm_convex

/-! ### Section 6: Final Assembly -/

theorem main_proof :
    ∀ (n : ℕ) (f : LatticePoint n → WithTop ℝ),
      let localUJ := UJConvex (fun x : LatticePoint n =>
        localExtension f (fun i => (x i : ℝ) / 2))
      let allD := ∀ z : LatticePoint n, DConvexAt f z
      (localUJ ↔ Extendable f ∧ allD) ∧
        (localUJ ↔ IntegrallyConvex f ∧ allD) := by
  intro n f
  dsimp only
  have h1 : UJConvex (fun x : LatticePoint n => localExtension f (fun i => (x i : ℝ) / 2)) →
      Extendable f ∧ ∀ z, DConvexAt f z :=
    fun h => ⟨localUJ_implies_extendable h, localUJ_implies_allD h⟩
  have h2 : Extendable f ∧ (∀ z, DConvexAt f z) →
      IntegrallyConvex f ∧ ∀ z, DConvexAt f z :=
    fun ⟨he, hd⟩ => ⟨extendable_implies_integrallyConvex he, hd⟩
  have h3 : IntegrallyConvex f ∧ (∀ z, DConvexAt f z) →
      UJConvex (fun x : LatticePoint n => localExtension f (fun i => (x i : ℝ) / 2)) :=
    fun ⟨hi, hd⟩ => integrallyConvex_and_allD_implies_localUJ hi hd
  exact ⟨⟨h1, fun h => h3 (h2 h)⟩, ⟨fun h => h2 (h1 h), h3⟩⟩

end OMA.P_arxiv_2610_38287

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_38287.main :=
  OMA.P_arxiv_2610_38287.main_proof

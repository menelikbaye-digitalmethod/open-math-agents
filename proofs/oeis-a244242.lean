import OMAStatements.S_oeis_a244242

namespace OMA.P_oeis_a244242
open OMA.S_oeis_a244242

/-- quintuples (p1, ..., p5), as nested dependent pairs -/
abbrev S := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

/-- the quintuples (p1, ..., p5) of the five smallest parts in increasing order; the largest part
is p6 = n - p1 - ... - p5. For increasing parts, "p_i ≠ i for all i" is the same as
"p_i ≥ i + 1 for all i". Each coordinate runs over exactly the values that can still be completed,
so the kernel enumerates no dead branches. -/
def T (n : ℕ) : Finset S :=
  (Finset.Icc 2 (n / 6)).sigma fun p1 =>
  (Finset.Icc (max p1 3) ((n - p1) / 5)).sigma fun p2 =>
  (Finset.Icc (max p2 4) ((n - p1 - p2) / 4)).sigma fun p3 =>
  (Finset.Icc (max p3 5) ((n - p1 - p2 - p3) / 3)).sigma fun p4 =>
  Finset.Icc (max p4 6) (min ((n - p1 - p2 - p3 - p4) / 2) (n - p1 - p2 - p3 - p4 - 7))

lemma mem_T {n : ℕ} {t : S} :
    t ∈ T n ↔ 2 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ 3 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ 4 ≤ t.2.2.1 ∧
      t.2.2.1 ≤ t.2.2.2.1 ∧ 5 ≤ t.2.2.2.1 ∧ t.2.2.2.1 ≤ t.2.2.2.2 ∧ 6 ≤ t.2.2.2.2 ∧
      t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + 2 * t.2.2.2.2 ≤ n ∧
      t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 + 7 ≤ n := by
  obtain ⟨x, y, z, w, v⟩ := t
  simp only [T, Finset.mem_sigma, Finset.mem_Icc, max_le_iff, le_min_iff]
  by_cases hn : x + y + z + w + v + 7 ≤ n
  · obtain ⟨r, rfl⟩ : ∃ r, n = x + y + z + w + v + r := ⟨n - (x + y + z + w + v), by omega⟩
    have e1 : x + y + z + w + v + r - x = y + z + w + v + r := by omega
    have e2 : y + z + w + v + r - y = z + w + v + r := by omega
    have e3 : z + w + v + r - z = w + v + r := by omega
    have e4 : w + v + r - w = v + r := by omega
    rw [e1, e2, e3, e4]
    first
      | (simp only [Nat.le_div_iff_mul_le (show 0 < 6 by norm_num),
          Nat.le_div_iff_mul_le (show 0 < 5 by norm_num),
          Nat.le_div_iff_mul_le (show 0 < 4 by norm_num),
          Nat.le_div_iff_mul_le (show 0 < 3 by norm_num),
          Nat.le_div_iff_mul_le (show 0 < 2 by norm_num)]
         constructor <;> intro h <;> omega)
      | (constructor <;> intro h <;> omega)
  · constructor
    · intro h
      obtain ⟨-, -, -, -, ⟨-, h6⟩, -, h7⟩ := h
      omega
    · intro h
      obtain ⟨-, -, -, -, -, -, -, -, -, -, h11⟩ := h
      exact absurd h11 hn

lemma sorted6 {n : ℕ} (p : n.Partition) (h : Multiset.card p.parts = 6) :
    ∃ x0 x1 x2 x3 x4 x5, p.parts.sort (· ≤ ·) = [x0, x1, x2, x3, x4, x5] ∧ 0 < x0 ∧ x0 ≤ x1 ∧
      x1 ≤ x2 ∧ x2 ≤ x3 ∧ x3 ≤ x4 ∧ x4 ≤ x5 ∧ x0 + x1 + x2 + x3 + x4 + x5 = n := by
  have hl : (p.parts.sort (· ≤ ·)).length = 6 := by rw [Multiset.length_sort]; exact h
  have hs := Multiset.pairwise_sort p.parts (· ≤ ·)
  have he := Multiset.sort_eq p.parts (· ≤ ·)
  have hsum := p.parts_sum
  have hpos : ∀ i ∈ p.parts, 0 < i := fun i hi => p.parts_pos hi
  rw [← he] at hsum hpos
  generalize p.parts.sort (· ≤ ·) = l at hl hs hsum hpos ⊢
  obtain _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, l⟩⟩⟩⟩⟩⟩⟩ := l <;>
    simp at hl
  simp at hs hsum
  have h0 := hpos x0 (by simp)
  exact ⟨x0, x1, x2, x3, x4, x5, rfl, h0, by omega, by omega, by omega, by omega, by omega,
    by omega⟩

lemma sort6 (x0 x1 x2 x3 x4 x5 : ℕ) (h1 : x0 ≤ x1) (h2 : x1 ≤ x2) (h3 : x2 ≤ x3)
    (h4 : x3 ≤ x4) (h5 : x4 ≤ x5) :
    (x0 ::ₘ x1 ::ₘ x2 ::ₘ x3 ::ₘ x4 ::ₘ {x5} : Multiset ℕ).sort (· ≤ ·) =
      [x0, x1, x2, x3, x4, x5] := by
  rw [Multiset.sort_cons, Multiset.sort_cons, Multiset.sort_cons, Multiset.sort_cons,
    Multiset.sort_cons, Multiset.sort_singleton] <;> simp <;> omega

lemma a_eq (n : ℕ) : a n = (T n).card := by
  have hF : (T n).card = Nat.card {t // t ∈ T n} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hF]
  unfold a
  apply Nat.card_congr
  exact
    { toFun := fun p => ⟨(⟨(p.1.parts.sort (· ≤ ·)).getD 0 0, (p.1.parts.sort (· ≤ ·)).getD 1 0,
          (p.1.parts.sort (· ≤ ·)).getD 2 0, (p.1.parts.sort (· ≤ ·)).getD 3 0,
          (p.1.parts.sort (· ≤ ·)).getD 4 0⟩ : S), by
        obtain ⟨x0, x1, x2, x3, x4, x5, hl, h0, h1, h2, h3, h4, h5, hs⟩ := sorted6 p.1 p.2.1
        have hc := p.2.2
        rw [hl] at hc
        rw [hl]
        have c0 := hc 0 (by simp)
        have c1 := hc 1 (by simp)
        have c2 := hc 2 (by simp)
        have c3 := hc 3 (by simp)
        have c4 := hc 4 (by simp)
        have c5 := hc 5 (by simp)
        simp at c0 c1 c2 c3 c4 c5
        show (⟨x0, x1, x2, x3, x4⟩ : S) ∈ T n
        simp only [mem_T]
        omega⟩
      invFun := fun t =>
        ⟨{ parts := t.1.1 ::ₘ t.1.2.1 ::ₘ t.1.2.2.1 ::ₘ t.1.2.2.2.1 ::ₘ t.1.2.2.2.2 ::ₘ
             {n - (t.1.1 + t.1.2.1 + t.1.2.2.1 + t.1.2.2.2.1 + t.1.2.2.2.2)}
           parts_pos := by
             intro i hi
             have hm := mem_T.1 t.2
             simp only [Multiset.mem_cons, Multiset.mem_singleton] at hi
             omega
           parts_sum := by
             have hm := mem_T.1 t.2
             simp only [Multiset.sum_cons, Multiset.sum_singleton]
             omega }, by
          have hm := mem_T.1 t.2
          refine ⟨by simp, ?_⟩
          dsimp only
          rw [sort6 _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
          intro i hi
          simp at hi
          interval_cases i <;> simp <;> omega⟩
      left_inv := fun p => by
        obtain ⟨x0, x1, x2, x3, x4, x5, hl, h0, h1, h2, h3, h4, h5, hs⟩ := sorted6 p.1 p.2.1
        apply Subtype.ext
        apply Nat.Partition.ext
        have he := Multiset.sort_eq p.1.parts (· ≤ ·)
        rw [hl] at he
        dsimp only
        rw [hl]
        rw [← he]
        show x0 ::ₘ x1 ::ₘ x2 ::ₘ x3 ::ₘ x4 ::ₘ {n - (x0 + x1 + x2 + x3 + x4)} =
          (↑[x0, x1, x2, x3, x4, x5] : Multiset ℕ)
        rw [show n - (x0 + x1 + x2 + x3 + x4) = x5 by omega]
        rfl
      right_inv := fun t => by
        have hm := mem_T.1 t.2
        apply Subtype.ext
        dsimp only
        rw [sort6 _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
        rfl }

/-- the quintuples with p5 = p6 -/
def U (n : ℕ) : Finset S :=
  (T n).filter (fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + 2 * t.2.2.2.2 = n)
/-- the quintuples with p4 = p5 = p6 -/
def V (n : ℕ) : Finset S := (U n).filter (fun t => t.2.2.2.1 = t.2.2.2.2)
/-- the quintuples with p3 = p4 = p5 = p6 -/
def W (n : ℕ) : Finset S := (V n).filter (fun t => t.2.2.1 = t.2.2.2.1)
/-- the quintuples with p2 = p3 = p4 = p5 = p6 -/
def Y (n : ℕ) : Finset S := (W n).filter (fun t => t.2.1 = t.2.2.1)
/-- the quintuples with p1 = p2 = p3 = p4 = p5 = p6 -/
def Z (n : ℕ) : Finset S := (Y n).filter (fun t => t.1 = t.2.1)

lemma split_card {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter (fun x => ¬ P x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : P x <;> simp [hp]

/-- lowering the largest part by one, when p5 < p6 -/
lemma s1 (k : ℕ) : (T (k + 38)).filter
    (fun t => ¬ (t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + 2 * t.2.2.2.2 = k + 38)) = T (k + 37) := by
  ext ⟨x, y, z, w, v⟩
  simp only [Finset.mem_filter, mem_T]
  constructor <;> intro h <;> omega

lemma e1 (k : ℕ) : (T (k + 38)).card = (U (k + 38)).card + (T (k + 37)).card := by
  rw [← s1 k, U, split_card]

/-- lowering the two largest parts by one, when p4 < p5 = p6 -/
lemma s2 (k : ℕ) : ((U (k + 39)).filter (fun t => ¬ t.2.2.2.1 = t.2.2.2.2)).card =
    (U (k + 37)).card := by
  apply Finset.card_nbij' (fun t : S => (⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2 - 1⟩ : S))
    (fun t : S => (⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2 + 1⟩ : S))
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h
    show (⟨x, y, z, w, v - 1 + 1⟩ : S) = ⟨x, y, z, w, v⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ v)]
  · rintro ⟨x, y, z, w, v⟩ _
    show (⟨x, y, z, w, v + 1 - 1⟩ : S) = ⟨x, y, z, w, v⟩
    rw [Nat.add_sub_cancel]

lemma e2 (k : ℕ) : (U (k + 39)).card = (V (k + 39)).card + (U (k + 37)).card := by
  rw [← s2 k, V, split_card]

/-- lowering the three largest parts by one, when p3 < p4 = p5 = p6 -/
lemma s3 (k : ℕ) : ((V (k + 40)).filter (fun t => ¬ t.2.2.1 = t.2.2.2.1)).card =
    (V (k + 37)).card := by
  apply Finset.card_nbij' (fun t : S => (⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1 - 1, t.2.2.2.2 - 1⟩ : S))
    (fun t : S => (⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1 + 1, t.2.2.2.2 + 1⟩ : S))
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h
    show (⟨x, y, z, w - 1 + 1, v - 1 + 1⟩ : S) = ⟨x, y, z, w, v⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ w), Nat.sub_add_cancel (by omega : 1 ≤ v)]
  · rintro ⟨x, y, z, w, v⟩ _
    show (⟨x, y, z, w + 1 - 1, v + 1 - 1⟩ : S) = ⟨x, y, z, w, v⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]

lemma e3 (k : ℕ) : (V (k + 40)).card = (W (k + 40)).card + (V (k + 37)).card := by
  rw [← s3 k, W, split_card]

/-- lowering the four largest parts by one, when p2 < p3 = ... = p6 -/
lemma s4 (k : ℕ) : ((W (k + 41)).filter (fun t => ¬ t.2.1 = t.2.2.1)).card =
    (W (k + 37)).card := by
  apply Finset.card_nbij' (fun t : S => (⟨t.1, t.2.1, t.2.2.1 - 1, t.2.2.2.1 - 1, t.2.2.2.2 - 1⟩ : S))
    (fun t : S => (⟨t.1, t.2.1, t.2.2.1 + 1, t.2.2.2.1 + 1, t.2.2.2.2 + 1⟩ : S))
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h
    show (⟨x, y, z - 1 + 1, w - 1 + 1, v - 1 + 1⟩ : S) = ⟨x, y, z, w, v⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ z), Nat.sub_add_cancel (by omega : 1 ≤ w),
      Nat.sub_add_cancel (by omega : 1 ≤ v)]
  · rintro ⟨x, y, z, w, v⟩ _
    show (⟨x, y, z + 1 - 1, w + 1 - 1, v + 1 - 1⟩ : S) = ⟨x, y, z, w, v⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel]

lemma e4 (k : ℕ) : (W (k + 41)).card = (Y (k + 41)).card + (W (k + 37)).card := by
  rw [← s4 k, Y, split_card]

/-- lowering the five largest parts by one, when p1 < p2 = ... = p6 -/
lemma s5 (k : ℕ) : ((Y (k + 42)).filter (fun t => ¬ t.1 = t.2.1)).card =
    (Y (k + 37)).card := by
  apply Finset.card_nbij' (fun t : S => (⟨t.1, t.2.1 - 1, t.2.2.1 - 1, t.2.2.2.1 - 1, t.2.2.2.2 - 1⟩ : S))
    (fun t : S => (⟨t.1, t.2.1 + 1, t.2.2.1 + 1, t.2.2.2.1 + 1, t.2.2.2.2 + 1⟩ : S))
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [Y, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [Y, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [Y, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h
    show (⟨x, y - 1 + 1, z - 1 + 1, w - 1 + 1, v - 1 + 1⟩ : S) = ⟨x, y, z, w, v⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ y), Nat.sub_add_cancel (by omega : 1 ≤ z),
      Nat.sub_add_cancel (by omega : 1 ≤ w), Nat.sub_add_cancel (by omega : 1 ≤ v)]
  · rintro ⟨x, y, z, w, v⟩ _
    show (⟨x, y + 1 - 1, z + 1 - 1, w + 1 - 1, v + 1 - 1⟩ : S) = ⟨x, y, z, w, v⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel]

lemma e5 (k : ℕ) : (Y (k + 42)).card = (Z (k + 42)).card + (Y (k + 37)).card := by
  rw [← s5 k, Z, split_card]

/-- lowering all six parts by one, when they are all equal -/
lemma e6 (k : ℕ) : (Z (k + 43)).card =
    (Z (k + 37)).card := by
  apply Finset.card_nbij' (fun t : S => (⟨t.1 - 1, t.2.1 - 1, t.2.2.1 - 1, t.2.2.2.1 - 1, t.2.2.2.2 - 1⟩ : S))
    (fun t : S => (⟨t.1 + 1, t.2.1 + 1, t.2.2.1 + 1, t.2.2.2.1 + 1, t.2.2.2.2 + 1⟩ : S))
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [Z, Y, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [Z, Y, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v⟩ h
    simp only [Z, Y, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h
    show (⟨x - 1 + 1, y - 1 + 1, z - 1 + 1, w - 1 + 1, v - 1 + 1⟩ : S) = ⟨x, y, z, w, v⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ x), Nat.sub_add_cancel (by omega : 1 ≤ y),
      Nat.sub_add_cancel (by omega : 1 ≤ z), Nat.sub_add_cancel (by omega : 1 ≤ w),
      Nat.sub_add_cancel (by omega : 1 ≤ v)]
  · rintro ⟨x, y, z, w, v⟩ _
    show (⟨x + 1 - 1, y + 1 - 1, z + 1 - 1, w + 1 - 1, v + 1 - 1⟩ : S) = ⟨x, y, z, w, v⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel]

lemma rec_T (m : ℕ) : ((T (m + 58)).card : ℤ) =
    (T (m + 57)).card + (T (m + 56)).card - (T (m + 53)).card - 2 * (T (m + 51)).card
    + (T (m + 49)).card + (T (m + 48)).card + (T (m + 47)).card + (T (m + 46)).card
    - 2 * (T (m + 44)).card - (T (m + 42)).card + (T (m + 39)).card + (T (m + 38)).card
    - (T (m + 37)).card := by
  have u0 : (T (m + 38)).card = (U (m + 38)).card + (T (m + 37)).card := e1 (m + 0)
  have u1 : (T (m + 39)).card = (U (m + 39)).card + (T (m + 38)).card := e1 (m + 1)
  have u2 : (T (m + 40)).card = (U (m + 40)).card + (T (m + 39)).card := e1 (m + 2)
  have u3 : (T (m + 41)).card = (U (m + 41)).card + (T (m + 40)).card := e1 (m + 3)
  have u4 : (T (m + 42)).card = (U (m + 42)).card + (T (m + 41)).card := e1 (m + 4)
  have u5 : (T (m + 43)).card = (U (m + 43)).card + (T (m + 42)).card := e1 (m + 5)
  have u6 : (T (m + 44)).card = (U (m + 44)).card + (T (m + 43)).card := e1 (m + 6)
  have u7 : (T (m + 45)).card = (U (m + 45)).card + (T (m + 44)).card := e1 (m + 7)
  have u8 : (T (m + 46)).card = (U (m + 46)).card + (T (m + 45)).card := e1 (m + 8)
  have u9 : (T (m + 47)).card = (U (m + 47)).card + (T (m + 46)).card := e1 (m + 9)
  have u10 : (T (m + 48)).card = (U (m + 48)).card + (T (m + 47)).card := e1 (m + 10)
  have u11 : (T (m + 49)).card = (U (m + 49)).card + (T (m + 48)).card := e1 (m + 11)
  have u12 : (T (m + 50)).card = (U (m + 50)).card + (T (m + 49)).card := e1 (m + 12)
  have u13 : (T (m + 51)).card = (U (m + 51)).card + (T (m + 50)).card := e1 (m + 13)
  have u14 : (T (m + 52)).card = (U (m + 52)).card + (T (m + 51)).card := e1 (m + 14)
  have u15 : (T (m + 53)).card = (U (m + 53)).card + (T (m + 52)).card := e1 (m + 15)
  have u16 : (T (m + 54)).card = (U (m + 54)).card + (T (m + 53)).card := e1 (m + 16)
  have u17 : (T (m + 55)).card = (U (m + 55)).card + (T (m + 54)).card := e1 (m + 17)
  have u18 : (T (m + 56)).card = (U (m + 56)).card + (T (m + 55)).card := e1 (m + 18)
  have u19 : (T (m + 57)).card = (U (m + 57)).card + (T (m + 56)).card := e1 (m + 19)
  have u20 : (T (m + 58)).card = (U (m + 58)).card + (T (m + 57)).card := e1 (m + 20)
  have v0 : (U (m + 40)).card = (V (m + 40)).card + (U (m + 38)).card := e2 (m + 1)
  have v1 : (U (m + 41)).card = (V (m + 41)).card + (U (m + 39)).card := e2 (m + 2)
  have v2 : (U (m + 42)).card = (V (m + 42)).card + (U (m + 40)).card := e2 (m + 3)
  have v3 : (U (m + 43)).card = (V (m + 43)).card + (U (m + 41)).card := e2 (m + 4)
  have v4 : (U (m + 44)).card = (V (m + 44)).card + (U (m + 42)).card := e2 (m + 5)
  have v5 : (U (m + 45)).card = (V (m + 45)).card + (U (m + 43)).card := e2 (m + 6)
  have v6 : (U (m + 46)).card = (V (m + 46)).card + (U (m + 44)).card := e2 (m + 7)
  have v7 : (U (m + 47)).card = (V (m + 47)).card + (U (m + 45)).card := e2 (m + 8)
  have v8 : (U (m + 48)).card = (V (m + 48)).card + (U (m + 46)).card := e2 (m + 9)
  have v9 : (U (m + 49)).card = (V (m + 49)).card + (U (m + 47)).card := e2 (m + 10)
  have v10 : (U (m + 50)).card = (V (m + 50)).card + (U (m + 48)).card := e2 (m + 11)
  have v11 : (U (m + 51)).card = (V (m + 51)).card + (U (m + 49)).card := e2 (m + 12)
  have v12 : (U (m + 52)).card = (V (m + 52)).card + (U (m + 50)).card := e2 (m + 13)
  have v13 : (U (m + 53)).card = (V (m + 53)).card + (U (m + 51)).card := e2 (m + 14)
  have v14 : (U (m + 54)).card = (V (m + 54)).card + (U (m + 52)).card := e2 (m + 15)
  have v15 : (U (m + 55)).card = (V (m + 55)).card + (U (m + 53)).card := e2 (m + 16)
  have v16 : (U (m + 56)).card = (V (m + 56)).card + (U (m + 54)).card := e2 (m + 17)
  have v17 : (U (m + 57)).card = (V (m + 57)).card + (U (m + 55)).card := e2 (m + 18)
  have v18 : (U (m + 58)).card = (V (m + 58)).card + (U (m + 56)).card := e2 (m + 19)
  have w0 : (V (m + 43)).card = (W (m + 43)).card + (V (m + 40)).card := e3 (m + 3)
  have w1 : (V (m + 44)).card = (W (m + 44)).card + (V (m + 41)).card := e3 (m + 4)
  have w2 : (V (m + 45)).card = (W (m + 45)).card + (V (m + 42)).card := e3 (m + 5)
  have w3 : (V (m + 46)).card = (W (m + 46)).card + (V (m + 43)).card := e3 (m + 6)
  have w4 : (V (m + 47)).card = (W (m + 47)).card + (V (m + 44)).card := e3 (m + 7)
  have w5 : (V (m + 48)).card = (W (m + 48)).card + (V (m + 45)).card := e3 (m + 8)
  have w6 : (V (m + 49)).card = (W (m + 49)).card + (V (m + 46)).card := e3 (m + 9)
  have w7 : (V (m + 50)).card = (W (m + 50)).card + (V (m + 47)).card := e3 (m + 10)
  have w8 : (V (m + 51)).card = (W (m + 51)).card + (V (m + 48)).card := e3 (m + 11)
  have w9 : (V (m + 52)).card = (W (m + 52)).card + (V (m + 49)).card := e3 (m + 12)
  have w10 : (V (m + 53)).card = (W (m + 53)).card + (V (m + 50)).card := e3 (m + 13)
  have w11 : (V (m + 54)).card = (W (m + 54)).card + (V (m + 51)).card := e3 (m + 14)
  have w12 : (V (m + 55)).card = (W (m + 55)).card + (V (m + 52)).card := e3 (m + 15)
  have w13 : (V (m + 56)).card = (W (m + 56)).card + (V (m + 53)).card := e3 (m + 16)
  have w14 : (V (m + 57)).card = (W (m + 57)).card + (V (m + 54)).card := e3 (m + 17)
  have w15 : (V (m + 58)).card = (W (m + 58)).card + (V (m + 55)).card := e3 (m + 18)
  have y0 : (W (m + 47)).card = (Y (m + 47)).card + (W (m + 43)).card := e4 (m + 6)
  have y1 : (W (m + 48)).card = (Y (m + 48)).card + (W (m + 44)).card := e4 (m + 7)
  have y2 : (W (m + 49)).card = (Y (m + 49)).card + (W (m + 45)).card := e4 (m + 8)
  have y3 : (W (m + 50)).card = (Y (m + 50)).card + (W (m + 46)).card := e4 (m + 9)
  have y4 : (W (m + 51)).card = (Y (m + 51)).card + (W (m + 47)).card := e4 (m + 10)
  have y5 : (W (m + 52)).card = (Y (m + 52)).card + (W (m + 48)).card := e4 (m + 11)
  have y6 : (W (m + 53)).card = (Y (m + 53)).card + (W (m + 49)).card := e4 (m + 12)
  have y7 : (W (m + 54)).card = (Y (m + 54)).card + (W (m + 50)).card := e4 (m + 13)
  have y8 : (W (m + 55)).card = (Y (m + 55)).card + (W (m + 51)).card := e4 (m + 14)
  have y9 : (W (m + 56)).card = (Y (m + 56)).card + (W (m + 52)).card := e4 (m + 15)
  have y10 : (W (m + 57)).card = (Y (m + 57)).card + (W (m + 53)).card := e4 (m + 16)
  have y11 : (W (m + 58)).card = (Y (m + 58)).card + (W (m + 54)).card := e4 (m + 17)
  have z0 : (Y (m + 52)).card = (Z (m + 52)).card + (Y (m + 47)).card := e5 (m + 10)
  have z1 : (Y (m + 53)).card = (Z (m + 53)).card + (Y (m + 48)).card := e5 (m + 11)
  have z2 : (Y (m + 54)).card = (Z (m + 54)).card + (Y (m + 49)).card := e5 (m + 12)
  have z3 : (Y (m + 55)).card = (Z (m + 55)).card + (Y (m + 50)).card := e5 (m + 13)
  have z4 : (Y (m + 56)).card = (Z (m + 56)).card + (Y (m + 51)).card := e5 (m + 14)
  have z5 : (Y (m + 57)).card = (Z (m + 57)).card + (Y (m + 52)).card := e5 (m + 15)
  have z6 : (Y (m + 58)).card = (Z (m + 58)).card + (Y (m + 53)).card := e5 (m + 16)
  have q0 : (Z (m + 58)).card = (Z (m + 52)).card := e6 (m + 15)
  omega

lemma small : ∀ n, n < 58 → (T n).card =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 16, 31, 52, 76, 107, 143, 184, 233, 289, 354, 427, 512, 606, 716, 835, 972, 1122, 1292, 1476, 1685, 1909, 2161, 2432, 2734, 3057, 3417, 3799, 4222, 4673].getD n 0 := by
  intro n hn
  interval_cases n <;> decide +kernel

/-- Controls: the definition gives a(n) = 0 for n < 27 and the entry's first 31 listed terms
a(27), ..., a(57). -/
lemma controls : ∀ n, n < 58 → a n =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 6, 16, 31, 52, 76, 107, 143, 184, 233, 289, 354, 427, 512, 606, 716, 835, 972, 1122, 1292, 1476, 1685, 1909, 2161, 2432, 2734, 3057, 3417, 3799, 4222, 4673].getD n 0 := by
  intro n hn
  rw [a_eq]
  exact small n hn

lemma v0 : a 0 = 0 := by rw [controls 0 (by norm_num)]; rfl
lemma v1 : a 1 = 0 := by rw [controls 1 (by norm_num)]; rfl
lemma v2 : a 2 = 0 := by rw [controls 2 (by norm_num)]; rfl
lemma v3 : a 3 = 0 := by rw [controls 3 (by norm_num)]; rfl
lemma v4 : a 4 = 0 := by rw [controls 4 (by norm_num)]; rfl
lemma v5 : a 5 = 0 := by rw [controls 5 (by norm_num)]; rfl
lemma v6 : a 6 = 0 := by rw [controls 6 (by norm_num)]; rfl
lemma v7 : a 7 = 0 := by rw [controls 7 (by norm_num)]; rfl
lemma v8 : a 8 = 0 := by rw [controls 8 (by norm_num)]; rfl
lemma v9 : a 9 = 0 := by rw [controls 9 (by norm_num)]; rfl
lemma v10 : a 10 = 0 := by rw [controls 10 (by norm_num)]; rfl
lemma v11 : a 11 = 0 := by rw [controls 11 (by norm_num)]; rfl
lemma v12 : a 12 = 0 := by rw [controls 12 (by norm_num)]; rfl
lemma v13 : a 13 = 0 := by rw [controls 13 (by norm_num)]; rfl
lemma v14 : a 14 = 0 := by rw [controls 14 (by norm_num)]; rfl
lemma v15 : a 15 = 0 := by rw [controls 15 (by norm_num)]; rfl
lemma v16 : a 16 = 0 := by rw [controls 16 (by norm_num)]; rfl
lemma v17 : a 17 = 0 := by rw [controls 17 (by norm_num)]; rfl
lemma v18 : a 18 = 0 := by rw [controls 18 (by norm_num)]; rfl
lemma v19 : a 19 = 0 := by rw [controls 19 (by norm_num)]; rfl
lemma v20 : a 20 = 0 := by rw [controls 20 (by norm_num)]; rfl
lemma v21 : a 21 = 0 := by rw [controls 21 (by norm_num)]; rfl
lemma v22 : a 22 = 0 := by rw [controls 22 (by norm_num)]; rfl
lemma v23 : a 23 = 0 := by rw [controls 23 (by norm_num)]; rfl
lemma v24 : a 24 = 0 := by rw [controls 24 (by norm_num)]; rfl
lemma v25 : a 25 = 0 := by rw [controls 25 (by norm_num)]; rfl
lemma v26 : a 26 = 0 := by rw [controls 26 (by norm_num)]; rfl
lemma v27 : a 27 = 1 := by rw [controls 27 (by norm_num)]; rfl
lemma v28 : a 28 = 6 := by rw [controls 28 (by norm_num)]; rfl
lemma v29 : a 29 = 16 := by rw [controls 29 (by norm_num)]; rfl
lemma v30 : a 30 = 31 := by rw [controls 30 (by norm_num)]; rfl
lemma v31 : a 31 = 52 := by rw [controls 31 (by norm_num)]; rfl
lemma v32 : a 32 = 76 := by rw [controls 32 (by norm_num)]; rfl
lemma v33 : a 33 = 107 := by rw [controls 33 (by norm_num)]; rfl
lemma v34 : a 34 = 143 := by rw [controls 34 (by norm_num)]; rfl
lemma v35 : a 35 = 184 := by rw [controls 35 (by norm_num)]; rfl
lemma v36 : a 36 = 233 := by rw [controls 36 (by norm_num)]; rfl
lemma v37 : a 37 = 289 := by rw [controls 37 (by norm_num)]; rfl
lemma v38 : a 38 = 354 := by rw [controls 38 (by norm_num)]; rfl
lemma v39 : a 39 = 427 := by rw [controls 39 (by norm_num)]; rfl
lemma v40 : a 40 = 512 := by rw [controls 40 (by norm_num)]; rfl
lemma v41 : a 41 = 606 := by rw [controls 41 (by norm_num)]; rfl
lemma v42 : a 42 = 716 := by rw [controls 42 (by norm_num)]; rfl
lemma v43 : a 43 = 835 := by rw [controls 43 (by norm_num)]; rfl
lemma v44 : a 44 = 972 := by rw [controls 44 (by norm_num)]; rfl
lemma v45 : a 45 = 1122 := by rw [controls 45 (by norm_num)]; rfl
lemma v46 : a 46 = 1292 := by rw [controls 46 (by norm_num)]; rfl
lemma v47 : a 47 = 1476 := by rw [controls 47 (by norm_num)]; rfl
lemma v48 : a 48 = 1685 := by rw [controls 48 (by norm_num)]; rfl
lemma v49 : a 49 = 1909 := by rw [controls 49 (by norm_num)]; rfl
lemma v50 : a 50 = 2161 := by rw [controls 50 (by norm_num)]; rfl
lemma v51 : a 51 = 2432 := by rw [controls 51 (by norm_num)]; rfl
lemma v52 : a 52 = 2734 := by rw [controls 52 (by norm_num)]; rfl
lemma v53 : a 53 = 3057 := by rw [controls 53 (by norm_num)]; rfl
lemma v54 : a 54 = 3417 := by rw [controls 54 (by norm_num)]; rfl
lemma v55 : a 55 = 3799 := by rw [controls 55 (by norm_num)]; rfl
lemma v56 : a 56 = 4222 := by rw [controls 56 (by norm_num)]; rfl
lemma v57 : a 57 = 4673 := by rw [controls 57 (by norm_num)]; rfl

/-- the denominator of the g.f. times a series, expanded -/
noncomputable def L (s : PowerSeries ℚ) : PowerSeries ℚ :=
  s - s * PowerSeries.X ^ 1 - s * PowerSeries.X ^ 2 + s * PowerSeries.X ^ 5
    + (2 : ℕ) • (s * PowerSeries.X ^ 7) - s * PowerSeries.X ^ 9 - s * PowerSeries.X ^ 10
    - s * PowerSeries.X ^ 11 - s * PowerSeries.X ^ 12 + (2 : ℕ) • (s * PowerSeries.X ^ 14)
    + s * PowerSeries.X ^ 16 - s * PowerSeries.X ^ 19 - s * PowerSeries.X ^ 20
    + s * PowerSeries.X ^ 21

/-- the numerator of the g.f., expanded -/
noncomputable def R : PowerSeries ℚ :=
  PowerSeries.X ^ 27 + (5 : ℕ) • PowerSeries.X ^ 28 + (9 : ℕ) • PowerSeries.X ^ 29
    + (9 : ℕ) • PowerSeries.X ^ 30 + (5 : ℕ) • PowerSeries.X ^ 31 - (6 : ℕ) • PowerSeries.X ^ 32
    - (15 : ℕ) • PowerSeries.X ^ 33 - (22 : ℕ) • PowerSeries.X ^ 34
    - (23 : ℕ) • PowerSeries.X ^ 35 - (11 : ℕ) • PowerSeries.X ^ 36 + (3 : ℕ) • PowerSeries.X ^ 37
    + (20 : ℕ) • PowerSeries.X ^ 38 + (25 : ℕ) • PowerSeries.X ^ 39
    + (24 : ℕ) • PowerSeries.X ^ 40 + (13 : ℕ) • PowerSeries.X ^ 41 + PowerSeries.X ^ 42
    - (12 : ℕ) • PowerSeries.X ^ 43 - (16 : ℕ) • PowerSeries.X ^ 44
    - (12 : ℕ) • PowerSeries.X ^ 45 - (9 : ℕ) • PowerSeries.X ^ 46 + PowerSeries.X ^ 47
    + (2 : ℕ) • PowerSeries.X ^ 48 + (4 : ℕ) • PowerSeries.X ^ 49 + (2 : ℕ) • PowerSeries.X ^ 50
    + (2 : ℕ) • PowerSeries.X ^ 51 + (2 : ℕ) • PowerSeries.X ^ 52 - PowerSeries.X ^ 57

lemma hL (s : PowerSeries ℚ) : s *
      ((PowerSeries.X - 1) ^ 6 * (PowerSeries.X + 1) ^ 3 * (PowerSeries.X ^ 2 + 1)
        * (PowerSeries.X ^ 2 - PowerSeries.X + 1) * (PowerSeries.X ^ 2 + PowerSeries.X + 1) ^ 2
        * (PowerSeries.X ^ 4 + PowerSeries.X ^ 3 + PowerSeries.X ^ 2 + PowerSeries.X + 1)) = L s := by
  unfold L
  ring

lemma hR : (PowerSeries.X : PowerSeries ℚ) ^ 27 *
        (-PowerSeries.X ^ 30 + 2 * PowerSeries.X ^ 25 + 2 * PowerSeries.X ^ 24
          + 2 * PowerSeries.X ^ 23 + 4 * PowerSeries.X ^ 22 + 2 * PowerSeries.X ^ 21
          + PowerSeries.X ^ 20 - 9 * PowerSeries.X ^ 19 - 12 * PowerSeries.X ^ 18
          - 16 * PowerSeries.X ^ 17 - 12 * PowerSeries.X ^ 16 + PowerSeries.X ^ 15
          + 13 * PowerSeries.X ^ 14 + 24 * PowerSeries.X ^ 13 + 25 * PowerSeries.X ^ 12
          + 20 * PowerSeries.X ^ 11 + 3 * PowerSeries.X ^ 10 - 11 * PowerSeries.X ^ 9
          - 23 * PowerSeries.X ^ 8 - 22 * PowerSeries.X ^ 7 - 15 * PowerSeries.X ^ 6
          - 6 * PowerSeries.X ^ 5 + 5 * PowerSeries.X ^ 4 + 9 * PowerSeries.X ^ 3
          + 9 * PowerSeries.X ^ 2 + 5 * PowerSeries.X + 1) = R := by
  unfold R
  ring

lemma c0 (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 14) :
    PowerSeries.coeff n (L (PowerSeries.mk (fun n => (a n : ℚ)))) = PowerSeries.coeff n R := by
  simp only [L, R, map_sub, map_add, map_neg, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  simp only [nsmul_eq_mul]
  interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]

lemma c1 (n : ℕ) (h1 : 14 ≤ n) (h2 : n < 27) :
    PowerSeries.coeff n (L (PowerSeries.mk (fun n => (a n : ℚ)))) = PowerSeries.coeff n R := by
  simp only [L, R, map_sub, map_add, map_neg, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  simp only [nsmul_eq_mul]
  interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20,
    v21, v22, v23, v24, v25, v26]

lemma c2 (n : ℕ) (h1 : 27 ≤ n) (h2 : n < 33) :
    PowerSeries.coeff n (L (PowerSeries.mk (fun n => (a n : ℚ)))) = PowerSeries.coeff n R := by
  simp only [L, R, map_sub, map_add, map_neg, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  simp only [nsmul_eq_mul]
  interval_cases n <;> norm_num [v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25,
    v26, v27, v28, v29, v30, v31, v32]

lemma c3 (n : ℕ) (h1 : 33 ≤ n) (h2 : n < 39) :
    PowerSeries.coeff n (L (PowerSeries.mk (fun n => (a n : ℚ)))) = PowerSeries.coeff n R := by
  simp only [L, R, map_sub, map_add, map_neg, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  simp only [nsmul_eq_mul]
  interval_cases n <;> norm_num [v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30,
    v31, v32, v33, v34, v35, v36, v37, v38]

lemma c4 (n : ℕ) (h1 : 39 ≤ n) (h2 : n < 45) :
    PowerSeries.coeff n (L (PowerSeries.mk (fun n => (a n : ℚ)))) = PowerSeries.coeff n R := by
  simp only [L, R, map_sub, map_add, map_neg, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  simp only [nsmul_eq_mul]
  interval_cases n <;> norm_num [v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36,
    v37, v38, v39, v40, v41, v42, v43, v44]

lemma c5 (n : ℕ) (h1 : 45 ≤ n) (h2 : n < 51) :
    PowerSeries.coeff n (L (PowerSeries.mk (fun n => (a n : ℚ)))) = PowerSeries.coeff n R := by
  simp only [L, R, map_sub, map_add, map_neg, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  simp only [nsmul_eq_mul]
  interval_cases n <;> norm_num [v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42,
    v43, v44, v45, v46, v47, v48, v49, v50]

lemma c6 (n : ℕ) (h1 : 51 ≤ n) (h2 : n < 58) :
    PowerSeries.coeff n (L (PowerSeries.mk (fun n => (a n : ℚ)))) = PowerSeries.coeff n R := by
  simp only [L, R, map_sub, map_add, map_neg, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  simp only [nsmul_eq_mul]
  interval_cases n <;> norm_num [v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48,
    v49, v50, v51, v52, v53, v54, v55, v56, v57]

lemma hrec (m : ℕ) : (a (m + 58) : ℤ) =
    a (m + 57) + a (m + 56) - a (m + 53) - 2 * a (m + 51) + a (m + 49) + a (m + 48) + a (m + 47)
    + a (m + 46) - 2 * a (m + 44) - a (m + 42) + a (m + 39) + a (m + 38) - a (m + 37) := by
  simp only [a_eq]; exact rec_T m

lemma c7 (m : ℕ) : PowerSeries.coeff (m + 58) (L (PowerSeries.mk (fun n => (a n : ℚ)))) =
    PowerSeries.coeff (m + 58) R := by
  simp only [L, R, map_sub, map_add, map_neg, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  simp only [nsmul_eq_mul]
  have e : ∀ d, d ≤ 21 → d ≤ m + 58 := fun d hd => by omega
  simp only [e 1 (by norm_num), e 2 (by norm_num), e 5 (by norm_num), e 7 (by norm_num), e 9 (by norm_num),
    e 10 (by norm_num), e 11 (by norm_num), e 12 (by norm_num), e 14 (by norm_num),
    e 16 (by norm_num), e 19 (by norm_num), e 20 (by norm_num), e 21 (by norm_num), ↓reduceIte,
    show m + 58 ≠ 27 by omega, show m + 58 ≠ 28 by omega, show m + 58 ≠ 29 by omega,
    show m + 58 ≠ 30 by omega, show m + 58 ≠ 31 by omega, show m + 58 ≠ 32 by omega,
    show m + 58 ≠ 33 by omega, show m + 58 ≠ 34 by omega, show m + 58 ≠ 35 by omega,
    show m + 58 ≠ 36 by omega, show m + 58 ≠ 37 by omega, show m + 58 ≠ 38 by omega,
    show m + 58 ≠ 39 by omega, show m + 58 ≠ 40 by omega, show m + 58 ≠ 41 by omega,
    show m + 58 ≠ 42 by omega, show m + 58 ≠ 43 by omega, show m + 58 ≠ 44 by omega,
    show m + 58 ≠ 45 by omega, show m + 58 ≠ 46 by omega, show m + 58 ≠ 47 by omega,
    show m + 58 ≠ 48 by omega, show m + 58 ≠ 49 by omega, show m + 58 ≠ 50 by omega,
    show m + 58 ≠ 51 by omega, show m + 58 ≠ 52 by omega, show m + 58 ≠ 57 by omega,
    show m + 58 - 1 = m + 57 by omega, show m + 58 - 2 = m + 56 by omega,
    show m + 58 - 5 = m + 53 by omega, show m + 58 - 7 = m + 51 by omega,
    show m + 58 - 9 = m + 49 by omega, show m + 58 - 10 = m + 48 by omega,
    show m + 58 - 11 = m + 47 by omega, show m + 58 - 12 = m + 46 by omega,
    show m + 58 - 14 = m + 44 by omega, show m + 58 - 16 = m + 42 by omega,
    show m + 58 - 19 = m + 39 by omega, show m + 58 - 20 = m + 38 by omega,
    show m + 58 - 21 = m + 37 by omega]
  have hq : ((a (m + 58) : ℤ) : ℚ) = ((a (m + 57) + a (m + 56) - a (m + 53) - 2 * a (m + 51) + a (m + 49) + a (m + 48) + a (m + 47)
      + a (m + 46) - 2 * a (m + 44) - a (m + 42) + a (m + 39) + a (m + 38) - a (m + 37) : ℤ) : ℚ) := by rw [hrec m]
  push_cast at hq ⊢
  linarith

theorem prove_main : (∀ n : ℕ, 58 ≤ n → (a n : ℤ) =
      a (n - 1) + a (n - 2) - a (n - 5) - 2 * a (n - 7) + a (n - 9) + a (n - 10) + a (n - 11)
      + a (n - 12) - 2 * a (n - 14) - a (n - 16) + a (n - 19) + a (n - 20) - a (n - 21)) ∧
    PowerSeries.mk (fun n => (a n : ℚ)) *
      ((PowerSeries.X - 1) ^ 6 * (PowerSeries.X + 1) ^ 3 * (PowerSeries.X ^ 2 + 1)
        * (PowerSeries.X ^ 2 - PowerSeries.X + 1) * (PowerSeries.X ^ 2 + PowerSeries.X + 1) ^ 2
        * (PowerSeries.X ^ 4 + PowerSeries.X ^ 3 + PowerSeries.X ^ 2 + PowerSeries.X + 1)) =
      PowerSeries.X ^ 27 *
        (-PowerSeries.X ^ 30 + 2 * PowerSeries.X ^ 25 + 2 * PowerSeries.X ^ 24
          + 2 * PowerSeries.X ^ 23 + 4 * PowerSeries.X ^ 22 + 2 * PowerSeries.X ^ 21
          + PowerSeries.X ^ 20 - 9 * PowerSeries.X ^ 19 - 12 * PowerSeries.X ^ 18
          - 16 * PowerSeries.X ^ 17 - 12 * PowerSeries.X ^ 16 + PowerSeries.X ^ 15
          + 13 * PowerSeries.X ^ 14 + 24 * PowerSeries.X ^ 13 + 25 * PowerSeries.X ^ 12
          + 20 * PowerSeries.X ^ 11 + 3 * PowerSeries.X ^ 10 - 11 * PowerSeries.X ^ 9
          - 23 * PowerSeries.X ^ 8 - 22 * PowerSeries.X ^ 7 - 15 * PowerSeries.X ^ 6
          - 6 * PowerSeries.X ^ 5 + 5 * PowerSeries.X ^ 4 + 9 * PowerSeries.X ^ 3
          + 9 * PowerSeries.X ^ 2 + 5 * PowerSeries.X + 1) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show m + 58 - 1 = m + 57 by omega, show m + 58 - 2 = m + 56 by omega,
      show m + 58 - 5 = m + 53 by omega, show m + 58 - 7 = m + 51 by omega,
      show m + 58 - 9 = m + 49 by omega, show m + 58 - 10 = m + 48 by omega,
      show m + 58 - 11 = m + 47 by omega, show m + 58 - 12 = m + 46 by omega,
      show m + 58 - 14 = m + 44 by omega, show m + 58 - 16 = m + 42 by omega,
      show m + 58 - 19 = m + 39 by omega, show m + 58 - 20 = m + 38 by omega,
      show m + 58 - 21 = m + 37 by omega]
    exact hrec m
  · rw [hL, hR]
    ext n
    rcases lt_or_ge n 14 with h0 | h0
    · exact c0 n (Nat.zero_le n) h0
    rcases lt_or_ge n 27 with h1 | h1
    · exact c1 n h0 h1
    rcases lt_or_ge n 33 with h2 | h2
    · exact c2 n h1 h2
    rcases lt_or_ge n 39 with h3 | h3
    · exact c3 n h2 h3
    rcases lt_or_ge n 45 with h4 | h4
    · exact c4 n h3 h4
    rcases lt_or_ge n 51 with h5 | h5
    · exact c5 n h4 h5
    rcases lt_or_ge n 58 with h6 | h6
    · exact c6 n h5 h6
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h6
    exact c7 m

end OMA.P_oeis_a244242

theorem OMA.solution : type_of% @OMA.S_oeis_a244242.main := OMA.P_oeis_a244242.prove_main

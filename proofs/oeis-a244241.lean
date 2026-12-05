import OMAStatements.S_oeis_a244241

namespace OMA.P_oeis_a244241
open OMA.S_oeis_a244241

/-- quadruples (p1, p2, p3, p4) of the four smallest parts in increasing order; the largest part
is p5 = n - p1 - p2 - p3 - p4. For increasing parts, "p_i ≠ i for all i" is the same as
"p_i ≥ i + 1 for all i". -/
def T (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Finset.Icc 2 (n / 5) ×ˢ Finset.Icc 3 ((n - 2) / 4) ×ˢ Finset.Icc 4 ((n - 5) / 3) ×ˢ
    Finset.Icc 5 ((n - 9) / 2)).filter
    (fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧
      t.1 + t.2.1 + t.2.2.1 + 2 * t.2.2.2 ≤ n ∧ t.1 + t.2.1 + t.2.2.1 + t.2.2.2 + 6 ≤ n)

lemma mem_T {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ} :
    t ∈ T n ↔ 2 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ 3 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ 4 ≤ t.2.2.1 ∧
      t.2.2.1 ≤ t.2.2.2 ∧ 5 ≤ t.2.2.2 ∧ t.1 + t.2.1 + t.2.2.1 + 2 * t.2.2.2 ≤ n ∧
      t.1 + t.2.1 + t.2.2.1 + t.2.2.2 + 6 ≤ n := by
  simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor <;> intro h <;> omega

lemma sorted5 {n : ℕ} (p : n.Partition) (h : Multiset.card p.parts = 5) :
    ∃ x0 x1 x2 x3 x4, p.parts.sort (· ≤ ·) = [x0, x1, x2, x3, x4] ∧ 0 < x0 ∧ x0 ≤ x1 ∧ x1 ≤ x2 ∧
      x2 ≤ x3 ∧ x3 ≤ x4 ∧ x0 + x1 + x2 + x3 + x4 = n := by
  have hl : (p.parts.sort (· ≤ ·)).length = 5 := by rw [Multiset.length_sort]; exact h
  have hs := Multiset.pairwise_sort p.parts (· ≤ ·)
  have he := Multiset.sort_eq p.parts (· ≤ ·)
  have hsum := p.parts_sum
  have hpos : ∀ i ∈ p.parts, 0 < i := fun i hi => p.parts_pos hi
  rw [← he] at hsum hpos
  generalize p.parts.sort (· ≤ ·) = l at hl hs hsum hpos ⊢
  obtain _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, l⟩⟩⟩⟩⟩⟩ := l <;> simp at hl
  simp at hs hsum
  have h0 := hpos x0 (by simp)
  exact ⟨x0, x1, x2, x3, x4, rfl, h0, by omega, by omega, by omega, by omega, by omega⟩

lemma sort5 (x0 x1 x2 x3 x4 : ℕ) (h1 : x0 ≤ x1) (h2 : x1 ≤ x2) (h3 : x2 ≤ x3) (h4 : x3 ≤ x4) :
    (x0 ::ₘ x1 ::ₘ x2 ::ₘ x3 ::ₘ {x4} : Multiset ℕ).sort (· ≤ ·) = [x0, x1, x2, x3, x4] := by
  rw [Multiset.sort_cons, Multiset.sort_cons, Multiset.sort_cons, Multiset.sort_cons,
    Multiset.sort_singleton] <;> simp <;> omega

lemma a_eq (n : ℕ) : a n = (T n).card := by
  have hF : (T n).card = Nat.card {t // t ∈ T n} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hF]
  unfold a
  apply Nat.card_congr
  exact
    { toFun := fun p => ⟨((p.1.parts.sort (· ≤ ·)).getD 0 0, (p.1.parts.sort (· ≤ ·)).getD 1 0,
          (p.1.parts.sort (· ≤ ·)).getD 2 0, (p.1.parts.sort (· ≤ ·)).getD 3 0), by
        obtain ⟨x0, x1, x2, x3, x4, hl, h0, h1, h2, h3, h4, hs⟩ := sorted5 p.1 p.2.1
        have hc := p.2.2
        rw [hl] at hc
        rw [hl]
        have c0 := hc 0 (by simp)
        have c1 := hc 1 (by simp)
        have c2 := hc 2 (by simp)
        have c3 := hc 3 (by simp)
        have c4 := hc 4 (by simp)
        simp at c0 c1 c2 c3 c4
        show (x0, x1, x2, x3) ∈ T n
        simp only [mem_T]
        omega⟩
      invFun := fun t =>
        ⟨{ parts := t.1.1 ::ₘ t.1.2.1 ::ₘ t.1.2.2.1 ::ₘ t.1.2.2.2 ::ₘ
             {n - (t.1.1 + t.1.2.1 + t.1.2.2.1 + t.1.2.2.2)}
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
          rw [sort5 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
          intro i hi
          simp at hi
          interval_cases i <;> simp <;> omega⟩
      left_inv := fun p => by
        obtain ⟨x0, x1, x2, x3, x4, hl, h0, h1, h2, h3, h4, hs⟩ := sorted5 p.1 p.2.1
        apply Subtype.ext
        apply Nat.Partition.ext
        have he := Multiset.sort_eq p.1.parts (· ≤ ·)
        rw [hl] at he
        dsimp only
        rw [hl]
        rw [← he]
        show x0 ::ₘ x1 ::ₘ x2 ::ₘ x3 ::ₘ {n - (x0 + x1 + x2 + x3)} =
          (↑[x0, x1, x2, x3, x4] : Multiset ℕ)
        rw [show n - (x0 + x1 + x2 + x3) = x4 by omega]
        rfl
      right_inv := fun t => by
        have hm := mem_T.1 t.2
        apply Subtype.ext
        dsimp only
        rw [sort5 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
        rfl }

/-- the quadruples with p4 = p5 -/
def U (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (T n).filter (fun t => t.1 + t.2.1 + t.2.2.1 + 2 * t.2.2.2 = n)
/-- the quadruples with p3 = p4 = p5 -/
def V (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := (U n).filter (fun t => t.2.2.1 = t.2.2.2)
/-- the quadruples with p2 = p3 = p4 = p5 -/
def W (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := (V n).filter (fun t => t.2.1 = t.2.2.1)
/-- the quadruples with p1 = p2 = p3 = p4 = p5 -/
def Z (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := (W n).filter (fun t => t.1 = t.2.1)

lemma split_card {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter (fun x => ¬ P x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : P x <;> simp [hp]

/-- lowering the largest part by one, when p4 < p5 -/
lemma s1 (k : ℕ) : (T (k + 27)).filter
    (fun t => ¬ (t.1 + t.2.1 + t.2.2.1 + 2 * t.2.2.2 = k + 27)) = T (k + 26) := by
  ext ⟨x, y, z, w⟩
  simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T]
  constructor <;> intro h <;> omega

lemma e1 (k : ℕ) : (T (k + 27)).card = (U (k + 27)).card + (T (k + 26)).card := by
  rw [← s1 k, U, split_card]

/-- lowering the two largest parts by one, when p3 < p4 = p5 -/
lemma s2 (k : ℕ) : ((U (k + 28)).filter (fun t => ¬ t.2.2.1 = t.2.2.2)).card = (U (k + 26)).card := by
  apply Finset.card_nbij' (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2 - 1))
    (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2 + 1))
  · rintro ⟨x, y, z, w⟩ h
    simp only [U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w⟩ h
    simp only [U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w⟩ h
    simp only [U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h
    show (x, y, z, w - 1 + 1) = (x, y, z, w)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ w)]
  · rintro ⟨x, y, z, w⟩ _
    show (x, y, z, w + 1 - 1) = (x, y, z, w)
    rw [Nat.add_sub_cancel]

lemma e2 (k : ℕ) : (U (k + 28)).card = (V (k + 28)).card + (U (k + 26)).card := by
  rw [← s2 k, V, split_card]

/-- lowering the three largest parts by one, when p2 < p3 = p4 = p5 -/
lemma s3 (k : ℕ) : ((V (k + 29)).filter (fun t => ¬ t.2.1 = t.2.2.1)).card = (V (k + 26)).card := by
  apply Finset.card_nbij' (fun t => (t.1, t.2.1, t.2.2.1 - 1, t.2.2.2 - 1))
    (fun t => (t.1, t.2.1, t.2.2.1 + 1, t.2.2.2 + 1))
  · rintro ⟨x, y, z, w⟩ h
    simp only [V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w⟩ h
    simp only [V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w⟩ h
    simp only [V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h
    show (x, y, z - 1 + 1, w - 1 + 1) = (x, y, z, w)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ z), Nat.sub_add_cancel (by omega : 1 ≤ w)]
  · rintro ⟨x, y, z, w⟩ _
    show (x, y, z + 1 - 1, w + 1 - 1) = (x, y, z, w)
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]

lemma e3 (k : ℕ) : (V (k + 29)).card = (W (k + 29)).card + (V (k + 26)).card := by
  rw [← s3 k, W, split_card]

/-- lowering the four largest parts by one, when p1 < p2 = p3 = p4 = p5 -/
lemma s4 (k : ℕ) : ((W (k + 30)).filter (fun t => ¬ t.1 = t.2.1)).card = (W (k + 26)).card := by
  apply Finset.card_nbij' (fun t => (t.1, t.2.1 - 1, t.2.2.1 - 1, t.2.2.2 - 1))
    (fun t => (t.1, t.2.1 + 1, t.2.2.1 + 1, t.2.2.2 + 1))
  · rintro ⟨x, y, z, w⟩ h
    simp only [W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w⟩ h
    simp only [W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w⟩ h
    simp only [W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h
    show (x, y - 1 + 1, z - 1 + 1, w - 1 + 1) = (x, y, z, w)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ y), Nat.sub_add_cancel (by omega : 1 ≤ z), Nat.sub_add_cancel (by omega : 1 ≤ w)]
  · rintro ⟨x, y, z, w⟩ _
    show (x, y + 1 - 1, z + 1 - 1, w + 1 - 1) = (x, y, z, w)
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel]

lemma e4 (k : ℕ) : (W (k + 30)).card = (Z (k + 30)).card + (W (k + 26)).card := by
  rw [← s4 k, Z, split_card]

/-- lowering all five parts by one, when they are all equal -/
lemma e5 (k : ℕ) : (Z (k + 31)).card = (Z (k + 26)).card := by
  apply Finset.card_nbij' (fun t => (t.1 - 1, t.2.1 - 1, t.2.2.1 - 1, t.2.2.2 - 1))
    (fun t => (t.1 + 1, t.2.1 + 1, t.2.2.1 + 1, t.2.2.2 + 1))
  · rintro ⟨x, y, z, w⟩ h
    simp only [Z, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w⟩ h
    simp only [Z, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w⟩ h
    simp only [Z, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h
    show (x - 1 + 1, y - 1 + 1, z - 1 + 1, w - 1 + 1) = (x, y, z, w)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ x), Nat.sub_add_cancel (by omega : 1 ≤ y), Nat.sub_add_cancel (by omega : 1 ≤ z), Nat.sub_add_cancel (by omega : 1 ≤ w)]
  · rintro ⟨x, y, z, w⟩ _
    show (x + 1 - 1, y + 1 - 1, z + 1 - 1, w + 1 - 1) = (x, y, z, w)
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel]

lemma rec_T (m : ℕ) : ((T (m + 41)).card : ℤ) = (T (m + 40)).card + (T (m + 39)).card -
    (T (m + 36)).card - (T (m + 35)).card - (T (m + 34)).card + (T (m + 33)).card +
    (T (m + 32)).card + (T (m + 31)).card - (T (m + 28)).card - (T (m + 27)).card +
    (T (m + 26)).card := by
  have u0 : (T (m + 27)).card = (U (m + 27)).card + (T (m + 26)).card := e1 (m + 0)
  have u1 : (T (m + 28)).card = (U (m + 28)).card + (T (m + 27)).card := e1 (m + 1)
  have u2 : (T (m + 29)).card = (U (m + 29)).card + (T (m + 28)).card := e1 (m + 2)
  have u3 : (T (m + 30)).card = (U (m + 30)).card + (T (m + 29)).card := e1 (m + 3)
  have u4 : (T (m + 31)).card = (U (m + 31)).card + (T (m + 30)).card := e1 (m + 4)
  have u5 : (T (m + 32)).card = (U (m + 32)).card + (T (m + 31)).card := e1 (m + 5)
  have u6 : (T (m + 33)).card = (U (m + 33)).card + (T (m + 32)).card := e1 (m + 6)
  have u7 : (T (m + 34)).card = (U (m + 34)).card + (T (m + 33)).card := e1 (m + 7)
  have u8 : (T (m + 35)).card = (U (m + 35)).card + (T (m + 34)).card := e1 (m + 8)
  have u9 : (T (m + 36)).card = (U (m + 36)).card + (T (m + 35)).card := e1 (m + 9)
  have u10 : (T (m + 37)).card = (U (m + 37)).card + (T (m + 36)).card := e1 (m + 10)
  have u11 : (T (m + 38)).card = (U (m + 38)).card + (T (m + 37)).card := e1 (m + 11)
  have u12 : (T (m + 39)).card = (U (m + 39)).card + (T (m + 38)).card := e1 (m + 12)
  have u13 : (T (m + 40)).card = (U (m + 40)).card + (T (m + 39)).card := e1 (m + 13)
  have u14 : (T (m + 41)).card = (U (m + 41)).card + (T (m + 40)).card := e1 (m + 14)
  have v0 : (U (m + 29)).card = (V (m + 29)).card + (U (m + 27)).card := e2 (m + 1)
  have v1 : (U (m + 30)).card = (V (m + 30)).card + (U (m + 28)).card := e2 (m + 2)
  have v2 : (U (m + 31)).card = (V (m + 31)).card + (U (m + 29)).card := e2 (m + 3)
  have v3 : (U (m + 32)).card = (V (m + 32)).card + (U (m + 30)).card := e2 (m + 4)
  have v4 : (U (m + 33)).card = (V (m + 33)).card + (U (m + 31)).card := e2 (m + 5)
  have v5 : (U (m + 34)).card = (V (m + 34)).card + (U (m + 32)).card := e2 (m + 6)
  have v6 : (U (m + 35)).card = (V (m + 35)).card + (U (m + 33)).card := e2 (m + 7)
  have v7 : (U (m + 36)).card = (V (m + 36)).card + (U (m + 34)).card := e2 (m + 8)
  have v8 : (U (m + 37)).card = (V (m + 37)).card + (U (m + 35)).card := e2 (m + 9)
  have v9 : (U (m + 38)).card = (V (m + 38)).card + (U (m + 36)).card := e2 (m + 10)
  have v10 : (U (m + 39)).card = (V (m + 39)).card + (U (m + 37)).card := e2 (m + 11)
  have v11 : (U (m + 40)).card = (V (m + 40)).card + (U (m + 38)).card := e2 (m + 12)
  have v12 : (U (m + 41)).card = (V (m + 41)).card + (U (m + 39)).card := e2 (m + 13)
  have w0 : (V (m + 32)).card = (W (m + 32)).card + (V (m + 29)).card := e3 (m + 3)
  have w1 : (V (m + 33)).card = (W (m + 33)).card + (V (m + 30)).card := e3 (m + 4)
  have w2 : (V (m + 34)).card = (W (m + 34)).card + (V (m + 31)).card := e3 (m + 5)
  have w3 : (V (m + 35)).card = (W (m + 35)).card + (V (m + 32)).card := e3 (m + 6)
  have w4 : (V (m + 36)).card = (W (m + 36)).card + (V (m + 33)).card := e3 (m + 7)
  have w5 : (V (m + 37)).card = (W (m + 37)).card + (V (m + 34)).card := e3 (m + 8)
  have w6 : (V (m + 38)).card = (W (m + 38)).card + (V (m + 35)).card := e3 (m + 9)
  have w7 : (V (m + 39)).card = (W (m + 39)).card + (V (m + 36)).card := e3 (m + 10)
  have w8 : (V (m + 40)).card = (W (m + 40)).card + (V (m + 37)).card := e3 (m + 11)
  have w9 : (V (m + 41)).card = (W (m + 41)).card + (V (m + 38)).card := e3 (m + 12)
  have z0 : (W (m + 36)).card = (Z (m + 36)).card + (W (m + 32)).card := e4 (m + 6)
  have z1 : (W (m + 37)).card = (Z (m + 37)).card + (W (m + 33)).card := e4 (m + 7)
  have z2 : (W (m + 38)).card = (Z (m + 38)).card + (W (m + 34)).card := e4 (m + 8)
  have z3 : (W (m + 39)).card = (Z (m + 39)).card + (W (m + 35)).card := e4 (m + 9)
  have z4 : (W (m + 40)).card = (Z (m + 40)).card + (W (m + 36)).card := e4 (m + 10)
  have z5 : (W (m + 41)).card = (Z (m + 41)).card + (W (m + 37)).card := e4 (m + 11)
  have y0 : (Z (m + 41)).card = (Z (m + 36)).card := e5 (m + 10)
  omega

lemma small : ∀ n, n < 41 → (T n).card =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 11, 19, 29, 39, 53, 67, 84, 103, 126, 150, 179, 210, 246, 285, 329, 376, 430, 487, 551].getD n 0 := by
  intro n hn
  interval_cases n <;> decide +kernel

/-- Controls: the definition gives a(n) = 0 for n < 20 and the entry's first 21 listed terms
a(20), ..., a(40). -/
lemma controls : ∀ n, n < 41 → a n =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 11, 19, 29, 39, 53, 67, 84, 103, 126, 150, 179, 210, 246, 285, 329, 376, 430, 487, 551].getD n 0 := by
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
lemma v20 : a 20 = 1 := by rw [controls 20 (by norm_num)]; rfl
lemma v21 : a 21 = 5 := by rw [controls 21 (by norm_num)]; rfl
lemma v22 : a 22 = 11 := by rw [controls 22 (by norm_num)]; rfl
lemma v23 : a 23 = 19 := by rw [controls 23 (by norm_num)]; rfl
lemma v24 : a 24 = 29 := by rw [controls 24 (by norm_num)]; rfl
lemma v25 : a 25 = 39 := by rw [controls 25 (by norm_num)]; rfl
lemma v26 : a 26 = 53 := by rw [controls 26 (by norm_num)]; rfl
lemma v27 : a 27 = 67 := by rw [controls 27 (by norm_num)]; rfl
lemma v28 : a 28 = 84 := by rw [controls 28 (by norm_num)]; rfl
lemma v29 : a 29 = 103 := by rw [controls 29 (by norm_num)]; rfl
lemma v30 : a 30 = 126 := by rw [controls 30 (by norm_num)]; rfl
lemma v31 : a 31 = 150 := by rw [controls 31 (by norm_num)]; rfl
lemma v32 : a 32 = 179 := by rw [controls 32 (by norm_num)]; rfl
lemma v33 : a 33 = 210 := by rw [controls 33 (by norm_num)]; rfl
lemma v34 : a 34 = 246 := by rw [controls 34 (by norm_num)]; rfl
lemma v35 : a 35 = 285 := by rw [controls 35 (by norm_num)]; rfl
lemma v36 : a 36 = 329 := by rw [controls 36 (by norm_num)]; rfl
lemma v37 : a 37 = 376 := by rw [controls 37 (by norm_num)]; rfl
lemma v38 : a 38 = 430 := by rw [controls 38 (by norm_num)]; rfl
lemma v39 : a 39 = 487 := by rw [controls 39 (by norm_num)]; rfl
lemma v40 : a 40 = 551 := by rw [controls 40 (by norm_num)]; rfl

/-- the denominator of the g.f. times a series, expanded -/
noncomputable def L (s : PowerSeries ℚ) : PowerSeries ℚ :=
  -s + s * PowerSeries.X ^ 1 + s * PowerSeries.X ^ 2 - s * PowerSeries.X ^ 5 -
    s * PowerSeries.X ^ 6 - s * PowerSeries.X ^ 7 + s * PowerSeries.X ^ 8 +
    s * PowerSeries.X ^ 9 + s * PowerSeries.X ^ 10 - s * PowerSeries.X ^ 13 -
    s * PowerSeries.X ^ 14 + s * PowerSeries.X ^ 15

/-- the numerator of the g.f., expanded -/
noncomputable def R : PowerSeries ℚ :=
  -PowerSeries.X ^ 20 - (4 : ℕ) • PowerSeries.X ^ 21 - (5 : ℕ) • PowerSeries.X ^ 22 - (3 : ℕ) • PowerSeries.X ^ 23
    + PowerSeries.X ^ 24 + (8 : ℕ) • PowerSeries.X ^ 25 + (9 : ℕ) • PowerSeries.X ^ 26 + (8 : ℕ) • PowerSeries.X ^ 27
    + (2 : ℕ) • PowerSeries.X ^ 28 - (5 : ℕ) • PowerSeries.X ^ 29 - (9 : ℕ) • PowerSeries.X ^ 30 - (7 : ℕ) • PowerSeries.X ^ 31
    - (3 : ℕ) • PowerSeries.X ^ 32 + PowerSeries.X ^ 33 + (4 : ℕ) • PowerSeries.X ^ 34 + (2 : ℕ) • PowerSeries.X ^ 35
    + (2 : ℕ) • PowerSeries.X ^ 36 - PowerSeries.X ^ 40

lemma hL (s : PowerSeries ℚ) : s * (((PowerSeries.X - 1) ^ 5 * (PowerSeries.X + 1) ^ 2 * (PowerSeries.X ^ 2 + 1) *
        (PowerSeries.X ^ 2 + PowerSeries.X + 1) *
        (PowerSeries.X ^ 4 + PowerSeries.X ^ 3 + PowerSeries.X ^ 2 + PowerSeries.X + 1))) = L s := by
  unfold L
  ring

lemma hR : (PowerSeries.X : PowerSeries ℚ) ^ 20 * (-PowerSeries.X ^ 20 + 2 * PowerSeries.X ^ 16 + 2 * PowerSeries.X ^ 15 +
        4 * PowerSeries.X ^ 14 + PowerSeries.X ^ 13 - 3 * PowerSeries.X ^ 12 -
        7 * PowerSeries.X ^ 11 - 9 * PowerSeries.X ^ 10 - 5 * PowerSeries.X ^ 9 +
        2 * PowerSeries.X ^ 8 + 8 * PowerSeries.X ^ 7 + 9 * PowerSeries.X ^ 6 +
        8 * PowerSeries.X ^ 5 + PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 3 -
        5 * PowerSeries.X ^ 2 - 4 * PowerSeries.X - 1) = R := by
  unfold R
  ring

lemma c0 (n : ℕ) (h1 : 0 ≤ n) (h2 : n < 20) :
    PowerSeries.coeff n (L (PowerSeries.mk (fun n => (a n : ℚ)))) = PowerSeries.coeff n R := by
  simp only [L, R, map_sub, map_add, map_neg, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  simp only [nsmul_eq_mul]
  interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19]

lemma c1 (n : ℕ) (h1 : 20 ≤ n) (h2 : n < 27) :
    PowerSeries.coeff n (L (PowerSeries.mk (fun n => (a n : ℚ)))) = PowerSeries.coeff n R := by
  simp only [L, R, map_sub, map_add, map_neg, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  simp only [nsmul_eq_mul]
  interval_cases n <;> norm_num [v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23,
    v24, v25, v26]

lemma c2 (n : ℕ) (h1 : 27 ≤ n) (h2 : n < 34) :
    PowerSeries.coeff n (L (PowerSeries.mk (fun n => (a n : ℚ)))) = PowerSeries.coeff n R := by
  simp only [L, R, map_sub, map_add, map_neg, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  simp only [nsmul_eq_mul]
  interval_cases n <;> norm_num [v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29,
    v30, v31, v32, v33]

lemma c3 (n : ℕ) (h1 : 34 ≤ n) (h2 : n < 41) :
    PowerSeries.coeff n (L (PowerSeries.mk (fun n => (a n : ℚ)))) = PowerSeries.coeff n R := by
  simp only [L, R, map_sub, map_add, map_neg, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  simp only [nsmul_eq_mul]
  interval_cases n <;> norm_num [v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36,
    v37, v38, v39, v40]

lemma hrec (m : ℕ) : (a (m + 41) : ℤ) = a (m + 40) + a (m + 39) - a (m + 36) - a (m + 35) -
    a (m + 34) + a (m + 33) + a (m + 32) + a (m + 31) - a (m + 28) - a (m + 27) +
    a (m + 26) := by
  simp only [a_eq]; exact rec_T m

lemma c4 (m : ℕ) : PowerSeries.coeff (m + 41) (L (PowerSeries.mk (fun n => (a n : ℚ)))) =
    PowerSeries.coeff (m + 41) R := by
  simp only [L, R, map_sub, map_add, map_neg, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  simp only [nsmul_eq_mul]
  have e : ∀ d, d ≤ 15 → d ≤ m + 41 := fun d hd => by omega
  simp only [e 1 (by norm_num), e 2 (by norm_num), e 5 (by norm_num), e 6 (by norm_num),
    e 7 (by norm_num), e 8 (by norm_num), e 9 (by norm_num), e 10 (by norm_num),
    e 13 (by norm_num), e 14 (by norm_num), e 15 (by norm_num), ↓reduceIte,
      show m + 41 ≠ 20 by omega, show m + 41 ≠ 21 by omega, show m + 41 ≠ 22 by omega, show m + 41 ≠
      23 by omega, show m + 41 ≠ 24 by omega, show m + 41 ≠ 25 by omega, show m + 41 ≠ 26 by omega,
      show m + 41 ≠ 27 by omega, show m + 41 ≠ 28 by omega, show m + 41 ≠ 29 by omega, show m + 41 ≠
      30 by omega, show m + 41 ≠ 31 by omega, show m + 41 ≠ 32 by omega, show m + 41 ≠ 33 by omega,
      show m + 41 ≠ 34 by omega, show m + 41 ≠ 35 by omega, show m + 41 ≠ 36 by omega, show m + 41 ≠
      40 by omega,
    show m + 41 - 1 = m + 40 by omega, show m + 41 - 2 = m + 39 by omega,
    show m + 41 - 5 = m + 36 by omega, show m + 41 - 6 = m + 35 by omega,
    show m + 41 - 7 = m + 34 by omega, show m + 41 - 8 = m + 33 by omega,
    show m + 41 - 9 = m + 32 by omega, show m + 41 - 10 = m + 31 by omega,
    show m + 41 - 13 = m + 28 by omega, show m + 41 - 14 = m + 27 by omega,
    show m + 41 - 15 = m + 26 by omega]
  have hq : ((a (m + 41) : ℤ) : ℚ) = ((a (m + 40) + a (m + 39) - a (m + 36) - a (m + 35) -
      a (m + 34) + a (m + 33) + a (m + 32) + a (m + 31) - a (m + 28) - a (m + 27) +
      a (m + 26) : ℤ) : ℚ) := by rw [hrec m]
  push_cast at hq ⊢
  linarith

theorem prove_main : (∀ n : ℕ, 41 ≤ n → (a n : ℤ) = a (n - 1) + a (n - 2) - a (n - 5) - a (n - 6) -
      a (n - 7) + a (n - 8) + a (n - 9) + a (n - 10) - a (n - 13) - a (n - 14) + a (n - 15)) ∧
    PowerSeries.mk (fun n => (a n : ℚ)) *
      ((PowerSeries.X - 1) ^ 5 * (PowerSeries.X + 1) ^ 2 * (PowerSeries.X ^ 2 + 1) *
        (PowerSeries.X ^ 2 + PowerSeries.X + 1) *
        (PowerSeries.X ^ 4 + PowerSeries.X ^ 3 + PowerSeries.X ^ 2 + PowerSeries.X + 1)) =
      PowerSeries.X ^ 20 * (-PowerSeries.X ^ 20 + 2 * PowerSeries.X ^ 16 + 2 * PowerSeries.X ^ 15 +
        4 * PowerSeries.X ^ 14 + PowerSeries.X ^ 13 - 3 * PowerSeries.X ^ 12 -
        7 * PowerSeries.X ^ 11 - 9 * PowerSeries.X ^ 10 - 5 * PowerSeries.X ^ 9 +
        2 * PowerSeries.X ^ 8 + 8 * PowerSeries.X ^ 7 + 9 * PowerSeries.X ^ 6 +
        8 * PowerSeries.X ^ 5 + PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 3 -
        5 * PowerSeries.X ^ 2 - 4 * PowerSeries.X - 1) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show m + 41 - 1 = m + 40 by omega, show m + 41 - 2 = m + 39 by omega,
      show m + 41 - 5 = m + 36 by omega, show m + 41 - 6 = m + 35 by omega,
      show m + 41 - 7 = m + 34 by omega, show m + 41 - 8 = m + 33 by omega,
      show m + 41 - 9 = m + 32 by omega, show m + 41 - 10 = m + 31 by omega,
      show m + 41 - 13 = m + 28 by omega, show m + 41 - 14 = m + 27 by omega,
      show m + 41 - 15 = m + 26 by omega]
    exact hrec m
  · rw [hL, hR]
    ext n
    rcases lt_or_ge n 20 with h | h
    · exact c0 n (Nat.zero_le n) h
    rcases lt_or_ge n 27 with h' | h'
    · exact c1 n h h'
    rcases lt_or_ge n 34 with h'' | h''
    · exact c2 n h' h''
    rcases lt_or_ge n 41 with h3 | h3
    · exact c3 n h'' h3
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h3
      exact c4 m

end OMA.P_oeis_a244241

theorem OMA.solution : type_of% @OMA.S_oeis_a244241.main := OMA.P_oeis_a244241.prove_main

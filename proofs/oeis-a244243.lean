import OMAStatements.S_oeis_a244243

namespace OMA.P_oeis_a244243
open OMA.S_oeis_a244243

/-- sextuples (p1, ..., p6), as nested dependent pairs -/
abbrev S := Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, Σ _ : ℕ, ℕ

/-- the sextuples (p1, ..., p6) of the six smallest parts in increasing order; the largest part
is p7 = n - p1 - ... - p6. For increasing parts, "p_i ≠ i for all i" is the same as
"p_i ≥ i + 1 for all i". Each coordinate runs over exactly the values that can still be completed,
so the kernel enumerates no dead branches. -/
def T (n : ℕ) : Finset S :=
  (Finset.Icc 2 (n / 7)).sigma fun p1 =>
  (Finset.Icc (max p1 3) ((n - p1) / 6)).sigma fun p2 =>
  (Finset.Icc (max p2 4) ((n - p1 - p2) / 5)).sigma fun p3 =>
  (Finset.Icc (max p3 5) ((n - p1 - p2 - p3) / 4)).sigma fun p4 =>
  (Finset.Icc (max p4 6) ((n - p1 - p2 - p3 - p4) / 3)).sigma fun p5 =>
  Finset.Icc (max p5 7)
    (min ((n - p1 - p2 - p3 - p4 - p5) / 2) (n - p1 - p2 - p3 - p4 - p5 - 8))

lemma mem_T {n : ℕ} {t : S} :
    t ∈ T n ↔ 2 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ 3 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ 4 ≤ t.2.2.1 ∧
      t.2.2.1 ≤ t.2.2.2.1 ∧ 5 ≤ t.2.2.2.1 ∧ t.2.2.2.1 ≤ t.2.2.2.2.1 ∧ 6 ≤ t.2.2.2.2.1 ∧
      t.2.2.2.2.1 ≤ t.2.2.2.2.2 ∧ 7 ≤ t.2.2.2.2.2 ∧
      t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + 2 * t.2.2.2.2.2 ≤ n ∧
      t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + t.2.2.2.2.2 + 8 ≤ n := by
  obtain ⟨x, y, z, w, v, u⟩ := t
  simp only [T, Finset.mem_sigma, Finset.mem_Icc, max_le_iff, le_min_iff]
  by_cases hn : x + y + z + w + v + u + 8 ≤ n
  · obtain ⟨r, rfl⟩ : ∃ r, n = x + y + z + w + v + u + r :=
      ⟨n - (x + y + z + w + v + u), by omega⟩
    have e1 : x + y + z + w + v + u + r - x = y + z + w + v + u + r := by omega
    have e2 : y + z + w + v + u + r - y = z + w + v + u + r := by omega
    have e3 : z + w + v + u + r - z = w + v + u + r := by omega
    have e4 : w + v + u + r - w = v + u + r := by omega
    have e5 : v + u + r - v = u + r := by omega
    rw [e1, e2, e3, e4, e5]
    first
      | (simp only [Nat.le_div_iff_mul_le (show 0 < 7 by norm_num),
          Nat.le_div_iff_mul_le (show 0 < 6 by norm_num),
          Nat.le_div_iff_mul_le (show 0 < 5 by norm_num),
          Nat.le_div_iff_mul_le (show 0 < 4 by norm_num),
          Nat.le_div_iff_mul_le (show 0 < 3 by norm_num),
          Nat.le_div_iff_mul_le (show 0 < 2 by norm_num)]
         constructor <;> intro h <;> omega)
      | (constructor <;> intro h <;> omega)
  · constructor
    · intro h
      obtain ⟨-, -, -, -, -, ⟨-, h6⟩, -, h7⟩ := h
      omega
    · intro h
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h13⟩ := h
      exact absurd h13 hn

lemma sorted7 {n : ℕ} (p : n.Partition) (h : Multiset.card p.parts = 7) :
    ∃ x0 x1 x2 x3 x4 x5 x6, p.parts.sort (· ≤ ·) = [x0, x1, x2, x3, x4, x5, x6] ∧ 0 < x0 ∧
      x0 ≤ x1 ∧ x1 ≤ x2 ∧ x2 ≤ x3 ∧ x3 ≤ x4 ∧ x4 ≤ x5 ∧ x5 ≤ x6 ∧
      x0 + x1 + x2 + x3 + x4 + x5 + x6 = n := by
  have hl : (p.parts.sort (· ≤ ·)).length = 7 := by rw [Multiset.length_sort]; exact h
  have hs := Multiset.pairwise_sort p.parts (· ≤ ·)
  have he := Multiset.sort_eq p.parts (· ≤ ·)
  have hsum := p.parts_sum
  have hpos : ∀ i ∈ p.parts, 0 < i := fun i hi => p.parts_pos hi
  rw [← he] at hsum hpos
  generalize p.parts.sort (· ≤ ·) = l at hl hs hsum hpos ⊢
  obtain _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, l⟩⟩⟩⟩⟩⟩⟩⟩ := l <;>
    simp at hl
  simp at hs hsum
  have h0 := hpos x0 (by simp)
  exact ⟨x0, x1, x2, x3, x4, x5, x6, rfl, h0, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

lemma sort7 (x0 x1 x2 x3 x4 x5 x6 : ℕ) (h1 : x0 ≤ x1) (h2 : x1 ≤ x2) (h3 : x2 ≤ x3)
    (h4 : x3 ≤ x4) (h5 : x4 ≤ x5) (h6 : x5 ≤ x6) :
    (x0 ::ₘ x1 ::ₘ x2 ::ₘ x3 ::ₘ x4 ::ₘ x5 ::ₘ {x6} : Multiset ℕ).sort (· ≤ ·) =
      [x0, x1, x2, x3, x4, x5, x6] := by
  rw [Multiset.sort_cons, Multiset.sort_cons, Multiset.sort_cons, Multiset.sort_cons,
    Multiset.sort_cons, Multiset.sort_cons, Multiset.sort_singleton] <;> simp <;> omega

lemma a_eq (n : ℕ) : a n = (T n).card := by
  have hF : (T n).card = Nat.card {t // t ∈ T n} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hF]
  unfold a
  apply Nat.card_congr
  exact
    { toFun := fun p => ⟨(⟨(p.1.parts.sort (· ≤ ·)).getD 0 0, (p.1.parts.sort (· ≤ ·)).getD 1 0,
          (p.1.parts.sort (· ≤ ·)).getD 2 0, (p.1.parts.sort (· ≤ ·)).getD 3 0,
          (p.1.parts.sort (· ≤ ·)).getD 4 0, (p.1.parts.sort (· ≤ ·)).getD 5 0⟩ : S), by
        obtain ⟨x0, x1, x2, x3, x4, x5, x6, hl, h0, h1, h2, h3, h4, h5, h6, hs⟩ :=
          sorted7 p.1 p.2.1
        have hc := p.2.2
        rw [hl] at hc
        rw [hl]
        have c0 := hc 0 (by simp)
        have c1 := hc 1 (by simp)
        have c2 := hc 2 (by simp)
        have c3 := hc 3 (by simp)
        have c4 := hc 4 (by simp)
        have c5 := hc 5 (by simp)
        have c6 := hc 6 (by simp)
        simp at c0 c1 c2 c3 c4 c5 c6
        show (⟨x0, x1, x2, x3, x4, x5⟩ : S) ∈ T n
        simp only [mem_T]
        omega⟩
      invFun := fun t =>
        ⟨{ parts := t.1.1 ::ₘ t.1.2.1 ::ₘ t.1.2.2.1 ::ₘ t.1.2.2.2.1 ::ₘ t.1.2.2.2.2.1 ::ₘ
             t.1.2.2.2.2.2 ::ₘ
             {n - (t.1.1 + t.1.2.1 + t.1.2.2.1 + t.1.2.2.2.1 + t.1.2.2.2.2.1 + t.1.2.2.2.2.2)}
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
          rw [sort7 _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega)]
          intro i hi
          simp at hi
          interval_cases i <;> simp <;> omega⟩
      left_inv := fun p => by
        obtain ⟨x0, x1, x2, x3, x4, x5, x6, hl, h0, h1, h2, h3, h4, h5, h6, hs⟩ :=
          sorted7 p.1 p.2.1
        apply Subtype.ext
        apply Nat.Partition.ext
        have he := Multiset.sort_eq p.1.parts (· ≤ ·)
        rw [hl] at he
        dsimp only
        rw [hl]
        rw [← he]
        show x0 ::ₘ x1 ::ₘ x2 ::ₘ x3 ::ₘ x4 ::ₘ x5 ::ₘ {n - (x0 + x1 + x2 + x3 + x4 + x5)} =
          (↑[x0, x1, x2, x3, x4, x5, x6] : Multiset ℕ)
        rw [show n - (x0 + x1 + x2 + x3 + x4 + x5) = x6 by omega]
        rfl
      right_inv := fun t => by
        have hm := mem_T.1 t.2
        apply Subtype.ext
        dsimp only
        rw [sort7 _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega)]
        rfl }

/-- the sextuples with p6 = p7 -/
def U (n : ℕ) : Finset S :=
  (T n).filter (fun t => t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + 2 * t.2.2.2.2.2 = n)
/-- the sextuples with p5 = p6 = p7 -/
def V (n : ℕ) : Finset S := (U n).filter (fun t => t.2.2.2.2.1 = t.2.2.2.2.2)
/-- the sextuples with p4 = ... = p7 -/
def W (n : ℕ) : Finset S := (V n).filter (fun t => t.2.2.2.1 = t.2.2.2.2.1)
/-- the sextuples with p3 = ... = p7 -/
def Y (n : ℕ) : Finset S := (W n).filter (fun t => t.2.2.1 = t.2.2.2.1)
/-- the sextuples with p2 = ... = p7 -/
def Z (n : ℕ) : Finset S := (Y n).filter (fun t => t.2.1 = t.2.2.1)
/-- the sextuples with p1 = ... = p7 -/
def Q (n : ℕ) : Finset S := (Z n).filter (fun t => t.1 = t.2.1)

lemma split_card {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter (fun x => ¬ P x)).card = s.card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hp : P x <;> simp [hp]

/-- lowering the largest part by one, when p6 < p7 -/
lemma s1 (k : ℕ) : (T (k + 51)).filter
    (fun t => ¬ (t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2.1 + 2 * t.2.2.2.2.2 = k + 51)) =
    T (k + 50) := by
  ext ⟨x, y, z, w, v, u⟩
  simp only [Finset.mem_filter, mem_T]
  constructor <;> intro h <;> omega

lemma e1 (k : ℕ) : (T (k + 51)).card = (U (k + 51)).card + (T (k + 50)).card := by
  rw [← s1 k, U, split_card]

/-- lowering the two largest parts by one, when p5 < p6 = p7 -/
lemma s2 (k : ℕ) : ((U (k + 52)).filter (fun t => ¬ t.2.2.2.2.1 = t.2.2.2.2.2)).card =
    (U (k + 50)).card := by
  apply Finset.card_nbij'
    (fun t : S => (⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2 - 1⟩ : S))
    (fun t : S => (⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2 + 1⟩ : S))
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h
    show (⟨x, y, z, w, v, u - 1 + 1⟩ : S) = ⟨x, y, z, w, v, u⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ u)]
  · rintro ⟨x, y, z, w, v, u⟩ _
    show (⟨x, y, z, w, v, u + 1 - 1⟩ : S) = ⟨x, y, z, w, v, u⟩
    rw [Nat.add_sub_cancel]

lemma e2 (k : ℕ) : (U (k + 52)).card = (V (k + 52)).card + (U (k + 50)).card := by
  rw [← s2 k, V, split_card]

/-- lowering the three largest parts by one, when p4 < p5 = p6 = p7 -/
lemma s3 (k : ℕ) : ((V (k + 53)).filter (fun t => ¬ t.2.2.2.1 = t.2.2.2.2.1)).card =
    (V (k + 50)).card := by
  apply Finset.card_nbij'
    (fun t : S => (⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1 - 1, t.2.2.2.2.2 - 1⟩ : S))
    (fun t : S => (⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1 + 1, t.2.2.2.2.2 + 1⟩ : S))
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h
    show (⟨x, y, z, w, v - 1 + 1, u - 1 + 1⟩ : S) = ⟨x, y, z, w, v, u⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ v), Nat.sub_add_cancel (by omega : 1 ≤ u)]
  · rintro ⟨x, y, z, w, v, u⟩ _
    show (⟨x, y, z, w, v + 1 - 1, u + 1 - 1⟩ : S) = ⟨x, y, z, w, v, u⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]

lemma e3 (k : ℕ) : (V (k + 53)).card = (W (k + 53)).card + (V (k + 50)).card := by
  rw [← s3 k, W, split_card]

/-- lowering the four largest parts by one, when p3 < p4 = ... = p7 -/
lemma s4 (k : ℕ) : ((W (k + 54)).filter (fun t => ¬ t.2.2.1 = t.2.2.2.1)).card =
    (W (k + 50)).card := by
  apply Finset.card_nbij'
    (fun t : S => (⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1 - 1, t.2.2.2.2.1 - 1, t.2.2.2.2.2 - 1⟩ : S))
    (fun t : S => (⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1 + 1, t.2.2.2.2.1 + 1, t.2.2.2.2.2 + 1⟩ : S))
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h
    show (⟨x, y, z, w - 1 + 1, v - 1 + 1, u - 1 + 1⟩ : S) = ⟨x, y, z, w, v, u⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ w), Nat.sub_add_cancel (by omega : 1 ≤ v),
      Nat.sub_add_cancel (by omega : 1 ≤ u)]
  · rintro ⟨x, y, z, w, v, u⟩ _
    show (⟨x, y, z, w + 1 - 1, v + 1 - 1, u + 1 - 1⟩ : S) = ⟨x, y, z, w, v, u⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel]

lemma e4 (k : ℕ) : (W (k + 54)).card = (Y (k + 54)).card + (W (k + 50)).card := by
  rw [← s4 k, Y, split_card]

/-- lowering the five largest parts by one, when p2 < p3 = ... = p7 -/
lemma s5 (k : ℕ) : ((Y (k + 55)).filter (fun t => ¬ t.2.1 = t.2.2.1)).card =
    (Y (k + 50)).card := by
  apply Finset.card_nbij'
    (fun t : S => (⟨t.1, t.2.1, t.2.2.1 - 1, t.2.2.2.1 - 1, t.2.2.2.2.1 - 1, t.2.2.2.2.2 - 1⟩ : S))
    (fun t : S => (⟨t.1, t.2.1, t.2.2.1 + 1, t.2.2.2.1 + 1, t.2.2.2.2.1 + 1, t.2.2.2.2.2 + 1⟩ : S))
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [Y, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [Y, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [Y, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h
    show (⟨x, y, z - 1 + 1, w - 1 + 1, v - 1 + 1, u - 1 + 1⟩ : S) = ⟨x, y, z, w, v, u⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ z), Nat.sub_add_cancel (by omega : 1 ≤ w),
      Nat.sub_add_cancel (by omega : 1 ≤ v), Nat.sub_add_cancel (by omega : 1 ≤ u)]
  · rintro ⟨x, y, z, w, v, u⟩ _
    show (⟨x, y, z + 1 - 1, w + 1 - 1, v + 1 - 1, u + 1 - 1⟩ : S) = ⟨x, y, z, w, v, u⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel]

lemma e5 (k : ℕ) : (Y (k + 55)).card = (Z (k + 55)).card + (Y (k + 50)).card := by
  rw [← s5 k, Z, split_card]

/-- lowering the six largest parts by one, when p1 < p2 = ... = p7 -/
lemma s6 (k : ℕ) : ((Z (k + 56)).filter (fun t => ¬ t.1 = t.2.1)).card =
    (Z (k + 50)).card := by
  apply Finset.card_nbij'
    (fun t : S => (⟨t.1, t.2.1 - 1, t.2.2.1 - 1, t.2.2.2.1 - 1, t.2.2.2.2.1 - 1, t.2.2.2.2.2 - 1⟩ : S))
    (fun t : S => (⟨t.1, t.2.1 + 1, t.2.2.1 + 1, t.2.2.2.1 + 1, t.2.2.2.2.1 + 1, t.2.2.2.2.2 + 1⟩ : S))
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [Z, Y, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [Z, Y, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [Z, Y, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h
    show (⟨x, y - 1 + 1, z - 1 + 1, w - 1 + 1, v - 1 + 1, u - 1 + 1⟩ : S) = ⟨x, y, z, w, v, u⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ y), Nat.sub_add_cancel (by omega : 1 ≤ z),
      Nat.sub_add_cancel (by omega : 1 ≤ w), Nat.sub_add_cancel (by omega : 1 ≤ v),
      Nat.sub_add_cancel (by omega : 1 ≤ u)]
  · rintro ⟨x, y, z, w, v, u⟩ _
    show (⟨x, y + 1 - 1, z + 1 - 1, w + 1 - 1, v + 1 - 1, u + 1 - 1⟩ : S) = ⟨x, y, z, w, v, u⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel,
      Nat.add_sub_cancel]

lemma e6 (k : ℕ) : (Z (k + 56)).card = (Q (k + 56)).card + (Z (k + 50)).card := by
  rw [← s6 k, Q, split_card]

/-- lowering all seven parts by one, when they are all equal -/
lemma e7 (k : ℕ) : (Q (k + 57)).card =
    (Q (k + 50)).card := by
  apply Finset.card_nbij'
    (fun t : S => (⟨t.1 - 1, t.2.1 - 1, t.2.2.1 - 1, t.2.2.2.1 - 1, t.2.2.2.2.1 - 1, t.2.2.2.2.2 - 1⟩ : S))
    (fun t : S => (⟨t.1 + 1, t.2.1 + 1, t.2.2.1 + 1, t.2.2.2.1 + 1, t.2.2.2.2.1 + 1, t.2.2.2.2.2 + 1⟩ : S))
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [Q, Z, Y, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [Q, Z, Y, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h ⊢
    omega
  · rintro ⟨x, y, z, w, v, u⟩ h
    simp only [Q, Z, Y, W, V, U, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_filter,
      mem_T] at h
    show (⟨x - 1 + 1, y - 1 + 1, z - 1 + 1, w - 1 + 1, v - 1 + 1, u - 1 + 1⟩ : S) = ⟨x, y, z, w, v, u⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ x), Nat.sub_add_cancel (by omega : 1 ≤ y),
      Nat.sub_add_cancel (by omega : 1 ≤ z), Nat.sub_add_cancel (by omega : 1 ≤ w),
      Nat.sub_add_cancel (by omega : 1 ≤ v), Nat.sub_add_cancel (by omega : 1 ≤ u)]
  · rintro ⟨x, y, z, w, v, u⟩ _
    show (⟨x + 1 - 1, y + 1 - 1, z + 1 - 1, w + 1 - 1, v + 1 - 1, u + 1 - 1⟩ : S) = ⟨x, y, z, w, v, u⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel,
      Nat.add_sub_cancel, Nat.add_sub_cancel]

lemma rec_T (m : ℕ) : ((T (m + 78)).card : ℤ) =
    (T (m + 77)).card + (T (m + 76)).card - (T (m + 73)).card - (T (m + 71)).card
    - (T (m + 70)).card + (T (m + 68)).card + (T (m + 67)).card + 2 * (T (m + 66)).card
    - 2 * (T (m + 62)).card - (T (m + 61)).card - (T (m + 60)).card + (T (m + 58)).card
    + (T (m + 57)).card + (T (m + 55)).card - (T (m + 52)).card - (T (m + 51)).card
    + (T (m + 50)).card := by
  have u0 : (T (m + 51)).card = (U (m + 51)).card + (T (m + 50)).card := e1 (m + 0)
  have u1 : (T (m + 52)).card = (U (m + 52)).card + (T (m + 51)).card := e1 (m + 1)
  have u2 : (T (m + 53)).card = (U (m + 53)).card + (T (m + 52)).card := e1 (m + 2)
  have u3 : (T (m + 54)).card = (U (m + 54)).card + (T (m + 53)).card := e1 (m + 3)
  have u4 : (T (m + 55)).card = (U (m + 55)).card + (T (m + 54)).card := e1 (m + 4)
  have u5 : (T (m + 56)).card = (U (m + 56)).card + (T (m + 55)).card := e1 (m + 5)
  have u6 : (T (m + 57)).card = (U (m + 57)).card + (T (m + 56)).card := e1 (m + 6)
  have u7 : (T (m + 58)).card = (U (m + 58)).card + (T (m + 57)).card := e1 (m + 7)
  have u8 : (T (m + 59)).card = (U (m + 59)).card + (T (m + 58)).card := e1 (m + 8)
  have u9 : (T (m + 60)).card = (U (m + 60)).card + (T (m + 59)).card := e1 (m + 9)
  have u10 : (T (m + 61)).card = (U (m + 61)).card + (T (m + 60)).card := e1 (m + 10)
  have u11 : (T (m + 62)).card = (U (m + 62)).card + (T (m + 61)).card := e1 (m + 11)
  have u12 : (T (m + 63)).card = (U (m + 63)).card + (T (m + 62)).card := e1 (m + 12)
  have u13 : (T (m + 64)).card = (U (m + 64)).card + (T (m + 63)).card := e1 (m + 13)
  have u14 : (T (m + 65)).card = (U (m + 65)).card + (T (m + 64)).card := e1 (m + 14)
  have u15 : (T (m + 66)).card = (U (m + 66)).card + (T (m + 65)).card := e1 (m + 15)
  have u16 : (T (m + 67)).card = (U (m + 67)).card + (T (m + 66)).card := e1 (m + 16)
  have u17 : (T (m + 68)).card = (U (m + 68)).card + (T (m + 67)).card := e1 (m + 17)
  have u18 : (T (m + 69)).card = (U (m + 69)).card + (T (m + 68)).card := e1 (m + 18)
  have u19 : (T (m + 70)).card = (U (m + 70)).card + (T (m + 69)).card := e1 (m + 19)
  have u20 : (T (m + 71)).card = (U (m + 71)).card + (T (m + 70)).card := e1 (m + 20)
  have u21 : (T (m + 72)).card = (U (m + 72)).card + (T (m + 71)).card := e1 (m + 21)
  have u22 : (T (m + 73)).card = (U (m + 73)).card + (T (m + 72)).card := e1 (m + 22)
  have u23 : (T (m + 74)).card = (U (m + 74)).card + (T (m + 73)).card := e1 (m + 23)
  have u24 : (T (m + 75)).card = (U (m + 75)).card + (T (m + 74)).card := e1 (m + 24)
  have u25 : (T (m + 76)).card = (U (m + 76)).card + (T (m + 75)).card := e1 (m + 25)
  have u26 : (T (m + 77)).card = (U (m + 77)).card + (T (m + 76)).card := e1 (m + 26)
  have u27 : (T (m + 78)).card = (U (m + 78)).card + (T (m + 77)).card := e1 (m + 27)
  have v0 : (U (m + 53)).card = (V (m + 53)).card + (U (m + 51)).card := e2 (m + 1)
  have v1 : (U (m + 54)).card = (V (m + 54)).card + (U (m + 52)).card := e2 (m + 2)
  have v2 : (U (m + 55)).card = (V (m + 55)).card + (U (m + 53)).card := e2 (m + 3)
  have v3 : (U (m + 56)).card = (V (m + 56)).card + (U (m + 54)).card := e2 (m + 4)
  have v4 : (U (m + 57)).card = (V (m + 57)).card + (U (m + 55)).card := e2 (m + 5)
  have v5 : (U (m + 58)).card = (V (m + 58)).card + (U (m + 56)).card := e2 (m + 6)
  have v6 : (U (m + 59)).card = (V (m + 59)).card + (U (m + 57)).card := e2 (m + 7)
  have v7 : (U (m + 60)).card = (V (m + 60)).card + (U (m + 58)).card := e2 (m + 8)
  have v8 : (U (m + 61)).card = (V (m + 61)).card + (U (m + 59)).card := e2 (m + 9)
  have v9 : (U (m + 62)).card = (V (m + 62)).card + (U (m + 60)).card := e2 (m + 10)
  have v10 : (U (m + 63)).card = (V (m + 63)).card + (U (m + 61)).card := e2 (m + 11)
  have v11 : (U (m + 64)).card = (V (m + 64)).card + (U (m + 62)).card := e2 (m + 12)
  have v12 : (U (m + 65)).card = (V (m + 65)).card + (U (m + 63)).card := e2 (m + 13)
  have v13 : (U (m + 66)).card = (V (m + 66)).card + (U (m + 64)).card := e2 (m + 14)
  have v14 : (U (m + 67)).card = (V (m + 67)).card + (U (m + 65)).card := e2 (m + 15)
  have v15 : (U (m + 68)).card = (V (m + 68)).card + (U (m + 66)).card := e2 (m + 16)
  have v16 : (U (m + 69)).card = (V (m + 69)).card + (U (m + 67)).card := e2 (m + 17)
  have v17 : (U (m + 70)).card = (V (m + 70)).card + (U (m + 68)).card := e2 (m + 18)
  have v18 : (U (m + 71)).card = (V (m + 71)).card + (U (m + 69)).card := e2 (m + 19)
  have v19 : (U (m + 72)).card = (V (m + 72)).card + (U (m + 70)).card := e2 (m + 20)
  have v20 : (U (m + 73)).card = (V (m + 73)).card + (U (m + 71)).card := e2 (m + 21)
  have v21 : (U (m + 74)).card = (V (m + 74)).card + (U (m + 72)).card := e2 (m + 22)
  have v22 : (U (m + 75)).card = (V (m + 75)).card + (U (m + 73)).card := e2 (m + 23)
  have v23 : (U (m + 76)).card = (V (m + 76)).card + (U (m + 74)).card := e2 (m + 24)
  have v24 : (U (m + 77)).card = (V (m + 77)).card + (U (m + 75)).card := e2 (m + 25)
  have v25 : (U (m + 78)).card = (V (m + 78)).card + (U (m + 76)).card := e2 (m + 26)
  have w0 : (V (m + 56)).card = (W (m + 56)).card + (V (m + 53)).card := e3 (m + 3)
  have w1 : (V (m + 57)).card = (W (m + 57)).card + (V (m + 54)).card := e3 (m + 4)
  have w2 : (V (m + 58)).card = (W (m + 58)).card + (V (m + 55)).card := e3 (m + 5)
  have w3 : (V (m + 59)).card = (W (m + 59)).card + (V (m + 56)).card := e3 (m + 6)
  have w4 : (V (m + 60)).card = (W (m + 60)).card + (V (m + 57)).card := e3 (m + 7)
  have w5 : (V (m + 61)).card = (W (m + 61)).card + (V (m + 58)).card := e3 (m + 8)
  have w6 : (V (m + 62)).card = (W (m + 62)).card + (V (m + 59)).card := e3 (m + 9)
  have w7 : (V (m + 63)).card = (W (m + 63)).card + (V (m + 60)).card := e3 (m + 10)
  have w8 : (V (m + 64)).card = (W (m + 64)).card + (V (m + 61)).card := e3 (m + 11)
  have w9 : (V (m + 65)).card = (W (m + 65)).card + (V (m + 62)).card := e3 (m + 12)
  have w10 : (V (m + 66)).card = (W (m + 66)).card + (V (m + 63)).card := e3 (m + 13)
  have w11 : (V (m + 67)).card = (W (m + 67)).card + (V (m + 64)).card := e3 (m + 14)
  have w12 : (V (m + 68)).card = (W (m + 68)).card + (V (m + 65)).card := e3 (m + 15)
  have w13 : (V (m + 69)).card = (W (m + 69)).card + (V (m + 66)).card := e3 (m + 16)
  have w14 : (V (m + 70)).card = (W (m + 70)).card + (V (m + 67)).card := e3 (m + 17)
  have w15 : (V (m + 71)).card = (W (m + 71)).card + (V (m + 68)).card := e3 (m + 18)
  have w16 : (V (m + 72)).card = (W (m + 72)).card + (V (m + 69)).card := e3 (m + 19)
  have w17 : (V (m + 73)).card = (W (m + 73)).card + (V (m + 70)).card := e3 (m + 20)
  have w18 : (V (m + 74)).card = (W (m + 74)).card + (V (m + 71)).card := e3 (m + 21)
  have w19 : (V (m + 75)).card = (W (m + 75)).card + (V (m + 72)).card := e3 (m + 22)
  have w20 : (V (m + 76)).card = (W (m + 76)).card + (V (m + 73)).card := e3 (m + 23)
  have w21 : (V (m + 77)).card = (W (m + 77)).card + (V (m + 74)).card := e3 (m + 24)
  have w22 : (V (m + 78)).card = (W (m + 78)).card + (V (m + 75)).card := e3 (m + 25)
  have y0 : (W (m + 60)).card = (Y (m + 60)).card + (W (m + 56)).card := e4 (m + 6)
  have y1 : (W (m + 61)).card = (Y (m + 61)).card + (W (m + 57)).card := e4 (m + 7)
  have y2 : (W (m + 62)).card = (Y (m + 62)).card + (W (m + 58)).card := e4 (m + 8)
  have y3 : (W (m + 63)).card = (Y (m + 63)).card + (W (m + 59)).card := e4 (m + 9)
  have y4 : (W (m + 64)).card = (Y (m + 64)).card + (W (m + 60)).card := e4 (m + 10)
  have y5 : (W (m + 65)).card = (Y (m + 65)).card + (W (m + 61)).card := e4 (m + 11)
  have y6 : (W (m + 66)).card = (Y (m + 66)).card + (W (m + 62)).card := e4 (m + 12)
  have y7 : (W (m + 67)).card = (Y (m + 67)).card + (W (m + 63)).card := e4 (m + 13)
  have y8 : (W (m + 68)).card = (Y (m + 68)).card + (W (m + 64)).card := e4 (m + 14)
  have y9 : (W (m + 69)).card = (Y (m + 69)).card + (W (m + 65)).card := e4 (m + 15)
  have y10 : (W (m + 70)).card = (Y (m + 70)).card + (W (m + 66)).card := e4 (m + 16)
  have y11 : (W (m + 71)).card = (Y (m + 71)).card + (W (m + 67)).card := e4 (m + 17)
  have y12 : (W (m + 72)).card = (Y (m + 72)).card + (W (m + 68)).card := e4 (m + 18)
  have y13 : (W (m + 73)).card = (Y (m + 73)).card + (W (m + 69)).card := e4 (m + 19)
  have y14 : (W (m + 74)).card = (Y (m + 74)).card + (W (m + 70)).card := e4 (m + 20)
  have y15 : (W (m + 75)).card = (Y (m + 75)).card + (W (m + 71)).card := e4 (m + 21)
  have y16 : (W (m + 76)).card = (Y (m + 76)).card + (W (m + 72)).card := e4 (m + 22)
  have y17 : (W (m + 77)).card = (Y (m + 77)).card + (W (m + 73)).card := e4 (m + 23)
  have y18 : (W (m + 78)).card = (Y (m + 78)).card + (W (m + 74)).card := e4 (m + 24)
  have z0 : (Y (m + 65)).card = (Z (m + 65)).card + (Y (m + 60)).card := e5 (m + 10)
  have z1 : (Y (m + 66)).card = (Z (m + 66)).card + (Y (m + 61)).card := e5 (m + 11)
  have z2 : (Y (m + 67)).card = (Z (m + 67)).card + (Y (m + 62)).card := e5 (m + 12)
  have z3 : (Y (m + 68)).card = (Z (m + 68)).card + (Y (m + 63)).card := e5 (m + 13)
  have z4 : (Y (m + 69)).card = (Z (m + 69)).card + (Y (m + 64)).card := e5 (m + 14)
  have z5 : (Y (m + 70)).card = (Z (m + 70)).card + (Y (m + 65)).card := e5 (m + 15)
  have z6 : (Y (m + 71)).card = (Z (m + 71)).card + (Y (m + 66)).card := e5 (m + 16)
  have z7 : (Y (m + 72)).card = (Z (m + 72)).card + (Y (m + 67)).card := e5 (m + 17)
  have z8 : (Y (m + 73)).card = (Z (m + 73)).card + (Y (m + 68)).card := e5 (m + 18)
  have z9 : (Y (m + 74)).card = (Z (m + 74)).card + (Y (m + 69)).card := e5 (m + 19)
  have z10 : (Y (m + 75)).card = (Z (m + 75)).card + (Y (m + 70)).card := e5 (m + 20)
  have z11 : (Y (m + 76)).card = (Z (m + 76)).card + (Y (m + 71)).card := e5 (m + 21)
  have z12 : (Y (m + 77)).card = (Z (m + 77)).card + (Y (m + 72)).card := e5 (m + 22)
  have z13 : (Y (m + 78)).card = (Z (m + 78)).card + (Y (m + 73)).card := e5 (m + 23)
  have q0 : (Z (m + 71)).card = (Q (m + 71)).card + (Z (m + 65)).card := e6 (m + 15)
  have q1 : (Z (m + 72)).card = (Q (m + 72)).card + (Z (m + 66)).card := e6 (m + 16)
  have q2 : (Z (m + 73)).card = (Q (m + 73)).card + (Z (m + 67)).card := e6 (m + 17)
  have q3 : (Z (m + 74)).card = (Q (m + 74)).card + (Z (m + 68)).card := e6 (m + 18)
  have q4 : (Z (m + 75)).card = (Q (m + 75)).card + (Z (m + 69)).card := e6 (m + 19)
  have q5 : (Z (m + 76)).card = (Q (m + 76)).card + (Z (m + 70)).card := e6 (m + 20)
  have q6 : (Z (m + 77)).card = (Q (m + 77)).card + (Z (m + 71)).card := e6 (m + 21)
  have q7 : (Z (m + 78)).card = (Q (m + 78)).card + (Z (m + 72)).card := e6 (m + 22)
  have r0 : (Q (m + 78)).card = (Q (m + 71)).card := e7 (m + 21)
  omega

/-! Small values. The kernel counts `T n` directly only for n ≤ 50, together with the few
values of `U, ..., Q` just below the point from which the lowering bijections `e1, ..., e7` apply;
the values for 51 ≤ n < 78 then follow from those bijections, used in the forms `E1v, ..., E7v`
whose indices and values are explicit numerals. -/

lemma cT_0 : (T 0).card = 0 := by decide +kernel
lemma cT_1 : (T 1).card = 0 := by decide +kernel
lemma cT_2 : (T 2).card = 0 := by decide +kernel
lemma cT_3 : (T 3).card = 0 := by decide +kernel
lemma cT_4 : (T 4).card = 0 := by decide +kernel
lemma cT_5 : (T 5).card = 0 := by decide +kernel
lemma cT_6 : (T 6).card = 0 := by decide +kernel
lemma cT_7 : (T 7).card = 0 := by decide +kernel
lemma cT_8 : (T 8).card = 0 := by decide +kernel
lemma cT_9 : (T 9).card = 0 := by decide +kernel
lemma cT_10 : (T 10).card = 0 := by decide +kernel
lemma cT_11 : (T 11).card = 0 := by decide +kernel
lemma cT_12 : (T 12).card = 0 := by decide +kernel
lemma cT_13 : (T 13).card = 0 := by decide +kernel
lemma cT_14 : (T 14).card = 0 := by decide +kernel
lemma cT_15 : (T 15).card = 0 := by decide +kernel
lemma cT_16 : (T 16).card = 0 := by decide +kernel
lemma cT_17 : (T 17).card = 0 := by decide +kernel
lemma cT_18 : (T 18).card = 0 := by decide +kernel
lemma cT_19 : (T 19).card = 0 := by decide +kernel
lemma cT_20 : (T 20).card = 0 := by decide +kernel
lemma cT_21 : (T 21).card = 0 := by decide +kernel
lemma cT_22 : (T 22).card = 0 := by decide +kernel
lemma cT_23 : (T 23).card = 0 := by decide +kernel
lemma cT_24 : (T 24).card = 0 := by decide +kernel
lemma cT_25 : (T 25).card = 0 := by decide +kernel
lemma cT_26 : (T 26).card = 0 := by decide +kernel
lemma cT_27 : (T 27).card = 0 := by decide +kernel
lemma cT_28 : (T 28).card = 0 := by decide +kernel
lemma cT_29 : (T 29).card = 0 := by decide +kernel
lemma cT_30 : (T 30).card = 0 := by decide +kernel
lemma cT_31 : (T 31).card = 0 := by decide +kernel
lemma cT_32 : (T 32).card = 0 := by decide +kernel
lemma cT_33 : (T 33).card = 0 := by decide +kernel
lemma cT_34 : (T 34).card = 0 := by decide +kernel
lemma cT_35 : (T 35).card = 1 := by decide +kernel
lemma cT_36 : (T 36).card = 7 := by decide +kernel
lemma cT_37 : (T 37).card = 22 := by decide +kernel
lemma cT_38 : (T 38).card = 48 := by decide +kernel
lemma cT_39 : (T 39).card = 88 := by decide +kernel
lemma cT_40 : (T 40).card = 140 := by decide +kernel
lemma cT_41 : (T 41).card = 207 := by decide +kernel
lemma cT_42 : (T 42).card = 291 := by decide +kernel
lemma cT_43 : (T 43).card = 389 := by decide +kernel
lemma cT_44 : (T 44).card = 508 := by decide +kernel
lemma cT_45 : (T 45).card = 646 := by decide +kernel
lemma cT_46 : (T 46).card = 809 := by decide +kernel
lemma cT_47 : (T 47).card = 995 := by decide +kernel
lemma cT_48 : (T 48).card = 1212 := by decide +kernel
lemma cT_49 : (T 49).card = 1457 := by decide +kernel
lemma cT_50 : (T 50).card = 1742 := by decide +kernel
lemma cU_50 : (U 50).card = 284 := by decide +kernel
lemma cU_51 : (U 51).card = 319 := by decide +kernel
lemma cV_50 : (V 50).card = 68 := by decide +kernel
lemma cV_51 : (V 51).card = 74 := by decide +kernel
lemma cV_52 : (V 52).card = 80 := by decide +kernel
lemma cW_50 : (W 50).card = 19 := by decide +kernel
lemma cW_51 : (W 51).card = 19 := by decide +kernel
lemma cW_52 : (W 52).card = 20 := by decide +kernel
lemma cW_53 : (W 53).card = 21 := by decide +kernel
lemma cY_50 : (Y 50).card = 5 := by decide +kernel
lemma cY_51 : (Y 51).card = 5 := by decide +kernel
lemma cY_52 : (Y 52).card = 5 := by decide +kernel
lemma cY_53 : (Y 53).card = 5 := by decide +kernel
lemma cY_54 : (Y 54).card = 5 := by decide +kernel
lemma cZ_50 : (Z 50).card = 1 := by decide +kernel
lemma cZ_51 : (Z 51).card = 1 := by decide +kernel
lemma cZ_52 : (Z 52).card = 1 := by decide +kernel
lemma cZ_53 : (Z 53).card = 1 := by decide +kernel
lemma cZ_54 : (Z 54).card = 1 := by decide +kernel
lemma cZ_55 : (Z 55).card = 1 := by decide +kernel
lemma cQ_50 : (Q 50).card = 0 := by decide +kernel
lemma cQ_51 : (Q 51).card = 0 := by decide +kernel
lemma cQ_52 : (Q 52).card = 0 := by decide +kernel
lemma cQ_53 : (Q 53).card = 0 := by decide +kernel
lemma cQ_54 : (Q 54).card = 0 := by decide +kernel
lemma cQ_55 : (Q 55).card = 0 := by decide +kernel
lemma cQ_56 : (Q 56).card = 1 := by decide +kernel

lemma E1v (n n' x y s : ℕ) (h : n = n' + 1) (ht : 51 ≤ n)
    (hx : (U n).card = x) (hy : (T n').card = y) (hs : x + y = s) : (T n).card = s := by
  subst hx hy hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  obtain rfl : n' = k + 50 := by omega
  exact e1 k

lemma E2v (n n' x y s : ℕ) (h : n = n' + 2) (ht : 52 ≤ n)
    (hx : (V n).card = x) (hy : (U n').card = y) (hs : x + y = s) : (U n).card = s := by
  subst hx hy hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  obtain rfl : n' = k + 50 := by omega
  exact e2 k

lemma E3v (n n' x y s : ℕ) (h : n = n' + 3) (ht : 53 ≤ n)
    (hx : (W n).card = x) (hy : (V n').card = y) (hs : x + y = s) : (V n).card = s := by
  subst hx hy hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  obtain rfl : n' = k + 50 := by omega
  exact e3 k

lemma E4v (n n' x y s : ℕ) (h : n = n' + 4) (ht : 54 ≤ n)
    (hx : (Y n).card = x) (hy : (W n').card = y) (hs : x + y = s) : (W n).card = s := by
  subst hx hy hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  obtain rfl : n' = k + 50 := by omega
  exact e4 k

lemma E5v (n n' x y s : ℕ) (h : n = n' + 5) (ht : 55 ≤ n)
    (hx : (Z n).card = x) (hy : (Y n').card = y) (hs : x + y = s) : (Y n).card = s := by
  subst hx hy hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  obtain rfl : n' = k + 50 := by omega
  exact e5 k

lemma E6v (n n' x y s : ℕ) (h : n = n' + 6) (ht : 56 ≤ n)
    (hx : (Q n).card = x) (hy : (Z n').card = y) (hs : x + y = s) : (Z n).card = s := by
  subst hx hy hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  obtain rfl : n' = k + 50 := by omega
  exact e6 k

lemma E7v (n n' y : ℕ) (h : n = n' + 7) (ht : 57 ≤ n)
    (hy : (Q n').card = y) : (Q n).card = y := by
  subst hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  obtain rfl : n' = k + 50 := by omega
  exact e7 k

lemma cT_51 : (T 51).card = 2061 :=
  E1v 51 50 319 1742 2061 (by norm_num) (by norm_num) cU_51 cT_50
    (by norm_num)
lemma cU_52 : (U 52).card = 364 :=
  E2v 52 50 80 284 364 (by norm_num) (by norm_num) cV_52 cU_50
    (by norm_num)
lemma cT_52 : (T 52).card = 2425 :=
  E1v 52 51 364 2061 2425 (by norm_num) (by norm_num) cU_52 cT_51
    (by norm_num)
lemma cV_53 : (V 53).card = 89 :=
  E3v 53 50 21 68 89 (by norm_num) (by norm_num) cW_53 cV_50
    (by norm_num)
lemma cU_53 : (U 53).card = 408 :=
  E2v 53 51 89 319 408 (by norm_num) (by norm_num) cV_53 cU_51
    (by norm_num)
lemma cT_53 : (T 53).card = 2833 :=
  E1v 53 52 408 2425 2833 (by norm_num) (by norm_num) cU_53 cT_52
    (by norm_num)
lemma cW_54 : (W 54).card = 24 :=
  E4v 54 50 5 19 24 (by norm_num) (by norm_num) cY_54 cW_50
    (by norm_num)
lemma cV_54 : (V 54).card = 98 :=
  E3v 54 51 24 74 98 (by norm_num) (by norm_num) cW_54 cV_51
    (by norm_num)
lemma cU_54 : (U 54).card = 462 :=
  E2v 54 52 98 364 462 (by norm_num) (by norm_num) cV_54 cU_52
    (by norm_num)
lemma cT_54 : (T 54).card = 3295 :=
  E1v 54 53 462 2833 3295 (by norm_num) (by norm_num) cU_54 cT_53
    (by norm_num)
lemma cY_55 : (Y 55).card = 6 :=
  E5v 55 50 1 5 6 (by norm_num) (by norm_num) cZ_55 cY_50
    (by norm_num)
lemma cW_55 : (W 55).card = 25 :=
  E4v 55 51 6 19 25 (by norm_num) (by norm_num) cY_55 cW_51
    (by norm_num)
lemma cV_55 : (V 55).card = 105 :=
  E3v 55 52 25 80 105 (by norm_num) (by norm_num) cW_55 cV_52
    (by norm_num)
lemma cU_55 : (U 55).card = 513 :=
  E2v 55 53 105 408 513 (by norm_num) (by norm_num) cV_55 cU_53
    (by norm_num)
lemma cT_55 : (T 55).card = 3808 :=
  E1v 55 54 513 3295 3808 (by norm_num) (by norm_num) cU_55 cT_54
    (by norm_num)
lemma cZ_56 : (Z 56).card = 2 :=
  E6v 56 50 1 1 2 (by norm_num) (by norm_num) cQ_56 cZ_50
    (by norm_num)
lemma cY_56 : (Y 56).card = 7 :=
  E5v 56 51 2 5 7 (by norm_num) (by norm_num) cZ_56 cY_51
    (by norm_num)
lemma cW_56 : (W 56).card = 27 :=
  E4v 56 52 7 20 27 (by norm_num) (by norm_num) cY_56 cW_52
    (by norm_num)
lemma cV_56 : (V 56).card = 116 :=
  E3v 56 53 27 89 116 (by norm_num) (by norm_num) cW_56 cV_53
    (by norm_num)
lemma cU_56 : (U 56).card = 578 :=
  E2v 56 54 116 462 578 (by norm_num) (by norm_num) cV_56 cU_54
    (by norm_num)
lemma cT_56 : (T 56).card = 4386 :=
  E1v 56 55 578 3808 4386 (by norm_num) (by norm_num) cU_56 cT_55
    (by norm_num)
lemma cQ_57 : (Q 57).card = 0 :=
  E7v 57 50 0 (by norm_num) (by norm_num) cQ_50
lemma cZ_57 : (Z 57).card = 1 :=
  E6v 57 51 0 1 1 (by norm_num) (by norm_num) cQ_57 cZ_51
    (by norm_num)
lemma cY_57 : (Y 57).card = 6 :=
  E5v 57 52 1 5 6 (by norm_num) (by norm_num) cZ_57 cY_52
    (by norm_num)
lemma cW_57 : (W 57).card = 27 :=
  E4v 57 53 6 21 27 (by norm_num) (by norm_num) cY_57 cW_53
    (by norm_num)
lemma cV_57 : (V 57).card = 125 :=
  E3v 57 54 27 98 125 (by norm_num) (by norm_num) cW_57 cV_54
    (by norm_num)
lemma cU_57 : (U 57).card = 638 :=
  E2v 57 55 125 513 638 (by norm_num) (by norm_num) cV_57 cU_55
    (by norm_num)
lemma cT_57 : (T 57).card = 5024 :=
  E1v 57 56 638 4386 5024 (by norm_num) (by norm_num) cU_57 cT_56
    (by norm_num)
lemma cQ_58 : (Q 58).card = 0 :=
  E7v 58 51 0 (by norm_num) (by norm_num) cQ_51
lemma cZ_58 : (Z 58).card = 1 :=
  E6v 58 52 0 1 1 (by norm_num) (by norm_num) cQ_58 cZ_52
    (by norm_num)
lemma cY_58 : (Y 58).card = 6 :=
  E5v 58 53 1 5 6 (by norm_num) (by norm_num) cZ_58 cY_53
    (by norm_num)
lemma cW_58 : (W 58).card = 30 :=
  E4v 58 54 6 24 30 (by norm_num) (by norm_num) cY_58 cW_54
    (by norm_num)
lemma cV_58 : (V 58).card = 135 :=
  E3v 58 55 30 105 135 (by norm_num) (by norm_num) cW_58 cV_55
    (by norm_num)
lemma cU_58 : (U 58).card = 713 :=
  E2v 58 56 135 578 713 (by norm_num) (by norm_num) cV_58 cU_56
    (by norm_num)
lemma cT_58 : (T 58).card = 5737 :=
  E1v 58 57 713 5024 5737 (by norm_num) (by norm_num) cU_58 cT_57
    (by norm_num)
lemma cQ_59 : (Q 59).card = 0 :=
  E7v 59 52 0 (by norm_num) (by norm_num) cQ_52
lemma cZ_59 : (Z 59).card = 1 :=
  E6v 59 53 0 1 1 (by norm_num) (by norm_num) cQ_59 cZ_53
    (by norm_num)
lemma cY_59 : (Y 59).card = 6 :=
  E5v 59 54 1 5 6 (by norm_num) (by norm_num) cZ_59 cY_54
    (by norm_num)
lemma cW_59 : (W 59).card = 31 :=
  E4v 59 55 6 25 31 (by norm_num) (by norm_num) cY_59 cW_55
    (by norm_num)
lemma cV_59 : (V 59).card = 147 :=
  E3v 59 56 31 116 147 (by norm_num) (by norm_num) cW_59 cV_56
    (by norm_num)
lemma cU_59 : (U 59).card = 785 :=
  E2v 59 57 147 638 785 (by norm_num) (by norm_num) cV_59 cU_57
    (by norm_num)
lemma cT_59 : (T 59).card = 6522 :=
  E1v 59 58 785 5737 6522 (by norm_num) (by norm_num) cU_59 cT_58
    (by norm_num)
lemma cQ_60 : (Q 60).card = 0 :=
  E7v 60 53 0 (by norm_num) (by norm_num) cQ_53
lemma cZ_60 : (Z 60).card = 1 :=
  E6v 60 54 0 1 1 (by norm_num) (by norm_num) cQ_60 cZ_54
    (by norm_num)
lemma cY_60 : (Y 60).card = 7 :=
  E5v 60 55 1 6 7 (by norm_num) (by norm_num) cZ_60 cY_55
    (by norm_num)
lemma cW_60 : (W 60).card = 34 :=
  E4v 60 56 7 27 34 (by norm_num) (by norm_num) cY_60 cW_56
    (by norm_num)
lemma cV_60 : (V 60).card = 159 :=
  E3v 60 57 34 125 159 (by norm_num) (by norm_num) cW_60 cV_57
    (by norm_num)
lemma cU_60 : (U 60).card = 872 :=
  E2v 60 58 159 713 872 (by norm_num) (by norm_num) cV_60 cU_58
    (by norm_num)
lemma cT_60 : (T 60).card = 7394 :=
  E1v 60 59 872 6522 7394 (by norm_num) (by norm_num) cU_60 cT_59
    (by norm_num)
lemma cQ_61 : (Q 61).card = 0 :=
  E7v 61 54 0 (by norm_num) (by norm_num) cQ_54
lemma cZ_61 : (Z 61).card = 1 :=
  E6v 61 55 0 1 1 (by norm_num) (by norm_num) cQ_61 cZ_55
    (by norm_num)
lemma cY_61 : (Y 61).card = 8 :=
  E5v 61 56 1 7 8 (by norm_num) (by norm_num) cZ_61 cY_56
    (by norm_num)
lemma cW_61 : (W 61).card = 35 :=
  E4v 61 57 8 27 35 (by norm_num) (by norm_num) cY_61 cW_57
    (by norm_num)
lemma cV_61 : (V 61).card = 170 :=
  E3v 61 58 35 135 170 (by norm_num) (by norm_num) cW_61 cV_58
    (by norm_num)
lemma cU_61 : (U 61).card = 955 :=
  E2v 61 59 170 785 955 (by norm_num) (by norm_num) cV_61 cU_59
    (by norm_num)
lemma cT_61 : (T 61).card = 8349 :=
  E1v 61 60 955 7394 8349 (by norm_num) (by norm_num) cU_61 cT_60
    (by norm_num)
lemma cQ_62 : (Q 62).card = 0 :=
  E7v 62 55 0 (by norm_num) (by norm_num) cQ_55
lemma cZ_62 : (Z 62).card = 2 :=
  E6v 62 56 0 2 2 (by norm_num) (by norm_num) cQ_62 cZ_56
    (by norm_num)
lemma cY_62 : (Y 62).card = 8 :=
  E5v 62 57 2 6 8 (by norm_num) (by norm_num) cZ_62 cY_57
    (by norm_num)
lemma cW_62 : (W 62).card = 38 :=
  E4v 62 58 8 30 38 (by norm_num) (by norm_num) cY_62 cW_58
    (by norm_num)
lemma cV_62 : (V 62).card = 185 :=
  E3v 62 59 38 147 185 (by norm_num) (by norm_num) cW_62 cV_59
    (by norm_num)
lemma cU_62 : (U 62).card = 1057 :=
  E2v 62 60 185 872 1057 (by norm_num) (by norm_num) cV_62 cU_60
    (by norm_num)
lemma cT_62 : (T 62).card = 9406 :=
  E1v 62 61 1057 8349 9406 (by norm_num) (by norm_num) cU_62 cT_61
    (by norm_num)
lemma cQ_63 : (Q 63).card = 1 :=
  E7v 63 56 1 (by norm_num) (by norm_num) cQ_56
lemma cZ_63 : (Z 63).card = 2 :=
  E6v 63 57 1 1 2 (by norm_num) (by norm_num) cQ_63 cZ_57
    (by norm_num)
lemma cY_63 : (Y 63).card = 8 :=
  E5v 63 58 2 6 8 (by norm_num) (by norm_num) cZ_63 cY_58
    (by norm_num)
lemma cW_63 : (W 63).card = 39 :=
  E4v 63 59 8 31 39 (by norm_num) (by norm_num) cY_63 cW_59
    (by norm_num)
lemma cV_63 : (V 63).card = 198 :=
  E3v 63 60 39 159 198 (by norm_num) (by norm_num) cW_63 cV_60
    (by norm_num)
lemma cU_63 : (U 63).card = 1153 :=
  E2v 63 61 198 955 1153 (by norm_num) (by norm_num) cV_63 cU_61
    (by norm_num)
lemma cT_63 : (T 63).card = 10559 :=
  E1v 63 62 1153 9406 10559 (by norm_num) (by norm_num) cU_63 cT_62
    (by norm_num)
lemma cQ_64 : (Q 64).card = 0 :=
  E7v 64 57 0 (by norm_num) (by norm_num) cQ_57
lemma cZ_64 : (Z 64).card = 1 :=
  E6v 64 58 0 1 1 (by norm_num) (by norm_num) cQ_64 cZ_58
    (by norm_num)
lemma cY_64 : (Y 64).card = 7 :=
  E5v 64 59 1 6 7 (by norm_num) (by norm_num) cZ_64 cY_59
    (by norm_num)
lemma cW_64 : (W 64).card = 41 :=
  E4v 64 60 7 34 41 (by norm_num) (by norm_num) cY_64 cW_60
    (by norm_num)
lemma cV_64 : (V 64).card = 211 :=
  E3v 64 61 41 170 211 (by norm_num) (by norm_num) cW_64 cV_61
    (by norm_num)
lemma cU_64 : (U 64).card = 1268 :=
  E2v 64 62 211 1057 1268 (by norm_num) (by norm_num) cV_64 cU_62
    (by norm_num)
lemma cT_64 : (T 64).card = 11827 :=
  E1v 64 63 1268 10559 11827 (by norm_num) (by norm_num) cU_64 cT_63
    (by norm_num)
lemma cQ_65 : (Q 65).card = 0 :=
  E7v 65 58 0 (by norm_num) (by norm_num) cQ_58
lemma cZ_65 : (Z 65).card = 1 :=
  E6v 65 59 0 1 1 (by norm_num) (by norm_num) cQ_65 cZ_59
    (by norm_num)
lemma cY_65 : (Y 65).card = 8 :=
  E5v 65 60 1 7 8 (by norm_num) (by norm_num) cZ_65 cY_60
    (by norm_num)
lemma cW_65 : (W 65).card = 43 :=
  E4v 65 61 8 35 43 (by norm_num) (by norm_num) cY_65 cW_61
    (by norm_num)
lemma cV_65 : (V 65).card = 228 :=
  E3v 65 62 43 185 228 (by norm_num) (by norm_num) cW_65 cV_62
    (by norm_num)
lemma cU_65 : (U 65).card = 1381 :=
  E2v 65 63 228 1153 1381 (by norm_num) (by norm_num) cV_65 cU_63
    (by norm_num)
lemma cT_65 : (T 65).card = 13208 :=
  E1v 65 64 1381 11827 13208 (by norm_num) (by norm_num) cU_65 cT_64
    (by norm_num)
lemma cQ_66 : (Q 66).card = 0 :=
  E7v 66 59 0 (by norm_num) (by norm_num) cQ_59
lemma cZ_66 : (Z 66).card = 1 :=
  E6v 66 60 0 1 1 (by norm_num) (by norm_num) cQ_66 cZ_60
    (by norm_num)
lemma cY_66 : (Y 66).card = 9 :=
  E5v 66 61 1 8 9 (by norm_num) (by norm_num) cZ_66 cY_61
    (by norm_num)
lemma cW_66 : (W 66).card = 47 :=
  E4v 66 62 9 38 47 (by norm_num) (by norm_num) cY_66 cW_62
    (by norm_num)
lemma cV_66 : (V 66).card = 245 :=
  E3v 66 63 47 198 245 (by norm_num) (by norm_num) cW_66 cV_63
    (by norm_num)
lemma cU_66 : (U 66).card = 1513 :=
  E2v 66 64 245 1268 1513 (by norm_num) (by norm_num) cV_66 cU_64
    (by norm_num)
lemma cT_66 : (T 66).card = 14721 :=
  E1v 66 65 1513 13208 14721 (by norm_num) (by norm_num) cU_66 cT_65
    (by norm_num)
lemma cQ_67 : (Q 67).card = 0 :=
  E7v 67 60 0 (by norm_num) (by norm_num) cQ_60
lemma cZ_67 : (Z 67).card = 1 :=
  E6v 67 61 0 1 1 (by norm_num) (by norm_num) cQ_67 cZ_61
    (by norm_num)
lemma cY_67 : (Y 67).card = 9 :=
  E5v 67 62 1 8 9 (by norm_num) (by norm_num) cZ_67 cY_62
    (by norm_num)
lemma cW_67 : (W 67).card = 48 :=
  E4v 67 63 9 39 48 (by norm_num) (by norm_num) cY_67 cW_63
    (by norm_num)
lemma cV_67 : (V 67).card = 259 :=
  E3v 67 64 48 211 259 (by norm_num) (by norm_num) cW_67 cV_64
    (by norm_num)
lemma cU_67 : (U 67).card = 1640 :=
  E2v 67 65 259 1381 1640 (by norm_num) (by norm_num) cV_67 cU_65
    (by norm_num)
lemma cT_67 : (T 67).card = 16361 :=
  E1v 67 66 1640 14721 16361 (by norm_num) (by norm_num) cU_67 cT_66
    (by norm_num)
lemma cQ_68 : (Q 68).card = 0 :=
  E7v 68 61 0 (by norm_num) (by norm_num) cQ_61
lemma cZ_68 : (Z 68).card = 2 :=
  E6v 68 62 0 2 2 (by norm_num) (by norm_num) cQ_68 cZ_62
    (by norm_num)
lemma cY_68 : (Y 68).card = 10 :=
  E5v 68 63 2 8 10 (by norm_num) (by norm_num) cZ_68 cY_63
    (by norm_num)
lemma cW_68 : (W 68).card = 51 :=
  E4v 68 64 10 41 51 (by norm_num) (by norm_num) cY_68 cW_64
    (by norm_num)
lemma cV_68 : (V 68).card = 279 :=
  E3v 68 65 51 228 279 (by norm_num) (by norm_num) cW_68 cV_65
    (by norm_num)
lemma cU_68 : (U 68).card = 1792 :=
  E2v 68 66 279 1513 1792 (by norm_num) (by norm_num) cV_68 cU_66
    (by norm_num)
lemma cT_68 : (T 68).card = 18153 :=
  E1v 68 67 1792 16361 18153 (by norm_num) (by norm_num) cU_68 cT_67
    (by norm_num)
lemma cQ_69 : (Q 69).card = 0 :=
  E7v 69 62 0 (by norm_num) (by norm_num) cQ_62
lemma cZ_69 : (Z 69).card = 2 :=
  E6v 69 63 0 2 2 (by norm_num) (by norm_num) cQ_69 cZ_63
    (by norm_num)
lemma cY_69 : (Y 69).card = 9 :=
  E5v 69 64 2 7 9 (by norm_num) (by norm_num) cZ_69 cY_64
    (by norm_num)
lemma cW_69 : (W 69).card = 52 :=
  E4v 69 65 9 43 52 (by norm_num) (by norm_num) cY_69 cW_65
    (by norm_num)
lemma cV_69 : (V 69).card = 297 :=
  E3v 69 66 52 245 297 (by norm_num) (by norm_num) cW_69 cV_66
    (by norm_num)
lemma cU_69 : (U 69).card = 1937 :=
  E2v 69 67 297 1640 1937 (by norm_num) (by norm_num) cV_69 cU_67
    (by norm_num)
lemma cT_69 : (T 69).card = 20090 :=
  E1v 69 68 1937 18153 20090 (by norm_num) (by norm_num) cU_69 cT_68
    (by norm_num)
lemma cQ_70 : (Q 70).card = 1 :=
  E7v 70 63 1 (by norm_num) (by norm_num) cQ_63
lemma cZ_70 : (Z 70).card = 2 :=
  E6v 70 64 1 1 2 (by norm_num) (by norm_num) cQ_70 cZ_64
    (by norm_num)
lemma cY_70 : (Y 70).card = 10 :=
  E5v 70 65 2 8 10 (by norm_num) (by norm_num) cZ_70 cY_65
    (by norm_num)
lemma cW_70 : (W 70).card = 57 :=
  E4v 70 66 10 47 57 (by norm_num) (by norm_num) cY_70 cW_66
    (by norm_num)
lemma cV_70 : (V 70).card = 316 :=
  E3v 70 67 57 259 316 (by norm_num) (by norm_num) cW_70 cV_67
    (by norm_num)
lemma cU_70 : (U 70).card = 2108 :=
  E2v 70 68 316 1792 2108 (by norm_num) (by norm_num) cV_70 cU_68
    (by norm_num)
lemma cT_70 : (T 70).card = 22198 :=
  E1v 70 69 2108 20090 22198 (by norm_num) (by norm_num) cU_70 cT_69
    (by norm_num)
lemma cQ_71 : (Q 71).card = 0 :=
  E7v 71 64 0 (by norm_num) (by norm_num) cQ_64
lemma cZ_71 : (Z 71).card = 1 :=
  E6v 71 65 0 1 1 (by norm_num) (by norm_num) cQ_71 cZ_65
    (by norm_num)
lemma cY_71 : (Y 71).card = 10 :=
  E5v 71 66 1 9 10 (by norm_num) (by norm_num) cZ_71 cY_66
    (by norm_num)
lemma cW_71 : (W 71).card = 58 :=
  E4v 71 67 10 48 58 (by norm_num) (by norm_num) cY_71 cW_67
    (by norm_num)
lemma cV_71 : (V 71).card = 337 :=
  E3v 71 68 58 279 337 (by norm_num) (by norm_num) cW_71 cV_68
    (by norm_num)
lemma cU_71 : (U 71).card = 2274 :=
  E2v 71 69 337 1937 2274 (by norm_num) (by norm_num) cV_71 cU_69
    (by norm_num)
lemma cT_71 : (T 71).card = 24472 :=
  E1v 71 70 2274 22198 24472 (by norm_num) (by norm_num) cU_71 cT_70
    (by norm_num)
lemma cQ_72 : (Q 72).card = 0 :=
  E7v 72 65 0 (by norm_num) (by norm_num) cQ_65
lemma cZ_72 : (Z 72).card = 1 :=
  E6v 72 66 0 1 1 (by norm_num) (by norm_num) cQ_72 cZ_66
    (by norm_num)
lemma cY_72 : (Y 72).card = 10 :=
  E5v 72 67 1 9 10 (by norm_num) (by norm_num) cZ_72 cY_67
    (by norm_num)
lemma cW_72 : (W 72).card = 61 :=
  E4v 72 68 10 51 61 (by norm_num) (by norm_num) cY_72 cW_68
    (by norm_num)
lemma cV_72 : (V 72).card = 358 :=
  E3v 72 69 61 297 358 (by norm_num) (by norm_num) cW_72 cV_69
    (by norm_num)
lemma cU_72 : (U 72).card = 2466 :=
  E2v 72 70 358 2108 2466 (by norm_num) (by norm_num) cV_72 cU_70
    (by norm_num)
lemma cT_72 : (T 72).card = 26938 :=
  E1v 72 71 2466 24472 26938 (by norm_num) (by norm_num) cU_72 cT_71
    (by norm_num)
lemma cQ_73 : (Q 73).card = 0 :=
  E7v 73 66 0 (by norm_num) (by norm_num) cQ_66
lemma cZ_73 : (Z 73).card = 1 :=
  E6v 73 67 0 1 1 (by norm_num) (by norm_num) cQ_73 cZ_67
    (by norm_num)
lemma cY_73 : (Y 73).card = 11 :=
  E5v 73 68 1 10 11 (by norm_num) (by norm_num) cZ_73 cY_68
    (by norm_num)
lemma cW_73 : (W 73).card = 63 :=
  E4v 73 69 11 52 63 (by norm_num) (by norm_num) cY_73 cW_69
    (by norm_num)
lemma cV_73 : (V 73).card = 379 :=
  E3v 73 70 63 316 379 (by norm_num) (by norm_num) cW_73 cV_70
    (by norm_num)
lemma cU_73 : (U 73).card = 2653 :=
  E2v 73 71 379 2274 2653 (by norm_num) (by norm_num) cV_73 cU_71
    (by norm_num)
lemma cT_73 : (T 73).card = 29591 :=
  E1v 73 72 2653 26938 29591 (by norm_num) (by norm_num) cU_73 cT_72
    (by norm_num)
lemma cQ_74 : (Q 74).card = 0 :=
  E7v 74 67 0 (by norm_num) (by norm_num) cQ_67
lemma cZ_74 : (Z 74).card = 2 :=
  E6v 74 68 0 2 2 (by norm_num) (by norm_num) cQ_74 cZ_68
    (by norm_num)
lemma cY_74 : (Y 74).card = 11 :=
  E5v 74 69 2 9 11 (by norm_num) (by norm_num) cZ_74 cY_69
    (by norm_num)
lemma cW_74 : (W 74).card = 68 :=
  E4v 74 70 11 57 68 (by norm_num) (by norm_num) cY_74 cW_70
    (by norm_num)
lemma cV_74 : (V 74).card = 405 :=
  E3v 74 71 68 337 405 (by norm_num) (by norm_num) cW_74 cV_71
    (by norm_num)
lemma cU_74 : (U 74).card = 2871 :=
  E2v 74 72 405 2466 2871 (by norm_num) (by norm_num) cV_74 cU_72
    (by norm_num)
lemma cT_74 : (T 74).card = 32462 :=
  E1v 74 73 2871 29591 32462 (by norm_num) (by norm_num) cU_74 cT_73
    (by norm_num)
lemma cQ_75 : (Q 75).card = 0 :=
  E7v 75 68 0 (by norm_num) (by norm_num) cQ_68
lemma cZ_75 : (Z 75).card = 2 :=
  E6v 75 69 0 2 2 (by norm_num) (by norm_num) cQ_75 cZ_69
    (by norm_num)
lemma cY_75 : (Y 75).card = 12 :=
  E5v 75 70 2 10 12 (by norm_num) (by norm_num) cZ_75 cY_70
    (by norm_num)
lemma cW_75 : (W 75).card = 70 :=
  E4v 75 71 12 58 70 (by norm_num) (by norm_num) cY_75 cW_71
    (by norm_num)
lemma cV_75 : (V 75).card = 428 :=
  E3v 75 72 70 358 428 (by norm_num) (by norm_num) cW_75 cV_72
    (by norm_num)
lemma cU_75 : (U 75).card = 3081 :=
  E2v 75 73 428 2653 3081 (by norm_num) (by norm_num) cV_75 cU_73
    (by norm_num)
lemma cT_75 : (T 75).card = 35543 :=
  E1v 75 74 3081 32462 35543 (by norm_num) (by norm_num) cU_75 cT_74
    (by norm_num)
lemma cQ_76 : (Q 76).card = 0 :=
  E7v 76 69 0 (by norm_num) (by norm_num) cQ_69
lemma cZ_76 : (Z 76).card = 2 :=
  E6v 76 70 0 2 2 (by norm_num) (by norm_num) cQ_76 cZ_70
    (by norm_num)
lemma cY_76 : (Y 76).card = 12 :=
  E5v 76 71 2 10 12 (by norm_num) (by norm_num) cZ_76 cY_71
    (by norm_num)
lemma cW_76 : (W 76).card = 73 :=
  E4v 76 72 12 61 73 (by norm_num) (by norm_num) cY_76 cW_72
    (by norm_num)
lemma cV_76 : (V 76).card = 452 :=
  E3v 76 73 73 379 452 (by norm_num) (by norm_num) cW_76 cV_73
    (by norm_num)
lemma cU_76 : (U 76).card = 3323 :=
  E2v 76 74 452 2871 3323 (by norm_num) (by norm_num) cV_76 cU_74
    (by norm_num)
lemma cT_76 : (T 76).card = 38866 :=
  E1v 76 75 3323 35543 38866 (by norm_num) (by norm_num) cU_76 cT_75
    (by norm_num)
lemma cQ_77 : (Q 77).card = 1 :=
  E7v 77 70 1 (by norm_num) (by norm_num) cQ_70
lemma cZ_77 : (Z 77).card = 2 :=
  E6v 77 71 1 1 2 (by norm_num) (by norm_num) cQ_77 cZ_71
    (by norm_num)
lemma cY_77 : (Y 77).card = 12 :=
  E5v 77 72 2 10 12 (by norm_num) (by norm_num) cZ_77 cY_72
    (by norm_num)
lemma cW_77 : (W 77).card = 75 :=
  E4v 77 73 12 63 75 (by norm_num) (by norm_num) cY_77 cW_73
    (by norm_num)
lemma cV_77 : (V 77).card = 480 :=
  E3v 77 74 75 405 480 (by norm_num) (by norm_num) cW_77 cV_74
    (by norm_num)
lemma cU_77 : (U 77).card = 3561 :=
  E2v 77 75 480 3081 3561 (by norm_num) (by norm_num) cV_77 cU_75
    (by norm_num)
lemma cT_77 : (T 77).card = 42427 :=
  E1v 77 76 3561 38866 42427 (by norm_num) (by norm_num) cU_77 cT_76
    (by norm_num)

lemma v0 : a 0 = 0 := (a_eq 0).trans cT_0
lemma v1 : a 1 = 0 := (a_eq 1).trans cT_1
lemma v2 : a 2 = 0 := (a_eq 2).trans cT_2
lemma v3 : a 3 = 0 := (a_eq 3).trans cT_3
lemma v4 : a 4 = 0 := (a_eq 4).trans cT_4
lemma v5 : a 5 = 0 := (a_eq 5).trans cT_5
lemma v6 : a 6 = 0 := (a_eq 6).trans cT_6
lemma v7 : a 7 = 0 := (a_eq 7).trans cT_7
lemma v8 : a 8 = 0 := (a_eq 8).trans cT_8
lemma v9 : a 9 = 0 := (a_eq 9).trans cT_9
lemma v10 : a 10 = 0 := (a_eq 10).trans cT_10
lemma v11 : a 11 = 0 := (a_eq 11).trans cT_11
lemma v12 : a 12 = 0 := (a_eq 12).trans cT_12
lemma v13 : a 13 = 0 := (a_eq 13).trans cT_13
lemma v14 : a 14 = 0 := (a_eq 14).trans cT_14
lemma v15 : a 15 = 0 := (a_eq 15).trans cT_15
lemma v16 : a 16 = 0 := (a_eq 16).trans cT_16
lemma v17 : a 17 = 0 := (a_eq 17).trans cT_17
lemma v18 : a 18 = 0 := (a_eq 18).trans cT_18
lemma v19 : a 19 = 0 := (a_eq 19).trans cT_19
lemma v20 : a 20 = 0 := (a_eq 20).trans cT_20
lemma v21 : a 21 = 0 := (a_eq 21).trans cT_21
lemma v22 : a 22 = 0 := (a_eq 22).trans cT_22
lemma v23 : a 23 = 0 := (a_eq 23).trans cT_23
lemma v24 : a 24 = 0 := (a_eq 24).trans cT_24
lemma v25 : a 25 = 0 := (a_eq 25).trans cT_25
lemma v26 : a 26 = 0 := (a_eq 26).trans cT_26
lemma v27 : a 27 = 0 := (a_eq 27).trans cT_27
lemma v28 : a 28 = 0 := (a_eq 28).trans cT_28
lemma v29 : a 29 = 0 := (a_eq 29).trans cT_29
lemma v30 : a 30 = 0 := (a_eq 30).trans cT_30
lemma v31 : a 31 = 0 := (a_eq 31).trans cT_31
lemma v32 : a 32 = 0 := (a_eq 32).trans cT_32
lemma v33 : a 33 = 0 := (a_eq 33).trans cT_33
lemma v34 : a 34 = 0 := (a_eq 34).trans cT_34
lemma v35 : a 35 = 1 := (a_eq 35).trans cT_35
lemma v36 : a 36 = 7 := (a_eq 36).trans cT_36
lemma v37 : a 37 = 22 := (a_eq 37).trans cT_37
lemma v38 : a 38 = 48 := (a_eq 38).trans cT_38
lemma v39 : a 39 = 88 := (a_eq 39).trans cT_39
lemma v40 : a 40 = 140 := (a_eq 40).trans cT_40
lemma v41 : a 41 = 207 := (a_eq 41).trans cT_41
lemma v42 : a 42 = 291 := (a_eq 42).trans cT_42
lemma v43 : a 43 = 389 := (a_eq 43).trans cT_43
lemma v44 : a 44 = 508 := (a_eq 44).trans cT_44
lemma v45 : a 45 = 646 := (a_eq 45).trans cT_45
lemma v46 : a 46 = 809 := (a_eq 46).trans cT_46
lemma v47 : a 47 = 995 := (a_eq 47).trans cT_47
lemma v48 : a 48 = 1212 := (a_eq 48).trans cT_48
lemma v49 : a 49 = 1457 := (a_eq 49).trans cT_49
lemma v50 : a 50 = 1742 := (a_eq 50).trans cT_50
lemma v51 : a 51 = 2061 := (a_eq 51).trans cT_51
lemma v52 : a 52 = 2425 := (a_eq 52).trans cT_52
lemma v53 : a 53 = 2833 := (a_eq 53).trans cT_53
lemma v54 : a 54 = 3295 := (a_eq 54).trans cT_54
lemma v55 : a 55 = 3808 := (a_eq 55).trans cT_55
lemma v56 : a 56 = 4386 := (a_eq 56).trans cT_56
lemma v57 : a 57 = 5024 := (a_eq 57).trans cT_57
lemma v58 : a 58 = 5737 := (a_eq 58).trans cT_58
lemma v59 : a 59 = 6522 := (a_eq 59).trans cT_59
lemma v60 : a 60 = 7394 := (a_eq 60).trans cT_60
lemma v61 : a 61 = 8349 := (a_eq 61).trans cT_61
lemma v62 : a 62 = 9406 := (a_eq 62).trans cT_62
lemma v63 : a 63 = 10559 := (a_eq 63).trans cT_63
lemma v64 : a 64 = 11827 := (a_eq 64).trans cT_64
lemma v65 : a 65 = 13208 := (a_eq 65).trans cT_65
lemma v66 : a 66 = 14721 := (a_eq 66).trans cT_66
lemma v67 : a 67 = 16361 := (a_eq 67).trans cT_67
lemma v68 : a 68 = 18153 := (a_eq 68).trans cT_68
lemma v69 : a 69 = 20090 := (a_eq 69).trans cT_69
lemma v70 : a 70 = 22198 := (a_eq 70).trans cT_70
lemma v71 : a 71 = 24472 := (a_eq 71).trans cT_71
lemma v72 : a 72 = 26938 := (a_eq 72).trans cT_72
lemma v73 : a 73 = 29591 := (a_eq 73).trans cT_73
lemma v74 : a 74 = 32462 := (a_eq 74).trans cT_74
lemma v75 : a 75 = 35543 := (a_eq 75).trans cT_75
lemma v76 : a 76 = 38866 := (a_eq 76).trans cT_76
lemma v77 : a 77 = 42427 := (a_eq 77).trans cT_77

/-- Controls: the entry's first 43 listed terms a(35), ..., a(77), from the definition. -/
lemma controls :
    a 35 = 1 ∧ a 36 = 7 ∧ a 37 = 22 ∧ a 38 = 48 ∧ a 39 = 88 ∧ a 40 = 140 ∧ a 41 = 207 ∧
    a 42 = 291 ∧ a 43 = 389 ∧ a 44 = 508 ∧ a 45 = 646 ∧ a 46 = 809 ∧ a 47 = 995 ∧ a 48 = 1212 ∧
    a 49 = 1457 ∧ a 50 = 1742 ∧ a 51 = 2061 ∧ a 52 = 2425 ∧ a 53 = 2833 ∧ a 54 = 3295 ∧
    a 55 = 3808 ∧ a 56 = 4386 ∧ a 57 = 5024 ∧ a 58 = 5737 ∧ a 59 = 6522 ∧ a 60 = 7394 ∧
    a 61 = 8349 ∧ a 62 = 9406 ∧ a 63 = 10559 ∧ a 64 = 11827 ∧ a 65 = 13208 ∧ a 66 = 14721 ∧
    a 67 = 16361 ∧ a 68 = 18153 ∧ a 69 = 20090 ∧ a 70 = 22198 ∧ a 71 = 24472 ∧ a 72 = 26938 ∧
    a 73 = 29591 ∧ a 74 = 32462 ∧ a 75 = 35543 ∧ a 76 = 38866 ∧ a 77 = 42427 :=
  ⟨v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53,
    v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72,
    v73, v74, v75, v76, v77⟩

/-- Controls: the definition gives a(n) = 0 below the entry's offset 35. -/
lemma controls_zero : ∀ n, n < 35 → a n = 0 := by
  intro n hn
  interval_cases n <;> simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20,
    v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34]

/-- the denominator of the g.f. times a series, expanded -/
noncomputable def L (s : PowerSeries ℚ) : PowerSeries ℚ :=
  -s + s * PowerSeries.X ^ 1 + s * PowerSeries.X ^ 2 - s * PowerSeries.X ^ 5
    - s * PowerSeries.X ^ 7 - s * PowerSeries.X ^ 8 + s * PowerSeries.X ^ 10
    + s * PowerSeries.X ^ 11 + (2 : ℕ) • (s * PowerSeries.X ^ 12)
    - (2 : ℕ) • (s * PowerSeries.X ^ 16) - s * PowerSeries.X ^ 17 - s * PowerSeries.X ^ 18
    + s * PowerSeries.X ^ 20 + s * PowerSeries.X ^ 21 + s * PowerSeries.X ^ 23
    - s * PowerSeries.X ^ 26 - s * PowerSeries.X ^ 27 + s * PowerSeries.X ^ 28

/-- the numerator of the g.f., expanded -/
noncomputable def R : PowerSeries ℚ :=
  -PowerSeries.X ^ 35 - (6 : ℕ) • PowerSeries.X ^ 36 - (14 : ℕ) • PowerSeries.X ^ 37
    - (19 : ℕ) • PowerSeries.X ^ 38 - (18 : ℕ) • PowerSeries.X ^ 39 - (5 : ℕ) • PowerSeries.X ^ 40
    + (14 : ℕ) • PowerSeries.X ^ 41 + (33 : ℕ) • PowerSeries.X ^ 42
    + (53 : ℕ) • PowerSeries.X ^ 43 + (55 : ℕ) • PowerSeries.X ^ 44
    + (42 : ℕ) • PowerSeries.X ^ 45 + (10 : ℕ) • PowerSeries.X ^ 46
    - (28 : ℕ) • PowerSeries.X ^ 47 - (60 : ℕ) • PowerSeries.X ^ 48
    - (76 : ℕ) • PowerSeries.X ^ 49 - (75 : ℕ) • PowerSeries.X ^ 50
    - (47 : ℕ) • PowerSeries.X ^ 51 - (8 : ℕ) • PowerSeries.X ^ 52 + (28 : ℕ) • PowerSeries.X ^ 53
    + (56 : ℕ) • PowerSeries.X ^ 54 + (58 : ℕ) • PowerSeries.X ^ 55
    + (50 : ℕ) • PowerSeries.X ^ 56 + (29 : ℕ) • PowerSeries.X ^ 57 + (4 : ℕ) • PowerSeries.X ^ 58
    - (16 : ℕ) • PowerSeries.X ^ 59 - (24 : ℕ) • PowerSeries.X ^ 60
    - (25 : ℕ) • PowerSeries.X ^ 61 - (14 : ℕ) • PowerSeries.X ^ 62 - (8 : ℕ) • PowerSeries.X ^ 63
    - (3 : ℕ) • PowerSeries.X ^ 64 + (2 : ℕ) • PowerSeries.X ^ 65 + PowerSeries.X ^ 66
    + (4 : ℕ) • PowerSeries.X ^ 67 + (2 : ℕ) • PowerSeries.X ^ 68 + (2 : ℕ) • PowerSeries.X ^ 69
    + (2 : ℕ) • PowerSeries.X ^ 70 + (2 : ℕ) • PowerSeries.X ^ 71 - PowerSeries.X ^ 77

lemma hL (s : PowerSeries ℚ) : s *
      (PowerSeries.X ^ 28 - PowerSeries.X ^ 27 - PowerSeries.X ^ 26 + PowerSeries.X ^ 23
        + PowerSeries.X ^ 21 + PowerSeries.X ^ 20 - PowerSeries.X ^ 18 - PowerSeries.X ^ 17
        - 2 * PowerSeries.X ^ 16 + 2 * PowerSeries.X ^ 12 + PowerSeries.X ^ 11
        + PowerSeries.X ^ 10 - PowerSeries.X ^ 8 - PowerSeries.X ^ 7 - PowerSeries.X ^ 5
        + PowerSeries.X ^ 2 + PowerSeries.X - 1) = L s := by
  unfold L
  ring

lemma hR : (PowerSeries.X : PowerSeries ℚ) ^ 35 *
        (-PowerSeries.X ^ 42 + 2 * PowerSeries.X ^ 36 + 2 * PowerSeries.X ^ 35
          + 2 * PowerSeries.X ^ 34 + 2 * PowerSeries.X ^ 33 + 4 * PowerSeries.X ^ 32
          + PowerSeries.X ^ 31 + 2 * PowerSeries.X ^ 30 - 3 * PowerSeries.X ^ 29
          - 8 * PowerSeries.X ^ 28 - 14 * PowerSeries.X ^ 27 - 25 * PowerSeries.X ^ 26
          - 24 * PowerSeries.X ^ 25 - 16 * PowerSeries.X ^ 24 + 4 * PowerSeries.X ^ 23
          + 29 * PowerSeries.X ^ 22 + 50 * PowerSeries.X ^ 21 + 58 * PowerSeries.X ^ 20
          + 56 * PowerSeries.X ^ 19 + 28 * PowerSeries.X ^ 18 - 8 * PowerSeries.X ^ 17
          - 47 * PowerSeries.X ^ 16 - 75 * PowerSeries.X ^ 15 - 76 * PowerSeries.X ^ 14
          - 60 * PowerSeries.X ^ 13 - 28 * PowerSeries.X ^ 12 + 10 * PowerSeries.X ^ 11
          + 42 * PowerSeries.X ^ 10 + 55 * PowerSeries.X ^ 9 + 53 * PowerSeries.X ^ 8
          + 33 * PowerSeries.X ^ 7 + 14 * PowerSeries.X ^ 6 - 5 * PowerSeries.X ^ 5
          - 18 * PowerSeries.X ^ 4 - 19 * PowerSeries.X ^ 3 - 14 * PowerSeries.X ^ 2
          - 6 * PowerSeries.X - 1) = R := by
  unfold R
  ring

lemma c_all (n : ℕ) (h : n < 78) :
    PowerSeries.coeff n (L (PowerSeries.mk (fun n => (a n : ℚ)))) = PowerSeries.coeff n R := by
  simp only [L, R, map_sub, map_add, map_neg, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  simp only [nsmul_eq_mul]
  interval_cases n <;> norm_num [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31, v32, v33, v34, v35, v36, v37, v38, v39, v40, v41, v42, v43, v44, v45, v46, v47, v48, v49, v50, v51, v52, v53, v54, v55, v56, v57, v58, v59, v60, v61, v62, v63, v64, v65, v66, v67, v68, v69, v70, v71, v72, v73, v74, v75, v76, v77]

lemma hrec (m : ℕ) : (a (m + 78) : ℤ) =
    a (m + 77) + a (m + 76) - a (m + 73) - a (m + 71) - a (m + 70) + a (m + 68) + a (m + 67)
    + 2 * a (m + 66) - 2 * a (m + 62) - a (m + 61) - a (m + 60) + a (m + 58) + a (m + 57)
    + a (m + 55) - a (m + 52) - a (m + 51) + a (m + 50) := by
  simp only [a_eq]; exact rec_T m

lemma c13 (m : ℕ) : PowerSeries.coeff (m + 78) (L (PowerSeries.mk (fun n => (a n : ℚ)))) =
    PowerSeries.coeff (m + 78) R := by
  simp only [L, R, map_sub, map_add, map_neg, map_nsmul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_X_pow, PowerSeries.coeff_mk]
  simp only [nsmul_eq_mul]
  have e : ∀ d, d ≤ 28 → d ≤ m + 78 := fun d hd => by omega
  simp only [e 1 (by norm_num), e 2 (by norm_num), e 5 (by norm_num), e 7 (by norm_num), e 8 (by norm_num),
    e 10 (by norm_num), e 11 (by norm_num), e 12 (by norm_num), e 16 (by norm_num),
    e 17 (by norm_num), e 18 (by norm_num), e 20 (by norm_num), e 21 (by norm_num),
    e 23 (by norm_num), e 26 (by norm_num), e 27 (by norm_num), e 28 (by norm_num), ↓reduceIte,
    show m + 78 ≠ 35 by omega, show m + 78 ≠ 36 by omega, show m + 78 ≠ 37 by omega,
    show m + 78 ≠ 38 by omega, show m + 78 ≠ 39 by omega, show m + 78 ≠ 40 by omega,
    show m + 78 ≠ 41 by omega, show m + 78 ≠ 42 by omega, show m + 78 ≠ 43 by omega,
    show m + 78 ≠ 44 by omega, show m + 78 ≠ 45 by omega, show m + 78 ≠ 46 by omega,
    show m + 78 ≠ 47 by omega, show m + 78 ≠ 48 by omega, show m + 78 ≠ 49 by omega,
    show m + 78 ≠ 50 by omega, show m + 78 ≠ 51 by omega, show m + 78 ≠ 52 by omega,
    show m + 78 ≠ 53 by omega, show m + 78 ≠ 54 by omega, show m + 78 ≠ 55 by omega,
    show m + 78 ≠ 56 by omega, show m + 78 ≠ 57 by omega, show m + 78 ≠ 58 by omega,
    show m + 78 ≠ 59 by omega, show m + 78 ≠ 60 by omega, show m + 78 ≠ 61 by omega,
    show m + 78 ≠ 62 by omega, show m + 78 ≠ 63 by omega, show m + 78 ≠ 64 by omega,
    show m + 78 ≠ 65 by omega, show m + 78 ≠ 66 by omega, show m + 78 ≠ 67 by omega,
    show m + 78 ≠ 68 by omega, show m + 78 ≠ 69 by omega, show m + 78 ≠ 70 by omega,
    show m + 78 ≠ 71 by omega, show m + 78 ≠ 77 by omega,
    show m + 78 - 1 = m + 77 by omega, show m + 78 - 2 = m + 76 by omega,
    show m + 78 - 5 = m + 73 by omega, show m + 78 - 7 = m + 71 by omega,
    show m + 78 - 8 = m + 70 by omega, show m + 78 - 10 = m + 68 by omega,
    show m + 78 - 11 = m + 67 by omega, show m + 78 - 12 = m + 66 by omega,
    show m + 78 - 16 = m + 62 by omega, show m + 78 - 17 = m + 61 by omega,
    show m + 78 - 18 = m + 60 by omega, show m + 78 - 20 = m + 58 by omega,
    show m + 78 - 21 = m + 57 by omega, show m + 78 - 23 = m + 55 by omega,
    show m + 78 - 26 = m + 52 by omega, show m + 78 - 27 = m + 51 by omega,
    show m + 78 - 28 = m + 50 by omega]
  have hq : ((a (m + 78) : ℤ) : ℚ) =
      ((a (m + 77) + a (m + 76) - a (m + 73) - a (m + 71) - a (m + 70) + a (m + 68) + a (m + 67)
        + 2 * a (m + 66) - 2 * a (m + 62) - a (m + 61) - a (m + 60) + a (m + 58) + a (m + 57)
        + a (m + 55) - a (m + 52) - a (m + 51) + a (m + 50) : ℤ) : ℚ) := by
    rw [hrec m]
  push_cast at hq ⊢
  linarith

theorem prove_main : (∀ n : ℕ, 78 ≤ n → (a n : ℤ) =
      a (n - 1) + a (n - 2) - a (n - 5) - a (n - 7) - a (n - 8) + a (n - 10) + a (n - 11)
      + 2 * a (n - 12) - 2 * a (n - 16) - a (n - 17) - a (n - 18) + a (n - 20) + a (n - 21)
      + a (n - 23) - a (n - 26) - a (n - 27) + a (n - 28)) ∧
    PowerSeries.mk (fun n => (a n : ℚ)) *
      (PowerSeries.X ^ 28 - PowerSeries.X ^ 27 - PowerSeries.X ^ 26 + PowerSeries.X ^ 23
        + PowerSeries.X ^ 21 + PowerSeries.X ^ 20 - PowerSeries.X ^ 18 - PowerSeries.X ^ 17
        - 2 * PowerSeries.X ^ 16 + 2 * PowerSeries.X ^ 12 + PowerSeries.X ^ 11
        + PowerSeries.X ^ 10 - PowerSeries.X ^ 8 - PowerSeries.X ^ 7 - PowerSeries.X ^ 5
        + PowerSeries.X ^ 2 + PowerSeries.X - 1) =
      PowerSeries.X ^ 35 *
        (-PowerSeries.X ^ 42 + 2 * PowerSeries.X ^ 36 + 2 * PowerSeries.X ^ 35
          + 2 * PowerSeries.X ^ 34 + 2 * PowerSeries.X ^ 33 + 4 * PowerSeries.X ^ 32
          + PowerSeries.X ^ 31 + 2 * PowerSeries.X ^ 30 - 3 * PowerSeries.X ^ 29
          - 8 * PowerSeries.X ^ 28 - 14 * PowerSeries.X ^ 27 - 25 * PowerSeries.X ^ 26
          - 24 * PowerSeries.X ^ 25 - 16 * PowerSeries.X ^ 24 + 4 * PowerSeries.X ^ 23
          + 29 * PowerSeries.X ^ 22 + 50 * PowerSeries.X ^ 21 + 58 * PowerSeries.X ^ 20
          + 56 * PowerSeries.X ^ 19 + 28 * PowerSeries.X ^ 18 - 8 * PowerSeries.X ^ 17
          - 47 * PowerSeries.X ^ 16 - 75 * PowerSeries.X ^ 15 - 76 * PowerSeries.X ^ 14
          - 60 * PowerSeries.X ^ 13 - 28 * PowerSeries.X ^ 12 + 10 * PowerSeries.X ^ 11
          + 42 * PowerSeries.X ^ 10 + 55 * PowerSeries.X ^ 9 + 53 * PowerSeries.X ^ 8
          + 33 * PowerSeries.X ^ 7 + 14 * PowerSeries.X ^ 6 - 5 * PowerSeries.X ^ 5
          - 18 * PowerSeries.X ^ 4 - 19 * PowerSeries.X ^ 3 - 14 * PowerSeries.X ^ 2
          - 6 * PowerSeries.X - 1) := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show m + 78 - 1 = m + 77 by omega, show m + 78 - 2 = m + 76 by omega,
      show m + 78 - 5 = m + 73 by omega, show m + 78 - 7 = m + 71 by omega,
      show m + 78 - 8 = m + 70 by omega, show m + 78 - 10 = m + 68 by omega,
      show m + 78 - 11 = m + 67 by omega, show m + 78 - 12 = m + 66 by omega,
      show m + 78 - 16 = m + 62 by omega, show m + 78 - 17 = m + 61 by omega,
      show m + 78 - 18 = m + 60 by omega, show m + 78 - 20 = m + 58 by omega,
      show m + 78 - 21 = m + 57 by omega, show m + 78 - 23 = m + 55 by omega,
      show m + 78 - 26 = m + 52 by omega, show m + 78 - 27 = m + 51 by omega,
      show m + 78 - 28 = m + 50 by omega]
    exact hrec m
  · rw [hL, hR]
    ext n
    rcases lt_or_ge n 78 with h | h
    · exact c_all n h
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    exact c13 m

end OMA.P_oeis_a244243

theorem OMA.solution : type_of% @OMA.S_oeis_a244243.main := OMA.P_oeis_a244243.prove_main

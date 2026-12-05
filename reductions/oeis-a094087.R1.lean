import OMAStatements.S_oeis_a094087

/-!
The 5r - 1 formula follows from the row count bound and the construction by
translations of multiples of five. The remaining hypotheses are the two bounds
for 5r + 1. Assadian's 2019 thesis gives constructions for the upper bound.
-/

open scoped BigOperators

namespace A094087Rows

open Finset OMA.S_oeis_a094087

/-- The total deficit is nonpositive if each row and its neighbors satisfy the coverage bound. -/
theorem sum_deficit_nonpos {α : Type*} [Fintype α] (e : α ≃ α) (b : α → ℤ)
    (hb : ∀ i, b (e.symm i) + 3 * b i + b (e i) ≤ 1) :
    ∑ i, b i ≤ 0 := by
  let bPos (i : α) := max (b i) 0
  let bNeg (i : α) := max (-b i) 0
  have hparts (i : α) : b i = bPos i - bNeg i := by
    by_cases h : 0 ≤ b i
    · dsimp [bPos, bNeg]
      rw [max_eq_left h, max_eq_right (by omega : -b i ≤ 0), sub_zero]
    · dsimp [bPos, bNeg]
      rw [max_eq_right (by omega : b i ≤ 0), max_eq_left (by omega : 0 ≤ -b i),
        zero_sub, neg_neg]
  have hneg (i : α) : 0 ≤ bNeg i := le_max_right _ _
  have hbound (i : α) : -b i ≤ bNeg i := le_max_left _ _
  have hpoint (i : α) : 2 * bPos i ≤ bNeg (e.symm i) + bNeg (e i) := by
    by_cases h : b i ≤ 0
    · change 2 * max (b i) 0 ≤ _
      rw [max_eq_right h, mul_zero]
      exact add_nonneg (hneg _) (hneg _)
    · change 2 * max (b i) 0 ≤ _
      rw [max_eq_left (by omega : 0 ≤ b i)]
      have hi := hb i
      have hl := hbound (e.symm i)
      have hr := hbound (e i)
      omega
  have hs := sum_le_sum (s := (univ : Finset α)) (fun i _ ↦ hpoint i)
  rw [sum_add_distrib, ← mul_sum, Equiv.sum_comp e.symm bNeg, Equiv.sum_comp e bNeg] at hs
  have hsum : (∑ i, b i) = ∑ i, (bPos i - bNeg i) :=
    sum_congr rfl (fun i _ ↦ hparts i)
  rw [hsum, sum_sub_distrib]
  omega

theorem card_le_three_rows {m : ℕ} [NeZero m]
    (D : Finset (ZMod m × ZMod m))
    (hD : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) (i : ZMod m) :
    let row (j : ZMod m) := D.filter fun d ↦ d.1 = j;
    m ≤ (row (i - 1)).card + 3 * (row i).card + (row (i + 1)).card := by
  let row (j : ZMod m) := D.filter fun d ↦ d.1 = j
  change m ≤ (row (i - 1)).card + 3 * (row i).card + (row (i + 1)).card
  let A := (row (i - 1)).image Prod.snd
  let B := (row i).image Prod.snd
  let C := (row i).image fun d ↦ d.2 - 1
  let E := (row i).image fun d ↦ d.2 + 1
  let F := (row (i + 1)).image Prod.snd
  let covered := A ∪ (B ∪ (C ∪ (E ∪ F)))
  have hfull : (univ : Finset (ZMod m)) ⊆ covered := by
    intro j _
    obtain ⟨d, hd, h⟩ := hD (i, j)
    have image_mem (t : ZMod m) (ht : d.1 = t) (f : ZMod m × ZMod m → ZMod m)
        (hf : f d = j) : j ∈ (row t).image f :=
      mem_image.mpr ⟨d, mem_filter.mpr ⟨hd, ht⟩, hf⟩
    simp only [covered, mem_union]
    rcases h with h | h
    · cases h
      exact Or.inr (Or.inl (image_mem i rfl Prod.snd rfl))
    · rcases h with ⟨hrow, hcol | hcol⟩ | ⟨hcol, hrow | hrow⟩
      · exact Or.inr (Or.inr (Or.inl (image_mem i hrow (fun d ↦ d.2 - 1)
          (by change d.2 = j + 1 at hcol; rw [hcol, add_sub_cancel_right]))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (image_mem i hrow (fun d ↦ d.2 + 1)
          (by change d.2 = j - 1 at hcol; rw [hcol, sub_add_cancel])))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (image_mem (i + 1) hrow Prod.snd hcol))))
      · exact Or.inl (image_mem (i - 1) hrow Prod.snd hcol)
  have h_union {s t : Finset (ZMod m)} {a b : ℕ} (hs : s.card ≤ a) (ht : t.card ≤ b) :
      (s ∪ t).card ≤ a + b := (card_union_le s t).trans (Nat.add_le_add hs ht)
  have hcard : covered.card ≤
      (row (i - 1)).card + ((row i).card + ((row i).card +
        ((row i).card + (row (i + 1)).card))) := by
    dsimp only [covered, A, B, C, E, F]
    exact h_union card_image_le (h_union card_image_le (h_union card_image_le
      (h_union card_image_le card_image_le)))
  have hmin := card_le_card hfull
  rw [card_univ, ZMod.card] at hmin
  omega

theorem card_lower_minus {r : ℕ} (hr : 1 ≤ r) {m : ℕ} [NeZero m] (hm : m = 5 * r - 1)
    (D : Finset (ZMod m × ZMod m))
    (hD : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) : m * r ≤ D.card := by
  let e : ZMod m ≃ ZMod m :=
    { toFun := fun i ↦ i + 1
      invFun := fun i ↦ i - 1
      left_inv := fun i ↦ add_sub_cancel_right i 1
      right_inv := fun i ↦ sub_add_cancel i 1 }
  let row (i : ZMod m) := D.filter fun d ↦ d.1 = i
  let b (i : ZMod m) : ℤ := (r : ℤ) - (row i).card
  have hb (i : ZMod m) : b (e.symm i) + 3 * b i + b (e i) ≤ 1 := by
    have hnat : m ≤ (row (i - 1)).card + 3 * (row i).card + (row (i + 1)).card :=
      card_le_three_rows D hD i
    have hi : (m : ℤ) ≤ ((row (i - 1)).card : ℤ) + 3 * ((row i).card : ℤ) +
          ((row (i + 1)).card : ℤ) := by
      exact_mod_cast hnat
    have hsize : (m : ℤ) = 5 * (r : ℤ) - 1 := by omega
    change ((r : ℤ) - (row (i - 1)).card) + 3 * ((r : ℤ) - (row i).card) +
      ((r : ℤ) - (row (i + 1)).card) ≤ 1
    omega
  have hcard : D.card = ∑ i : ZMod m, (row i).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)
  have hsum : (∑ i, b i) = (m : ℤ) * (r : ℤ) - (D.card : ℤ) := by
    simp only [b, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    rw [← Nat.cast_sum, ← hcard]
  have hh := sum_deficit_nonpos e b hb
  rw [hsum] at hh
  have hle : (m : ℤ) * (r : ℤ) ≤ D.card := sub_nonpos.mp hh
  exact_mod_cast hle

theorem minus_card_formula (r : ℕ) : (5 * r - 1) * r = 5 * r ^ 2 - r := by
  rw [Nat.sub_mul, one_mul, pow_two, Nat.mul_assoc]

theorem lower_minus (r : ℕ) (hr : 1 ≤ r) : 5 * r ^ 2 - r ≤ a (5 * r - 1) := by
  let m := 5 * r - 1
  let _ : NeZero m := ⟨by dsimp [m]; omega⟩
  have hnumber : m * r = 5 * r ^ 2 - r := minus_card_formula r
  change 5 * r ^ 2 - r ≤ a m
  unfold a
  apply le_csInf
  · exact ⟨(univ : Finset (ZMod m × ZMod m)).card, univ, rfl,
      fun v ↦ ⟨v, mem_univ _, Or.inl rfl⟩⟩
  · rintro k ⟨D, rfl, hD⟩
    rw [← hnumber]
    exact card_lower_minus hr rfl D hD

end A094087Rows

namespace A094087Cover

open Finset OMA.S_oeis_a094087

private theorem nearest_multiple_of_five {r m : ℕ} [NeZero m]
    (hr : 1 ≤ r) (hm : m = 5 * r - 1) (z : ZMod m) :
    ∃ q : Fin r, let c : ZMod m := (5 * q.val : ℕ);
      c = z ∨ c = z + 1 ∨ c = z - 1 ∨ c = z + 2 ∨ c = z - 2 := by
  have hz := ZMod.val_lt z
  let q := (z.val + 2) / 5
  have hq : q ≤ r := by dsimp [q]; omega
  by_cases h : q = r
  · have hz' : z.val + 1 = m := by dsimp [q] at h; omega
    refine ⟨⟨0, by omega⟩, Or.inr (Or.inl ?_)⟩
    change ((0 : ℕ) : ZMod m) = z + 1
    rw [Nat.cast_zero]
    calc
      (0 : ZMod m) = (m : ZMod m) := (ZMod.natCast_self m).symm
      _ = ((z.val + 1 : ℕ) : ZMod m) := congrArg (fun t : ℕ ↦ (t : ZMod m)) hz'.symm
      _ = z + 1 := by simp
  · have hq' : q < r := by omega
    have hnear : 5 * q = z.val ∨ 5 * q = z.val + 1 ∨ 5 * q + 1 = z.val ∨
          5 * q = z.val + 2 ∨ 5 * q + 2 = z.val := by
      dsimp [q]
      omega
    refine ⟨⟨q, hq'⟩, ?_⟩
    rcases hnear with h0 | h1 | h1 | h2 | h2
    · exact Or.inl (by simpa using congrArg (fun t : ℕ ↦ (t : ZMod m)) h0)
    · exact Or.inr (Or.inl (by simpa using congrArg (fun t : ℕ ↦ (t : ZMod m)) h1))
    · exact Or.inr (Or.inr (Or.inl (eq_sub_of_add_eq (by
        simpa using congrArg (fun t : ℕ ↦ (t : ZMod m)) h1))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by
        simpa using congrArg (fun t : ℕ ↦ (t : ZMod m)) h2))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (eq_sub_of_add_eq (by
        simpa using congrArg (fun t : ℕ ↦ (t : ZMod m)) h2)))))

private theorem center_injective {r m : ℕ} (hm : m = 5 * r - 1) :
    Function.Injective (fun t : Fin r × ZMod m ↦
      (((5 * t.1.val : ℕ) : ZMod m) - 2 * t.2, t.2)) := by
  intro s t h
  have hcol : s.2 = t.2 := congrArg (Prod.snd : ZMod m × ZMod m → ZMod m) h
  have hrow : ((5 * s.1.val : ℕ) : ZMod m) - 2 * s.2 =
      ((5 * t.1.val : ℕ) : ZMod m) - 2 * t.2 := congrArg Prod.fst h
  rw [hcol, sub_left_inj] at hrow
  have hs : 5 * s.1.val < m := by have := s.1.isLt; omega
  have ht : 5 * t.1.val < m := by have := t.1.isLt; omega
  have hval := congrArg ZMod.val hrow
  rw [ZMod.val_natCast_of_lt hs, ZMod.val_natCast_of_lt ht] at hval
  exact Prod.ext (Fin.ext (by omega)) hcol

theorem construct_minus {r m : ℕ} [NeZero m] (hr : 1 ≤ r) (hm : m = 5 * r - 1) :
    ∃ D : Finset (ZMod m × ZMod m), D.card = m * r ∧
      ∀ v, ∃ d ∈ D, d = v ∨ Adj d v := by
  let center (t : Fin r × ZMod m) := (((5 * t.1.val : ℕ) : ZMod m) - 2 * t.2, t.2)
  let D := (univ : Finset (Fin r × ZMod m)).image center
  have mem_D (t : Fin r × ZMod m) : center t ∈ D := mem_image.mpr ⟨t, mem_univ _, rfl⟩
  refine ⟨D, ?_, ?_⟩
  · have hinj : Function.Injective center := center_injective hm
    change ((univ : Finset (Fin r × ZMod m)).image center).card = _
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_prod,
      Fintype.card_fin, ZMod.card, Nat.mul_comm]
  · rintro ⟨x, y⟩
    rcases nearest_multiple_of_five hr hm (x + 2 * y) with ⟨q, h | h | h | h | h⟩
    · refine ⟨center (q, y), mem_D (q, y), Or.inl (Prod.ext ?_ rfl)⟩
      change ((5 * q.val : ℕ) : ZMod m) - 2 * y = x
      rw [h]
      ring
    · refine ⟨center (q, y), mem_D (q, y), Or.inr (Or.inr ⟨rfl, Or.inl ?_⟩)⟩
      change ((5 * q.val : ℕ) : ZMod m) - 2 * y = x + 1
      rw [h]
      ring
    · refine ⟨center (q, y), mem_D (q, y), Or.inr (Or.inr ⟨rfl, Or.inr ?_⟩)⟩
      change ((5 * q.val : ℕ) : ZMod m) - 2 * y = x - 1
      rw [h]
      ring
    · refine ⟨center (q, y + 1), mem_D (q, y + 1), Or.inr (Or.inl ⟨?_, Or.inl rfl⟩)⟩
      change ((5 * q.val : ℕ) : ZMod m) - 2 * (y + 1) = x
      rw [h]
      ring
    · refine ⟨center (q, y - 1), mem_D (q, y - 1), Or.inr (Or.inl ⟨?_, Or.inr rfl⟩)⟩
      change ((5 * q.val : ℕ) : ZMod m) - 2 * (y - 1) = x
      rw [h]
      ring

theorem upper_minus (r : ℕ) (hr : 1 ≤ r) : a (5 * r - 1) ≤ 5 * r ^ 2 - r := by
  let m := 5 * r - 1
  let _ : NeZero m := ⟨by dsimp [m]; omega⟩
  have hnumber : m * r = 5 * r ^ 2 - r := A094087Rows.minus_card_formula r
  change a m ≤ 5 * r ^ 2 - r
  rw [← hnumber]
  unfold a
  exact csInf_le' (construct_minus hr rfl)

theorem equality_minus (r : ℕ) (hr : 1 ≤ r) : a (5 * r - 1) = 5 * r ^ 2 - r :=
  le_antisymm (upper_minus r hr) (A094087Rows.lower_minus r hr)

end A094087Cover

namespace OMA.R_oeis_a094087_R1

open OMA.S_oeis_a094087

/-- The lower bound for torus side length 5r + 1. -/
def H1 : Prop := ∀ r : ℕ, 1 ≤ r → 5 * r ^ 2 + 4 * r - 1 ≤ a (5 * r + 1)

/-- The upper bound for torus side length 5r + 1. -/
def H2 : Prop := ∀ r : ℕ, 1 ≤ r → a (5 * r + 1) ≤ 5 * r ^ 2 + 4 * r - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a094087.main := by
  intro h₁ h₂ r hr
  exact ⟨A094087Cover.equality_minus r hr, le_antisymm (h₂ r hr) (h₁ r hr)⟩

end OMA.R_oeis_a094087_R1

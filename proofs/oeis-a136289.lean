import OMAStatements.S_oeis_a136289
import Mathlib

/-!
Proof of the four conjectured formulas of OEIS A136289 (pennies added at generation `n`).

Write a lattice point `(x, y)` through its barycentric triple `(x, y, 1 - x - y)` and let its
spread be max minus min (`ok s c` says the spread is at most `s`). The starting triangle is the
set of spread `1`. Two local facts drive everything:
* `lower`: a point of spread `s + 1` (with `s ≥ 1`) has at least two neighbours of spread `≤ s`;
* `upper`: a point of spread `≥ s + 2` has at most one neighbour of spread `≤ s`.
By induction `placed n` is exactly the set of spread `≤ n + 1` (`mem_placed`), so generation
`n + 1` is the ring of spread `n + 2`. The 3-fold rotation `(a, b, c) ↦ (b, c, a)` cuts each ring
into three copies of a fundamental piece made of two lattice segments, which gives
`a n = 3 * (2 * n / 3) + 3` (`a_closed`). The four formulas follow from this closed form.
-/

namespace A136289Proof

open OMA.S_oeis_a136289

/-- `ok s c`: the barycentric triple `(x, y, 1 - x - y)` of `c` has spread (max minus min)
at most `s`. -/
def ok (s : ℤ) (c : ℤ × ℤ) : Prop :=
  c.1 - c.2 ≤ s ∧ c.2 - c.1 ≤ s ∧ c.1 - (1 - c.1 - c.2) ≤ s ∧ (1 - c.1 - c.2) - c.1 ≤ s ∧
    c.2 - (1 - c.1 - c.2) ≤ s ∧ (1 - c.1 - c.2) - c.2 ≤ s

instance (s : ℤ) (c : ℤ × ℤ) : Decidable (ok s c) := by unfold ok; infer_instance

theorem countP_le_one {α : Type*} (p : α → Bool) :
    ∀ l : List α, l.Pairwise (fun x y => ¬ (p x = true ∧ p y = true)) → l.countP p ≤ 1
  | [], _ => by simp
  | x :: l, h => by
    rw [List.pairwise_cons] at h
    rw [List.countP_cons]
    by_cases hx : p x = true
    · have : l.countP p = 0 := by
        rw [List.countP_eq_zero]
        intro y hy hpy
        exact h.1 y hy ⟨hx, hpy⟩
      simp [this, hx]
    · have := countP_le_one p l h.2
      simp [hx]
      omega

/-- A cell of spread at least `s + 2` has at most one neighbour of spread at most `s`. -/
theorem upper (c : ℤ × ℤ) (s : ℤ) (h : ¬ ok (s + 1) c) :
    (nbrs c).countP (fun e => decide (ok s e)) ≤ 1 := by
  apply countP_le_one
  obtain ⟨x, y⟩ := c
  simp only [ok] at h
  simp only [nbrs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, decide_eq_true_eq, List.Pairwise.nil, and_true, false_implies, implies_true]
  constructorm* _ ∧ _
  all_goals (simp only [ok]; omega)

/-- A cell of spread `s + 1` with `s ≥ 1` has at least two neighbours of spread at most `s`. -/
theorem lower (c : ℤ × ℤ) (s : ℤ) (hs : 1 ≤ s) (h : ok (s + 1) c) (h' : ¬ ok s c) :
    2 ≤ (nbrs c).countP (fun e => decide (ok s e)) := by
  obtain ⟨x, y⟩ := c
  simp only [ok] at h h'
  simp only [nbrs, List.countP_cons, List.countP_nil, decide_eq_true_eq]
  rcases lt_trichotomy x y with hxy | hxy | hxy <;>
  rcases lt_trichotomy y (1 - x - y) with hyz | hyz | hyz <;>
  rcases lt_trichotomy x (1 - x - y) with hxz | hxz | hxz <;>
  rcases le_or_gt (y - x) 1 with h1 | h1 <;>
  rcases le_or_gt (x - y) 1 with h2 | h2 <;>
  rcases le_or_gt ((1 - x - y) - y) 1 with h3 | h3 <;>
  rcases le_or_gt (y - (1 - x - y)) 1 with h4 | h4 <;>
  rcases le_or_gt ((1 - x - y) - x) 1 with h5 | h5 <;>
  rcases le_or_gt (x - (1 - x - y)) 1 with h6 | h6 <;>
  first
  | (exfalso; omega)
  | (rw [if_pos (show ok s (x + 1, y) by simp only [ok]; omega), if_pos (show ok s (x - 1, y) by simp only [ok]; omega)]; omega)
  | (rw [if_pos (show ok s (x + 1, y) by simp only [ok]; omega), if_pos (show ok s (x, y + 1) by simp only [ok]; omega)]; omega)
  | (rw [if_pos (show ok s (x + 1, y) by simp only [ok]; omega), if_pos (show ok s (x, y - 1) by simp only [ok]; omega)]; omega)
  | (rw [if_pos (show ok s (x + 1, y) by simp only [ok]; omega), if_pos (show ok s (x + 1, y - 1) by simp only [ok]; omega)]; omega)
  | (rw [if_pos (show ok s (x + 1, y) by simp only [ok]; omega), if_pos (show ok s (x - 1, y + 1) by simp only [ok]; omega)]; omega)
  | (rw [if_pos (show ok s (x - 1, y) by simp only [ok]; omega), if_pos (show ok s (x, y + 1) by simp only [ok]; omega)]; omega)
  | (rw [if_pos (show ok s (x - 1, y) by simp only [ok]; omega), if_pos (show ok s (x, y - 1) by simp only [ok]; omega)]; omega)
  | (rw [if_pos (show ok s (x - 1, y) by simp only [ok]; omega), if_pos (show ok s (x + 1, y - 1) by simp only [ok]; omega)]; omega)
  | (rw [if_pos (show ok s (x - 1, y) by simp only [ok]; omega), if_pos (show ok s (x - 1, y + 1) by simp only [ok]; omega)]; omega)
  | (rw [if_pos (show ok s (x, y + 1) by simp only [ok]; omega), if_pos (show ok s (x, y - 1) by simp only [ok]; omega)]; omega)
  | (rw [if_pos (show ok s (x, y + 1) by simp only [ok]; omega), if_pos (show ok s (x + 1, y - 1) by simp only [ok]; omega)]; omega)
  | (rw [if_pos (show ok s (x, y + 1) by simp only [ok]; omega), if_pos (show ok s (x - 1, y + 1) by simp only [ok]; omega)]; omega)
  | (rw [if_pos (show ok s (x, y - 1) by simp only [ok]; omega), if_pos (show ok s (x + 1, y - 1) by simp only [ok]; omega)]; omega)
  | (rw [if_pos (show ok s (x, y - 1) by simp only [ok]; omega), if_pos (show ok s (x - 1, y + 1) by simp only [ok]; omega)]; omega)
  | (rw [if_pos (show ok s (x + 1, y - 1) by simp only [ok]; omega), if_pos (show ok s (x - 1, y + 1) by simp only [ok]; omega)]; omega)

theorem mem_nbrs_symm (c e : ℤ × ℤ) (h : e ∈ nbrs c) : c ∈ nbrs e := by
  obtain ⟨x, y⟩ := c
  obtain ⟨u, v⟩ := e
  simp only [nbrs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h ⊢
  omega

theorem mem_placed : ∀ (n : ℕ) (c : ℤ × ℤ), c ∈ placed n ↔ ok ((n : ℤ) + 1) c
  | 0, ⟨x, y⟩ => by
    simp only [placed, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ok]
    push_cast
    omega
  | n + 1, c => by
    have ih := mem_placed n
    simp only [placed, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      List.mem_toFinset]
    have hcount : (nbrs c).countP (fun e => decide (e ∈ placed n)) =
        (nbrs c).countP (fun e => decide (ok ((n : ℤ) + 1) e)) := by
      apply List.countP_congr
      intro e _
      simp [ih]
    rw [ih, hcount]
    push_cast
    constructor
    · rintro (h | ⟨_, _, h2⟩)
      · simp only [ok] at h ⊢
        omega
      · by_contra hc
        have := upper c ((n : ℤ) + 1) hc
        omega
    · intro h
      by_cases h0 : ok ((n : ℤ) + 1) c
      · exact Or.inl h0
      · have h2 := lower c ((n : ℤ) + 1) (by omega) h h0
        refine Or.inr ⟨?_, h0, h2⟩
        have : 0 < (nbrs c).countP (fun e => decide (ok ((n : ℤ) + 1) e)) := by omega
        rw [List.countP_pos_iff] at this
        obtain ⟨e, he, hok⟩ := this
        exact ⟨e, (ih e).2 (by simpa using hok), mem_nbrs_symm c e he⟩

theorem mem_img (I : Finset ℤ) (f : ℤ → ℤ × ℤ) (g : ℤ × ℤ → ℤ) (hg : ∀ t, g (f t) = t)
    (c : ℤ × ℤ) : c ∈ I.image f ↔ g c ∈ I ∧ f (g c) = c := by
  constructor
  · rintro h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
    simp [hg, ht]
  · rintro ⟨h1, h2⟩
    exact Finset.mem_image.2 ⟨g c, h1, h2⟩

noncomputable def I1 (s : ℤ) : Finset ℤ := Finset.Icc ((1 + s) / 3 + 1) ((1 + 2 * s) / 3)
noncomputable def I2 (s : ℤ) : Finset ℤ := Finset.Icc ((s + 3) / 3) ((2 * s) / 3)

/-- The ring of cells of spread exactly `s`, cut into six segments. -/
noncomputable def U (s : ℤ) : Finset (ℤ × ℤ) :=
  (I1 s).image (fun t => (t, t - s)) ∪ (I2 s).image (fun t => (t, 1 - 2 * t + s)) ∪
  (I1 s).image (fun t => (t - s, 1 - 2 * t + s)) ∪ (I2 s).image (fun t => (1 - 2 * t + s, t - s)) ∪
  (I1 s).image (fun t => (1 - 2 * t + s, t)) ∪ (I2 s).image (fun t => (t - s, t))

theorem mem_P0 (s : ℤ) (c : ℤ × ℤ) : c ∈ (I1 s).image (fun t => (t, t - s)) ↔
    ((1 + s) / 3 + 1 ≤ c.1 ∧ c.1 ≤ (1 + 2 * s) / 3) ∧ c.2 = c.1 - s := by
  rw [mem_img _ _ (fun c => c.1) (fun t => rfl)]
  obtain ⟨x, y⟩ := c
  simp only [I1, Finset.mem_Icc, Prod.mk.injEq, true_and, and_true]
  constructor <;> intro h <;> omega

theorem mem_P1 (s : ℤ) (c : ℤ × ℤ) : c ∈ (I2 s).image (fun t => (t, 1 - 2 * t + s)) ↔
    ((s + 3) / 3 ≤ c.1 ∧ c.1 ≤ (2 * s) / 3) ∧ c.2 = 1 - 2 * c.1 + s := by
  rw [mem_img _ _ (fun c => c.1) (fun t => rfl)]
  obtain ⟨x, y⟩ := c
  simp only [I2, Finset.mem_Icc, Prod.mk.injEq, true_and, and_true]
  constructor <;> intro h <;> omega

theorem mem_P2 (s : ℤ) (c : ℤ × ℤ) : c ∈ (I1 s).image (fun t => (t - s, 1 - 2 * t + s)) ↔
    ((1 + s) / 3 + 1 ≤ c.1 + s ∧ c.1 + s ≤ (1 + 2 * s) / 3) ∧ c.2 = 1 - 2 * (c.1 + s) + s := by
  rw [mem_img _ _ (fun c => c.1 + s) (fun t => by simp)]
  obtain ⟨x, y⟩ := c
  simp only [I1, Finset.mem_Icc, Prod.mk.injEq, true_and, and_true]
  constructor <;> intro h <;> omega

theorem mem_P3 (s : ℤ) (c : ℤ × ℤ) : c ∈ (I2 s).image (fun t => (1 - 2 * t + s, t - s)) ↔
    ((s + 3) / 3 ≤ c.2 + s ∧ c.2 + s ≤ (2 * s) / 3) ∧ c.1 = 1 - 2 * (c.2 + s) + s := by
  rw [mem_img _ _ (fun c => c.2 + s) (fun t => by simp)]
  obtain ⟨x, y⟩ := c
  simp only [I2, Finset.mem_Icc, Prod.mk.injEq, true_and, and_true]
  constructor <;> intro h <;> omega

theorem mem_P4 (s : ℤ) (c : ℤ × ℤ) : c ∈ (I1 s).image (fun t => (1 - 2 * t + s, t)) ↔
    ((1 + s) / 3 + 1 ≤ c.2 ∧ c.2 ≤ (1 + 2 * s) / 3) ∧ c.1 = 1 - 2 * c.2 + s := by
  rw [mem_img _ _ (fun c => c.2) (fun t => rfl)]
  obtain ⟨x, y⟩ := c
  simp only [I1, Finset.mem_Icc, Prod.mk.injEq, true_and, and_true]
  constructor <;> intro h <;> omega

theorem mem_P5 (s : ℤ) (c : ℤ × ℤ) : c ∈ (I2 s).image (fun t => (t - s, t)) ↔
    ((s + 3) / 3 ≤ c.2 ∧ c.2 ≤ (2 * s) / 3) ∧ c.1 = c.2 - s := by
  rw [mem_img _ _ (fun c => c.2) (fun t => rfl)]
  obtain ⟨x, y⟩ := c
  simp only [I2, Finset.mem_Icc, Prod.mk.injEq, true_and, and_true]
  constructor <;> intro h <;> omega

theorem mem_U (s : ℤ) (c : ℤ × ℤ) : c ∈ U s ↔
    (((1 + s) / 3 + 1 ≤ c.1 ∧ c.1 ≤ (1 + 2 * s) / 3) ∧ c.2 = c.1 - s) ∨
    (((s + 3) / 3 ≤ c.1 ∧ c.1 ≤ (2 * s) / 3) ∧ c.2 = 1 - 2 * c.1 + s) ∨
    (((1 + s) / 3 + 1 ≤ c.1 + s ∧ c.1 + s ≤ (1 + 2 * s) / 3) ∧ c.2 = 1 - 2 * (c.1 + s) + s) ∨
    (((s + 3) / 3 ≤ c.2 + s ∧ c.2 + s ≤ (2 * s) / 3) ∧ c.1 = 1 - 2 * (c.2 + s) + s) ∨
    (((1 + s) / 3 + 1 ≤ c.2 ∧ c.2 ≤ (1 + 2 * s) / 3) ∧ c.1 = 1 - 2 * c.2 + s) ∨
    (((s + 3) / 3 ≤ c.2 ∧ c.2 ≤ (2 * s) / 3) ∧ c.1 = c.2 - s) := by
  simp only [U, Finset.mem_union, mem_P0, mem_P1, mem_P2, mem_P3, mem_P4, mem_P5, or_assoc]

theorem ring_iff (s : ℤ) (hs : 1 ≤ s) (c : ℤ × ℤ) : (ok s c ∧ ¬ ok (s - 1) c) ↔ c ∈ U s := by
  rw [mem_U]
  obtain ⟨x, y⟩ := c
  simp only [ok]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_or_gt y x with hyx | hyx <;> rcases le_or_gt (1 - x - y) x with hzx | hzx <;>
      rcases le_or_gt (1 - x - y) y with hzy | hzy <;> omega
  · rintro (h | h | h | h | h | h) <;> omega

theorem card_U (s : ℤ) (hs : 1 ≤ s) : (U s).card = 3 * ((I1 s).card + (I2 s).card) := by
  have e0 : ((I1 s).image (fun t => (t, t - s))).card = (I1 s).card :=
    Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; omega)
  have e1 : ((I2 s).image (fun t => (t, 1 - 2 * t + s))).card = (I2 s).card :=
    Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; omega)
  have e2 : ((I1 s).image (fun t => (t - s, 1 - 2 * t + s))).card = (I1 s).card :=
    Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; omega)
  have e3 : ((I2 s).image (fun t => (1 - 2 * t + s, t - s))).card = (I2 s).card :=
    Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; omega)
  have e4 : ((I1 s).image (fun t => (1 - 2 * t + s, t))).card = (I1 s).card :=
    Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; omega)
  have e5 : ((I2 s).image (fun t => (t - s, t))).card = (I2 s).card :=
    Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; omega)
  unfold U
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, e0, e1, e2, e3, e4, e5]
  · ring
  all_goals
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_union, mem_P0, mem_P1, mem_P2, mem_P3, mem_P4, mem_P5] at h1 h2
    omega

theorem a_succ (n : ℕ) : a (n + 1) = 3 * ((I1 ((n : ℤ) + 2)).card + (I2 ((n : ℤ) + 2)).card) := by
  have h : placed (n + 1) \ placed n = U ((n : ℤ) + 2) := by
    ext c
    rw [Finset.mem_sdiff, mem_placed, mem_placed, ← ring_iff _ (by omega)]
    push_cast
    have e : (n : ℤ) + 2 - 1 = (n : ℤ) + 1 := by ring
    rw [e, show (n : ℤ) + 1 + 1 = (n : ℤ) + 2 by ring]
  rw [a, h, card_U _ (by omega)]

theorem a_closed (n : ℕ) : a n = 3 * (2 * n / 3) + 3 := by
  cases n with
  | zero => decide
  | succ n =>
    rw [a_succ, I1, I2, Int.card_Icc, Int.card_Icc]
    obtain ⟨q, h | h | h⟩ : ∃ q, n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 := ⟨n / 3, by omega⟩ <;>
    · subst h
      push_cast
      omega

open PowerSeries in
theorem gf : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 2 * (1 + X + X ^ 2)) =
      3 * (1 + X ^ 2) := by
  have hp : ((1 : ℤ⟦X⟧) - X) ^ 2 * (1 + X + X ^ 2) = 1 - X ^ 1 - X ^ 3 + X ^ 4 := by ring
  rw [hp]
  have hl : PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X ^ 1 - X ^ 3 + X ^ 4) =
      PowerSeries.mk (fun n => (a n : ℤ)) - PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 1 -
      PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 3 + PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 4 := by
    ring
  have hr : (3 : ℤ⟦X⟧) * (1 + X ^ 2) = 1 + 1 + 1 + X ^ 2 + X ^ 2 + X ^ 2 := by ring
  rw [hl, hr]
  ext n
  simp only [map_add, map_sub, coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow, a_closed]
  obtain ⟨q, h | h | h⟩ : ∃ q, n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 := ⟨n / 3, by omega⟩ <;>
  · subst h
    split_ifs <;> first | contradiction | omega

theorem floor_part (n : ℕ) : (a n : ℤ) = 3 * ⌊(2 * n : ℝ) / 3⌋ + 3 := by
  have hf : ⌊(2 * n : ℝ) / 3⌋ = ((2 * n / 3 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    have h1 : ((2 * n / 3 : ℕ) : ℝ) * 3 ≤ 2 * n := by
      exact_mod_cast (by omega : (2 * n / 3) * 3 ≤ 2 * n)
    have h2 : (2 * n : ℝ) < ((2 * n / 3 : ℕ) : ℝ) * 3 + 3 := by
      exact_mod_cast (by omega : 2 * n < (2 * n / 3) * 3 + 3)
    simp only [Int.cast_natCast]
    constructor
    · rw [le_div_iff₀ (by norm_num)]
      linarith
    · rw [div_lt_iff₀ (by norm_num)]
      linarith
  rw [hf, a_closed]
  push_cast
  ring

theorem sin_part (n : ℕ) : (a n : ℝ) =
    2 * ((n : ℝ) + 1 + Real.sin (2 * ((n : ℝ) + 1) * Real.pi / 3) / Real.sqrt 3) := by
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  rw [a_closed]
  obtain ⟨q, h | h | h⟩ : ∃ q, n = 3 * q ∨ n = 3 * q + 1 ∨ n = 3 * q + 2 := ⟨n / 3, by omega⟩
  · subst h
    have e : 2 * (3 * q) / 3 = 2 * q := by omega
    have ang : 2 * (((3 * q : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (Real.pi - Real.pi / 3) + (q : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [e, ang, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub, Real.sin_pi_div_three]
    field_simp
    push_cast
    ring
  · subst h
    have e : 2 * (3 * q + 1) / 3 = 2 * q := by omega
    have ang : 2 * (((3 * q + 1 : ℕ) : ℝ) + 1) * Real.pi / 3 =
        (Real.pi / 3 + Real.pi) + (q : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [e, ang, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_three]
    field_simp
    push_cast
    ring
  · subst h
    have e : 2 * (3 * q + 2) / 3 = 2 * q + 1 := by omega
    have ang : 2 * (((3 * q + 2 : ℕ) : ℝ) + 1) * Real.pi / 3 =
        0 + ((q + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [e, ang, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    push_cast
    ring

end A136289Proof

open OMA.S_oeis_a136289 A136289Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a136289.main := by
  refine ⟨?_, gf, ?_, floor_part, sin_part⟩
  · intro n hn
    rw [a_closed, a_closed]
    omega
  · intro n
    rw [a_closed]
    omega

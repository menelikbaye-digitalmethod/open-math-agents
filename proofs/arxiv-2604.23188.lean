import OMAStatements.S_arxiv_2604_23188

open OMA.S_arxiv_2604_23188

namespace OMA.P_arxiv_2604_23188

section WordBasics

@[simp] lemma countA_append (u v : List Bool) : countA (u ++ v) = countA u + countA v := by
  simp [countA, List.count_append]

@[simp] lemma countB_append (u v : List Bool) : countB (u ++ v) = countB u + countB v := by
  simp [countB, List.count_append]

@[simp] lemma countA_nil : countA [] = 0 := rfl
@[simp] lemma countB_nil : countB [] = 0 := rfl

@[simp] lemma countA_cons_true (t : List Bool) : countA (true :: t) = countA t + 1 := by
  simp [countA]

@[simp] lemma countA_cons_false (t : List Bool) : countA (false :: t) = countA t := by
  simp [countA]

@[simp] lemma countB_cons_true (t : List Bool) : countB (true :: t) = countB t := by
  simp [countB]

@[simp] lemma countB_cons_false (t : List Bool) : countB (false :: t) = countB t + 1 := by
  simp [countB]

lemma countA_singleton_true : countA [true] = 1 := rfl
lemma countA_singleton_false : countA [false] = 0 := rfl

@[simp] lemma countA_replicate_true (n : ℕ) : countA (List.replicate n true) = n := by
  simp [countA]

@[simp] lemma countA_replicate_false (n : ℕ) : countA (List.replicate n false) = 0 := by
  simp [countA, List.count_replicate]

@[simp] lemma countB_replicate_true (n : ℕ) : countB (List.replicate n true) = 0 := by
  simp [countB, List.count_replicate]

@[simp] lemma countB_replicate_false (n : ℕ) : countB (List.replicate n false) = n := by
  simp [countB]

lemma countA_reverse (w : List Bool) : countA w.reverse = countA w := by
  simp [countA, List.count_reverse]

lemma countA_add_countB (w : List Bool) : countA w + countB w = w.length := by
  induction w with
  | nil => rfl
  | cons c t ih =>
    cases c <;> simp <;> omega

lemma eq_replicate_false_of_countA_zero {w : List Bool} (h : countA w = 0) :
    w = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons c t ih =>
    cases c
    · simp only [countA_cons_false] at h
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (false :: ·) (ih h)
    · simp only [countA_cons_true] at h
      omega

lemma eq_replicate_true_of_countB_zero {w : List Bool} (h : countB w = 0) :
    w = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons c t ih =>
    cases c
    · simp only [countB_cons_false] at h
      omega
    · simp only [countB_cons_true] at h
      rw [List.length_cons, List.replicate_succ]
      exact congrArg (true :: ·) (ih h)

lemma split_first_true {w : List Bool} (h : 0 < countA w) :
    ∃ (i : ℕ) (r : List Bool), w = List.replicate i false ++ [true] ++ r ∧
      countA r = countA w - 1 := by
  induction w with
  | nil => simp at h
  | cons c t ih =>
    cases c
    · simp only [countA_cons_false] at h ⊢
      rcases ih h with ⟨i, r, ht, hcr⟩
      refine ⟨i + 1, r, ?_, hcr⟩
      rw [ht, List.replicate_succ]
      simp [List.cons_append]
    · simp only [countA_cons_true] at h ⊢
      exact ⟨0, t, by simp, by omega⟩

lemma decomp_one_a {w : List Bool} (h : countA w = 1) :
    ∃ i j : ℕ, w = List.replicate i false ++ [true] ++ List.replicate j false := by
  rcases split_first_true (by omega : 0 < countA w) with ⟨i, r, hw, hcr⟩
  rw [h] at hcr
  have hr := eq_replicate_false_of_countA_zero hcr
  exact ⟨i, r.length, by rw [hw]; exact congrArg (fun z => List.replicate i false ++ [true] ++ z) hr⟩

lemma decomp_two_a {w : List Bool} (h : countA w = 2) :
    ∃ i j k : ℕ, w = List.replicate i false ++ [true] ++ List.replicate j false ++ [true] ++
      List.replicate k false := by
  rcases split_first_true (by omega : 0 < countA w) with ⟨i, r, hw, hcr⟩
  rw [h] at hcr
  rcases decomp_one_a hcr with ⟨j, k, hr⟩
  refine ⟨i, j, k, ?_⟩
  rw [hw, hr]
  simp [List.append_assoc]

lemma decomp_three_a {w : List Bool} (h : countA w = 3) :
    ∃ s i j t : ℕ, w = List.replicate s false ++ [true] ++ List.replicate i false ++ [true] ++
      List.replicate j false ++ [true] ++ List.replicate t false := by
  rcases split_first_true (by omega : 0 < countA w) with ⟨s, r, hw, hcr⟩
  rw [h] at hcr
  rcases decomp_two_a hcr with ⟨i, j, t, hr⟩
  refine ⟨s, i, j, t, ?_⟩
  rw [hw, hr]
  simp [List.append_assoc]

lemma mem_factors_iff (u w : List Bool) : u ∈ factors w ↔ u <:+: w := by
  unfold factors
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, l⟩, _, rfl⟩
    refine ⟨w.take i, (w.drop i).drop l, ?_⟩
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rintro ⟨p, s, rfl⟩
    refine ⟨(p.length, u.length), ?_, ?_⟩
    · rw [Finset.product_eq_sprod, Finset.mem_product, Finset.mem_range, Finset.mem_range]
      simp only [List.length_append]
      omega
    · rw [List.append_assoc, List.drop_left, List.take_left]

lemma isAbelianSquareB_iff (u : List Bool) : isAbelianSquareB u = true ↔ IsAbelianSquare u := by
  unfold isAbelianSquareB IsAbelianSquare
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨heven, hpos, hcnt⟩
    refine ⟨u.take (u.length / 2), u.drop (u.length / 2), ?_, ?_, hcnt, ?_⟩
    · simp only [List.length_take, List.length_drop]; omega
    · simp only [List.length_take]; omega
    · exact (List.take_append_drop _ _).symm
  · rintro ⟨x, y, hlen, hpos, hcnt, rfl⟩
    have hhalf : (x ++ y).length / 2 = x.length := by simp only [List.length_append]; omega
    refine ⟨by simp only [List.length_append]; omega, by simp only [List.length_append]; omega, ?_⟩
    rw [hhalf, List.take_left, List.drop_left]
    exact hcnt

lemma mem_abelianSquares_iff (u w : List Bool) :
    u ∈ abelianSquares w ↔ u <:+: w ∧ IsAbelianSquare u := by
  unfold abelianSquares
  rw [Finset.mem_filter, mem_factors_iff, isAbelianSquareB_iff]

lemma theta_mono_infix {u w : List Bool} (h : u <:+: w) : theta u ≤ theta w := by
  unfold theta
  refine Finset.card_le_card fun x hx => ?_
  rw [mem_abelianSquares_iff] at hx ⊢
  exact ⟨hx.1.trans h, hx.2⟩

lemma isAbelianSquare_reverse {u : List Bool} (h : IsAbelianSquare u) :
    IsAbelianSquare u.reverse := by
  rcases h with ⟨x, y, hlen, hpos, hcnt, rfl⟩
  refine ⟨y.reverse, x.reverse, by simp [hlen], by simp; omega, ?_, by simp⟩
  rw [countA_reverse, countA_reverse, hcnt]

lemma theta_reverse (w : List Bool) : theta w.reverse = theta w := by
  unfold theta
  refine Finset.card_bij (fun u _ => u.reverse) ?_ ?_ ?_
  · intro u hu
    rw [mem_abelianSquares_iff] at hu ⊢
    exact ⟨by simpa using List.reverse_infix.mpr hu.1, isAbelianSquare_reverse hu.2⟩
  · intro u1 _ u2 _ h
    exact List.reverse_injective h
  · intro u hu
    rw [mem_abelianSquares_iff] at hu
    refine ⟨u.reverse, ?_, List.reverse_reverse u⟩
    rw [mem_abelianSquares_iff]
    exact ⟨List.reverse_infix.mpr hu.1, isAbelianSquare_reverse hu.2⟩

lemma isAbelianSquare_replicate (c : Bool) {m : ℕ} (hm : 0 < m) :
    IsAbelianSquare (List.replicate (2 * m) c) := by
  refine ⟨List.replicate m c, List.replicate m c, by simp, by simp [hm], rfl, ?_⟩
  rw [← List.replicate_add]
  congr 1
  omega

lemma isAbelianSquare_even_countA {u : List Bool} (h : IsAbelianSquare u) :
    countA u % 2 = 0 ∧ countB u % 2 = 0 := by
  rcases h with ⟨x, y, hlen, _, hcnt, rfl⟩
  have hB : countB x = countB y := by
    have hx := countA_add_countB x
    have hy := countA_add_countB y
    omega
  rw [countA_append, countB_append, hcnt, hB]
  omega

lemma not_trivial_of_pos_counts {u : List Bool} (ha : 0 < countA u) (hb : 0 < countB u) :
    ¬ IsTrivialAbelianSquare u := by
  rintro ⟨c, m, _, rfl⟩
  cases c
  · simp [countA_replicate_false] at ha
  · simp [countB_replicate_true] at hb

lemma replicate_infix_replicate_iff {m n : ℕ} {c : Bool} :
    List.replicate m c <:+: List.replicate n c ↔ m ≤ n := by
  constructor
  · intro h
    have := h.length_le
    simpa using this
  · intro h
    refine ⟨[], List.replicate (n - m) c, ?_⟩
    simp only [List.nil_append, ← List.replicate_add]
    congr 1
    omega

lemma replicate_infix_split {m i : ℕ} {c d : Bool} {r : List Bool} (hcd : c ≠ d)
    (hin : List.replicate m c <:+: List.replicate i c ++ [d] ++ r) :
    m ≤ i ∨ List.replicate m c <:+: r := by
  rcases hin with ⟨p, s, heq⟩
  by_cases hp : p.length + m ≤ i
  · left; omega
  · by_cases hp2 : p.length ≤ i
    · exfalso
      have hget1 : (List.replicate i c ++ [d] ++ r)[i]? = some d := by
        rw [List.append_assoc, List.getElem?_append_right (by simp)]
        simp
      have hget2 : (p ++ List.replicate m c ++ s)[i]? = some c := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_append_left (by simp; omega)]
        simp [show i - p.length < m by omega]
      have hsame := congrArg (·[i]?) heq
      rw [hget1, hget2] at hsame
      exact hcd (Option.some.inj hsame)
    · right
      have hdrop : (List.replicate i c ++ [d] ++ r).drop (i + 1) = r := by
        have hlen : (List.replicate i c ++ [d]).length = i + 1 := by simp
        rw [← hlen, List.drop_left]
      have hdrop2 : (p ++ List.replicate m c ++ s).drop (i + 1) =
          p.drop (i + 1) ++ List.replicate m c ++ s := by
        rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.append_assoc]
      rw [← heq, hdrop2] at hdrop
      exact ⟨p.drop (i + 1), s, hdrop⟩

lemma replicate_infix_rev_split {m i : ℕ} {c d : Bool} {l : List Bool} (hcd : c ≠ d)
    (hin : List.replicate m c <:+: l ++ [d] ++ List.replicate i c) :
    List.replicate m c <:+: l ∨ m ≤ i := by
  have hrev := List.reverse_infix.mpr hin
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.append_assoc] at hrev
  rw [← List.append_assoc (List.replicate i c) [d] l.reverse] at hrev
  rcases replicate_infix_split hcd hrev with hle | hr
  · exact Or.inr hle
  · left
    have h2 := List.reverse_infix.mpr hr
    simpa using h2

lemma card_b_squares_le {w : List Bool} {k : ℕ} (h : List.replicate k false <:+: w) :
    k / 2 ≤ ((abelianSquares w).filter fun u => countA u = 0).card := by
  let S : Finset (List Bool) :=
    (Finset.range (k / 2)).image fun t => List.replicate (2 * (t + 1)) false
  have hScard : S.card = k / 2 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have := congrArg List.length hab
      simp at this
      omega
  have hsub : S ⊆ (abelianSquares w).filter fun u => countA u = 0 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    rw [Finset.mem_filter, mem_abelianSquares_iff]
    refine ⟨⟨?_, isAbelianSquare_replicate false (by omega)⟩, countA_replicate_false _⟩
    exact (replicate_infix_replicate_iff.mpr (by omega)).trans h
  calc k / 2 = S.card := hScard.symm
    _ ≤ ((abelianSquares w).filter fun u => countA u = 0).card := Finset.card_le_card hsub

lemma card_a_squares_le {w : List Bool} {k : ℕ} (h : List.replicate k true <:+: w) :
    k / 2 ≤ ((abelianSquares w).filter fun u => countB u = 0).card := by
  let S : Finset (List Bool) :=
    (Finset.range (k / 2)).image fun t => List.replicate (2 * (t + 1)) true
  have hScard : S.card = k / 2 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have := congrArg List.length hab
      simp at this
      omega
  have hsub : S ⊆ (abelianSquares w).filter fun u => countB u = 0 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    rw [Finset.mem_filter, mem_abelianSquares_iff]
    refine ⟨⟨?_, isAbelianSquare_replicate true (by omega)⟩, countB_replicate_true _⟩
    exact (replicate_infix_replicate_iff.mpr (by omega)).trans h
  calc k / 2 = S.card := hScard.symm
    _ ≤ ((abelianSquares w).filter fun u => countB u = 0).card := Finset.card_le_card hsub

lemma card_b_squares_eq_of_bound {w : List Bool} {k : ℕ}
    (hmax : ∀ m, List.replicate m false <:+: w → m ≤ k) (hach : List.replicate k false <:+: w) :
    ((abelianSquares w).filter fun u => countA u = 0).card = k / 2 := by
  let S : Finset (List Bool) :=
    (Finset.range (k / 2)).image fun t => List.replicate (2 * (t + 1)) false
  have hScard : S.card = k / 2 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have := congrArg List.length hab
      simp at this
      omega
  have heq : (abelianSquares w).filter (fun u => countA u = 0) = S := by
    ext u
    rw [Finset.mem_filter, mem_abelianSquares_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨hin, hab⟩, hca⟩
      have hu := eq_replicate_false_of_countA_zero hca
      rcases hab with ⟨x, y, hlen, hpos, _, hxy⟩
      have hulen : u.length = 2 * x.length := by rw [hxy, List.length_append]; omega
      have hle := hmax u.length (hu ▸ hin)
      refine ⟨x.length - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [hu, hulen]
      congr 1
      omega
    · rintro ⟨t, ht, rfl⟩
      rw [Finset.mem_range] at ht
      refine ⟨⟨(replicate_infix_replicate_iff.mpr (by omega)).trans hach,
        isAbelianSquare_replicate false (by omega)⟩, countA_replicate_false _⟩
  rw [heq, hScard]

lemma card_a_squares_eq_of_bound {w : List Bool} {k : ℕ}
    (hmax : ∀ m, List.replicate m true <:+: w → m ≤ k) (hach : List.replicate k true <:+: w) :
    ((abelianSquares w).filter fun u => countB u = 0).card = k / 2 := by
  let S : Finset (List Bool) :=
    (Finset.range (k / 2)).image fun t => List.replicate (2 * (t + 1)) true
  have hScard : S.card = k / 2 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have := congrArg List.length hab
      simp at this
      omega
  have heq : (abelianSquares w).filter (fun u => countB u = 0) = S := by
    ext u
    rw [Finset.mem_filter, mem_abelianSquares_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨hin, hab⟩, hcb⟩
      have hu := eq_replicate_true_of_countB_zero hcb
      rcases hab with ⟨x, y, hlen, hpos, _, hxy⟩
      have hulen : u.length = 2 * x.length := by rw [hxy, List.length_append]; omega
      have hle := hmax u.length (hu ▸ hin)
      refine ⟨x.length - 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [hu, hulen]
      congr 1
      omega
    · rintro ⟨t, ht, rfl⟩
      rw [Finset.mem_range] at ht
      refine ⟨⟨(replicate_infix_replicate_iff.mpr (by omega)).trans hach,
        isAbelianSquare_replicate true (by omega)⟩, countB_replicate_true _⟩
  rw [heq, hScard]

end WordBasics

section Thm2_3_4

/-- Theorem 2 (3-run theorem): Any word containing `a^{i₁} b^{j₁} a^{i₂} b^{j₂} a^{i₃}`
with positive exponents contains a non-trivial abelian square. -/
theorem thm_three_runs (w : List Bool) (i₁ j₁ i₂ j₂ i₃ : ℕ)
    (hi₁ : 0 < i₁) (hj₁ : 0 < j₁) (hi₂ : 0 < i₂) (hj₂ : 0 < j₂) (hi₃ : 0 < i₃)
    (hin : (List.replicate i₁ true ++ List.replicate j₁ false ++ List.replicate i₂ true ++
      List.replicate j₂ false ++ List.replicate i₃ true) <:+: w) :
    ∃ u, u <:+: w ∧ IsAbelianSquare u ∧ ¬ IsTrivialAbelianSquare u := by
  by_cases hle : j₁ ≤ j₂
  · by_cases hev : i₂ % 2 = 0
    · let u := List.replicate j₁ false ++ List.replicate i₂ true ++ List.replicate j₁ false
      refine ⟨u, ?_, ?_, ?_⟩
      · have hsub : u <:+: List.replicate i₁ true ++ List.replicate j₁ false ++
            List.replicate i₂ true ++ List.replicate j₂ false ++ List.replicate i₃ true := by
          refine ⟨List.replicate i₁ true, List.replicate (j₂ - j₁) false ++ List.replicate i₃ true, ?_⟩
          have hj : List.replicate j₂ false = List.replicate j₁ false ++ List.replicate (j₂ - j₁) false := by
            rw [← List.replicate_add]; congr 1; omega
          simp only [u, hj, List.append_assoc]
        exact hsub.trans hin
      · refine ⟨List.replicate j₁ false ++ List.replicate (i₂ / 2) true,
          List.replicate (i₂ / 2) true ++ List.replicate j₁ false, ?_, ?_, ?_, ?_⟩
        · simp; omega
        · simp; omega
        · simp
        · have hi : List.replicate i₂ true =
              List.replicate (i₂ / 2) true ++ List.replicate (i₂ / 2) true := by
            rw [← List.replicate_add]; congr 1; omega
          simp only [u, hi, List.append_assoc]
      · refine not_trivial_of_pos_counts ?_ ?_
        · simp [u]; omega
        · simp [u]; omega
    · let u := [true] ++ List.replicate j₁ false ++ List.replicate i₂ true ++ List.replicate j₁ false
      refine ⟨u, ?_, ?_, ?_⟩
      · have hsub : u <:+: List.replicate i₁ true ++ List.replicate j₁ false ++
            List.replicate i₂ true ++ List.replicate j₂ false ++ List.replicate i₃ true := by
          refine ⟨List.replicate (i₁ - 1) true,
            List.replicate (j₂ - j₁) false ++ List.replicate i₃ true, ?_⟩
          have hi1 : List.replicate i₁ true = List.replicate (i₁ - 1) true ++ [true] := by
            have := List.replicate_add (i₁ - 1) 1 true
            rw [show i₁ - 1 + 1 = i₁ by omega] at this
            simpa using this
          have hj : List.replicate j₂ false = List.replicate j₁ false ++ List.replicate (j₂ - j₁) false := by
            rw [← List.replicate_add]; congr 1; omega
          simp only [u, hi1, hj, List.append_assoc]
        exact hsub.trans hin
      · refine ⟨[true] ++ List.replicate j₁ false ++ List.replicate (i₂ / 2) true,
          List.replicate (i₂ / 2 + 1) true ++ List.replicate j₁ false, ?_, ?_, ?_, ?_⟩
        · simp; omega
        · simp
        · simp
        · have hi : List.replicate i₂ true =
              List.replicate (i₂ / 2) true ++ List.replicate (i₂ / 2 + 1) true := by
            rw [← List.replicate_add]; congr 1; omega
          simp only [u, hi, List.append_assoc]
      · refine not_trivial_of_pos_counts ?_ ?_
        · simp [u]
        · simp [u]; omega
  · have hlt : j₂ ≤ j₁ := by omega
    by_cases hev : i₂ % 2 = 0
    · let u := List.replicate j₂ false ++ List.replicate i₂ true ++ List.replicate j₂ false
      refine ⟨u, ?_, ?_, ?_⟩
      · have hsub : u <:+: List.replicate i₁ true ++ List.replicate j₁ false ++
            List.replicate i₂ true ++ List.replicate j₂ false ++ List.replicate i₃ true := by
          refine ⟨List.replicate i₁ true ++ List.replicate (j₁ - j₂) false,
            List.replicate i₃ true, ?_⟩
          have hj : List.replicate j₁ false = List.replicate (j₁ - j₂) false ++ List.replicate j₂ false := by
            rw [← List.replicate_add]; congr 1; omega
          simp only [u, hj, List.append_assoc]
        exact hsub.trans hin
      · refine ⟨List.replicate j₂ false ++ List.replicate (i₂ / 2) true,
          List.replicate (i₂ / 2) true ++ List.replicate j₂ false, ?_, ?_, ?_, ?_⟩
        · simp; omega
        · simp; omega
        · simp
        · have hi : List.replicate i₂ true =
              List.replicate (i₂ / 2) true ++ List.replicate (i₂ / 2) true := by
            rw [← List.replicate_add]; congr 1; omega
          simp only [u, hi, List.append_assoc]
      · refine not_trivial_of_pos_counts ?_ ?_
        · simp [u]; omega
        · simp [u]; omega
    · let u := List.replicate j₂ false ++ List.replicate i₂ true ++ List.replicate j₂ false ++ [true]
      refine ⟨u, ?_, ?_, ?_⟩
      · have hsub : u <:+: List.replicate i₁ true ++ List.replicate j₁ false ++
            List.replicate i₂ true ++ List.replicate j₂ false ++ List.replicate i₃ true := by
          refine ⟨List.replicate i₁ true ++ List.replicate (j₁ - j₂) false,
            List.replicate (i₃ - 1) true, ?_⟩
          have hi3 : List.replicate i₃ true = [true] ++ List.replicate (i₃ - 1) true := by
            have := List.replicate_add 1 (i₃ - 1) true
            rw [show 1 + (i₃ - 1) = i₃ by omega] at this
            simpa using this
          have hj : List.replicate j₁ false = List.replicate (j₁ - j₂) false ++ List.replicate j₂ false := by
            rw [← List.replicate_add]; congr 1; omega
          simp only [u, hi3, hj, List.append_assoc]
        exact hsub.trans hin
      · refine ⟨List.replicate j₂ false ++ List.replicate (i₂ / 2 + 1) true,
          List.replicate (i₂ / 2) true ++ List.replicate j₂ false ++ [true], ?_, ?_, ?_, ?_⟩
        · simp; omega
        · simp
        · simp
        · have hi : List.replicate i₂ true =
              List.replicate (i₂ / 2 + 1) true ++ List.replicate (i₂ / 2) true := by
            rw [← List.replicate_add]; congr 1; omega
          simp only [u, hi, List.append_assoc]
      · refine not_trivial_of_pos_counts ?_ ?_
        · simp [u]
        · simp [u]; omega

lemma theta_replicate_false (n : ℕ) : theta (List.replicate n false) = n / 2 := by
  unfold theta
  have hall : (abelianSquares (List.replicate n false)).filter (fun u => countA u = 0) =
      abelianSquares (List.replicate n false) := by
    rw [Finset.filter_eq_self]
    intro u hu
    rw [mem_abelianSquares_iff] at hu
    rcases hu.1 with ⟨p, s, heq⟩
    have hca := congrArg countA heq
    simp only [countA_replicate_false, countA_append] at hca
    omega
  rw [← hall]
  exact card_b_squares_eq_of_bound (fun m hm => replicate_infix_replicate_iff.mp hm) List.infix_rfl

/-- Theorem 3: `M(0, n) = ⌊n / 2⌋`. -/
theorem thm_x0 (n : ℕ) (_hn : 1 ≤ n) :
    (∀ w : List Bool, w.length = n → countA w = 0 → theta w = n / 2) ∧
    (∃ w : List Bool, w.length = n ∧ countA w = 0 ∧ theta w = n / 2) := by
  refine ⟨?_, ⟨List.replicate n false, by simp, countA_replicate_false n, theta_replicate_false n⟩⟩
  intro w hlen hca
  have hw := eq_replicate_false_of_countA_zero hca
  rw [hw, hlen]
  exact theta_replicate_false n

lemma theta_one_a_eq (i j : ℕ) :
    theta (List.replicate i false ++ [true] ++ List.replicate j false) = max i j / 2 := by
  let w := List.replicate i false ++ [true] ++ List.replicate j false
  have hcw : countA w = 1 := by simp [w]
  have hall : (abelianSquares w).filter (fun u => countA u = 0) = abelianSquares w := by
    rw [Finset.filter_eq_self]
    intro u hu
    rw [mem_abelianSquares_iff] at hu
    rcases hu.1 with ⟨p, s, heq⟩
    have hca := congrArg countA heq
    rw [hcw, countA_append, countA_append] at hca
    have hev := (isAbelianSquare_even_countA hu.2).1
    omega
  unfold theta
  rw [← hall]
  refine card_b_squares_eq_of_bound ?_ ?_
  · intro m hm
    rcases replicate_infix_split (by decide : false ≠ true) hm with h1 | h2
    · omega
    · have := replicate_infix_replicate_iff.mp h2; omega
  · by_cases hij : i ≤ j
    · rw [max_eq_right hij]
      exact ⟨List.replicate i false ++ [true], [], by simp [w]⟩
    · rw [max_eq_left (by omega)]
      exact ⟨[], [true] ++ List.replicate j false, by simp [w, List.append_assoc]⟩

/-- Theorem 4: `M(1, n) = ⌊n / 4⌋`. -/
theorem thm_x1 (n : ℕ) (hn : 1 ≤ n) :
    (∀ w : List Bool, w.length = n → countA w = 1 → n / 4 ≤ theta w) ∧
    (∃ w : List Bool, w.length = n ∧ countA w = 1 ∧ theta w = n / 4) := by
  constructor
  · intro w hlen hca
    rcases decomp_one_a hca with ⟨i, j, rfl⟩
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
    rw [theta_one_a_eq]
    omega
  · refine ⟨List.replicate (n / 2) false ++ [true] ++ List.replicate ((n - 1) / 2) false,
      ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
    · simp
    · rw [theta_one_a_eq]; omega

end Thm2_3_4

section Thm5

lemma abSq_two_a_mem {i j k x z : ℕ} (hx : x ≤ i) (hz : z ≤ k)
    (hpar : (x + z) % 2 = j % 2) (h1 : x ≤ z + j) (h2 : z ≤ x + j) :
    (List.replicate x false ++ [true] ++ List.replicate j false ++ [true] ++ List.replicate z false)
      ∈ (abelianSquares (List.replicate i false ++ [true] ++ List.replicate j false ++ [true] ++
        List.replicate k false)).filter (fun u => countA u = 2) := by
  rw [Finset.mem_filter, mem_abelianSquares_iff]
  refine ⟨⟨?_, ?_⟩, by simp⟩
  · refine ⟨List.replicate (i - x) false, List.replicate (k - z) false, ?_⟩
    have hi : List.replicate i false = List.replicate (i - x) false ++ List.replicate x false := by
      rw [← List.replicate_add]; congr 1; omega
    have hk : List.replicate k false = List.replicate z false ++ List.replicate (k - z) false := by
      rw [← List.replicate_add]; congr 1; omega
    simp only [hi, hk, List.append_assoc]
  · let y1 := (j + z - x) / 2
    let y2 := j - y1
    have hy : y1 + y2 = j := by omega
    have hbal : x + y1 = y2 + z := by omega
    refine ⟨List.replicate x false ++ [true] ++ List.replicate y1 false,
      List.replicate y2 false ++ [true] ++ List.replicate z false, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
    · simp
    · simp
    · have hj : List.replicate j false = List.replicate y1 false ++ List.replicate y2 false := by
        rw [← List.replicate_add, hy]
      simp only [hj, List.append_assoc]

lemma two_a_factor_inj {j x1 z1 x2 z2 : ℕ}
    (h : List.replicate x1 false ++ [true] ++ List.replicate j false ++ [true] ++ List.replicate z1 false =
         List.replicate x2 false ++ [true] ++ List.replicate j false ++ [true] ++ List.replicate z2 false) :
    x1 = x2 ∧ z1 = z2 := by
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
  have hx : x1 = x2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (List.replicate x1 false ++ [true] ++ List.replicate j false ++ [true] ++
          List.replicate z1 false)[x1]? = some true := by
        simp only [List.append_assoc]
        rw [List.getElem?_append_right (by simp)]
        simp
      have h2 : (List.replicate x2 false ++ [true] ++ List.replicate j false ++ [true] ++
          List.replicate z2 false)[x1]? = some false := by
        simp only [List.append_assoc]
        rw [List.getElem?_append_left (by simp; omega)]
        simp [hlt]
      have hsame := congrArg (·[x1]?) h
      rw [h1, h2] at hsame
      cases hsame
    · have h1 : (List.replicate x2 false ++ [true] ++ List.replicate j false ++ [true] ++
          List.replicate z2 false)[x2]? = some true := by
        simp only [List.append_assoc]
        rw [List.getElem?_append_right (by simp)]
        simp
      have h2 : (List.replicate x1 false ++ [true] ++ List.replicate j false ++ [true] ++
          List.replicate z1 false)[x2]? = some false := by
        simp only [List.append_assoc]
        rw [List.getElem?_append_left (by simp; omega)]
        simp [hgt]
      have hsame := congrArg (·[x2]?) h
      rw [h1, h2] at hsame
      cases hsame
  exact ⟨hx, by omega⟩

lemma card_parity_range (m p : ℕ) :
    (m + 1) / 2 ≤ ((Finset.range (m + 1)).filter fun x => x % 2 = p % 2).card := by
  let f : ℕ → ℕ := fun t => if p % 2 = 0 then 2 * t else 2 * t + 1
  let S : Finset ℕ := (Finset.range ((m + 1) / 2)).image f
  have hcard : S.card = (m + 1) / 2 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      simp only [f] at hab
      split_ifs at hab <;> omega
  have hsub : S ⊆ (Finset.range (m + 1)).filter fun x => x % 2 = p % 2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    rw [Finset.mem_filter, Finset.mem_range]
    simp only [f]
    split_ifs <;> omega
  calc (m + 1) / 2 = S.card := hcard.symm
    _ ≤ _ := Finset.card_le_card hsub

lemma two_a_lower_of_ge {i j k : ℕ} (hik : k ≤ i) :
    (i + j + k) / 2 ≤
      theta (List.replicate i false ++ [true] ++ List.replicate j false ++ [true] ++
        List.replicate k false) := by
  let w := List.replicate i false ++ [true] ++ List.replicate j false ++ [true] ++
    List.replicate k false
  let S0 := (abelianSquares w).filter fun u => countA u = 0
  let S2 := (abelianSquares w).filter fun u => countA u = 2
  have hdisj : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro u h0 h2
    rw [Finset.mem_filter] at h0 h2
    omega
  have hsub_tot : S0 ∪ S2 ⊆ abelianSquares w := Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _)
  have htot : S0.card + S2.card ≤ theta w := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub_tot
  let enc : ℕ × ℕ → List Bool := fun p =>
    List.replicate p.1 false ++ [true] ++ List.replicate j false ++ [true] ++ List.replicate p.2 false
  have henc_inj : Function.Injective enc := by
    rintro ⟨x1, z1⟩ ⟨x2, z2⟩ h
    have ⟨hx, hz⟩ := two_a_factor_inj h
    exact Prod.ext hx hz
  by_cases hji : i ≤ j
  · have hS0 : j / 2 ≤ S0.card := by
      refine card_b_squares_le ?_
      refine ⟨List.replicate i false ++ [true], [true] ++ List.replicate k false, ?_⟩
      simp [w, List.append_assoc]
    let P : Finset (ℕ × ℕ) :=
      (Finset.range (i + 1) ×ˢ Finset.range (k + 1)).filter
        fun p => (p.1 + p.2) % 2 = j % 2
    have hPsub : P.image enc ⊆ S2 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨x, z⟩, hp, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
      exact abSq_two_a_mem (by omega) (by omega) hp.2 (by omega) (by omega)
    have hPcard : (k + 1) * ((i + 1) / 2) ≤ P.card := by
      have hsum : P.card = ∑ z ∈ Finset.range (k + 1),
          ((Finset.range (i + 1)).filter fun x => (x + z) % 2 = j % 2).card := by
        simp only [P, Finset.card_filter, Finset.sum_product_right]
      rw [hsum]
      calc (k + 1) * ((i + 1) / 2) = ∑ _z ∈ Finset.range (k + 1), ((i + 1) / 2) := by simp
        _ ≤ ∑ z ∈ Finset.range (k + 1),
            ((Finset.range (i + 1)).filter fun x => (x + z) % 2 = j % 2).card := by
          refine Finset.sum_le_sum fun z _ => ?_
          have heq : ((Finset.range (i + 1)).filter fun x => (x + z) % 2 = j % 2) =
              ((Finset.range (i + 1)).filter fun x => x % 2 = (j + z) % 2) := by
            ext x; simp only [Finset.mem_filter]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
          rw [heq]
          exact card_parity_range i (j + z)
    have hS2 : (k + 1) * ((i + 1) / 2) ≤ S2.card := by
      calc (k + 1) * ((i + 1) / 2) ≤ P.card := hPcard
        _ = (P.image enc).card := (Finset.card_image_of_injective P henc_inj).symm
        _ ≤ S2.card := Finset.card_le_card hPsub
    have harith : (i + j + k) / 2 ≤ j / 2 + (k + 1) * ((i + 1) / 2) := by
      by_cases hi0 : i = 0
      · have hk0 : k = 0 := by omega
        subst hi0; subst hk0; simp
      · have h1 : 1 ≤ (i + 1) / 2 := by omega
        have h2 : i / 2 ≤ (i + 1) / 2 := by omega
        have h3 : k * 1 ≤ k * ((i + 1) / 2) := Nat.mul_le_mul_left k h1
        have h4 : (k + 1) * ((i + 1) / 2) = k * ((i + 1) / 2) + (i + 1) / 2 := by ring
        omega
    exact le_trans harith (le_trans (Nat.add_le_add hS0 hS2) htot)
  · have hS0 : i / 2 ≤ S0.card := by
      refine card_b_squares_le ?_
      refine ⟨[], [true] ++ List.replicate j false ++ [true] ++ List.replicate k false, ?_⟩
      simp [w, List.append_assoc]
    let A : Finset (ℕ × ℕ) := (Finset.range (j / 2 + 1)).image fun t => (j % 2 + 2 * t, 0)
    let B : Finset (ℕ × ℕ) := (Finset.range k).image fun t =>
      if j % 2 = 0 then (t + 1, t + 1) else (t, t + 1)
    have hAcard : A.card = j / 2 + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have h1 := congrArg Prod.fst hab
        dsimp at h1
        omega
    have hBcard : B.card = k := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have h2 := congrArg Prod.snd hab
        dsimp at h2
        by_cases hj : j % 2 = 0 <;> simp [hj] at h2 <;> omega
    have hABdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      rcases Finset.mem_image.mp hpA with ⟨t1, _, rfl⟩
      rcases Finset.mem_image.mp hpB with ⟨t2, _, hEq⟩
      have h2 := congrArg Prod.snd hEq
      dsimp at h2
      by_cases hj : j % 2 = 0 <;> simp [hj] at h2
    have hABsub : (A ∪ B).image enc ⊆ S2 := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      rcases Finset.mem_union.mp hp with hpA | hpB
      · rcases Finset.mem_image.mp hpA with ⟨t, ht, rfl⟩
        rw [Finset.mem_range] at ht
        exact abSq_two_a_mem (by omega) (by omega) (by omega) (by omega) (by omega)
      · rcases Finset.mem_image.mp hpB with ⟨t, ht, rfl⟩
        rw [Finset.mem_range] at ht
        split_ifs with hj0
        · exact abSq_two_a_mem (by omega) (by omega) (by omega) (by omega) (by omega)
        · exact abSq_two_a_mem (by omega) (by omega) (by omega) (by omega) (by omega)
    have hS2 : j / 2 + 1 + k ≤ S2.card := by
      calc j / 2 + 1 + k = (A ∪ B).card := by
            rw [Finset.card_union_of_disjoint hABdisj, hAcard, hBcard]
        _ = ((A ∪ B).image enc).card := (Finset.card_image_of_injective _ henc_inj).symm
        _ ≤ S2.card := Finset.card_le_card hABsub
    have harith : (i + j + k) / 2 ≤ i / 2 + (j / 2 + 1 + k) := by omega
    exact le_trans harith (le_trans (Nat.add_le_add hS0 hS2) htot)

lemma two_a_lower_all (i j k : ℕ) :
    (i + j + k) / 2 ≤
      theta (List.replicate i false ++ [true] ++ List.replicate j false ++ [true] ++
        List.replicate k false) := by
  by_cases hik : k ≤ i
  · exact two_a_lower_of_ge hik
  · have hki : i ≤ k := by omega
    have hrev := two_a_lower_of_ge (j := j) hki
    have hwrev : (List.replicate k false ++ [true] ++ List.replicate j false ++ [true] ++
        List.replicate i false).reverse =
        List.replicate i false ++ [true] ++ List.replicate j false ++ [true] ++
        List.replicate k false := by
      simp [List.append_assoc]
    rw [← theta_reverse, hwrev] at hrev
    have hcomm : k + j + i = i + j + k := by omega
    rw [hcomm] at hrev
    exact hrev

lemma two_a_abSq_upper_odd (m : ℕ) :
    theta ([true] ++ List.replicate (2 * m + 1) false ++ [true]) = m := by
  let w := [true] ++ List.replicate (2 * m + 1) false ++ [true]
  have hcw : countA w = 2 := by simp [w]
  have hno2 : ∀ u ∈ abelianSquares w, countA u = 0 := by
    intro u hu
    rw [mem_abelianSquares_iff] at hu
    have hev := (isAbelianSquare_even_countA hu.2).1
    rcases hu.1 with ⟨p, s, heq⟩
    have hca := congrArg countA heq
    rw [hcw, countA_append, countA_append] at hca
    by_cases hu0 : countA u = 0
    · exact hu0
    · exfalso
      have hu2 : countA u = 2 := by omega
      have hp0 : countA p = 0 := by omega
      have hs0 : countA s = 0 := by omega
      have hp_nil : p = [] := by
        cases p with
        | nil => rfl
        | cons c pt =>
          have hsame := congrArg (·[0]?) heq
          simp only [w, List.append_assoc, List.cons_append, List.nil_append,
            List.getElem?_cons_zero] at hsame
          have hc : c = true := Option.some.inj hsame
          subst hc
          simp at hp0
      have hs_nil : s = [] := by
        cases hsr : s.reverse with
        | nil => exact List.reverse_eq_nil_iff.mp hsr
        | cons c st =>
          have hrev := congrArg List.reverse heq
          simp only [w, List.reverse_append, hsr, List.reverse_cons, List.reverse_nil,
            List.reverse_replicate, List.nil_append, List.append_assoc, List.cons_append] at hrev
          have hsame := congrArg (·[0]?) hrev
          simp only [List.getElem?_cons_zero] at hsame
          have hc : c = true := Option.some.inj hsame
          subst hc
          have hcr := countA_reverse s
          rw [hsr] at hcr
          simp at hcr
          omega
      subst hp_nil; subst hs_nil
      simp only [List.nil_append, List.append_nil] at heq
      have hlen : u.length = 2 * m + 3 := by
        rw [heq]; simp [w]
      rcases hu.2 with ⟨x, y, hxy, _, _, rfl⟩
      simp only [List.length_append] at hlen
      omega
  have hall : (abelianSquares w).filter (fun u => countA u = 0) = abelianSquares w := by
    rw [Finset.filter_eq_self]
    exact hno2
  unfold theta
  rw [← hall]
  have hcard := card_b_squares_eq_of_bound (w := w) (k := 2 * m + 1)
    (fun k hk => by
      have hk1 : List.replicate k false <:+:
          List.replicate 0 false ++ [true] ++ (List.replicate (2 * m + 1) false ++ [true]) := by
        simpa [w, List.append_assoc] using hk
      rcases replicate_infix_split (by decide : false ≠ true) hk1 with h0 | hk2
      · omega
      · have hk3 : List.replicate k false <:+:
            List.replicate (2 * m + 1) false ++ [true] ++ [] := by simpa using hk2
        rcases replicate_infix_split (by decide : false ≠ true) hk3 with hle | hnil
        · exact hle
        · have := hnil.length_le; simp at this; omega)
    ⟨[true], [true], by simp [w]⟩
  rw [hcard]
  omega

lemma two_a_abSq_upper_even (m : ℕ) :
    theta ([true, false, true] ++ List.replicate (2 * m + 1) false) = m + 1 := by
  let w := [true, false, true] ++ List.replicate (2 * m + 1) false
  have hcw : countA w = 2 := by simp [w]
  let S0 := (abelianSquares w).filter fun u => countA u = 0
  let S2 := (abelianSquares w).filter fun u => countA u = 2
  have hpart : abelianSquares w = S0 ∪ S2 := by
    ext u
    simp only [S0, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hu
      have hmem := hu
      rw [mem_abelianSquares_iff] at hu
      have hev := (isAbelianSquare_even_countA hu.2).1
      rcases hu.1 with ⟨p, s, heq⟩
      have hca := congrArg countA heq
      rw [hcw, countA_append, countA_append] at hca
      by_cases h0 : countA u = 0
      · exact Or.inl ⟨hmem, h0⟩
      · exact Or.inr ⟨hmem, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro u h0 h2
    rw [Finset.mem_filter] at h0 h2
    omega
  have hS0 : S0.card = m := by
    have hcard := card_b_squares_eq_of_bound (w := w) (k := 2 * m + 1)
      (fun k hk => by
        have hk1 : List.replicate k false <:+:
            List.replicate 0 false ++ [true] ++
            (List.replicate 1 false ++ [true] ++ List.replicate (2 * m + 1) false) := by
          simpa [w, List.append_assoc] using hk
        rcases replicate_infix_split (by decide : false ≠ true) hk1 with h0 | hk2
        · omega
        · rcases replicate_infix_split (by decide : false ≠ true) hk2 with h1 | hk3
          · omega
          · exact replicate_infix_replicate_iff.mp hk3)
      ⟨[true, false, true], [], by simp [w]⟩
    rw [hcard]; omega
  have hS2 : S2 = {[true, false, true, false]} := by
    ext u
    simp only [S2, Finset.mem_filter, mem_abelianSquares_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨p, s, heq⟩, hab⟩, hca⟩
      have hca_all := congrArg countA heq
      rw [hcw, countA_append, countA_append] at hca_all
      have hp0 : countA p = 0 := by omega
      have hp_nil : p = [] := by
        cases p with
        | nil => rfl
        | cons c pt =>
          have hsame := congrArg (·[0]?) heq
          simp only [w, List.append_assoc, List.cons_append, List.nil_append,
            List.getElem?_cons_zero] at hsame
          have hc : c = true := Option.some.inj hsame
          subst hc
          simp at hp0
      subst hp_nil
      simp only [List.nil_append] at heq
      have hulen : u.length = 4 := by
        rcases hab with ⟨x, y, hxy, hpos, hcx, rfl⟩
        have hx1 : countA x = 1 := by
          rw [countA_append] at hca; omega
        have hxlen : x.length ≤ 2 := by
          by_contra hgt
          have h3 : 3 ≤ x.length := by omega
          have htake := congrArg (List.take 3) heq
          have hw3 : w.take 3 = [true, false, true] := by simp [w]
          have hx3 : (x ++ y ++ s).take 3 = x.take 3 := by
            rw [List.append_assoc, List.take_append_of_le_length h3]
          rw [hw3, hx3] at htake
          have hca_x : countA (x.take 3) ≤ countA x := by
            have := congrArg countA (List.take_append_drop 3 x)
            rw [countA_append] at this
            omega
          rw [htake] at hca_x
          simp at hca_x
          omega
        have hxlen2 : 2 ≤ x.length := by
          by_contra hlt
          have h1 : x.length = 1 := by omega
          have htake := congrArg (List.take 2) heq
          have hw2 : w.take 2 = [true, false] := by simp [w]
          have hlen_xy : (x ++ y).length = 2 := by simp only [List.length_append]; omega
          have hxy2 : (x ++ y ++ s).take 2 = x ++ y := by
            rw [List.take_append_of_le_length (by omega)]
            exact List.take_of_length_le (by omega)
          rw [hw2, hxy2] at htake
          have hca2 := congrArg countA htake
          simp at hca2
          omega
        simp only [List.length_append]; omega
      have htake := congrArg (List.take 4) heq
      have hw4 : w.take 4 = [true, false, true, false] := by
        have hrep : List.replicate (2 * m + 1) false = false :: List.replicate (2 * m) false := by
          rw [List.replicate_succ]
        simp [w, hrep]
      have hu4 : (u ++ s).take 4 = u := by
        rw [List.take_append_of_le_length (by omega)]
        exact List.take_of_length_le (by omega)
      rw [hw4, hu4] at htake
      exact htake
    · rintro rfl
      refine ⟨⟨?_, ?_⟩, by decide⟩
      · refine ⟨[], List.replicate (2 * m) false, ?_⟩
        have hrep : List.replicate (2 * m + 1) false = false :: List.replicate (2 * m) false := by
          rw [List.replicate_succ]
        simp [w, hrep]
      · exact ⟨[true, false], [true, false], rfl, by decide, rfl, rfl⟩
  unfold theta
  rw [hpart, Finset.card_union_of_disjoint hdisj, hS0, hS2, Finset.card_singleton]

/-- Theorem 5: For `n ≥ 3`, `M(2, n) = ⌊(n - 2) / 2⌋`. -/
theorem thm_x2 (n : ℕ) (hn : 3 ≤ n) :
    (∀ w : List Bool, w.length = n → countA w = 2 → (n - 2) / 2 ≤ theta w) ∧
    (∃ w : List Bool, w.length = n ∧ countA w = 2 ∧ theta w = (n - 2) / 2) := by
  constructor
  · intro w hlen hca
    rcases decomp_two_a hca with ⟨i, j, k, rfl⟩
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
    have h := two_a_lower_all i j k
    have heq : i + j + k = n - 2 := by omega
    rw [heq] at h
    exact h
  · by_cases hpar : n % 2 = 1
    · let m := (n - 3) / 2
      refine ⟨[true] ++ List.replicate (2 * m + 1) false ++ [true], ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
      · simp
      · rw [two_a_abSq_upper_odd]; omega
    · let m := (n - 4) / 2
      refine ⟨[true, false, true] ++ List.replicate (2 * m + 1) false, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
        omega
      · simp
      · rw [two_a_abSq_upper_even]; omega

end Thm5

section Thm6

lemma card_ge_two_of_mem {S : Finset (List Bool)} {u1 u2 : List Bool}
    (h1 : u1 ∈ S) (h2 : u2 ∈ S) (hne : u1 ≠ u2) : 2 ≤ S.card := by
  have hsub : ({u1, u2} : Finset (List Bool)) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({u1, u2} : Finset (List Bool)).card := (Finset.card_pair hne).symm
    _ ≤ S.card := Finset.card_le_card hsub

lemma card_ge_three_of_mem {S : Finset (List Bool)} {u1 u2 u3 : List Bool}
    (h1 : u1 ∈ S) (h2 : u2 ∈ S) (h3 : u3 ∈ S) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3) :
    3 ≤ S.card := by
  have hsub : ({u1, u2, u3} : Finset (List Bool)) ⊆ S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({u1, u2, u3} : Finset (List Bool)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  calc 3 = ({u1, u2, u3} : Finset (List Bool)).card := hcard.symm
    _ ≤ S.card := Finset.card_le_card hsub

lemma three_a_case_ge11 {s i j t : ℕ} (hs : 3 ≤ s) (ht : 3 ≤ t) (hij : i + j ≤ 3)
    (hpos : 1 ≤ i + j) :
    s / 2 + 3 ≤
      theta (List.replicate s false ++ [true] ++ List.replicate i false ++ [true] ++
        List.replicate j false ++ [true] ++ List.replicate t false) := by
  set w := List.replicate s false ++ [true] ++ List.replicate i false ++ [true] ++
    List.replicate j false ++ [true] ++ List.replicate t false
  let S0 := (abelianSquares w).filter fun u => countA u = 0
  let S2 := (abelianSquares w).filter fun u => countA u = 2
  have hdisj : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro u h0 h2
    rw [Finset.mem_filter] at h0 h2
    omega
  have htot : S0.card + S2.card ≤ theta w := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))
  have hS0 : s / 2 ≤ S0.card := by
    refine card_b_squares_le ?_
    refine ⟨[], [true] ++ List.replicate i false ++ [true] ++ List.replicate j false ++ [true] ++
      List.replicate t false, ?_⟩
    simp [w, List.append_assoc]
  let u1 := List.replicate i false ++ [true] ++ List.replicate i false ++ [true]
  let u2 := [true] ++ List.replicate j false ++ [true] ++ List.replicate j false
  have hu1 : u1 ∈ S2 := by
    rw [Finset.mem_filter, mem_abelianSquares_iff]
    refine ⟨⟨?_, ?_⟩, by simp [u1]⟩
    · refine ⟨List.replicate (s - i) false,
        List.replicate j false ++ [true] ++ List.replicate t false, ?_⟩
      have hsi : List.replicate s false = List.replicate (s - i) false ++ List.replicate i false := by
        rw [← List.replicate_add]; congr 1; omega
      simp only [w, u1, hsi, List.append_assoc]
    · exact ⟨List.replicate i false ++ [true], List.replicate i false ++ [true],
        rfl, by simp, rfl, by simp [u1, List.append_assoc]⟩
  have hu2 : u2 ∈ S2 := by
    rw [Finset.mem_filter, mem_abelianSquares_iff]
    refine ⟨⟨?_, ?_⟩, by simp [u2]⟩
    · refine ⟨List.replicate s false ++ [true] ++ List.replicate i false,
        List.replicate (t - j) false, ?_⟩
      have htj : List.replicate t false = List.replicate j false ++ List.replicate (t - j) false := by
        rw [← List.replicate_add]; congr 1; omega
      simp only [w, u2, htj, List.append_assoc]
    · exact ⟨[true] ++ List.replicate j false, [true] ++ List.replicate j false,
        rfl, by simp, rfl, by simp [u2, List.append_assoc]⟩
  by_cases hi0 : 1 ≤ i
  · let u3 := List.replicate i false ++ [true] ++ List.replicate j false ++ [true] ++
      List.replicate (i + j) false
    have hu3 : u3 ∈ S2 := by
      rw [Finset.mem_filter, mem_abelianSquares_iff]
      refine ⟨⟨?_, ?_⟩, by simp [u3]⟩
      · refine ⟨List.replicate s false ++ [true], List.replicate (t - (i + j)) false, ?_⟩
        have htij : List.replicate t false =
            List.replicate (i + j) false ++ List.replicate (t - (i + j)) false := by
          rw [← List.replicate_add]; congr 1; omega
        simp only [w, u3, htij, List.append_assoc]
      · refine ⟨List.replicate i false ++ [true] ++ List.replicate j false,
          [true] ++ List.replicate (i + j) false, ?_, ?_, ?_, ?_⟩
        · simp; omega
        · simp
        · simp
        · simp [u3, List.append_assoc]
    have h12 : u1 ≠ u2 := by
      intro h
      have hri : List.replicate i false = false :: List.replicate (i - 1) false := by
        rw [← List.replicate_succ]; congr 1; omega
      have hsame := congrArg (·[0]?) h
      simp [u1, u2, hri] at hsame
    have h13 : u1 ≠ u3 := by
      intro h
      have hrij : List.replicate (i + j) false = List.replicate (i + j - 1) false ++ [false] := by
        rw [← List.replicate_succ']; congr 1; omega
      have hsame := congrArg (fun l => l.reverse[0]?) h
      simp [u1, u3, hrij] at hsame
    have h23 : u2 ≠ u3 := by
      intro h
      have hri : List.replicate i false = false :: List.replicate (i - 1) false := by
        rw [← List.replicate_succ]; congr 1; omega
      have hsame := congrArg (·[0]?) h
      simp [u2, u3, hri] at hsame
    exact le_trans (Nat.add_le_add hS0 (card_ge_three_of_mem hu1 hu2 hu3 h12 h13 h23)) htot
  · have hi_eq : i = 0 := by omega
    have hj_pos : 1 ≤ j := by omega
    let u3 := List.replicate j false ++ [true, true] ++ List.replicate j false
    have hu3 : u3 ∈ S2 := by
      rw [Finset.mem_filter, mem_abelianSquares_iff]
      refine ⟨⟨?_, ?_⟩, by simp [u3]⟩
      · refine ⟨List.replicate (s - j) false, [true] ++ List.replicate t false, ?_⟩
        have hsj : List.replicate s false = List.replicate (s - j) false ++ List.replicate j false := by
          rw [← List.replicate_add]; congr 1; omega
        simp only [w, u3, hi_eq, hsj, List.replicate_zero, List.nil_append, List.append_assoc,
          List.cons_append]
      · exact ⟨List.replicate j false ++ [true], [true] ++ List.replicate j false,
          by simp, by simp, by simp, by simp [u3, List.append_assoc]⟩
    have h12 : u1 ≠ u2 := by
      intro h
      have hlen := congrArg List.length h
      simp [u1, u2, hi_eq] at hlen; omega
    have h13 : u1 ≠ u3 := by
      intro h
      have hlen := congrArg List.length h
      simp [u1, u3, hi_eq] at hlen; omega
    have h23 : u2 ≠ u3 := by
      intro h
      have hrj : List.replicate j false = false :: List.replicate (j - 1) false := by
        rw [← List.replicate_succ]; congr 1; omega
      have hsame := congrArg (·[0]?) h
      simp [u2, u3, hrj] at hsame
    exact le_trans (Nat.add_le_add hS0 (card_ge_three_of_mem hu1 hu2 hu3 h12 h13 h23)) htot

lemma three_a_aaa_lower (s t : ℕ) :
    max s t / 2 + 1 ≤
      theta (List.replicate s false ++ [true, true, true] ++ List.replicate t false) := by
  set w := List.replicate s false ++ [true, true, true] ++ List.replicate t false
  let S0 := (abelianSquares w).filter fun u => countA u = 0
  have hS0 : max s t / 2 ≤ S0.card := by
    refine card_b_squares_le ?_
    by_cases hst : s ≤ t
    · rw [max_eq_right hst]
      exact ⟨List.replicate s false ++ [true, true, true], [], by simp [w]⟩
    · rw [max_eq_left (by omega)]
      exact ⟨[], [true, true, true] ++ List.replicate t false, by simp [w, List.append_assoc]⟩
  have haa : [true, true] ∈ abelianSquares w := by
    rw [mem_abelianSquares_iff]
    refine ⟨⟨List.replicate s false, [true] ++ List.replicate t false, by simp [w, List.append_assoc]⟩,
      ⟨[true], [true], rfl, by decide, rfl, rfl⟩⟩
  have haa_not : [true, true] ∉ S0 := by
    simp [S0]
  have hsub : insert [true, true] S0 ⊆ abelianSquares w :=
    Finset.insert_subset haa (Finset.filter_subset _ _)
  calc max s t / 2 + 1 ≤ S0.card + 1 := by omega
    _ = (insert [true, true] S0).card := (Finset.card_insert_of_notMem haa_not).symm
    _ ≤ theta w := Finset.card_le_card hsub

lemma three_a_aaa_eq (s t : ℕ) :
    theta (List.replicate s false ++ [true, true, true] ++ List.replicate t false) =
      max s t / 2 + 1 := by
  set w := List.replicate s false ++ [true, true, true] ++ List.replicate t false
  let S0 := (abelianSquares w).filter fun u => countA u = 0
  let S2 := (abelianSquares w).filter fun u => countA u = 2
  have hcw : countA w = 3 := by simp [w]
  have hpart : abelianSquares w = S0 ∪ S2 := by
    ext u
    simp only [S0, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hu
      have hmem := hu
      rw [mem_abelianSquares_iff] at hu
      have hev := (isAbelianSquare_even_countA hu.2).1
      rcases hu.1 with ⟨p, q, heq⟩
      have hca := congrArg countA heq
      rw [hcw, countA_append, countA_append] at hca
      by_cases h0 : countA u = 0
      · exact Or.inl ⟨hmem, h0⟩
      · exact Or.inr ⟨hmem, by omega⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro u h0 h2
    rw [Finset.mem_filter] at h0 h2
    omega
  have hS0 : S0.card = max s t / 2 := by
    refine card_b_squares_eq_of_bound ?_ ?_
    · intro m hm
      have hm1 : List.replicate m false <:+:
          List.replicate s false ++ [true] ++ ([true, true] ++ List.replicate t false) := by
        simpa [w, List.append_assoc] using hm
      rcases replicate_infix_split (by decide : false ≠ true) hm1 with h1 | hm2
      · omega
      · have hm2' : List.replicate m false <:+:
            List.replicate 0 false ++ [true] ++ ([true] ++ List.replicate t false) := by
          simpa using hm2
        rcases replicate_infix_split (by decide : false ≠ true) hm2' with h2 | hm3
        · omega
        · have hm3' : List.replicate m false <:+:
              List.replicate 0 false ++ [true] ++ List.replicate t false := by simpa using hm3
          rcases replicate_infix_split (by decide : false ≠ true) hm3' with h3 | hm4
          · omega
          · have := replicate_infix_replicate_iff.mp hm4; omega
    · by_cases hst : s ≤ t
      · rw [max_eq_right hst]
        exact ⟨List.replicate s false ++ [true, true, true], [], by simp [w]⟩
      · rw [max_eq_left (by omega)]
        exact ⟨[], [true, true, true] ++ List.replicate t false, by simp [w, List.append_assoc]⟩
  have hS2 : S2 = {[true, true]} := by
    ext u
    simp only [S2, Finset.mem_filter, mem_abelianSquares_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨p, q, heq⟩, ⟨x, y, hxy, hpos, hcx, rfl⟩⟩, hca⟩
      rw [countA_append] at hca
      have hx1 : countA x = 1 := by omega
      have hy1 : countA y = 1 := by omega
      -- In `w = b^s a a a b^t`, any factor containing 2 `a`'s must have those 2 `a`'s adjacent!
      -- Specifically, `x` and `y` must be `[true]` because `w` has no `a b ... a`!
      have hplen : p.length ≤ s + 1 := by
        by_contra hgt
        have hdrop := congrArg (List.drop (s + 2)) heq
        have hw_drop : w.drop (s + 2) = [true] ++ List.replicate t false := by
          have hlen1 : (List.replicate s false ++ [true, true]).length = s + 2 := by simp
          have hw' : w = (List.replicate s false ++ [true, true]) ++
              ([true] ++ List.replicate t false) := by simp [w, List.append_assoc]
          rw [hw', ← hlen1, List.drop_left]
        have hp_drop : (p ++ (x ++ y) ++ q).drop (s + 2) =
            p.drop (s + 2) ++ (x ++ y) ++ q := by
          have hrw : p ++ (x ++ y) ++ q = p ++ (x ++ y ++ q) := by simp [List.append_assoc]
          rw [hrw, List.drop_append_of_le_length (by omega)]
          simp [List.append_assoc]
        rw [hw_drop, hp_drop] at hdrop
        have hcnt := congrArg countA hdrop
        simp at hcnt
        omega
      have hxp : s ≤ p.length + x.length := by
        by_contra hlt
        have htake := congrArg (List.take s) heq
        have hw_take : w.take s = List.replicate s false := by
          simp only [w, List.append_assoc]
          rw [List.take_append_of_le_length (by simp)]
          simp
        have hpx : (p ++ (x ++ y) ++ q).take s = p ++ x ++ (y ++ q).take (s - (p.length + x.length)) := by
          have hrw : p ++ (x ++ y) ++ q = (p ++ x) ++ (y ++ q) := by simp [List.append_assoc]
          rw [hrw, List.take_append, List.take_of_length_le (by simp; omega)]
          simp [List.length_append]
        rw [hw_take, hpx] at htake
        have hcnt := congrArg countA htake
        simp at hcnt
        omega
      have hlen_x : x.length = 1 := by
        by_contra hne
        have h2 : 2 ≤ x.length := by omega
        by_cases hps : p.length + x.length ≤ s + 1
        · have hpxs : p.length + x.length = s + 1 := by
            by_contra hne2
            have hpxs0 : p.length + x.length = s := by omega
            have htake := congrArg (List.take s) heq
            have hw_take : w.take s = List.replicate s false := by
              simp only [w, List.append_assoc]
              rw [List.take_append_of_le_length (by simp)]
              simp
            have hpx : (p ++ (x ++ y) ++ q).take s = p ++ x := by
              have hrw : p ++ (x ++ y) ++ q = (p ++ x) ++ (y ++ q) := by simp [List.append_assoc]
              rw [hrw, List.take_append_of_le_length (by simp; omega)]
              exact List.take_of_length_le (by simp; omega)
            rw [hw_take, hpx] at htake
            have hcnt := congrArg countA htake
            simp at hcnt
            omega
          have hy0 : y[0]? = some true := by
            have h1 : w[s + 1]? = some true := by
              simp only [w, List.append_assoc]
              rw [List.getElem?_append_right (by simp)]
              simp
            have h2 : (p ++ (x ++ y) ++ q)[s + 1]? = y[0]? := by
              have hrw : p ++ (x ++ y) ++ q = (p ++ x) ++ (y ++ q) := by simp [List.append_assoc]
              rw [hrw, List.getElem?_append_right (by simp; omega),
                List.getElem?_append_left (by simp only [List.length_append]; omega)]
              simp [hpxs]
            have hsame := congrArg (·[s + 1]?) heq
            rw [h1, h2] at hsame; exact hsame
          have hy1' : y[1]? = some true := by
            have h1 : w[s + 2]? = some true := by
              simp only [w, List.append_assoc]
              rw [List.getElem?_append_right (by simp)]
              simp
            have h2 : (p ++ (x ++ y) ++ q)[s + 2]? = y[1]? := by
              have hrw : p ++ (x ++ y) ++ q = (p ++ x) ++ (y ++ q) := by simp [List.append_assoc]
              rw [hrw, List.getElem?_append_right (by simp; omega),
                List.getElem?_append_left (by simp only [List.length_append]; omega)]
              simp [hpxs]
            have hsame := congrArg (·[s + 2]?) heq
            rw [h1, h2] at hsame; exact hsame
          cases y with
          | nil => simp only [List.length_nil] at hxy; omega
          | cons c1 yt =>
            cases yt with
            | nil => simp only [List.length_cons, List.length_nil] at hxy; omega
            | cons c2 yt2 =>
              simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hy0 hy1'
              subst hy0; subst hy1'
              simp at hy1
        · by_cases hps2 : p.length ≤ s
          · have hx_a : x[s - p.length]? = some true := by
              have h1 : w[s]? = some true := by
                simp only [w, List.append_assoc]
                rw [List.getElem?_append_right (by simp)]
                simp
              have h2 : (p ++ (x ++ y) ++ q)[s]? = x[s - p.length]? := by
                rw [List.append_assoc, List.getElem?_append_right (by omega),
                  List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_left (by omega)]
              have hsame := congrArg (·[s]?) heq
              rw [h1, h2] at hsame; exact hsame
            have hx_b : x[s + 1 - p.length]? = some true := by
              have h1 : w[s + 1]? = some true := by
                simp only [w, List.append_assoc]
                rw [List.getElem?_append_right (by simp)]
                simp
              have h2 : (p ++ (x ++ y) ++ q)[s + 1]? = x[s + 1 - p.length]? := by
                rw [List.append_assoc, List.getElem?_append_right (by omega),
                  List.getElem?_append_left (by simp; omega),
                  List.getElem?_append_left (by omega)]
              have hsame := congrArg (·[s + 1]?) heq
              rw [h1, h2] at hsame; exact hsame
            have h2a : 2 ≤ countA x := by
              have hsplit := List.take_append_drop (s + 1 - p.length) x
              have h1 : 1 ≤ countA (x.take (s + 1 - p.length)) := by
                have hmem : true ∈ x.take (s + 1 - p.length) := by
                  have hg : (x.take (s + 1 - p.length))[s - p.length]? = some true := by
                    rw [List.getElem?_take_of_lt (by omega), hx_a]
                  exact List.mem_of_getElem? hg
                exact List.count_pos_iff.mpr hmem
              have h2 : 1 ≤ countA (x.drop (s + 1 - p.length)) := by
                have hmem : true ∈ x.drop (s + 1 - p.length) := by
                  have hg : (x.drop (s + 1 - p.length))[0]? = some true := by
                    rw [List.getElem?_drop, Nat.add_zero, hx_b]
                  exact List.mem_of_getElem? hg
                exact List.count_pos_iff.mpr hmem
              have hcnt := congrArg countA hsplit
              rw [countA_append] at hcnt
              omega
            omega
          · have hdrop := congrArg (List.drop (s + 3)) heq
            have hw_drop : w.drop (s + 3) = List.replicate t false := by
              have hlen1 : (List.replicate s false ++ [true, true, true]).length = s + 3 := by simp
              rw [show w = (List.replicate s false ++ [true, true, true]) ++ List.replicate t false from rfl,
                ← hlen1, List.drop_left]
            have hpx_drop : (p ++ (x ++ y) ++ q).drop (s + 3) =
                (p ++ x).drop (s + 3) ++ y ++ q := by
              have hrw : p ++ (x ++ y) ++ q = (p ++ x) ++ (y ++ q) := by simp [List.append_assoc]
              rw [hrw, List.drop_append_of_le_length (by simp; omega), List.append_assoc]
            rw [hw_drop, hpx_drop] at hdrop
            have hcnt := congrArg countA hdrop
            simp at hcnt
            omega
      have hx_eq : x = [true] := by
        cases x with
        | nil => simp at hlen_x
        | cons c xt =>
          cases xt with
          | nil =>
            cases c
            · simp [countA] at hx1
            · rfl
          | cons _ _ => simp at hlen_x
      have hy_eq : y = [true] := by
        have hlen_y : y.length = 1 := by omega
        cases y with
        | nil => simp at hlen_y
        | cons c yt =>
          cases yt with
          | nil =>
            cases c
            · simp [countA] at hy1
            · rfl
          | cons _ _ => simp at hlen_y
      rw [hx_eq, hy_eq]; rfl
    · rintro rfl
      refine ⟨⟨⟨List.replicate s false, [true] ++ List.replicate t false,
        by simp [w, List.append_assoc]⟩, ⟨[true], [true], rfl, by decide, rfl, rfl⟩⟩, by decide⟩
  unfold theta
  rw [hpart, Finset.card_union_of_disjoint hdisj, hS0, hS2, Finset.card_singleton]

set_option maxHeartbeats 2000000 in
lemma three_a_small_le10 {s i j t : ℕ} (hle : i ≤ j)
    (hn5 : 5 ≤ s + i + j + t + 3) (hn10 : s + i + j + t + 3 ≤ 10) :
    (s + i + j + t + 5) / 4 ≤
      theta (List.replicate s false ++ [true] ++ List.replicate i false ++ [true] ++
        List.replicate j false ++ [true] ++ List.replicate t false) := by
  have hs : s ≤ 7 := by omega
  have hi : i ≤ 7 := by omega
  have hj : j ≤ 7 := by omega
  have ht : t ≤ 7 := by omega
  interval_cases s <;> interval_cases i <;> interval_cases j <;> interval_cases t <;>
    first | omega | decide +kernel

theorem thm_x3 (n : ℕ) (hn : 5 ≤ n) :
    (∀ w : List Bool, w.length = n → countA w = 3 → (n + 2) / 4 ≤ theta w) ∧
    (∃ w : List Bool, w.length = n ∧ countA w = 3 ∧ theta w = (n + 2) / 4) := by
  constructor
  · intro w hlen hca
    rcases decomp_three_a hca with ⟨s, i, j, t, rfl⟩
    simp only [List.length_append, List.length_replicate, List.length_singleton] at hlen
    by_cases hn10 : n ≤ 10
    · by_cases hij : i ≤ j
      · have h := three_a_small_le10 (s := s) (t := t) hij (by omega) (by omega)
        have heq : s + i + j + t + 5 = n + 2 := by omega
        rw [heq] at h; exact h
      · have hji : j ≤ i := by omega
        have h := three_a_small_le10 (s := t) (t := s) hji (by omega) (by omega)
        have hwrev : (List.replicate t false ++ [true] ++ List.replicate j false ++ [true] ++
            List.replicate i false ++ [true] ++ List.replicate s false).reverse =
            List.replicate s false ++ [true] ++ List.replicate i false ++ [true] ++
            List.replicate j false ++ [true] ++ List.replicate t false := by
          simp [List.append_assoc]
        rw [← theta_reverse, hwrev] at h
        have heq : t + j + i + s + 5 = n + 2 := by omega
        rw [heq] at h; exact h
    · have hn11 : 11 ≤ n := by omega
      set w := List.replicate s false ++ [true] ++ List.replicate i false ++ [true] ++
        List.replicate j false ++ [true] ++ List.replicate t false
      by_cases hpre : (n + 6) / 2 ≤ s + i + j + 2
      · have hinf : (List.replicate s false ++ [true] ++ List.replicate i false ++ [true] ++
            List.replicate j false) <:+: w := by
          refine ⟨[], [true] ++ List.replicate t false, by simp [w, List.append_assoc]⟩
        have h2 := two_a_lower_all s i j
        have hmono := theta_mono_infix hinf
        omega
      · by_cases hsuf : (n + 6) / 2 ≤ i + j + t + 2
        · have hinf : (List.replicate i false ++ [true] ++ List.replicate j false ++ [true] ++
              List.replicate t false) <:+: w := by
            refine ⟨List.replicate s false ++ [true], [], by simp [w, List.append_assoc]⟩
          have h2 := two_a_lower_all i j t
          have hmono := theta_mono_infix hinf
          omega
        · have hs_ge : (n - 5) / 2 ≤ s := by omega
          have ht_ge : (n - 5) / 2 ≤ t := by omega
          have hij_le : i + j ≤ 3 := by omega
          by_cases hij0 : i + j = 0
          · have hi0 : i = 0 := by omega
            have hj0 : j = 0 := by omega
            have h3 := three_a_aaa_lower s t
            have hw_eq : w = List.replicate s false ++ [true, true, true] ++
                List.replicate t false := by
              simp [w, hi0, hj0, List.append_assoc]
            rw [← hw_eq] at h3
            omega
          · have h3 := three_a_case_ge11 (s := s) (i := i) (j := j) (t := t)
              (by omega) (by omega) hij_le (by omega)
            change s / 2 + 3 ≤ theta w at h3
            omega
  · let s := (n - 3) / 2
    let t := (n - 2) / 2
    refine ⟨List.replicate s false ++ [true, true, true] ++ List.replicate t false, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
      omega
    · simp
    · rw [three_a_aaa_eq]; omega

end Thm6

section EffectiveWords

/-- Theorem 7: Formula and uniqueness for the effective partition `e(n)`. -/
theorem thm_effective_partition (n : ℕ) (hn : 4 ≤ n) :
    let q := 2 * ((n + 2) / 4) + 1
    let p := n - q
    IsEffectivePartition n p q ∧
    ∀ p' q', IsEffectivePartition n p' q' → p' = p ∧ q' = q := by
  dsimp only
  set q := 2 * ((n + 2) / 4) + 1
  set p := n - q
  have heff : IsEffectivePartition n p q := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    intro p' q' _ _ hsum hlt hodd
    omega
  refine ⟨heff, ?_⟩
  intro p' q' hp'
  have h1 := heff.2.2.2.2.2 p' q' hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2.1 hp'.2.2.2.2.1
  have h2 := hp'.2.2.2.2.2 p q heff.1 heff.2.1 heff.2.2.1 heff.2.2.2.1 heff.2.2.2.2.1
  have hqq : q' = q := le_antisymm h2 h1
  have hsum1 := heff.2.2.1
  have hsum2 := hp'.2.2.1
  exact ⟨by omega, hqq⟩

lemma no_abSq_two_blocks {c d : Bool} (hcd : c ≠ d) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ¬ IsAbelianSquare (List.replicate r c ++ List.replicate s d) := by
  rintro ⟨x, y, hxy, _, hcnt, heq⟩
  have hlen : x.length + y.length = r + s := by
    have := congrArg List.length heq
    simp only [List.length_append, List.length_replicate] at this
    omega
  have hcnt_c : x.count c = y.count c := by
    cases c
    · have hx := countA_add_countB x
      have hy := countA_add_countB y
      simp only [countA, countB] at hx hy hcnt
      omega
    · exact hcnt
  have hcd_cnt : ∀ m, (List.replicate m d).count c = 0 := by
    intro m
    rw [List.count_replicate, if_neg (by simpa [beq_iff_eq] using hcd.symm)]
  by_cases hxr : x.length ≤ r
  · have hx_eq : x = List.replicate x.length c := by
      have htake := congrArg (List.take x.length) heq
      rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
        min_eq_left hxr, List.take_left] at htake
      exact htake.symm
    have hy_eq : y = List.replicate (r - x.length) c ++ List.replicate s d := by
      have hdrop := congrArg (List.drop x.length) heq
      rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate,
        List.drop_left] at hdrop
      exact hdrop.symm
    rw [hx_eq, hy_eq, List.count_append, List.count_replicate_self, List.count_replicate_self,
      hcd_cnt] at hcnt_c
    omega
  · have hy_eq : y = List.replicate y.length d := by
      have hdrop := congrArg (List.drop x.length) heq
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
        List.length_replicate, List.drop_replicate, List.drop_left] at hdrop
      have hsub : s - (x.length - r) = y.length := by omega
      rw [hsub] at hdrop
      exact hdrop.symm
    have hx_eq : x = List.replicate r c ++ List.replicate (x.length - r) d := by
      have htake := congrArg (List.take x.length) heq
      rw [List.take_append, List.take_of_length_le (by simp; omega), List.take_replicate,
        List.length_replicate, min_eq_left (by omega), List.take_left] at htake
      exact htake.symm
    rw [hx_eq, hy_eq, List.count_append, List.count_replicate_self, hcd_cnt, hcd_cnt] at hcnt_c
    omega

lemma effective_word_only_trivial {h i j k : ℕ} (hh : 0 < h) (hk : 0 < k)
    (hhj : h < j) (hki : k < i) (hj_odd : j % 2 = 1) (hi_odd : i % 2 = 1) :
    let w := List.replicate h true ++ List.replicate i false ++
      List.replicate j true ++ List.replicate k false
    ∀ u, u <:+: w → IsAbelianSquare u → IsTrivialAbelianSquare u := by
  dsimp only
  set w := List.replicate h true ++ List.replicate i false ++
    List.replicate j true ++ List.replicate k false
  intro u hin hab
  rcases hin with ⟨p, s, heq⟩
  rcases hab with ⟨x, y, hxy, hpos, hcnt, rfl⟩
  set L := p.length
  set M := p.length + x.length
  set R := p.length + x.length + y.length
  have hRle : R ≤ h + i + j + k := by
    have := congrArg List.length heq
    simp only [w, List.length_append, List.length_replicate] at this
    omega
  have hget : ∀ idx (hidx : idx < h + i + j + k),
      w[idx]? =
        some (if idx < h then true else if idx < h + i then false else if idx < h + i + j then true
        else false) := by
    intro idx hidx
    by_cases h1 : idx < h
    · simp only [h1, ite_true]
      have hw' : w = List.replicate h true ++ (List.replicate i false ++
          List.replicate j true ++ List.replicate k false) := by simp [w, List.append_assoc]
      rw [hw', List.getElem?_append_left (by simp; omega)]
      simp [h1]
    · by_cases h2 : idx < h + i
      · simp only [h1, h2, ite_false, ite_true]
        have hw' : w = List.replicate h true ++ (List.replicate i false ++
            (List.replicate j true ++ List.replicate k false)) := by simp [w, List.append_assoc]
        rw [hw', List.getElem?_append_right (by simp; omega),
          List.getElem?_append_left (by simp; omega)]
        simp [show idx - h < i by omega]
      · by_cases h3 : idx < h + i + j
        · simp only [h1, h2, h3, ite_false, ite_true]
          have hw' : w = (List.replicate h true ++ List.replicate i false) ++
              (List.replicate j true ++ List.replicate k false) := by simp [w, List.append_assoc]
          rw [hw', List.getElem?_append_right (by simp; omega),
            List.getElem?_append_left (by simp; omega)]
          simp [show idx - (h + i) < j by omega]
        · simp only [h1, h2, h3, ite_false]
          rw [show w = (List.replicate h true ++ List.replicate i false ++ List.replicate j true) ++
              List.replicate k false from rfl, List.getElem?_append_right (by simp; omega)]
          simp [show idx - (h + (i + j)) < k by omega]
  -- Clean case split on which of the 4 blocks L and R lie in:
  have hslice_all : ∀ a b (c : Bool), a ≤ b → b ≤ h + i + j + k →
      (∀ idx, a ≤ idx → idx < b → w[idx]? = some c) →
      (w.drop a).take (b - a) = List.replicate (b - a) c := by
    intro a b c hab hble hall
    apply List.ext_getElem?
    intro idx
    by_cases hlt : idx < b - a
    · rw [List.getElem?_take_of_lt hlt, List.getElem?_drop, hall (a + idx) (by omega) (by omega),
        List.getElem?_replicate]
      simp [hlt]
    · rw [List.getElem?_eq_none (by simp [w]; omega), List.getElem?_eq_none (by simp; omega)]
  have hxy_slice : x ++ y = (w.drop L).take (R - L) := by
    rw [← heq, List.append_assoc, List.drop_left]
    have hlen : (x ++ y).length = R - L := by simp [L, R]; omega
    rw [← hlen, List.take_left]
  -- Check if [L, R) lies inside a single block:
  by_cases hsingle : R ≤ h ∨ (h ≤ L ∧ R ≤ h + i) ∨ (h + i ≤ L ∧ R ≤ h + i + j) ∨ h + i + j ≤ L
  · rcases hsingle with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
    · refine ⟨true, x.length, hpos, ?_⟩
      rw [hxy_slice, hslice_all L R true (by omega) hRle
        (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega)]
      congr 1; omega
    · refine ⟨false, x.length, hpos, ?_⟩
      rw [hxy_slice, hslice_all L R false (by omega) hRle
        (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega)]
      congr 1; omega
    · refine ⟨true, x.length, hpos, ?_⟩
      rw [hxy_slice, hslice_all L R true (by omega) hRle
        (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega)]
      congr 1; omega
    · refine ⟨false, x.length, hpos, ?_⟩
      rw [hxy_slice, hslice_all L R false (by omega) hRle
        (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega)]
      congr 1; omega
  · exfalso
    have hsplit : ∀ a m b, a ≤ m → m ≤ b → b ≤ h + i + j + k →
        (w.drop a).take (b - a) = (w.drop a).take (m - a) ++ (w.drop m).take (b - m) := by
      intro a m b ham hmb _
      have hba : b - a = (m - a) + (b - m) := by omega
      have hmd1 : a + (m - a) = m := by omega
      rw [hba, List.take_add, List.drop_drop, hmd1]
    have hab_xy : IsAbelianSquare (x ++ y) := ⟨x, y, hxy, hpos, hcnt, rfl⟩
    by_cases h1 : L < h ∧ R ≤ h + i
    · have h2blk : x ++ y = List.replicate (h - L) true ++ List.replicate (R - h) false := by
        rw [hxy_slice, hsplit L h R (by omega) (by omega) hRle,
          hslice_all L h true (by omega) (by omega)
            (fun idx _ _ => by rw [hget _ (by omega), if_pos (by omega)]),
          hslice_all h R false (by omega) hRle
            (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega)]
      rw [h2blk] at hab_xy
      exact no_abSq_two_blocks (by decide : true ≠ false) (by omega) (by omega) hab_xy
    · by_cases h2 : h ≤ L ∧ L < h + i ∧ R ≤ h + i + j
      · have h2blk : x ++ y = List.replicate (h + i - L) false ++ List.replicate (R - (h + i)) true := by
          rw [hxy_slice, hsplit L (h + i) R (by omega) (by omega) hRle,
            hslice_all L (h + i) false (by omega) (by omega)
              (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega),
            hslice_all (h + i) R true (by omega) hRle
              (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega)]
        rw [h2blk] at hab_xy
        exact no_abSq_two_blocks (by decide : false ≠ true) (by omega) (by omega) hab_xy
      · by_cases h3 : h + i ≤ L ∧ L < h + i + j ∧ h + i + j < R
        · have h2blk : x ++ y = List.replicate (h + i + j - L) true ++ List.replicate (R - (h + i + j)) false := by
            rw [hxy_slice, hsplit L (h + i + j) R (by omega) (by omega) hRle,
              hslice_all L (h + i + j) true (by omega) (by omega)
                (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega),
              hslice_all (h + i + j) R false (by omega) hRle
                (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega)]
          rw [h2blk] at hab_xy
          exact no_abSq_two_blocks (by decide : true ≠ false) (by omega) (by omega) hab_xy
        · by_cases h4 : L < h ∧ h + i < R ∧ R ≤ h + i + j
          · have h3blk : x ++ y = List.replicate (h - L) true ++ List.replicate i false ++
                List.replicate (R - (h + i)) true := by
              rw [hxy_slice, hsplit L (h + i) R (by omega) (by omega) hRle,
                hsplit L h (h + i) (by omega) (by omega) (by omega),
                hslice_all L h true (by omega) (by omega)
                  (fun idx _ _ => by rw [hget _ (by omega), if_pos (by omega)]),
                hslice_all h (h + i) false (by omega) (by omega)
                  (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega),
                hslice_all (h + i) R true (by omega) hRle
                  (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega)]
              simp
            have hev := (isAbelianSquare_even_countA hab_xy).2
            rw [h3blk] at hev
            simp at hev
            omega
          · by_cases h5 : h ≤ L ∧ L < h + i ∧ h + i + j < R
            · have h3blk : x ++ y = List.replicate (h + i - L) false ++ List.replicate j true ++
                  List.replicate (R - (h + i + j)) false := by
                rw [hxy_slice, hsplit L (h + i + j) R (by omega) (by omega) hRle,
                  hsplit L (h + i) (h + i + j) (by omega) (by omega) (by omega),
                  hslice_all L (h + i) false (by omega) (by omega)
                    (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega),
                  hslice_all (h + i) (h + i + j) true (by omega) (by omega)
                    (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega),
                  hslice_all (h + i + j) R false (by omega) hRle
                    (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega)]
                simp
              have hev := (isAbelianSquare_even_countA hab_xy).1
              rw [h3blk] at hev
              simp at hev
              omega
            · have hLR : L < h ∧ h + i + j < R := by omega
              have hx_slice : x = (w.drop L).take (M - L) := by
                rw [← heq, List.append_assoc, List.drop_left]
                have hlen : x.length = M - L := by omega
                rw [← hlen, List.append_assoc, List.take_left]
              have hy_slice : y = (w.drop M).take (R - M) := by
                have hrw : w = (p ++ x) ++ (y ++ s) := by rw [← heq]; simp [List.append_assoc]
                rw [hrw]
                have hlenM : (p ++ x).length = M := by simp [M]
                rw [← hlenM, List.drop_left]
                have hleny : y.length = R - (p ++ x).length := by simp [R]
                rw [← hleny, List.take_left]
              by_cases hM : M ≤ h + i
              · have hx_le : countA x ≤ h := by
                  have hsub : x <:+: List.replicate h true ++ List.replicate i false := by
                    have htake : (w.drop 0).take (h + i - 0) =
                        List.replicate h true ++ List.replicate i false := by
                      rw [hsplit 0 h (h + i) (by omega) (by omega) (by omega),
                        hslice_all 0 h true (by omega) (by omega)
                          (fun idx _ _ => by rw [hget _ (by omega), if_pos (by omega)]),
                        hslice_all h (h + i) false (by omega) (by omega)
                          (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega)]
                      simp
                    have h1 : (w.drop 0).take (h + i - 0) =
                        (w.drop 0).take (L - 0) ++ (w.drop L).take (M - L) ++
                        (w.drop M).take (h + i - M) := by
                      rw [hsplit 0 M (h + i) (by omega) hM (by omega),
                        hsplit 0 L M (by omega) (by omega) (by omega)]
                    rw [htake, ← hx_slice] at h1
                    exact ⟨_, _, h1.symm⟩
                  rcases hsub with ⟨p1, s1, hEq1⟩
                  have hc := congrArg countA hEq1
                  simp at hc
                  omega
                have hy_ge : j ≤ countA y := by
                  have h1 : y = (w.drop M).take (h + i - M) ++
                      (w.drop (h + i)).take (h + i + j - (h + i)) ++
                      (w.drop (h + i + j)).take (R - (h + i + j)) := by
                    rw [hy_slice, hsplit M (h + i + j) R (by omega) (by omega) hRle,
                      hsplit M (h + i) (h + i + j) hM (by omega) (by omega)]
                  rw [hslice_all (h + i) (h + i + j) true (by omega) (by omega)
                    (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega)] at h1
                  have hc := congrArg countA h1
                  simp at hc
                  omega
                omega
              · have hB_eq : countB x = countB y := by
                  have hx := countA_add_countB x
                  have hy := countA_add_countB y
                  omega
                have hx_ge : i ≤ countB x := by
                  have h1 : x = (w.drop L).take (h - L) ++
                      (w.drop h).take (h + i - h) ++
                      (w.drop (h + i)).take (M - (h + i)) := by
                    rw [hx_slice, hsplit L (h + i) M (by omega) (by omega) (by omega),
                      hsplit L h (h + i) (by omega) (by omega) (by omega)]
                  rw [hslice_all h (h + i) false (by omega) (by omega)
                    (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega)] at h1
                  have hc := congrArg countB h1
                  simp at hc
                  omega
                have hy_le : countB y ≤ k := by
                  have htake : (w.drop (h + i)).take (h + i + j + k - (h + i)) =
                      List.replicate j true ++ List.replicate k false := by
                    rw [hsplit (h + i) (h + i + j) (h + i + j + k) (by omega) (by omega) (le_refl _),
                      hslice_all (h + i) (h + i + j) true (by omega) (by omega)
                        (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega),
                      hslice_all (h + i + j) (h + i + j + k) false (by omega) (le_refl _)
                        (fun idx _ _ => by rw [hget _ (by omega)]; split_ifs <;> first | rfl | omega)]
                    simp
                  have h1 : (w.drop (h + i)).take (h + i + j + k - (h + i)) =
                      (w.drop (h + i)).take (M - (h + i)) ++ (w.drop M).take (R - M) ++
                      (w.drop R).take (h + i + j + k - R) := by
                    rw [hsplit (h + i) R (h + i + j + k) (by omega) hRle (le_refl _),
                      hsplit (h + i) M R (by omega) (by omega) hRle]
                  rw [htake, ← hy_slice] at h1
                  have hc := congrArg countB h1
                  simp at hc
                  omega
                omega

/-- Theorem 9 + Lemma 8: Effective words have only trivial abelian squares, exact count
`⌊(m + 2) / 4⌋ + ⌊(n + 2) / 4⌋`, and at least `⌊(m + n) / 4⌋` abelian squares. -/
theorem thm_effective_word (m n h j k i : ℕ) (hm : 4 ≤ m) (hn : 4 ≤ n)
    (he1 : IsEffectivePartition m h j) (he2 : IsEffectivePartition n k i) :
    let w := List.replicate h true ++ List.replicate i false ++
      List.replicate j true ++ List.replicate k false
    (∀ u, u <:+: w → IsAbelianSquare u → IsTrivialAbelianSquare u) ∧
    theta w = (m + 2) / 4 + (n + 2) / 4 ∧
    (m + n) / 4 ≤ theta w := by
  dsimp only
  set w := List.replicate h true ++ List.replicate i false ++
    List.replicate j true ++ List.replicate k false
  have htriv := effective_word_only_trivial he1.1 he2.1 he1.2.2.2.1 he2.2.2.2.1
    he1.2.2.2.2.1 he2.2.2.2.2.1
  have huniq1 := (thm_effective_partition m hm).2 h j he1
  have huniq2 := (thm_effective_partition n hn).2 k i he2
  have hj_val : j = 2 * ((m + 2) / 4) + 1 := huniq1.2
  have hi_val : i = 2 * ((n + 2) / 4) + 1 := huniq2.2
  have htheta : theta w = (m + 2) / 4 + (n + 2) / 4 := by
    let SA := (abelianSquares w).filter fun u => countB u = 0
    let SB := (abelianSquares w).filter fun u => countA u = 0
    have hpart : abelianSquares w = SA ∪ SB := by
      ext u
      simp only [SA, SB, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hu
        have hmem := hu
        rw [mem_abelianSquares_iff] at hu
        rcases htriv u hu.1 hu.2 with ⟨c, t, _, rfl⟩
        cases c
        · exact Or.inr ⟨hmem, countA_replicate_false _⟩
        · exact Or.inl ⟨hmem, countB_replicate_true _⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint SA SB := by
      rw [Finset.disjoint_left]
      intro u huA huB
      rw [Finset.mem_filter] at huA huB
      rw [mem_abelianSquares_iff] at huA
      rcases huA.1.2 with ⟨x, y, _, hpos, _, rfl⟩
      have htot := countA_add_countB (x ++ y)
      simp only [List.length_append] at htot
      omega
    have hSA : SA.card = j / 2 := by
      refine card_a_squares_eq_of_bound ?_ ?_
      · intro r hr
        have hri : List.replicate i false = false :: List.replicate (i - 1) false := by
          have hi1 : 1 ≤ i := by have := he2.2.1; omega
          rw [← List.replicate_succ]; congr 1; omega
        have hr1 : List.replicate r true <:+:
            List.replicate h true ++ [false] ++
            (List.replicate (i - 1) false ++ List.replicate j true ++ List.replicate k false) := by
          simpa [w, hri, List.append_assoc] using hr
        rcases replicate_infix_split (by decide : true ≠ false) hr1 with hle1 | hr2
        · have hhj := he1.2.2.2.1; omega
        · have hle_j : ∀ a b, List.replicate r true <:+:
              List.replicate a false ++ List.replicate j true ++ List.replicate b false → r ≤ j := by
            intro a b hinf
            induction a with
            | zero =>
              induction b with
              | zero => exact replicate_infix_replicate_iff.mp (by simpa using hinf)
              | succ b ihb =>
                have hinf' : List.replicate r true <:+:
                    (List.replicate j true ++ List.replicate b false) ++ [false] ++
                    List.replicate 0 true := by
                  have hb : List.replicate (b + 1) false = List.replicate b false ++ [false] := by
                    rw [List.replicate_succ']
                  simpa [hb, List.append_assoc] using hinf
                rcases replicate_infix_rev_split (by decide : true ≠ false) hinf' with h1 | h2
                · exact ihb (by simpa using h1)
                · omega
            | succ a iha =>
              have hinf' : List.replicate r true <:+:
                  List.replicate 0 true ++ [false] ++
                  (List.replicate a false ++ List.replicate j true ++ List.replicate b false) := by
                simpa [List.replicate_succ, List.append_assoc] using hinf
              rcases replicate_infix_split (by decide : true ≠ false) hinf' with h1 | h2
              · omega
              · exact iha h2
          exact hle_j (i - 1) k hr2
      · exact ⟨List.replicate h true ++ List.replicate i false, List.replicate k false,
          by simp [w, List.append_assoc]⟩
    have hSB : SB.card = i / 2 := by
      refine card_b_squares_eq_of_bound ?_ ?_
      · intro r hr
        have hle_i : ∀ a, List.replicate r false <:+:
            List.replicate a true ++ List.replicate i false ++
            List.replicate j true ++ List.replicate k false → r ≤ i := by
          intro a hinf
          induction a with
          | zero =>
            have hj1 : List.replicate j true = true :: List.replicate (j - 1) true := by
              have hjpos := he1.2.1
              rw [← List.replicate_succ]; congr 1; omega
            have hinf1 : List.replicate r false <:+:
                List.replicate i false ++ [true] ++
                (List.replicate (j - 1) true ++ List.replicate k false) := by
              simpa [hj1, List.append_assoc] using hinf
            rcases replicate_infix_split (by decide : false ≠ true) hinf1 with hle1 | hr2
            · exact hle1
            · have hle_k : ∀ c, List.replicate r false <:+:
                  List.replicate c true ++ List.replicate k false → r ≤ k := by
                intro c hc
                induction c with
                | zero => exact replicate_infix_replicate_iff.mp (by simpa using hc)
                | succ c ihc =>
                  have hc' : List.replicate r false <:+:
                      List.replicate 0 false ++ [true] ++
                      (List.replicate c true ++ List.replicate k false) := by
                    simpa [List.replicate_succ, List.append_assoc] using hc
                  rcases replicate_infix_split (by decide : false ≠ true) hc' with h0 | h1
                  · omega
                  · exact ihc h1
              have hrk := hle_k (j - 1) hr2
              have hki := he2.2.2.2.1
              omega
          | succ a iha =>
            have hinf' : List.replicate r false <:+:
                List.replicate 0 false ++ [true] ++
                (List.replicate a true ++ List.replicate i false ++
                  List.replicate j true ++ List.replicate k false) := by
              simpa [List.replicate_succ, List.append_assoc] using hinf
            rcases replicate_infix_split (by decide : false ≠ true) hinf' with h1 | h2
            · omega
            · exact iha h2
        exact hle_i h hr
      · exact ⟨List.replicate h true, List.replicate j true ++ List.replicate k false,
          by simp [w, List.append_assoc]⟩
    unfold theta
    rw [hpart, Finset.card_union_of_disjoint hdisj, hSA, hSB, hj_val, hi_val]
    omega
  refine ⟨htriv, htheta, ?_⟩
  rw [htheta]
  omega

end EffectiveWords

end OMA.P_arxiv_2604_23188

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_23188.main := by
  exact ⟨OMA.P_arxiv_2604_23188.thm_three_runs, OMA.P_arxiv_2604_23188.thm_x0,
    OMA.P_arxiv_2604_23188.thm_x1, OMA.P_arxiv_2604_23188.thm_x2,
    OMA.P_arxiv_2604_23188.thm_x3, OMA.P_arxiv_2604_23188.thm_effective_partition,
    OMA.P_arxiv_2604_23188.thm_effective_word⟩


import OMAStatements.S_oeis_a222267

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Filter Topology Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace A222267Proof

open OMA.S_oeis_a222267

private instance (P Q : Point) : Decidable (primitive P Q) := by
  unfold primitive; infer_instance

private instance (n : ℕ) (P Q : Point) : Decidable (beyond n P Q) := by
  unfold beyond; infer_instance

private def S (n : ℕ) : Finset (Point × Point) :=
  (grid n ×ˢ grid n).filter
    (fun pq => idx n pq.1 < idx n pq.2 ∧ primitive pq.1 pq.2 ∧ beyond n pq.1 pq.2)

private def q0 (n : ℕ) : Finset (Point × Point) :=
  (S n).filter (fun pq => pq.1.1 ≠ pq.2.1 ∧ pq.1.2.1 ≠ pq.2.2.1 ∧ pq.1.2.2 ≠ pq.2.2.2)

private def q1 (n : ℕ) (bx by_ : Bool) : Finset (Point × Point) :=
  (grid n ×ˢ grid n).filter (fun pq =>
    (if bx then pq.1.1 < pq.2.1 else pq.2.1 < pq.1.1) ∧
    (if by_ then pq.1.2.1 < pq.2.2.1 else pq.2.2.1 < pq.1.2.1) ∧
    pq.1.2.2 < pq.2.2.2 ∧ primitive pq.1 pq.2 ∧ beyond n pq.1 pq.2)

private def q2 (n : ℕ) (P : Point) : Point := (n - 1 - P.1, P.2.1, P.2.2)

private def q3 (n : ℕ) (P : Point) : Point := (P.1, n - 1 - P.2.1, P.2.2)

private def w (n A B C : ℕ) : ℕ :=
  (n - A) * (n - B) * (n - C) - (n - 2 * A) * (n - 2 * B) * (n - 2 * C)

private def q4 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.Ico 1 n ×ˢ (Finset.Ico 1 n ×ˢ Finset.Ico 1 n)

private def F (n : ℕ) : ℕ :=
  ∑ t ∈ (q4 n).filter (fun t => Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1), w n t.1 t.2.1 t.2.2

private def S1 (n d : ℕ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 ((n - 1) / d), ((n - d * a : ℕ) : ℝ)

private lemma q5 {n : ℕ} {P : Point} :
    P ∈ grid n ↔ P.1 < n ∧ P.2.1 < n ∧ P.2.2 < n := by
  simp [grid]

private lemma q6 (n : ℕ) : (q0 n).card ≤ a n := by
  simpa [a, S, q0] using Finset.card_filter_le (S n) _

private lemma q7 (n : ℕ) : a n ≤ (q0 n).card + 3 * n ^ 5 := by
  have hsub : q0 n ⊆ S n := Finset.filter_subset _ _
  have hdiff : (S n).card = (q0 n).card + (S n \ q0 n).card := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  change (S n).card ≤ (q0 n).card + 3 * n ^ 5
  rw [hdiff]
  gcongr
  let E1 : Finset (Point × Point) := (grid n ×ˢ grid n).filter (fun pq => pq.1.1 = pq.2.1)
  let E2 : Finset (Point × Point) := (grid n ×ˢ grid n).filter (fun pq => pq.1.2.1 = pq.2.2.1)
  let E3 : Finset (Point × Point) := (grid n ×ˢ grid n).filter (fun pq => pq.1.2.2 = pq.2.2.2)
  have hcov : S n \ q0 n ⊆ E1 ∪ (E2 ∪ E3) := by
    intro pq hpq
    simp only [Finset.mem_sdiff, q0, S, Finset.mem_filter, not_and, not_not] at hpq
    simp only [E1, E2, E3, Finset.mem_union, Finset.mem_filter]
    have hmem := hpq.1.1
    by_cases h1 : pq.1.1 = pq.2.1
    · exact Or.inl ⟨hmem, h1⟩
    · by_cases h2 : pq.1.2.1 = pq.2.2.1
      · exact Or.inr (Or.inl ⟨hmem, h2⟩)
      · exact Or.inr (Or.inr ⟨hmem, hpq.2 hpq.1 h1 h2⟩)
  have hE1 : E1.card ≤ n ^ 5 := by
    have hinj : E1.card ≤ (grid n ×ˢ (Finset.range n ×ˢ Finset.range n)).card := by
      refine Finset.card_le_card_of_injOn (fun pq => (pq.1, (pq.2.2.1, pq.2.2.2))) ?_ ?_
      · intro pq hpq
        simp only [Finset.mem_coe, E1, Finset.mem_filter, Finset.mem_product, q5] at hpq
        simp only [Finset.mem_coe, Finset.mem_product, q5, Finset.mem_range]
        exact ⟨hpq.1.1, hpq.1.2.2.1, hpq.1.2.2.2⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_coe, E1, Finset.mem_filter] at hp1 hp2
        simp only [Prod.mk.injEq] at heq
        rcases p1 with ⟨⟨a1, b1, c1⟩, ⟨d1, e1, f1⟩⟩
        rcases p2 with ⟨⟨a2, b2, c2⟩, ⟨d2, e2, f2⟩⟩
        simp only [Prod.mk.injEq] at hp1 hp2 heq ⊢
        omega
    simpa [grid, pow_succ, mul_assoc] using hinj
  have hE2 : E2.card ≤ n ^ 5 := by
    have hinj : E2.card ≤ (grid n ×ˢ (Finset.range n ×ˢ Finset.range n)).card := by
      refine Finset.card_le_card_of_injOn (fun pq => (pq.1, (pq.2.1, pq.2.2.2))) ?_ ?_
      · intro pq hpq
        simp only [Finset.mem_coe, E2, Finset.mem_filter, Finset.mem_product, q5] at hpq
        simp only [Finset.mem_coe, Finset.mem_product, q5, Finset.mem_range]
        exact ⟨hpq.1.1, hpq.1.2.1, hpq.1.2.2.2⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_coe, E2, Finset.mem_filter] at hp1 hp2
        simp only [Prod.mk.injEq] at heq
        rcases p1 with ⟨⟨a1, b1, c1⟩, ⟨d1, e1, f1⟩⟩
        rcases p2 with ⟨⟨a2, b2, c2⟩, ⟨d2, e2, f2⟩⟩
        simp only [Prod.mk.injEq] at hp1 hp2 heq ⊢
        omega
    simpa [grid, pow_succ, mul_assoc] using hinj
  have hE3 : E3.card ≤ n ^ 5 := by
    have hinj : E3.card ≤ (grid n ×ˢ (Finset.range n ×ˢ Finset.range n)).card := by
      refine Finset.card_le_card_of_injOn (fun pq => (pq.1, (pq.2.1, pq.2.2.1))) ?_ ?_
      · intro pq hpq
        simp only [Finset.mem_coe, E3, Finset.mem_filter, Finset.mem_product, q5] at hpq
        simp only [Finset.mem_coe, Finset.mem_product, q5, Finset.mem_range]
        exact ⟨hpq.1.1, hpq.1.2.1, hpq.1.2.2.1⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_coe, E3, Finset.mem_filter] at hp1 hp2
        simp only [Prod.mk.injEq] at heq
        rcases p1 with ⟨⟨a1, b1, c1⟩, ⟨d1, e1, f1⟩⟩
        rcases p2 with ⟨⟨a2, b2, c2⟩, ⟨d2, e2, f2⟩⟩
        simp only [Prod.mk.injEq] at hp1 hp2 heq ⊢
        omega
    simpa [grid, pow_succ, mul_assoc] using hinj
  calc (S n \ q0 n).card
      ≤ (E1 ∪ (E2 ∪ E3)).card := Finset.card_le_card hcov
    _ ≤ E1.card + (E2 ∪ E3).card := Finset.card_union_le _ _
    _ ≤ E1.card + (E2.card + E3.card) := by gcongr; exact Finset.card_union_le _ _
    _ ≤ n ^ 5 + (n ^ 5 + n ^ 5) := by omega
    _ = 3 * n ^ 5 := by ring

private lemma q8 {n : ℕ} {P Q : Point}
    (hP : P ∈ grid n) (_hQ : Q ∈ grid n) (hz : P.2.2 < Q.2.2) :
    idx n P < idx n Q := by
  rw [q5] at hP
  unfold idx
  have h1 : P.1 + n * P.2.1 < n ^ 2 := by nlinarith
  have h2 : n ^ 2 * P.2.2 + n ^ 2 ≤ n ^ 2 * Q.2.2 := by nlinarith
  omega

private lemma q9 {n : ℕ} {P Q : Point}
    (hP : P ∈ grid n) (hQ : Q ∈ grid n) (hz : P.2.2 ≠ Q.2.2) :
    idx n P < idx n Q ↔ P.2.2 < Q.2.2 := by
  constructor
  · intro hlt
    by_contra hnot
    have hgt : Q.2.2 < P.2.2 := by omega
    have := q8 hQ hP hgt
    omega
  · exact q8 hP hQ

private lemma q10 {n : ℕ} {P : Point} (hP : P ∈ grid n) :
    q2 n P ∈ grid n := by
  rw [q5] at hP ⊢
  simp only [q2]
  omega

private lemma q11 {n : ℕ} {P : Point} (hP : P ∈ grid n) :
    q2 n (q2 n P) = P := by
  rw [q5] at hP
  rcases P with ⟨x, y, z⟩
  simp only [q2, Prod.mk.injEq, and_true] at hP ⊢
  omega

private lemma q12 {n : ℕ} {P Q : Point} (hP : P ∈ grid n) (hQ : Q ∈ grid n) :
    primitive (q2 n P) (q2 n Q) ↔ primitive P Q := by
  rw [q5] at hP hQ
  unfold primitive dir q2
  simp only
  have hdx : ((n - 1 - Q.1 : ℕ) : ℤ) - ((n - 1 - P.1 : ℕ) : ℤ) = -((Q.1 : ℤ) - (P.1 : ℤ)) := by
    omega
  rw [hdx, Int.natAbs_neg]

private lemma q13 {n : ℕ} {P Q : Point} (hP : P ∈ grid n) (hQ : Q ∈ grid n) :
    beyond n (q2 n P) (q2 n Q) ↔ beyond n P Q := by
  rw [q5] at hP hQ
  unfold beyond q2
  simp only
  have h1 : 2 * ((n - 1 - P.1 : ℕ) : ℤ) - ((n - 1 - Q.1 : ℕ) : ℤ) =
      (n : ℤ) - 1 - (2 * (P.1 : ℤ) - (Q.1 : ℤ)) := by omega
  rw [h1]
  omega

private lemma q14 {n : ℕ} {P : Point} (hP : P ∈ grid n) :
    q3 n P ∈ grid n := by
  rw [q5] at hP ⊢
  simp only [q3]
  omega

private lemma q15 {n : ℕ} {P : Point} (hP : P ∈ grid n) :
    q3 n (q3 n P) = P := by
  rw [q5] at hP
  rcases P with ⟨x, y, z⟩
  simp only [q3, Prod.mk.injEq, and_true, true_and] at hP ⊢
  omega

private lemma q16 {n : ℕ} {P Q : Point} (hP : P ∈ grid n) (hQ : Q ∈ grid n) :
    primitive (q3 n P) (q3 n Q) ↔ primitive P Q := by
  rw [q5] at hP hQ
  unfold primitive dir q3
  simp only
  have hdy : ((n - 1 - Q.2.1 : ℕ) : ℤ) - ((n - 1 - P.2.1 : ℕ) : ℤ) =
      -((Q.2.1 : ℤ) - (P.2.1 : ℤ)) := by omega
  rw [hdy, Int.natAbs_neg]

private lemma q17 {n : ℕ} {P Q : Point} (hP : P ∈ grid n) (hQ : Q ∈ grid n) :
    beyond n (q3 n P) (q3 n Q) ↔ beyond n P Q := by
  rw [q5] at hP hQ
  unfold beyond q3
  simp only
  have h1 : 2 * ((n - 1 - P.2.1 : ℕ) : ℤ) - ((n - 1 - Q.2.1 : ℕ) : ℤ) =
      (n : ℤ) - 1 - (2 * (P.2.1 : ℤ) - (Q.2.1 : ℤ)) := by omega
  rw [h1]
  omega

private lemma q18 (n : ℕ) (by_ : Bool) :
    (q1 n false by_).card = (q1 n true by_).card := by
  refine Finset.card_bij (fun pq _ => (q2 n pq.1, q2 n pq.2)) ?_ ?_ ?_
  · intro pq hpq
    simp only [q1, Finset.mem_filter, Finset.mem_product] at hpq ⊢
    rcases hpq with ⟨⟨hP, hQ⟩, hx, hy, hz, hprim, hbey⟩
    have hP' := q5.mp hP
    have hQ' := q5.mp hQ
    refine ⟨⟨q10 hP, q10 hQ⟩, ?_, ?_, ?_,
      (q12 hP hQ).mpr hprim, (q13 hP hQ).mpr hbey⟩
    · simp only [q2, Bool.false_eq_true, ↓reduceIte] at hx ⊢
      omega
    · simpa [q2] using hy
    · simpa [q2] using hz
  · intro pq1 hpq1 pq2 hpq2 heq
    simp only [q1, Finset.mem_filter, Finset.mem_product] at hpq1 hpq2
    simp only [Prod.mk.injEq] at heq
    refine Prod.ext ?_ ?_
    · have := congr_arg (q2 n) heq.1
      rwa [q11 hpq1.1.1, q11 hpq2.1.1] at this
    · have := congr_arg (q2 n) heq.2
      rwa [q11 hpq1.1.2, q11 hpq2.1.2] at this
  · intro pq hpq
    simp only [q1, Finset.mem_filter, Finset.mem_product] at hpq
    rcases hpq with ⟨⟨hP, hQ⟩, hx, hy, hz, hprim, hbey⟩
    have hP' := q5.mp hP
    have hQ' := q5.mp hQ
    refine ⟨(q2 n pq.1, q2 n pq.2), ?_, ?_⟩
    · simp only [q1, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨q10 hP, q10 hQ⟩, ?_, ?_, ?_,
        (q12 hP hQ).mpr hprim, (q13 hP hQ).mpr hbey⟩
      · simp only [q2, Bool.false_eq_true, ↓reduceIte] at hx ⊢
        omega
      · simpa [q2] using hy
      · simpa [q2] using hz
    · exact Prod.ext (q11 hP) (q11 hQ)

private lemma q19 (n : ℕ) (bx : Bool) :
    (q1 n bx false).card = (q1 n bx true).card := by
  refine Finset.card_bij (fun pq _ => (q3 n pq.1, q3 n pq.2)) ?_ ?_ ?_
  · intro pq hpq
    simp only [q1, Finset.mem_filter, Finset.mem_product] at hpq ⊢
    rcases hpq with ⟨⟨hP, hQ⟩, hx, hy, hz, hprim, hbey⟩
    have hP' := q5.mp hP
    have hQ' := q5.mp hQ
    refine ⟨⟨q14 hP, q14 hQ⟩, ?_, ?_, ?_,
      (q16 hP hQ).mpr hprim, (q17 hP hQ).mpr hbey⟩
    · simpa [q3] using hx
    · simp only [q3, Bool.false_eq_true, ↓reduceIte] at hy ⊢
      omega
    · simpa [q3] using hz
  · intro pq1 hpq1 pq2 hpq2 heq
    simp only [q1, Finset.mem_filter, Finset.mem_product] at hpq1 hpq2
    simp only [Prod.mk.injEq] at heq
    refine Prod.ext ?_ ?_
    · have := congr_arg (q3 n) heq.1
      rwa [q15 hpq1.1.1, q15 hpq2.1.1] at this
    · have := congr_arg (q3 n) heq.2
      rwa [q15 hpq1.1.2, q15 hpq2.1.2] at this
  · intro pq hpq
    simp only [q1, Finset.mem_filter, Finset.mem_product] at hpq
    rcases hpq with ⟨⟨hP, hQ⟩, hx, hy, hz, hprim, hbey⟩
    have hP' := q5.mp hP
    have hQ' := q5.mp hQ
    refine ⟨(q3 n pq.1, q3 n pq.2), ?_, ?_⟩
    · simp only [q1, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨q14 hP, q14 hQ⟩, ?_, ?_, ?_,
        (q16 hP hQ).mpr hprim, (q17 hP hQ).mpr hbey⟩
      · simpa [q3] using hx
      · simp only [q3, Bool.false_eq_true, ↓reduceIte] at hy ⊢
        omega
      · simpa [q3] using hz
    · exact Prod.ext (q15 hP) (q15 hQ)

private lemma q20 (n : ℕ) :
    (q0 n).card = 4 * (q1 n true true).card := by
  have hunion : q0 n =
      (q1 n true true ∪ q1 n true false) ∪
      (q1 n false true ∪ q1 n false false) := by
    ext pq
    simp only [q0, S, q1, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨hP, hQ⟩, hidx, hprim, hbey⟩, hnx, hny, hnz⟩
      have hz : pq.1.2.2 < pq.2.2.2 := (q9 hP hQ hnz).mp hidx
      rcases lt_or_gt_of_ne hnx with hx | hx <;> rcases lt_or_gt_of_ne hny with hy | hy
      · exact Or.inl (Or.inl ⟨⟨hP, hQ⟩, by simp [hx], by simp [hy], hz, hprim, hbey⟩)
      · exact Or.inl (Or.inr ⟨⟨hP, hQ⟩, by simp [hx], by simp [hy], hz, hprim, hbey⟩)
      · exact Or.inr (Or.inl ⟨⟨hP, hQ⟩, by simp [hx], by simp [hy], hz, hprim, hbey⟩)
      · exact Or.inr (Or.inr ⟨⟨hP, hQ⟩, by simp [hx], by simp [hy], hz, hprim, hbey⟩)
    · rintro ((⟨⟨hP, hQ⟩, hx, hy, hz, hprim, hbey⟩ | ⟨⟨hP, hQ⟩, hx, hy, hz, hprim, hbey⟩) |
              (⟨⟨hP, hQ⟩, hx, hy, hz, hprim, hbey⟩ | ⟨⟨hP, hQ⟩, hx, hy, hz, hprim, hbey⟩)) <;>
      · simp only [Bool.false_eq_true, ↓reduceIte] at hx hy
        refine ⟨⟨⟨hP, hQ⟩, q8 hP hQ hz, hprim, hbey⟩, by omega, by omega, by omega⟩
  have hd1 : Disjoint (q1 n true true) (q1 n true false) := by
    rw [Finset.disjoint_left]
    intro pq h1 h2
    simp only [q1, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte] at h1 h2
    omega
  have hd2 : Disjoint (q1 n false true) (q1 n false false) := by
    rw [Finset.disjoint_left]
    intro pq h1 h2
    simp only [q1, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte] at h1 h2
    omega
  have hd12 : Disjoint (q1 n true true ∪ q1 n true false)
      (q1 n false true ∪ q1 n false false) := by
    rw [Finset.disjoint_left]
    intro pq h1 h2
    simp only [Finset.mem_union, q1, Finset.mem_filter, Bool.false_eq_true, ↓reduceIte] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  rw [hunion, Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd1,
    Finset.card_union_of_disjoint hd2, q19 n true, q19 n false,
    q18 n true]
  ring

private lemma q21 (n : ℕ) :
    (q1 n true true).card = F n := by
  let dirs := (q4 n).filter (fun t => Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1)
  let fiber (t : ℕ × ℕ × ℕ) : Finset Point :=
    (Finset.range (n - t.1) ×ˢ (Finset.range (n - t.2.1) ×ˢ Finset.range (n - t.2.2))) \
    (Finset.Ico t.1 (n - t.1) ×ˢ (Finset.Ico t.2.1 (n - t.2.1) ×ˢ Finset.Ico t.2.2 (n - t.2.2)))
  have hfiber_card : ∀ t ∈ dirs, (fiber t).card = w n t.1 t.2.1 t.2.2 := by
    intro t _
    have hsub : Finset.Ico t.1 (n - t.1) ×ˢ
        (Finset.Ico t.2.1 (n - t.2.1) ×ˢ Finset.Ico t.2.2 (n - t.2.2)) ⊆
        Finset.range (n - t.1) ×ˢ (Finset.range (n - t.2.1) ×ˢ Finset.range (n - t.2.2)) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hp ⊢
      exact ⟨hp.1.2, hp.2.1.2, hp.2.2.2⟩
    simp only [fiber, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_product,
      Finset.card_range, Nat.card_Ico, w]
    have h1 : n - t.1 - t.1 = n - 2 * t.1 := by omega
    have h2 : n - t.2.1 - t.2.1 = n - 2 * t.2.1 := by omega
    have h3 : n - t.2.2 - t.2.2 = n - 2 * t.2.2 := by omega
    rw [h1, h2, h3]
    ring_nf
  have hF : F n = (dirs.sigma fiber).card := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun t ht => (hfiber_card t ht).symm)
  rw [hF]
  refine Finset.card_bij
    (fun pq _ => ⟨(pq.2.1 - pq.1.1, pq.2.2.1 - pq.1.2.1, pq.2.2.2 - pq.1.2.2), pq.1⟩) ?_ ?_ ?_
  · intro pq hpq
    simp only [q1, Finset.mem_filter, Finset.mem_product, q5, ↓reduceIte] at hpq
    rcases hpq with ⟨⟨⟨hpx, hpy, hpz⟩, ⟨hqx, hqy, hqz⟩⟩, hx, hy, hz, hprim, hbey⟩
    simp only [Finset.mem_sigma, dirs, q4, fiber, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_range]
    refine ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩,
      ⟨by omega, by omega, by omega⟩, ?_⟩
    · unfold primitive dir at hprim
      have e1 : ((pq.2.1 : ℤ) - (pq.1.1 : ℤ)).natAbs = pq.2.1 - pq.1.1 := by omega
      have e2 : ((pq.2.2.1 : ℤ) - (pq.1.2.1 : ℤ)).natAbs = pq.2.2.1 - pq.1.2.1 := by omega
      have e3 : ((pq.2.2.2 : ℤ) - (pq.1.2.2 : ℤ)).natAbs = pq.2.2.2 - pq.1.2.2 := by omega
      simpa [e1, e2, e3] using hprim
    · unfold beyond at hbey
      intro ⟨⟨h1, _⟩, ⟨h2, _⟩, ⟨h3, _⟩⟩
      omega
  · intro pq1 hpq1 pq2 hpq2 heq
    simp only [q1, Finset.mem_filter, Finset.mem_product, ↓reduceIte] at hpq1 hpq2
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
    rcases pq1 with ⟨⟨x1, y1, z1⟩, ⟨u1, v1, w1⟩⟩
    rcases pq2 with ⟨⟨x2, y2, z2⟩, ⟨u2, v2, w2⟩⟩
    simp only [Prod.mk.injEq] at hpq1 hpq2 heq ⊢
    omega
  · intro s hs
    rcases s with ⟨⟨A, B, C⟩, ⟨px, py, pz⟩⟩
    simp only [Finset.mem_sigma, dirs, q4, fiber, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Ico, Finset.mem_sdiff, Finset.mem_range] at hs
    rcases hs with ⟨⟨⟨⟨hA1, hAn⟩, ⟨hB1, hBn⟩, ⟨hC1, hCn⟩⟩, hgcd⟩, ⟨hpx, hpy, hpz⟩, hnot⟩
    refine ⟨((px, py, pz), (px + A, py + B, pz + C)), ?_, ?_⟩
    · simp only [q1, Finset.mem_filter, Finset.mem_product, q5, ↓reduceIte]
      refine ⟨⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩,
        by omega, by omega, by omega, ?_, ?_⟩
      · unfold primitive dir
        have e1 : (((px + A : ℕ) : ℤ) - (px : ℤ)).natAbs = A := by omega
        have e2 : (((py + B : ℕ) : ℤ) - (py : ℤ)).natAbs = B := by omega
        have e3 : (((pz + C : ℕ) : ℤ) - (pz : ℤ)).natAbs = C := by omega
        simpa [e1, e2, e3] using hgcd
      · unfold beyond
        by_contra hnb
        dsimp only at hnb
        apply hnot
        exact ⟨⟨by omega, hpx⟩, ⟨by omega, hpy⟩, ⟨by omega, hpz⟩⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, and_true]
      exact ⟨by omega, by omega, by omega⟩

private lemma q22 (n : ℕ) : 4 * F n ≤ a n ∧ a n ≤ 4 * F n + 3 * n ^ 5 := by
  have h1 := q6 n
  have h2 := q7 n
  rw [q20, q21] at h1 h2
  exact ⟨h1, h2⟩

private lemma q23 (k : ℕ) :
    ∑ g ∈ k.divisors, (μ g : ℤ) = if k = 1 then 1 else 0 := by
  have h := congr_arg (fun f : ArithmeticFunction ℤ => f k) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h
  simpa [ArithmeticFunction.one_apply] using h

private lemma q24 (n g : ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g) :
    ∑ x ∈ (Finset.Ico 1 n).filter (fun x => g ∣ x), ((n - x : ℕ) : ℝ) = S1 n g := by
  unfold S1
  refine Finset.sum_bij (fun x _ => x / g) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    simp only [Finset.mem_Icc]
    rcases hx.2 with ⟨k, rfl⟩
    have hk : g * k / g = k := Nat.mul_div_cancel_left k (by omega)
    rw [hk]
    refine ⟨?_, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)⟩
    by_contra h0
    have : k = 0 := by omega
    subst this
    omega
  · intro x1 hx1 x2 hx2 heq
    simp only [Finset.mem_filter] at hx1 hx2
    rcases hx1.2 with ⟨k1, rfl⟩
    rcases hx2.2 with ⟨k2, rfl⟩
    rw [Nat.mul_div_cancel_left k1 (by omega), Nat.mul_div_cancel_left k2 (by omega)] at heq
    rw [heq]
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    have hga : a * g ≤ n - 1 := (Nat.le_div_iff_mul_le (by omega)).mp ha.2
    refine ⟨g * a, ?_, Nat.mul_div_cancel_left a (by omega)⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by nlinarith, by rw [mul_comm]; omega⟩, dvd_mul_right g a⟩
  · intro x hx
    simp only [Finset.mem_filter] at hx
    rw [Nat.mul_div_cancel' hx.2]

private lemma q25 (n g : ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g) :
    ∑ x ∈ (Finset.Ico 1 n).filter (fun x => g ∣ x), ((n - 2 * x : ℕ) : ℝ) = S1 n (2 * g) := by
  have hstep1 :
      ∑ x ∈ (Finset.Ico 1 n).filter (fun x => g ∣ x), ((n - 2 * x : ℕ) : ℝ) =
      ∑ a ∈ Finset.Icc 1 ((n - 1) / g), ((n - 2 * g * a : ℕ) : ℝ) := by
    refine Finset.sum_bij (fun x _ => x / g) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ico] at hx
      simp only [Finset.mem_Icc]
      rcases hx.2 with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left k (by omega)]
      refine ⟨?_, (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)⟩
      by_contra h0
      have : k = 0 := by omega
      subst this
      omega
    · intro x1 hx1 x2 hx2 heq
      simp only [Finset.mem_filter] at hx1 hx2
      rcases hx1.2 with ⟨k1, rfl⟩
      rcases hx2.2 with ⟨k2, rfl⟩
      rw [Nat.mul_div_cancel_left k1 (by omega), Nat.mul_div_cancel_left k2 (by omega)] at heq
      rw [heq]
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      have hga : a * g ≤ n - 1 := (Nat.le_div_iff_mul_le (by omega)).mp ha.2
      refine ⟨g * a, ?_, Nat.mul_div_cancel_left a (by omega)⟩
      simp only [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by nlinarith, by rw [mul_comm]; omega⟩, dvd_mul_right g a⟩
    · intro x hx
      simp only [Finset.mem_filter] at hx
      have hmul : g * (x / g) = x := Nat.mul_div_cancel' hx.2
      have : 2 * g * (x / g) = 2 * x := by rw [mul_assoc, hmul]
      rw [this]
  rw [hstep1]
  unfold S1
  symm
  refine Finset.sum_subset ?_ ?_
  · intro a ha
    simp only [Finset.mem_Icc] at ha ⊢
    refine ⟨ha.1, le_trans ha.2 ?_⟩
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hmul : 2 * g * ((n - 1) / (2 * g)) ≤ n - 1 := Nat.mul_div_le (n - 1) (2 * g)
    nlinarith
  · intro a ha hnot
    simp only [Finset.mem_Icc] at ha hnot
    have hgt : (n - 1) / (2 * g) < a := by omega
    have hge : n ≤ 2 * g * a := by
      by_contra hlt
      have : a * (2 * g) ≤ n - 1 := by rw [mul_comm]; omega
      have := (Nat.le_div_iff_mul_le (by omega)).mpr this
      omega
    have hsub0 : n - 2 * g * a = 0 := Nat.sub_eq_zero_of_le hge
    simp [hsub0]

private lemma q26 (n : ℕ) (hn : 1 ≤ n) :
    (F n : ℝ) = ∑ g ∈ Finset.Ico 1 n, (μ g : ℝ) * ((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) := by
  have hZ : (F n : ℤ) =
      ∑ g ∈ Finset.Ico 1 n, (μ g : ℤ) *
        ∑ t ∈ (q4 n).filter (fun t => g ∣ t.1 ∧ g ∣ t.2.1 ∧ g ∣ t.2.2),
          (w n t.1 t.2.1 t.2.2 : ℤ) := by
    unfold F
    rw [Nat.cast_sum, Finset.sum_filter]
    have hstep :
        ∑ t ∈ q4 n, (if Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2 = 1 then (w n t.1 t.2.1 t.2.2 : ℤ) else 0) =
        ∑ t ∈ q4 n, ∑ g ∈ Finset.Ico 1 n,
          if g ∣ t.1 ∧ g ∣ t.2.1 ∧ g ∣ t.2.2 then (μ g : ℤ) * (w n t.1 t.2.1 t.2.2 : ℤ) else 0 := by
      refine Finset.sum_congr rfl fun t ht => ?_
      simp only [q4, Finset.mem_product, Finset.mem_Ico] at ht
      let k := Nat.gcd (Nat.gcd t.1 t.2.1) t.2.2
      have hkpos : 1 ≤ k := Nat.pos_of_ne_zero (by
        intro h0
        have h1 : t.2.2 = 0 := by
          have := Nat.gcd_eq_zero_iff.mp h0
          exact this.2
        omega)
      have hdiv : k.divisors = (Finset.Ico 1 n).filter (fun g => g ∣ t.1 ∧ g ∣ t.2.1 ∧ g ∣ t.2.2) := by
        ext g
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ico, k]
        constructor
        · rintro ⟨hdvd, _⟩
          have h1 : g ∣ Nat.gcd t.1 t.2.1 ∧ g ∣ t.2.2 := Nat.dvd_gcd_iff.mp hdvd
          have h2 : g ∣ t.1 ∧ g ∣ t.2.1 := Nat.dvd_gcd_iff.mp h1.1
          have hgpos : 1 ≤ g := Nat.pos_of_dvd_of_pos h2.1 (by omega)
          have hgle : g ≤ t.1 := Nat.le_of_dvd (by omega) h2.1
          exact ⟨⟨hgpos, by omega⟩, h2.1, h2.2, h1.2⟩
        · rintro ⟨⟨_, _⟩, h1, h2, h3⟩
          exact ⟨Nat.dvd_gcd (Nat.dvd_gcd h1 h2) h3, by omega⟩
      have hmob := q23 k
      rw [hdiv, Finset.sum_filter] at hmob
      have hmul : (∑ g ∈ Finset.Ico 1 n,
          if g ∣ t.1 ∧ g ∣ t.2.1 ∧ g ∣ t.2.2 then (μ g : ℤ) else 0) * (w n t.1 t.2.1 t.2.2 : ℤ) =
          if k = 1 then (w n t.1 t.2.1 t.2.2 : ℤ) else 0 := by
        rw [hmob]
        split_ifs <;> ring
      rw [← hmul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      split_ifs <;> ring
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  have hR : (F n : ℝ) = ((F n : ℤ) : ℝ) := by norm_cast
  rw [hR, hZ, Int.cast_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  simp only [Finset.mem_Ico] at hg
  rw [Int.cast_mul, Int.cast_sum]
  congr 1
  let M : Finset ℕ := (Finset.Ico 1 n).filter (fun x => g ∣ x)
  have hprod : (q4 n).filter (fun t => g ∣ t.1 ∧ g ∣ t.2.1 ∧ g ∣ t.2.2) = M ×ˢ (M ×ˢ M) := by
    ext ⟨a, b, c⟩
    simp only [q4, M, Finset.mem_filter, Finset.mem_product]
    tauto
  rw [hprod]
  have hw_cast : ∀ t : ℕ × ℕ × ℕ, ((w n t.1 t.2.1 t.2.2 : ℤ) : ℝ) =
      ((n - t.1 : ℕ) : ℝ) * ((n - t.2.1 : ℕ) : ℝ) * ((n - t.2.2 : ℕ) : ℝ) -
      ((n - 2 * t.1 : ℕ) : ℝ) * ((n - 2 * t.2.1 : ℕ) : ℝ) * ((n - 2 * t.2.2 : ℕ) : ℝ) := by
    intro t
    have hle : (n - 2 * t.1) * (n - 2 * t.2.1) * (n - 2 * t.2.2) ≤
        (n - t.1) * (n - t.2.1) * (n - t.2.2) := by
      gcongr <;> omega
    unfold w
    rw [Int.cast_natCast, Nat.cast_sub hle]
    push_cast
    ring
  simp_rw [hw_cast, Finset.sum_sub_distrib]
  have hfac : ∀ f : ℕ → ℝ,
      ∑ t ∈ M ×ˢ (M ×ˢ M), f t.1 * f t.2.1 * f t.2.2 = (∑ x ∈ M, f x) ^ 3 := by
    intro f
    simp_rw [Finset.sum_product, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  rw [hfac (fun x => ((n - x : ℕ) : ℝ)), hfac (fun x => ((n - 2 * x : ℕ) : ℝ)),
    q24 n g hn hg.1, q25 n g hn hg.1]

private lemma q27 (m : ℕ) :
    2 * ∑ a ∈ Finset.Icc 1 m, (a : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    push_cast
    linarith

private lemma q28 (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    0 ≤ S1 n d ∧
    S1 n d ≤ (n : ℝ) ^ 2 / (2 * (d : ℝ)) ∧
    (n : ℝ) ^ 2 / (2 * (d : ℝ)) - S1 n d ≤ (n : ℝ) / 2 := by
  have hnonneg : 0 ≤ S1 n d := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  set m := (n - 1) / d
  set r := (n - 1) % d
  have hdiv : d * m + r = n - 1 := Nat.div_add_mod (n - 1) d
  have hS1_eq : 2 * S1 n d = 2 * (m : ℝ) * (n : ℝ) - (d : ℝ) * (m : ℝ) * ((m : ℝ) + 1) := by
    have hsum : S1 n d = ∑ a ∈ Finset.Icc 1 m, ((n : ℝ) - (d : ℝ) * (a : ℝ)) := by
      unfold S1
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_Icc] at ha
      have hda : d * a ≤ n := by
        have : d * a ≤ d * m := Nat.mul_le_mul_left d ha.2
        omega
      rw [Nat.cast_sub hda, Nat.cast_mul]
    rw [hsum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hcard : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hcard]
    have h2 := q27 m
    calc 2 * ((m : ℝ) * (n : ℝ) - (d : ℝ) * ∑ i ∈ Finset.Icc 1 m, (i : ℝ))
        = 2 * (m : ℝ) * (n : ℝ) - (d : ℝ) * (2 * ∑ i ∈ Finset.Icc 1 m, (i : ℝ)) := by ring
      _ = 2 * (m : ℝ) * (n : ℝ) - (d : ℝ) * ((m : ℝ) * ((m : ℝ) + 1)) := by rw [h2]
      _ = 2 * (m : ℝ) * (n : ℝ) - (d : ℝ) * (m : ℝ) * ((m : ℝ) + 1) := by ring
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set t : ℝ := (r : ℝ) + 1
  have hdm : (d : ℝ) * (m : ℝ) = (n : ℝ) - t := by
    have h1 : (d : ℝ) * (m : ℝ) + (r : ℝ) = (n : ℝ) - 1 := by
      have h2 : ((d * m + r : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hdiv
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hn] at h2
      simpa using h2
    linarith
  have h2d : 2 * (d : ℝ) * S1 n d =
      (n : ℝ) ^ 2 - (d : ℝ) * (n : ℝ) + t * ((d : ℝ) - t) := by
    calc 2 * (d : ℝ) * S1 n d
        = (d : ℝ) * (2 * S1 n d) := by ring
      _ = 2 * ((d : ℝ) * (m : ℝ)) * (n : ℝ) -
          ((d : ℝ) * (m : ℝ)) * ((d : ℝ) * (m : ℝ) + (d : ℝ)) := by rw [hS1_eq]; ring
      _ = 2 * ((n : ℝ) - t) * (n : ℝ) - ((n : ℝ) - t) * ((n : ℝ) - t + (d : ℝ)) := by rw [hdm]
      _ = (n : ℝ) ^ 2 - (d : ℝ) * (n : ℝ) + t * ((d : ℝ) - t) := by ring
  have hr_lt : r < d := Nat.mod_lt (n - 1) (by omega)
  have hr_le : r ≤ n - 1 := Nat.mod_le (n - 1) d
  have ht1 : 0 ≤ t := by positivity
  have htd : t ≤ (d : ℝ) := by
    have : r + 1 ≤ d := hr_lt
    have : ((r + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast this
    simpa [t] using this
  have htn : t ≤ (n : ℝ) := by
    have : r + 1 ≤ n := by omega
    have : ((r + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    simpa [t] using this
  have hprod_nonneg : 0 ≤ t * ((d : ℝ) - t) := mul_nonneg ht1 (by linarith)
  have hprod_le : t * ((d : ℝ) - t) ≤ (n : ℝ) * (d : ℝ) := by nlinarith
  refine ⟨hnonneg, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · have hdiff : (n : ℝ) ^ 2 / (2 * (d : ℝ)) - S1 n d =
        ((d : ℝ) * (n : ℝ) - t * ((d : ℝ) - t)) / (2 * (d : ℝ)) := by
      field_simp [hd_pos.ne']
      linarith
    rw [hdiff, div_le_iff₀ (by positivity)]
    nlinarith

private lemma q29 {x y e : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (he : y - x ≤ e) :
    0 ≤ y ^ 3 - x ^ 3 ∧ y ^ 3 - x ^ 3 ≤ 3 * y ^ 2 * e := by
  have hfac : y ^ 3 - x ^ 3 = (y - x) * (y ^ 2 + y * x + x ^ 2) := by ring
  rw [hfac]
  have h1 : 0 ≤ y - x := by linarith
  have h2 : 0 ≤ y ^ 2 + y * x + x ^ 2 := by nlinarith
  have h3 : y ^ 2 + y * x + x ^ 2 ≤ 3 * y ^ 2 := by nlinarith
  exact ⟨mul_nonneg h1 h2, by nlinarith⟩

private lemma q30 (n g : ℕ) (hn : 1 ≤ n) (hg : 1 ≤ g) :
    |((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) - (7 / 64 : ℝ) * (n : ℝ) ^ 6 / (g : ℝ) ^ 3| ≤
      (n : ℝ) ^ 5 / (g : ℝ) ^ 2 := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by positivity
  have h1 := q28 n g hn hg
  have h2 := q28 n (2 * g) hn (by omega)
  have hc1 := q29 h1.1 h1.2.1 h1.2.2
  have hc2 := q29 h2.1 h2.2.1 h2.2.2
  have hy1 : ((n : ℝ) ^ 2 / (2 * (g : ℝ))) ^ 3 = (n : ℝ) ^ 6 / (8 * (g : ℝ) ^ 3) := by
    field_simp; ring
  have hy2 : ((n : ℝ) ^ 2 / (2 * ((2 * g : ℕ) : ℝ))) ^ 3 = (n : ℝ) ^ 6 / (64 * (g : ℝ) ^ 3) := by
    push_cast; field_simp; ring
  have he1 : 3 * ((n : ℝ) ^ 2 / (2 * (g : ℝ))) ^ 2 * ((n : ℝ) / 2) =
      (3 / 8 : ℝ) * ((n : ℝ) ^ 5 / (g : ℝ) ^ 2) := by
    field_simp; ring
  have he2 : 3 * ((n : ℝ) ^ 2 / (2 * ((2 * g : ℕ) : ℝ))) ^ 2 * ((n : ℝ) / 2) =
      (3 / 32 : ℝ) * ((n : ℝ) ^ 5 / (g : ℝ) ^ 2) := by
    push_cast; field_simp; ring
  rw [hy1, he1] at hc1
  rw [hy2, he2] at hc2
  have hsplit :
      ((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) - (7 / 64 : ℝ) * (n : ℝ) ^ 6 / (g : ℝ) ^ 3 =
      ((n : ℝ) ^ 6 / (64 * (g : ℝ) ^ 3) - (S1 n (2 * g)) ^ 3) -
      ((n : ℝ) ^ 6 / (8 * (g : ℝ) ^ 3) - (S1 n g) ^ 3) := by
    field_simp; ring
  rw [hsplit, abs_le]
  have hn5 : 0 ≤ (n : ℝ) ^ 5 / (g : ℝ) ^ 2 := by positivity
  constructor <;> linarith

private lemma q31 (n : ℕ) :
    ∑ g ∈ Finset.Ico 1 n, (1 : ℝ) / (g : ℝ) ^ 2 ≤ 2 := by
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ k =>
      have hmain : ∀ j : ℕ, 1 ≤ j →
          ∑ g ∈ Finset.Ico 1 (j + 1), (1 : ℝ) / (g : ℝ) ^ 2 ≤ 2 - 1 / (j : ℝ) := by
        intro j hj
        induction j with
        | zero => omega
        | succ r ih =>
          rcases eq_or_ne r 0 with rfl | hr
          · norm_num
          · have hsplit : Finset.Ico 1 (r + 1 + 1) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp)]
            have hr1 : 1 ≤ r := by omega
            have ihr := ih hr1
            have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
            have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤
                1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
              push_cast
              rw [div_sub_div _ _ hr_pos.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            linarith
      have h1 := hmain (k + 1) (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith

private lemma q32 (g : ℕ) : |(μ g : ℝ)| ≤ 1 := by
  by_cases h : Squarefree g
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]
    norm_num

private lemma q33 (n : ℕ) (hn : 1 ≤ n) :
    |(F n : ℝ) - (7 / 64 : ℝ) * (n : ℝ) ^ 6 *
      ∑ g ∈ Finset.range n, (μ g : ℝ) / (g : ℝ) ^ 3| ≤ 2 * (n : ℝ) ^ 5 := by
  have hrange : ∑ g ∈ Finset.range n, (μ g : ℝ) / (g : ℝ) ^ 3 =
      ∑ g ∈ Finset.Ico 1 n, (μ g : ℝ) / (g : ℝ) ^ 3 := by
    have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp
  rw [hrange, q26 n hn, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hrew : ∀ g ∈ Finset.Ico 1 n,
      (μ g : ℝ) * ((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) -
        (7 / 64 : ℝ) * (n : ℝ) ^ 6 * ((μ g : ℝ) / (g : ℝ) ^ 3) =
      (μ g : ℝ) * (((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) -
        (7 / 64 : ℝ) * (n : ℝ) ^ 6 / (g : ℝ) ^ 3) := by
    intro g _; ring
  rw [Finset.sum_congr rfl hrew]
  calc |∑ g ∈ Finset.Ico 1 n, (μ g : ℝ) *
          (((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) - (7 / 64 : ℝ) * (n : ℝ) ^ 6 / (g : ℝ) ^ 3)|
      ≤ ∑ g ∈ Finset.Ico 1 n, |(μ g : ℝ) *
          (((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) - (7 / 64 : ℝ) * (n : ℝ) ^ 6 / (g : ℝ) ^ 3)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ g ∈ Finset.Ico 1 n, (n : ℝ) ^ 5 / (g : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun g hg => ?_
        rw [abs_mul]
        have h1 := q32 g
        have h2 := q30 n g hn (Finset.mem_Ico.mp hg).1
        have h3 : 0 ≤ |((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) -
            (7 / 64 : ℝ) * (n : ℝ) ^ 6 / (g : ℝ) ^ 3| := abs_nonneg _
        calc |(μ g : ℝ)| * |((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) -
                (7 / 64 : ℝ) * (n : ℝ) ^ 6 / (g : ℝ) ^ 3|
            ≤ 1 * |((S1 n g) ^ 3 - (S1 n (2 * g)) ^ 3) -
                (7 / 64 : ℝ) * (n : ℝ) ^ 6 / (g : ℝ) ^ 3| := by gcongr
          _ ≤ (n : ℝ) ^ 5 / (g : ℝ) ^ 2 := by linarith
    _ = (n : ℝ) ^ 5 * ∑ g ∈ Finset.Ico 1 n, (1 : ℝ) / (g : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by ring
    _ ≤ (n : ℝ) ^ 5 * 2 := by
        gcongr
        exact q31 n
    _ = 2 * (n : ℝ) ^ 5 := by ring

private lemma q34 :
    Tendsto (fun n : ℕ => ∑ g ∈ Finset.range n, (μ g : ℝ) / (g : ℝ) ^ 3)
      atTop (𝓝 (1 / (riemannZeta 3).re)) := by
  have h3 : (1 : ℝ) < ((3 : ℂ)).re := by norm_num
  have hmul : riemannZeta 3 * LSeries (fun n => (μ n : ℂ)) 3 = 1 := by
    rw [← LSeries_one_eq_riemannZeta h3]
    exact LSeries_one_mul_Lseries_moebius h3
  have hsum_mu_C : HasSum (LSeries.term (fun n => (μ n : ℂ)) 3)
      (LSeries (fun n => (μ n : ℂ)) 3) :=
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h3).LSeriesHasSum
  have hterm_mu : ∀ n : ℕ,
      LSeries.term (fun n => (μ n : ℂ)) 3 n = (((μ n : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term, hn, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_intCast,
        Complex.ofReal_pow, Complex.ofReal_natCast]
      congr 1
      rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  have hsum_mu_ofReal : HasSum (fun n : ℕ => (((μ n : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ))
      (LSeries (fun n => (μ n : ℂ)) 3) := by
    rwa [show LSeries.term (fun n => (μ n : ℂ)) 3 =
        fun n : ℕ => (((μ n : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ) from funext hterm_mu] at hsum_mu_C
  have hsum_mu_re : HasSum (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 3)
      (LSeries (fun n => (μ n : ℂ)) 3).re := by
    have h := Complex.reCLM.hasSum hsum_mu_ofReal
    change HasSum (fun n : ℕ => ((((μ n : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ)).re) _ at h
    simp only [Complex.ofReal_re] at h
    exact h
  have him_mu : (LSeries (fun n => (μ n : ℂ)) 3).im = 0 := by
    have h := Complex.imCLM.hasSum hsum_mu_ofReal
    change HasSum (fun n : ℕ => ((((μ n : ℝ) / (n : ℝ) ^ 3 : ℝ) : ℂ)).im) _ at h
    simp only [Complex.ofReal_im] at h
    exact h.unique hasSum_zero
  have hsum_zeta_C : HasSum (LSeries.term 1 3) (riemannZeta 3) :=
    LSeriesHasSum_one h3
  have him_zeta : (riemannZeta 3).im = 0 := by
    have hterm_1 : ∀ n : ℕ, (LSeries.term 1 3 n).im = 0 := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · have : LSeries.term 1 3 n = ((1 / (n : ℝ) ^ 3 : ℝ) : ℂ) := by
          simp only [LSeries.term, hn, ↓reduceIte, Pi.one_apply, Complex.ofReal_div,
            Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_natCast]
          congr 1
          rw [show (3 : ℂ) = ((3 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
        rw [this, Complex.ofReal_im]
    have := Complex.imCLM.hasSum hsum_zeta_C
    have hzero : HasSum (fun _ : ℕ => (0 : ℝ)) (riemannZeta 3).im := by
      simpa [hterm_1] using this
    exact hzero.unique hasSum_zero
  have hre_eq : (LSeries (fun n => (μ n : ℂ)) 3).re = 1 / (riemannZeta 3).re := by
    have hre := congr_arg Complex.re hmul
    simp only [Complex.mul_re, him_zeta, him_mu, mul_zero, sub_zero, Complex.one_re] at hre
    have hne : (riemannZeta 3).re ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hre
      norm_num at hre
    field_simp [hne]
    linarith
  rw [hre_eq] at hsum_mu_re
  exact hsum_mu_re.tendsto_sum_nat

end A222267Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a222267.main := by
  open OMA.S_oeis_a222267 A222267Proof in
  let M : ℕ → ℝ := fun n => ∑ g ∈ Finset.range n, (μ g : ℝ) / (g : ℝ) ^ 3
  have hM : Tendsto (fun n => (7 / 16 : ℝ) * M n) atTop
      (𝓝 (7 / (16 * (riemannZeta 3).re))) := by
    have hval : (7 / 16 : ℝ) * (1 / (riemannZeta 3).re) = 7 / (16 * (riemannZeta 3).re) := by ring
    rw [← hval]
    exact q34.const_mul (7 / 16 : ℝ)
  have herr : Tendsto (fun n : ℕ => (11 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ => (7 / 16 : ℝ) * M n - 11 / (n : ℝ)) atTop
      (𝓝 (7 / (16 * (riemannZeta 3).re))) := by
    simpa using hM.sub herr
  have hhi : Tendsto (fun n : ℕ => (7 / 16 : ℝ) * M n + 11 / (n : ℝ)) atTop
      (𝓝 (7 / (16 * (riemannZeta 3).re))) := by
    simpa using hM.add herr
  have hbound : ∀ n : ℕ, 1 ≤ n →
      |(a n : ℝ) / (n : ℝ) ^ 6 - (7 / 16 : ℝ) * M n| ≤ 11 / (n : ℝ) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hab := q22 n
    have ha1 : (4 : ℝ) * (F n : ℝ) ≤ (a n : ℝ) := by exact_mod_cast hab.1
    have ha2 : (a n : ℝ) ≤ (4 : ℝ) * (F n : ℝ) + 3 * (n : ℝ) ^ 5 := by exact_mod_cast hab.2
    have hFa := q33 n hn
    have hdiff : |(a n : ℝ) - (7 / 16 : ℝ) * (n : ℝ) ^ 6 * M n| ≤ 11 * (n : ℝ) ^ 5 := by
      have h1 : |(a n : ℝ) - 4 * (F n : ℝ)| ≤ 3 * (n : ℝ) ^ 5 := by
        rw [abs_le]; constructor <;> linarith [pow_nonneg hn_pos.le 5]
      have h2 : |4 * (F n : ℝ) - (7 / 16 : ℝ) * (n : ℝ) ^ 6 * M n| ≤ 8 * (n : ℝ) ^ 5 := by
        have : 4 * (F n : ℝ) - (7 / 16 : ℝ) * (n : ℝ) ^ 6 * M n =
            4 * ((F n : ℝ) - (7 / 64 : ℝ) * (n : ℝ) ^ 6 * M n) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      calc |(a n : ℝ) - (7 / 16 : ℝ) * (n : ℝ) ^ 6 * M n|
          = |((a n : ℝ) - 4 * (F n : ℝ)) + (4 * (F n : ℝ) - (7 / 16 : ℝ) * (n : ℝ) ^ 6 * M n)| := by
            ring_nf
        _ ≤ |(a n : ℝ) - 4 * (F n : ℝ)| + |4 * (F n : ℝ) - (7 / 16 : ℝ) * (n : ℝ) ^ 6 * M n| :=
            abs_add_le _ _
        _ ≤ 11 * (n : ℝ) ^ 5 := by linarith
    have hdiv : (a n : ℝ) / (n : ℝ) ^ 6 - (7 / 16 : ℝ) * M n =
        ((a n : ℝ) - (7 / 16 : ℝ) * (n : ℝ) ^ 6 * M n) / (n : ℝ) ^ 6 := by
      field_simp [hn_pos.ne']
    rw [hdiv, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 6)]
    calc |(a n : ℝ) - (7 / 16 : ℝ) * (n : ℝ) ^ 6 * M n| / (n : ℝ) ^ 6
        ≤ (11 * (n : ℝ) ^ 5) / (n : ℝ) ^ 6 := by gcongr
      _ = 11 / (n : ℝ) := by field_simp [hn_pos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have := (abs_le.mp (hbound n hn)).1
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have := (abs_le.mp (hbound n hn)).2
    linarith

import OMAReductions.R_mo_291754_R1

open OMA.S_mo_291754

private def w (u : ℕ) : ℕ := if u = 0 then 1 else 2

private def r3 (m : ℕ) : ℕ :=
  ∑ a ∈ Finset.range 9, ∑ b ∈ Finset.range 9, ∑ c ∈ Finset.range 9,
    if a * a + b * b + c * c = m then w a * w b * w c else 0

private def r3B_C (m a b : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | c + 1, acc =>
    let term := if Nat.beq (a * a + b * b + c * c) m then w a * w b * w c else 0
    r3B_C m a b c (acc + term)

private def r3B_B (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | b + 1, acc => r3B_B m a b (r3B_C m a b 9 acc)

private def r3B_A (m : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | a + 1, acc => r3B_A m a (r3B_B m a 9 acc)

private def r3B (m : ℕ) : ℕ := r3B_A m 9 0

private def checkAll : ℕ → Bool
  | 0 => true
  | m + 1 => Nat.blt (r3B m) 100 && checkAll m

private lemma r3_eq_r3B (m : ℕ) : r3 m = r3B m := by
  have hC : ∀ a b c acc, r3B_C m a b c acc =
      acc + ∑ k ∈ Finset.range c, if a * a + b * b + k * k = m then w a * w b * w k else 0 := by
    intro a b c
    induction c with
    | zero => intro acc; simp [r3B_C]
    | succ c ih =>
      intro acc
      unfold r3B_C
      rw [ih, Finset.sum_range_succ]
      simp only [Nat.beq_eq]
      omega
  have hB : ∀ a b acc, r3B_B m a b acc =
      acc + ∑ j ∈ Finset.range b, ∑ k ∈ Finset.range 9,
        if a * a + j * j + k * k = m then w a * w j * w k else 0 := by
    intro a b
    induction b with
    | zero => intro acc; simp [r3B_B]
    | succ b ih =>
      intro acc
      unfold r3B_B
      rw [ih, hC]
      rw [Finset.sum_range_succ (n := b)]
      omega
  have hA : ∀ a acc, r3B_A m a acc =
      acc + ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range 9, ∑ k ∈ Finset.range 9,
        if i * i + j * j + k * k = m then w i * w j * w k else 0 := by
    intro a
    induction a with
    | zero => intro acc; simp [r3B_A]
    | succ a ih =>
      intro acc
      unfold r3B_A
      rw [ih, hB]
      rw [Finset.sum_range_succ (n := a)]
      omega
  unfold r3 r3B
  rw [hA 9 0, zero_add]

private lemma all_r3_lt : checkAll 74 = true := by decide +kernel

private lemma r3_lt_100 : ∀ m < 74, r3 m < 100 := by
  have h : ∀ N, checkAll N = true → ∀ m < N, r3B m < 100 := by
    intro N
    induction N with
    | zero => intro _ m hm; omega
    | succ N ih =>
      intro hN m hm
      unfold checkAll at hN
      rw [Bool.and_eq_true, Nat.blt_eq] at hN
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with rfl | hlt
      · exact hN.1
      · exact ih hN.2 m hlt
  intro m hm
  rw [r3_eq_r3B]
  exact h 74 all_r3_lt m hm

private lemma card_natAbs_eq (u : ℕ) :
    ((Finset.Icc (-9 : ℤ) 9).filter (fun z : ℤ => z.natAbs = u)).card ≤ w u := by
  have hsub : (Finset.Icc (-9 : ℤ) 9).filter (fun z : ℤ => z.natAbs = u) ⊆ {(u : ℤ), -(u : ℤ)} := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases Int.natAbs_eq z with h | h
    · left; rw [h, hz.2]
    · right; rw [h, hz.2]
  refine le_trans (Finset.card_le_card hsub) ?_
  unfold w
  split_ifs with h0
  · subst h0; simp
  · exact Finset.card_le_two

theorem OMA.solution : OMA.R_mo_291754_R1.H2 := by
  intro x hx
  rcases hx with ⟨hx0, hcard⟩
  by_contra hlt
  push_neg at hlt
  have hx2_lt : x ^ 2 < 74 := by
    have hsq : x ^ 2 < (Real.sqrt 74) ^ 2 := by nlinarith
    rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 74)] at hsq
  have hne : (spherePoints x).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Set.ncard_empty] at hcard
    omega
  obtain ⟨p₀, hp₀⟩ := hne
  let m : ℕ := p₀.1.natAbs ^ 2 + p₀.2.1.natAbs ^ 2 + p₀.2.2.natAbs ^ 2
  have hx2_eq : x ^ 2 = (m : ℝ) := by
    have h1 : (p₀.1 : ℝ) ^ 2 + (p₀.2.1 : ℝ) ^ 2 + (p₀.2.2 : ℝ) ^ 2 = x ^ 2 := hp₀
    have h2 : ∀ z : ℤ, (z : ℝ) ^ 2 = ((z.natAbs : ℕ) : ℝ) ^ 2 := fun z => by
      rcases Int.natAbs_eq z with h | h
      · have hr := congrArg (Int.cast (R := ℝ)) h
        rw [hr, Int.cast_natCast]
      · have hr := congrArg (Int.cast (R := ℝ)) h
        rw [hr, Int.cast_neg, Int.cast_natCast, neg_sq]
    rw [← h1, h2 p₀.1, h2 p₀.2.1, h2 p₀.2.2]
    dsimp [m]
    push_cast
    rfl
  have hm_lt : m < 74 := by
    have : (m : ℝ) < 74 := by linarith
    exact_mod_cast this
  let B : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (-9 : ℤ) 9 ×ˢ (Finset.Icc (-9 : ℤ) 9 ×ˢ Finset.Icc (-9 : ℤ) 9)
  let S : Finset (ℤ × ℤ × ℤ) :=
    B.filter (fun p => p.1.natAbs * p.1.natAbs + p.2.1.natAbs * p.2.1.natAbs + p.2.2.natAbs * p.2.2.natAbs = m)
  have hsub : spherePoints x ⊆ (S : Set (ℤ × ℤ × ℤ)) := by
    intro p hp
    have h1 : (p.1 : ℝ) ^ 2 + (p.2.1 : ℝ) ^ 2 + (p.2.2 : ℝ) ^ 2 = (m : ℝ) := by
      rw [← hx2_eq]; exact hp
    have h2 : ∀ z : ℤ, (z : ℝ) ^ 2 = ((z.natAbs : ℕ) : ℝ) ^ 2 := fun z => by
      rcases Int.natAbs_eq z with h | h
      · have hr := congrArg (Int.cast (R := ℝ)) h
        rw [hr, Int.cast_natCast]
      · have hr := congrArg (Int.cast (R := ℝ)) h
        rw [hr, Int.cast_neg, Int.cast_natCast, neg_sq]
    rw [h2 p.1, h2 p.2.1, h2 p.2.2] at h1
    have hnat : p.1.natAbs ^ 2 + p.2.1.natAbs ^ 2 + p.2.2.natAbs ^ 2 = m := by exact_mod_cast h1
    have hnat' : p.1.natAbs * p.1.natAbs + p.2.1.natAbs * p.2.1.natAbs + p.2.2.natAbs * p.2.2.natAbs = m := by
      simpa [sq] using hnat
    have ha : p.1.natAbs ≤ 8 := by nlinarith
    have hb : p.2.1.natAbs ≤ 8 := by nlinarith
    have hc : p.2.2.natAbs ≤ 8 := by nlinarith
    simp only [Finset.mem_coe, S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hnat'⟩
  have hS_le : S.card ≤ r3 m := by
    let fiber (a b c : ℕ) : Finset (ℤ × ℤ × ℤ) :=
      ((Finset.Icc (-9 : ℤ) 9).filter (fun z : ℤ => z.natAbs = a)) ×ˢ
        (((Finset.Icc (-9 : ℤ) 9).filter (fun z : ℤ => z.natAbs = b)) ×ˢ
          ((Finset.Icc (-9 : ℤ) 9).filter (fun z : ℤ => z.natAbs = c)))
    have hScov : S ⊆ (Finset.range 9 ×ˢ (Finset.range 9 ×ˢ Finset.range 9)).biUnion
        (fun t => if t.1 * t.1 + t.2.1 * t.2.1 + t.2.2 * t.2.2 = m then fiber t.1 t.2.1 t.2.2 else ∅) := by
      intro p hp
      simp only [S, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨h1, h2, h3⟩, hsum⟩
      rw [Finset.mem_biUnion]
      have ha : p.1.natAbs < 9 := by nlinarith
      have hb : p.2.1.natAbs < 9 := by nlinarith
      have hc : p.2.2.natAbs < 9 := by nlinarith
      refine ⟨(p.1.natAbs, p.2.1.natAbs, p.2.2.natAbs), ?_, ?_⟩
      · simp [ha, hb, hc]
      · rw [if_pos hsum]
        simp [fiber, h1, h2, h3]
    calc S.card
        ≤ ((Finset.range 9 ×ˢ (Finset.range 9 ×ˢ Finset.range 9)).biUnion
            (fun t => if t.1 * t.1 + t.2.1 * t.2.1 + t.2.2 * t.2.2 = m then fiber t.1 t.2.1 t.2.2 else ∅)).card :=
          Finset.card_le_card hScov
      _ ≤ ∑ t ∈ Finset.range 9 ×ˢ (Finset.range 9 ×ˢ Finset.range 9),
            (if t.1 * t.1 + t.2.1 * t.2.1 + t.2.2 * t.2.2 = m then fiber t.1 t.2.1 t.2.2 else ∅).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ t ∈ Finset.range 9 ×ˢ (Finset.range 9 ×ˢ Finset.range 9),
            if t.1 * t.1 + t.2.1 * t.2.1 + t.2.2 * t.2.2 = m then w t.1 * w t.2.1 * w t.2.2 else 0 := by
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs
          · simp only [fiber, Finset.card_product]
            have h1 := card_natAbs_eq t.1
            have h2 := card_natAbs_eq t.2.1
            have h3 := card_natAbs_eq t.2.2
            have hm1 := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
            simpa [mul_assoc] using hm1
          · simp
      _ = r3 m := by
          unfold r3
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_product]
  have hncard_le : (spherePoints x).ncard ≤ S.card := by
    calc (spherePoints x).ncard
        ≤ (S : Set (ℤ × ℤ × ℤ)).ncard := Set.ncard_le_ncard hsub S.finite_toSet
      _ = S.card := Set.ncard_coe_finset S
  have hr3 := r3_lt_100 m hm_lt
  omega

import FormalConjectures.ErdosProblems.«210»

/-! # The sharp ordinary-line guarantee at seven points

Upper bound: an integer model of a triangle, an interior-type point and its three diagonal points; a kernel
`decide` finds, for every pair outside three exceptional ones, a third point on its line.
Lower bound: modulo 3, the ordered pairs `42 = ∑ w (w - 1)` over connecting lines give `3 ∣ t₂` unless some line
has five points. In that case, from one outside point `p`, the five lines to that line are distinct and are
ordinary or equal `pq`, so `5 ≤ t₂ + 1`.

Reused from the incumbent proof by @steveDOTdigital: the seven-point configuration type (complete quadrilateral
with its diagonal points), its three exceptional lines and the decidable table of third points with parameter
`t / 6`; the cover of the ordinary lines by three lines; the count of ordered pairs by connecting lines, the fiber
identification with `offDiag`, divisibility by 3 and Sylvester-Gallai positivity; the split on a five-point line,
and the injective pencil of lines from one outside point with at most one line lost to the other outside point.
New here: integer coordinates without division, a merged sum with an indicator of ordinary lines, the five-point
case handled inside that sum by one injection, and removal of the helper lemmas. -/
open EuclideanGeometry Finset Erdos210

abbrev D : Finset (ℤ × ℤ) := {0, (1,0), (0,1), (-2,0), (0,-2), (2,2), (-1,-1)}
abbrev P : Finset ((ℤ × ℤ) × ℤ × ℤ) := {((1,0),0,1), ((1,0),-1,-1), ((0,1),-1,-1)}
noncomputable abbrev g (p : ℤ × ℤ) : ℝ² := !₂[(p.1 : ℝ), (p.2 : ℝ)]

theorem OMA.solution : type_of% @Erdos210.erdos_210.variants.seven := by
  classical
  refine le_antisymm ?_ ((le_f_iff (by simp)).2 fun s hs hc => ?_)
  · have I : g.Injective := fun i j h => by simpa [g, Prod.ext_iff] using h
    refine (f_le (s := D.image g) (card_image_of_injective _ I) fun h => triangle_not_collinear
      (h.subset (by simp [Set.insert_subset_iff]))).trans ((card_le_card
        (t := P.image fun p => line[ℝ, g p.1, g p.2]) fun l hl => ?_).trans card_image_le)
    obtain ⟨⟨_, ha, _, hb, n, rfl⟩, c⟩ := mem_ordinaryLines.1 hl
    rcases mem_image.1 ha, mem_image.1 hb with ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩
    rcases (by decide +kernel : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → (i,j) ∈ P ∨ (j,i) ∈ P ∨
        ∃ k ∈ D, i ≠ k ∧ j ≠ k ∧ ∃ t ∈ Icc (-12) 18,
          t*(j.1-i.1) = 6*(k.1-i.1) ∧ t*(j.2-i.2) = 6*(k.2-i.2))
      i hi j hj fun e => n (e ▸ rfl) with h | h | ⟨k, hk, u, v, t, -, a, b⟩
    · exact mem_image.2 ⟨_, h, rfl⟩
    · exact mem_image.2 ⟨_, h, AffineSubspace.affineSpan_pair_comm⟩
    · rify at a b
      cases c.not_gt (two_lt_card.2 ⟨_, mem_filter.2 ⟨ha, left_mem_affineSpan_pair ..⟩, _,
        mem_filter.2 ⟨hb, right_mem_affineSpan_pair ..⟩, g k,
        mem_filter.2 ⟨mem_image_of_mem _ hk, mem_affineSpan_pair_iff_exists_lineMap_eq.2
          ⟨t/6, by ext x; fin_cases x <;> simp [AffineMap.lineMap_apply] <;> linarith⟩⟩,
        n, I.ne u, I.ne v⟩)
  · by_contra h
    have pos := (ordinaryLines_nonempty hc).card_pos
    let l (p : ℝ² × ℝ²) := line[ℝ, p.1, p.2]
    have o : ordinaryLines s = {L ∈ s.offDiag.image l | #{z ∈ s | z ∈ L} = 2} := by
      ext
      simp [ordinaryLines, l, and_assoc]
    have d : 3 ∣ ∑ L ∈ s.offDiag.image l, (#{p ∈ s.offDiag | l p = L} +
        if #{z ∈ s | z ∈ L} = 2 then 1 else 0) := dvd_sum fun L H => by
      obtain ⟨a, _, r⟩ := mem_image.1 H
      have e : {p ∈ s.offDiag | l p = L} = offDiag {z ∈ s | z ∈ L} := by
        ext
        simp only [mem_filter, mem_offDiag]
        exact ⟨fun ⟨⟨a, b, c⟩, e⟩ => ⟨⟨a, e ▸ left_mem_affineSpan_pair ..⟩,
          ⟨b, e ▸ right_mem_affineSpan_pair ..⟩, c⟩, fun ⟨⟨a, e⟩, ⟨b, f⟩, c⟩ => ⟨⟨a, b, c⟩, by
            subst r
            exact affineSpan_pair_eq_of_mem_of_mem_of_ne e f c⟩⟩
      rw [e, offDiag_card]
      refine (by decide : ∀ k < 8, k ≠ 5 → 3 ∣ k*k-k + if k = 2 then 1 else 0) _
        ((card_filter_le ..).trans_lt (by lia)) fun F => ?_
      have B := (card_filter_add_card_filter_not (s := s) (· ∈ L)).trans hs
      rw [F] at B
      obtain ⟨p, q, n, B⟩ := card_eq_two.1 (Nat.add_left_cancel (n := 5) B)
      simp [Finset.ext_iff] at B
      obtain ⟨ps, pL⟩ := (B p).2 (.inl rfl)
      have K {a z} (ha : a ∈ L) (hz : z ∈ L) (h : z ∈ line[ℝ, p, a]) : z = a :=
        of_not_not fun n => pL (affineSpan_pair_le_of_mem_of_mem hz ha
          (affineSpan_pair_eq_of_left_mem_of_ne h n ▸ left_mem_affineSpan_pair ..))
      have := (card_le_card_of_injOn (s := {z ∈ s | z ∈ L})
        (t := insert (line[ℝ, p, q]) (ordinaryLines s)) (fun a => line[ℝ, p, a])
        (fun a ha => by
          obtain ⟨as, aL⟩ := mem_filter.1 ha
          by_cases Q : q ∈ line[ℝ, p, a]
          · exact mem_insert.2 (.inl (affineSpan_pair_eq_of_right_mem_of_ne Q n.symm).symm)
          have m : p ≠ a := fun e => pL (e ▸ aL)
          refine mem_insert_of_mem (mem_ordinaryLines.2 ⟨⟨p, ps, a, as, m, rfl⟩,
            card_eq_two.2 ⟨p, a, m, ?_⟩⟩)
          ext z
          simp
          exact ⟨fun ⟨x, y⟩ => if f : z ∈ L then .inr (K aL f y) else
            ((B z).1 ⟨x, f⟩).elim .inl fun r => (Q (r ▸ y)).elim, by rintro (rfl | rfl) <;>
              simp [*, left_mem_affineSpan_pair, right_mem_affineSpan_pair]⟩)
        fun a ha b hb e => K (mem_filter.1 hb).2 (mem_filter.1 ha).2
          (e.le (right_mem_affineSpan_pair ..))).trans (card_insert_le ..)
      lia
    rw [sum_add_distrib, ← card_eq_sum_card_image, offDiag_card, hs, ← card_filter, ← o] at d
    lia

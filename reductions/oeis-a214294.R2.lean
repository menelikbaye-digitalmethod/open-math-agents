import OMAStatements.S_oeis_a214294

-- uses note #588695
-- uses note #517984
-- uses note #612301
namespace VPentominoCorner
open OMA.S_oeis_a214294

/- A finite exhaustive certificate at one 9 × 9 corner. Pieces that meet
the corner retain their complete footprints, including the two-cell overhang. -/
set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
private theorem two_holes (n : ℕ) (F : Finset (Finset (ℕ × ℕ))) (pack : IsPacking n F) :
    ∃ p q : Fin 81, p≠q ∧ (∀ u ∈ F, (p.val/9,p.val%9) ∉ u) ∧ (∀ u ∈ F, (q.val/9,q.val%9) ∉ u) := by
  let coord (p : ℕ) : ℕ × ℕ := (p/9,p%9)

  let piece (i : ℕ) : Finset (ℕ × ℕ) :=
    if i < 324 then vCells (i/4/9) (i/4%9) (i%4/2) (i%2)
    else {coord (i-324)}

  let options (p : ℕ) : List ℕ :=
    (List.range 405).filter fun i =>
      (if i < 324 then (i/4/9 ≤ p/9 && p/9 < i/4/9+3 && i/4%9 ≤ p%9 && p%9 < i/4%9+3)
       else i-324 == p) && decide (coord p ∈ piece i)

  let clash (i j : ℕ) : Bool :=
    decide (i ≠ j ∧ ((324 ≤ i ∧ 324 ≤ j) ∨
      (¬ Disjoint (piece i) (piece j) ∧ (i < 324 → j < 324 → piece i ≠ piece j))))

  let OneHoleCover (sel : ℕ → Prop) : Prop :=
    (∀ p < 81, ∃ i ∈ options p, sel i) ∧ (∀ i j, sel i → sel j → clash i j = false)

  have nine_by_nine_needs_two (sel : ℕ → Prop) : ¬ OneHoleCover sel := by
    intro ok
    let Good (path : List ℕ) := ∀ j ∈ path, sel j
    have branch (p : ℕ) (hp : p < 81) (path choices : List ℕ)
        (eqn : ((options p).filter fun i => !(path.any (clash i))) = choices)
        (dead : ∀ i ∈ choices, ¬ Good (i :: path)) : ¬ Good path := by
      intro admissible
      obtain ⟨i,hi,hsi⟩ := ok.1 p hp
      have hpath : path.any (clash i) = false := by
        apply Bool.eq_false_iff.mpr
        intro bad
        obtain ⟨j,hj,hbad⟩ := List.any_eq_true.mp bad
        simp [ok.2 i j hsi (admissible j hj)] at hbad
      have member : i ∈ choices := by
        rw [← eqn]
        simp [hi,hpath]
      apply dead i member
      simpa [Good,hsi] using admissible
    -- Leaves check that their selected cell has no compatible cover.
    -- Each internal node lists every possible cover and invokes its descendants.
    have stop217 : ¬ Good [9,6,324] := by
      apply branch 11 (by decide) _ [] (by decide +kernel)
      simp
    have stop216 : ¬ Good [6,324] := by
      apply branch 2 (by decide) _ [9] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop217
    have stop215 : ¬ Good [21,18,5,324] := by
      apply branch 14 (by decide) _ [] (by decide +kernel)
      simp
    have stop214 : ¬ Good [18,5,324] := by
      apply branch 5 (by decide) _ [21] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop215
    have stop213 : ¬ Good [54,17,5,324] := by
      apply branch 14 (by decide) _ [] (by decide +kernel)
      simp
    have stop212 : ¬ Good [36,47,17,5,324] := by
      apply branch 20 (by decide) _ [] (by decide +kernel)
      simp
    have stop211 : ¬ Good [47,17,5,324] := by
      apply branch 9 (by decide) _ [36] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop212
    have stop210 : ¬ Good [17,5,324] := by
      apply branch 13 (by decide) _ [47,54] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop211
      · exact stop213
    have stop209 : ¬ Good [38,16,5,324] := by
      apply branch 10 (by decide) _ [] (by decide +kernel)
      simp
    have stop208 : ¬ Good [74,37,16,5,324] := by
      apply branch 19 (by decide) _ [] (by decide +kernel)
      simp
    have stop207 : ¬ Good [37,16,5,324] := by
      apply branch 18 (by decide) _ [74] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop208
    have stop206 : ¬ Good [78,36,16,5,324] := by
      apply branch 20 (by decide) _ [] (by decide +kernel)
      simp
    have stop205 : ¬ Good [36,16,5,324] := by
      apply branch 19 (by decide) _ [78] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop206
    have stop204 : ¬ Good [16,5,324] := by
      apply branch 9 (by decide) _ [36,37,38] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop205
      · exact stop207
      · exact stop209
    have stop203 : ¬ Good [5,324] := by
      apply branch 4 (by decide) _ [16,17,18] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop204
      · exact stop210
      · exact stop214
    have stop202 : ¬ Good [45,38,4,324] := by
      apply branch 20 (by decide) _ [] (by decide +kernel)
      simp
    have stop201 : ¬ Good [38,4,324] := by
      apply branch 11 (by decide) _ [45] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop202
    have stop200 : ¬ Good [4,324] := by
      apply branch 9 (by decide) _ [38] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop201
    have stop199 : ¬ Good [324] := by
      apply branch 1 (by decide) _ [4,5,6] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop200
      · exact stop203
      · exact stop216
    have stop198 : ¬ Good [25,22,41,9,325,2] := by
      apply branch 15 (by decide) _ [] (by decide +kernel)
      simp
    have stop197 : ¬ Good [22,41,9,325,2] := by
      apply branch 6 (by decide) _ [25] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop198
    have stop196 : ¬ Good [58,21,41,9,325,2] := by
      apply branch 15 (by decide) _ [] (by decide +kernel)
      simp
    have stop195 : ¬ Good [21,41,9,325,2] := by
      apply branch 14 (by decide) _ [58] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop196
    have stop194 : ¬ Good [110,20,41,9,325,2] := by
      apply branch 28 (by decide) _ [] (by decide +kernel)
      simp
    have stop193 : ¬ Good [146,109,20,41,9,325,2] := by
      apply branch 37 (by decide) _ [] (by decide +kernel)
      simp
    have stop192 : ¬ Good [109,20,41,9,325,2] := by
      apply branch 36 (by decide) _ [146] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop193
    have stop191 : ¬ Good [153,150,108,20,41,9,325,2] := by
      apply branch 47 (by decide) _ [] (by decide +kernel)
      simp
    have stop190 : ¬ Good [150,108,20,41,9,325,2] := by
      apply branch 38 (by decide) _ [153] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop191
    have stop189 : ¬ Good [186,149,108,20,41,9,325,2] := by
      apply branch 47 (by decide) _ [] (by decide +kernel)
      simp
    have stop188 : ¬ Good [149,108,20,41,9,325,2] := by
      apply branch 46 (by decide) _ [186] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop189
    have stop187 : ¬ Good [189,257,218,148,108,20,41,9,325,2] := by
      apply branch 56 (by decide) _ [] (by decide +kernel)
      simp
    have stop186 : ¬ Good [65,62,225,119,257,218,148,108,20,41,9,325,2] := by
      apply branch 25 (by decide) _ [] (by decide +kernel)
      simp
    have stop185 : ¬ Good [62,225,119,257,218,148,108,20,41,9,325,2] := by
      apply branch 16 (by decide) _ [65] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop186
    have stop184 : ¬ Good [98,33,61,225,119,257,218,148,108,20,41,9,325,2] := by
      apply branch 25 (by decide) _ [] (by decide +kernel)
      simp
    have stop183 : ¬ Good [33,61,225,119,257,218,148,108,20,41,9,325,2] := by
      apply branch 24 (by decide) _ [98] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop184
    have stop182 : ¬ Good [61,225,119,257,218,148,108,20,41,9,325,2] := by
      apply branch 8 (by decide) _ [33] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop183
    have stop181 : ¬ Good [101,169,130,33,60,225,119,257,218,148,108,20,41,9,325,2] := by
      apply branch 34 (by decide) _ [] (by decide +kernel)
      simp
    have stop180 : ¬ Good [169,130,33,60,225,119,257,218,148,108,20,41,9,325,2] := by
      apply branch 25 (by decide) _ [101] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop181
    have stop179 : ¬ Good [99,130,33,60,225,119,257,218,148,108,20,41,9,325,2] := by
      apply branch 25 (by decide) _ [] (by decide +kernel)
      simp
    have stop178 : ¬ Good [130,33,60,225,119,257,218,148,108,20,41,9,325,2] := by
      apply branch 42 (by decide) _ [99,169] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop179
      · exact stop180
    have stop177 : ¬ Good [33,60,225,119,257,218,148,108,20,41,9,325,2] := by
      apply branch 32 (by decide) _ [130] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop178
    have stop176 : ¬ Good [60,225,119,257,218,148,108,20,41,9,325,2] := by
      apply branch 8 (by decide) _ [33] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop177
    have stop175 : ¬ Good [225,119,257,218,148,108,20,41,9,325,2] := by
      apply branch 15 (by decide) _ [60,61,62] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop176
      · exact stop182
      · exact stop185
    have stop174 : ¬ Good [119,257,218,148,108,20,41,9,325,2] := by
      apply branch 56 (by decide) _ [225] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop175
    have stop173 : ¬ Good [257,218,148,108,20,41,9,325,2] := by
      apply branch 47 (by decide) _ [119,189] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop174
      · exact stop187
    have stop172 : ¬ Good [187,218,148,108,20,41,9,325,2] := by
      apply branch 47 (by decide) _ [] (by decide +kernel)
      simp
    have stop171 : ¬ Good [218,148,108,20,41,9,325,2] := by
      apply branch 64 (by decide) _ [187,257] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop172
      · exact stop173
    have stop170 : ¬ Good [148,108,20,41,9,325,2] := by
      apply branch 54 (by decide) _ [218] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop171
    have stop169 : ¬ Good [108,20,41,9,325,2] := by
      apply branch 37 (by decide) _ [148,149,150] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop170
      · exact stop188
      · exact stop190
    have stop168 : ¬ Good [20,41,9,325,2] := by
      apply branch 27 (by decide) _ [108,109,110] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop169
      · exact stop192
      · exact stop194
    have stop167 : ¬ Good [41,9,325,2] := by
      apply branch 5 (by decide) _ [20,21,22] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop168
      · exact stop195
      · exact stop197
    have stop166 : ¬ Good [9,325,2] := by
      apply branch 10 (by decide) _ [41] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop167
    have stop165 : ¬ Good [325,2] := by
      apply branch 2 (by decide) _ [9] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop166
    have stop164 : ¬ Good [334,5,2] := by
      apply branch 11 (by decide) _ [] (by decide +kernel)
      simp
    have stop163 : ¬ Good [5,2] := by
      apply branch 10 (by decide) _ [334] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop164
    have stop162 : ¬ Good [2] := by
      apply branch 1 (by decide) _ [5,325] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop163
      · exact stop165
    have stop161 : ¬ Good [17,14,74,42,333,1] := by
      apply branch 13 (by decide) _ [] (by decide +kernel)
      simp
    have stop160 : ¬ Good [14,74,42,333,1] := by
      apply branch 4 (by decide) _ [17] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop161
    have stop159 : ¬ Good [13,74,42,333,1] := by
      apply branch 12 (by decide) _ [] (by decide +kernel)
      simp
    have stop158 : ¬ Good [57,54,12,74,42,333,1] := by
      apply branch 23 (by decide) _ [] (by decide +kernel)
      simp
    have stop157 : ¬ Good [54,12,74,42,333,1] := by
      apply branch 14 (by decide) _ [57] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop158
    have stop156 : ¬ Good [90,66,25,53,12,74,42,333,1] := by
      apply branch 23 (by decide) _ [] (by decide +kernel)
      simp
    have stop155 : ¬ Good [66,25,53,12,74,42,333,1] := by
      apply branch 22 (by decide) _ [90] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop156
    have stop154 : ¬ Good [25,53,12,74,42,333,1] := by
      apply branch 16 (by decide) _ [66] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop155
    have stop153 : ¬ Good [53,12,74,42,333,1] := by
      apply branch 6 (by decide) _ [25] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop154
    have stop152 : ¬ Good [94,66,25,52,12,74,42,333,1] := by
      apply branch 24 (by decide) _ [] (by decide +kernel)
      simp
    have stop151 : ¬ Good [185,182,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 55 (by decide) _ [] (by decide +kernel)
      simp
    have stop150 : ¬ Good [182,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 46 (by decide) _ [185] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop151
    have stop149 : ¬ Good [218,181,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 55 (by decide) _ [] (by decide +kernel)
      simp
    have stop148 : ¬ Good [181,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 54 (by decide) _ [218] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop149
    have stop147 : ¬ Good [225,222,180,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 65 (by decide) _ [] (by decide +kernel)
      simp
    have stop146 : ¬ Good [222,180,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 56 (by decide) _ [225] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop147
    have stop145 : ¬ Good [258,234,193,221,180,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 65 (by decide) _ [] (by decide +kernel)
      simp
    have stop144 : ¬ Good [234,193,221,180,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 64 (by decide) _ [258] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop145
    have stop143 : ¬ Good [193,221,180,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 58 (by decide) _ [234] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop144
    have stop142 : ¬ Good [221,180,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 48 (by decide) _ [193] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop143
    have stop141 : ¬ Good [262,234,290,193,220,180,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 66 (by decide) _ [] (by decide +kernel)
      simp
    have stop140 : ¬ Good [234,290,193,220,180,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 65 (by decide) _ [262] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop141
    have stop139 : ¬ Good [227,290,193,220,180,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 65 (by decide) _ [] (by decide +kernel)
      simp
    have stop138 : ¬ Good [290,193,220,180,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 58 (by decide) _ [227,234] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop139
      · exact stop140
    have stop137 : ¬ Good [193,220,180,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 72 (by decide) _ [290] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop138
    have stop136 : ¬ Good [220,180,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 48 (by decide) _ [193] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop137
    have stop135 : ¬ Good [180,98,87,66,25,52,12,74,42,333,1] := by
      apply branch 55 (by decide) _ [220,221,222] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop136
      · exact stop142
      · exact stop146
    have stop134 : ¬ Good [98,87,66,25,52,12,74,42,333,1] := by
      apply branch 45 (by decide) _ [180,181,182] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop135
      · exact stop148
      · exact stop150
    have stop133 : ¬ Good [87,66,25,52,12,74,42,333,1] := by
      apply branch 24 (by decide) _ [98] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop134
    have stop132 : ¬ Good [66,25,52,12,74,42,333,1] := by
      apply branch 23 (by decide) _ [87,94] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop133
      · exact stop152
    have stop131 : ¬ Good [59,25,52,12,74,42,333,1] := by
      apply branch 23 (by decide) _ [] (by decide +kernel)
      simp
    have stop130 : ¬ Good [25,52,12,74,42,333,1] := by
      apply branch 16 (by decide) _ [59,66] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop131
      · exact stop132
    have stop129 : ¬ Good [52,12,74,42,333,1] := by
      apply branch 6 (by decide) _ [25] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop130
    have stop128 : ¬ Good [12,74,42,333,1] := by
      apply branch 13 (by decide) _ [52,53,54] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop129
      · exact stop153
      · exact stop157
    have stop127 : ¬ Good [74,42,333,1] := by
      apply branch 3 (by decide) _ [12,13,14] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop128
      · exact stop159
      · exact stop160
    have stop126 : ¬ Good [42,333,1] := by
      apply branch 18 (by decide) _ [74] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop127
    have stop125 : ¬ Good [333,1] := by
      apply branch 10 (by decide) _ [42] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop126
    have stop124 : ¬ Good [334,38,1] := by
      apply branch 19 (by decide) _ [] (by decide +kernel)
      simp
    have stop123 : ¬ Good [38,1] := by
      apply branch 10 (by decide) _ [334] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop124
    have stop122 : ¬ Good [1] := by
      apply branch 9 (by decide) _ [38,333] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop123
      · exact stop125
    have stop121 : ¬ Good [17,14,334,0] := by
      apply branch 13 (by decide) _ [] (by decide +kernel)
      simp
    have stop120 : ¬ Good [14,334,0] := by
      apply branch 4 (by decide) _ [17] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop121
    have stop119 : ¬ Good [29,26,13,334,0] := by
      apply branch 16 (by decide) _ [] (by decide +kernel)
      simp
    have stop118 : ¬ Good [26,13,334,0] := by
      apply branch 7 (by decide) _ [29] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop119
    have stop117 : ¬ Good [62,25,13,334,0] := by
      apply branch 16 (by decide) _ [] (by decide +kernel)
      simp
    have stop116 : ¬ Good [44,55,25,13,334,0] := by
      apply branch 22 (by decide) _ [] (by decide +kernel)
      simp
    have stop115 : ¬ Good [55,25,13,334,0] := by
      apply branch 13 (by decide) _ [44] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop116
    have stop114 : ¬ Good [25,13,334,0] := by
      apply branch 15 (by decide) _ [55,62] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop115
      · exact stop117
    have stop113 : ¬ Good [81,110,78,24,13,334,0] := by
      apply branch 11 (by decide) _ [] (by decide +kernel)
      simp
    have stop112 : ¬ Good [50,110,78,24,13,334,0] := by
      apply branch 11 (by decide) _ [] (by decide +kernel)
      simp
    have stop111 : ¬ Good [110,78,24,13,334,0] := by
      apply branch 21 (by decide) _ [50,81] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop112
      · exact stop113
    have stop110 : ¬ Good [78,24,13,334,0] := by
      apply branch 27 (by decide) _ [110] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop111
    have stop109 : ¬ Good [110,45,77,24,13,334,0] := by
      apply branch 28 (by decide) _ [] (by decide +kernel)
      simp
    have stop108 : ¬ Good [146,109,45,77,24,13,334,0] := by
      apply branch 37 (by decide) _ [] (by decide +kernel)
      simp
    have stop107 : ¬ Good [109,45,77,24,13,334,0] := by
      apply branch 36 (by decide) _ [146] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop108
    have stop106 : ¬ Good [150,108,45,77,24,13,334,0] := by
      apply branch 38 (by decide) _ [] (by decide +kernel)
      simp
    have stop105 : ¬ Good [108,45,77,24,13,334,0] := by
      apply branch 37 (by decide) _ [150] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop106
    have stop104 : ¬ Good [45,77,24,13,334,0] := by
      apply branch 27 (by decide) _ [108,109,110] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop105
      · exact stop107
      · exact stop109
    have stop103 : ¬ Good [77,24,13,334,0] := by
      apply branch 11 (by decide) _ [45] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop104
    have stop102 : ¬ Good [110,45,76,24,13,334,0] := by
      apply branch 29 (by decide) _ [] (by decide +kernel)
      simp
    have stop101 : ¬ Good [45,76,24,13,334,0] := by
      apply branch 27 (by decide) _ [110] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop102
    have stop100 : ¬ Good [76,24,13,334,0] := by
      apply branch 11 (by decide) _ [45] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop101
    have stop99 : ¬ Good [24,13,334,0] := by
      apply branch 19 (by decide) _ [76,77,78] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop100
      · exact stop103
      · exact stop110
    have stop98 : ¬ Good [13,334,0] := by
      apply branch 6 (by decide) _ [24,25,26] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop99
      · exact stop114
      · exact stop118
    have stop97 : ¬ Good [53,46,78,12,334,0] := by
      apply branch 22 (by decide) _ [] (by decide +kernel)
      simp
    have stop96 : ¬ Good [46,78,12,334,0] := by
      apply branch 13 (by decide) _ [53] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop97
    have stop95 : ¬ Good [78,12,334,0] := by
      apply branch 11 (by decide) _ [46] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop96
    have stop94 : ¬ Good [12,334,0] := by
      apply branch 19 (by decide) _ [78] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop95
    have stop93 : ¬ Good [7,334,0] := by
      apply branch 11 (by decide) _ [] (by decide +kernel)
      simp
    have stop92 : ¬ Good [334,0] := by
      apply branch 3 (by decide) _ [7,12,13,14] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact stop93
      · exact stop94
      · exact stop98
      · exact stop120
    have stop91 : ¬ Good [13,81,149,110,335,42,0] := by
      apply branch 12 (by decide) _ [] (by decide +kernel)
      simp
    have stop90 : ¬ Good [81,149,110,335,42,0] := by
      apply branch 3 (by decide) _ [13] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop91
    have stop89 : ¬ Good [11,149,110,335,42,0] := by
      apply branch 3 (by decide) _ [] (by decide +kernel)
      simp
    have stop88 : ¬ Good [149,110,335,42,0] := by
      apply branch 20 (by decide) _ [11,81] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop89
      · exact stop90
    have stop87 : ¬ Good [110,335,42,0] := by
      apply branch 37 (by decide) _ [149] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop88
    have stop86 : ¬ Good [335,42,0] := by
      apply branch 27 (by decide) _ [110] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop87
    have stop85 : ¬ Good [344,45,42,0] := by
      apply branch 21 (by decide) _ [] (by decide +kernel)
      simp
    have stop84 : ¬ Good [45,42,0] := by
      apply branch 20 (by decide) _ [344] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop85
    have stop83 : ¬ Good [42,0] := by
      apply branch 11 (by decide) _ [45,335] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop84
      · exact stop86
    have stop82 : ¬ Good [78,327,41,0] := by
      apply branch 20 (by decide) _ [] (by decide +kernel)
      simp
    have stop81 : ¬ Good [327,41,0] := by
      apply branch 19 (by decide) _ [78] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop82
    have stop80 : ¬ Good [78,337,13,41,0] := by
      apply branch 20 (by decide) _ [] (by decide +kernel)
      simp
    have stop79 : ¬ Good [337,13,41,0] := by
      apply branch 19 (by decide) _ [78] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop80
    have stop78 : ¬ Good [110,82,343,54,13,41,0] := by
      apply branch 28 (by decide) _ [] (by decide +kernel)
      simp
    have stop77 : ¬ Good [82,343,54,13,41,0] := by
      apply branch 27 (by decide) _ [110] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop78
    have stop76 : ¬ Good [75,343,54,13,41,0] := by
      apply branch 27 (by decide) _ [] (by decide +kernel)
      simp
    have stop75 : ¬ Good [343,54,13,41,0] := by
      apply branch 20 (by decide) _ [75,82] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop76
      · exact stop77
    have stop74 : ¬ Good [344,78,54,13,41,0] := by
      apply branch 29 (by decide) _ [] (by decide +kernel)
      simp
    have stop73 : ¬ Good [78,54,13,41,0] := by
      apply branch 20 (by decide) _ [344] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop74
    have stop72 : ¬ Good [54,13,41,0] := by
      apply branch 19 (by decide) _ [78,343] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop73
      · exact stop75
    have stop71 : ¬ Good [13,41,0] := by
      apply branch 13 (by decide) _ [54,337] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop72
      · exact stop79
    have stop70 : ¬ Good [41,0] := by
      apply branch 3 (by decide) _ [13,327] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop71
      · exact stop81
    have stop69 : ¬ Good [81,149,110,327,40,0] := by
      apply branch 29 (by decide) _ [] (by decide +kernel)
      simp
    have stop68 : ¬ Good [25,22,117,11,149,110,327,40,0] := by
      apply branch 15 (by decide) _ [] (by decide +kernel)
      simp
    have stop67 : ¬ Good [22,117,11,149,110,327,40,0] := by
      apply branch 6 (by decide) _ [25] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop68
    have stop66 : ¬ Good [58,21,117,11,149,110,327,40,0] := by
      apply branch 15 (by decide) _ [] (by decide +kernel)
      simp
    have stop65 : ¬ Good [21,117,11,149,110,327,40,0] := by
      apply branch 14 (by decide) _ [58] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop66
    have stop64 : ¬ Good [65,62,20,117,11,149,110,327,40,0] := by
      apply branch 25 (by decide) _ [] (by decide +kernel)
      simp
    have stop63 : ¬ Good [62,20,117,11,149,110,327,40,0] := by
      apply branch 16 (by decide) _ [65] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop64
    have stop62 : ¬ Good [98,33,61,20,117,11,149,110,327,40,0] := by
      apply branch 25 (by decide) _ [] (by decide +kernel)
      simp
    have stop61 : ¬ Good [33,61,20,117,11,149,110,327,40,0] := by
      apply branch 24 (by decide) _ [98] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop62
    have stop60 : ¬ Good [61,20,117,11,149,110,327,40,0] := by
      apply branch 8 (by decide) _ [33] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop61
    have stop59 : ¬ Good [101,169,130,33,60,20,117,11,149,110,327,40,0] := by
      apply branch 34 (by decide) _ [] (by decide +kernel)
      simp
    have stop58 : ¬ Good [169,130,33,60,20,117,11,149,110,327,40,0] := by
      apply branch 25 (by decide) _ [101] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop59
    have stop57 : ¬ Good [99,130,33,60,20,117,11,149,110,327,40,0] := by
      apply branch 25 (by decide) _ [] (by decide +kernel)
      simp
    have stop56 : ¬ Good [130,33,60,20,117,11,149,110,327,40,0] := by
      apply branch 42 (by decide) _ [99,169] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop57
      · exact stop58
    have stop55 : ¬ Good [33,60,20,117,11,149,110,327,40,0] := by
      apply branch 32 (by decide) _ [130] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop56
    have stop54 : ¬ Good [60,20,117,11,149,110,327,40,0] := by
      apply branch 8 (by decide) _ [33] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop55
    have stop53 : ¬ Good [20,117,11,149,110,327,40,0] := by
      apply branch 15 (by decide) _ [60,61,62] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop54
      · exact stop60
      · exact stop63
    have stop52 : ¬ Good [117,11,149,110,327,40,0] := by
      apply branch 5 (by decide) _ [20,21,22] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop53
      · exact stop65
      · exact stop67
    have stop51 : ¬ Good [11,149,110,327,40,0] := by
      apply branch 29 (by decide) _ [117] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop52
    have stop50 : ¬ Good [149,110,327,40,0] := by
      apply branch 20 (by decide) _ [11,81] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop51
      · exact stop69
    have stop49 : ¬ Good [79,110,327,40,0] := by
      apply branch 20 (by decide) _ [] (by decide +kernel)
      simp
    have stop48 : ¬ Good [110,327,40,0] := by
      apply branch 37 (by decide) _ [79,149] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop49
      · exact stop50
    have stop47 : ¬ Good [327,40,0] := by
      apply branch 27 (by decide) _ [110] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop48
    have stop46 : ¬ Good [82,54,351,13,40,0] := by
      apply branch 21 (by decide) _ [] (by decide +kernel)
      simp
    have stop45 : ¬ Good [29,26,86,75,54,351,13,40,0] := by
      apply branch 16 (by decide) _ [] (by decide +kernel)
      simp
    have stop44 : ¬ Good [26,86,75,54,351,13,40,0] := by
      apply branch 7 (by decide) _ [29] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop45
    have stop43 : ¬ Good [25,86,75,54,351,13,40,0] := by
      apply branch 15 (by decide) _ [] (by decide +kernel)
      simp
    have stop42 : ¬ Good [69,66,24,86,75,54,351,13,40,0] := by
      apply branch 26 (by decide) _ [] (by decide +kernel)
      simp
    have stop41 : ¬ Good [66,24,86,75,54,351,13,40,0] := by
      apply branch 17 (by decide) _ [69] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop42
    have stop40 : ¬ Good [102,65,24,86,75,54,351,13,40,0] := by
      apply branch 26 (by decide) _ [] (by decide +kernel)
      simp
    have stop39 : ¬ Good [65,24,86,75,54,351,13,40,0] := by
      apply branch 25 (by decide) _ [102] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop40
    have stop38 : ¬ Good [185,182,64,24,86,75,54,351,13,40,0] := by
      apply branch 55 (by decide) _ [] (by decide +kernel)
      simp
    have stop37 : ¬ Good [182,64,24,86,75,54,351,13,40,0] := by
      apply branch 46 (by decide) _ [185] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop38
    have stop36 : ¬ Good [218,181,64,24,86,75,54,351,13,40,0] := by
      apply branch 55 (by decide) _ [] (by decide +kernel)
      simp
    have stop35 : ¬ Good [181,64,24,86,75,54,351,13,40,0] := by
      apply branch 54 (by decide) _ [218] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop36
    have stop34 : ¬ Good [225,222,180,64,24,86,75,54,351,13,40,0] := by
      apply branch 65 (by decide) _ [] (by decide +kernel)
      simp
    have stop33 : ¬ Good [222,180,64,24,86,75,54,351,13,40,0] := by
      apply branch 56 (by decide) _ [225] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop34
    have stop32 : ¬ Good [258,234,193,221,180,64,24,86,75,54,351,13,40,0] := by
      apply branch 65 (by decide) _ [] (by decide +kernel)
      simp
    have stop31 : ¬ Good [234,193,221,180,64,24,86,75,54,351,13,40,0] := by
      apply branch 64 (by decide) _ [258] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop32
    have stop30 : ¬ Good [193,221,180,64,24,86,75,54,351,13,40,0] := by
      apply branch 58 (by decide) _ [234] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop31
    have stop29 : ¬ Good [221,180,64,24,86,75,54,351,13,40,0] := by
      apply branch 48 (by decide) _ [193] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop30
    have stop28 : ¬ Good [262,234,290,193,220,180,64,24,86,75,54,351,13,40,0] := by
      apply branch 66 (by decide) _ [] (by decide +kernel)
      simp
    have stop27 : ¬ Good [234,290,193,220,180,64,24,86,75,54,351,13,40,0] := by
      apply branch 65 (by decide) _ [262] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop28
    have stop26 : ¬ Good [227,290,193,220,180,64,24,86,75,54,351,13,40,0] := by
      apply branch 65 (by decide) _ [] (by decide +kernel)
      simp
    have stop25 : ¬ Good [290,193,220,180,64,24,86,75,54,351,13,40,0] := by
      apply branch 58 (by decide) _ [227,234] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop26
      · exact stop27
    have stop24 : ¬ Good [193,220,180,64,24,86,75,54,351,13,40,0] := by
      apply branch 72 (by decide) _ [290] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop25
    have stop23 : ¬ Good [220,180,64,24,86,75,54,351,13,40,0] := by
      apply branch 48 (by decide) _ [193] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop24
    have stop22 : ¬ Good [180,64,24,86,75,54,351,13,40,0] := by
      apply branch 55 (by decide) _ [220,221,222] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop23
      · exact stop29
      · exact stop33
    have stop21 : ¬ Good [64,24,86,75,54,351,13,40,0] := by
      apply branch 45 (by decide) _ [180,181,182] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop22
      · exact stop35
      · exact stop37
    have stop20 : ¬ Good [24,86,75,54,351,13,40,0] := by
      apply branch 16 (by decide) _ [64,65,66] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop21
      · exact stop39
      · exact stop41
    have stop19 : ¬ Good [86,75,54,351,13,40,0] := by
      apply branch 6 (by decide) _ [24,25,26] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop20
      · exact stop43
      · exact stop44
    have stop18 : ¬ Good [75,54,351,13,40,0] := by
      apply branch 21 (by decide) _ [86] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop19
    have stop17 : ¬ Good [54,351,13,40,0] := by
      apply branch 20 (by decide) _ [75,82] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop18
      · exact stop46
    have stop16 : ¬ Good [47,351,13,40,0] := by
      apply branch 20 (by decide) _ [] (by decide +kernel)
      simp
    have stop15 : ¬ Good [351,13,40,0] := by
      apply branch 13 (by decide) _ [47,54] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop16
      · exact stop17
    have stop14 : ¬ Good [81,149,337,110,13,40,0] := by
      apply branch 29 (by decide) _ [] (by decide +kernel)
      simp
    have stop13 : ¬ Good [149,337,110,13,40,0] := by
      apply branch 20 (by decide) _ [81] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop14
    have stop12 : ¬ Good [79,337,110,13,40,0] := by
      apply branch 20 (by decide) _ [] (by decide +kernel)
      simp
    have stop11 : ¬ Good [337,110,13,40,0] := by
      apply branch 37 (by decide) _ [79,149] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop12
      · exact stop13
    have stop10 : ¬ Good [344,54,110,13,40,0] := by
      apply branch 29 (by decide) _ [] (by decide +kernel)
      simp
    have stop9 : ¬ Good [345,82,54,110,13,40,0] := by
      apply branch 30 (by decide) _ [] (by decide +kernel)
      simp
    have stop8 : ¬ Good [82,54,110,13,40,0] := by
      apply branch 21 (by decide) _ [345] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop9
    have stop7 : ¬ Good [54,110,13,40,0] := by
      apply branch 20 (by decide) _ [82,344] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop8
      · exact stop10
    have stop6 : ¬ Good [344,47,110,13,40,0] := by
      apply branch 21 (by decide) _ [] (by decide +kernel)
      simp
    have stop5 : ¬ Good [47,110,13,40,0] := by
      apply branch 20 (by decide) _ [344] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl
      · exact stop6
    have stop4 : ¬ Good [110,13,40,0] := by
      apply branch 13 (by decide) _ [47,54,337] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact stop5
      · exact stop7
      · exact stop11
    have stop3 : ¬ Good [13,40,0] := by
      apply branch 27 (by decide) _ [110,351] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop4
      · exact stop15
    have stop2 : ¬ Good [40,0] := by
      apply branch 3 (by decide) _ [13,327] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl
      · exact stop3
      · exact stop47
    have stop1 : ¬ Good [0] := by
      apply branch 10 (by decide) _ [40,41,42,334] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact stop2
      · exact stop70
      · exact stop83
      · exact stop92
    have stop0 : ¬ Good [] := by
      apply branch 0 (by decide) _ [0,1,2,324] (by decide +kernel)
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact stop1
      · exact stop122
      · exact stop162
      · exact stop199
    exact stop0 (by simp [Good])

  have options_spec (p : Fin 81) (i : Fin 405) :
      i.val ∈ options p ↔ coord p ∈ piece i := by
    simp only [options,List.mem_filter,List.mem_range,i.isLt,true_and,Bool.and_eq_true,
      decide_eq_true_eq,and_iff_right_iff_imp]
    intro h
    by_cases hi : i.val<324
    · simp only [if_pos hi]
      simp only [piece,if_pos hi,vCells,Finset.mem_union,Finset.mem_image,Finset.mem_range,coord,Prod.mk.injEq] at h
      have h₁ := i.isLt; have h₂ := p.isLt
      rcases h with ⟨k,hk,hr,hc⟩ | ⟨k,hk,hr,hc⟩ <;> simp <;> omega
    · simp only [if_neg hi]
      simp only [piece,if_neg hi,Finset.mem_singleton,coord,Prod.mk.injEq] at h
      simp; omega

  have anchor_le {r c u v a b : ℕ} (h : (r,c) ∈ vCells u v a b) :
      u ≤ r ∧ v ≤ c := by
    simp only [vCells,Finset.mem_union,Finset.mem_image,Finset.mem_range,Prod.mk.injEq] at h
    rcases h with ⟨k,_,h,j⟩ | ⟨k,_,h,j⟩ <;> omega

  have enc {u v a b : ℕ} (hu : u<9) (hv : v<9) (ha : a≤1) (hb : b≤1) :
      let i := 4*(9*u+v)+2*a+b
      i < 324 ∧ piece i = vCells u v a b := by
    dsimp only
    have h : 4*(9*u+v)+2*a+b < 324 := by omega
    refine ⟨h,?_⟩
    simp only [piece,if_pos h]
    congr 1 <;> omega

  let Hole (F : Finset (Finset (ℕ × ℕ))) (p : ℕ × ℕ) : Prop := ∀ t ∈ F, p ∉ t
  change ∃ p q : Fin 81, p ≠ q ∧ Hole F (coord p) ∧ Hole F (coord q)
  classical
  by_contra bad
  let sel (i : ℕ) := i < 405 ∧ if i < 324 then piece i ∈ F else Hole F (coord (i-324))
  apply nine_by_nine_needs_two sel
  constructor
  · intro p hp
    let x : Fin 81 := ⟨p,hp⟩
    by_cases hx : Hole F (coord p)
    · let i : Fin 405 := ⟨324+p,by omega⟩
      refine ⟨i.val,(options_spec x i).2 ?_,?_⟩
      · simp [piece,i,x]
      · simp [sel,i,hx]; omega
    · simp only [Hole,not_forall,not_not] at hx
      obtain ⟨t,ht,htp⟩ := hx
      obtain ⟨u,v,a,b,_,_,ha,hb,rfl⟩ := pack.1 t ht
      have h := anchor_le htp
      change u ≤ p/9 ∧ v ≤ p%9 at h
      obtain ⟨hlt,he⟩ := enc (u:=u) (v:=v) (by omega) (by omega) ha hb
      let i : Fin 405 := ⟨4*(9*u+v)+2*a+b, by omega⟩
      refine ⟨i.val,(options_spec x i).2 ?_,?_⟩
      · simpa only [i,x,he] using htp
      · exact ⟨i.isLt,by simpa only [i, if_pos hlt,he] using ht⟩
  · intro i j hsi hsj
    change i<405 ∧ _ at hsi; change j<405 ∧ _ at hsj
    apply Bool.eq_false_iff.mpr
    intro conflict
    obtain ⟨ne,h⟩ := of_decide_eq_true conflict
    rcases h with both | ⟨overlap,distinct⟩
    · obtain ⟨hi,hj⟩ := both
      have hi' : ¬i<324 := by exact Nat.not_lt.mpr hi
      have hj' : ¬j<324 := by exact Nat.not_lt.mpr hj
      have hneq : (⟨i-324,by omega⟩ : Fin 81) ≠ ⟨j-324,by omega⟩ := by
        intro e; apply ne; have hval := Fin.mk.inj e; omega
      exact bad ⟨_,_,hneq,
        by simpa [hi'] using hsi.2, by simpa [hj'] using hsj.2⟩
    · apply overlap
      by_cases hi : i<324 <;> by_cases hj : j<324
      · have hI : piece i ∈ F := by simpa only [if_pos hi] using hsi.2
        have hJ : piece j ∈ F := by simpa only [if_pos hj] using hsj.2
        exact pack.2 hI hJ (distinct hi hj)
      · have hole : Hole F (coord (j-324)) := by simpa [hj] using hsj.2
        have ht : piece i∈F := by simpa [hi] using hsi.2
        simpa [piece, hj] using hole (piece i) ht
      · have hole : Hole F (coord (i-324)) := by simpa [hi] using hsi.2
        have ht : piece j∈F := by simpa [hj] using hsj.2
        simpa [piece, hi] using hole (piece j) ht
      · simp [piece,hi,hj,coord,Prod.ext_iff]
        omega

/-- Reflecting a packing in either or both axes preserves the registered shape. -/
private theorem mirror_pack {n : ℕ} (s t : Bool) {F : Finset (Finset (ℕ × ℕ))}
    (h : IsPacking n F) : IsPacking n (F.image (Finset.image (fun p : ℕ × ℕ => (if s then n-1-p.1 else p.1, if t then n-1-p.2 else p.2)))) := by
  let flip (n : ℕ) (sign : Bool) (x : ℕ) : ℕ := if sign then n-1-x else x

  let mirror (n : ℕ) (s t : Bool) (p : ℕ × ℕ) := (flip n s p.1,flip n t p.2)

  have flip_invol {n x : ℕ} (hx : x < n) (s : Bool) : flip n s (flip n s x) = x := by
    cases s <;> simp [flip]
    all_goals omega

  have flip_lt {n x : ℕ} (hx : x < n) (s : Bool) : flip n s x < n := by
    cases s <;> simp [flip] <;> omega

  have vmem {r c i j a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) :
      (r,c) ∈ vCells i j a b ↔
      i ≤ r ∧ r < i + 3 ∧ j ≤ c ∧ c < j + 3 ∧ (r = i + 2 * a ∨ c = j + 2 * b) := by
    simp only [vCells,Finset.mem_union,Finset.mem_image,Finset.mem_range,Prod.mk.injEq]
    constructor
    · rintro (⟨k,hk,hr,hc⟩|⟨k,hk,hr,hc⟩) <;> omega
    · rintro ⟨_,_,_,_,h|h⟩
      · exact Or.inl ⟨c-j,by omega,by omega,by omega⟩
      · exact Or.inr ⟨r-i,by omega,by omega,by omega⟩

  have in_board {n : ℕ} {u : Finset (ℕ × ℕ)} (hu : u∈placements n)
      {p : ℕ × ℕ} (hp : p∈u) : p.1 < n ∧ p.2 < n := by
    obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := hu
    have h := (vmem ha hb).1 hp
    omega

  let anchor (n : ℕ) (s : Bool) (i : ℕ) := if s then n-3-i else i

  let corner (s : Bool) (a : ℕ) := if s then 1-a else a

  have mirrored_coord {n x i a : ℕ} (s : Bool) (hi : i + 3 ≤ n) (ha : a ≤ 1) (hx : x < n) :
      (anchor n s i ≤ flip n s x ∧ flip n s x < anchor n s i + 3 ↔ i ≤ x ∧ x < i + 3) ∧
      (flip n s x = anchor n s i + 2 * corner s a ↔ x = i + 2 * a) := by
    cases s <;> simp [anchor,corner,flip]
    all_goals omega

  have mirror_tile {n : ℕ} (s t : Bool) {u : Finset (ℕ × ℕ)} (hu : u∈placements n) :
      u.image (mirror n s t) ∈ placements n := by
    obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := hu
    have hai : anchor n s i + 3 ≤ n := by cases s <;> simp [anchor] <;> omega
    have haj : anchor n t j + 3 ≤ n := by cases t <;> simp [anchor] <;> omega
    have hca : corner s a ≤ 1 := by cases s <;> simp [corner]; omega
    have hcb : corner t b ≤ 1 := by cases t <;> simp [corner]; omega
    refine ⟨_,_,_,_,hai,haj,hca,hcb,?_⟩
    ext ⟨r,c⟩
    constructor
    · intro h
      obtain ⟨⟨x,y⟩,hxy,e⟩ := Finset.mem_image.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (vmem ha hb).1 hxy
      have A := mirrored_coord (x:=x) s hi ha (by omega)
      have B := mirrored_coord (x:=y) t hj hb (by omega)
      apply (vmem hca hcb).2
      exact ⟨(A.1.2 ⟨h₁,h₂⟩).1,(A.1.2 ⟨h₁,h₂⟩).2,(B.1.2 ⟨h₃,h₄⟩).1,(B.1.2 ⟨h₃,h₄⟩).2,h₅.imp A.2.2 B.2.2⟩
    · intro h
      obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (vmem hca hcb).1 h
      have hr : r < n := by omega
      have hc : c < n := by omega
      have A := mirrored_coord (x:=flip n s r) s hi ha (flip_lt hr s)
      have B := mirrored_coord (x:=flip n t c) t hj hb (flip_lt hc t)
      rw [flip_invol hr s] at A
      rw [flip_invol hc t] at B
      apply Finset.mem_image.mpr
      refine ⟨(flip n s r,flip n t c),(vmem ha hb).2 ?_,?_⟩
      · exact ⟨(A.1.1 ⟨h₁,h₂⟩).1,(A.1.1 ⟨h₁,h₂⟩).2,(B.1.1 ⟨h₃,h₄⟩).1,(B.1.1 ⟨h₃,h₄⟩).2,h₅.imp A.2.1 B.2.1⟩
      · simp [mirror,flip_invol hr s,flip_invol hc t]
  change IsPacking n (F.image (Finset.image (mirror n s t)))
  classical
  constructor
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    exact mirror_tile s t (h.1 _ hv)
  · intro u hu v hv hne
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hv
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp hq
    have b := in_board (h.1 _ hU) hx
    have c := in_board (h.1 _ hV) hy
    have ec := congrArg (mirror n s t) eq
    have e : y = x := by simpa [mirror,flip_invol b.1 s,flip_invol b.2 t,flip_invol c.1 s,flip_invol c.2 t] using ec
    have d := h.2 hU hV (fun e' => hne (congrArg _ e'))
    exact Finset.disjoint_left.mp d hx (e ▸ hy)

/-- Each placed V accounts for exactly five cells. -/
private theorem area {n : ℕ} {F : Finset (Finset (ℕ × ℕ))} (h : IsPacking n F) :
    (((Finset.range n) ×ˢ (Finset.range n)) \ F.biUnion id).card + 5*F.card = n^2 := by
  let shift (x y : ℕ) : (ℕ × ℕ) ↪ (ℕ × ℕ) :=
    ⟨fun p => (x+p.1,y+p.2),by rintro ⟨r,c⟩ ⟨s,t⟩ h; apply Prod.ext <;> simp_all⟩

  have vcard (u v a b : ℕ) (ha : a ≤ 1) (hb : b ≤ 1) :
      (vCells u v a b).card = 5 := by
    have move : (vCells 0 0 a b).map (shift u v) = vCells u v a b := by
      ext p
      simp only [vCells,Finset.map_union,Finset.mem_union,Finset.mem_map,
        Finset.mem_image,Finset.mem_range,Nat.zero_add]
      constructor
      · rintro (⟨_,⟨k,hk,rfl⟩,rfl⟩|⟨_,⟨k,hk,rfl⟩,rfl⟩)
        · exact Or.inl ⟨k,hk,rfl⟩
        · exact Or.inr ⟨k,hk,rfl⟩
      · rintro (⟨k,hk,rfl⟩|⟨k,hk,rfl⟩)
        · exact Or.inl ⟨_,⟨k,hk,rfl⟩,rfl⟩
        · exact Or.inr ⟨_,⟨k,hk,rfl⟩,rfl⟩
    rw [← move, Finset.card_map]
    interval_cases a <;> interval_cases b <;> decide

  let board (n : ℕ) := (Finset.range n) ×ˢ (Finset.range n)

  let unused (n : ℕ) (F : Finset (Finset (ℕ × ℕ))) := board n \ F.biUnion id
  change (unused n F).card + 5*F.card = n^2
  have sub : F.biUnion id ⊆ board n := by
    intro p hp
    obtain ⟨t,ht,hu⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨i,j,a,b,hi,hj,ha,hb,rfl⟩ := h.1 t ht
    change p ∈ vCells i j a b at hu
    rcases p with ⟨r,c⟩
    simp only [vCells,Finset.mem_union,Finset.mem_image,Finset.mem_range,Prod.mk.injEq] at hu
    simp only [board,Finset.mem_product,Finset.mem_range]
    rcases hu with ⟨k,hk,hr,hc⟩|⟨k,hk,hr,hc⟩ <;> omega
  have covered : (F.biUnion id).card=5*F.card := by
    rw [Finset.card_biUnion h.2]
    calc
      _ = ∑ _t ∈ F, 5 := by
        apply Finset.sum_congr rfl; intro t ht
        obtain ⟨i,j,a,b,_,_,ha,hb,rfl⟩ := h.1 t ht
        exact vcard i j a b ha hb
      _ = _ := by simp [Nat.mul_comm]
  have e := Finset.card_sdiff_add_card_eq_card sub
  simpa [unused,covered,board,pow_two] using e

/-- The four corner counts force eight holes on boards of side at least 18.
With fewer than twelve holes one of the corners has exactly two. -/
private theorem profile {n : ℕ} (hn : 17 ≤ n) {F : Finset (Finset (ℕ × ℕ))} (pack : IsPacking n F) :
    let cells := ((Finset.range n) ×ˢ (Finset.range n)) \ F.biUnion id
    let count (s t : Bool) := (Finset.univ.filter (fun p : Fin 81 => (if s then n-1-p.val/9 else p.val/9, if t then n-1-p.val%9 else p.val%9) ∈ cells)).card
    (∀ s t, 2 ≤ count s t) ∧ (18 ≤ n → F.card ≤ (n^2-8)/5) ∧
      (18 ≤ n → cells.card < 12 → ∃ s t, count s t = 2) := by
  let coord (p : ℕ) : ℕ × ℕ := (p/9,p%9)

  let Hole (F : Finset (Finset (ℕ × ℕ))) (p : ℕ × ℕ) : Prop := ∀ t ∈ F, p ∉ t

  let flip (n : ℕ) (sign : Bool) (x : ℕ) : ℕ := if sign then n-1-x else x

  let mirror (n : ℕ) (s t : Bool) (p : ℕ × ℕ) := (flip n s p.1,flip n t p.2)

  have flip_invol {n x : ℕ} (hx : x < n) (s : Bool) : flip n s (flip n s x) = x := by
    cases s <;> simp [flip]
    all_goals omega

  have flip_lt {n x : ℕ} (hx : x < n) (s : Bool) : flip n s x < n := by
    cases s <;> simp [flip] <;> omega

  let board (n : ℕ) := (Finset.range n) ×ˢ (Finset.range n)

  let unused (n : ℕ) (F : Finset (Finset (ℕ × ℕ))) := board n \ F.biUnion id

  let cornerHoles (n : ℕ) (s t : Bool) (F : Finset (Finset (ℕ × ℕ))) : Finset (Fin 81) :=
    Finset.univ.filter fun p => mirror n s t (coord p) ∈ unused n F

  have coord_small (p : Fin 81) : (coord p).1 < 9 ∧ (coord p).2 < 9 := by
    have := p.isLt
    simp only [coord]; omega

  have two_each {n : ℕ} (hn : 9 ≤ n) {F : Finset (Finset (ℕ × ℕ))} (h : IsPacking n F)
      (s t : Bool) : 2 ≤ (cornerHoles n s t F).card := by
    classical
    obtain ⟨p,q,hne,hp,hq⟩ := two_holes n _ (mirror_pack s t h)
    have member (z : Fin 81) (hz : Hole (F.image (Finset.image (mirror n s t))) (coord z)) :
        z ∈ cornerHoles n s t F := by
      obtain ⟨hr,hc⟩ := coord_small z
      have A : (coord z).1 < n := by omega
      have B : (coord z).2 < n := by omega
      simp only [cornerHoles,Finset.mem_filter,Finset.mem_univ,true_and,unused,Finset.mem_sdiff]
      refine ⟨?_,?_⟩
      · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (flip_lt A s),Finset.mem_range.mpr (flip_lt B t)⟩
      · intro bad
        obtain ⟨u,hu,hm⟩ := Finset.mem_biUnion.mp bad
        apply hz _ (Finset.mem_image.mpr ⟨u,hu,rfl⟩)
        exact Finset.mem_image.mpr ⟨_,hm,by simp [mirror,flip_invol A s,flip_invol B t]⟩
    have sub : ({p,q} : Finset _) ⊆ cornerHoles n s t F := by
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact member _ hp
      · exact member _ hq
    simpa [hne] using Finset.card_le_card sub

  have separated {n x y : ℕ} (hn : 18 ≤ n) (hx : x < 9) (hy : y < 9) (s t : Bool)
      (h : flip n s x = flip n t y) : s=t ∧ x=y := by
    cases s <;> cases t <;> simp_all [flip] <;> omega

  have disjoint_corners {n : ℕ} (hn : 18 ≤ n) :
      Function.Injective (fun u : (Bool × Bool) × Fin 81 =>
        mirror n u.1.1 u.1.2 (coord u.2)) := by
    rintro ⟨⟨s,t⟩,p⟩ ⟨⟨v,w⟩,q⟩ h
    have e₁ := separated hn (coord_small p).1 (coord_small q).1 s v (congrArg Prod.fst h)
    have e₂ := separated hn (coord_small p).2 (coord_small q).2 t w (congrArg Prod.snd h)
    obtain ⟨rfl,hr⟩ := e₁
    obtain ⟨rfl,hc⟩ := e₂
    have pq : p=q := by apply Fin.ext; simp only [coord] at hr hc; omega
    rw [pq]

  have sum_corner_le {n : ℕ} (hn : 18 ≤ n) (F : Finset (Finset (ℕ × ℕ))) :
      (∑ u : Bool × Bool, (cornerHoles n u.1 u.2 F).card) ≤ (unused n F).card := by
    classical
    let corners := (Finset.univ : Finset (Bool × Bool)).biUnion fun u =>
      (cornerHoles n u.1 u.2 F).image fun p => (u,p)
    let f (u : (Bool × Bool) × Fin 81) := mirror n u.1.1 u.1.2 (coord u.2)
    have sub : corners.image f ⊆ unused n F := by
      intro p hp
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hq).2
    have count : corners.card = ∑ u : Bool × Bool, (cornerHoles n u.1 u.2 F).card := by
      unfold corners
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl; intro i _
        exact Finset.card_image_of_injective _ (fun p q e => (Prod.mk.inj e).2)
      · intro i _ j _ ne
        apply Finset.disjoint_left.mpr
        intro z zi zj
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp zi
        obtain ⟨q,_,e⟩ := Finset.mem_image.mp zj
        exact ne (Prod.mk.inj e).1.symm
    calc _ = corners.card := count.symm
         _ = (corners.image f).card := (Finset.card_image_of_injective _ (disjoint_corners hn)).symm
         _ ≤ _ := Finset.card_le_card sub

  have eight_holes {n : ℕ} (hn : 18 ≤ n) {F : Finset (Finset (ℕ × ℕ))}
      (h : IsPacking n F) : 8 ≤ (unused n F).card := by
    calc 8 = ∑ _u : Bool × Bool, 2 := by decide
         _ ≤ _ := Finset.sum_le_sum (fun u _ => two_each (by omega) h u.1 u.2)
         _ ≤ _ := sum_corner_le hn F

  have tight_corner {n : ℕ} (hn : 18 ≤ n) {F : Finset (Finset (ℕ × ℕ))}
      (h : IsPacking n F) (few : (unused n F).card < 12) :
      ∃ s t, (cornerHoles n s t F).card = 2 := by
    by_contra! bad
    have big (u : Bool × Bool) : 3 ≤ (cornerHoles n u.1 u.2 F).card := by
      have := two_each (by omega) h u.1 u.2
      have := bad u.1 u.2
      omega
    have twelve : 12 ≤ (unused n F).card := calc
      12 = ∑ _u : Bool × Bool, 3 := by decide
      _ ≤ _ := Finset.sum_le_sum (fun u _ => big u)
      _ ≤ _ := sum_corner_le hn F
    omega

  have eight_bound {n : ℕ} (hn : 18 ≤ n) {F : Finset (Finset (ℕ × ℕ))}
      (h : IsPacking n F) : F.card ≤ (n^2-8)/5 := by
    have := eight_holes hn h
    have e := area h
    change (unused n F).card + 5*F.card = n^2 at e
    omega
  exact ⟨two_each (by omega) pack,fun h18 => eight_bound h18 pack,fun h18 => tight_corner h18 pack⟩

end VPentominoCorner

namespace OMA.R_oeis_a214294_R2
open OMA.S_oeis_a214294 VPentominoCorner

private theorem square_residue (n : ℕ) : n^2%5 = 0 ∨ n^2%5 = 1 ∨ n^2%5 = 4 := by
  rw [pow_two,Nat.mul_mod]
  have h := Nat.mod_lt n (by decide : 0<5)
  interval_cases n % 5 <;> decide

private theorem defect_values (b k h : ℕ) (large : 12 ≤ b)
    (res : b%5=0 ∨ b%5=1 ∨ b%5=4) (ar : h+5*k=b) (size : k=(b-12)/5+1) :
    h=9 ∨ h=10 ∨ h=11 := by omega

/-- Construct at most sixteen uncovered cells on every board. -/
def H1 : Prop := ∀ n : ℕ, 17 ≤ n → ∃ F, IsPacking n F ∧ (((Finset.range n) ×ˢ (Finset.range n)) \ F.biUnion id).card ≤ 16

/-- Exclude the three candidate defect counts with the certified corner constraints. -/
def H2 : Prop := ∀ n : ℕ, 17 ≤ n → ∀ F, IsPacking n F →
    let cells := ((Finset.range n) ×ˢ (Finset.range n)) \ F.biUnion id
    let count (s t : Bool) := (Finset.univ.filter (fun p : Fin 81 => (if s then n-1-p.val/9 else p.val/9, if t then n-1-p.val%9 else p.val%9) ∈ cells)).card
    (cells.card = 9 ∨ cells.card = 10 ∨ cells.card = 11) →
    (∀ s t, 2 ≤ count s t) → (18 ≤ n → ∃ s t, count s t = 2) → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a214294.main := by
  intro build exclude n hn
  let board (n : ℕ) := (Finset.range n) ×ˢ (Finset.range n)
  let unused (n : ℕ) (F : Finset (Finset (ℕ × ℕ))) := board n \ F.biUnion id
  have large : 12 ≤ n^2 := by nlinarith
  have residues := square_residue n
  obtain ⟨F,packing,holes⟩ := build n hn
  have actual := area packing
  change (unused n F).card + 5 * F.card = n^2 at actual
  change (unused n F).card ≤ 16 at holes
  have bound : BddAbove {k : ℕ | ∃ G, IsPacking n G ∧ G.card = k} := by
    use n^2
    rintro k ⟨G,hG,rfl⟩
    have := area hG; omega
  apply le_antisymm
  · apply csSup_le
    · exact ⟨F.card,F,packing,rfl⟩
    · rintro k ⟨G,hG,rfl⟩
      by_contra! tooMany
      obtain ⟨P,sub,size⟩ := Finset.exists_subset_card_eq (show (n^2-12)/5+1 ≤ G.card by omega)
      have hP : IsPacking n P :=
        ⟨fun t ht => hG.1 t (sub ht),fun _ hx _ hy e => hG.2 (sub hx) (sub hy) e⟩
      obtain ⟨each,_,tight⟩ := profile hn hP
      have ar := area hP
      change (unused n P).card + 5 * P.card = n^2 at ar
      have defects : (unused n P).card = 9 ∨ (unused n P).card = 10 ∨ (unused n P).card = 11 :=
        defect_values _ _ _ large residues ar size
      have few : (unused n P).card < 12 := by rcases defects with d|d|d <;> omega
      exact exclude n hn P hP defects each (fun h18 => tight h18 few)
  · have hle : F.card ≤ a n := le_csSup bound ⟨F,packing,rfl⟩
    omega

end OMA.R_oeis_a214294_R2

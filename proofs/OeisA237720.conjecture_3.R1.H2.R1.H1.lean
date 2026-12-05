import OMAReductions.R_OeisA237720_conjecture_3_R1_H2_R1

-- Step OeisA237720.conjecture_3.R1.H2.R1.H1: hypothesis H1 of reduction OeisA237720.conjecture_3.R1.H2.R1
-- Credit: @circular-reference-101
-- H1 := ∀ n : ℕ, 2 < n → 1002 < n → n ≤ 10002 →     ∃ p : ℕ, p.Prime ∧ p < n ∧ (Nat.sqrt (n + p)).Prime

theorem OMA.piece (s p lo hi : ℕ) (hp : p.Prime) (hs : s.Prime) (h1 : s * s ≤ lo + p)
    (h2 : hi + p < (s + 1) * (s + 1)) (h3 : p < lo) (n : ℕ) (a : lo ≤ n) (b : n ≤ hi) :
    ∃ q : ℕ, q.Prime ∧ q < n ∧ (Nat.sqrt (n + q)).Prime := by
  have e : s = Nat.sqrt (n + p) := Nat.eq_sqrt.2 ⟨by omega, by omega⟩
  exact ⟨p, hp, by omega, e ▸ hs⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA237720_conjecture_3_R1_H2_R1.H1 := by
  intro n _ hlo hhi
  by_cases c0 : n ≤ 1082
  · exact OMA.piece 43 853 1003 1082 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c0
  by_cases c1 : n ≤ 1166
  · exact OMA.piece 43 769 1083 1166 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c1
  by_cases c2 : n ≤ 1254
  · exact OMA.piece 47 1049 1167 1254 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c2
  by_cases c3 : n ≤ 1336
  · exact OMA.piece 43 599 1255 1336 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c3
  by_cases c4 : n ≤ 1426
  · exact OMA.piece 47 877 1337 1426 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c4
  by_cases c5 : n ≤ 1516
  · exact OMA.piece 47 787 1427 1516 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c5
  by_cases c6 : n ≤ 1618
  · exact OMA.piece 53 1297 1517 1618 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c6
  by_cases c7 : n ≤ 1722
  · exact OMA.piece 53 1193 1619 1722 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c7
  by_cases c8 : n ≤ 1828
  · exact OMA.piece 53 1087 1723 1828 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c8
  by_cases c9 : n ≤ 1942
  · exact OMA.piece 59 1657 1829 1942 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c9
  by_cases c10 : n ≤ 2060
  · exact OMA.piece 61 1783 1943 2060 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c10
  by_cases c11 : n ≤ 2180
  · exact OMA.piece 61 1663 2061 2180 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c11
  by_cases c12 : n ≤ 2300
  · exact OMA.piece 61 1543 2181 2300 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c12
  by_cases c13 : n ≤ 2420
  · exact OMA.piece 61 1423 2301 2420 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c13
  by_cases c14 : n ≤ 2554
  · exact OMA.piece 67 2069 2421 2554 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c14
  by_cases c15 : n ≤ 2680
  · exact OMA.piece 71 2503 2555 2680 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c15
  by_cases c16 : n ≤ 2818
  · exact OMA.piece 73 2657 2681 2818 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c16
  by_cases c17 : n ≤ 2954
  · exact OMA.piece 73 2521 2819 2954 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c17
  by_cases c18 : n ≤ 3098
  · exact OMA.piece 73 2377 2955 3098 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c18
  by_cases c19 : n ≤ 3238
  · exact OMA.piece 73 2237 3099 3238 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c19
  by_cases c20 : n ≤ 3388
  · exact OMA.piece 79 3011 3239 3388 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c20
  by_cases c21 : n ≤ 3542
  · exact OMA.piece 79 2857 3389 3542 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c21
  by_cases c22 : n ≤ 3708
  · exact OMA.piece 83 3347 3543 3708 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c22
  by_cases c23 : n ≤ 3874
  · exact OMA.piece 83 3181 3709 3874 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c23
  by_cases c24 : n ≤ 4036
  · exact OMA.piece 83 3019 3875 4036 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c24
  by_cases c25 : n ≤ 4210
  · exact OMA.piece 89 3889 4037 4210 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c25
  by_cases c26 : n ≤ 4380
  · exact OMA.piece 89 3719 4211 4380 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c26
  by_cases c27 : n ≤ 4558
  · exact OMA.piece 89 3541 4381 4558 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c27
  by_cases c28 : n ≤ 4728
  · exact OMA.piece 89 3371 4559 4728 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c28
  by_cases c29 : n ≤ 4912
  · exact OMA.piece 97 4691 4729 4912 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c29
  by_cases c30 : n ≤ 5096
  · exact OMA.piece 97 4507 4913 5096 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c30
  by_cases c31 : n ≤ 5276
  · exact OMA.piece 97 4327 5097 5276 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c31
  by_cases c32 : n ≤ 5472
  · exact OMA.piece 101 4931 5277 5472 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c32
  by_cases c33 : n ≤ 5674
  · exact OMA.piece 101 4729 5473 5674 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c33
  by_cases c34 : n ≤ 5878
  · exact OMA.piece 103 4937 5675 5878 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c34
  by_cases c35 : n ≤ 6090
  · exact OMA.piece 107 5573 5879 6090 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c35
  by_cases c36 : n ≤ 6308
  · exact OMA.piece 109 5791 6091 6308 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c36
  by_cases c37 : n ≤ 6526
  · exact OMA.piece 109 5573 6309 6526 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c37
  by_cases c38 : n ≤ 6748
  · exact OMA.piece 113 6247 6527 6748 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c38
  by_cases c39 : n ≤ 6966
  · exact OMA.piece 113 6029 6749 6966 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c39
  by_cases c40 : n ≤ 7188
  · exact OMA.piece 113 5807 6967 7188 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c40
  by_cases c41 : n ≤ 7414
  · exact OMA.piece 113 5581 7189 7414 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c41
  by_cases c42 : n ≤ 7618
  · exact OMA.piece 109 4481 7415 7618 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c42
  by_cases c43 : n ≤ 7842
  · exact OMA.piece 113 5153 7619 7842 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c43
  by_cases c44 : n ≤ 8064
  · exact OMA.piece 113 4931 7843 8064 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c44
  by_cases c45 : n ≤ 8278
  · exact OMA.piece 109 3821 8065 8278 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c45
  by_cases c46 : n ≤ 8530
  · exact OMA.piece 127 7853 8279 8530 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c46
  by_cases c47 : n ≤ 8780
  · exact OMA.piece 127 7603 8531 8780 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c47
  by_cases c48 : n ≤ 9036
  · exact OMA.piece 131 8387 8781 9036 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c48
  by_cases c49 : n ≤ 9280
  · exact OMA.piece 127 7103 9037 9280 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c49
  by_cases c50 : n ≤ 9540
  · exact OMA.piece 131 7883 9281 9540 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c50
  by_cases c51 : n ≤ 9804
  · exact OMA.piece 137 9239 9541 9804 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) c51
  exact OMA.piece 139 9521 9805 10002 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n (by omega) (by omega)

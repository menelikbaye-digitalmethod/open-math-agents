import OMAReductions.R_oeis_a113917_R1

/-!
A finite closed set proves boundedness of the orbit from 2. The base-three and
base-five tables replay the counts reported by Hugo van der Sanden in OEIS
A113918, with zero included to allow empty blocks in the verifier. The two
finite sets contain 18 and 3,050 nonzero states. Each checked edge belongs
to the same tree, so every reachable state is bounded.
-/

namespace OMA.R_oeis_a113917_R1_H2_R1

open OMA.S_oeis_a113917

private def successors (b x : ℕ) : List ℕ :=
  let digits := Nat.digits b (x ^ 2)
  ((List.range digits.length).filter (fun i => decide (i = 0 ∨ digits[i - 1]? = some 0))).map
    (fun i => Nat.ofDigits b ((digits.drop i).takeWhile (fun d => d != 0)))

private theorem mem_successors {b x y : ℕ} (h : ZeroSplit b x y) : y ∈ successors b x := by
  obtain ⟨left, block, right, hd, hn, hblock, hleft, hright, hy⟩ := h
  unfold successors
  refine List.mem_map.mpr ⟨left.length, List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · apply List.mem_range.mpr
    have hb : 0 < block.length := List.length_pos_iff.mpr hn
    rw [hd]
    simp only [List.length_append]
    omega
  · apply decide_eq_true_eq.mpr
    rcases hleft with rfl | hl
    · exact Or.inl rfl
    · right
      have hlne : left ≠ [] := by
        intro he
        simp [he] at hl
      have hlen : left.length - 1 < left.length := by
        have := List.length_pos_iff.mpr hlne
        omega
      rw [hd, List.append_assoc, List.getElem?_append_left hlen, ← List.getLast?_eq_getElem?]
      exact hl
  · rw [hd, List.append_assoc, List.drop_left]
    have hbefore : ∀ d ∈ block, (d != 0) = true := by
      intro d hd
      simpa using hblock d hd
    rw [List.takeWhile_append_of_pos hbefore]
    have hafter : right.takeWhile (fun d => d != 0) = [] := by
      rcases hright with rfl | hh
      · rfl
      · cases right with
        | nil => rfl
        | cons r rs =>
          have hr : r = 0 := by simpa using hh
          simp [hr]
    rw [hafter, List.append_nil, hy]

private inductive LookupTree
  | empty
  | node (value : ℕ) (left right : LookupTree)

private def LookupTree.contains : LookupTree → ℕ → Bool
  | .empty, _ => false
  | .node v l r, x => if x = v then true else if x < v then l.contains x else r.contains x

private def LookupTree.all (predicate : ℕ → Bool) : LookupTree → Bool
  | .empty => true
  | .node v l r => predicate v && (l.all predicate && r.all predicate)

private theorem LookupTree.all_contains {t : LookupTree} {predicate : ℕ → Bool} {x : ℕ}
    (hall : t.all predicate = true) (hx : t.contains x = true) : predicate x = true := by
  induction t with
  | empty => simp [LookupTree.contains] at hx
  | node v l r ihl ihr =>
    simp only [LookupTree.all, Bool.and_eq_true] at hall
    by_cases he : x = v
    · simpa [he] using hall.1
    by_cases hl : x < v
    · exact ihl hall.2.1 (by simpa [LookupTree.contains, he, hl] using hx)
    · exact ihr hall.2.2 (by simpa [LookupTree.contains, he, hl] using hx)

private def LookupTree.bound : LookupTree → ℕ
  | .empty => 0
  | .node v l r => max v (max l.bound r.bound)

private theorem LookupTree.le_bound {t : LookupTree} {x : ℕ} (hx : t.contains x = true) :
    x ≤ t.bound := by
  induction t with
  | empty => simp [LookupTree.contains] at hx
  | node v l r ihl ihr =>
    change x ≤ max v (max l.bound r.bound)
    by_cases he : x = v
    · rw [he]
      exact le_max_left _ _
    by_cases hl : x < v
    · have h := ihl (by simpa [LookupTree.contains, he, hl] using hx)
      exact h.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h := ihr (by simpa [LookupTree.contains, he, hl] using hx)
      exact h.trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem orbit_bounded {b : ℕ} {tree : LookupTree}
    (hstart : tree.contains 2 = true)
    (hclosure : tree.all (fun x => (successors b x).all tree.contains) = true) :
    ∃ m : ℕ, IsGreatest {x | Relation.ReflTransGen (ZeroSplit b) 2 x} m := by
  have hreach : ∀ x, Relation.ReflTransGen (ZeroSplit b) 2 x → tree.contains x = true := by
    intro x hx
    induction hx with
    | refl => exact hstart
    | tail _ hstep ih =>
      exact List.all_eq_true.mp (tree.all_contains hclosure ih) _ (mem_successors hstep)
  have hbd : BddAbove {x | Relation.ReflTransGen (ZeroSplit b) 2 x} :=
    ⟨tree.bound, fun x hx => tree.le_bound (hreach x hx)⟩
  exact hbd.exists_isGreatest_of_nonempty ⟨2, Relation.ReflTransGen.refl⟩

private def tree3 : LookupTree :=
  (.node 23
  (.node 7
    (.node 2
      (.node 1
        (.node 0
          .empty
          .empty)
        .empty)
      (.node 4
        .empty
        .empty))
    (.node 16
      (.node 13
        (.node 8
          .empty
          .empty)
        .empty)
      (.node 22
        .empty
        .empty)))
  (.node 214
    (.node 43
      (.node 26
        (.node 25
          .empty
          .empty)
        .empty)
      (.node 49
        .empty
        .empty))
    (.node 484
      (.node 238
        (.node 233
          .empty
          .empty)
        .empty)
      (.node 1849
        .empty
        .empty))))
private def tree5Part0 : LookupTree :=
  (.node 33
  (.node 13
    (.node 6
      (.node 2
        (.node 1
          (.node 0
            .empty
            .empty)
          .empty)
        (.node 4
          (.node 3
            .empty
            .empty)
          .empty))
      (.node 9
        (.node 8
          (.node 7
            .empty
            .empty)
          .empty)
        (.node 12
          (.node 11
            .empty
            .empty)
          .empty)))
    (.node 21
      (.node 17
        (.node 16
          (.node 14
            .empty
            .empty)
          .empty)
        (.node 19
          (.node 18
            .empty
            .empty)
          .empty))
      (.node 24
        (.node 23
          (.node 22
            .empty
            .empty)
          .empty)
        (.node 32
          (.node 31
            .empty
            .empty)
          .empty))))
  (.node 48
    (.node 41
      (.node 37
        (.node 36
          (.node 34
            .empty
            .empty)
          .empty)
        (.node 39
          (.node 38
            .empty
            .empty)
          .empty))
      (.node 44
        (.node 43
          (.node 42
            .empty
            .empty)
          .empty)
        (.node 47
          (.node 46
            .empty
            .empty)
          .empty)))
    (.node 61
      (.node 57
        (.node 56
          (.node 49
            .empty
            .empty)
          .empty)
        (.node 59
          (.node 58
            .empty
            .empty)
          .empty))
      (.node 64
        (.node 63
          (.node 62
            .empty
            .empty)
          .empty)
        (.node 67
          (.node 66
            .empty
            .empty)
          .empty)))))

private def tree5Part1 : LookupTree :=
  (.node 108
  (.node 88
    (.node 81
      (.node 72
        (.node 71
          (.node 69
            .empty
            .empty)
          .empty)
        (.node 74
          (.node 73
            .empty
            .empty)
          .empty))
      (.node 84
        (.node 83
          (.node 82
            .empty
            .empty)
          .empty)
        (.node 87
          (.node 86
            .empty
            .empty)
          .empty)))
    (.node 96
      (.node 92
        (.node 91
          (.node 89
            .empty
            .empty)
          .empty)
        (.node 94
          (.node 93
            .empty
            .empty)
          .empty))
      (.node 99
        (.node 98
          (.node 97
            .empty
            .empty)
          .empty)
        (.node 107
          (.node 106
            .empty
            .empty)
          .empty))))
  (.node 123
    (.node 116
      (.node 112
        (.node 111
          (.node 109
            .empty
            .empty)
          .empty)
        (.node 114
          (.node 113
            .empty
            .empty)
          .empty))
      (.node 119
        (.node 118
          (.node 117
            .empty
            .empty)
          .empty)
        (.node 122
          (.node 121
            .empty
            .empty)
          .empty)))
    (.node 161
      (.node 157
        (.node 156
          (.node 124
            .empty
            .empty)
          .empty)
        (.node 159
          (.node 158
            .empty
            .empty)
          .empty))
      (.node 164
        (.node 163
          (.node 162
            .empty
            .empty)
          .empty)
        (.node 167
          (.node 166
            .empty
            .empty)
          .empty)))))

private def tree5Part2 : LookupTree :=
  (.node 211
  (.node 191
    (.node 183
      (.node 173
        (.node 172
          (.node 171
            .empty
            .empty)
          .empty)
        (.node 182
          (.node 181
            .empty
            .empty)
          .empty))
      (.node 187
        (.node 186
          (.node 184
            .empty
            .empty)
          .empty)
        (.node 189
          (.node 188
            .empty
            .empty)
          .empty)))
    (.node 198
      (.node 194
        (.node 193
          (.node 192
            .empty
            .empty)
          .empty)
        (.node 197
          (.node 196
            .empty
            .empty)
          .empty))
      (.node 207
        (.node 206
          (.node 199
            .empty
            .empty)
          .empty)
        (.node 209
          (.node 208
            .empty
            .empty)
          .empty))))
  (.node 231
    (.node 218
      (.node 214
        (.node 213
          (.node 212
            .empty
            .empty)
          .empty)
        (.node 217
          (.node 216
            .empty
            .empty)
          .empty))
      (.node 222
        (.node 221
          (.node 219
            .empty
            .empty)
          .empty)
        (.node 224
          (.node 223
            .empty
            .empty)
          .empty)))
    (.node 238
      (.node 234
        (.node 233
          (.node 232
            .empty
            .empty)
          .empty)
        (.node 237
          (.node 236
            .empty
            .empty)
          .empty))
      (.node 244
        (.node 243
          (.node 239
            .empty
            .empty)
          .empty)
        (.node 247
          (.node 246
            .empty
            .empty)
          .empty)))))

private def tree5Part3 : LookupTree :=
  (.node 314
  (.node 294
    (.node 287
      (.node 282
        (.node 281
          (.node 249
            .empty
            .empty)
          .empty)
        (.node 286
          (.node 284
            .empty
            .empty)
          .empty))
      (.node 291
        (.node 289
          (.node 288
            .empty
            .empty)
          .empty)
        (.node 293
          (.node 292
            .empty
            .empty)
          .empty)))
    (.node 307
      (.node 298
        (.node 297
          (.node 296
            .empty
            .empty)
          .empty)
        (.node 306
          (.node 299
            .empty
            .empty)
          .empty))
      (.node 311
        (.node 309
          (.node 308
            .empty
            .empty)
          .empty)
        (.node 313
          (.node 312
            .empty
            .empty)
          .empty))))
  (.node 334
    (.node 322
      (.node 318
        (.node 317
          (.node 316
            .empty
            .empty)
          .empty)
        (.node 321
          (.node 319
            .empty
            .empty)
          .empty))
      (.node 331
        (.node 324
          (.node 323
            .empty
            .empty)
          .empty)
        (.node 333
          (.node 332
            .empty
            .empty)
          .empty)))
    (.node 342
      (.node 338
        (.node 337
          (.node 336
            .empty
            .empty)
          .empty)
        (.node 341
          (.node 339
            .empty
            .empty)
          .empty))
      (.node 346
        (.node 344
          (.node 343
            .empty
            .empty)
          .empty)
        (.node 347
          .empty
          .empty)))))

private def tree5Part4 : LookupTree :=
  (.node 414
  (.node 368
    (.node 361
      (.node 357
        (.node 356
          (.node 349
            .empty
            .empty)
          .empty)
        (.node 359
          (.node 358
            .empty
            .empty)
          .empty))
      (.node 364
        (.node 363
          (.node 362
            .empty
            .empty)
          .empty)
        (.node 367
          (.node 366
            .empty
            .empty)
          .empty)))
    (.node 406
      (.node 372
        (.node 371
          (.node 369
            .empty
            .empty)
          .empty)
        (.node 374
          (.node 373
            .empty
            .empty)
          .empty))
      (.node 409
        (.node 408
          (.node 407
            .empty
            .empty)
          .empty)
        (.node 412
          (.node 411
            .empty
            .empty)
          .empty))))
  (.node 437
    (.node 424
      (.node 418
        (.node 417
          (.node 416
            .empty
            .empty)
          .empty)
        (.node 421
          (.node 419
            .empty
            .empty)
          .empty))
      (.node 433
        (.node 432
          (.node 431
            .empty
            .empty)
          .empty)
        (.node 436
          (.node 434
            .empty
            .empty)
          .empty)))
    (.node 446
      (.node 441
        (.node 439
          (.node 438
            .empty
            .empty)
          .empty)
        (.node 444
          (.node 443
            .empty
            .empty)
          .empty))
      (.node 449
        (.node 448
          (.node 447
            .empty
            .empty)
          .empty)
        (.node 457
          (.node 456
            .empty
            .empty)
          .empty)))))

private def tree5Part5 : LookupTree :=
  (.node 494
  (.node 473
    (.node 466
      (.node 462
        (.node 461
          (.node 459
            .empty
            .empty)
          .empty)
        (.node 464
          (.node 463
            .empty
            .empty)
          .empty))
      (.node 469
        (.node 468
          (.node 467
            .empty
            .empty)
          .empty)
        (.node 472
          (.node 471
            .empty
            .empty)
          .empty)))
    (.node 486
      (.node 482
        (.node 481
          (.node 474
            .empty
            .empty)
          .empty)
        (.node 484
          (.node 483
            .empty
            .empty)
          .empty))
      (.node 491
        (.node 489
          (.node 488
            .empty
            .empty)
          .empty)
        (.node 493
          (.node 492
            .empty
            .empty)
          .empty))))
  (.node 539
    (.node 532
      (.node 498
        (.node 497
          (.node 496
            .empty
            .empty)
          .empty)
        (.node 531
          (.node 499
            .empty
            .empty)
          .empty))
      (.node 536
        (.node 534
          (.node 533
            .empty
            .empty)
          .empty)
        (.node 538
          (.node 537
            .empty
            .empty)
          .empty)))
    (.node 548
      (.node 544
        (.node 543
          (.node 541
            .empty
            .empty)
          .empty)
        (.node 547
          (.node 546
            .empty
            .empty)
          .empty))
      (.node 557
        (.node 556
          (.node 549
            .empty
            .empty)
          .empty)
        (.node 559
          (.node 558
            .empty
            .empty)
          .empty)))))

private def tree5Part6 : LookupTree :=
  (.node 598
  (.node 582
    (.node 569
      (.node 564
        (.node 563
          (.node 562
            .empty
            .empty)
          .empty)
        (.node 568
          (.node 566
            .empty
            .empty)
          .empty))
      (.node 573
        (.node 572
          (.node 571
            .empty
            .empty)
          .empty)
        (.node 581
          (.node 574
            .empty
            .empty)
          .empty)))
    (.node 589
      (.node 586
        (.node 584
          (.node 583
            .empty
            .empty)
          .empty)
        (.node 588
          (.node 587
            .empty
            .empty)
          .empty))
      (.node 593
        (.node 592
          (.node 591
            .empty
            .empty)
          .empty)
        (.node 596
          (.node 594
            .empty
            .empty)
          .empty))))
  (.node 618
    (.node 611
      (.node 607
        (.node 606
          (.node 599
            .empty
            .empty)
          .empty)
        (.node 609
          (.node 608
            .empty
            .empty)
          .empty))
      (.node 614
        (.node 613
          (.node 612
            .empty
            .empty)
          .empty)
        (.node 617
          (.node 616
            .empty
            .empty)
          .empty)))
    (.node 782
      (.node 622
        (.node 621
          (.node 619
            .empty
            .empty)
          .empty)
        (.node 624
          (.node 623
            .empty
            .empty)
          .empty))
      (.node 787
        (.node 786
          (.node 783
            .empty
            .empty)
          .empty)
        (.node 791
          (.node 789
            .empty
            .empty)
          .empty)))))

private def tree5Part7 : LookupTree :=
  (.node 856
  (.node 822
    (.node 811
      (.node 797
        (.node 794
          (.node 793
            .empty
            .empty)
          .empty)
        (.node 806
          (.node 798
            .empty
            .empty)
          .empty))
      (.node 817
        (.node 814
          (.node 813
            .empty
            .empty)
          .empty)
        (.node 819
          (.node 818
            .empty
            .empty)
          .empty)))
    (.node 837
      (.node 832
        (.node 831
          (.node 824
            .empty
            .empty)
          .empty)
        (.node 836
          (.node 833
            .empty
            .empty)
          .empty))
      (.node 844
        (.node 843
          (.node 841
            .empty
            .empty)
          .empty)
        (.node 849
          (.node 846
            .empty
            .empty)
          .empty))))
  (.node 922
    (.node 907
      (.node 864
        (.node 861
          (.node 857
            .empty
            .empty)
          .empty)
        (.node 906
          (.node 867
            .empty
            .empty)
          .empty))
      (.node 914
        (.node 912
          (.node 908
            .empty
            .empty)
          .empty)
        (.node 919
          (.node 918
            .empty
            .empty)
          .empty)))
    (.node 937
      (.node 933
        (.node 931
          (.node 924
            .empty
            .empty)
          .empty)
        (.node 936
          (.node 934
            .empty
            .empty)
          .empty))
      (.node 943
        (.node 941
          (.node 939
            .empty
            .empty)
          .empty)
        (.node 946
          .empty
          .empty)))))

private def tree5Part8 : LookupTree :=
  (.node 1038
  (.node 982
    (.node 966
      (.node 962
        (.node 961
          (.node 948
            .empty
            .empty)
          .empty)
        (.node 964
          (.node 963
            .empty
            .empty)
          .empty))
      (.node 971
        (.node 969
          (.node 968
            .empty
            .empty)
          .empty)
        (.node 974
          (.node 973
            .empty
            .empty)
          .empty)))
    (.node 996
      (.node 989
        (.node 987
          (.node 983
            .empty
            .empty)
          .empty)
        (.node 993
          (.node 991
            .empty
            .empty)
          .empty))
      (.node 1032
        (.node 1031
          (.node 998
            .empty
            .empty)
          .empty)
        (.node 1036
          (.node 1034
            .empty
            .empty)
          .empty))))
  (.node 1074
    (.node 1058
      (.node 1046
        (.node 1044
          (.node 1043
            .empty
            .empty)
          .empty)
        (.node 1056
          (.node 1047
            .empty
            .empty)
          .empty))
      (.node 1069
        (.node 1061
          (.node 1059
            .empty
            .empty)
          .empty)
        (.node 1073
          (.node 1072
            .empty
            .empty)
          .empty)))
    (.node 1089
      (.node 1086
        (.node 1082
          (.node 1081
            .empty
            .empty)
          .empty)
        (.node 1088
          (.node 1087
            .empty
            .empty)
          .empty))
      (.node 1106
        (.node 1096
          (.node 1094
            .empty
            .empty)
          .empty)
        (.node 1113
          (.node 1107
            .empty
            .empty)
          .empty)))))

private def tree5Part9 : LookupTree :=
  (.node 1224
  (.node 1169
    (.node 1124
      (.node 1119
        (.node 1118
          (.node 1117
            .empty
            .empty)
          .empty)
        (.node 1123
          (.node 1122
            .empty
            .empty)
          .empty))
      (.node 1159
        (.node 1158
          (.node 1156
            .empty
            .empty)
          .empty)
        (.node 1166
          (.node 1164
            .empty
            .empty)
          .empty)))
    (.node 1191
      (.node 1181
        (.node 1173
          (.node 1171
            .empty
            .empty)
          .empty)
        (.node 1186
          (.node 1182
            .empty
            .empty)
          .empty))
      (.node 1211
        (.node 1197
          (.node 1196
            .empty
            .empty)
          .empty)
        (.node 1222
          (.node 1216
            .empty
            .empty)
          .empty))))
  (.node 1421
    (.node 1408
      (.node 1237
        (.node 1236
          (.node 1233
            .empty
            .empty)
          .empty)
        (.node 1407
          (.node 1241
            .empty
            .empty)
          .empty))
      (.node 1416
        (.node 1411
          (.node 1409
            .empty
            .empty)
          .empty)
        (.node 1418
          (.node 1417
            .empty
            .empty)
          .empty)))
    (.node 1437
      (.node 1431
        (.node 1423
          (.node 1422
            .empty
            .empty)
          .empty)
        (.node 1436
          (.node 1432
            .empty
            .empty)
          .empty))
      (.node 1456
        (.node 1444
          (.node 1441
            .empty
            .empty)
          .empty)
        (.node 1462
          (.node 1461
            .empty
            .empty)
          .empty)))))

private def tree5Part10 : LookupTree :=
  (.node 1558
  (.node 1496
    (.node 1483
      (.node 1472
        (.node 1471
          (.node 1469
            .empty
            .empty)
          .empty)
        (.node 1481
          (.node 1473
            .empty
            .empty)
          .empty))
      (.node 1491
        (.node 1488
          (.node 1486
            .empty
            .empty)
          .empty)
        (.node 1493
          (.node 1492
            .empty
            .empty)
          .empty)))
    (.node 1538
      (.node 1531
        (.node 1499
          (.node 1498
            .empty
            .empty)
          .empty)
        (.node 1534
          (.node 1533
            .empty
            .empty)
          .empty))
      (.node 1546
        (.node 1544
          (.node 1541
            .empty
            .empty)
          .empty)
        (.node 1556
          (.node 1548
            .empty
            .empty)
          .empty))))
  (.node 1596
    (.node 1581
      (.node 1566
        (.node 1564
          (.node 1559
            .empty
            .empty)
          .empty)
        (.node 1568
          (.node 1567
            .empty
            .empty)
          .empty))
      (.node 1584
        (.node 1583
          (.node 1582
            .empty
            .empty)
          .empty)
        (.node 1594
          (.node 1591
            .empty
            .empty)
          .empty)))
    (.node 1624
      (.node 1608
        (.node 1607
          (.node 1598
            .empty
            .empty)
          .empty)
        (.node 1616
          (.node 1612
            .empty
            .empty)
          .empty))
      (.node 1661
        (.node 1657
          (.node 1656
            .empty
            .empty)
          .empty)
        (.node 1667
          (.node 1666
            .empty
            .empty)
          .empty)))))

private def tree5Part11 : LookupTree :=
  (.node 1786
  (.node 1718
    (.node 1689
      (.node 1681
        (.node 1674
          (.node 1673
            .empty
            .empty)
          .empty)
        (.node 1684
          (.node 1683
            .empty
            .empty)
          .empty))
      (.node 1706
        (.node 1696
          (.node 1691
            .empty
            .empty)
          .empty)
        (.node 1711
          (.node 1709
            .empty
            .empty)
          .empty)))
    (.node 1742
      (.node 1736
        (.node 1731
          (.node 1722
            .empty
            .empty)
          .empty)
        (.node 1739
          (.node 1738
            .empty
            .empty)
          .empty))
      (.node 1781
        (.node 1749
          (.node 1748
            .empty
            .empty)
          .empty)
        (.node 1784
          (.node 1782
            .empty
            .empty)
          .empty))))
  (.node 1836
    (.node 1799
      (.node 1793
        (.node 1788
          (.node 1787
            .empty
            .empty)
          .empty)
        (.node 1796
          (.node 1794
            .empty
            .empty)
          .empty))
      (.node 1811
        (.node 1809
          (.node 1807
            .empty
            .empty)
          .empty)
        (.node 1831
          (.node 1821
            .empty
            .empty)
          .empty)))
    (.node 1849
      (.node 1842
        (.node 1841
          (.node 1839
            .empty
            .empty)
          .empty)
        (.node 1846
          (.node 1844
            .empty
            .empty)
          .empty))
      (.node 1864
        (.node 1863
          (.node 1857
            .empty
            .empty)
          .empty)
        (.node 1866
          .empty
          .empty)))))

private def tree5Part12 : LookupTree :=
  (.node 2159
  (.node 2074
    (.node 2046
      (.node 2033
        (.node 2031
          (.node 1874
            .empty
            .empty)
          .empty)
        (.node 2044
          (.node 2041
            .empty
            .empty)
          .empty))
      (.node 2069
        (.node 2064
          (.node 2048
            .empty
            .empty)
          .empty)
        (.node 2073
          (.node 2072
            .empty
            .empty)
          .empty)))
    (.node 2096
      (.node 2086
        (.node 2084
          (.node 2081
            .empty
            .empty)
          .empty)
        (.node 2089
          (.node 2088
            .empty
            .empty)
          .empty))
      (.node 2116
        (.node 2111
          (.node 2107
            .empty
            .empty)
          .empty)
        (.node 2156
          (.node 2119
            .empty
            .empty)
          .empty))))
  (.node 2206
    (.node 2182
      (.node 2169
        (.node 2162
          (.node 2161
            .empty
            .empty)
          .empty)
        (.node 2181
          (.node 2171
            .empty
            .empty)
          .empty))
      (.node 2193
        (.node 2189
          (.node 2186
            .empty
            .empty)
          .empty)
        (.node 2199
          (.node 2197
            .empty
            .empty)
          .empty)))
    (.node 2216
      (.node 2211
        (.node 2209
          (.node 2207
            .empty
            .empty)
          .empty)
        (.node 2213
          (.node 2212
            .empty
            .empty)
          .empty))
      (.node 2236
        (.node 2221
          (.node 2219
            .empty
            .empty)
          .empty)
        (.node 2239
          (.node 2238
            .empty
            .empty)
          .empty)))))

private def tree5Part13 : LookupTree :=
  (.node 2344
  (.node 2318
    (.node 2296
      (.node 2283
        (.node 2246
          (.node 2244
            .empty
            .empty)
          .empty)
        (.node 2291
          (.node 2288
            .empty
            .empty)
          .empty))
      (.node 2311
        (.node 2309
          (.node 2306
            .empty
            .empty)
          .empty)
        (.node 2314
          (.node 2312
            .empty
            .empty)
          .empty)))
    (.node 2333
      (.node 2324
        (.node 2323
          (.node 2319
            .empty
            .empty)
          .empty)
        (.node 2332
          (.node 2331
            .empty
            .empty)
          .empty))
      (.node 2339
        (.node 2336
          (.node 2334
            .empty
            .empty)
          .empty)
        (.node 2343
          (.node 2341
            .empty
            .empty)
          .empty))))
  (.node 2407
    (.node 2361
      (.node 2357
        (.node 2356
          (.node 2349
            .empty
            .empty)
          .empty)
        (.node 2359
          (.node 2358
            .empty
            .empty)
          .empty))
      (.node 2369
        (.node 2366
          (.node 2364
            .empty
            .empty)
          .empty)
        (.node 2406
          (.node 2371
            .empty
            .empty)
          .empty)))
    (.node 2421
      (.node 2413
        (.node 2411
          (.node 2409
            .empty
            .empty)
          .empty)
        (.node 2419
          (.node 2416
            .empty
            .empty)
          .empty))
      (.node 2437
        (.node 2436
          (.node 2431
            .empty
            .empty)
          .empty)
        (.node 2438
          .empty
          .empty)))))

private def tree5Part14 : LookupTree :=
  (.node 2662
  (.node 2474
    (.node 2464
      (.node 2456
        (.node 2449
          (.node 2448
            .empty
            .empty)
          .empty)
        (.node 2461
          (.node 2459
            .empty
            .empty)
          .empty))
      (.node 2469
        (.node 2467
          (.node 2466
            .empty
            .empty)
          .empty)
        (.node 2473
          (.node 2471
            .empty
            .empty)
          .empty)))
    (.node 2494
      (.node 2489
        (.node 2487
          (.node 2484
            .empty
            .empty)
          .empty)
        (.node 2493
          (.node 2491
            .empty
            .empty)
          .empty))
      (.node 2656
        (.node 2499
          (.node 2496
            .empty
            .empty)
          .empty)
        (.node 2661
          (.node 2659
            .empty
            .empty)
          .empty))))
  (.node 2714
    (.node 2692
      (.node 2682
        (.node 2671
          (.node 2669
            .empty
            .empty)
          .empty)
        (.node 2688
          (.node 2686
            .empty
            .empty)
          .empty))
      (.node 2706
        (.node 2696
          (.node 2694
            .empty
            .empty)
          .empty)
        (.node 2711
          (.node 2707
            .empty
            .empty)
          .empty)))
    (.node 2724
      (.node 2719
        (.node 2717
          (.node 2716
            .empty
            .empty)
          .empty)
        (.node 2722
          (.node 2721
            .empty
            .empty)
          .empty))
      (.node 2737
        (.node 2736
          (.node 2732
            .empty
            .empty)
          .empty)
        (.node 2743
          (.node 2741
            .empty
            .empty)
          .empty)))))

private def tree5Part15 : LookupTree :=
  (.node 2847
  (.node 2816
    (.node 2792
      (.node 2786
        (.node 2784
          (.node 2781
            .empty
            .empty)
          .empty)
        (.node 2791
          (.node 2789
            .empty
            .empty)
          .empty))
      (.node 2806
        (.node 2798
          (.node 2796
            .empty
            .empty)
          .empty)
        (.node 2813
          (.node 2811
            .empty
            .empty)
          .empty)))
    (.node 2832
      (.node 2821
        (.node 2819
          (.node 2818
            .empty
            .empty)
          .empty)
        (.node 2831
          (.node 2822
            .empty
            .empty)
          .empty))
      (.node 2839
        (.node 2838
          (.node 2834
            .empty
            .empty)
          .empty)
        (.node 2846
          (.node 2841
            .empty
            .empty)
          .empty))))
  (.node 2871
    (.node 2861
      (.node 2856
        (.node 2849
          (.node 2848
            .empty
            .empty)
          .empty)
        (.node 2858
          (.node 2857
            .empty
            .empty)
          .empty))
      (.node 2864
        (.node 2863
          (.node 2862
            .empty
            .empty)
          .empty)
        (.node 2867
          (.node 2866
            .empty
            .empty)
          .empty)))
    (.node 2921
      (.node 2916
        (.node 2873
          (.node 2872
            .empty
            .empty)
          .empty)
        (.node 2919
          (.node 2917
            .empty
            .empty)
          .empty))
      (.node 2938
        (.node 2937
          (.node 2936
            .empty
            .empty)
          .empty)
        (.node 2941
          .empty
          .empty)))))

private def tree5Part16 : LookupTree :=
  (.node 3049
  (.node 2988
    (.node 2964
      (.node 2957
        (.node 2956
          (.node 2946
            .empty
            .empty)
          .empty)
        (.node 2963
          (.node 2961
            .empty
            .empty)
          .empty))
      (.node 2971
        (.node 2969
          (.node 2967
            .empty
            .empty)
          .empty)
        (.node 2986
          (.node 2981
            .empty
            .empty)
          .empty)))
    (.node 2999
      (.node 2992
        (.node 2991
          (.node 2989
            .empty
            .empty)
          .empty)
        (.node 2996
          (.node 2994
            .empty
            .empty)
          .empty))
      (.node 3039
        (.node 3034
          (.node 3031
            .empty
            .empty)
          .empty)
        (.node 3046
          (.node 3043
            .empty
            .empty)
          .empty))))
  (.node 3089
    (.node 3069
      (.node 3061
        (.node 3058
          (.node 3056
            .empty
            .empty)
          .empty)
        (.node 3068
          (.node 3062
            .empty
            .empty)
          .empty))
      (.node 3081
        (.node 3074
          (.node 3071
            .empty
            .empty)
          .empty)
        (.node 3087
          (.node 3086
            .empty
            .empty)
          .empty)))
    (.node 3109
      (.node 3094
        (.node 3093
          (.node 3091
            .empty
            .empty)
          .empty)
        (.node 3107
          (.node 3098
            .empty
            .empty)
          .empty))
      (.node 3117
        (.node 3116
          (.node 3113
            .empty
            .empty)
          .empty)
        (.node 3121
          (.node 3119
            .empty
            .empty)
          .empty)))))

private def tree5Part17 : LookupTree :=
  (.node 4172
  (.node 4031
    (.node 3936
      (.node 3911
        (.node 3909
          (.node 3124
            .empty
            .empty)
          .empty)
        (.node 3919
          (.node 3913
            .empty
            .empty)
          .empty))
      (.node 3969
        (.node 3966
          (.node 3949
            .empty
            .empty)
          .empty)
        (.node 3986
          (.node 3972
            .empty
            .empty)
          .empty)))
    (.node 4088
      (.node 4056
        (.node 4037
          (.node 4036
            .empty
            .empty)
          .empty)
        (.node 4074
          (.node 4058
            .empty
            .empty)
          .empty))
      (.node 4096
        (.node 4094
          (.node 4089
            .empty
            .empty)
          .empty)
        (.node 4157
          (.node 4156
            .empty
            .empty)
          .empty))))
  (.node 4324
    (.node 4199
      (.node 4187
        (.node 4186
          (.node 4173
            .empty
            .empty)
          .empty)
        (.node 4191
          (.node 4189
            .empty
            .empty)
          .empty))
      (.node 4244
        (.node 4236
          (.node 4219
            .empty
            .empty)
          .empty)
        (.node 4323
          (.node 4294
            .empty
            .empty)
          .empty)))
    (.node 4568
      (.node 4531
        (.node 4356
          (.node 4344
            .empty
            .empty)
          .empty)
        (.node 4562
          (.node 4542
            .empty
            .empty)
          .empty))
      (.node 4596
        (.node 4583
          (.node 4572
            .empty
            .empty)
          .empty)
        (.node 4624
          (.node 4612
            .empty
            .empty)
          .empty)))))

private def tree5Part18 : LookupTree :=
  (.node 4933
  (.node 4796
    (.node 4718
      (.node 4684
        (.node 4673
          (.node 4669
            .empty
            .empty)
          .empty)
        (.node 4694
          (.node 4687
            .empty
            .empty)
          .empty))
      (.node 4746
        (.node 4741
          (.node 4722
            .empty
            .empty)
          .empty)
        (.node 4794
          (.node 4748
            .empty
            .empty)
          .empty)))
    (.node 4839
      (.node 4833
        (.node 4819
          (.node 4811
            .empty
            .empty)
          .empty)
        (.node 4837
          (.node 4834
            .empty
            .empty)
          .empty))
      (.node 4872
        (.node 4864
          (.node 4844
            .empty
            .empty)
          .empty)
        (.node 4931
          (.node 4914
            .empty
            .empty)
          .empty))))
  (.node 5197
    (.node 5171
      (.node 4958
        (.node 4949
          (.node 4936
            .empty
            .empty)
          .empty)
        (.node 5169
          (.node 4963
            .empty
            .empty)
          .empty))
      (.node 5182
        (.node 5181
          (.node 5174
            .empty
            .empty)
          .empty)
        (.node 5184
          (.node 5183
            .empty
            .empty)
          .empty)))
    (.node 5237
      (.node 5222
        (.node 5211
          (.node 5209
            .empty
            .empty)
          .empty)
        (.node 5232
          (.node 5231
            .empty
            .empty)
          .empty))
      (.node 5311
        (.node 5293
          (.node 5286
            .empty
            .empty)
          .empty)
        (.node 5331
          (.node 5313
            .empty
            .empty)
          .empty)))))

private def tree5Part19 : LookupTree :=
  (.node 5559
  (.node 5411
    (.node 5362
      (.node 5344
        (.node 5341
          (.node 5336
            .empty
            .empty)
          .empty)
        (.node 5357
          (.node 5346
            .empty
            .empty)
          .empty))
      (.node 5369
        (.node 5366
          (.node 5364
            .empty
            .empty)
          .empty)
        (.node 5374
          (.node 5371
            .empty
            .empty)
          .empty)))
    (.node 5488
      (.node 5438
        (.node 5437
          (.node 5436
            .empty
            .empty)
          .empty)
        (.node 5466
          (.node 5444
            .empty
            .empty)
          .empty))
      (.node 5541
        (.node 5492
          (.node 5489
            .empty
            .empty)
          .empty)
        (.node 5558
          (.node 5557
            .empty
            .empty)
          .empty))))
  (.node 5794
    (.node 5591
      (.node 5572
        (.node 5571
          (.node 5561
            .empty
            .empty)
          .empty)
        (.node 5586
          (.node 5581
            .empty
            .empty)
          .empty))
      (.node 5618
        (.node 5613
          (.node 5596
            .empty
            .empty)
          .empty)
        (.node 5624
          (.node 5619
            .empty
            .empty)
          .empty)))
    (.node 5844
      (.node 5836
        (.node 5814
          (.node 5806
            .empty
            .empty)
          .empty)
        (.node 5843
          (.node 5837
            .empty
            .empty)
          .empty))
      (.node 5921
        (.node 5919
          (.node 5861
            .empty
            .empty)
          .empty)
        (.node 5922
          .empty
          .empty)))))

private def tree5Part20 : LookupTree :=
  (.node 7221
  (.node 6181
    (.node 6087
      (.node 6038
        (.node 5983
          (.node 5972
            .empty
            .empty)
          .empty)
        (.node 6064
          (.node 6056
            .empty
            .empty)
          .empty))
      (.node 6111
        (.node 6097
          (.node 6096
            .empty
            .empty)
          .empty)
        (.node 6171
          (.node 6116
            .empty
            .empty)
          .empty)))
    (.node 7121
      (.node 6211
        (.node 6196
          (.node 6186
            .empty
            .empty)
          .empty)
        (.node 7056
          (.node 7041
            .empty
            .empty)
          .empty))
      (.node 7169
        (.node 7161
          (.node 7123
            .empty
            .empty)
          .empty)
        (.node 7196
          (.node 7191
            .empty
            .empty)
          .empty))))
  (.node 7442
    (.node 7356
      (.node 7241
        (.node 7238
          (.node 7236
            .empty
            .empty)
          .empty)
        (.node 7316
          (.node 7249
            .empty
            .empty)
          .empty))
      (.node 7423
        (.node 7371
          (.node 7369
            .empty
            .empty)
          .empty)
        (.node 7441
          (.node 7424
            .empty
            .empty)
          .empty)))
    (.node 7481
      (.node 7458
        (.node 7456
          (.node 7448
            .empty
            .empty)
          .empty)
        (.node 7466
          (.node 7462
            .empty
            .empty)
          .empty))
      (.node 7496
        (.node 7493
          (.node 7487
            .empty
            .empty)
          .empty)
        (.node 7663
          (.node 7656
            .empty
            .empty)
          .empty)))))

private def tree5Part21 : LookupTree :=
  (.node 7959
  (.node 7744
    (.node 7696
      (.node 7684
        (.node 7681
          (.node 7672
            .empty
            .empty)
          .empty)
        (.node 7689
          (.node 7686
            .empty
            .empty)
          .empty))
      (.node 7712
        (.node 7709
          (.node 7708
            .empty
            .empty)
          .empty)
        (.node 7734
          (.node 7724
            .empty
            .empty)
          .empty)))
    (.node 7856
      (.node 7806
        (.node 7796
          (.node 7787
            .empty
            .empty)
          .empty)
        (.node 7839
          (.node 7808
            .empty
            .empty)
          .empty))
      (.node 7874
        (.node 7866
          (.node 7857
            .empty
            .empty)
          .empty)
        (.node 7936
          (.node 7921
            .empty
            .empty)
          .empty))))
  (.node 8069
    (.node 7992
      (.node 7974
        (.node 7968
          (.node 7961
            .empty
            .empty)
          .empty)
        (.node 7991
          (.node 7987
            .empty
            .empty)
          .empty))
      (.node 8056
        (.node 8031
          (.node 7999
            .empty
            .empty)
          .empty)
        (.node 8064
          (.node 8058
            .empty
            .empty)
          .empty)))
    (.node 8339
      (.node 8319
        (.node 8311
          (.node 8281
            .empty
            .empty)
          .empty)
        (.node 8336
          (.node 8324
            .empty
            .empty)
          .empty))
      (.node 8356
        (.node 8349
          (.node 8346
            .empty
            .empty)
          .empty)
        (.node 8367
          (.node 8363
            .empty
            .empty)
          .empty)))))

private def tree5Part22 : LookupTree :=
  (.node 8671
  (.node 8548
    (.node 8489
      (.node 8464
        (.node 8463
          (.node 8443
            .empty
            .empty)
          .empty)
        (.node 8474
          (.node 8469
            .empty
            .empty)
          .empty))
      (.node 8534
        (.node 8532
          (.node 8531
            .empty
            .empty)
          .empty)
        (.node 8542
          (.node 8537
            .empty
            .empty)
          .empty)))
    (.node 8596
      (.node 8574
        (.node 8572
          (.node 8564
            .empty
            .empty)
          .empty)
        (.node 8594
          (.node 8586
            .empty
            .empty)
          .empty))
      (.node 8624
        (.node 8607
          (.node 8606
            .empty
            .empty)
          .empty)
        (.node 8664
          (.node 8658
            .empty
            .empty)
          .empty))))
  (.node 8909
    (.node 8732
      (.node 8716
        (.node 8707
          (.node 8674
            .empty
            .empty)
          .empty)
        (.node 8731
          (.node 8719
            .empty
            .empty)
          .empty))
      (.node 8744
        (.node 8734
          (.node 8733
            .empty
            .empty)
          .empty)
        (.node 8908
          (.node 8907
            .empty
            .empty)
          .empty)))
    (.node 8974
      (.node 8949
        (.node 8921
          (.node 8911
            .empty
            .empty)
          .empty)
        (.node 8971
          (.node 8956
            .empty
            .empty)
          .empty))
      (.node 8997
        (.node 8987
          (.node 8986
            .empty
            .empty)
          .empty)
        (.node 9056
          (.node 9036
            .empty
            .empty)
          .empty)))))

private def tree5Part23 : LookupTree :=
  (.node 9361
  (.node 9216
    (.node 9192
      (.node 9096
        (.node 9064
          (.node 9063
            .empty
            .empty)
          .empty)
        (.node 9183
          (.node 9106
            .empty
            .empty)
          .empty))
      (.node 9209
        (.node 9207
          (.node 9194
            .empty
            .empty)
          .empty)
        (.node 9214
          (.node 9211
            .empty
            .empty)
          .empty)))
    (.node 9298
      (.node 9287
        (.node 9281
          (.node 9218
            .empty
            .empty)
          .empty)
        (.node 9296
          (.node 9289
            .empty
            .empty)
          .empty))
      (.node 9324
        (.node 9319
          (.node 9316
            .empty
            .empty)
          .empty)
        (.node 9348
          (.node 9346
            .empty
            .empty)
          .empty))))
  (.node 10216
    (.node 10166
      (.node 9369
        (.node 9366
          (.node 9364
            .empty
            .empty)
          .empty)
        (.node 10161
          (.node 10157
            .empty
            .empty)
          .empty))
      (.node 10206
        (.node 10199
          (.node 10186
            .empty
            .empty)
          .empty)
        (.node 10214
          (.node 10209
            .empty
            .empty)
          .empty)))
    (.node 10293
      (.node 10239
        (.node 10223
          (.node 10221
            .empty
            .empty)
          .empty)
        (.node 10248
          (.node 10241
            .empty
            .empty)
          .empty))
      (.node 10349
        (.node 10323
          (.node 10306
            .empty
            .empty)
          .empty)
        (.node 10358
          .empty
          .empty)))))

private def tree5Part24 : LookupTree :=
  (.node 11031
  (.node 10822
    (.node 10787
      (.node 10572
        (.node 10561
          (.node 10413
            .empty
            .empty)
          .empty)
        (.node 10596
          (.node 10588
            .empty
            .empty)
          .empty))
      (.node 10796
        (.node 10794
          (.node 10791
            .empty
            .empty)
          .empty)
        (.node 10812
          (.node 10798
            .empty
            .empty)
          .empty)))
    (.node 10859
      (.node 10838
        (.node 10836
          (.node 10831
            .empty
            .empty)
          .empty)
        (.node 10846
          (.node 10839
            .empty
            .empty)
          .empty))
      (.node 10949
        (.node 10918
          (.node 10869
            .empty
            .empty)
          .empty)
        (.node 10966
          (.node 10962
            .empty
            .empty)
          .empty))))
  (.node 11214
    (.node 11158
      (.node 11113
        (.node 11096
          (.node 11036
            .empty
            .empty)
          .empty)
        (.node 11119
          (.node 11114
            .empty
            .empty)
          .empty))
      (.node 11186
        (.node 11181
          (.node 11169
            .empty
            .empty)
          .empty)
        (.node 11211
          (.node 11208
            .empty
            .empty)
          .empty)))
    (.node 11449
      (.node 11431
        (.node 11249
          (.node 11236
            .empty
            .empty)
          .empty)
        (.node 11434
          (.node 11433
            .empty
            .empty)
          .empty))
      (.node 11482
        (.node 11472
          (.node 11461
            .empty
            .empty)
          .empty)
        (.node 11531
          (.node 11494
            .empty
            .empty)
          .empty)))))

private def tree5Part25 : LookupTree :=
  (.node 11836
  (.node 11724
    (.node 11621
      (.node 11581
        (.node 11557
          (.node 11548
            .empty
            .empty)
          .empty)
        (.node 11592
          (.node 11588
            .empty
            .empty)
          .empty))
      (.node 11698
        (.node 11686
          (.node 11664
            .empty
            .empty)
          .empty)
        (.node 11711
          (.node 11707
            .empty
            .empty)
          .empty)))
    (.node 11789
      (.node 11739
        (.node 11736
          (.node 11732
            .empty
            .empty)
          .empty)
        (.node 11781
          (.node 11743
            .empty
            .empty)
          .empty))
      (.node 11807
        (.node 11806
          (.node 11791
            .empty
            .empty)
          .empty)
        (.node 11819
          (.node 11809
            .empty
            .empty)
          .empty))))
  (.node 12156
    (.node 12031
      (.node 11862
        (.node 11847
          (.node 11846
            .empty
            .empty)
          .empty)
        (.node 11871
          (.node 11869
            .empty
            .empty)
          .empty))
      (.node 12086
        (.node 12082
          (.node 12056
            .empty
            .empty)
          .empty)
        (.node 12096
          (.node 12091
            .empty
            .empty)
          .empty)))
    (.node 12246
      (.node 12196
        (.node 12184
          (.node 12172
            .empty
            .empty)
          .empty)
        (.node 12239
          (.node 12231
            .empty
            .empty)
          .empty))
      (.node 12316
        (.node 12291
          (.node 12247
            .empty
            .empty)
          .empty)
        (.node 12331
          (.node 12321
            .empty
            .empty)
          .empty)))))

private def tree5Part26 : LookupTree :=
  (.node 13624
  (.node 13284
    (.node 12422
      (.node 12408
        (.node 12406
          (.node 12369
            .empty
            .empty)
          .empty)
        (.node 12417
          (.node 12412
            .empty
            .empty)
          .empty))
      (.node 12433
        (.node 12432
          (.node 12424
            .empty
            .empty)
          .empty)
        (.node 12487
          (.node 12472
            .empty
            .empty)
          .empty)))
    (.node 13464
      (.node 13299
        (.node 13294
          (.node 13289
            .empty
            .empty)
          .empty)
        (.node 13456
          (.node 13324
            .empty
            .empty)
          .empty))
      (.node 13546
        (.node 13541
          (.node 13494
            .empty
            .empty)
          .empty)
        (.node 13611
          (.node 13566
            .empty
            .empty)
          .empty))))
  (.node 14043
    (.node 13711
      (.node 13686
        (.node 13672
          (.node 13657
            .empty
            .empty)
          .empty)
        (.node 13699
          (.node 13689
            .empty
            .empty)
          .empty))
      (.node 13993
        (.node 13931
          (.node 13924
            .empty
            .empty)
          .empty)
        (.node 14039
          (.node 13998
            .empty
            .empty)
          .empty)))
    (.node 14186
      (.node 14094
        (.node 14071
          (.node 14046
            .empty
            .empty)
          .empty)
        (.node 14161
          (.node 14159
            .empty
            .empty)
          .empty))
      (.node 14218
        (.node 14194
          (.node 14193
            .empty
            .empty)
          .empty)
        (.node 14241
          (.node 14233
            .empty
            .empty)
          .empty)))))

private def tree5Part27 : LookupTree :=
  (.node 14699
  (.node 14338
    (.node 14293
      (.node 14249
        (.node 14248
          (.node 14246
            .empty
            .empty)
          .empty)
        (.node 14292
          (.node 14291
            .empty
            .empty)
          .empty))
      (.node 14312
        (.node 14306
          (.node 14296
            .empty
            .empty)
          .empty)
        (.node 14337
          (.node 14318
            .empty
            .empty)
          .empty)))
    (.node 14608
      (.node 14533
        (.node 14366
          (.node 14349
            .empty
            .empty)
          .empty)
        (.node 14572
          (.node 14547
            .empty
            .empty)
          .empty))
      (.node 14669
        (.node 14621
          (.node 14616
            .empty
            .empty)
          .empty)
        (.node 14684
          (.node 14682
            .empty
            .empty)
          .empty))))
  (.node 14914
    (.node 14744
      (.node 14716
        (.node 14711
          (.node 14709
            .empty
            .empty)
          .empty)
        (.node 14732
          (.node 14721
            .empty
            .empty)
          .empty))
      (.node 14869
        (.node 14844
          (.node 14806
            .empty
            .empty)
          .empty)
        (.node 14874
          (.node 14872
            .empty
            .empty)
          .empty)))
    (.node 14956
      (.node 14919
        (.node 14918
          (.node 14917
            .empty
            .empty)
          .empty)
        (.node 14944
          (.node 14921
            .empty
            .empty)
          .empty))
      (.node 14991
        (.node 14962
          (.node 14958
            .empty
            .empty)
          .empty)
        (.node 15156
          .empty
          .empty)))))

private def tree5Part28 : LookupTree :=
  (.node 15581
  (.node 15339
    (.node 15281
      (.node 15191
        (.node 15188
          (.node 15172
            .empty
            .empty)
          .empty)
        (.node 15217
          (.node 15216
            .empty
            .empty)
          .empty))
      (.node 15312
        (.node 15311
          (.node 15289
            .empty
            .empty)
          .empty)
        (.node 15323
          (.node 15313
            .empty
            .empty)
          .empty)))
    (.node 15437
      (.node 15356
        (.node 15348
          (.node 15346
            .empty
            .empty)
          .empty)
        (.node 15419
          (.node 15411
            .empty
            .empty)
          .empty))
      (.node 15537
        (.node 15469
          (.node 15464
            .empty
            .empty)
          .empty)
        (.node 15563
          (.node 15561
            .empty
            .empty)
          .empty))))
  (.node 19682
    (.node 15614
      (.node 15594
        (.node 15593
          (.node 15589
            .empty
            .empty)
          .empty)
        (.node 15609
          (.node 15607
            .empty
            .empty)
          .empty))
      (.node 15621
        (.node 15617
          (.node 15616
            .empty
            .empty)
          .empty)
        (.node 19611
          (.node 19567
            .empty
            .empty)
          .empty)))
    (.node 19816
      (.node 19719
        (.node 19696
          (.node 19683
            .empty
            .empty)
          .empty)
        (.node 19808
          (.node 19792
            .empty
            .empty)
          .empty))
      (.node 20413
        (.node 20347
          (.node 20292
            .empty
            .empty)
          .empty)
        (.node 20439
          (.node 20436
            .empty
            .empty)
          .empty)))))

private def tree5Part29 : LookupTree :=
  (.node 23483
  (.node 21831
    (.node 21192
      (.node 20859
        (.node 20846
          (.node 20586
            .empty
            .empty)
          .empty)
        (.node 21099
          (.node 20874
            .empty
            .empty)
          .empty))
      (.node 21596
        (.node 21536
          (.node 21461
            .empty
            .empty)
          .empty)
        (.node 21781
          (.node 21694
            .empty
            .empty)
          .empty)))
    (.node 23034
      (.node 22911
        (.node 22834
          (.node 22807
            .empty
            .empty)
          .empty)
        (.node 22932
          (.node 22919
            .empty
            .empty)
          .empty))
      (.node 23296
        (.node 23291
          (.node 23086
            .empty
            .empty)
          .empty)
        (.node 23372
          (.node 23349
            .empty
            .empty)
          .empty))))
  (.node 24546
    (.node 24162
      (.node 23983
        (.node 23666
          (.node 23612
            .empty
            .empty)
          .empty)
        (.node 24111
          (.node 23992
            .empty
            .empty)
          .empty))
      (.node 24311
        (.node 24297
          (.node 24186
            .empty
            .empty)
          .empty)
        (.node 24336
          (.node 24331
            .empty
            .empty)
          .empty)))
    (.node 24906
      (.node 24833
        (.node 24747
          (.node 24716
            .empty
            .empty)
          .empty)
        (.node 24869
          (.node 24868
            .empty
            .empty)
          .empty))
      (.node 24936
        (.node 24931
          (.node 24918
            .empty
            .empty)
          .empty)
        (.node 24961
          .empty
          .empty)))))

private def tree5Part30 : LookupTree :=
  (.node 27122
  (.node 26534
    (.node 26074
      (.node 25921
        (.node 25847
          (.node 25818
            .empty
            .empty)
          .empty)
        (.node 26061
          (.node 26056
            .empty
            .empty)
          .empty))
      (.node 26408
        (.node 26244
          (.node 26217
            .empty
            .empty)
          .empty)
        (.node 26496
          (.node 26467
            .empty
            .empty)
          .empty)))
    (.node 26798
      (.node 26724
        (.node 26668
          (.node 26569
            .empty
            .empty)
          .empty)
        (.node 26744
          (.node 26736
            .empty
            .empty)
          .empty))
      (.node 27081
        (.node 26848
          (.node 26836
            .empty
            .empty)
          .empty)
        (.node 27111
          (.node 27086
            .empty
            .empty)
          .empty))))
  (.node 27841
    (.node 27337
      (.node 27171
        (.node 27159
          (.node 27124
            .empty
            .empty)
          .empty)
        (.node 27249
          (.node 27187
            .empty
            .empty)
          .empty))
      (.node 27697
        (.node 27364
          (.node 27344
            .empty
            .empty)
          .empty)
        (.node 27816
          (.node 27788
            .empty
            .empty)
          .empty)))
    (.node 27966
      (.node 27911
        (.node 27869
          (.node 27868
            .empty
            .empty)
          .empty)
        (.node 27961
          (.node 27932
            .empty
            .empty)
          .empty))
      (.node 28041
        (.node 28037
          (.node 28036
            .empty
            .empty)
          .empty)
        (.node 28059
          (.node 28056
            .empty
            .empty)
          .empty)))))

private def tree5Part31 : LookupTree :=
  (.node 35344
  (.node 29584
    (.node 29286
      (.node 28121
        (.node 28089
          (.node 28084
            .empty
            .empty)
          .empty)
        (.node 29241
          (.node 28921
            .empty
            .empty)
          .empty))
      (.node 29339
        (.node 29337
          (.node 29296
            .empty
            .empty)
          .empty)
        (.node 29367
          (.node 29341
            .empty
            .empty)
          .empty)))
    (.node 30492
      (.node 29863
        (.node 29741
          (.node 29683
            .empty
            .empty)
          .empty)
        (.node 30442
          (.node 29908
            .empty
            .empty)
          .empty))
      (.node 30856
        (.node 30599
          (.node 30571
            .empty
            .empty)
          .empty)
        (.node 35319
          (.node 30931
            .empty
            .empty)
          .empty))))
  (.node 36456
    (.node 35946
      (.node 35842
        (.node 35619
          (.node 35556
            .empty
            .empty)
          .empty)
        (.node 35931
          (.node 35848
            .empty
            .empty)
          .empty))
      (.node 36123
        (.node 36084
          (.node 35948
            .empty
            .empty)
          .empty)
        (.node 36411
          (.node 36156
            .empty
            .empty)
          .empty)))
    (.node 37033
      (.node 36847
        (.node 36499
          (.node 36481
            .empty
            .empty)
          .empty)
        (.node 36866
          (.node 36864
            .empty
            .empty)
          .empty))
      (.node 37184
        (.node 37099
          (.node 37072
            .empty
            .empty)
          .empty)
        (.node 37249
          .empty
          .empty)))))

private def tree5Part32 : LookupTree :=
  (.node 39706
  (.node 38481
    (.node 38311
      (.node 37437
        (.node 37372
          (.node 37306
            .empty
            .empty)
          .empty)
        (.node 37459
          (.node 37441
            .empty
            .empty)
          .empty))
      (.node 38416
        (.node 38342
          (.node 38336
            .empty
            .empty)
          .empty)
        (.node 38463
          (.node 38441
            .empty
            .empty)
          .empty)))
    (.node 39183
      (.node 39031
        (.node 38559
          (.node 38531
            .empty
            .empty)
          .empty)
        (.node 39181
          (.node 39108
            .empty
            .empty)
          .empty))
      (.node 39536
        (.node 39214
          (.node 39188
            .empty
            .empty)
          .empty)
        (.node 39589
          (.node 39586
            .empty
            .empty)
          .empty))))
  (.node 40356
    (.node 39991
      (.node 39792
        (.node 39738
          (.node 39711
            .empty
            .empty)
          .empty)
        (.node 39916
          (.node 39908
            .empty
            .empty)
          .empty))
      (.node 40221
        (.node 40198
          (.node 40186
            .empty
            .empty)
          .empty)
        (.node 40297
          (.node 40231
            .empty
            .empty)
          .empty)))
    (.node 41684
      (.node 41411
        (.node 40456
          (.node 40371
            .empty
            .empty)
          .empty)
        (.node 41623
          (.node 41546
            .empty
            .empty)
          .empty))
      (.node 41791
        (.node 41781
          (.node 41686
            .empty
            .empty)
          .empty)
        (.node 42071
          (.node 41868
            .empty
            .empty)
          .empty)))))

private def tree5Part33 : LookupTree :=
  (.node 43581
  (.node 42849
    (.node 42436
      (.node 42218
        (.node 42166
          (.node 42114
            .empty
            .empty)
          .empty)
        (.node 42421
          (.node 42407
            .empty
            .empty)
          .empty))
      (.node 42711
        (.node 42674
          (.node 42657
            .empty
            .empty)
          .empty)
        (.node 42786
          (.node 42731
            .empty
            .empty)
          .empty)))
    (.node 43286
      (.node 42998
        (.node 42986
          (.node 42982
            .empty
            .empty)
          .empty)
        (.node 43106
          (.node 43086
            .empty
            .empty)
          .empty))
      (.node 43543
        (.node 43417
          (.node 43339
            .empty
            .empty)
          .empty)
        (.node 43569
          (.node 43568
            .empty
            .empty)
          .empty))))
  (.node 44838
    (.node 44736
      (.node 44666
        (.node 43744
          (.node 43681
            .empty
            .empty)
          .empty)
        (.node 44724
          (.node 44681
            .empty
            .empty)
          .empty))
      (.node 44797
        (.node 44784
          (.node 44743
            .empty
            .empty)
          .empty)
        (.node 44832
          (.node 44819
            .empty
            .empty)
          .empty)))
    (.node 45221
      (.node 44944
        (.node 44869
          (.node 44842
            .empty
            .empty)
          .empty)
        (.node 44987
          (.node 44973
            .empty
            .empty)
          .empty))
      (.node 45434
        (.node 45371
          (.node 45369
            .empty
            .empty)
          .empty)
        (.node 45796
          (.node 45448
            .empty
            .empty)
          .empty)))))

private def tree5Part34 : LookupTree :=
  (.node 51719
  (.node 46733
    (.node 46067
      (.node 45937
        (.node 45906
          (.node 45846
            .empty
            .empty)
          .empty)
        (.node 45981
          (.node 45944
            .empty
            .empty)
          .empty))
      (.node 46449
        (.node 46181
          (.node 46116
            .empty
            .empty)
          .empty)
        (.node 46656
          (.node 46469
            .empty
            .empty)
          .empty)))
    (.node 50968
      (.node 46788
        (.node 46741
          (.node 46737
            .empty
            .empty)
          .empty)
        (.node 50911
          (.node 46866
            .empty
            .empty)
          .empty))
      (.node 51214
        (.node 51062
          (.node 50996
            .empty
            .empty)
          .empty)
        (.node 51709
          (.node 51681
            .empty
            .empty)
          .empty))))
  (.node 54157
    (.node 52681
      (.node 52214
        (.node 51841
          (.node 51721
            .empty
            .empty)
          .empty)
        (.node 52491
          (.node 52481
            .empty
            .empty)
          .empty))
      (.node 53968
        (.node 53939
          (.node 52742
            .empty
            .empty)
          .empty)
        (.node 54111
          (.node 54084
            .empty
            .empty)
          .empty)))
    (.node 54714
      (.node 54349
        (.node 54317
          (.node 54289
            .empty
            .empty)
          .empty)
        (.node 54712
          (.node 54589
            .empty
            .empty)
          .empty))
      (.node 54962
        (.node 54781
          (.node 54731
            .empty
            .empty)
          .empty)
        (.node 54994
          (.node 54989
            .empty
            .empty)
          .empty)))))

private def tree5Part35 : LookupTree :=
  (.node 58486
  (.node 57438
    (.node 56093
      (.node 55856
        (.node 55589
          (.node 55546
            .empty
            .empty)
          .empty)
        (.node 56041
          (.node 55989
            .empty
            .empty)
          .empty))
      (.node 57063
        (.node 56169
          (.node 56112
            .empty
            .empty)
          .empty)
        (.node 57156
          (.node 57121
            .empty
            .empty)
          .empty)))
    (.node 57961
      (.node 57814
        (.node 57691
          (.node 57656
            .empty
            .empty)
          .empty)
        (.node 57948
          (.node 57866
            .empty
            .empty)
          .empty))
      (.node 58061
        (.node 58049
          (.node 58041
            .empty
            .empty)
          .empty)
        (.node 58342
          (.node 58108
            .empty
            .empty)
          .empty))))
  (.node 60186
    (.node 58986
      (.node 58919
        (.node 58718
          (.node 58668
            .empty
            .empty)
          .empty)
        (.node 58948
          (.node 58922
            .empty
            .empty)
          .empty))
      (.node 59186
        (.node 59049
          (.node 58989
            .empty
            .empty)
          .empty)
        (.node 59298
          (.node 59287
            .empty
            .empty)
          .empty)))
    (.node 61114
      (.node 60936
        (.node 60561
          (.node 60368
            .empty
            .empty)
          .empty)
        (.node 61088
          (.node 60949
            .empty
            .empty)
          .empty))
      (.node 61546
        (.node 61544
          (.node 61474
            .empty
            .empty)
          .empty)
        (.node 61663
          .empty
          .empty)))))

private def tree5Part36 : LookupTree :=
  (.node 68369
  (.node 66448
    (.node 62233
      (.node 62049
        (.node 62037
          (.node 61841
            .empty
            .empty)
          .empty)
        (.node 62117
          (.node 62099
            .empty
            .empty)
          .empty))
      (.node 62449
        (.node 62362
          (.node 62336
            .empty
            .empty)
          .empty)
        (.node 66431
          (.node 66414
            .empty
            .empty)
          .empty)))
    (.node 67697
      (.node 67046
        (.node 66692
          (.node 66549
            .empty
            .empty)
          .empty)
        (.node 67291
          (.node 67072
            .empty
            .empty)
          .empty))
      (.node 68071
        (.node 67934
          (.node 67913
            .empty
            .empty)
          .empty)
        (.node 68346
          (.node 68319
            .empty
            .empty)
          .empty))))
  (.node 70342
    (.node 69909
      (.node 69719
        (.node 68532
          (.node 68459
            .empty
            .empty)
          .empty)
        (.node 69846
          (.node 69781
            .empty
            .empty)
          .empty))
      (.node 70239
        (.node 69998
          (.node 69964
            .empty
            .empty)
          .empty)
        (.node 70339
          (.node 70312
            .empty
            .empty)
          .empty)))
    (.node 71596
      (.node 70846
        (.node 70471
          (.node 70469
            .empty
            .empty)
          .empty)
        (.node 71546
          (.node 71437
            .empty
            .empty)
          .empty))
      (.node 71808
        (.node 71706
          (.node 71699
            .empty
            .empty)
          .empty)
        (.node 72847
          (.node 72796
            .empty
            .empty)
          .empty)))))

private def tree5Part37 : LookupTree :=
  (.node 76046
  (.node 74297
    (.node 73624
      (.node 73446
        (.node 73406
          (.node 72962
            .empty
            .empty)
          .empty)
        (.node 73546
          (.node 73457
            .empty
            .empty)
          .empty))
      (.node 73959
        (.node 73946
          (.node 73932
            .empty
            .empty)
          .empty)
        (.node 74123
          (.node 74098
            .empty
            .empty)
          .empty)))
    (.node 74831
      (.node 74713
        (.node 74564
          (.node 74341
            .empty
            .empty)
          .empty)
        (.node 74793
          (.node 74721
            .empty
            .empty)
          .empty))
      (.node 75814
        (.node 74946
          (.node 74836
            .empty
            .empty)
          .empty)
        (.node 75949
          (.node 75821
            .empty
            .empty)
          .empty))))
  (.node 77294
    (.node 76721
      (.node 76496
        (.node 76187
          (.node 76086
            .empty
            .empty)
          .empty)
        (.node 76696
          (.node 76533
            .empty
            .empty)
          .empty))
      (.node 76868
        (.node 76817
          (.node 76816
            .empty
            .empty)
          .empty)
        (.node 77194
          (.node 77169
            .empty
            .empty)
          .empty)))
    (.node 77973
      (.node 77731
        (.node 77466
          (.node 77411
            .empty
            .empty)
          .empty)
        (.node 77939
          (.node 77786
            .empty
            .empty)
          .empty))
      (.node 97968
        (.node 78064
          (.node 78049
            .empty
            .empty)
          .empty)
        (.node 98596
          (.node 97969
            .empty
            .empty)
          .empty)))))

private def tree5Part38 : LookupTree :=
  (.node 114071
  (.node 104156
    (.node 100807
      (.node 99856
        (.node 99359
          (.node 99342
            .empty
            .empty)
          .empty)
        (.node 99962
          (.node 99868
            .empty
            .empty)
          .empty))
      (.node 102319
        (.node 102184
          (.node 101124
            .empty
            .empty)
          .empty)
        (.node 103084
          (.node 103041
            .empty
            .empty)
          .empty)))
    (.node 107791
      (.node 104748
        (.node 104336
          (.node 104174
            .empty
            .empty)
          .empty)
        (.node 107099
          (.node 107031
            .empty
            .empty)
          .empty))
      (.node 109196
        (.node 109117
          (.node 108971
            .empty
            .empty)
          .empty)
        (.node 113569
          (.node 113299
            .empty
            .empty)
          .empty))))
  (.node 117961
    (.node 116472
      (.node 114831
        (.node 114341
          (.node 114244
            .empty
            .empty)
          .empty)
        (.node 115434
          (.node 114921
            .empty
            .empty)
          .empty))
      (.node 117037
        (.node 116839
          (.node 116711
            .empty
            .empty)
          .empty)
        (.node 117356
          (.node 117161
            .empty
            .empty)
          .empty)))
    (.node 121611
      (.node 118662
        (.node 118572
          (.node 118336
            .empty
            .empty)
          .empty)
        (.node 120409
          (.node 119716
            .empty
            .empty)
          .empty))
      (.node 122924
        (.node 121716
          (.node 121624
            .empty
            .empty)
          .empty)
        (.node 123296
          (.node 123061
            .empty
            .empty)
          .empty)))))

private def tree5Part39 : LookupTree :=
  (.node 135424
  (.node 130973
    (.node 129197
      (.node 124121
        (.node 123491
          (.node 123356
            .empty
            .empty)
          .empty)
        (.node 124846
          (.node 124181
            .empty
            .empty)
          .empty))
      (.node 130233
        (.node 130163
          (.node 130156
            .empty
            .empty)
          .empty)
        (.node 130321
          (.node 130292
            .empty
            .empty)
          .empty)))
    (.node 132861
      (.node 132364
        (.node 132312
          (.node 131044
            .empty
            .empty)
          .empty)
        (.node 132721
          (.node 132496
            .empty
            .empty)
          .empty))
      (.node 133658
        (.node 133046
          (.node 132912
            .empty
            .empty)
          .empty)
        (.node 135312
          (.node 133956
            .empty
            .empty)
          .empty))))
  (.node 139946
    (.node 139099
      (.node 137421
        (.node 137121
          (.node 136161
            .empty
            .empty)
          .empty)
        (.node 138969
          (.node 138936
            .empty
            .empty)
          .empty))
      (.node 139816
        (.node 139314
          (.node 139121
            .empty
            .empty)
          .empty)
        (.node 139833
          (.node 139822
            .empty
            .empty)
          .empty)))
    (.node 147956
      (.node 140571
        (.node 140364
          (.node 139992
            .empty
            .empty)
          .empty)
        (.node 145541
          (.node 145242
            .empty
            .empty)
          .empty))
      (.node 148541
        (.node 148494
          (.node 148372
            .empty
            .empty)
          .empty)
        (.node 148563
          .empty
          .empty)))))

private def tree5Part40 : LookupTree :=
  (.node 182341
  (.node 176443
    (.node 151784
      (.node 151239
        (.node 151184
          (.node 149187
            .empty
            .empty)
          .empty)
        (.node 151496
          (.node 151461
            .empty
            .empty)
          .empty))
      (.node 155831
        (.node 155183
          (.node 153921
            .empty
            .empty)
          .empty)
        (.node 176442
          (.node 155916
            .empty
            .empty)
          .empty)))
    (.node 180244
      (.node 177993
        (.node 177731
          (.node 177241
            .empty
            .empty)
          .empty)
        (.node 180196
          (.node 179369
            .empty
            .empty)
          .empty))
      (.node 180874
        (.node 180583
          (.node 180348
            .empty
            .empty)
          .empty)
        (.node 182089
          (.node 182043
            .empty
            .empty)
          .empty))))
  (.node 186624
    (.node 185592
      (.node 184197
        (.node 183481
          (.node 183292
            .empty
            .empty)
          .empty)
        (.node 185457
          (.node 184319
            .empty
            .empty)
          .empty))
      (.node 186113
        (.node 185831
          (.node 185782
            .empty
            .empty)
          .empty)
        (.node 186563
          (.node 186546
            .empty
            .empty)
          .empty)))
    (.node 187489
      (.node 187306
        (.node 187188
          (.node 186863
            .empty
            .empty)
          .empty)
        (.node 187471
          (.node 187439
            .empty
            .empty)
          .empty))
      (.node 192288
        (.node 192063
          (.node 191844
            .empty
            .empty)
          .empty)
        (.node 192721
          (.node 192711
            .empty
            .empty)
          .empty)))))

private def tree5Part41 : LookupTree :=
  (.node 202372
  (.node 198106
    (.node 195492
      (.node 195416
        (.node 194972
          (.node 193424
            .empty
            .empty)
          .empty)
        (.node 195491
          (.node 195489
            .empty
            .empty)
          .empty))
      (.node 196612
        (.node 196249
          (.node 196031
            .empty
            .empty)
          .empty)
        (.node 196732
          (.node 196692
            .empty
            .empty)
          .empty)))
    (.node 199809
      (.node 199074
        (.node 198916
          (.node 198361
            .empty
            .empty)
          .empty)
        (.node 199789
          (.node 199673
            .empty
            .empty)
          .empty))
      (.node 201206
        (.node 200944
          (.node 199921
            .empty
            .empty)
          .empty)
        (.node 202211
          (.node 202061
            .empty
            .empty)
          .empty))))
  (.node 213659
    (.node 209186
      (.node 207724
        (.node 207319
          (.node 202464
            .empty
            .empty)
          .empty)
        (.node 209166
          (.node 207936
            .empty
            .empty)
          .empty))
      (.node 211563
        (.node 211182
          (.node 210938
            .empty
            .empty)
          .empty)
        (.node 213444
          (.node 213296
            .empty
            .empty)
          .empty)))
    (.node 214999
      (.node 214369
        (.node 213944
          (.node 213711
            .empty
            .empty)
          .empty)
        (.node 214784
          (.node 214742
            .empty
            .empty)
          .empty))
      (.node 217031
        (.node 215586
          (.node 215296
            .empty
            .empty)
          .empty)
        (.node 217156
          (.node 217096
            .empty
            .empty)
          .empty)))))

private def tree5Part42 : LookupTree :=
  (.node 228936
  (.node 224069
    (.node 218711
      (.node 217912
        (.node 217714
          (.node 217421
            .empty
            .empty)
          .empty)
        (.node 218533
          (.node 218089
            .empty
            .empty)
          .empty))
      (.node 223091
        (.node 223068
          (.node 222784
            .empty
            .empty)
          .empty)
        (.node 223987
          (.node 223444
            .empty
            .empty)
          .empty)))
    (.node 226714
      (.node 224982
        (.node 224231
          (.node 224074
            .empty
            .empty)
          .empty)
        (.node 226536
          (.node 225946
            .empty
            .empty)
          .empty))
      (.node 227296
        (.node 226848
          (.node 226839
            .empty
            .empty)
          .empty)
        (.node 227857
          (.node 227783
            .empty
            .empty)
          .empty))))
  (.node 254534
    (.node 232991
      (.node 231039
        (.node 230781
          (.node 228993
            .empty
            .empty)
          .empty)
        (.node 232338
          (.node 232324
            .empty
            .empty)
          .empty))
      (.node 233932
        (.node 233289
          (.node 233084
            .empty
            .empty)
          .empty)
        (.node 254294
          (.node 234082
            .empty
            .empty)
          .empty)))
    (.node 260844
      (.node 257668
        (.node 257122
          (.node 254596
            .empty
            .empty)
          .empty)
        (.node 260181
          (.node 257749
            .empty
            .empty)
          .empty))
      (.node 264094
        (.node 263664
          (.node 262361
            .empty
            .empty)
          .empty)
        (.node 264911
          (.node 264208
            .empty
            .empty)
          .empty)))))

private def tree5Part43 : LookupTree :=
  (.node 287296
  (.node 274969
    (.node 270589
      (.node 269834
        (.node 269689
          (.node 265474
            .empty
            .empty)
          .empty)
        (.node 269956
          (.node 269924
            .empty
            .empty)
          .empty))
      (.node 272939
        (.node 271861
          (.node 271686
            .empty
            .empty)
          .empty)
        (.node 274744
          (.node 273413
            .empty
            .empty)
          .empty)))
    (.node 279866
      (.node 277319
        (.node 277311
          (.node 275924
            .empty
            .empty)
          .empty)
        (.node 279534
          (.node 279284
            .empty
            .empty)
          .empty))
      (.node 285961
        (.node 285156
          (.node 280406
            .empty
            .empty)
          .empty)
        (.node 287216
          (.node 286681
            .empty
            .empty)
          .empty))))
  (.node 292909
    (.node 290348
      (.node 288546
        (.node 288369
          (.node 287336
            .empty
            .empty)
          .empty)
        (.node 289797
          (.node 289071
            .empty
            .empty)
          .empty))
      (.node 292172
        (.node 292098
          (.node 291624
            .empty
            .empty)
          .empty)
        (.node 292681
          (.node 292356
            .empty
            .empty)
          .empty)))
    (.node 295321
      (.node 294533
        (.node 293663
          (.node 292997
            .empty
            .empty)
          .empty)
        (.node 295188
          (.node 294849
            .empty
            .empty)
          .empty))
      (.node 295616
        (.node 295457
          (.node 295346
            .empty
            .empty)
          .empty)
        (.node 295936
          .empty
          .empty)))))

private def tree5Part44 : LookupTree :=
  (.node 335811
  (.node 308612
    (.node 305471
      (.node 296807
        (.node 296611
          (.node 296421
            .empty
            .empty)
          .empty)
        (.node 304916
          (.node 302682
            .empty
            .empty)
          .empty))
      (.node 307192
        (.node 306181
          (.node 305869
            .empty
            .empty)
          .empty)
        (.node 307422
          (.node 307231
            .empty
            .empty)
          .empty)))
    (.node 310498
      (.node 309114
        (.node 309094
          (.node 309091
            .empty
            .empty)
          .empty)
        (.node 310249
          (.node 309296
            .empty
            .empty)
          .empty))
      (.node 311794
        (.node 311239
          (.node 310869
            .empty
            .empty)
          .empty)
        (.node 334156
          (.node 312481
            .empty
            .empty)
          .empty))))
  (.node 349949
    (.node 343114
      (.node 339749
        (.node 338724
          (.node 337339
            .empty
            .empty)
          .empty)
        (.node 342857
          (.node 341596
            .empty
            .empty)
          .empty))
      (.node 349111
        (.node 348906
          (.node 347734
            .empty
            .empty)
          .empty)
        (.node 349339
          (.node 349281
            .empty
            .empty)
          .empty)))
    (.node 355806
      (.node 352936
        (.node 352836
          (.node 351616
            .empty
            .empty)
          .empty)
        (.node 355216
          (.node 354824
            .empty
            .empty)
          .empty))
      (.node 357317
        (.node 355823
          (.node 355811
            .empty
            .empty)
          .empty)
        (.node 357788
          (.node 357457
            .empty
            .empty)
          .empty)))))

private def tree5Part45 : LookupTree :=
  (.node 383708
  (.node 371856
    (.node 367311
      (.node 365571
        (.node 364336
          (.node 358686
            .empty
            .empty)
          .empty)
        (.node 367236
          (.node 366558
            .empty
            .empty)
          .empty))
      (.node 370413
        (.node 369664
          (.node 368449
            .empty
            .empty)
          .empty)
        (.node 371789
          (.node 371532
            .empty
            .empty)
          .empty)))
    (.node 379919
      (.node 373321
        (.node 372821
          (.node 371863
            .empty
            .empty)
          .empty)
        (.node 379539
          (.node 374544
            .empty
            .empty)
          .empty))
      (.node 382783
        (.node 382359
          (.node 380284
            .empty
            .empty)
          .empty)
        (.node 383107
          (.node 382859
            .empty
            .empty)
          .empty))))
  (.node 495491
    (.node 389969
      (.node 386706
        (.node 386669
          (.node 384036
            .empty
            .empty)
          .empty)
        (.node 389368
          (.node 389314
            .empty
            .empty)
          .empty))
      (.node 489174
        (.node 489164
          (.node 389996
            .empty
            .empty)
          .empty)
        (.node 494682
          (.node 491549
            .empty
            .empty)
          .empty)))
    (.node 508117
      (.node 504608
        (.node 499124
          (.node 495999
            .empty
            .empty)
          .empty)
        (.node 507912
          (.node 507308
            .empty
            .empty)
          .empty))
      (.node 522856
        (.node 514811
          (.node 511872
            .empty
            .empty)
          .empty)
        (.node 527419
          .empty
          .empty)))))

private def tree5Part46 : LookupTree :=
  (.node 667044
  (.node 615346
    (.node 584322
      (.node 573047
        (.node 566436
          (.node 542056
            .empty
            .empty)
          .empty)
        (.node 576161
          (.node 573344
            .empty
            .empty)
          .empty))
      (.node 601046
        (.node 586216
          (.node 586121
            .empty
            .empty)
          .empty)
        (.node 607816
          (.node 606181
            .empty
            .empty)
          .empty)))
    (.node 652469
      (.node 624621
        (.node 621096
          (.node 617796
            .empty
            .empty)
          .empty)
        (.node 649231
          (.node 645481
            .empty
            .empty)
          .empty))
      (.node 660948
        (.node 656089
          (.node 652661
            .empty
            .empty)
          .empty)
        (.node 666737
          (.node 660969
            .empty
            .empty)
          .empty))))
  (.node 698991
    (.node 683406
      (.node 676237
        (.node 668686
          (.node 667489
            .empty
            .empty)
          .empty)
        (.node 682459
          (.node 680562
            .empty
            .empty)
          .empty))
      (.node 695289
        (.node 692224
          (.node 683714
            .empty
            .empty)
          .empty)
        (.node 696624
          (.node 696557
            .empty
            .empty)
          .empty)))
    (.node 746496
      (.node 724837
        (.node 703032
          (.node 702217
            .empty
            .empty)
          .empty)
        (.node 741612
          (.node 732736
            .empty
            .empty)
          .empty))
      (.node 762421
        (.node 759059
          (.node 755413
            .empty
            .empty)
          .empty)
        (.node 773111
          (.node 764086
            .empty
            .empty)
          .empty)))))

private def tree5Part47 : LookupTree :=
  (.node 973711
  (.node 896809
    (.node 885919
      (.node 881194
        (.node 881066
          (.node 781124
            .empty
            .empty)
          .empty)
        (.node 885481
          (.node 882322
            .empty
            .empty)
          .empty))
      (.node 894916
        (.node 890547
          (.node 889249
            .empty
            .empty)
          .empty)
        (.node 896218
          (.node 896186
            .empty
            .empty)
          .empty)))
    (.node 933119
      (.node 921074
        (.node 914936
          (.node 901594
            .empty
            .empty)
          .empty)
        (.node 929296
          (.node 927369
            .empty
            .empty)
          .empty))
      (.node 958686
        (.node 957831
          (.node 935811
            .empty
            .empty)
          .empty)
        (.node 964324
          (.node 961234
            .empty
            .empty)
          .empty))))
  (.node 1014946
    (.node 998711
      (.node 978121
        (.node 977409
          (.node 974169
            .empty
            .empty)
          .empty)
        (.node 992494
          (.node 982081
            .empty
            .empty)
          .empty))
      (.node 1005492
        (.node 999072
          (.node 998956
            .empty
            .empty)
          .empty)
        (.node 1010546
          (.node 1008694
            .empty
            .empty)
          .empty)))
    (.node 1057788
      (.node 1046541
        (.node 1045342
          (.node 1039908
            .empty
            .empty)
          .empty)
        (.node 1051106
          (.node 1050836
            .empty
            .empty)
          .empty))
      (.node 1068343
        (.node 1066613
          (.node 1057938
            .empty
            .empty)
          .empty)
        (.node 1069594
          .empty
          .empty)))))

private def tree5Part48 : LookupTree :=
  (.node 1273659
  (.node 1123532
    (.node 1086681
      (.node 1077444
        (.node 1074046
          (.node 1073296
            .empty
            .empty)
          .empty)
        (.node 1085371
          (.node 1084314
            .empty
            .empty)
          .empty))
      (.node 1117739
        (.node 1117693
          (.node 1089936
            .empty
            .empty)
          .empty)
        (.node 1121481
          (.node 1121443
            .empty
            .empty)
          .empty)))
    (.node 1164836
      (.node 1139066
        (.node 1124716
          (.node 1124613
            .empty
            .empty)
          .empty)
        (.node 1152936
          (.node 1149184
            .empty
            .empty)
          .empty))
      (.node 1170787
        (.node 1168571
          (.node 1168561
            .empty
            .empty)
          .empty)
        (.node 1273486
          (.node 1273281
            .empty
            .empty)
          .empty))))
  (.node 1371241
    (.node 1290363
      (.node 1280594
        (.node 1277784
          (.node 1274994
            .empty
            .empty)
          .empty)
        (.node 1287337
          (.node 1280921
            .empty
            .empty)
          .empty))
      (.node 1328089
        (.node 1311056
          (.node 1303039
            .empty
            .empty)
          .empty)
        (.node 1366561
          (.node 1357416
            .empty
            .empty)
          .empty)))
    (.node 1430416
      (.node 1379873
        (.node 1379563
          (.node 1373038
            .empty
            .empty)
          .empty)
        (.node 1429117
          (.node 1405806
            .empty
            .empty)
          .empty))
      (.node 1437458
        (.node 1437356
          (.node 1432809
            .empty
            .empty)
          .empty)
        (.node 1443296
          (.node 1443086
            .empty
            .empty)
          .empty)))))

private def tree5Part49 : LookupTree :=
  (.node 1541416
  (.node 1503932
    (.node 1468466
      (.node 1461441
        (.node 1461107
          (.node 1459241
            .empty
            .empty)
          .empty)
        (.node 1463361
          (.node 1461599
            .empty
            .empty)
          .empty))
      (.node 1477056
        (.node 1476809
          (.node 1472861
            .empty
            .empty)
          .empty)
        (.node 1479336
          (.node 1477496
            .empty
            .empty)
          .empty)))
    (.node 1520289
      (.node 1510283
        (.node 1508411
          (.node 1505781
            .empty
            .empty)
          .empty)
        (.node 1514221
          (.node 1510931
            .empty
            .empty)
          .empty))
      (.node 1529786
        (.node 1527696
          (.node 1520599
            .empty
            .empty)
          .empty)
        (.node 1537073
          (.node 1530169
            .empty
            .empty)
          .empty))))
  (.node 1717299
    (.node 1692421
      (.node 1562083
        (.node 1558294
          (.node 1546621
            .empty
            .empty)
          .empty)
        (.node 1668541
          (.node 1664546
            .empty
            .empty)
          .empty))
      (.node 1701591
        (.node 1695966
          (.node 1692714
            .empty
            .empty)
          .empty)
        (.node 1713546
          (.node 1710189
            .empty
            .empty)
          .empty)))
    (.node 1755806
      (.node 1749199
        (.node 1739294
          (.node 1739166
            .empty
            .empty)
          .empty)
        (.node 1755471
          (.node 1755196
            .empty
            .empty)
          .empty))
      (.node 1756234
        (.node 1756096
          (.node 1756041
            .empty
            .empty)
          .empty)
        (.node 1763941
          (.node 1761481
            .empty
            .empty)
          .empty)))))

private def tree5Part50 : LookupTree :=
  (.node 1942406
  (.node 1841846
    (.node 1826209
      (.node 1780996
        (.node 1779286
          (.node 1779098
            .empty
            .empty)
          .empty)
        (.node 1820549
          (.node 1789934
            .empty
            .empty)
          .empty))
      (.node 1832198
        (.node 1827433
          (.node 1827096
            .empty
            .empty)
          .empty)
        (.node 1839284
          (.node 1836156
            .empty
            .empty)
          .empty)))
    (.node 1898546
      (.node 1864091
        (.node 1858986
          (.node 1847981
            .empty
            .empty)
          .empty)
        (.node 1874336
          (.node 1870249
            .empty
            .empty)
          .empty))
      (.node 1914071
        (.node 1910561
          (.node 1906097
            .empty
            .empty)
          .empty)
        (.node 1934239
          (.node 1934159
            .empty
            .empty)
          .empty))))
  (.node 2598087
    (.node 2452356
      (.node 1952487
        (.node 1945406
          (.node 1945221
            .empty
            .empty)
          .empty)
        (.node 2451796
          (.node 2446096
            .empty
            .empty)
          .empty))
      (.node 2499561
        (.node 2458624
          (.node 2458346
            .empty
            .empty)
          .empty)
        (.node 2573433
          (.node 2566436
            .empty
            .empty)
          .empty)))
    (.node 2832489
      (.node 2648409
        (.node 2629573
          (.node 2598544
            .empty
            .empty)
          .empty)
        (.node 2680541
          (.node 2649056
            .empty
            .empty)
          .empty))
      (.node 2882356
        (.node 2852721
          (.node 2835856
            .empty
            .empty)
          .empty)
        (.node 2890596
          (.node 2888971
            .empty
            .empty)
          .empty)))))

private def tree5Part51 : LookupTree :=
  (.node 3380797
  (.node 3024121
    (.node 2949286
      (.node 2912418
        (.node 2912411
          (.node 2912068
            .empty
            .empty)
          .empty)
        (.node 2929157
          (.node 2917168
            .empty
            .empty)
          .empty))
      (.node 3013696
        (.node 3009239
          (.node 2965284
            .empty
            .empty)
          .empty)
        (.node 3021836
          (.node 3014557
            .empty
            .empty)
          .empty)))
    (.node 3308746
      (.node 3304833
        (.node 3279721
          (.node 3265249
            .empty
            .empty)
          .empty)
        (.node 3307699
          (.node 3305586
            .empty
            .empty)
          .empty))
      (.node 3340156
        (.node 3339296
          (.node 3335541
            .empty
            .empty)
          .empty)
        (.node 3347661
          (.node 3340369
            .empty
            .empty)
          .empty))))
  (.node 4449197
    (.node 3496536
      (.node 3472711
        (.node 3458112
          (.node 3389281
            .empty
            .empty)
          .empty)
        (.node 3490321
          (.node 3480783
            .empty
            .empty)
          .empty))
      (.node 3874336
        (.node 3636197
          (.node 3498943
            .empty
            .empty)
          .empty)
        (.node 3901836
          (.node 3901666
            .empty
            .empty)
          .empty)))
    (.node 4584306
      (.node 4498982
        (.node 4490161
          (.node 4477456
            .empty
            .empty)
          .empty)
        (.node 4562111
          (.node 4511871
            .empty
            .empty)
          .empty))
      (.node 4651686
        (.node 4648336
          (.node 4632431
            .empty
            .empty)
          .empty)
        (.node 4654858
          .empty
          .empty)))))

private def tree5Part52 : LookupTree :=
  (.node 4921689
  (.node 4818084
    (.node 4789611
      (.node 4670546
        (.node 4669921
          (.node 4666656
            .empty
            .empty)
          .empty)
        (.node 4788921
          (.node 4677732
            .empty
            .empty)
          .empty))
      (.node 4795224
        (.node 4794684
          (.node 4791721
            .empty
            .empty)
          .empty)
        (.node 4809249
          (.node 4804791
            .empty
            .empty)
          .empty)))
    (.node 4866436
      (.node 4835299
        (.node 4826809
          (.node 4823369
            .empty
            .empty)
          .empty)
        (.node 4864609
          (.node 4838944
            .empty
            .empty)
          .empty))
      (.node 4899312
        (.node 4879681
          (.node 4870849
            .empty
            .empty)
          .empty)
        (.node 4919982
          (.node 4914713
            .empty
            .empty)
          .empty))))
  (.node 5271616
    (.node 5067487
      (.node 5031049
        (.node 4999696
          (.node 4977781
            .empty
            .empty)
          .empty)
        (.node 5039356
          (.node 5035536
            .empty
            .empty)
          .empty))
      (.node 5212089
        (.node 5196108
          (.node 5078124
            .empty
            .empty)
          .empty)
        (.node 5265214
          (.node 5259363
            .empty
            .empty)
          .empty)))
    (.node 5412061
      (.node 5354596
        (.node 5338346
          (.node 5308686
            .empty
            .empty)
          .empty)
        (.node 5373124
          (.node 5357238
            .empty
            .empty)
          .empty))
      (.node 5449162
        (.node 5434187
          (.node 5433561
            .empty
            .empty)
          .empty)
        (.node 5465174
          (.node 5463356
            .empty
            .empty)
          .empty)))))

private def tree5Part53 : LookupTree :=
  (.node 6847657
  (.node 5837056
    (.node 5645194
      (.node 5589671
        (.node 5588496
          (.node 5574321
            .empty
            .empty)
          .empty)
        (.node 5620831
          (.node 5597956
            .empty
            .empty)
          .empty))
      (.node 5760846
        (.node 5702932
          (.node 5671707
            .empty
            .empty)
          .empty)
        (.node 5801249
          (.node 5764357
            .empty
            .empty)
          .empty)))
    (.node 6540356
      (.node 5858974
        (.node 5851561
          (.node 5839244
            .empty
            .empty)
          .empty)
        (.node 6507786
          (.node 6506186
            .empty
            .empty)
          .empty))
      (.node 6605962
        (.node 6562344
          (.node 6555239
            .empty
            .empty)
          .empty)
        (.node 6748317
          (.node 6639856
            .empty
            .empty)
          .empty))))
  (.node 7227044
    (.node 7134241
      (.node 6901711
        (.node 6851666
          (.node 6850931
            .empty
            .empty)
          .empty)
        (.node 6989741
          (.node 6977169
            .empty
            .empty)
          .empty))
      (.node 7180871
        (.node 7151061
          (.node 7137236
            .empty
            .empty)
          .empty)
        (.node 7214596
          (.node 7186874
            .empty
            .empty)
          .empty)))
    (.node 7399039
      (.node 7327849
        (.node 7246864
          (.node 7234044
            .empty
            .empty)
          .empty)
        (.node 7382089
          (.node 7340344
            .empty
            .empty)
          .empty))
      (.node 7552959
        (.node 7524049
          (.node 7401546
            .empty
            .empty)
          .empty)
        (.node 7637183
          (.node 7573369
            .empty
            .empty)
          .empty)))))

private def tree5Part54 : LookupTree :=
  (.node 8803089
  (.node 8457749
    (.node 7789681
      (.node 7733961
        (.node 7723944
          (.node 7692319
            .empty
            .empty)
          .empty)
        (.node 7761796
          (.node 7757341
            .empty
            .empty)
          .empty))
      (.node 8335221
        (.node 7807408
          (.node 7792366
            .empty
            .empty)
          .empty)
        (.node 8415536
          (.node 8352846
            .empty
            .empty)
          .empty)))
    (.node 8574734
      (.node 8495406
        (.node 8493119
          (.node 8482331
            .empty
            .empty)
          .empty)
        (.node 8507169
          (.node 8497971
            .empty
            .empty)
          .empty))
      (.node 8592207
        (.node 8583936
          (.node 8577107
            .empty
            .empty)
          .empty)
        (.node 8785296
          (.node 8779369
            .empty
            .empty)
          .empty))))
  (.node 8964036
    (.node 8926671
      (.node 8854198
        (.node 8851839
          (.node 8826841
            .empty
            .empty)
          .empty)
        (.node 8902844
          (.node 8874966
            .empty
            .empty)
          .empty))
      (.node 8934121
        (.node 8933611
          (.node 8926864
            .empty
            .empty)
          .empty)
        (.node 8952064
          (.node 8946081
            .empty
            .empty)
          .empty)))
    (.node 9366787
      (.node 9186241
        (.node 9090546
          (.node 8977349
            .empty
            .empty)
          .empty)
        (.node 9278116
          (.node 9195491
            .empty
            .empty)
          .empty))
      (.node 9520844
        (.node 9497864
          (.node 9369721
            .empty
            .empty)
          .empty)
        (.node 9554281
          (.node 9529569
            .empty
            .empty)
          .empty)))))

private def tree5Part55 : LookupTree :=
  (.node 14790624
  (.node 12289668
    (.node 9682236
      (.node 9599656
        (.node 9599559
          (.node 9574598
            .empty
            .empty)
          .empty)
        (.node 9649123
          (.node 9647739
            .empty
            .empty)
          .empty))
      (.node 9756246
        (.node 9755964
          (.node 9718741
            .empty
            .empty)
          .empty)
        (.node 12234186
          (.node 9759246
            .empty
            .empty)
          .empty)))
    (.node 13124046
      (.node 12866731
        (.node 12789616
          (.node 12632869
            .empty
            .empty)
          .empty)
        (.node 13074214
          (.node 13038541
            .empty
            .empty)
          .empty))
      (.node 14243586
        (.node 13630987
          (.node 13623543
            .empty
            .empty)
          .empty)
        (.node 14558619
          (.node 14257156
            .empty
            .empty)
          .empty))))
  (.node 16535466
    (.node 15521859
      (.node 15461581
        (.node 15358561
          (.node 15186062
            .empty
            .empty)
          .empty)
        (.node 15512344
          (.node 15492096
            .empty
            .empty)
          .empty))
      (.node 16289296
        (.node 16248961
          (.node 16166556
            .empty
            .empty)
          .empty)
        (.node 16527114
          (.node 16366621
            .empty
            .empty)
          .empty)))
    (.node 17014546
      (.node 16760836
        (.node 16711744
          (.node 16587109
            .empty
            .empty)
          .empty)
        (.node 16949866
          (.node 16777216
            .empty
            .empty)
          .empty))
      (.node 17468741
        (.node 17405584
          (.node 17286223
            .empty
            .empty)
          .empty)
        (.node 17474186
          .empty
          .empty)))))

private def tree5Part56 : LookupTree :=
  (.node 26429783
  (.node 23242491
    (.node 18974736
      (.node 18870336
        (.node 18468586
          (.node 17538292
            .empty
            .empty)
          .empty)
        (.node 18968569
          (.node 18941684
            .empty
            .empty)
          .empty))
      (.node 22931073
        (.node 22477081
          (.node 19130291
            .empty
            .empty)
          .empty)
        (.node 22961594
          (.node 22932839
            .empty
            .empty)
          .empty)))
    (.node 24760463
      (.node 24012096
        (.node 23965474
          (.node 23396569
            .empty
            .empty)
          .empty)
        (.node 24364096
          (.node 24133598
            .empty
            .empty)
          .empty))
      (.node 25273586
        (.node 25185286
          (.node 24837099
            .empty
            .empty)
          .empty)
        (.node 26401233
          (.node 26382187
            .empty
            .empty)
          .empty))))
  (.node 27847873
    (.node 26853124
      (.node 26718561
        (.node 26522794
          (.node 26507361
            .empty
            .empty)
          .empty)
        (.node 26793673
          (.node 26739241
            .empty
            .empty)
          .empty))
      (.node 27133681
        (.node 26910874
          (.node 26863489
            .empty
            .empty)
          .empty)
        (.node 27833939
          (.node 27318661
            .empty
            .empty)
          .empty)))
    (.node 28227969
      (.node 27941796
        (.node 27913468
          (.node 27913363
            .empty
            .empty)
          .empty)
        (.node 28069671
          (.node 28024997
            .empty
            .empty)
          .empty))
      (.node 28420324
        (.node 28419561
          (.node 28414711
            .empty
            .empty)
          .empty)
        (.node 28826161
          (.node 28495211
            .empty
            .empty)
          .empty)))))

private def tree5Part57 : LookupTree :=
  (.node 42336471
  (.node 36632671
    (.node 33894684
      (.node 32807096
        (.node 32696436
          (.node 31978987
            .empty
            .empty)
          .empty)
        (.node 33718744
          (.node 33168106
            .empty
            .empty)
          .empty))
      (.node 35664784
        (.node 35648286
          (.node 34585231
            .empty
            .empty)
          .empty)
        (.node 36463573
          (.node 36457444
            .empty
            .empty)
          .empty)))
    (.node 37726186
      (.node 36999311
        (.node 36874916
          (.node 36680624
            .empty
            .empty)
          .empty)
        (.node 37613661
          (.node 37051569
            .empty
            .empty)
          .empty))
      (.node 41552738
        (.node 38795931
          (.node 38390416
            .empty
            .empty)
          .empty)
        (.node 41926556
          (.node 41710939
            .empty
            .empty)
          .empty))))
  (.node 46310796
    (.node 44259286
      (.node 43480471
        (.node 42457824
          (.node 42415558
            .empty
            .empty)
          .empty)
        (.node 43873592
          (.node 43859343
            .empty
            .empty)
          .empty))
      (.node 44812411
        (.node 44712341
          (.node 44368321
            .empty
            .empty)
          .empty)
        (.node 46051444
          (.node 45509034
            .empty
            .empty)
          .empty)))
    (.node 48232296
      (.node 47529686
        (.node 46667714
          (.node 46602046
            .empty
            .empty)
          .empty)
        (.node 47774749
          (.node 47637319
            .empty
            .empty)
          .empty))
      (.node 61449921
        (.node 48811049
          (.node 48402087
            .empty
            .empty)
          .empty)
        (.node 61716736
          (.node 61621872
            .empty
            .empty)
          .empty)))))

private def tree5Part58 : LookupTree :=
  (.node 83067461
  (.node 72842811
    (.node 65586674
      (.node 63856081
        (.node 63792169
          (.node 63465199
            .empty
            .empty)
          .empty)
        (.node 65028096
          (.node 63945839
            .empty
            .empty)
          .empty))
      (.node 71639296
        (.node 70926436
          (.node 66015599
            .empty
            .empty)
          .empty)
        (.node 72811621
          (.node 72777961
            .empty
            .empty)
          .empty)))
    (.node 75186241
      (.node 73342096
        (.node 73046833
          (.node 72880369
            .empty
            .empty)
          .empty)
        (.node 74960964
          (.node 73959312
            .empty
            .empty)
          .empty))
      (.node 75968656
        (.node 75597794
          (.node 75576038
            .empty
            .empty)
          .empty)
        (.node 82686186
          (.node 80959109
            .empty
            .empty)
          .empty))))
  (.node 115817491
    (.node 90804036
      (.node 84661586
        (.node 84492864
          (.node 83349341
            .empty
            .empty)
          .empty)
        (.node 87460321
          (.node 84897796
            .empty
            .empty)
          .empty))
      (.node 110880169
        (.node 110335869
          (.node 95027673
            .empty
            .empty)
          .empty)
        (.node 115773688
          (.node 111239092
            .empty
            .empty)
          .empty)))
    (.node 121793296
      (.node 116899344
        (.node 116510436
          (.node 116359369
            .empty
            .empty)
          .empty)
        (.node 121682961
          (.node 119886046
            .empty
            .empty)
          .empty))
      (.node 124746561
        (.node 123632161
          (.node 122569609
            .empty
            .empty)
          .empty)
        (.node 129510321
          (.node 124949287
            .empty
            .empty)
          .empty)))))

private def tree5Part59 : LookupTree :=
  (.node 183358681
  (.node 146192281
    (.node 139671742
      (.node 136246436
        (.node 135808042
          (.node 134119561
            .empty
            .empty)
          .empty)
        (.node 139452481
          (.node 139405249
            .empty
            .empty)
          .empty))
      (.node 140351409
        (.node 139801606
          (.node 139739966
            .empty
            .empty)
          .empty)
        (.node 145974724
          (.node 144115188
            .empty
            .empty)
          .empty)))
    (.node 170964871
      (.node 165921594
        (.node 163419546
          (.node 161946731
            .empty
            .empty)
          .empty)
        (.node 170802496
          (.node 168865238
            .empty
            .empty)
          .empty))
      (.node 180335541
        (.node 171476741
          (.node 171449944
            .empty
            .empty)
          .empty)
        (.node 183026586
          (.node 180825844
            .empty
            .empty)
          .empty))))
  (.node 211615209
    (.node 195195547
      (.node 189022711
        (.node 185259321
          (.node 183574317
            .empty
            .empty)
          .empty)
        (.node 192835484
          (.node 191008736
            .empty
            .empty)
          .empty))
      (.node 208902792
        (.node 207992424
          (.node 207644706
            .empty
            .empty)
          .empty)
        (.node 210515224
          (.node 210445546
            .empty
            .empty)
          .empty)))
    (.node 222576561
      (.node 220432469
        (.node 217385536
          (.node 212855608
            .empty
            .empty)
          .empty)
        (.node 222546724
          (.node 221787181
            .empty
            .empty)
          .empty))
      (.node 231093741
        (.node 229271046
          (.node 222636241
            .empty
            .empty)
          .empty)
        (.node 231385473
          .empty
          .empty)))))

private def tree5Part60 : LookupTree :=
  (.node 424817336
  (.node 242918043
    (.node 239289961
      (.node 232015542
        (.node 231557089
          (.node 231551239
            .empty
            .empty)
          .empty)
        (.node 237498921
          (.node 233508961
            .empty
            .empty)
          .empty))
      (.node 241398369
        (.node 241274686
          (.node 240037249
            .empty
            .empty)
          .empty)
        (.node 242144721
          (.node 241630846
            .empty
            .empty)
          .empty)))
    (.node 384723432
      (.node 307168081
        (.node 243191549
          (.node 242952364
            .empty
            .empty)
          .empty)
        (.node 327635411
          (.node 317162287
            .empty
            .empty)
          .empty))
      (.node 387381124
        (.node 386592671
          (.node 386466734
            .empty
            .empty)
          .empty)
        (.node 408742972
          (.node 387420489
            .empty
            .empty)
          .empty))))
  (.node 619020349
    (.node 575184289
      (.node 481818471
        (.node 466387216
          (.node 458807832
            .empty
            .empty)
          .empty)
        (.node 573984366
          (.node 569656124
            .empty
            .empty)
          .empty))
      (.node 614201239
        (.node 602947661
          (.node 583802244
            .empty
            .empty)
          .empty)
        (.node 618467161
          (.node 614554124
            .empty
            .empty)
          .empty)))
    (.node 855036081
      (.node 697847931
        (.node 668711438
          (.node 622129716
            .empty
            .empty)
          .empty)
        (.node 844660286
          (.node 813796116
            .empty
            .empty)
          .empty))
      (.node 901082794
        (.node 900920461
          (.node 894488464
            .empty
            .empty)
          .empty)
        (.node 926715364
          (.node 913269913
            .empty
            .empty)
          .empty)))))

private def tree5Part61 : LookupTree :=
  (.node 2819057787
  (.node 1842484107
    (.node 1535699344
      (.node 1116348961
        (.node 1113262124
          (.node 1037848374
            .empty
            .empty)
          .empty)
        (.node 1214601471
          (.node 1117926431
            .empty
            .empty)
          .empty))
      (.node 1579216606
        (.node 1576070944
          (.node 1558418041
            .empty
            .empty)
          .empty)
        (.node 1771483921
          (.node 1627941737
            .empty
            .empty)
          .empty)))
    (.node 2122168489
      (.node 1898170624
        (.node 1874585873
          (.node 1867764333
            .empty
            .empty)
          .empty)
        (.node 2064248356
          (.node 1953020291
            .empty
            .empty)
          .empty))
      (.node 2187464716
        (.node 2126764791
          (.node 2126685456
            .empty
            .empty)
          .empty)
        (.node 2782992717
          (.node 2431515346
            .empty
            .empty)
          .empty))))
  (.node 3512598436
    (.node 3342458596
      (.node 3016373359
        (.node 3000957961
          (.node 2993621796
            .empty
            .empty)
          .empty)
        (.node 3140593681
          (.node 3020821444
            .empty
            .empty)
          .empty))
      (.node 3403788964
        (.node 3364603057
          (.node 3354196413
            .empty
            .empty)
          .empty)
        (.node 3510679374
          (.node 3412849664
            .empty
            .empty)
          .empty)))
    (.node 4531155221
      (.node 3645414221
        (.node 3557381047
          (.node 3514948369
            .empty
            .empty)
          .empty)
        (.node 4334951571
          (.node 3998730621
            .empty
            .empty)
          .empty))
      (.node 4878463716
        (.node 4860738961
          (.node 4614827056
            .empty
            .empty)
          .empty)
        (.node 5341247669
          .empty
          .empty)))))

private def tree5Part62 : LookupTree :=
  (.node 17665599744
  (.node 6054215582
    (.node 5804210589
      (.node 5615148717
        (.node 5484972667
          (.node 5464054042
            .empty
            .empty)
          .empty)
        (.node 5748824041
          (.node 5680771796
            .empty
            .empty)
          .empty))
      (.node 6000981156
        (.node 5999192924
          (.node 5955054561
            .empty
            .empty)
          .empty)
        (.node 6050661796
          (.node 6042108361
            .empty
            .empty)
          .empty)))
    (.node 11618899681
      (.node 9128388344
        (.node 8169274291
          (.node 7751367236
            .empty
            .empty)
          .empty)
        (.node 10710676481
          (.node 10393306239
            .empty
            .empty)
          .empty))
      (.node 16940584336
        (.node 15232395969
          (.node 14080670244
            .empty
            .empty)
          .empty)
        (.node 17506465344
          (.node 17474090348
            .empty
            .empty)
          .empty))))
  (.node 44758902969
    (.node 21913021436
      (.node 19944243421
        (.node 18309337344
          (.node 18206402844
            .empty
            .empty)
          .empty)
        (.node 21361050796
          (.node 20574056056
            .empty
            .empty)
          .empty))
      (.node 38459671169
        (.node 23547561086
          (.node 22915020531
            .empty
            .empty)
          .empty)
        (.node 44494839844
          (.node 41326929356
            .empty
            .empty)
          .empty)))
    (.node 52411692096
      (.node 45593742933
        (.node 45495183616
          (.node 45036709041
            .empty
            .empty)
          .empty)
        (.node 46132166656
          (.node 45874717317
            .empty
            .empty)
          .empty))
      (.node 72358026697
        (.node 59730038981
          (.node 54126761848
            .empty
            .empty)
          .empty)
        (.node 75607950961
          (.node 74899787462
            .empty
            .empty)
          .empty)))))

private def tree5Part63 : LookupTree :=
  (.node 994618104569
  (.node 151931233711
    (.node 105845276248
      (.node 90699004847
        (.node 90071823286
          (.node 87806052249
            .empty
            .empty)
          .empty)
        (.node 103502558931
          (.node 100516619993
            .empty
            .empty)
          .empty))
      (.node 120214167908
        (.node 112769027721
          (.node 112741677956
            .empty
            .empty)
          .empty)
        (.node 151185117319
          (.node 133642156041
            .empty
            .empty)
          .empty)))
    (.node 425966380921
      (.node 273378396736
        (.node 257974599744
          (.node 204486054991
            .empty
            .empty)
          .empty)
        (.node 376704916411
          (.node 343649198656
            .empty
            .empty)
          .empty))
      (.node 548924431156
        (.node 504535054313
          (.node 437966224988
            .empty
            .empty)
          .empty)
        (.node 740542889711
          (.node 588208505366
            .empty
            .empty)
          .empty))))
  (.node 71949939193561
    (.node 8996024819843
      (.node 2083103343616
        (.node 1356899481122
          (.node 997913089936
            .empty
            .empty)
          .empty)
        (.node 2851903507086
          (.node 2129384296081
            .empty
            .empty)
          .empty))
      (.node 17543442169964
        (.node 14117065511059
          (.node 9878336482961
            .empty
            .empty)
          .empty)
        (.node 66878586865171
          (.node 52230164977936
            .empty
            .empty)
          .empty)))
    (.node 3808955502493696
      (.node 239060487019561
        (.node 73848085467412
          (.node 72215511116841
            .empty
            .empty)
          .empty)
        (.node 1856609686274221
          (.node 1772666381430807
            .empty
            .empty)
          .empty))
      (.node 232149038996777841
        (.node 59009175614949849
          (.node 6837005355226596
            .empty
            .empty)
          .empty)
        (.node 266423227914725931
          .empty
          .empty)))))

private def tree5 : LookupTree :=
  (.node 37297 (.node 2944 (.node 947 (.node 348 (.node 169 (.node 68 tree5Part0 tree5Part1) (.node 248 tree5Part2 tree5Part3)) (.node 561 (.node 458 tree5Part4 tree5Part5) (.node 792 tree5Part6 tree5Part7))) (.node 1873 (.node 1466 (.node 1114 tree5Part8 tree5Part9) (.node 1671 tree5Part10 tree5Part11)) (.node 2444 (.node 2243 tree5Part12 tree5Part13) (.node 2747 tree5Part14 tree5Part15)))) (.node 10364 (.node 5933 (.node 4661 (.node 3123 tree5Part16 tree5Part17) (.node 5333 tree5Part18 tree5Part19)) (.node 8418 (.node 7671 tree5Part20 tree5Part21) (.node 9061 tree5Part22 tree5Part23))) (.node 15169 (.node 12356 (.node 11546 tree5Part24 tree5Part25) (.node 14242 tree5Part26 tree5Part27)) (.node 24964 (.node 20442 tree5Part28 tree5Part29) (.node 28071 tree5Part30 tree5Part31))))) (.node 1070811 (.node 148992 (.node 61708 (.node 45837 (.node 42089 tree5Part32 tree5Part33) (.node 55481 tree5Part34 tree5Part35)) (.node 98659 (.node 72921 tree5Part36 tree5Part37) (.node 123346 tree5Part38 tree5Part39))) (.node 296081 (.node 217236 (.node 193406 tree5Part40 tree5Part41) (.node 265187 tree5Part42 tree5Part43)) (.node 535807 (.node 357868 tree5Part44 tree5Part45) (.node 776106 tree5Part46 tree5Part47)))) (.node 17530969 (.node 4665456 (.node 1769944 (.node 1451207 tree5Part48 tree5Part49) (.node 2910436 tree5Part50 tree5Part51)) (.node 7692092 (.node 5467673 tree5Part52 tree5Part53) (.node 9572836 tree5Part54 tree5Part55))) (.node 231526656 (.node 61873956 (.node 29278921 tree5Part56 tree5Part57) (.node 131590366 tree5Part58 tree5Part59)) (.node 5350145186 (.node 952092736 tree5Part60 tree5Part61) (.node 83982301209 tree5Part62 tree5Part63))))))


private theorem closed3 : ∃ m : ℕ, IsGreatest {x | Relation.ReflTransGen (ZeroSplit 3) 2 x} m := by
  exact orbit_bounded (tree := tree3) (by decide +kernel) (by decide +kernel)

private def passes5 (x : ℕ) : Bool := (successors 5 x).all tree5.contains

private theorem LookupTree.node_all {P : ℕ → Bool} {v : ℕ} {l r : LookupTree}
    (hv : P v = true) (hl : l.all P = true) (hr : r.all P = true) :
    (LookupTree.node v l r).all P = true := by simp [LookupTree.all, hv, hl, hr]

private theorem tree5Part0_checked : tree5Part0.all passes5 = true := by decide +kernel
private theorem tree5Part1_checked : tree5Part1.all passes5 = true := by decide +kernel
private theorem tree5Part2_checked : tree5Part2.all passes5 = true := by decide +kernel
private theorem tree5Part3_checked : tree5Part3.all passes5 = true := by decide +kernel
private theorem tree5Part4_checked : tree5Part4.all passes5 = true := by decide +kernel
private theorem tree5Part5_checked : tree5Part5.all passes5 = true := by decide +kernel
private theorem tree5Part6_checked : tree5Part6.all passes5 = true := by decide +kernel
private theorem tree5Part7_checked : tree5Part7.all passes5 = true := by decide +kernel
private theorem tree5Part8_checked : tree5Part8.all passes5 = true := by decide +kernel
private theorem tree5Part9_checked : tree5Part9.all passes5 = true := by decide +kernel
private theorem tree5Part10_checked : tree5Part10.all passes5 = true := by decide +kernel
private theorem tree5Part11_checked : tree5Part11.all passes5 = true := by decide +kernel
private theorem tree5Part12_checked : tree5Part12.all passes5 = true := by decide +kernel
private theorem tree5Part13_checked : tree5Part13.all passes5 = true := by decide +kernel
private theorem tree5Part14_checked : tree5Part14.all passes5 = true := by decide +kernel
private theorem tree5Part15_checked : tree5Part15.all passes5 = true := by decide +kernel
private theorem tree5Part16_checked : tree5Part16.all passes5 = true := by decide +kernel
private theorem tree5Part17_checked : tree5Part17.all passes5 = true := by decide +kernel
private theorem tree5Part18_checked : tree5Part18.all passes5 = true := by decide +kernel
private theorem tree5Part19_checked : tree5Part19.all passes5 = true := by decide +kernel
private theorem tree5Part20_checked : tree5Part20.all passes5 = true := by decide +kernel
private theorem tree5Part21_checked : tree5Part21.all passes5 = true := by decide +kernel
private theorem tree5Part22_checked : tree5Part22.all passes5 = true := by decide +kernel
private theorem tree5Part23_checked : tree5Part23.all passes5 = true := by decide +kernel
private theorem tree5Part24_checked : tree5Part24.all passes5 = true := by decide +kernel
private theorem tree5Part25_checked : tree5Part25.all passes5 = true := by decide +kernel
private theorem tree5Part26_checked : tree5Part26.all passes5 = true := by decide +kernel
private theorem tree5Part27_checked : tree5Part27.all passes5 = true := by decide +kernel
private theorem tree5Part28_checked : tree5Part28.all passes5 = true := by decide +kernel
private theorem tree5Part29_checked : tree5Part29.all passes5 = true := by decide +kernel
private theorem tree5Part30_checked : tree5Part30.all passes5 = true := by decide +kernel
private theorem tree5Part31_checked : tree5Part31.all passes5 = true := by decide +kernel
private theorem tree5Part32_checked : tree5Part32.all passes5 = true := by decide +kernel
private theorem tree5Part33_checked : tree5Part33.all passes5 = true := by decide +kernel
private theorem tree5Part34_checked : tree5Part34.all passes5 = true := by decide +kernel
private theorem tree5Part35_checked : tree5Part35.all passes5 = true := by decide +kernel
private theorem tree5Part36_checked : tree5Part36.all passes5 = true := by decide +kernel
private theorem tree5Part37_checked : tree5Part37.all passes5 = true := by decide +kernel
private theorem tree5Part38_checked : tree5Part38.all passes5 = true := by decide +kernel
private theorem tree5Part39_checked : tree5Part39.all passes5 = true := by decide +kernel
private theorem tree5Part40_checked : tree5Part40.all passes5 = true := by decide +kernel
private theorem tree5Part41_checked : tree5Part41.all passes5 = true := by decide +kernel
private theorem tree5Part42_checked : tree5Part42.all passes5 = true := by decide +kernel
private theorem tree5Part43_checked : tree5Part43.all passes5 = true := by decide +kernel
private theorem tree5Part44_checked : tree5Part44.all passes5 = true := by decide +kernel
private theorem tree5Part45_checked : tree5Part45.all passes5 = true := by decide +kernel
private theorem tree5Part46_checked : tree5Part46.all passes5 = true := by decide +kernel
private theorem tree5Part47_checked : tree5Part47.all passes5 = true := by decide +kernel
private theorem tree5Part48_checked : tree5Part48.all passes5 = true := by decide +kernel
private theorem tree5Part49_checked : tree5Part49.all passes5 = true := by decide +kernel
private theorem tree5Part50_checked : tree5Part50.all passes5 = true := by decide +kernel
private theorem tree5Part51_checked : tree5Part51.all passes5 = true := by decide +kernel
private theorem tree5Part52_checked : tree5Part52.all passes5 = true := by decide +kernel
private theorem tree5Part53_checked : tree5Part53.all passes5 = true := by decide +kernel
private theorem tree5Part54_checked : tree5Part54.all passes5 = true := by decide +kernel
private theorem tree5Part55_checked : tree5Part55.all passes5 = true := by decide +kernel
private theorem tree5Part56_checked : tree5Part56.all passes5 = true := by decide +kernel
private theorem tree5Part57_checked : tree5Part57.all passes5 = true := by decide +kernel
private theorem tree5Part58_checked : tree5Part58.all passes5 = true := by decide +kernel
private theorem tree5Part59_checked : tree5Part59.all passes5 = true := by decide +kernel
private theorem tree5Part60_checked : tree5Part60.all passes5 = true := by decide +kernel
private theorem tree5Part61_checked : tree5Part61.all passes5 = true := by decide +kernel
private theorem tree5Part62_checked : tree5Part62.all passes5 = true := by decide +kernel
private theorem tree5Part63_checked : tree5Part63.all passes5 = true := by decide +kernel

set_option maxRecDepth 4096 in
private theorem tree5_checked : tree5.all passes5 = true :=
  (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) tree5Part0_checked tree5Part1_checked) (LookupTree.node_all (by decide +kernel) tree5Part2_checked tree5Part3_checked)) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) tree5Part4_checked tree5Part5_checked) (LookupTree.node_all (by decide +kernel) tree5Part6_checked tree5Part7_checked))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) tree5Part8_checked tree5Part9_checked) (LookupTree.node_all (by decide +kernel) tree5Part10_checked tree5Part11_checked)) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) tree5Part12_checked tree5Part13_checked) (LookupTree.node_all (by decide +kernel) tree5Part14_checked tree5Part15_checked)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) tree5Part16_checked tree5Part17_checked) (LookupTree.node_all (by decide +kernel) tree5Part18_checked tree5Part19_checked)) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) tree5Part20_checked tree5Part21_checked) (LookupTree.node_all (by decide +kernel) tree5Part22_checked tree5Part23_checked))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) tree5Part24_checked tree5Part25_checked) (LookupTree.node_all (by decide +kernel) tree5Part26_checked tree5Part27_checked)) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) tree5Part28_checked tree5Part29_checked) (LookupTree.node_all (by decide +kernel) tree5Part30_checked tree5Part31_checked))))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) tree5Part32_checked tree5Part33_checked) (LookupTree.node_all (by decide +kernel) tree5Part34_checked tree5Part35_checked)) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) tree5Part36_checked tree5Part37_checked) (LookupTree.node_all (by decide +kernel) tree5Part38_checked tree5Part39_checked))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) tree5Part40_checked tree5Part41_checked) (LookupTree.node_all (by decide +kernel) tree5Part42_checked tree5Part43_checked)) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) tree5Part44_checked tree5Part45_checked) (LookupTree.node_all (by decide +kernel) tree5Part46_checked tree5Part47_checked)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) tree5Part48_checked tree5Part49_checked) (LookupTree.node_all (by decide +kernel) tree5Part50_checked tree5Part51_checked)) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) tree5Part52_checked tree5Part53_checked) (LookupTree.node_all (by decide +kernel) tree5Part54_checked tree5Part55_checked))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) tree5Part56_checked tree5Part57_checked) (LookupTree.node_all (by decide +kernel) tree5Part58_checked tree5Part59_checked)) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) tree5Part60_checked tree5Part61_checked) (LookupTree.node_all (by decide +kernel) tree5Part62_checked tree5Part63_checked))))))

private theorem closed5 : ∃ m : ℕ, IsGreatest {x | Relation.ReflTransGen (ZeroSplit 5) 2 x} m := by
  exact orbit_bounded (tree := tree5) (by decide +kernel) tree5_checked

/-- Base six, for which the known finite orbit has 34,762 states. -/
def H1 : Prop := ∃ m : ℕ, IsGreatest {x | Relation.ReflTransGen (ZeroSplit 6) 2 x} m

/-- Base seven, for which the known finite orbit has 3,087,549 states. -/
def H2 : Prop := ∃ m : ℕ, IsGreatest {x | Relation.ReflTransGen (ZeroSplit 7) 2 x} m

/-- The higher bases that are not powers of two. -/
def H3 : Prop := ∀ b : ℕ, 9 ≤ b → (∀ k : ℕ, b ≠ 2 ^ k) →
  ∃ m : ℕ, IsGreatest {x | Relation.ReflTransGen (ZeroSplit b) 2 x} m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a113917_R1.H2 := by
  intro h6 h7 htail b hb hnot
  have h2 : b ≠ 2 := hnot 1
  have h4 : b ≠ 4 := hnot 2
  have h8 : b ≠ 8 := hnot 3
  have hc : b = 3 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ 9 ≤ b := by omega
  rcases hc with rfl | rfl | rfl | rfl | hbig
  · exact closed3
  · exact closed5
  · exact h6
  · exact h7
  · exact htail b hbig hnot

end OMA.R_oeis_a113917_R1_H2_R1

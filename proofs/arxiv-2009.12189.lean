import OMAStatements.S_arxiv_2009_12189

open OMA.S_arxiv_2009_12189

private def points : Array Point := #[(60, 34), (62000084, 12000067), (49000085, 25000044), (53000018, 2000048), (74000001, 47), (62000061, 10000035), (62000082, 9000058), (63000088, 7000076), (66000029, 1000071), (69000000, 2000084), (56000079, 4000018), (62000056, 11000047), (58000020, 6000043), (61000026, 5000007), (64000073, 3000025), (53000009, 20000065), (38000087, 13000043), (48000087, 22000051), (48000011, 21000002), (44000007, 16000084), (58000065, 14000028), (42000011, 15000054), (51000056, 19000014), (49000084, 24000054), (50000017, 20000069), (46000040, 18000079), (55000071, 17000020), (37000089, 37000006), (46000071, 26000021), (43000064, 28000010), (41000051, 30000077), (38000053, 32000085), (38000076, 35000060), (39000061, 33000077), (35000049, 34000069), (28000003, 27000082), (31000092, 29000010), (33000024, 31000084), (36000033, 33000045)]

private def edges : List Edge := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 8), (0, 27), (0, 28), (0, 35), (1, 2), (1, 3), (1, 4), (1, 11), (1, 15), (1, 16), (1, 20), (2, 15), (2, 16), (2, 23), (2, 27), (2, 28), (2, 32), (3, 8), (3, 10), (3, 11), (3, 14), (4, 5), (4, 8), (4, 9), (4, 11), (5, 6), (5, 9), (5, 11), (5, 12), (6, 7), (6, 9), (6, 12), (6, 13), (7, 8), (7, 9), (7, 13), (7, 14), (8, 9), (8, 14), (10, 11), (10, 12), (10, 13), (10, 14), (11, 12), (12, 13), (13, 14), (15, 20), (15, 22), (15, 23), (15, 26), (16, 17), (16, 20), (16, 21), (16, 23), (17, 18), (17, 21), (17, 23), (17, 24), (18, 19), (18, 21), (18, 24), (18, 25), (19, 20), (19, 21), (19, 25), (19, 26), (20, 21), (20, 26), (22, 23), (22, 24), (22, 25), (22, 26), (23, 24), (24, 25), (25, 26), (27, 32), (27, 34), (27, 35), (27, 38), (28, 29), (28, 32), (28, 33), (28, 35), (29, 30), (29, 33), (29, 35), (29, 36), (30, 31), (30, 33), (30, 36), (30, 37), (31, 32), (31, 33), (31, 37), (31, 38), (32, 33), (32, 38), (34, 35), (34, 36), (34, 37), (34, 38), (35, 36), (36, 37), (37, 38)]

private def cycles : List (List ℕ) := [[7, 2, 13], [4, 3, 8], [6, 5, 12], [10, 9, 11], [2, 0, 1], [7, 6, 8], [12, 9, 13], [5, 4, 11], [3, 1, 10], [3, 0, 7], [9, 2, 10], [10, 4, 11], [6, 5, 8], [11, 5, 12], [12, 6, 13], [11, 9, 12], [5, 4, 8], [7, 6, 13], [9, 2, 13], [4, 3, 10], [7, 3, 8], [2, 0, 3, 10], [2, 1, 3, 7], [3, 0, 1], [7, 0, 1, 10, 4, 8], [7, 0, 1, 10, 9, 13], [7, 2, 10, 3], [7, 0, 1, 10, 4, 5, 6], [7, 0, 1, 10, 4, 5, 12, 13], [7, 0, 1, 10, 9, 12, 5, 8], [7, 0, 1, 10, 9, 12, 6], [7, 0, 1, 10, 11, 5, 8], [7, 0, 1, 10, 11, 12, 13], [7, 2, 9, 11, 4, 3], [7, 2, 9, 11, 5, 6], [7, 2, 9, 12, 5, 4, 3], [7, 2, 9, 12, 6], [10, 2, 13, 6, 5, 11], [10, 2, 13, 6, 8, 3], [10, 2, 13, 12, 5, 8, 3], [10, 2, 13, 12, 11], [4, 3, 7, 6, 5], [4, 3, 7, 6, 12, 11], [8, 3, 10, 11, 5], [8, 3, 10, 11, 12, 6], [5, 4, 10, 9, 12], [5, 4, 10, 9, 13, 6], [8, 4, 10, 9, 12, 6], [8, 4, 10, 9, 13, 6], [8, 4, 11, 9, 13, 6], [8, 4, 11, 9, 13, 7], [8, 4, 11, 12, 13, 7], [8, 5, 11, 9, 13, 7], [8, 5, 12, 13, 7]]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem plane : drawing points edges = true := by decide +kernel

private def good (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool) : Bool :=
  (!((b7) && (b2) && (b13))) && (!((b4) && (b3) && (b8))) && (!((b6) && (b5) && (b12))) && (!((b10) && (b9) && (b11))) && (!((b2) && (b0) && (b1))) && (!((b7) && (b6) && (b8))) && (!((b12) && (b9) && (b13))) && (!((b5) && (b4) && (b11))) && (!((b3) && (b1) && (b10))) && (!((b3) && (b0) && (b7))) && (!((b9) && (b2) && (b10))) && (!((b10) && (b4) && (b11))) && (!((b6) && (b5) && (b8))) && (!((b11) && (b5) && (b12))) && (!((b12) && (b6) && (b13))) && (!((b11) && (b9) && (b12))) && (!((b5) && (b4) && (b8))) && (!((b7) && (b6) && (b13))) && (!((b9) && (b2) && (b13))) && (!((b4) && (b3) && (b10))) && (!((b7) && (b3) && (b8))) && (!((b2) && (b0) && (b3) && (b10))) && (!((b2) && (b1) && (b3) && (b7))) && (!((b3) && (b0) && (b1))) && (!((b7) && (b0) && (b1) && (b10) && (b4) && (b8))) && (!((b7) && (b0) && (b1) && (b10) && (b9) && (b13))) && (!((b7) && (b2) && (b10) && (b3))) && (!((b7) && (b0) && (b1) && (b10) && (b4) && (b5) && (b6))) && (!((b7) && (b0) && (b1) && (b10) && (b4) && (b5) && (b12) && (b13))) && (!((b7) && (b0) && (b1) && (b10) && (b9) && (b12) && (b5) && (b8))) && (!((b7) && (b0) && (b1) && (b10) && (b9) && (b12) && (b6))) && (!((b7) && (b0) && (b1) && (b10) && (b11) && (b5) && (b8))) && (!((b7) && (b0) && (b1) && (b10) && (b11) && (b12) && (b13))) && (!((b7) && (b2) && (b9) && (b11) && (b4) && (b3))) && (!((b7) && (b2) && (b9) && (b11) && (b5) && (b6))) && (!((b7) && (b2) && (b9) && (b12) && (b5) && (b4) && (b3))) && (!((b7) && (b2) && (b9) && (b12) && (b6))) && (!((b10) && (b2) && (b13) && (b6) && (b5) && (b11))) && (!((b10) && (b2) && (b13) && (b6) && (b8) && (b3))) && (!((b10) && (b2) && (b13) && (b12) && (b5) && (b8) && (b3))) && (!((b10) && (b2) && (b13) && (b12) && (b11))) && (!((b4) && (b3) && (b7) && (b6) && (b5))) && (!((b4) && (b3) && (b7) && (b6) && (b12) && (b11))) && (!((b8) && (b3) && (b10) && (b11) && (b5))) && (!((b8) && (b3) && (b10) && (b11) && (b12) && (b6))) && (!((b5) && (b4) && (b10) && (b9) && (b12))) && (!((b5) && (b4) && (b10) && (b9) && (b13) && (b6))) && (!((b8) && (b4) && (b10) && (b9) && (b12) && (b6))) && (!((b8) && (b4) && (b10) && (b9) && (b13) && (b6))) && (!((b8) && (b4) && (b11) && (b9) && (b13) && (b6))) && (!((b8) && (b4) && (b11) && (b9) && (b13) && (b7))) && (!((b8) && (b4) && (b11) && (b12) && (b13) && (b7))) && (!((b8) && (b5) && (b11) && (b9) && (b13) && (b7))) && (!((b8) && (b5) && (b12) && (b13) && (b7)))

private def bound (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool) : Prop :=
  b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat + b6.toNat + b7.toNat + b8.toNat + b9.toNat + b10.toNat + b11.toNat + b12.toNat + b13.toNat ≤ 6 + (b0 || b1).toNat

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem bound000 : ∀ b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool, good false false false b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 = true → bound false false false b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 := by
  unfold bound
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem bound001 : ∀ b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool, good false false true b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 = true → bound false false true b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 := by
  unfold bound
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem bound010 : ∀ b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool, good false true false b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 = true → bound false true false b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 := by
  unfold bound
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem bound011 : ∀ b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool, good false true true b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 = true → bound false true true b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 := by
  unfold bound
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem bound100 : ∀ b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool, good true false false b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 = true → bound true false false b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 := by
  unfold bound
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem bound101 : ∀ b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool, good true false true b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 = true → bound true false true b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 := by
  unfold bound
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem bound110 : ∀ b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool, good true true false b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 = true → bound true true false b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 := by
  unfold bound
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem bound111 : ∀ b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool, good true true true b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 = true → bound true true true b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 := by
  unfold bound
  decide +kernel

private theorem gadget (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool) : good b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 = true → bound b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 := by
  cases b0 <;> cases b1 <;> cases b2
  · exact bound000 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
  · exact bound001 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
  · exact bound010 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
  · exact bound011 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
  · exact bound100 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
  · exact bound101 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
  · exact bound110 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13
  · exact bound111 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13

private def localVertex (g i : ℕ) : ℕ :=
  if i < 2 then (g+i)%3 else 3+12*g+(i-2)

private theorem restriction (s : ℕ → Bool) (hf : forest edges s) (g : ℕ)
    (cert : (cycles.all fun c => cycle edges (c.map (localVertex g))) = true) :
    (cycles.all fun c => !(c.all (s ∘ localVertex g))) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  have h := hf (c.map (localVertex g)) (List.all_eq_true.mp cert c hc)
  simpa [List.all_map] using h

set_option maxRecDepth 8192 in
private theorem checks0 : (cycles.all fun c => cycle edges (c.map (localVertex 0))) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem checks1 : (cycles.all fun c => cycle edges (c.map (localVertex 1))) = true := by decide +kernel

set_option maxRecDepth 8192 in
private theorem checks2 : (cycles.all fun c => cycle edges (c.map (localVertex 2))) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem localBound (s : ℕ → Bool) (hf : forest edges s) (g : ℕ)
    (cert : (cycles.all fun c => cycle edges (c.map (localVertex g))) = true) :
    bound (s (localVertex g 0)) (s (localVertex g 1)) (s (localVertex g 2)) (s (localVertex g 3)) (s (localVertex g 4)) (s (localVertex g 5)) (s (localVertex g 6)) (s (localVertex g 7)) (s (localVertex g 8)) (s (localVertex g 9)) (s (localVertex g 10)) (s (localVertex g 11)) (s (localVertex g 12)) (s (localVertex g 13)) := by
  apply gadget
  have h := restriction s hf g cert
  simpa only [cycles, good, List.all_cons, List.all_nil, Bool.and_true, Function.comp_apply,
    Bool.and_assoc] using h

private def vertices : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38]

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2009_12189.main) := by
  intro h
  have hv : (vertices.all fun i => i < points.size) = true := by decide
  obtain ⟨s, hf, hw⟩ := (h points edges plane).1 vertices (by
    intro i hi
    simpa using List.all_eq_true.mp hv i hi)
  have tri := hf [0,1,2] (by decide)
  have h0 := localBound s hf 0 checks0
  change (s 0).toNat + (s 1).toNat + (s 3).toNat + (s 4).toNat + (s 5).toNat + (s 6).toNat + (s 7).toNat + (s 8).toNat + (s 9).toNat + (s 10).toNat + (s 11).toNat + (s 12).toNat + (s 13).toNat + (s 14).toNat ≤ 6 + (s 0 || s 1).toNat at h0
  have h1 := localBound s hf 1 checks1
  change (s 1).toNat + (s 2).toNat + (s 15).toNat + (s 16).toNat + (s 17).toNat + (s 18).toNat + (s 19).toNat + (s 20).toNat + (s 21).toNat + (s 22).toNat + (s 23).toNat + (s 24).toNat + (s 25).toNat + (s 26).toNat ≤ 6 + (s 1 || s 2).toNat at h1
  have h2 := localBound s hf 2 checks2
  change (s 2).toNat + (s 0).toNat + (s 27).toNat + (s 28).toNat + (s 29).toNat + (s 30).toNat + (s 31).toNat + (s 32).toNat + (s 33).toNat + (s 34).toNat + (s 35).toNat + (s 36).toNat + (s 37).toNat + (s 38).toNat ≤ 6 + (s 2 || s 0).toNat at h2
  change 39 ≤ 2 * ((s 0).toNat + ((s 1).toNat + ((s 2).toNat + ((s 3).toNat + ((s 4).toNat + ((s 5).toNat + ((s 6).toNat + ((s 7).toNat + ((s 8).toNat + ((s 9).toNat + ((s 10).toNat + ((s 11).toNat + ((s 12).toNat + ((s 13).toNat + ((s 14).toNat + ((s 15).toNat + ((s 16).toNat + ((s 17).toNat + ((s 18).toNat + ((s 19).toNat + ((s 20).toNat + ((s 21).toNat + ((s 22).toNat + ((s 23).toNat + ((s 24).toNat + ((s 25).toNat + ((s 26).toNat + ((s 27).toNat + ((s 28).toNat + ((s 29).toNat + ((s 30).toNat + ((s 31).toNat + ((s 32).toNat + ((s 33).toNat + ((s 34).toNat + ((s 35).toNat + ((s 36).toNat + ((s 37).toNat + ((s 38).toNat + 0))))))))))))))))))))))))))))))))))))))) at hw
  change (s 0 && (s 1 && (s 2 && true))) = false at tri
  cases e0 : s 0 <;> cases e1 : s 1 <;> cases e2 : s 2 <;>
    simp [e0,e1,e2] at tri h0 h1 h2 hw <;> omega

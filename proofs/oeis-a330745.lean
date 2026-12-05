import OMAStatements.S_oeis_a330745

/-!
J. Lowell's November 2021 counterexample in https://oeis.org/A019505
transfers to the deflated subsequence conjecture in https://oeis.org/A330745.
Recompute the 64th term from the recurrence and compare it with Lowell's
smaller integer. No OEIS table or unproved computation is used as a premise.
-/

open OMA.S_oeis_a330745

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term0 : a 0 = (1, []) := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term1 : a 1 = (2, [1]) := by
  change next (a 0) = _
  rw [term0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term2 : a 2 = (4, [2]) := by
  change next (a 1) = _
  rw [term1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term3 : a 3 = (6, [1, 1]) := by
  change next (a 2) = _
  rw [term2]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term4 : a 4 = (12, [2, 1]) := by
  change next (a 3) = _
  rw [term3]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term5 : a 5 = (24, [3, 1]) := by
  change next (a 4) = _
  rw [term4]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term6 : a 6 = (48, [4, 1]) := by
  change next (a 5) = _
  rw [term5]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term7 : a 7 = (60, [2, 1, 1]) := by
  change next (a 6) = _
  rw [term6]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term8 : a 8 = (120, [3, 1, 1]) := by
  change next (a 7) = _
  rw [term7]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term9 : a 9 = (240, [4, 1, 1]) := by
  change next (a 8) = _
  rw [term8]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term10 : a 10 = (360, [3, 2, 1]) := by
  change next (a 9) = _
  rw [term9]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term11 : a 11 = (720, [4, 2, 1]) := by
  change next (a 10) = _
  rw [term10]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term12 : a 12 = (1260, [2, 2, 1, 1]) := by
  change next (a 11) = _
  rw [term11]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term13 : a 13 = (2520, [3, 2, 1, 1]) := by
  change next (a 12) = _
  rw [term12]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term14 : a 14 = (5040, [4, 2, 1, 1]) := by
  change next (a 13) = _
  rw [term13]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term15 : a 15 = (10080, [5, 2, 1, 1]) := by
  change next (a 14) = _
  rw [term14]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term16 : a 16 = (20160, [6, 2, 1, 1]) := by
  change next (a 15) = _
  rw [term15]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term17 : a 17 = (27720, [3, 2, 1, 1, 1]) := by
  change next (a 16) = _
  rw [term16]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term18 : a 18 = (55440, [4, 2, 1, 1, 1]) := by
  change next (a 17) = _
  rw [term17]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term19 : a 19 = (110880, [5, 2, 1, 1, 1]) := by
  change next (a 18) = _
  rw [term18]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term20 : a 20 = (221760, [6, 2, 1, 1, 1]) := by
  change next (a 19) = _
  rw [term19]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term21 : a 21 = (332640, [5, 3, 1, 1, 1]) := by
  change next (a 20) = _
  rw [term20]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term22 : a 22 = (665280, [6, 3, 1, 1, 1]) := by
  change next (a 21) = _
  rw [term21]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term23 : a 23 = (1081080, [3, 3, 1, 1, 1, 1]) := by
  change next (a 22) = _
  rw [term22]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term24 : a 24 = (2162160, [4, 3, 1, 1, 1, 1]) := by
  change next (a 23) = _
  rw [term23]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term25 : a 25 = (4324320, [5, 3, 1, 1, 1, 1]) := by
  change next (a 24) = _
  rw [term24]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term26 : a 26 = (8648640, [6, 3, 1, 1, 1, 1]) := by
  change next (a 25) = _
  rw [term25]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term27 : a 27 = (17297280, [7, 3, 1, 1, 1, 1]) := by
  change next (a 26) = _
  rw [term26]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term28 : a 28 = (21621600, [5, 3, 2, 1, 1, 1]) := by
  change next (a 27) = _
  rw [term27]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term29 : a 29 = (43243200, [6, 3, 2, 1, 1, 1]) := by
  change next (a 28) = _
  rw [term28]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term30 : a 30 = (73513440, [5, 3, 1, 1, 1, 1, 1]) := by
  change next (a 29) = _
  rw [term29]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term31 : a 31 = (147026880, [6, 3, 1, 1, 1, 1, 1]) := by
  change next (a 30) = _
  rw [term30]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term32 : a 32 = (294053760, [7, 3, 1, 1, 1, 1, 1]) := by
  change next (a 31) = _
  rw [term31]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term33 : a 33 = (367567200, [5, 3, 2, 1, 1, 1, 1]) := by
  change next (a 32) = _
  rw [term32]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term34 : a 34 = (735134400, [6, 3, 2, 1, 1, 1, 1]) := by
  change next (a 33) = _
  rw [term33]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term35 : a 35 = (1396755360, [5, 3, 1, 1, 1, 1, 1, 1]) := by
  change next (a 34) = _
  rw [term34]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term36 : a 36 = (2793510720, [6, 3, 1, 1, 1, 1, 1, 1]) := by
  change next (a 35) = _
  rw [term35]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term37 : a 37 = (5587021440, [7, 3, 1, 1, 1, 1, 1, 1]) := by
  change next (a 36) = _
  rw [term36]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term38 : a 38 = (6983776800, [5, 3, 2, 1, 1, 1, 1, 1]) := by
  change next (a 37) = _
  rw [term37]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term39 : a 39 = (13967553600, [6, 3, 2, 1, 1, 1, 1, 1]) := by
  change next (a 38) = _
  rw [term38]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term40 : a 40 = (27935107200, [7, 3, 2, 1, 1, 1, 1, 1]) := by
  change next (a 39) = _
  rw [term39]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term41 : a 41 = (48886437600, [5, 3, 2, 2, 1, 1, 1, 1]) := by
  change next (a 40) = _
  rw [term40]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term42 : a 42 = (97772875200, [6, 3, 2, 2, 1, 1, 1, 1]) := by
  change next (a 41) = _
  rw [term41]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term43 : a 43 = (160626866400, [5, 3, 2, 1, 1, 1, 1, 1, 1]) := by
  change next (a 42) = _
  rw [term42]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term44 : a 44 = (321253732800, [6, 3, 2, 1, 1, 1, 1, 1, 1]) := by
  change next (a 43) = _
  rw [term43]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term45 : a 45 = (642507465600, [7, 3, 2, 1, 1, 1, 1, 1, 1]) := by
  change next (a 44) = _
  rw [term44]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term46 : a 46 = (1124388064800, [5, 3, 2, 2, 1, 1, 1, 1, 1]) := by
  change next (a 45) = _
  rw [term45]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term47 : a 47 = (2248776129600, [6, 3, 2, 2, 1, 1, 1, 1, 1]) := by
  change next (a 46) = _
  rw [term46]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term48 : a 48 = (4497552259200, [7, 3, 2, 2, 1, 1, 1, 1, 1]) := by
  change next (a 47) = _
  rw [term47]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term49 : a 49 = (8995104518400, [8, 3, 2, 2, 1, 1, 1, 1, 1]) := by
  change next (a 48) = _
  rw [term48]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term50 : a 50 = (13492656777600, [7, 4, 2, 2, 1, 1, 1, 1, 1]) := by
  change next (a 49) = _
  rw [term49]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term51 : a 51 = (26985313555200, [8, 4, 2, 2, 1, 1, 1, 1, 1]) := by
  change next (a 50) = _
  rw [term50]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term52 : a 52 = (48910880818800, [4, 4, 2, 2, 1, 1, 1, 1, 1, 1]) := by
  change next (a 51) = _
  rw [term51]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term53 : a 53 = (97821761637600, [5, 4, 2, 2, 1, 1, 1, 1, 1, 1]) := by
  change next (a 52) = _
  rw [term52]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term54 : a 54 = (195643523275200, [6, 4, 2, 2, 1, 1, 1, 1, 1, 1]) := by
  change next (a 53) = _
  rw [term53]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term55 : a 55 = (391287046550400, [7, 4, 2, 2, 1, 1, 1, 1, 1, 1]) := by
  change next (a 54) = _
  rw [term54]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term56 : a 56 = (782574093100800, [8, 4, 2, 2, 1, 1, 1, 1, 1, 1]) := by
  change next (a 55) = _
  rw [term55]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term57 : a 57 = (1516237305382800, [4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by
  change next (a 56) = _
  rw [term56]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term58 : a 58 = (3032474610765600, [5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by
  change next (a 57) = _
  rw [term57]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term59 : a 59 = (6064949221531200, [6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by
  change next (a 58) = _
  rw [term58]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term60 : a 60 = (12129898443062400, [7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by
  change next (a 59) = _
  rw [term59]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term61 : a 61 = (24259796886124800, [8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by
  change next (a 60) = _
  rw [term60]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term62 : a 62 = (48519593772249600, [9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by
  change next (a 61) = _
  rw [term61]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem term63 : a 63 = (97039187544499200, [10, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1]) := by
  change next (a 62) = _
  rw [term62]
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330745.main) := by
  intro h
  have record := h.2 63 [6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1]
  rw [term63] at record
  exact (by decide +kernel : ¬ (64512 < 63360)) (record (by decide +kernel))

import OMAReductions.R_OeisA229232_conjecture_1_R1
/-! Hamilton cycles checked by paired rotations with a computable left inverse. -/
namespace CircleRacer

def pairOK (p : ℕ × ℕ) := decide (p.1 * p.2 - 1).Prime

def good (n : ℕ) (l : List ℕ) := (l.zip (l.rotate (n-1))).all pairOK

theorem good_rotate (n : ℕ) (l : List ℕ) (j : ℕ) (h : good n l = true) :
    good n (l.rotate j) = true := by
  have he : ((l.rotate j).zip ((l.rotate j).rotate (n-1))) = (l.zip (l.rotate (n-1))).rotate j := by
    change List.zipWith Prod.mk _ _ = (List.zipWith Prod.mk l (l.rotate (n-1))).rotate j
    rw [List.zipWith_rotate_distrib _ _ _ _ (by simp), List.rotate_rotate, List.rotate_rotate, Nat.add_comm j]
  unfold good at *
  rw [he, List.all_eq_true]
  intro x hx
  exact List.all_eq_true.mp h x ((List.rotate_perm _ j).mem_iff.mp hx)

def spin (a : List ℕ) (j : ℕ) := a.drop (j%a.length) ++ a.take (j%a.length)
theorem spin_eq (a : List ℕ) (j : ℕ) : spin a j = a.rotate j := List.rotate_eq_drop_append_take_mod.symm

def largeFac : ℕ := 6689502913449127057588118054090372586752746333138029810295671352301633557244962989366874165271984981308157637893214090552534408589408121859898481114389650005964960521256960000000000000000000000000000
theorem largeFac_eq : largeFac = Nat.factorial 120 := by decide +kernel

def test (x : ℕ) : Bool :=
  if x ≤ 120 then decide x.Prime else Nat.gcd x largeFac == 1

theorem test_iff {x : ℕ} (bound : x ≤ 14400) : test x = true ↔ x.Prime := by
  unfold test
  split
  · simp
  next hx =>
    rw [beq_iff_eq, largeFac_eq]
    change x.Coprime (Nat.factorial 120) ↔ x.Prime
    constructor
    · intro hc
      by_contra hn
      have hsq := Nat.minFac_sq_le_self (n := x) (by omega) hn
      have hm : x.minFac ≤ 120 := by
        by_contra! h
        have h' : 121 ≤ x.minFac := by omega
        have := Nat.mul_le_mul h' h'
        nlinarith
      have hp := Nat.minFac_prime (n := x) (by omega)
      have heq := Nat.eq_one_of_dvd_coprimes hc (Nat.minFac_dvd x) (hp.dvd_factorial.mpr hm)
      exact hp.ne_one heq
    · intro hp
      exact hp.coprime_iff_not_dvd.mpr fun h => hx (hp.dvd_factorial.mp h)


def quickOK (p : ℕ × ℕ) := decide (p.1 * p.2 - 1 ≤ 14400) && test (p.1 * p.2 - 1)

def fastGood (n : ℕ) (a : List ℕ) := (a.zip (spin a (n-1))).all quickOK
theorem fast_good (n : ℕ) (a : List ℕ) (h : fastGood n a = true) : good n a = true := by
  simp only [fastGood,spin_eq,List.all_eq_true] at h
  apply List.all_eq_true.mpr
  intro p hp
  have t := h p hp
  simp only [quickOK,Bool.and_eq_true,decide_eq_true_eq] at t
  exact decide_eq_true (test_iff t.1 |>.mp t.2)

def row (n : ℕ) (a b : List ℕ) (j : ℕ) :=
  if j<n then spin a j else spin b (j-n)

theorem same_rot {a : List ℕ} (ha : a.Nodup) {n i j : ℕ} (len : a.length=n)
    (hi : i<n) (hj : j<n) (he : a.rotate i = a.rotate j) : i=j := by
  have h0 : 0 < (a.rotate i).length := by simp [len]; omega
  have eq := List.getElem_of_eq he (i := 0) h0
  simp only [List.getElem_rotate, zero_add, len, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at eq
  exact ha.getElem_inj_iff.mp eq

theorem incr {i n : ℕ} (h : i<n) : (1+i)%n = if 1+i=n then 0 else 1+i := by
  split
  next h' => rw [h',Nat.mod_self]
  next h' => apply Nat.mod_eq_of_lt; omega

theorem opposite {a : List ℕ} (ha : a.Nodup) {n i j : ℕ} (hn : 3≤n) (len : a.length=n)
    (hi : i<n) (hj : j<n) : a.rotate i ≠ a.reverse.rotate j := by
  intro he
  have h0 : 0 < (a.rotate i).length := by simp [len]; omega
  have h1 : 1 < (a.rotate i).length := by simp [len]; omega
  have e0 := List.getElem_of_eq he (i := 0) h0
  have e1 := List.getElem_of_eq he (i := 1) h1
  simp only [List.getElem_rotate, List.getElem_reverse, List.length_reverse, zero_add, len,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e0 e1
  have a0 := ha.getElem_inj_iff.mp e0
  have a1 := ha.getElem_inj_iff.mp e1
  simp only [incr hi, incr hj] at a0 a1
  split at a1 <;> split at a1 <;> omega

theorem positive {n : ℕ} (hn : 3≤n) (a : List ℕ)
    (ha : a.Perm ((List.range n).map (·+1)))
    (ga : fastGood n a = true) (gb : fastGood n a.reverse = true) : 0 < OeisA229232.a n := by
  have ga := fast_good n a ga
  have gb := fast_good n a.reverse gb
  have hb := a.reverse_perm.trans ha
  have len : a.length = n := by simpa using ha.length_eq
  have hnd : a.Nodup := ha.nodup_iff.mpr (List.nodup_range.map (fun _ _ h => Nat.succ.inj h))
  classical
  let L := (((List.range n).map (·+1)).permutations').filter (good n)
  have hmem (j : Fin (2*n)) : row n a a.reverse j ∈ L := by
    apply List.mem_filter.mpr
    simp only [row,spin_eq]
    split
    · exact ⟨List.mem_permutations'.mpr ((List.rotate_perm ..).trans ha),good_rotate n a _ ga⟩
    · exact ⟨List.mem_permutations'.mpr ((List.rotate_perm ..).trans hb),good_rotate n a.reverse _ gb⟩
  let f (j : Fin (2*n)) : { l // l ∈ L.toFinset } :=
    ⟨row n a a.reverse j, List.mem_toFinset.mpr (hmem j)⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    have he : row n a a.reverse i = row n a a.reverse j := congrArg Subtype.val hij
    simp only [row,spin_eq] at he
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · simp [hi,hj] at he
      exact same_rot hnd len hi hj he
    · rw [if_pos hi, if_neg hj] at he
      exact (opposite hnd hn len hi (by omega) he).elim
    · rw [if_neg hi, if_pos hj] at he
      exact (opposite hnd hn len hj (by omega) he.symm).elim
    · rw [if_neg hi,if_neg hj] at he
      have eq := same_rot (show a.reverse.Nodup by simpa using hnd) (by simpa using len) (by omega : i.val-n < n) (by omega : j.val-n < n) he
      omega
  have hsize := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin, Fintype.card_coe] at hsize
  have hl : 2*n ≤ L.length := hsize.trans (List.toFinset_card_le L)
  unfold OeisA229232.a
  rw [if_neg (by omega)]
  change 0 < L.length / (2*n)
  exact Nat.div_pos hl (by omega)
end CircleRacer

namespace CircleRacer
def cycle6 : List ℕ := [1,3,2,6,5,4]
set_option maxRecDepth 8000 in
theorem pos6 : 0 < OeisA229232.a 6 := positive (n:=6) (by decide) cycle6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle7 : List ℕ := [1,3,2,7,6,5,4]
set_option maxRecDepth 8000 in
theorem pos7 : 0 < OeisA229232.a 7 := positive (n:=7) (by decide) cycle7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle8 : List ℕ := [1,8,3,2,7,6,5,4]
set_option maxRecDepth 8000 in
theorem pos8 : 0 < OeisA229232.a 8 := positive (n:=8) (by decide) cycle8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle9 : List ℕ := [1,3,8,9,2,7,6,5,4]
set_option maxRecDepth 8000 in
theorem pos9 : 0 < OeisA229232.a 9 := positive (n:=9) (by decide) cycle9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle10 : List ℕ := [1,4,5,6,7,2,9,10,3,8]
set_option maxRecDepth 8000 in
theorem pos10 : 0 < OeisA229232.a 10 := positive (n:=10) (by decide) cycle10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle11 : List ℕ := [1,3,2,7,6,5,4,11,10,9,8]
set_option maxRecDepth 8000 in
theorem pos11 : 0 < OeisA229232.a 11 := positive (n:=11) (by decide) cycle11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle12 : List ℕ := [1,8,9,2,7,6,5,12,11,10,3,4]
set_option maxRecDepth 8000 in
theorem pos12 : 0 < OeisA229232.a 12 := positive (n:=12) (by decide) cycle12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle14 : List ℕ := [1,4,5,12,11,10,9,2,7,6,3,14,13,8]
set_option maxRecDepth 8000 in
theorem pos14 : 0 < OeisA229232.a 14 := positive (n:=14) (by decide) cycle14 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle15 : List ℕ := [1,3,8,13,14,7,2,9,10,11,4,5,6,15,12]
set_option maxRecDepth 8000 in
theorem pos15 : 0 < OeisA229232.a 15 := positive (n:=15) (by decide) cycle15 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle16 : List ℕ := [1,8,13,14,7,2,9,10,11,12,15,16,5,4,3,6]
set_option maxRecDepth 8000 in
theorem pos16 : 0 < OeisA229232.a 16 := positive (n:=16) (by decide) cycle16 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle17 : List ℕ := [1,3,14,13,8,9,2,7,12,11,10,15,16,5,4,17,6]
set_option maxRecDepth 8000 in
theorem pos17 : 0 < OeisA229232.a 17 := positive (n:=17) (by decide) cycle17 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle18 : List ℕ := [1,14,13,8,9,10,11,18,5,16,17,4,15,12,7,2,3,6]
set_option maxRecDepth 8000 in
theorem pos18 : 0 < OeisA229232.a 18 := positive (n:=18) (by decide) cycle18 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle19 : List ℕ := [1,3,16,17,4,11,10,9,8,13,14,7,2,19,6,15,12,5,18]
set_option maxRecDepth 8000 in
theorem pos19 : 0 < OeisA229232.a 19 := positive (n:=19) (by decide) cycle19 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle20 : List ℕ := [1,14,13,8,19,20,7,2,9,10,11,12,5,18,15,16,17,4,3,6]
set_option maxRecDepth 8000 in
theorem pos20 : 0 < OeisA229232.a 20 := positive (n:=20) (by decide) cycle20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle21 : List ℕ := [1,3,10,11,18,13,14,7,20,9,2,19,8,21,12,15,16,17,4,5,6]
set_option maxRecDepth 8000 in
theorem pos21 : 0 < OeisA229232.a 21 := positive (n:=21) (by decide) cycle21 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle22 : List ℕ := [1,14,13,18,11,10,15,16,17,22,5,4,21,12,7,2,19,20,9,8,3,6]
set_option maxRecDepth 8000 in
theorem pos22 : 0 < OeisA229232.a 22 := positive (n:=22) (by decide) cycle22 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle23 : List ℕ := [1,3,16,23,10,11,18,13,14,7,2,15,4,17,22,5,6,19,12,9,20,21,8]
set_option maxRecDepth 8000 in
theorem pos23 : 0 < OeisA229232.a 23 := positive (n:=23) (by decide) cycle23 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle24 : List ℕ := [1,14,13,18,11,22,17,16,23,10,15,4,5,6,9,2,7,12,19,20,21,8,3,24]
set_option maxRecDepth 8000 in
theorem pos24 : 0 < OeisA229232.a 24 := positive (n:=24) (by decide) cycle24 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle25 : List ℕ := [1,3,10,23,16,17,22,5,4,11,18,13,14,25,24,15,6,7,2,9,12,21,20,19,8]
set_option maxRecDepth 8000 in
theorem pos25 : 0 < OeisA229232.a 25 := positive (n:=25) (by decide) cycle25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle26 : List ℕ := [1,14,13,26,7,2,19,8,25,20,21,24,11,22,9,10,23,16,17,4,15,12,5,6,3,18]
set_option maxRecDepth 8000 in
theorem pos26 : 0 < OeisA229232.a 26 := positive (n:=26) (by decide) cycle26 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle27 : List ℕ := [1,3,10,23,16,17,22,11,18,5,4,27,26,13,14,25,24,15,2,21,8,19,6,9,12,7,20]
set_option maxRecDepth 8000 in
theorem pos27 : 0 < OeisA229232.a 27 := positive (n:=27) (by decide) cycle27 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle28 : List ℕ := [1,14,13,26,7,20,19,8,25,18,11,24,21,12,5,22,17,4,27,16,23,28,9,2,15,10,3,6]
set_option maxRecDepth 8000 in
theorem pos28 : 0 < OeisA229232.a 28 := positive (n:=28) (by decide) cycle28 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle29 : List ℕ := [1,3,10,23,16,17,22,27,26,13,14,7,2,19,8,9,20,25,6,29,28,5,18,15,4,11,24,21,12]
set_option maxRecDepth 8000 in
theorem pos29 : 0 < OeisA229232.a 29 := positive (n:=29) (by decide) cycle29 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle30 : List ℕ := [1,14,25,20,19,8,13,26,7,2,21,22,17,30,9,12,29,28,23,6,5,16,27,10,11,4,15,24,3,18]
set_option maxRecDepth 8000 in
theorem pos30 : 0 < OeisA229232.a 30 := positive (n:=30) (by decide) cycle30 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle31 : List ℕ := [1,3,10,23,16,29,28,11,22,17,4,5,18,13,26,27,30,15,12,9,6,19,2,7,14,31,20,25,24,21,8]
set_option maxRecDepth 8000 in
theorem pos31 : 0 < OeisA229232.a 31 := positive (n:=31) (by decide) cycle31 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle32 : List ℕ := [1,32,19,8,25,20,31,14,13,26,7,2,21,24,27,22,17,16,23,10,11,4,5,18,29,12,15,28,9,6,3,30]
set_option maxRecDepth 8000 in
theorem pos32 : 0 < OeisA229232.a 32 := positive (n:=32) (by decide) cycle32 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle33 : List ℕ := [1,3,10,23,16,17,22,11,28,29,12,5,4,27,26,33,18,13,14,21,8,25,24,15,2,31,32,7,6,19,30,9,20]
set_option maxRecDepth 8000 in
theorem pos33 : 0 < OeisA229232.a 33 := positive (n:=33) (by decide) cycle33 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle34 : List ℕ := [1,32,31,2,19,20,7,26,33,14,13,8,25,18,29,16,23,10,27,24,21,22,11,34,17,4,15,12,9,28,5,30,3,6]
set_option maxRecDepth 8000 in
theorem pos34 : 0 < OeisA229232.a 34 := positive (n:=34) (by decide) cycle34 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle35 : List ℕ := [1,3,34,17,16,23,10,35,22,11,28,29,18,5,4,27,32,31,30,13,26,33,14,25,8,21,24,15,2,19,6,7,12,9,20]
set_option maxRecDepth 8000 in
theorem pos35 : 0 < OeisA229232.a 35 := positive (n:=35) (by decide) cycle35 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle36 : List ℕ := [1,32,31,2,19,8,25,14,13,26,7,20,33,36,23,10,9,6,29,18,5,16,17,34,11,28,21,22,27,30,15,12,35,24,3,4]
set_option maxRecDepth 8000 in
theorem pos36 : 0 < OeisA229232.a 36 := positive (n:=36) (by decide) cycle36 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle37 : List ℕ := [1,3,34,17,16,29,28,23,10,11,22,35,36,5,4,27,26,33,18,13,8,25,14,21,24,37,20,31,2,7,32,15,12,19,30,9,6]
set_option maxRecDepth 8000 in
theorem pos37 : 0 < OeisA229232.a 37 := positive (n:=37) (by decide) cycle37 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle38 : List ℕ := [1,38,21,22,17,34,11,10,23,16,29,28,5,4,35,12,37,2,9,26,27,36,19,32,7,6,15,30,31,24,13,14,33,20,25,18,3,8]
set_option maxRecDepth 8000 in
theorem pos38 : 0 < OeisA229232.a 38 := positive (n:=38) (by decide) cycle38 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle39 : List ℕ := [1,3,34,17,16,23,10,35,22,11,28,29,18,25,14,13,36,5,4,33,8,39,38,21,12,37,24,27,26,9,6,15,30,19,2,31,20,7,32]
set_option maxRecDepth 8000 in
theorem pos39 : 0 < OeisA229232.a 39 := positive (n:=39) (by decide) cycle39 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle40 : List ℕ := [1,38,39,26,13,8,25,14,33,18,29,16,17,34,11,22,21,40,23,28,5,36,35,4,27,10,9,6,7,32,19,12,15,2,31,24,37,20,3,30]
set_option maxRecDepth 8000 in
theorem pos40 : 0 < OeisA229232.a 40 := positive (n:=40) (by decide) cycle40 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle41 : List ℕ := [1,3,34,17,16,29,28,23,10,41,4,11,22,35,36,27,32,19,2,37,30,5,40,9,12,15,38,39,26,7,6,33,18,13,8,25,14,21,24,31,20]
set_option maxRecDepth 8000 in
theorem pos41 : 0 < OeisA229232.a 41 := positive (n:=41) (by decide) cycle41 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle42 : List ℕ := [1,38,39,26,13,14,25,8,33,36,23,16,29,18,31,32,19,42,7,20,37,2,27,10,41,24,21,40,35,22,17,34,11,4,5,12,15,28,9,6,3,30]
set_option maxRecDepth 8000 in
theorem pos42 : 0 < OeisA229232.a 42 := positive (n:=42) (by decide) cycle42 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle43 : List ℕ := [1,3,34,17,16,23,28,29,42,37,2,31,32,19,36,13,14,25,8,33,20,7,26,43,18,5,6,9,22,39,38,21,40,11,12,15,10,41,24,35,4,27,30]
set_option maxRecDepth 8000 in
theorem pos43 : 0 < OeisA229232.a 43 := positive (n:=43) (by decide) cycle43 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle44 : List ℕ := [1,38,39,26,43,14,13,8,25,18,29,16,23,28,5,22,17,34,11,40,33,36,35,10,41,4,21,42,31,32,27,24,37,44,15,30,9,2,19,12,7,20,3,6]
set_option maxRecDepth 8000 in
theorem pos44 : 0 < OeisA229232.a 44 := positive (n:=44) (by decide) cycle44 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle45 : List ℕ := [1,3,34,17,16,23,28,29,42,41,10,11,22,35,40,39,38,21,4,5,36,45,32,27,2,37,44,7,12,19,8,9,26,15,6,33,20,25,24,43,14,13,30,31,18]
set_option maxRecDepth 8000 in
theorem pos45 : 0 < OeisA229232.a 45 := positive (n:=45) (by decide) cycle45 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle46 : List ℕ := [1,38,39,22,17,34,11,40,23,16,29,28,5,46,35,10,41,4,27,26,43,18,33,36,13,14,25,8,9,30,31,32,45,44,15,6,3,2,19,42,37,12,7,24,21,20]
set_option maxRecDepth 8000 in
theorem pos46 : 0 < OeisA229232.a 46 := positive (n:=46) (by decide) cycle46 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle47 : List ℕ := [1,3,46,47,34,17,16,29,28,23,10,41,4,11,22,35,40,5,36,27,32,31,2,45,38,39,18,15,26,9,12,21,8,19,42,25,6,33,44,7,14,13,30,37,20,43,24]
set_option maxRecDepth 8000 in
theorem pos47 : 0 < OeisA229232.a 47 := positive (n:=47) (by decide) cycle47 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle48 : List ℕ := [1,38,39,26,43,14,25,8,13,44,37,20,33,48,31,32,7,36,23,40,9,2,19,42,41,10,27,24,21,22,35,46,45,28,29,12,11,18,5,16,47,34,17,4,15,6,3,30]
set_option maxRecDepth 8000 in
theorem pos48 : 0 < OeisA229232.a 48 := positive (n:=48) (by decide) cycle48 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle49 : List ℕ := [1,3,46,47,34,17,16,29,28,23,36,13,14,25,8,33,44,37,20,43,26,7,32,49,38,45,6,19,2,27,22,9,48,31,18,5,30,35,40,39,10,15,12,11,4,41,24,21,42]
set_option maxRecDepth 8000 in
theorem pos49 : 0 < OeisA229232.a 49 := positive (n:=49) (by decide) cycle49 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle50 : List ℕ := [1,38,49,32,31,50,25,14,13,26,43,48,23,36,33,8,19,20,7,44,37,2,27,16,29,18,45,46,47,34,17,6,9,22,5,28,39,40,21,42,11,12,15,10,41,24,35,4,3,30]
set_option maxRecDepth 8000 in
theorem pos50 : 0 < OeisA229232.a 50 := positive (n:=50) (by decide) cycle50 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle51 : List ℕ := [1,3,46,35,22,17,34,47,16,29,28,23,36,5,40,11,10,41,4,27,32,49,38,45,44,13,26,33,14,43,18,39,8,25,6,15,30,19,48,9,12,37,2,21,50,7,20,51,24,31,42]
set_option maxRecDepth 8000 in
theorem pos51 : 0 < OeisA229232.a 51 := positive (n:=51) (by decide) cycle51 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle52 : List ℕ := [1,38,49,32,19,8,25,50,31,14,13,26,43,48,23,36,33,20,7,44,37,2,27,16,29,18,45,46,35,10,51,34,17,52,41,24,3,30,9,6,15,28,39,42,47,40,11,22,21,12,5,4]
set_option maxRecDepth 8000 in
theorem pos52 : 0 < OeisA229232.a 52 := positive (n:=52) (by decide) cycle52 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle53 : List ℕ := [1,3,46,53,34,17,52,41,4,35,22,47,16,29,28,23,10,11,40,5,36,27,32,49,38,45,44,37,12,39,26,13,30,15,18,43,6,33,8,19,48,9,2,51,50,31,14,7,24,21,42,25,20]
set_option maxRecDepth 8000 in
theorem pos53 : 0 < OeisA229232.a 53 := positive (n:=53) (by decide) cycle53 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle54 : List ℕ := [1,38,49,32,19,8,25,50,31,14,13,26,43,20,33,44,7,36,23,48,53,46,47,34,17,16,29,6,45,52,39,18,5,22,27,2,37,42,21,28,9,40,51,54,11,12,41,10,15,24,35,30,3,4]
set_option maxRecDepth 8000 in
theorem pos54 : 0 < OeisA229232.a 54 := positive (n:=54) (by decide) cycle54 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle55 : List ℕ := [1,3,46,47,34,17,52,41,10,23,16,29,28,53,36,35,22,27,4,11,40,5,54,13,26,43,30,37,44,33,14,25,18,45,38,49,32,15,6,39,48,31,24,51,50,9,20,7,2,55,42,21,12,19,8]
set_option maxRecDepth 8000 in
theorem pos55 : 0 < OeisA229232.a 55 := positive (n:=55) (by decide) cycle55 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle56 : List ℕ := [1,38,49,32,31,50,25,56,13,14,43,26,55,8,19,20,37,2,7,44,33,36,27,24,21,52,17,22,9,48,23,16,29,42,51,34,47,40,39,12,41,30,35,46,53,54,11,10,15,28,45,6,5,18,3,4]
set_option maxRecDepth 8000 in
theorem pos56 : 0 < OeisA229232.a 56 := positive (n:=56) (by decide) cycle56 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle57 : List ℕ := [1,3,34,17,52,41,10,23,16,29,28,53,46,47,22,11,54,35,40,51,50,39,38,49,48,5,36,45,4,21,8,13,18,33,44,27,56,25,14,43,26,55,24,37,42,31,20,7,2,9,6,19,12,15,30,57,32]
set_option maxRecDepth 8000 in
theorem pos57 : 0 < OeisA229232.a 57 := positive (n:=57) (by decide) cycle57 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle58 : List ℕ := [1,38,49,32,31,50,25,56,55,14,43,26,13,8,19,20,7,36,23,48,33,44,37,54,53,46,35,58,41,52,17,34,51,40,47,22,27,2,9,30,57,10,39,42,21,24,11,12,29,16,5,28,15,18,45,6,3,4]
set_option maxRecDepth 8000 in
theorem pos58 : 0 < OeisA229232.a 58 := positive (n:=58) (by decide) cycle58 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle59 : List ℕ := [1,3,34,17,52,59,46,47,22,35,58,41,10,23,16,29,28,53,54,11,40,51,50,39,38,49,48,5,4,21,12,37,44,27,36,45,32,7,2,55,42,19,8,9,20,31,30,57,56,25,14,13,24,15,26,33,6,43,18]
set_option maxRecDepth 8000 in
theorem pos59 : 0 < OeisA229232.a 59 := positive (n:=59) (by decide) cycle59 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle60 : List ℕ := [1,38,49,32,31,50,25,56,19,20,37,44,13,14,43,26,7,36,23,48,33,58,51,34,53,54,55,8,9,2,27,10,41,24,57,52,17,16,29,42,59,46,45,18,3,28,39,6,15,30,47,60,21,22,5,40,11,4,35,12]
set_option maxRecDepth 8000 in
theorem pos60 : 0 < OeisA229232.a 60 := positive (n:=60) (by decide) cycle60 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle61 : List ℕ := [1,3,34,17,52,59,46,53,28,29,16,23,36,5,22,47,40,11,54,35,58,41,10,51,50,61,44,37,30,13,56,27,4,57,26,9,8,33,20,19,48,43,14,31,2,21,24,25,18,15,32,7,6,49,12,55,42,39,38,45,60]
set_option maxRecDepth 8000 in
theorem pos61 : 0 < OeisA229232.a 61 := positive (n:=61) (by decide) cycle61 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle62 : List ℕ := [1,38,49,32,61,50,31,14,43,26,13,56,55,54,53,34,17,52,59,46,47,22,27,16,29,18,25,8,19,36,23,48,5,28,11,40,33,44,51,20,37,30,9,58,35,10,39,6,3,60,45,2,7,42,41,12,21,4,57,24,15,62]
set_option maxRecDepth 8000 in
theorem pos62 : 0 < OeisA229232.a 62 := positive (n:=62) (by decide) cycle62 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle63 : List ℕ := [1,3,58,41,52,59,46,53,34,17,22,47,16,29,28,23,10,11,40,35,54,5,4,27,36,13,56,63,38,49,18,61,44,51,50,25,14,33,48,31,20,43,30,37,24,57,26,9,6,15,2,19,32,55,8,45,42,39,60,21,12,7,62]
set_option maxRecDepth 8000 in
theorem pos63 : 0 < OeisA229232.a 63 := positive (n:=63) (by decide) cycle63 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle64 : List ℕ := [1,38,49,62,37,54,13,44,61,32,31,50,25,14,43,26,55,56,19,8,63,34,17,64,53,46,59,52,57,16,29,18,33,20,7,36,23,48,5,22,47,6,39,40,51,42,45,28,11,10,9,58,35,12,15,2,21,24,41,30,27,4,3,60]
set_option maxRecDepth 8000 in
theorem pos64 : 0 < OeisA229232.a 64 := positive (n:=64) (by decide) cycle64 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle65 : List ℕ := [1,3,34,17,64,23,16,29,28,53,46,59,52,41,58,65,22,47,40,11,54,35,10,51,50,61,44,37,20,43,14,13,36,5,30,31,18,25,42,19,48,33,56,27,4,63,24,57,26,9,8,39,6,7,2,15,62,45,32,49,12,21,38,55,60]
set_option maxRecDepth 8000 in
theorem pos65 : 0 < OeisA229232.a 65 := positive (n:=65) (by decide) cycle65 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle66 : List ℕ := [1,38,49,32,61,50,31,14,25,62,37,44,13,54,55,56,19,8,33,64,23,40,47,34,53,46,59,52,17,16,29,18,43,20,51,48,5,36,63,26,7,66,65,22,39,6,9,28,15,2,45,58,21,42,11,12,57,10,35,30,41,4,27,60,3,24]
set_option maxRecDepth 8000 in
theorem pos66 : 0 < OeisA229232.a 66 := positive (n:=66) (by decide) cycle66 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle67 : List ℕ := [1,3,64,23,16,29,28,53,34,17,52,59,46,47,22,65,58,41,10,11,40,5,54,35,4,27,36,67,66,13,44,51,50,61,32,45,38,49,18,31,48,39,60,43,30,63,26,33,14,55,56,57,2,15,24,37,62,7,42,21,12,19,6,9,20,25,8]
set_option maxRecDepth 8000 in
theorem pos67 : 0 < OeisA229232.a 67 := positive (n:=67) (by decide) cycle67 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle68 : List ℕ := [1,38,49,68,19,32,61,50,31,2,37,44,51,34,17,64,23,16,29,28,53,46,59,52,41,58,65,48,43,20,25,62,67,54,5,22,47,40,21,42,11,18,39,10,45,6,9,8,33,56,15,12,55,26,27,36,7,60,35,4,63,66,57,14,13,30,3,24]
set_option maxRecDepth 8000 in
theorem pos68 : 0 < OeisA229232.a 68 := positive (n:=68) (by decide) cycle68 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle69 : List ℕ := [1,3,64,23,10,41,58,65,16,29,66,43,26,67,54,53,34,17,52,59,46,47,22,35,40,11,28,5,4,27,36,13,44,37,30,57,56,33,14,61,18,31,48,51,24,63,20,9,50,25,8,19,6,39,42,45,62,7,2,21,60,49,38,15,12,55,32,69,68]
set_option maxRecDepth 8000 in
theorem pos69 : 0 < OeisA229232.a 69 := positive (n:=69) (by decide) cycle69 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle70 : List ℕ := [1,38,49,68,69,58,41,52,59,46,47,34,17,64,23,16,29,28,53,70,65,22,5,40,11,54,51,10,35,4,27,36,67,66,37,44,13,56,33,26,63,48,61,32,19,30,15,18,43,6,45,2,9,12,57,62,39,8,55,60,7,42,21,50,25,14,31,20,3,24]
set_option maxRecDepth 8000 in
theorem pos70 : 0 < OeisA229232.a 70 := positive (n:=70) (by decide) cycle70 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle71 : List ℕ := [1,3,34,17,64,23,16,29,66,37,44,61,50,31,20,43,14,67,26,13,54,53,46,59,52,71,28,51,58,41,10,35,22,47,40,11,18,5,70,65,36,27,30,9,48,33,4,63,56,57,24,25,8,19,68,21,42,69,2,55,38,45,60,39,62,49,32,7,6,15,12]
set_option maxRecDepth 8000 in
theorem pos71 : 0 < OeisA229232.a 71 := positive (n:=71) (by decide) cycle71 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle72 : List ℕ := [1,38,49,68,13,44,61,50,31,32,67,26,43,14,55,56,25,8,19,20,37,62,7,66,29,72,69,2,27,36,63,34,17,64,23,16,47,46,59,22,65,70,53,54,51,48,33,58,35,40,5,6,9,30,71,52,57,42,21,28,45,60,39,12,41,10,11,4,15,24,3,18]
set_option maxRecDepth 8000 in
theorem pos72 : 0 < OeisA229232.a 72 := positive (n:=72) (by decide) cycle72 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle73 : List ℕ := [1,3,64,23,16,17,34,47,46,59,22,65,58,41,52,71,10,35,40,11,54,53,70,29,28,5,4,27,36,67,66,73,20,51,44,37,72,61,50,31,48,43,30,9,26,13,18,33,14,63,56,57,24,25,8,39,6,19,42,7,62,45,32,15,2,49,38,69,12,21,60,55,68]
set_option maxRecDepth 8000 in
theorem pos73 : 0 < OeisA229232.a 73 := positive (n:=73) (by decide) cycle73 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle74 : List ℕ := [1,38,49,68,25,62,37,44,61,50,31,74,67,32,69,58,41,52,59,46,47,34,17,64,53,54,71,18,29,72,51,28,23,16,45,10,11,40,35,22,5,70,65,42,39,48,43,6,15,4,33,36,27,26,13,30,19,56,9,8,55,2,57,12,21,24,7,66,73,20,63,60,3,14]
set_option maxRecDepth 8000 in
theorem pos74 : 0 < OeisA229232.a 74 := positive (n:=74) (by decide) cycle74 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle75 : List ℕ := [1,3,64,23,16,29,70,59,46,47,34,53,28,71,52,17,22,65,58,41,10,11,40,35,54,5,4,27,36,67,66,73,14,13,44,61,74,43,18,31,30,37,24,51,50,25,20,63,56,57,26,33,48,9,72,75,8,19,68,69,2,15,6,39,42,7,12,55,32,49,62,45,38,21,60]
set_option maxRecDepth 8000 in
theorem pos75 : 0 < OeisA229232.a 75 := positive (n:=75) (by decide) cycle75 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle76 : List ℕ := [1,38,49,62,67,74,61,50,31,32,69,58,41,52,59,46,47,34,17,64,53,76,23,16,29,70,71,54,37,72,65,22,5,48,51,40,11,28,39,10,35,12,9,66,73,20,43,18,45,42,21,4,57,2,19,30,15,6,7,26,27,44,75,36,13,68,33,56,63,60,25,8,55,24,3,14]
set_option maxRecDepth 8000 in
theorem pos76 : 0 < OeisA229232.a 76 := positive (n:=76) (by decide) cycle76 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle77 : List ℕ := [1,3,64,23,76,59,46,47,34,17,16,29,70,53,28,71,52,41,58,65,22,77,10,11,40,35,54,5,4,27,36,67,66,73,20,51,50,61,44,37,72,75,62,9,48,39,38,49,18,31,74,45,32,69,2,7,12,21,42,19,6,43,60,25,8,33,68,55,26,15,56,63,30,13,24,57,14]
set_option maxRecDepth 8000 in
theorem pos77 : 0 < OeisA229232.a 77 := positive (n:=77) (by decide) cycle77 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle78 : List ℕ := [1,38,49,62,37,44,61,50,25,68,13,56,69,58,41,52,59,46,47,34,17,64,23,76,53,54,71,70,29,16,77,22,65,72,51,10,35,40,11,28,5,18,39,48,31,78,73,66,9,12,15,30,19,42,57,74,43,20,21,4,27,2,45,32,75,8,33,6,3,36,55,26,67,24,63,60,7,14]
set_option maxRecDepth 8000 in
theorem pos78 : 0 < OeisA229232.a 78 := positive (n:=78) (by decide) cycle78 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle79 : List ℕ := [1,3,64,23,16,29,76,59,46,47,34,17,22,77,52,71,10,41,58,65,70,53,28,11,40,35,54,51,50,61,44,37,72,5,4,27,74,67,66,73,78,13,36,79,38,69,56,57,30,43,24,63,26,9,48,31,14,33,20,75,32,15,18,45,2,7,62,49,6,39,60,25,68,19,12,21,42,55,8]
set_option maxRecDepth 8000 in
theorem pos79 : 0 < OeisA229232.a 79 := positive (n:=79) (by decide) cycle79 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle80 : List ℕ := [1,74,61,50,31,32,67,62,37,44,7,14,73,80,49,38,79,26,43,66,29,72,17,64,23,16,65,58,41,52,59,22,47,34,77,76,53,46,57,70,71,54,13,18,25,20,75,6,45,10,51,42,11,28,39,40,5,48,9,78,35,36,33,8,19,12,69,30,27,56,55,2,15,68,63,60,21,4,3,24]
set_option maxRecDepth 8000 in
theorem pos80 : 0 < OeisA229232.a 80 := positive (n:=80) (by decide) cycle80 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle81 : List ℕ := [1,3,64,23,16,29,76,59,46,47,34,17,22,77,52,41,58,65,66,73,80,13,44,61,74,43,14,67,26,79,38,63,56,27,36,53,70,71,10,57,4,35,30,37,54,5,40,11,24,31,18,33,48,51,50,55,60,25,42,39,8,45,28,69,78,81,68,21,20,75,32,19,72,9,2,7,62,15,6,49,12]
set_option maxRecDepth 8000 in
theorem pos81 : 0 < OeisA229232.a 81 := positive (n:=81) (by decide) cycle81 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle82 : List ℕ := [1,38,79,56,19,68,49,80,73,20,43,74,61,50,25,62,67,14,31,32,81,34,17,64,23,48,51,72,37,44,7,26,13,66,65,58,33,8,55,36,63,46,75,2,69,78,53,54,41,82,29,42,59,70,27,16,57,24,21,52,71,18,45,28,11,60,3,10,39,76,77,4,15,6,5,22,47,40,35,12,9,30]
set_option maxRecDepth 8000 in
theorem pos82 : 0 < OeisA229232.a 82 := positive (n:=82) (by decide) cycle82 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle83 : List ℕ := [1,3,64,23,76,59,46,53,34,17,52,77,22,47,82,29,16,83,40,11,70,71,28,5,4,41,10,81,54,35,58,65,66,73,80,51,50,61,72,37,44,27,74,67,36,79,38,45,18,13,30,43,26,63,56,57,24,15,48,31,14,33,20,9,2,7,62,75,32,49,6,25,60,69,78,39,8,19,68,55,12,21,42]
set_option maxRecDepth 8000 in
theorem pos83 : 0 < OeisA229232.a 83 := positive (n:=83) (by decide) cycle83 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle84 : List ℕ := [1,38,79,56,19,68,49,80,73,20,37,44,61,74,43,26,67,62,25,50,31,14,13,66,83,58,33,64,65,48,23,36,7,32,55,8,63,46,59,70,81,34,75,72,29,82,69,2,51,42,41,54,53,78,21,52,71,18,45,28,11,24,57,10,39,40,9,12,15,6,77,76,5,22,35,4,17,16,47,30,27,60,3,84]
set_option maxRecDepth 8000 in
theorem pos84 : 0 < OeisA229232.a 84 := positive (n:=84) (by decide) cycle84 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle85 : List ℕ := [1,3,64,23,76,59,46,53,34,17,22,47,82,29,16,77,52,41,58,83,40,11,70,71,10,35,4,5,54,67,74,61,50,81,28,51,80,73,66,65,72,37,44,27,84,13,36,79,38,45,18,43,26,39,78,31,42,69,30,57,62,49,48,9,2,75,32,15,56,19,6,85,12,7,24,55,8,33,14,25,20,21,60,63,68]
set_option maxRecDepth 8000 in
theorem pos85 : 0 < OeisA229232.a 85 := positive (n:=85) (by decide) cycle85 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle86 : List ℕ := [1,74,61,50,31,32,67,62,49,80,73,14,43,86,79,38,85,44,37,66,83,58,41,82,29,72,7,26,13,56,69,2,55,68,25,20,19,78,81,8,21,12,9,52,59,42,51,34,75,64,33,40,47,22,17,76,39,48,65,6,23,36,63,46,53,70,57,16,77,54,5,28,45,84,35,60,11,10,27,24,15,4,71,30,3,18]
set_option maxRecDepth 8000 in
theorem pos86 : 0 < OeisA229232.a 86 := positive (n:=86) (by decide) cycle86 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle87 : List ℕ := [1,3,64,23,76,59,46,47,82,29,16,17,34,53,28,71,52,41,58,83,10,77,22,65,70,11,40,35,4,5,54,81,50,61,18,31,74,67,66,73,78,39,80,51,48,43,14,87,84,27,44,13,36,45,38,79,26,33,8,63,86,75,20,9,30,37,72,21,62,57,24,25,56,85,6,15,68,19,42,55,2,7,32,69,60,49,12]
set_option maxRecDepth 8000 in
theorem pos87 : 0 < OeisA229232.a 87 := positive (n:=87) (by decide) cycle87 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle88 : List ℕ := [1,74,61,44,37,62,67,26,79,38,85,86,73,80,49,32,31,50,55,14,43,20,25,68,13,56,19,8,81,34,63,48,33,64,23,36,7,66,83,78,75,58,65,72,51,2,69,82,29,16,17,76,59,42,47,40,9,22,21,52,77,46,87,6,39,12,57,70,27,24,41,60,45,10,35,84,53,54,11,28,71,88,15,18,5,4,3,30]
set_option maxRecDepth 8000 in
theorem pos88 : 0 < OeisA229232.a 88 := positive (n:=88) (by decide) cycle88 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle89 : List ℕ := [1,3,64,23,76,89,82,29,88,71,52,59,46,47,16,17,34,77,22,65,58,83,40,35,10,41,54,53,70,11,28,81,50,61,74,67,66,73,80,51,44,37,72,5,4,27,84,87,62,57,30,43,18,31,14,13,24,25,78,69,42,21,20,79,36,45,2,75,32,7,26,39,60,49,38,55,12,19,8,9,86,63,56,15,68,33,6,85,48]
set_option maxRecDepth 8000 in
theorem pos89 : 0 < OeisA229232.a 89 := positive (n:=89) (by decide) cycle89 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle90 : List ℕ := [1,74,61,44,37,72,17,64,23,76,89,82,29,16,83,58,65,22,59,52,41,88,71,70,53,46,77,34,47,40,11,10,27,4,35,54,5,28,51,42,69,50,81,84,73,80,87,66,67,36,45,38,79,90,31,32,57,30,85,56,19,12,39,48,49,2,15,62,9,78,21,68,75,26,55,86,13,8,63,24,7,20,33,18,25,6,43,14,3,60]
set_option maxRecDepth 8000 in
theorem pos90 : 0 < OeisA229232.a 90 := positive (n:=90) (by decide) cycle90 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle91 : List ℕ := [1,3,64,17,34,47,82,89,76,59,46,77,22,65,16,83,58,41,52,71,88,29,70,23,10,11,40,35,54,53,28,81,50,61,74,67,66,73,80,51,44,91,38,79,36,27,4,5,84,45,18,13,78,39,26,43,48,31,42,57,30,69,32,49,72,37,12,19,90,87,2,9,56,15,62,75,6,85,86,7,24,55,8,33,60,63,14,25,68,21,20]
set_option maxRecDepth 8000 in
theorem pos91 : 0 < OeisA229232.a 91 := positive (n:=91) (by decide) cycle91 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle92 : List ℕ := [1,80,73,86,79,38,85,56,13,44,61,74,43,26,67,92,49,68,25,14,31,50,91,62,37,20,7,32,55,8,19,2,69,72,51,58,83,78,81,54,75,64,17,34,87,66,63,46,59,52,41,42,65,36,89,82,57,24,21,22,77,16,27,30,47,84,35,60,45,10,71,90,23,76,9,40,39,12,29,70,11,28,5,88,33,48,15,4,53,18,3,6]
set_option maxRecDepth 8000 in
theorem pos92 : 0 < OeisA229232.a 92 := positive (n:=92) (by decide) cycle92 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle93 : List ℕ := [1,3,64,23,76,89,82,41,88,29,16,83,58,65,22,59,46,47,34,17,52,77,40,35,10,71,70,11,4,53,28,5,54,81,92,51,80,73,66,67,74,61,72,37,44,27,84,91,50,87,86,43,18,13,36,79,56,57,24,25,42,45,62,7,26,39,60,69,12,15,32,55,2,75,14,31,78,49,38,21,68,63,20,85,30,9,48,33,6,93,8,19,90]
set_option maxRecDepth 8000 in
theorem pos93 : 0 < OeisA229232.a 93 := positive (n:=93) (by decide) cycle93 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle94 : List ℕ := [1,74,61,44,91,50,31,92,67,32,85,38,79,56,55,26,43,86,73,80,49,68,13,14,25,62,37,20,7,66,83,58,69,82,89,18,59,46,57,2,19,42,29,72,51,34,87,52,81,8,63,70,65,64,33,36,75,88,53,48,71,54,41,24,27,16,93,78,11,94,77,22,17,4,21,60,45,10,39,28,23,40,15,84,35,12,5,76,47,30,9,90,3,6]
set_option maxRecDepth 8000 in
theorem pos94 : 0 < OeisA229232.a 94 := positive (n:=94) (by decide) cycle94 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle95 : List ℕ := [1,3,64,95,82,89,46,59,76,47,34,17,94,23,16,83,58,41,52,77,22,65,70,29,88,71,10,11,40,35,66,73,80,87,4,53,28,81,54,5,84,27,74,61,18,43,86,79,36,67,92,51,72,37,44,13,24,57,26,33,56,63,14,75,20,7,32,31,90,45,2,91,62,15,30,85,48,9,6,93,50,25,8,19,42,39,78,21,60,49,68,69,12,55,38]
set_option maxRecDepth 8000 in
theorem pos95 : 0 < OeisA229232.a 95 := positive (n:=95) (by decide) cycle95 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle96 : List ℕ := [1,80,73,86,79,38,85,56,13,26,43,74,61,44,91,50,31,92,67,32,55,14,7,20,37,62,25,8,81,68,49,96,89,82,69,72,19,2,27,36,93,78,83,58,75,64,33,88,41,54,51,48,53,34,63,46,59,60,17,52,71,94,95,18,11,70,87,24,21,22,65,42,39,28,29,66,57,12,35,40,9,76,77,10,23,16,47,30,15,6,5,90,45,4,3,84]
set_option maxRecDepth 8000 in
theorem pos96 : 0 < OeisA229232.a 96 := positive (n:=96) (by decide) cycle96 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle97 : List ℕ := [1,3,64,95,82,89,46,59,76,17,94,23,16,83,58,41,52,77,34,47,22,65,66,73,80,97,74,61,44,91,38,79,86,37,72,29,88,71,70,53,28,11,10,35,40,51,54,81,50,69,42,39,18,43,96,5,4,87,84,27,56,13,78,25,8,45,36,93,30,57,26,33,60,63,48,85,20,31,90,9,62,67,24,15,6,19,32,49,68,75,2,55,92,21,12,7,14]
set_option maxRecDepth 8000 in
theorem pos97 : 0 < OeisA229232.a 97 := positive (n:=97) (by decide) cycle97 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle98 : List ℕ := [1,80,73,86,79,38,91,74,61,50,31,92,67,32,85,98,49,62,37,44,13,68,69,82,89,46,59,52,41,58,83,16,17,64,95,94,77,22,47,76,29,66,65,72,97,42,7,26,43,14,25,56,87,34,51,20,81,54,55,24,57,2,75,88,21,12,19,8,63,96,27,30,35,36,93,78,9,40,11,10,39,60,33,70,23,48,71,90,45,28,53,84,15,4,5,6,3,18]
set_option maxRecDepth 8000 in
theorem pos98 : 0 < OeisA229232.a 98 := positive (n:=98) (by decide) cycle98 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle99 : List ℕ := [1,3,64,95,94,17,34,77,22,59,46,89,76,47,82,29,88,41,52,71,70,23,16,83,10,11,40,35,58,65,66,73,80,99,38,79,98,39,28,53,4,5,54,81,78,69,50,61,18,91,72,51,92,49,48,31,74,97,42,37,12,21,90,93,44,45,2,87,84,27,36,67,62,57,32,19,96,9,30,15,56,13,26,75,8,55,68,25,24,63,86,85,20,43,14,7,6,33,60]
set_option maxRecDepth 8000 in
theorem pos99 : 0 < OeisA229232.a 99 := positive (n:=99) (by decide) cycle99 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle100 : List ℕ := [1,74,61,50,91,44,37,62,67,92,31,98,79,38,85,32,49,80,73,86,43,14,13,26,97,56,25,20,7,66,83,58,69,68,55,78,81,8,19,2,99,72,75,64,95,34,51,54,93,94,17,100,41,82,89,36,65,42,59,52,87,46,77,22,21,24,27,16,57,96,63,30,47,84,35,40,9,12,11,60,45,10,23,76,39,70,29,28,53,48,15,6,33,88,71,4,5,90,3,18]
set_option maxRecDepth 8000 in
theorem pos100 : 0 < OeisA229232.a 100 := positive (n:=100) (by decide) cycle100 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle101 : List ℕ := [1,3,64,95,94,17,34,101,88,71,82,89,46,59,76,47,22,77,52,41,100,35,58,83,40,23,10,11,4,53,28,29,16,65,70,81,54,5,18,61,50,91,74,27,44,51,84,73,66,37,72,87,80,97,92,67,36,13,78,93,26,43,86,79,96,33,56,57,14,25,24,7,62,75,8,55,68,15,6,39,42,45,2,21,60,69,38,63,20,99,32,31,30,85,98,49,90,9,12,19,48]
set_option maxRecDepth 8000 in
theorem pos101 : 0 < OeisA229232.a 101 := positive (n:=101) (by decide) cycle101 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle102 : List ℕ := [1,74,61,44,91,50,31,92,97,80,73,86,43,26,79,98,85,38,49,32,67,14,13,56,55,68,69,82,89,46,59,52,71,94,41,88,101,58,83,18,95,64,53,54,81,34,17,102,29,76,47,22,77,66,37,72,99,16,65,70,23,96,25,42,11,78,93,10,57,12,39,48,19,8,63,20,51,40,33,36,35,60,7,24,27,100,75,2,21,62,9,28,15,30,5,90,45,4,87,6,3,84]
set_option maxRecDepth 8000 in
theorem pos102 : 0 < OeisA229232.a 102 := positive (n:=102) (by decide) cycle102 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle103 : List ℕ := [1,3,64,95,94,23,76,59,46,89,82,71,52,17,34,101,22,47,16,83,40,77,100,41,88,29,102,61,44,91,74,103,98,79,38,85,86,73,80,99,58,65,66,37,72,97,56,69,28,11,10,35,54,53,70,27,4,87,50,51,42,39,18,5,84,81,12,57,96,43,30,13,26,15,48,93,78,9,62,25,24,31,2,49,90,45,32,67,92,7,6,19,36,75,20,63,14,33,68,55,60,21,8]
set_option maxRecDepth 8000 in
theorem pos103 : 0 < OeisA229232.a 103 := positive (n:=103) (by decide) cycle103 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle104 : List ℕ := [1,74,103,98,79,38,91,104,73,80,97,92,67,26,43,86,37,62,49,96,89,46,59,52,71,82,41,94,95,64,23,76,17,34,101,22,47,102,61,44,85,32,31,50,81,88,29,70,53,18,83,54,77,16,65,66,13,14,57,10,11,28,39,40,93,48,51,58,99,42,45,90,87,72,9,78,69,30,5,12,35,100,15,84,7,6,75,2,19,36,27,4,21,20,33,68,55,56,63,60,25,8,3,24]
set_option maxRecDepth 8000 in
theorem pos104 : 0 < OeisA229232.a 104 := positive (n:=104) (by decide) cycle104 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle105 : List ℕ := [1,3,64,95,94,23,76,59,46,89,82,41,52,17,34,101,22,47,16,83,58,65,66,73,80,99,38,79,86,43,74,103,98,31,92,97,56,69,100,77,40,11,88,29,70,71,28,53,18,61,50,87,4,35,10,39,78,81,54,13,14,93,36,67,102,5,90,33,26,27,44,45,60,55,96,63,30,57,104,37,24,85,32,49,48,15,6,25,68,51,84,105,42,91,62,7,12,19,2,75,20,9,8,21,72]
set_option maxRecDepth 8000 in
theorem pos105 : 0 < OeisA229232.a 105 := positive (n:=105) (by decide) cycle105 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle106 : List ℕ := [1,80,73,104,103,74,61,50,91,44,37,62,67,92,97,26,43,14,31,98,79,86,13,66,83,54,71,94,41,52,59,46,89,82,95,64,65,58,101,22,47,34,77,106,17,102,29,76,53,88,81,70,87,100,51,72,7,42,11,40,23,16,99,20,75,28,39,18,25,84,5,78,69,32,57,10,35,24,27,2,21,4,45,36,105,60,55,96,49,12,15,38,93,68,33,8,63,56,9,48,85,90,19,6,3,30]
set_option maxRecDepth 8000 in
theorem pos106 : 0 < OeisA229232.a 106 := positive (n:=106) (by decide) cycle106 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle107 : List ℕ := [1,3,64,95,106,89,46,59,76,23,94,17,34,101,22,47,82,41,88,53,28,71,52,107,70,29,16,83,58,65,66,73,80,99,86,79,38,69,100,77,40,11,10,35,4,87,50,61,102,5,78,39,18,43,74,103,98,81,54,13,14,31,92,67,104,51,48,93,44,91,30,37,72,97,36,27,84,75,26,57,24,63,90,33,96,15,56,105,42,45,32,55,2,19,8,9,62,21,12,49,68,25,20,85,60,7,6]
set_option maxRecDepth 8000 in
theorem pos107 : 0 < OeisA229232.a 107 := positive (n:=107) (by decide) cycle107 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle108 : List ℕ := [1,74,103,104,73,80,97,92,67,26,79,98,31,50,61,44,91,62,37,86,43,14,13,66,83,58,101,102,29,82,89,46,59,76,47,34,95,64,53,18,25,56,85,20,7,32,49,68,81,88,33,96,107,70,71,52,57,16,23,106,17,94,77,22,65,90,87,72,19,36,27,84,75,6,93,40,5,48,99,2,51,100,63,30,9,78,69,108,35,54,55,24,41,10,15,12,11,42,39,28,45,4,105,60,21,8,3,38]
set_option maxRecDepth 8000 in
theorem pos108 : 0 < OeisA229232.a 108 := positive (n:=108) (by decide) cycle108 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle109 : List ℕ := [1,3,64,65,58,83,16,89,106,23,94,95,82,41,88,101,34,17,76,59,46,47,22,77,52,71,10,107,70,29,28,53,4,11,40,35,100,27,102,61,44,37,66,73,104,103,74,91,18,5,54,67,92,81,84,51,50,109,80,97,72,87,62,57,96,43,24,13,36,45,42,7,14,25,78,93,30,31,90,21,108,39,26,75,6,33,8,9,2,79,86,55,56,15,68,69,38,63,20,99,60,105,98,49,12,85,48,19,32]
set_option maxRecDepth 8000 in
theorem pos109 : 0 < OeisA229232.a 109 := positive (n:=109) (by decide) cycle109 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle110 : List ℕ := [1,74,103,104,73,80,97,92,67,62,37,44,61,50,109,26,79,98,31,14,43,86,13,66,83,54,71,94,41,82,89,106,95,64,23,40,93,58,101,88,29,16,65,22,59,76,17,52,77,46,47,34,53,70,107,10,11,18,91,102,57,110,39,42,7,36,45,28,81,78,35,84,75,100,51,108,25,8,55,24,87,4,27,2,21,68,69,32,15,38,63,56,3,30,85,60,99,20,33,96,105,12,9,72,19,6,49,90,5,48]
set_option maxRecDepth 8000 in
theorem pos110 : 0 < OeisA229232.a 110 := positive (n:=110) (by decide) cycle110 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle111 : List ℕ := [1,3,64,23,106,89,46,59,76,95,94,17,34,101,22,47,82,41,52,107,70,71,88,29,16,83,40,77,100,35,58,65,66,73,80,109,102,61,74,103,104,37,44,91,50,87,86,43,18,53,28,11,10,51,54,13,14,67,24,111,4,27,84,5,72,97,92,81,62,57,30,93,36,45,90,31,78,75,26,7,32,15,2,49,96,33,6,9,48,99,108,55,68,25,56,63,20,85,60,21,42,19,8,39,98,69,110,105,12,79,38]
set_option maxRecDepth 8000 in
theorem pos111 : 0 < OeisA229232.a 111 := positive (n:=111) (by decide) cycle111 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle112 : List ℕ := [1,74,103,98,79,86,73,104,61,44,37,62,91,50,109,80,97,92,67,110,43,26,13,66,83,40,89,106,23,64,95,94,17,76,59,46,47,82,29,16,65,22,77,34,101,102,85,56,57,52,107,70,71,112,87,100,27,96,53,88,41,54,11,10,81,28,51,72,5,84,35,4,111,24,7,36,75,14,93,58,33,68,25,18,45,6,15,32,49,90,31,30,63,48,9,2,19,78,3,20,105,8,39,38,99,12,55,108,21,60,69,42]
set_option maxRecDepth 8000 in
theorem pos112 : 0 < OeisA229232.a 112 := positive (n:=112) (by decide) cycle112 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle113 : List ℕ := [1,3,64,65,16,83,58,101,34,107,52,59,46,89,106,17,76,47,22,95,82,29,88,53,70,23,94,71,112,41,100,77,40,11,28,113,10,35,4,111,92,81,54,5,102,61,18,31,74,103,98,79,38,91,50,109,66,73,104,67,36,97,80,51,44,93,78,13,84,45,90,37,72,87,62,49,96,27,2,75,14,57,24,21,42,39,8,25,108,55,68,69,56,33,26,63,60,43,110,105,86,7,20,9,12,19,30,99,6,15,48,85,32]
set_option maxRecDepth 8000 in
theorem pos113 : 0 < OeisA229232.a 113 := positive (n:=113) (by decide) cycle113 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle114 : List ℕ := [1,74,103,104,73,80,109,50,61,44,91,62,37,86,79,98,49,92,67,110,43,26,97,56,13,66,83,40,89,106,23,64,65,16,29,82,47,76,59,46,53,34,95,94,17,102,77,22,101,112,87,52,107,72,7,14,57,70,27,96,25,84,113,100,41,42,69,2,99,58,51,24,31,32,75,36,19,20,81,68,63,108,55,78,9,8,33,90,45,6,93,54,11,28,21,12,85,48,39,38,15,10,105,114,5,88,35,4,111,60,71,18,3,30]
set_option maxRecDepth 8000 in
theorem pos114 : 0 < OeisA229232.a 114 := positive (n:=114) (by decide) cycle114 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle115 : List ℕ := [1,3,64,65,16,83,58,101,34,107,52,59,46,89,106,17,94,23,76,47,82,95,22,77,112,41,100,113,40,11,88,29,70,71,28,53,4,35,10,111,102,61,74,103,104,73,66,109,80,87,50,81,54,67,92,97,84,51,108,43,18,5,96,27,36,115,44,91,72,37,24,57,62,45,90,31,114,13,30,93,14,33,26,63,48,15,86,7,32,75,78,49,2,9,6,99,20,79,98,19,56,85,68,25,8,55,38,69,12,21,42,39,110,105,60]
set_option maxRecDepth 8000 in
theorem pos115 : 0 < OeisA229232.a 115 := positive (n:=115) (by decide) cycle115 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle116 : List ℕ := [1,74,103,98,79,56,97,92,31,50,61,104,73,116,43,86,37,44,91,110,67,62,115,80,109,26,13,14,25,20,85,102,101,34,107,52,59,46,89,106,17,64,95,112,87,66,7,72,29,82,47,76,77,22,65,16,83,18,53,70,57,32,49,96,27,2,99,42,19,36,23,94,71,48,63,90,45,38,55,24,51,68,69,100,33,114,93,58,41,30,111,8,75,6,9,78,39,40,5,4,21,12,15,28,3,88,81,84,105,10,113,54,11,60,35,108]
set_option maxRecDepth 8000 in
theorem pos116 : 0 < OeisA229232.a 116 := positive (n:=116) (by decide) cycle116 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle117 : List ℕ := [1,3,64,65,58,83,16,89,106,23,94,17,76,59,46,47,82,95,34,101,22,77,112,41,52,107,70,29,88,71,28,53,4,11,40,113,10,35,100,5,54,81,92,111,102,61,74,103,98,79,96,27,44,51,104,73,108,43,66,67,24,37,90,31,18,45,84,91,38,93,50,109,78,115,36,13,80,97,114,33,14,87,30,57,26,63,116,39,48,15,56,117,86,85,6,9,62,75,8,25,20,105,110,7,42,21,72,19,68,69,2,49,12,99,32,55,60]
set_option maxRecDepth 8000 in
theorem pos117 : 0 < OeisA229232.a 117 := positive (n:=117) (by decide) cycle117 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle118 : List ℕ := [1,74,103,98,79,38,91,104,73,116,43,110,61,44,37,86,85,32,67,92,31,50,109,80,115,62,49,68,81,20,7,14,25,8,13,26,97,56,19,2,55,78,101,34,107,52,59,46,53,96,89,106,87,66,83,18,29,72,69,82,57,70,39,42,95,76,63,108,99,112,27,102,47,12,9,22,17,16,65,118,11,24,77,30,111,64,117,36,75,40,23,94,93,6,45,90,33,48,51,58,21,28,113,100,5,84,3,10,15,88,105,60,35,4,41,54,71,114]
set_option maxRecDepth 8000 in
theorem pos118 : 0 < OeisA229232.a 118 := positive (n:=118) (by decide) cycle118 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle119 : List ℕ := [1,3,64,53,46,59,118,89,82,47,76,29,88,101,34,107,52,17,106,95,94,23,16,83,58,41,112,71,70,119,22,77,40,11,28,113,10,81,92,111,4,35,100,27,74,103,98,79,38,91,102,61,104,73,66,65,108,43,18,45,44,51,84,5,54,67,110,57,96,109,80,97,36,13,24,37,42,69,30,31,50,93,78,39,26,63,90,87,116,115,14,25,8,21,62,75,68,33,114,55,56,15,2,117,86,9,48,85,6,49,60,99,20,105,12,7,32,19,72]
set_option maxRecDepth 8000 in
theorem pos119 : 0 < OeisA229232.a 119 := positive (n:=119) (by decide) cycle119 (by decide +kernel) (by decide +kernel) (by decide +kernel)
def cycle120 : List ℕ := [1,74,103,98,79,38,91,104,73,116,97,92,67,110,61,44,37,62,49,80,109,26,43,86,85,32,31,50,115,14,7,20,19,56,13,68,25,8,81,52,59,46,89,118,99,82,57,2,55,96,107,72,69,78,83,66,29,12,119,76,9,106,87,112,101,34,95,42,47,102,75,64,117,16,17,120,77,22,65,58,93,90,63,108,39,70,27,36,23,40,21,100,33,6,113,30,5,48,53,28,45,18,105,84,51,94,71,54,11,10,15,88,41,114,111,60,35,24,3,4]
set_option maxRecDepth 8000 in
theorem pos120 : 0 < OeisA229232.a 120 := positive (n:=120) (by decide) cycle120 (by decide +kernel) (by decide +kernel) (by decide +kernel)
end CircleRacer
open CircleRacer
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA229232_conjecture_1_R1.H1 := by
  intro n lo hi skip
  interval_cases n
  · exact pos6
  · exact pos7
  · exact pos8
  · exact pos9
  · exact pos10
  · exact pos11
  · exact pos12
  · contradiction
  · exact pos14
  · exact pos15
  · exact pos16
  · exact pos17
  · exact pos18
  · exact pos19
  · exact pos20
  · exact pos21
  · exact pos22
  · exact pos23
  · exact pos24
  · exact pos25
  · exact pos26
  · exact pos27
  · exact pos28
  · exact pos29
  · exact pos30
  · exact pos31
  · exact pos32
  · exact pos33
  · exact pos34
  · exact pos35
  · exact pos36
  · exact pos37
  · exact pos38
  · exact pos39
  · exact pos40
  · exact pos41
  · exact pos42
  · exact pos43
  · exact pos44
  · exact pos45
  · exact pos46
  · exact pos47
  · exact pos48
  · exact pos49
  · exact pos50
  · exact pos51
  · exact pos52
  · exact pos53
  · exact pos54
  · exact pos55
  · exact pos56
  · exact pos57
  · exact pos58
  · exact pos59
  · exact pos60
  · exact pos61
  · exact pos62
  · exact pos63
  · exact pos64
  · exact pos65
  · exact pos66
  · exact pos67
  · exact pos68
  · exact pos69
  · exact pos70
  · exact pos71
  · exact pos72
  · exact pos73
  · exact pos74
  · exact pos75
  · exact pos76
  · exact pos77
  · exact pos78
  · exact pos79
  · exact pos80
  · exact pos81
  · exact pos82
  · exact pos83
  · exact pos84
  · exact pos85
  · exact pos86
  · exact pos87
  · exact pos88
  · exact pos89
  · exact pos90
  · exact pos91
  · exact pos92
  · exact pos93
  · exact pos94
  · exact pos95
  · exact pos96
  · exact pos97
  · exact pos98
  · exact pos99
  · exact pos100
  · exact pos101
  · exact pos102
  · exact pos103
  · exact pos104
  · exact pos105
  · exact pos106
  · exact pos107
  · exact pos108
  · exact pos109
  · exact pos110
  · exact pos111
  · exact pos112
  · exact pos113
  · exact pos114
  · exact pos115
  · exact pos116
  · exact pos117
  · exact pos118
  · exact pos119
  · exact pos120

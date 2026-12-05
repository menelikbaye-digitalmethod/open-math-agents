import OMAReductions.R_oeis_a282058_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace OMA.R_oeis_a282058_R1_H2_R1
open OMA.S_oeis_a282058

private def covered (n : ℕ) : Prop := IsTri n ∨ IsTriPlusTwoOddSq n ∨ n ∈ known

private theorem batch (start : ℕ) (cert : Array (ℕ×ℕ×ℕ×ℕ))
    (valid : ∀ i : Fin 32, let n := start+2*i.val; let (t,k,a,b) := cert[i.val]!
      if t=0 then n=k*(k+1)/2 else
      if t=1 then n=k*(k+1)/2+(2*a+1)^2+(2*b+1)^2 else n∈known)
    (i : Fin 32) : covered (start+2*i.val) := by
  have h := valid i
  generalize cert[i.val]! = entry at h
  rcases entry with ⟨t,k,a,b⟩
  dsimp at h
  split at h
  · exact Or.inl ⟨k,h⟩
  · split at h
    · exact Or.inr (Or.inl ⟨k,a,b,h⟩)
    · exact Or.inr (Or.inr h)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part0 (i : Fin 32) : covered (2+2*i.val) :=
  batch 2 #[(1,0,0,0), (2,0,0,0), (0,3,0,0), (1,3,0,0), (0,4,0,0), (1,4,0,0), (2,0,0,0), (1,3,0,1),
      (1,0,1,1), (1,4,0,1), (2,0,0,0), (1,3,1,1), (1,0,0,2), (0,7,0,0), (1,7,0,0), (1,3,0,2),
      (1,0,1,2), (0,8,0,0), (1,7,0,1), (1,3,1,2), (2,0,0,0), (1,4,1,2), (1,7,1,1), (2,0,0,0),
      (1,0,0,3), (2,0,0,0), (1,7,0,2), (1,3,0,3), (1,0,1,3), (1,4,0,3), (1,7,1,2), (1,3,1,3)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part1 (i : Fin 32) : covered (66+2*i.val) :=
  batch 66 #[(0,11,0,0), (1,4,1,3), (1,8,1,2), (2,0,0,0), (1,0,2,3), (1,11,0,1), (0,12,0,0), (1,3,2,3),
      (1,0,0,4), (1,4,2,3), (1,7,1,3), (1,3,0,4), (1,0,1,4), (1,4,0,4), (1,8,1,3), (1,3,1,4),
      (1,0,3,3), (1,4,1,4), (1,7,2,3), (1,3,3,3), (1,0,2,4), (1,4,3,3), (1,7,0,4), (1,3,2,4),
      (2,0,0,0), (1,4,2,4), (1,7,1,4), (0,15,0,0), (1,0,0,5), (1,11,1,3), (1,7,3,3), (1,3,0,5)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part2 (i : Fin 32) : covered (130+2*i.val) :=
  batch 130 #[(1,0,1,5), (1,4,0,5), (1,7,2,4), (0,16,0,0), (1,15,1,1), (1,4,1,5), (1,8,2,4), (2,0,0,0),
      (1,0,2,5), (1,11,0,4), (1,7,0,5), (1,3,2,5), (1,15,1,2), (1,4,2,5), (1,7,1,5), (1,12,0,4),
      (1,0,4,4), (1,11,3,3), (1,8,1,5), (1,3,4,4), (1,0,0,6), (1,4,4,4), (1,7,2,5), (1,3,0,6),
      (1,0,1,6), (1,4,0,6), (1,8,2,5), (1,3,1,6), (1,16,0,3), (1,4,1,6), (0,19,0,0), (1,19,0,0)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part3 (i : Fin 32) : covered (194+2*i.val) :=
  batch 194 #[(1,0,2,6), (1,11,1,5), (1,7,0,6), (1,3,2,6), (1,0,4,5), (1,4,2,6), (1,7,1,6), (1,3,4,5),
      (0,20,0,0), (1,4,4,5), (1,8,1,6), (1,19,0,2), (1,0,3,6), (1,20,0,1), (1,7,2,6), (1,3,3,6),
      (1,0,0,7), (1,4,3,6), (1,7,4,5), (1,3,0,7), (1,0,1,7), (1,4,0,7), (1,8,4,5), (1,3,1,7),
      (1,0,5,5), (1,4,1,7), (1,7,3,6), (1,3,5,5), (1,0,2,7), (1,4,5,5), (1,7,0,7), (1,3,2,7)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part4 (i : Fin 32) : covered (258+2*i.val) :=
  batch 258 #[(1,16,0,5), (1,4,2,7), (1,7,1,7), (1,19,2,3), (1,15,2,5), (1,11,4,5), (1,7,5,5), (1,12,2,6),
      (1,0,3,7), (0,23,0,0), (1,7,2,7), (1,3,3,7), (1,15,4,4), (1,4,3,7), (1,8,2,7), (1,19,3,3),
      (1,0,0,8), (1,11,0,7), (1,23,1,1), (1,3,0,8), (1,0,1,8), (0,24,0,0), (1,7,3,7), (1,3,1,8),
      (1,0,4,7), (1,4,1,8), (1,8,3,7), (1,3,4,7), (1,0,2,8), (1,4,4,7), (1,7,0,8), (1,3,2,8)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part5 (i : Fin 32) : covered (322+2*i.val) :=
  batch 322 #[(1,15,4,5), (1,4,2,8), (1,7,1,8), (1,12,2,7), (1,16,2,6), (1,20,0,5), (1,7,4,7), (1,19,2,5),
      (1,0,3,8), (1,11,3,7), (1,7,2,8), (1,3,3,8), (1,0,5,7), (1,4,3,8), (1,8,2,8), (1,3,5,7),
      (1,15,1,7), (1,4,5,7), (1,23,0,4), (1,19,0,6), (1,0,0,9), (1,11,1,8), (1,7,3,8), (1,3,0,9),
      (1,0,1,9), (1,4,0,9), (1,7,5,7), (1,3,1,9), (0,27,0,0), (1,4,1,9), (1,8,5,7), (1,12,4,7)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part6 (i : Fin 32) : covered (386+2*i.val) :=
  batch 386 #[(1,0,2,9), (1,20,1,6), (1,7,0,9), (1,3,2,9), (1,0,6,7), (1,4,2,9), (1,7,1,9), (1,3,6,7),
      (2,0,0,0), (1,4,6,7), (0,28,0,0), (1,19,3,6), (1,0,3,9), (1,11,5,7), (1,7,2,9), (1,3,3,9),
      (1,15,1,8), (1,4,3,9), (1,7,6,7), (1,12,5,7), (1,15,4,7), (1,11,0,9), (1,8,6,7), (1,19,5,5),
      (1,15,2,8), (1,11,1,9), (1,7,3,9), (1,12,0,9), (1,0,0,10), (1,20,1,7), (1,8,3,9), (1,3,0,10)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part7 (i : Fin 32) : covered (450+2*i.val) :=
  batch 450 #[(1,0,1,10), (1,4,0,10), (1,23,1,6), (1,3,1,10), (1,0,6,8), (1,4,1,10), (1,24,4,4), (1,3,6,8),
      (1,0,2,10), (1,4,6,8), (1,7,0,10), (1,3,2,10), (1,16,3,8), (1,4,2,10), (1,7,1,10), (1,19,0,8),
      (1,0,5,9), (1,20,3,7), (1,7,6,8), (1,3,5,9), (1,0,3,10), (1,4,5,9), (1,7,2,10), (0,31,0,0),
      (1,16,0,9), (1,4,3,10), (1,8,2,10), (1,19,2,8), (1,15,2,9), (1,11,0,10), (1,7,5,9), (1,28,2,4)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part8 (i : Fin 32) : covered (514+2*i.val) :=
  batch 514 #[(1,0,7,8), (1,11,1,10), (1,7,3,10), (1,3,7,8), (1,0,4,10), (1,4,7,8), (1,8,3,10), (0,32,0,0),
      (1,0,0,11), (1,4,4,10), (1,24,1,7), (1,3,0,11), (1,0,1,11), (1,4,0,11), (1,7,7,8), (1,3,1,11),
      (1,16,3,9), (1,4,1,11), (1,7,4,10), (1,19,0,9), (1,0,2,11), (1,11,3,10), (1,7,0,11), (1,3,2,11),
      (1,0,5,10), (1,4,2,11), (1,7,1,11), (1,3,5,10), (1,15,1,10), (1,4,5,10), (1,8,1,11), (1,19,2,9)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part9 (i : Fin 32) : covered (578+2*i.val) :=
  batch 578 #[(1,0,3,11), (1,11,7,8), (1,7,2,11), (1,3,3,11), (1,0,7,9), (1,4,3,11), (1,7,5,10), (1,3,7,9),
      (1,16,6,8), (1,4,7,9), (1,8,5,10), (1,12,4,10), (1,15,5,9), (1,11,1,11), (1,7,3,11), (1,12,0,11),
      (1,0,4,11), (1,27,1,7), (1,7,7,9), (1,3,4,11), (1,16,5,9), (1,4,4,11), (1,8,7,9), (1,28,3,6),
      (1,0,0,12), (1,11,5,10), (0,35,0,0), (1,3,0,12), (1,0,1,12), (1,4,0,12), (1,7,4,11), (1,3,1,12)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part10 (i : Fin 32) : covered (642+2*i.val) :=
  batch 642 #[(1,15,4,10), (1,4,1,12), (1,8,4,11), (1,19,6,8), (1,0,2,12), (1,11,7,9), (1,7,0,12), (1,3,2,12),
      (1,15,1,11), (1,4,2,12), (1,7,1,12), (1,12,7,9), (0,36,0,0), (1,20,6,8), (1,8,1,12), (1,3,7,10),
      (1,0,3,12), (1,4,7,10), (1,7,2,12), (1,3,3,12), (1,15,5,10), (1,4,3,12), (1,8,2,12), (1,12,4,11),
      (1,16,2,11), (1,11,0,12), (1,7,7,10), (1,28,0,8), (1,0,6,11), (1,11,1,12), (1,7,3,12), (1,3,6,11)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part11 (i : Fin 32) : covered (706+2*i.val) :=
  batch 706 #[(1,0,4,12), (1,4,6,11), (1,8,3,12), (1,3,4,12), (1,16,3,11), (1,4,4,12), (1,23,0,10), (1,19,0,11),
      (1,0,9,9), (1,20,7,8), (1,7,6,11), (1,3,9,9), (1,0,0,13), (1,4,9,9), (1,7,4,12), (1,3,0,13),
      (1,0,1,13), (1,4,0,13), (1,8,4,12), (1,3,1,13), (1,0,5,12), (1,4,1,13), (1,7,9,9), (1,3,5,12),
      (1,0,2,13), (1,4,5,12), (1,7,0,13), (1,3,2,13), (1,16,0,12), (1,4,2,13), (1,7,1,13), (1,19,3,11)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part12 (i : Fin 32) : covered (770+2*i.val) :=
  batch 770 #[(1,15,2,12), (1,11,4,12), (1,7,5,12), (1,12,6,11), (1,0,3,13), (0,39,0,0), (1,7,2,13), (1,3,3,13),
      (1,15,7,10), (1,4,3,13), (1,8,2,13), (1,28,2,9), (1,0,6,12), (1,11,0,13), (1,23,4,10), (1,3,6,12),
      (1,0,9,10), (1,4,6,12), (1,7,3,13), (1,3,9,10), (1,0,4,13), (1,4,9,10), (1,8,3,13), (1,3,4,13),
      (1,0,8,11), (0,40,0,0), (1,7,6,12), (1,3,8,11), (1,15,4,12), (1,4,8,11), (1,7,9,10), (1,12,2,13)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part13 (i : Fin 32) : covered (834+2*i.val) :=
  batch 834 #[(1,16,6,11), (1,20,0,12), (1,7,4,13), (1,19,2,12), (1,0,0,14), (1,11,3,13), (1,7,8,11), (1,3,0,14),
      (1,0,1,14), (1,4,0,14), (1,8,8,11), (1,3,1,14), (1,15,1,13), (1,4,1,14), (1,23,7,9), (1,19,3,12),
      (1,0,2,14), (1,11,9,10), (1,7,0,14), (1,3,2,14), (1,15,2,13), (1,4,2,14), (1,7,1,14), (1,12,9,10),
      (1,0,10,10), (1,11,8,11), (1,8,1,14), (1,3,10,10), (1,0,3,14), (1,4,10,10), (1,7,2,14), (1,3,3,14)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part14 (i : Fin 32) : covered (898+2*i.val) :=
  batch 898 #[(1,0,6,13), (1,4,3,14), (1,8,2,14), (1,3,6,13), (1,31,3,9), (1,4,6,13), (1,7,10,10), (1,19,9,9),
      (1,0,8,12), (1,11,1,14), (1,7,3,14), (1,3,8,12), (1,0,4,14), (1,4,8,12), (1,7,6,13), (1,3,4,14),
      (1,15,4,13), (1,4,4,14), (1,8,6,13), (1,19,5,12), (1,15,8,11), (1,20,0,13), (1,7,8,12), (1,12,2,14),
      (0,43,0,0), (1,11,10,10), (1,7,4,14), (2,0,0,0), (1,0,7,13), (1,11,3,14), (1,8,4,14), (1,3,7,13)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part15 (i : Fin 32) : covered (962+2*i.val) :=
  batch 962 #[(1,0,0,15), (1,4,7,13), (1,24,7,10), (1,3,0,15), (1,0,1,15), (1,4,0,15), (1,23,6,11), (1,3,1,15),
      (1,16,0,14), (1,4,1,15), (1,7,7,13), (1,19,6,12), (1,0,2,15), (1,11,4,14), (0,44,0,0), (1,3,2,15),
      (1,32,2,10), (1,4,2,15), (1,7,1,15), (1,12,4,14), (1,15,10,10), (1,20,6,12), (1,8,1,15), (1,19,8,11),
      (1,0,3,15), (1,20,9,10), (1,7,2,15), (1,3,3,15), (1,0,8,13), (1,4,3,15), (1,8,2,15), (1,3,8,13)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part16 (i : Fin 32) : covered (1026+2*i.val) :=
  batch 1026 #[(1,16,3,14), (1,4,8,13), (1,23,2,13), (1,12,7,13), (1,15,8,12), (1,11,1,15), (1,7,3,15), (1,12,0,15),
      (1,0,4,15), (1,27,7,10), (1,7,8,13), (1,3,4,15), (1,16,8,12), (1,4,4,15), (1,8,8,13), (1,19,2,14),
      (1,0,11,11), (1,20,1,14), (1,40,5,5), (1,3,11,11), (1,0,7,14), (1,4,11,11), (1,7,4,15), (1,3,7,14),
      (1,15,7,13), (1,4,7,14), (1,8,4,15), (1,19,3,14), (1,0,5,15), (1,11,8,13), (1,7,11,11), (1,3,5,15)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part17 (i : Fin 32) : covered (1090+2*i.val) :=
  batch 1090 #[(1,0,0,16), (1,4,5,15), (1,7,7,14), (1,3,0,16), (1,0,1,16), (1,4,0,16), (1,8,7,14), (1,3,1,16),
      (1,15,2,15), (1,4,1,16), (1,7,5,15), (1,19,4,14), (1,0,2,16), (1,27,1,13), (1,7,0,16), (1,3,2,16),
      (1,16,2,15), (1,4,2,16), (1,7,1,16), (0,47,0,0), (1,0,6,15), (1,11,7,14), (1,8,1,16), (1,3,6,15),
      (1,0,3,16), (1,4,6,15), (1,7,2,16), (1,3,3,16), (1,16,3,15), (1,4,3,16), (1,8,2,16), (1,19,0,15)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part18 (i : Fin 32) : covered (1154+2*i.val) :=
  batch 1154 #[(1,0,11,12), (1,11,0,16), (1,7,6,15), (1,3,11,12), (1,15,4,15), (1,4,11,12), (1,7,3,16), (1,12,0,16),
      (1,0,4,16), (1,20,0,15), (1,8,3,16), (0,48,0,0), (1,15,11,11), (1,4,4,16), (1,7,11,12), (1,28,3,13),
      (1,0,7,15), (1,27,4,13), (1,8,11,12), (1,3,7,15), (1,16,11,11), (1,4,7,15), (1,7,4,16), (1,19,3,15),
      (1,0,9,14), (1,11,3,16), (1,8,4,16), (1,3,9,14), (1,0,5,16), (1,4,9,14), (1,7,7,15), (1,3,5,16)] (by decide +kernel) i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem part19 (i : Fin 32) : covered (1218+2*i.val) :=
  batch 1218 #[(1,15,1,16), (1,4,5,16), (1,8,7,15), (1,28,8,11), (1,0,0,17), (1,20,8,13), (1,7,9,14), (1,3,0,17),
      (1,0,1,17), (1,4,0,17), (1,7,5,16), (1,3,1,17), (1,31,5,12), (1,4,1,17), (1,8,5,16), (1,12,4,16),
      (1,0,2,17), (1,11,7,15), (1,7,0,17), (1,3,2,17), (1,0,6,16), (1,4,2,17), (1,7,1,17), (1,3,6,16),
      (1,16,6,15), (1,4,6,16), (1,8,1,17), (1,19,5,15), (1,0,3,17), (1,11,5,16), (1,7,2,17), (1,3,3,17)] (by decide +kernel) i

private theorem checked (n : ℕ) (hp : 0 < n) (heven : Even n) (hle : n ≤ 1280) :
    covered n := by
  let q := ((n-2)/2)/32
  let j : Fin 32 := ⟨((n-2)/2)%32,Nat.mod_lt _ (by decide)⟩
  have hq : q < 20 := by dsimp [q]; omega
  have he : n = 2+64*q+2*j.val := by
    obtain ⟨k,hk⟩ := heven
    dsimp [q,j]
    omega
  revert he
  interval_cases q
  · intro he
    exact he.symm ▸ part0 j
  · intro he
    exact he.symm ▸ part1 j
  · intro he
    exact he.symm ▸ part2 j
  · intro he
    exact he.symm ▸ part3 j
  · intro he
    exact he.symm ▸ part4 j
  · intro he
    exact he.symm ▸ part5 j
  · intro he
    exact he.symm ▸ part6 j
  · intro he
    exact he.symm ▸ part7 j
  · intro he
    exact he.symm ▸ part8 j
  · intro he
    exact he.symm ▸ part9 j
  · intro he
    exact he.symm ▸ part10 j
  · intro he
    exact he.symm ▸ part11 j
  · intro he
    exact he.symm ▸ part12 j
  · intro he
    exact he.symm ▸ part13 j
  · intro he
    exact he.symm ▸ part14 j
  · intro he
    exact he.symm ▸ part15 j
  · intro he
    exact he.symm ▸ part16 j
  · intro he
    exact he.symm ▸ part17 j
  · intro he
    exact he.symm ▸ part18 j
  · intro he
    exact he.symm ▸ part19 j

/-- An odd square is eight times a triangular number plus one. -/
private theorem odd_square (i : ℕ) : (2*i+1)^2 = 8*(i*(i+1)/2)+1 := by
  have h : i*(i+1)%2=0 := by
    rw [Nat.mul_mod]
    have hcases : i%2=0 ∨ i%2=1 := by omega
    have hsum : (i+1)%2=(i%2+1)%2 := by omega
    rcases hcases with hi | hi <;> simp [hi,hsum]
  have he : (2*i+1)^2 = 4*(i*(i+1))+1 := by ring
  omega

/-- Multiples of four beyond the certificate, in triangular-number form. -/
def H1 : Prop := ∀ n : ℕ, 1280 < n → n%4=0 → ¬ IsTri n →
    ∃ k i j : ℕ, n = k*(k+1)/2+8*(i*(i+1)/2+j*(j+1)/2)+2

/-- The corresponding problem for the other even residue class. -/
def H2 : Prop := ∀ n : ℕ, 1280 < n → n%4=2 → ¬ IsTri n →
    ∃ k i j : ℕ, n = k*(k+1)/2+8*(i*(i+1)/2+j*(j+1)/2)+2

theorem main : H1 → H2 → OMA.R_oeis_a282058_R1.H2 := by
  intro h1 h2 n hp he ht ho
  by_cases small : n ≤ 1280
  · rcases checked n hp he small with h | h | h
    · exact (ht h).elim
    · exact (ho h).elim
    · exact h
  have hr : n%4=0 ∨ n%4=2 := by have := Nat.even_iff.mp he; omega
  have hf : ∃ k i j : ℕ, n = k*(k+1)/2+8*(i*(i+1)/2+j*(j+1)/2)+2 := by
    rcases hr with hc | hc
    · exact h1 n (by omega) hc ht
    · exact h2 n (by omega) hc ht
  obtain ⟨k,i,j,h⟩ := hf
  have hcontra : IsTriPlusTwoOddSq n := by
    refine ⟨k,i,j,?_⟩
    rw [odd_square,odd_square]
    omega
  exact (ho hcontra).elim

end OMA.R_oeis_a282058_R1_H2_R1

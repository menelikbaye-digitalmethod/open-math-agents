import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

namespace SharedDonorBound

/- The shared donor classification is the H1 hypothesis of PR 48701 (see note 227332).
The largest compatible donor is 30859. -/
local instance fastPrime (p : ℕ) : Decidable p.Prime := Nat.decidablePrime' p

theorem core_info : ∀ p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p.Prime ∧ p≠2 ∧ p≤19423 := by decide +kernel

set_option maxRecDepth 4096 in
theorem cutoff {z : ℕ} (hi : z≤31736) (hz : z.Prime) (hm : z%3=1)
    (hA : (2*z-1).Prime) (hB : (4*z-3).Prime) : z≤30859 := by
  by_contra! h
  let t : Fin 877 := ⟨z-30860, by omega⟩
  have tab : ∀ i : Fin 877, let w := 30860+i.val
      w%3=1 → w.Prime → (2*w-1).Prime → ¬(4*w-3).Prime := by
    decide +kernel
  have eq : 30860+t.val=z := by dsimp [t]; omega
  have test := tab t
  dsimp only at test
  rw [eq] at test
  exact test hm hz hA hB

theorem enlarge {a b C D : ℕ} (ab : a≤b) (h : (a+1)*C<a*D) :
    (b+1)*C<b*D := by
  have cd : C≤D := by
    by_contra! bad
    have le := Nat.mul_le_mul_left a bad.le
    rw [Nat.add_mul] at h
    omega
  have e : a+(b-a)=b := by omega
  have e' : a+1+(b-a)=b+1 := by omega
  calc
    (b+1)*C = (a+1)*C+(b-a)*C := by rw [←Nat.add_mul,e']
    _ < a*D+(b-a)*D := Nat.add_lt_add_of_lt_of_le h (Nat.mul_le_mul_left _ cd)
    _ = b*D := by rw [←Nat.add_mul,e]

end SharedDonorBound

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R2_H3_R1.H1 := by

  refine ⟨0,?_⟩
  intro n hn hns S hS had hprod h4 h3 h5 h7 h19 hsup h16 h32 h31 h223 h607 h3967 h48 hthin hf h8191 h79 h163 h194 hexc
  dsimp only
  rintro ⟨z,hz,lo,hi,hm,⟨⟨agl,ap,ad,ans⟩,ahi⟩,⟨⟨bgl,bp,bd,bns⟩,bhi⟩,_⟩
  exfalso
  have cap := SharedDonorBound.cutoff hi ((hS z).mp hz).1 hm ap bp
  let a := 2*z-1
  let b := 4*z-3
  have amax : a≤61717 := Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 cap) 1
  have bmax : b≤123433 := Nat.sub_le_sub_right (Nat.mul_le_mul_left 4 cap) 3
  have ab : a ≠ b := by dsimp only [a,b]; clear * - lo; omega
  have ev : 2∣n := dvd_of_one_le_padicValNat (le_trans (by norm_num) h48)
  obtain ⟨K,K',P,hP,hK,hKK,_,E,mem⟩ := setup7 hn hS ev
  have kp := K_pos (fun t ht => ⟨((hS t).mp ht).1,had t ht⟩) hK
  let core : Finset ℕ := {3,5,7,19,31,223,607,3967,8191,19423}
  have data : ∀p∈core, Nat.Prime p ∧ p≠2 ∧ p≤19423 := by
    exact SharedDonorBound.core_info
  have divides : ∀p∈core, p∣n := by
    intro p hp
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have dc : core ⊆ P := by
    intro p hp
    obtain ⟨pp,p2,small⟩ := data p hp
    exact (mem p).mpr ⟨pp,p2,divides p hp,fun ps => (by decide : ¬25000≤19423) ((hf p ps).trans small)⟩
  have ain : a∈P := (mem a).mpr ⟨ap,ne_of_gt (lt_of_le_of_lt (by decide : 2≤19423) agl),ad,fun h => ans ((hS a).mp h).2.2⟩
  have bin : b∈P := (mem b).mpr ⟨bp,ne_of_gt (lt_of_le_of_lt (by decide : 2≤19423) bgl),bd,fun h => bns ((hS b).mp h).2.2⟩
  have na : a∉core := fun h => (not_lt_of_ge (data a h).2.2) agl
  have nb : b∉core := fun h => (not_lt_of_ge (data b h).2.2) bgl
  have naa : a∉insert b core := by simp [ab,na]
  have lt := S_abund hP kp hKK E (Finset.insert_subset ain (Finset.insert_subset bin dc))
  rw [Finset.prod_insert naa,Finset.prod_insert nb,Finset.prod_insert naa,Finset.prod_insert nb] at lt
  have num : (∏p∈core,(p+1)) = 10566546700345005834240 := by dsimp only [core]; decide +kernel
  have den : (∏p∈core,p) = 5283401127708738688395 := by dsimp only [core]; decide +kernel
  rw [num,den] at lt
  have first : (a+1)*((b+1)*10566546700345005834240)<a*(2*(b*5283401127708738688395)) := by simpa only [mul_assoc,mul_comm,mul_left_comm] using lt
  have upA := SharedDonorBound.enlarge amax first
  have second : (b+1)*((61717+1)*10566546700345005834240)<b*(2*(61717*5283401127708738688395)) := by simpa only [mul_assoc,mul_comm,mul_left_comm] using upA
  have upB := SharedDonorBound.enlarge bmax second
  exact (by decide +kernel : ¬ ((123433+1)*((61717+1)*10566546700345005834240)<123433*(2*(61717*5283401127708738688395)))) upB

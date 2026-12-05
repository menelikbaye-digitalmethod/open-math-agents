import OMAReductions.R_oeis_a398769_R1
import Mathlib.Data.List.Rotate

namespace DecimalNecklaces

theorem representative (L : List ℕ) (len : 0<L.length) :
    ∃ w : List ℕ, w.Perm L ∧ (List.range w.length).all (fun j => decide (Nat.ofDigits 10 w ≤ Nat.ofDigits 10 (w.rotate j)))=true ∧ ∃ t<w.length, w.rotate t=L := by
  classical
  let P (v : ℕ) := ∃ i<L.length, Nat.ofDigits 10 (L.rotate i)=v
  have ex : ∃ v,P v := ⟨_,0,len,rfl⟩
  obtain ⟨i,ib,im⟩ := Nat.find_spec ex
  let w := L.rotate i
  have sz : w.length=L.length := List.length_rotate L i
  have canon : (List.range w.length).all (fun j => decide (Nat.ofDigits 10 w ≤ Nat.ofDigits 10 (w.rotate j)))=true := by
    apply List.all_eq_true.mpr
    intro j _
    apply decide_eq_true
    change Nat.ofDigits 10 (L.rotate i)≤Nat.ofDigits 10 ((L.rotate i).rotate j)
    rw [im,List.rotate_rotate]
    exact Nat.find_min' ex ⟨(i+j)%L.length,Nat.mod_lt _ len,congrArg (Nat.ofDigits 10) (List.rotate_mod L _)⟩
  refine ⟨w,List.rotate_perm L i,canon,(L.length-i)%w.length,Nat.mod_lt _ (sz ▸ len),?_⟩
  rw [List.rotate_mod]
  change (L.rotate i).rotate (L.length-i)=L
  rw [List.rotate_rotate,Nat.add_sub_of_le ib.le,List.rotate_length]

end DecimalNecklaces

namespace OMA.R_oeis_a398769_R1_H2_R1
open DecimalNecklaces

/-- The preliminary divisibility filter admits at most two offsets. A hit can occur only on a primitive word. -/
def H1 : Prop := ∀ w : List ℕ,
  let offsets := (List.range w.length).filter (fun i => decide (w.prod*9 ∣ Nat.ofDigits 10 (w.rotate i)))
  let limit := if w.length^2*10^w.length ≤ w.prod^2 then 1 else 2
  let primitive := (List.range w.length).all (fun i => decide (i=0 ∨ w.rotate i≠w))
  (∀ x∈w, x=3 ∨ x=5 ∨ x=7 ∨ x=9) → Odd w.length → offsets.length ≤ limit ∧ (offsets≠[] → primitive=true)

/-- On a primitive necklace begin at its least decimal rotation and apply the full test only to the first eligible offsets. -/
def H2 : Prop := ∀ w : List ℕ,
  let offsets := (List.range w.length).filter (fun i => decide (w.prod*9 ∣ Nat.ofDigits 10 (w.rotate i)))
  let limit := if w.length^2*10^w.length ≤ w.prod^2 then 1 else 2
  let primitive := (List.range w.length).all (fun i => decide (i=0 ∨ w.rotate i≠w))
  let canonical := (List.range w.length).all (fun i => decide (Nat.ofDigits 10 w ≤ Nat.ofDigits 10 (w.rotate i)))
  let rejects := fun i =>
    let v := Nat.ofDigits 10 (w.rotate i)
    decide ((5∈w → v%10=5) → (¬1953125∣v) → ¬w.prod*w.sum∣v)
  canonical=true → primitive=true → (∀ x∈w, x=3 ∨ x=5 ∨ x=7 ∨ x=9) → Odd w.length →
  (3∈w ∨ 9∈w) → 9∣w.sum → w.count 5≤8 → (offsets.take limit).all rejects=true

theorem main : H1 → H2 → OMA.R_oeis_a398769_R1.H2 := by
  intro bounds check k
  dsimp only
  intro parity alphabetL mult3 nine lastDigit fives tail bad
  let L := Nat.digits 10 k
  let score := Nat.ofDigits 10
  let offsets (w : List ℕ) := (List.range w.length).filter (fun i => decide (w.prod*9 ∣ score (w.rotate i)))
  have oddL : Odd L.length := Nat.odd_iff.mpr parity
  obtain ⟨w,perm,canon,t,tb,restore⟩ := representative L oddL.pos
  have vals : score (w.rotate t)=k := by rw [restore]; exact Nat.ofDigits_digits 10 k
  have pw : w.prod=L.prod := perm.prod_eq
  have sw : w.sum=L.sum := perm.sum_eq
  have eligible : t∈offsets w := by
    change _∈(List.range w.length).filter _
    simp only [List.mem_filter,List.mem_range,decide_eq_true_eq]
    refine ⟨tb,?_⟩
    rw [vals,pw]
    exact (Nat.mul_dvd_mul_left L.prod nine).trans bad
  have ab : (∀ x∈w, x=3 ∨ x=5 ∨ x=7 ∨ x=9) := fun d h => alphabetL d (perm.mem_iff.mp h)
  have odd : Odd w.length := perm.length_eq ▸ oddL
  obtain ⟨maxLen,prim⟩ := bounds w ab odd
  have nonempty : offsets w≠[] := by intro eq; simp [eq] at eligible
  have three : 3∈w ∨ 9∈w := mult3.imp perm.mem_iff.mpr perm.mem_iff.mpr
  have rest := check w canon (prim nonempty) ab odd three (sw ▸ nine) ((perm.count_eq 5) ▸ fives)
  rw [List.take_of_length_le maxLen] at rest
  have safe := of_decide_eq_true (List.all_eq_true.mp rest t eligible)
  change ((5∈w → score (w.rotate t)%10=5) → (¬1953125∣score (w.rotate t)) →
    ¬w.prod*w.sum∣score (w.rotate t)) at safe
  rw [vals,pw,sw] at safe
  exact safe (fun h => lastDigit (perm.mem_iff.mp h)) tail bad

end OMA.R_oeis_a398769_R1_H2_R1

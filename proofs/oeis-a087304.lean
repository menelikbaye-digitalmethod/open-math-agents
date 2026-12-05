import OMAStatements.S_oeis_a087304
import Mathlib.Data.Fintype.Pigeonhole

/-! Append a block of ones above the original digits. It increases the digit sum. -/

open OMA.S_oeis_a087304

theorem OMA.solution : type_of% @OMA.S_oeis_a087304.main := by
  intro n hn
  let ones (k : ℕ) := Nat.ofDigits 10 (List.replicate k 1)
  let residue (k : ℕ) : Fin n := ⟨ones k % n, Nat.mod_lt _ hn⟩
  obtain ⟨i,j,lt,same⟩ : ∃ i j, i < j ∧ residue i=residue j := by
    obtain ⟨i,j,ne,h⟩ := Finite.exists_ne_map_eq_of_infinite residue
    exact (lt_or_gt_of_ne ne).elim (fun l => ⟨i,j,l,h⟩) (fun l => ⟨j,i,l,h.symm⟩)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt lt
  let r := ones (k+1)
  have split : ones (i+(k+1))=ones i+10^i*r := by
    change Nat.ofDigits 10 (List.replicate (i+(k+1)) 1)=_
    rw [List.replicate_add,Nat.ofDigits_append,List.length_replicate]
  have congr : ones i ≡ ones (i+(k+1)) [MOD n] := congrArg Fin.val same
  rw [split] at congr
  have divides : n ∣ 10^i*r := by simpa using congr.dvd'
  have dr : Nat.digits 10 r=List.replicate (k+1) 1 :=
    Nat.digits_ofDigits 10 (by decide) _ (by simp) (by simp)
  have positive : 0 < r := by
    by_contra! zero
    simp [Nat.eq_zero_of_le_zero zero] at dr
  let l := (Nat.digits 10 n).length
  let m := n+10^(l+i)*r
  have digits : Nat.digits 10 m=Nat.digits 10 n ++ List.replicate i 0 ++
      List.replicate (k+1) 1 := by
    rw [←dr]
    exact (Nat.digits_append_zeroes_append_digits (by decide) positive).symm
  refine ⟨m,Nat.lt_add_of_pos_right (by positivity),?_,?_,?_⟩
  · apply dvd_add (dvd_refl n)
    rw [pow_add,mul_assoc]
    exact dvd_mul_of_dvd_right divides _
  · intro j equal
    have sums := congrArg (fun a => (Nat.digits 10 a).sum) equal
    simp [digits,Nat.digits_base_pow_mul (by decide : 1 < 10) hn,List.sum_replicate] at sums
  · simp [digitProduct,digits]

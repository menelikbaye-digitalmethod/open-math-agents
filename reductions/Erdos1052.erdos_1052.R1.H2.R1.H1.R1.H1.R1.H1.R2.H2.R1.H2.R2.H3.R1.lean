import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2

/-! The nine-bit exclusion leaves two compulsory suppliers, 19 and 31.
At least one of 37 and 43 must also be present.
Removing the six identified primes reduces the ternary budget to two. The
ordinary labels 5 and 7 have already been spent, on 19 and 13 respectively. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R1

open Finset

/-- A nine-bit separation if 19 or 31 is missing, or if 37 and 43 both are. -/
def H1 : Prop := ∀ P : Finset ℕ,
    ((∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      (∑ p ∈ P, (p + 1).factorization 3) ≤ 4 ∧
      ∀ r, 3 < r → (∑ p ∈ P, (p + 1).factorization r) ≤ if r ∈ P then 1 else 0) →
    17 ∉ P → 23 ∉ P → (19 ∉ P ∨ 31 ∉ P ∨ (37 ∉ P ∧ 43 ∉ P)) →
    let S := 128 * ∏ p ∈ P, (p + 1)
    let K := 243 * ∏ p ∈ P, p
    S < K → 513 * S < 512 * K

/-- The remaining prime forest lives above 31. Its only possible external
ordinary predecessor labels are 11, 13, 19 and 31. -/
def H2 : Prop := ∀ X : Finset ℕ,
    (∀ p ∈ X, p.Prime ∧ 31 < p) →
    (∑ p ∈ X, (p + 1).factorization 3) ≤ 2 →
    (∀ r, 3 < r → (∑ p ∈ X, (p + 1).factorization r) ≤
       if r ∈ X ∨ r ∈ ({11,13,19,31} : Finset ℕ) then 1 else 0) →
    (37 ∈ X ∨ 43 ∈ X) →
    let S := 2097152 * ∏ p ∈ X, (p + 1)
    let K := 2274129 * ∏ p ∈ X, p
    S < K → (2 ^ 128 + 1) * S < 2 ^ 128 * K

private theorem transfer (S K : ℕ) (sub : S < K) (gap : 513*S < 512*K) :
    (2^128+1)*S < 2^128*K := by
  have h := Nat.mul_le_mul_left (2^128-512) (Nat.le_of_lt sub)
  norm_num at h ⊢
  omega

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2.H3 := by
  intro small rest P h no23 _ _ has5 has7 has11 has13 no17
  dsimp only
  intro sub
  by_cases has19 : 19 ∈ P
  · by_cases has31 : 31 ∈ P
    · by_cases step : 37 ∈ P ∨ 43 ∈ P
      swap
      · exact transfer _ _ sub (small P h no17 no23 (Or.inr (Or.inr
          ⟨fun m => step (Or.inl m),fun m => step (Or.inr m)⟩)) sub)
      obtain ⟨pr,three,labels⟩ := h
      let F : Finset ℕ := {5,7,11,13,19,31}
      let X := P \ F
      have Fsub : F ⊆ P := by
        intro p hp
        simp only [F,mem_insert,mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have Xsub : X ⊆ P := sdiff_subset
      have splitCost (r : ℕ) : (∑ p ∈ X, (p+1).factorization r) +
          (∑ p ∈ F, (p+1).factorization r) = ∑ p ∈ P, (p+1).factorization r :=
        sum_sdiff Fsub
      have f3 : (∑ p ∈ F, (p+1).factorization 3) = 2 := by decide +kernel
      have f5 : (∑ p ∈ F, (p+1).factorization 5) = 1 := by decide +kernel
      have f7 : (∑ p ∈ F, (p+1).factorization 7) = 1 := by decide +kernel
      have cap3 : (∑ p ∈ X, (p+1).factorization 3) ≤ 2 := by
        have h := splitCost 3
        omega
      have spent {r : ℕ} (hr : 3 < r) (hrP : r ∈ P)
          (hF : (∑ p ∈ F, (p+1).factorization r) = 1) :
          (∑ p ∈ X, (p+1).factorization r) = 0 := by
        have a := labels r hr
        rw [if_pos hrP] at a
        have b := splitCost r
        omega
      have spent5 := spent (by decide : 3 < 5) has5 f5
      have spent7 := spent (by decide : 3 < 7) has7 f7
      have no29 : 29 ∉ X := by
        intro hy
        have le := single_le_sum (f:=fun p : ℕ => (p+1).factorization 5)
          (fun _ _ => Nat.zero_le _) hy
        have v : (29+1 : ℕ).factorization 5 = 1 := by decide +kernel
        omega
      have hi (p : ℕ) (hx : p ∈ X) : p.Prime ∧ 31 < p := by
        have pp := pr p (Xsub hx)
        refine ⟨pp.1,?_⟩
        by_contra! le
        have check : ∀ j : Fin 32, j.val.Prime → 3 < j.val →
          (j.val ∈ ({5,7,11,13,17,19,23,29,31} : Finset ℕ)) := by decide +kernel
        have mem := check ⟨p,by omega⟩ pp.1 pp.2
        change p ∈ ({5,7,11,13,17,19,23,29,31} : Finset ℕ) at mem
        have hf : p ∉ F := (mem_sdiff.mp hx).2
        have p17 : p ≠ 17 := fun h => no17 (h ▸ Xsub hx)
        have p23 : p ≠ 23 := fun h => no23 (h ▸ Xsub hx)
        have p29 : p ≠ 29 := fun h => no29 (h ▸ hx)
        simp only [F,mem_insert,mem_singleton] at hf
        simp only [mem_insert,mem_singleton,p17,p23,p29,false_or] at mem
        exact hf mem
      have remain (r : ℕ) (hr : 3 < r) :
          (∑ p ∈ X, (p+1).factorization r) ≤
          if r ∈ X ∨ r ∈ ({11,13,19,31} : Finset ℕ) then 1 else 0 := by
        by_cases r5 : r=5
        · subst r; rw [spent5]; exact Nat.zero_le _
        by_cases r7 : r=7
        · subst r; rw [spent7]; exact Nat.zero_le _
        have l := labels r hr
        have o := splitCost r
        by_cases rP : r ∈ P
        · have sel : r ∈ X ∨ r ∈ ({11,13,19,31} : Finset ℕ) := by
            by_cases rF : r ∈ F
            · right
              simpa only [F,mem_insert,mem_singleton,r5,r7,false_or] using rF
            · exact Or.inl (mem_sdiff.mpr ⟨rP,rF⟩)
          rw [if_pos sel]
          rw [if_pos rP] at l
          omega
        · rw [if_neg rP] at l
          have ze : (∑ p ∈ X, (p+1).factorization r) = 0 := by omega
          rw [ze]; exact Nat.zero_le _
      have a : (∏ p ∈ X, (p+1)) * (∏ p ∈ F, (p+1)) = ∏ p ∈ P, (p+1) := prod_sdiff Fsub
      have b : (∏ p ∈ X, p) * (∏ p ∈ F, p) = ∏ p ∈ P, p := prod_sdiff Fsub
      have pa : (∏ p ∈ F, (p+1)) = 5160960 := by decide +kernel
      have pb : (∏ p ∈ F, p) = 2947945 := by decide +kernel
      rw [pa] at a
      rw [pb] at b
      rw [←a,←b] at sub ⊢
      have mark : 37 ∈ X ∨ 43 ∈ X := by
        rcases step with m | m
        · exact Or.inl (mem_sdiff.mpr ⟨m,by decide⟩)
        · exact Or.inr (mem_sdiff.mpr ⟨m,by decide⟩)
      have work := rest X hi cap3 remain mark
      dsimp only at work
      have hs : 2097152 * (∏ p ∈ X, (p+1)) < 2274129 * (∏ p ∈ X,p) := by omega
      have done := work hs
      norm_num at done ⊢
      omega
    · exact transfer _ _ sub (small P h no17 no23 (Or.inr (Or.inl has31)) sub)
  · exact transfer _ _ sub (small P h no17 no23 (Or.inl has19) sub)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R2_H3_R1

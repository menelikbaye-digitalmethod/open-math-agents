import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1

/-! RGerhardt-Pressmind's middle-row balance in PR 76219 has four factors of
three in the ordinary successors. At minimum 191, removing 191 cancels
192 = 64 × 3, and leaves a balance with three factors of three. The number
of their recipients separates the two larger finite forests. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1
open Finset
private theorem pass_balance {R F : Finset ℕ} (sub : F ⊆ R) {x y l d l' d' c : ℕ}
    (hc : 0 < c) (hl : l*(∏ p ∈ F, (p+1)) = c*l') (hd : d*(∏ p ∈ F, p) = c*d')
    (bal : x*l*(∏ p ∈ R, (p+1)) = y*d*(∏ p ∈ R, p)) :
    x*l'*(∏ p ∈ R \ F, (p+1)) = y*d'*(∏ p ∈ R \ F, p) := by
  rw [← prod_sdiff (f := fun p : ℕ => p+1) sub,
      ← prod_sdiff (f := fun p : ℕ => p) sub] at bal
  apply Nat.eq_of_mul_eq_mul_left hc
  calc
    _ = x*(c*l')*(∏ p ∈ R \ F, (p+1)) := by ring
    _ = x*l*((∏ p ∈ R \ F, (p+1))*(∏ p ∈ F, (p+1))) := by rw [← hl]; ring
    _ = y*d*((∏ p ∈ R \ F, p)*(∏ p ∈ F, p)) := bal
    _ = y*(c*d')*(∏ p ∈ R \ F,p) := by rw [← hd]; ring
    _ = _ := by ring

private theorem below_removed {R F : Finset ℕ} {L p : ℕ}
    (h : R.filter (· ≤ L) = F) (hp : p ∈ R \ F) : L < p := by
  rcases mem_sdiff.mp hp with ⟨hr,hf⟩
  by_contra! small
  apply hf
  rw [← h]
  exact mem_filter.mpr ⟨hr,small⟩



/-- Index bound for the remaining listed minima other than 191 and 383. -/
def H1 : Prop := ∃P : Nat, ∀ (p : Nat) (S : Finset Nat), p.Prime → 53≤p →
  (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat)) →
  ((2^(8*p)+1)/257)*2^40*(∏r∈S,(r+1))=2^(8*p+1)*2152976517*(∏r∈S,r) →
  (∀r∈S,¬257∣r+1) → (∑r∈S,(r+1).factorization 3)=4 →
  (∃m∈S,m∈({281,431,563,647,751,761,863,1097,1151,1523,1951,2591}:Finset Nat) ∧ ∀r∈S,m≤r) → p≤P

/-- Index bound after cancelling 191, with at most two recipients of the remaining three factors. -/
def H2 : Prop := ∃P : Nat, ∀ (p : Nat) (U : Finset Nat), p.Prime → 53≤p →
  (∀r∈U,191<r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat)) →
  ((2^(8*p)+1)/257)*2^46*(∏r∈U,(r+1))=2^(8*p+1)*137072838249*(∏r∈U,r) →
  (∀r∈U,¬257∣r+1) → (∑r∈U,(r+1).factorization 3)=3 →
  (U.filter (fun r=>3∣r+1)).card≤2 → p≤P

/-- Index bound after cancelling 191, with three distinct recipients of the remaining three factors. -/
def H3 : Prop := ∃P : Nat, ∀ (p : Nat) (U : Finset Nat), p.Prime → 53≤p →
  (∀r∈U,191<r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat)) →
  ((2^(8*p)+1)/257)*2^46*(∏r∈U,(r+1))=2^(8*p+1)*137072838249*(∏r∈U,r) →
  (∀r∈U,¬257∣r+1) → (∑r∈U,(r+1).factorization 3)=3 →
  3≤(U.filter (fun r=>3∣r+1)).card → p≤P

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1.H3 := by
  rintro ⟨A,other⟩ ⟨B,few⟩ ⟨C,three⟩
  refine ⟨max A (max B C),?_⟩
  intro p S
  dsimp only
  rintro ⟨pp,big,_,pr,bal,free,total,_⟩ ⟨m,hit,listed,least⟩ _ off
  have no257 (r : Nat) (h : r∈S) := (free r h).2.2
  by_cases equal : m=191
  · subst m
    have leastSet : S.filter (·≤191)=({191}:Finset Nat) := by
      ext r
      simp only [mem_filter,mem_singleton]
      constructor
      · exact fun ⟨h,hi⟩ => Nat.le_antisymm hi (least r h)
      · rintro rfl
        exact ⟨hit,le_rfl⟩
    have sub : ({191}:Finset Nat)⊆S := by rw [←leastSet]; exact filter_subset _ _
    let U := S\({191}:Finset Nat)
    have pr' (r : Nat) (hr : r∈U) := And.intro (below_removed leastSet hr) (pr r (mem_sdiff.mp hr).1).2
    have free' (r : Nat) (hr : r∈U) := no257 r (mem_sdiff.mp hr).1
    have eq' : ((2^(8*p)+1)/257)*2^46*(∏r∈U,(r+1))=2^(8*p+1)*137072838249*(∏r∈U,r) :=
      pass_balance (c:=3) sub (by decide) (by decide +kernel) (by decide +kernel) bal
    have used : (∑r∈({191}:Finset Nat),(r+1).factorization 3)=1 := by decide +kernel
    have total' : (∑r∈U,(r+1).factorization 3)=3 := by
      rw [←sum_sdiff (f:=fun r : Nat=>(r+1).factorization 3) sub,used] at total
      dsimp [U]
      omega
    by_cases n : (U.filter (fun r=>3∣r+1)).card≤2
    · exact (few p U pp big pr' eq' free' total' n).trans ((le_max_left B C).trans (le_max_right A _))
    · exact (three p U pp big pr' eq' free' total' (by omega)).trans ((le_max_right B C).trans (le_max_right A _))
  · have otherMin : m∈({281,431,563,647,751,761,863,1097,1151,1523,1951,2591}:Finset Nat) := by
      have neq : m≠383 := by rintro rfl; exact off ⟨hit,least⟩
      simp only [mem_insert,mem_singleton] at listed ⊢
      omega
    exact (other p S pp big pr bal no257 total ⟨m,hit,otherMin,least⟩).trans (le_max_left A _)
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1

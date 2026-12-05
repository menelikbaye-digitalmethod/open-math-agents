import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1

/-! In the middle balance of PR 76219, cancelling the least element 383
and its successor 384 removes one factor of three and seven factors of two.
The remaining three factors of three have one, two or three recipients. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1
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




/-- Index bound when at most one prime receive the remaining three factors. -/
def H1 : Prop := ∃P : Nat, ∀ (p : Nat) (U : Finset Nat), p.Prime → 53≤p →
  (∀r∈U,383<r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat)) →
  ((2^(8*p)+1)/257)*2^47*(∏r∈U,(r+1))=2^(8*p+1)*274863335337*(∏r∈U,r) →
  (∀r∈U,¬257∣r+1) → (∑r∈U,(r+1).factorization 3)=3 →
  (U.filter (fun r=>3∣r+1)).card≤1 → p≤P

/-- Index bound when two distinct primes receive the remaining three factors. -/
def H2 : Prop := ∃P : Nat, ∀ (p : Nat) (U : Finset Nat), p.Prime → 53≤p →
  (∀r∈U,383<r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat)) →
  ((2^(8*p)+1)/257)*2^47*(∏r∈U,(r+1))=2^(8*p+1)*274863335337*(∏r∈U,r) →
  (∀r∈U,¬257∣r+1) → (∑r∈U,(r+1).factorization 3)=3 →
  (U.filter (fun r=>3∣r+1)).card=2 → p≤P

/-- Index bound when at least three primes receive the remaining three factors. -/
def H3 : Prop := ∃P : Nat, ∀ (p : Nat) (U : Finset Nat), p.Prime → 53≤p →
  (∀r∈U,383<r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat)) →
  ((2^(8*p)+1)/257)*2^47*(∏r∈U,(r+1))=2^(8*p+1)*274863335337*(∏r∈U,r) →
  (∀r∈U,¬257∣r+1) → (∑r∈U,(r+1).factorization 3)=3 →
  (U.filter (fun r=>3∣r+1)).card≥3 → p≤P

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1.H4 := by
  rintro ⟨A,one⟩ ⟨B,two⟩ ⟨C,three⟩
  refine ⟨max A (max B C),?_⟩
  intro p S
  dsimp only
  rintro ⟨pp,big,_,pr,bal,free,total,_⟩ _ _ ⟨hit,least⟩
  have leastSet : S.filter (·≤383)=({383}:Finset Nat) := by
    ext r
    simp only [mem_filter,mem_singleton]
    constructor
    · exact fun ⟨h,hi⟩ => Nat.le_antisymm hi (least r h)
    · rintro rfl
      exact ⟨hit,le_rfl⟩
  have sub : ({383}:Finset Nat)⊆S := by rw [←leastSet]; exact filter_subset _ _
  let U := S\({383}:Finset Nat)
  have ordinary (r : Nat) (hr : r∈U) := And.intro (below_removed leastSet hr) (pr r (mem_sdiff.mp hr).1).2
  have unused (r : Nat) (hr : r∈U) := (free r (mem_sdiff.mp hr).1).2.2
  have eq : ((2^(8*p)+1)/257)*2^47*(∏r∈U,(r+1))=2^(8*p+1)*274863335337*(∏r∈U,r) :=
    pass_balance (c:=3) sub (by decide) (by decide +kernel) (by decide +kernel) bal
  have used : (∑r∈({383}:Finset Nat),(r+1).factorization 3)=1 := by decide +kernel
  have budget : (∑r∈U,(r+1).factorization 3)=3 := by
    rw [←sum_sdiff (f:=fun r : Nat=>(r+1).factorization 3) sub,used] at total
    dsimp [U]
    omega
  by_cases h : (U.filter (fun r=>3∣r+1)).card≤1
  · exact (one p U pp big ordinary eq unused budget h).trans (le_max_left A _)
  by_cases k : (U.filter (fun r=>3∣r+1)).card=2
  · exact (two p U pp big ordinary eq unused budget k).trans ((le_max_left B C).trans (le_max_right A _))
  · exact (three p U pp big ordinary eq unused budget (by omega)).trans ((le_max_right B C).trans (le_max_right A _))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1

/-! In the four-unit case of Erdős 1052, PR 91924 cancels the least prime
47. Here the next prime has three possible values. Their successors consume
different factors from the balance: 752 = 16 * 47, 888 = 8 * 3 * 37 and
992 = 32 * 31. Each new equation concerns only primes above the removed
prime. The starting balance is Jonathan Bertholet's. The three candidates
come from the dyadic forest method of PR 67114. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1_H2_R1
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


/-- Only three possible primes can be the least prime after 47. -/
def H1 : Prop := ∀ (a : ℕ) (S : Finset ℕ), 262 ≤ a →
    (∀r∈S,47<r ∧ r.Prime ∧ r≠2 ∧ r∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ)) →
    (2^a+1)*2^34*(∏r∈S,(r+1))=2^(a+1)*8603714673*(∏r∈S,r) →
    (∀r∈S,¬257∣r+1) → (∑r∈S,(r+1).factorization 3)=3 →
    (∀r∈S,(r+1).factorization 3 ≤ 1) →
    ∃q∈({751,887,991}:Finset ℕ), q∈S ∧ ∀r∈S,q ≤ r

/-- A uniform exponent bound after cancelling 751 and its successor. -/
def H2 : Prop := ∃A : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    262 ≤ a →
    (∀r∈S,751<r ∧ r.Prime ∧ r≠2 ∧ r∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ)) →
    (2^a+1)*2^38*(∏r∈S,(r+1))=2^(a+1)*137476377009*(∏r∈S,r) →
    (∀r∈S,¬257∣r+1) → (∑r∈S,(r+1).factorization 3)=3 →
    (∀r∈S,(r+1).factorization 3 ≤ 1) → a ≤ A

/-- A uniform exponent bound after cancelling 887 and its successor. -/
def H3 : Prop := ∃A : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    262 ≤ a →
    (∀r∈S,887<r ∧ r.Prime ∧ r≠2 ∧ r∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ)) →
    (2^a+1)*2^37*(∏r∈S,(r+1))=2^(a+1)*68752206441*(∏r∈S,r) →
    (∀r∈S,¬257∣r+1) → (∑r∈S,(r+1).factorization 3)=2 →
    (∀r∈S,(r+1).factorization 3 ≤ 1) → a ≤ A

/-- A uniform exponent bound after cancelling 991 and its successor. -/
def H4 : Prop := ∃A : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    262 ≤ a →
    (∀r∈S,991<r ∧ r.Prime ∧ r≠2 ∧ r∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ)) →
    (2^a+1)*2^39*(∏r∈S,(r+1))=2^(a+1)*275041330353*(∏r∈S,r) →
    (∀r∈S,¬257∣r+1) → (∑r∈S,(r+1).factorization 3)=3 →
    (∀r∈S,(r+1).factorization 3 ≤ 1) → a ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1.H2 := by
  rintro classify ⟨A,left⟩ ⟨B,mid⟩ ⟨C,right⟩
  refine ⟨max A (max B C),?_⟩
  intro a S _ high _ pr bal locks total small _
  have no257 (r : ℕ) (h : r∈S) := (locks r h).2.2
  obtain ⟨q,which,hit,least⟩ := classify a S high pr bal no257 total small
  let F := ({q}:Finset ℕ)
  let U := S\F
  have sub : F⊆S := singleton_subset_iff.mpr hit
  have pr' (r : ℕ) (h : r∈U) : q<r ∧ r.Prime ∧ r≠2 ∧ r∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ) := by
    obtain ⟨hS,hF⟩ := mem_sdiff.mp h
    have ne : q≠r := by rintro rfl; exact hF (mem_singleton_self _)
    exact ⟨lt_of_le_of_ne (least r hS) ne,(pr r hS).2⟩
  have free (r : ℕ) (h : r∈U) := no257 r (mem_sdiff.mp h).1
  have units (r : ℕ) (h : r∈U) := small r (mem_sdiff.mp h).1
  have rest {k : ℕ} (spent : (∑r∈F,(r+1).factorization 3)=k) :
      (∑r∈U,(r+1).factorization 3)=3-k := by
    have eq := total
    rw [←sum_sdiff (f:=fun r : ℕ=>(r+1).factorization 3) sub,spent] at eq
    dsimp only [U]; omega
  simp only [mem_insert,mem_singleton] at which
  rcases which with rfl|rfl|rfl
  · have eq := pass_balance sub (by decide : 0<47)
        (by decide +kernel : 2^34*(∏r∈F,(r+1))=47*2^38)
        (by decide +kernel : 8603714673*(∏r∈F,r)=47*137476377009) bal
    exact (left a U high pr' eq free (rest (k:=0) (by decide +kernel)) units).trans (le_max_left A _)
  · have eq := pass_balance sub (by decide : 0<111)
        (by decide +kernel : 2^34*(∏r∈F,(r+1))=111*2^37)
        (by decide +kernel : 8603714673*(∏r∈F,r)=111*68752206441) bal
    exact (mid a U high pr' eq free (rest (k:=1) (by decide +kernel)) units).trans ((le_max_left B C).trans (le_max_right A _))
  · have eq := pass_balance sub (by decide : 0<31)
        (by decide +kernel : 2^34*(∏r∈F,(r+1))=31*2^39)
        (by decide +kernel : 8603714673*(∏r∈F,r)=31*275041330353) bal
    exact (right a U high pr' eq free (rest (k:=0) (by decide +kernel)) units).trans ((le_max_right B C).trans (le_max_right A _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1_H2_R1

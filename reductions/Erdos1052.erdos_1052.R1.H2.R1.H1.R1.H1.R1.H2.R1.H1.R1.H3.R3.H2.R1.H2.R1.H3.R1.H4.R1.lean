import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1

/-! After the least prime 73 in CBaquero's PR 82796, the next two
primes can be narrowed to 127 and one of four values. Cancelling both
gives three types of remaining balance. The successor of 991 uses 31,
the successor of 1471 uses 23, and the other two successors use at
least one factor of three. The starting numerical classification uses
the certified dyadic forest from PR 67114. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1_H4_R1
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



/-- The first prime after 73 is 127 and only four primes can follow it. -/
def H1 : Prop := ∀ (a : ℕ) (S : Finset ℕ), 262≤a →
    (∀r∈S,73<r ∧ r.Prime ∧ r≠2 ∧ r∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ)) →
    (2^a+1)*2^31*(∏r∈S,(r+1))=2^(a+1)*1083504033*(∏r∈S,r) →
    (∀r∈S,¬257∣r+1) → (∑r∈S,(r+1).factorization 3)=4 →
    (∀r∈S,(r+1).factorization 3≤2) →
    (S.filter (fun r=>(r+1).factorization 3=2)).card=1 →
    ∃q∈({991,1151,1471,1523}:Finset ℕ),S.filter (·≤q)={127,q}

/-- The bound after cancelling 127 and 991, whose successor supplies 31. -/
def H2 : Prop := ∃A : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 262≤a →
    (∀r∈S,991<r ∧ r.Prime ∧ r≠2 ∧ r∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ)) →
    (2^a+1)*2^43*(∏r∈S,(r+1))=2^(a+1)*4398921518751*(∏r∈S,r) →
    (∀r∈S,¬257∣r+1) → (∑r∈S,(r+1).factorization 3)=4 →
    (∀r∈S,(r+1).factorization 3≤2) →
    (S.filter (fun r=>(r+1).factorization 3=2)).card=1 → a≤A

/-- The bound after cancelling 127 and 1471, whose successor supplies 23. -/
def H3 : Prop := ∃A : ℕ, ∀ (a : ℕ) (S : Finset ℕ), 262≤a →
    (∀r∈S,1471<r ∧ r.Prime ∧ r≠2 ∧ r∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ)) →
    (2^a+1)*2^44*(∏r∈S,(r+1))=2^(a+1)*8800737953607*(∏r∈S,r) →
    (∀r∈S,¬257∣r+1) → (∑r∈S,(r+1).factorization 3)=4 →
    (∀r∈S,(r+1).factorization 3≤2) →
    (S.filter (fun r=>(r+1).factorization 3=2)).card=1 → a≤A

/-- The bound when the second cancellation uses one or two factors of three. -/
def H4 : Prop := ∃A : ℕ, ∀ (q a : ℕ) (S : Finset ℕ), q∈({1151,1523}:Finset ℕ) →
    262≤a →
    (∀r∈S,q<r ∧ r.Prime ∧ r≠2 ∧ r∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ)) →
    (2^a+1)*2^(if q=1151 then 45 else 40)*(∏r∈S,(r+1))=2^(a+1)*(if q=1151 then 17598152114649 else 550058880753)*(∏r∈S,r) →
    (∀r∈S,¬257∣r+1) → (∑r∈S,(r+1).factorization 3)=(if q=1151 then 2 else 3) →
    (∀r∈S,(r+1).factorization 3≤2) →
    (S.filter (fun r=>(r+1).factorization 3=2)).card=(if q=1151 then 0 else 1) → a≤A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1.H4 := by
  rintro classify ⟨A,uses31⟩ ⟨B,uses23⟩ ⟨C,uses3⟩
  refine ⟨max A (max B C),?_⟩
  intro a S _ high _ prime bal locks total small two _
  have free (p : ℕ) (h:p∈S) := (locks p h).2.2
  obtain ⟨q,which,initial⟩:=classify a S high prime bal free total small two
  let F:=({127,q}:Finset ℕ)
  let U:=S\F
  have sub : F⊆S := by rw [show F=S.filter (·≤q) from initial.symm];exact filter_subset _ _
  have pr (p : ℕ) (h:p∈U) : q<p ∧ p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ) :=
    ⟨below_removed initial h,(prime p (mem_sdiff.mp h).1).2⟩
  have lock (p : ℕ) (h:p∈U) := free p (mem_sdiff.mp h).1
  have upper (p : ℕ) (h:p∈U) := small p (mem_sdiff.mp h).1
  have sumEq := total
  rw [←sum_sdiff (f:=fun r : ℕ=>(r+1).factorization 3) sub] at sumEq
  have rest (k : ℕ) (used : (∑r∈F,(r+1).factorization 3)=k) :
      (∑r∈U,(r+1).factorization 3)=4-k := by dsimp only [U];omega
  let dbl:=fun r : ℕ=>(r+1).factorization 3=2
  have split : U.filter dbl=S.filter dbl \ F.filter dbl := by
    ext r;simp only [U,mem_filter,mem_sdiff];tauto
  have count (k : ℕ) (used : (F.filter dbl).card=k) : (U.filter dbl).card=1-k := by
    rw [split,card_sdiff_of_subset (filter_subset_filter _ sub),used]
    exact congrArg (fun n : ℕ=>n-k) two
  simp only [mem_insert,mem_singleton] at which
  rcases which with rfl|rfl|rfl|rfl
  · have eq:=pass_balance sub (by decide : 0<31)
        (by decide +kernel : 2^31*(∏r∈F,(r+1))=31*2^43)
        (by decide +kernel : 1083504033*(∏r∈F,r)=31*4398921518751) bal
    have s:=rest 0 (by decide +kernel)
    have d:=count 0 (by decide +kernel)
    exact (uses31 a U high pr eq lock s upper d).trans (le_max_left A _)
  · have eq:=pass_balance sub (by decide : 0<9)
        (by decide +kernel : 2^31*(∏r∈F,(r+1))=9*2^45)
        (by decide +kernel : 1083504033*(∏r∈F,r)=9*17598152114649) bal
    have s:=rest 2 (by decide +kernel)
    have d:=count 1 (by decide +kernel)
    have h:=uses3 1151 a U (by decide) high pr (by simpa using eq) lock
      (by simpa using s) upper (by simpa [dbl] using d)
    exact h.trans ((le_max_right B C).trans (le_max_right A _))
  · have eq:=pass_balance sub (by decide : 0<23)
        (by decide +kernel : 2^31*(∏r∈F,(r+1))=23*2^44)
        (by decide +kernel : 1083504033*(∏r∈F,r)=23*8800737953607) bal
    have s:=rest 0 (by decide +kernel)
    have d:=count 0 (by decide +kernel)
    exact (uses23 a U high pr eq lock s upper d).trans ((le_max_left B C).trans (le_max_right A _))
  · have eq:=pass_balance sub (by decide : 0<381)
        (by decide +kernel : 2^31*(∏r∈F,(r+1))=381*2^40)
        (by decide +kernel : 1083504033*(∏r∈F,r)=381*550058880753) bal
    have s:=rest 1 (by decide +kernel)
    have d:=count 0 (by decide +kernel)
    have h:=uses3 1523 a U (by decide) high pr (by simpa using eq) lock
      (by simpa using s) upper (by simpa [dbl] using d)
    exact h.trans ((le_max_right B C).trans (le_max_right A _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1_H4_R1

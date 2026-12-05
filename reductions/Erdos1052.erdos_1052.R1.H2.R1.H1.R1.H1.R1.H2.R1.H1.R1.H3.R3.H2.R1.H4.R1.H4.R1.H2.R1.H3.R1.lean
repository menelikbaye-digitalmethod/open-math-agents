import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1

/-! In the first 47 residual, split the normalized balance into three
possible initial prime sets. Removing each initial set produces a different
fixed denominator and a smaller remaining support. Any bound for the prime
index bounds the terminal because it divides the nonzero cyclotomic quotient.
The balance and terminal graph are due to RGerhardt-Pressmind, PRs 63908 and
74139. Their earlier classification leaves minima 191, 283 and 383. The
classification below also excludes 191 and specifies two prefixes after 383. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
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



/-- Three possible initial prime sets in the physical residual balance. -/
def H1 : Prop := ∀ (p : Nat) (S : Finset Nat), p.Prime → 53≤p →
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat)) →
    ((2^(8*p)+1)/257)*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8608629087*(∏r∈S,r) →
    (∀r∈S,¬257∣r+1) → (∑r∈S,(r+1).factorization 3)=2 →
    S.filter (·≤283)={283} ∨
    S.filter (·≤487)={383,487} ∨
    S.filter (·≤6121)={383,751,1531,1951,3061,6121}

/-- Uniform index bound after cancelling the prefix ending at 283. -/
def H2 : Prop := ∃P : Nat, ∀ (p : Nat) (U : Finset Nat),
    p.Prime → 53≤p →
    (∀r∈U,283<r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat)) →
    ((2^(8*p)+1)/257)*2^44*(∏r∈U,(r+1))=2^(8*p+1)*34313268051*(∏r∈U,r) →
    (∀r∈U,¬257∣r+1) → (∑r∈U,(r+1).factorization 3)=2 → p≤P

/-- Uniform index bound after cancelling the prefix ending at 487. -/
def H3 : Prop := ∃P : Nat, ∀ (p : Nat) (U : Finset Nat),
    p.Prime → 53≤p →
    (∀r∈U,487<r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat)) →
    ((2^(8*p)+1)/257)*2^52*(∏r∈U,(r+1))=2^(8*p+1)*8774262873969*(∏r∈U,r) →
    (∀r∈U,¬257∣r+1) → (∑r∈U,(r+1).factorization 3)=1 → p≤P

/-- Uniform index bound after cancelling the prefix ending at 6121. -/
def H4 : Prop := ∃P : Nat, ∀ (p : Nat) (U : Finset Nat),
    p.Prime → 53≤p →
    (∀r∈U,6121<r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat)) →
    ((2^(8*p)+1)/257)*2^62*(∏r∈U,(r+1))=2^(8*p+1)*8976450376349727*(∏r∈U,r) →
    (∀r∈U,¬257∣r+1) → (∑r∈U,(r+1).factorization 3)=1 → p≤P

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1.H3 := by
  rintro cls ⟨A,first⟩ ⟨B,second⟩ ⟨C,third⟩
  let M := max A (max B C)
  refine ⟨2^(8*M)+1,?_⟩
  intro p S
  dsimp only
  rintro ⟨pp,big,_,ordinary,balance,unused,budget,_⟩ _ _ ⟨r,hit⟩ _
  have free (r : Nat) (h : r∈S) := (unused r h).2.2
  have reduce {q c z d cost : Nat} {F : Finset Nat}
      (h : S.filter (·≤q)=F) (positive : 0<c)
      (num : 2^42*(∏r∈F,(r+1))=c*2^z) (den : 8608629087*(∏r∈F,r)=c*d)
      (spent : (∑r∈F,(r+1).factorization 3)=cost) :
      (∀r∈S\F,q<r ∧ r.Prime ∧ r∉({257,331,661}:Finset Nat)) ∧
      ((2^(8*p)+1)/257)*2^z*(∏r∈S\F,(r+1))=2^(8*p+1)*d*(∏r∈S\F,r) ∧
      (∀r∈S\F,¬257∣r+1) ∧ (∑r∈S\F,(r+1).factorization 3)=2-cost := by
    have sub : F⊆S := by rw [←h]; exact filter_subset _ _
    refine ⟨fun t u=>⟨below_removed h u,(ordinary t (mem_sdiff.mp u).1).2⟩,
      pass_balance sub positive num den balance,fun t u=>free t (mem_sdiff.mp u).1,?_⟩
    have total := budget
    rw [←sum_sdiff (f:=fun t : Nat=>(t+1).factorization 3) sub,spent] at total
    omega
  have bound : p≤M := by
    rcases cls p S pp big ordinary balance free budget with h|h|h
    · obtain ⟨pr,e,n,t⟩ := reduce (c:=71) (z:=44) (d:=34313268051) (cost:=0) h
          (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      exact (first p _ pp big pr e n t).trans (le_max_left A _)
    · obtain ⟨pr,e,n,t⟩ := reduce (c:=183) (z:=52) (d:=8774262873969) (cost:=1) h
          (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      exact (second p _ pp big pr e n t).trans ((le_max_left B C).trans (le_max_right A _))
    · obtain ⟨pr,e,n,t⟩ := reduce (c:=15437829563553) (z:=62) (d:=8976450376349727) (cost:=1) h
          (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      exact (third p _ pp big pr e n t).trans ((le_max_right B C).trans (le_max_right A _))
  have high : 2^8≤(2:Nat)^(8*p) := Nat.pow_le_pow_right (by decide) (by omega)
  have positive : 0<(2^(8*p)+1)/257 := Nat.div_pos (by norm_num at high ⊢; omega) (by decide)
  exact ⟨r,hit,(Nat.le_of_dvd positive hit.2.2).trans
    ((Nat.div_le_self _ 257).trans (Nat.add_le_add_right
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 bound)) 1))⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1

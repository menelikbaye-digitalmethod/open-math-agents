import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1
-- Credit: @RGerhardt-Pressmind

/-!
Reduce the 37-present exponent-eleven balance to a finite choice of its first
two residual primes and three smaller exact balances. The input balance and
the single supplier of 19 are from @kaleidoKurt's PR #43647. Removing 37
consumes that supply since 38 = 2 · 19. The remaining cancellations use the
successors of 23 and 31, or those of 23 and 47. With first prime 31, the
second prime stays as a parameter in the numerator.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1
open Finset

private theorem erase_37 {T : Finset ℕ} {a : ℕ} (hm : 37 ∈ T)
    (bal : (2^a+1)*2^21*(∏ p ∈ T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p))
    (budget : ∑ p ∈ T,(p+1).factorization 3 = 5) :
    (2^a+1)*2^22*(∏ p ∈ T.erase 37,(p+1)) =
      2^(a+1)*(3^5*257*37)*(∏ p ∈ T.erase 37,p) ∧
    (∑ p ∈ T.erase 37,(p+1).factorization 3) = 5 := by
  rw [← mul_prod_erase T (fun p : ℕ => p+1) hm,
      ← mul_prod_erase T (fun p : ℕ => p) hm] at bal
  rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) hm] at budget
  constructor
  · nlinarith only [bal]
  · simpa only [show (37+1 : ℕ).factorization 3 = 0 by decide +kernel,zero_add] using budget

private theorem erase_pair {a p q : ℕ} {S : Finset ℕ} (hp : p ∈ S) (hq : q ∈ S.erase p)
    (bal : (2^a+1)*2^22*(∏ z ∈ S,(z+1)) = 2^(a+1)*(3^5*257*37)*(∏ z ∈ S,z))
    (budget : ∑ z ∈ S,(z+1).factorization 3 = 5) :
    let R := (S.erase p).erase q
    (2^a+1)*2^22*(p+1)*(q+1)*(∏ z ∈ R,(z+1)) =
      2^(a+1)*(3^5*257*37*p*q)*(∏ z ∈ R,z) ∧
    (∑ z ∈ R,(z+1).factorization 3) + (q+1).factorization 3 + (p+1).factorization 3 = 5 := by
  dsimp only
  rw [← mul_prod_erase S (fun p : ℕ => p+1) hp, ← mul_prod_erase S (fun p : ℕ => p) hp,
      ← mul_prod_erase (S.erase p) (fun p : ℕ => p+1) hq,
      ← mul_prod_erase (S.erase p) (fun p : ℕ => p) hq] at bal
  rw [← add_sum_erase S (fun p : ℕ => (p+1).factorization 3) hp,
      ← add_sum_erase (S.erase p) (fun p : ℕ => (p+1).factorization 3) hq] at budget
  exact ⟨by simpa only [mul_assoc] using bal,by omega⟩

private theorem pair_23_31 {F P N Q : ℕ}
    (h : F*2^22*(23+1)*(31+1)*P = N*(3^5*257*37*23*31)*Q) :
    F*2^30*P = N*(3^4*257*37*23*31)*Q := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
  calc
    _ = F*2^22*(23+1)*(31+1)*P := by ring
    _ = N*(3^5*257*37*23*31)*Q := h
    _ = _ := by ring

private theorem pair_23_47 {F P N Q : ℕ}
    (h : F*2^22*(23+1)*(47+1)*P = N*(3^5*257*37*23*47)*Q) :
    F*2^29*P = N*(3^3*257*37*23*47)*Q := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<9)
  calc
    _ = F*2^22*(23+1)*(47+1)*P := by ring
    _ = N*(3^5*257*37*23*47)*Q := h
    _ = _ := by ring

/-- The two smallest residual primes after removing 37 belong to five ordered pairs. -/
def H1 : Prop :=
  ∀ (a : ℕ) (T : Finset ℕ), 262 ≤ a →
    (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ p ∈ T,(p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p) →
    (∀ p ∈ T, ¬257 ∣ p+1) → (∑ p ∈ T,(p+1).factorization 3 = 5) → 37 ∈ T →
    let S := T.erase 37
    ∃ p q : ℕ, (p,q) ∈ ([(23,31),(23,47),(31,47),(31,53),(31,61)] : List (ℕ × ℕ)) ∧
      p ∈ S ∧ (∀ r ∈ S, p ≤ r) ∧ q ∈ S.erase p ∧ (∀ r ∈ S.erase p, q ≤ r)

/-- Bound the exponent for the residual balance with the initial pair 23,31 removed. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ R, 31 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^30*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^4*257*37*23*31)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R,(r+1).factorization 3 = 4) → a ≤ A

/-- Bound the exponent after removing 23,47. Their successors consume two threes. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (R : Finset ℕ), a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^29*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^3*257*37*23*47)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R,(r+1).factorization 3 = 3) → a ≤ A

/-- Bound the exponent when the first residual prime is 31 and the next is 47, 53 or 61. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ (a q : ℕ) (R : Finset ℕ), q ∈ ({47,53,61} : Finset ℕ) →
    a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ R, q < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^27*(q+1)*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^5*257*37*31*q)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    ((∑ r ∈ R,(r+1).factorization 3) + (q+1).factorization 3 = 5) → a ≤ A

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.H2 := by
  rintro pairs ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max (max A B) C, ?_⟩
  intro a T h8 ha sieve prime bal unused supplier budget hm
  obtain ⟨p,q,hpair,hp,_,hq,least⟩ := pairs a T ha prime bal (fun r hr => (unused r hr).2) budget hm
  let R := (((T.erase 37).erase p).erase q)
  have primeR (r : ℕ) (hr : r ∈ R) : q < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ) := by
    obtain ⟨nq,hrp⟩ := mem_erase.mp hr
    have h37 := mem_of_mem_erase hrp
    obtain ⟨n37,ht⟩ := mem_erase.mp h37
    obtain ⟨pr,n2,off⟩ := prime r ht
    refine ⟨lt_of_le_of_ne (least r hrp) nq.symm,pr,n2,?_⟩
    simp only [mem_insert,mem_singleton,not_or] at off ⊢
    tauto
  have unusedR (r : ℕ) (hr : r ∈ R) : ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1 := by
    have h37 := mem_of_mem_erase (mem_of_mem_erase hr)
    have ht := mem_of_mem_erase h37
    obtain ⟨h5,h257⟩ := unused r ht
    exact ⟨h5,fun h19 => (mem_erase.mp h37).1 (supplier.unique ⟨ht,h19⟩ ⟨hm,by decide⟩),h257⟩
  obtain ⟨es,bs⟩ := erase_37 hm bal budget
  obtain ⟨er,br⟩ := erase_pair hp hq es bs
  have classes : (p=23 ∧ q=31) ∨ (p=23 ∧ q=47) ∨ (p=31 ∧ (q=47 ∨ q=53 ∨ q=61)) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hpair
    tauto
  rcases classes with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,hq'⟩
  · have hb : (∑ r ∈ R,(r+1).factorization 3) = 4 := by
      change (∑ r ∈ R,(r+1).factorization 3) + (31+1 : ℕ).factorization 3 + (23+1 : ℕ).factorization 3 = 5 at br
      rw [show (31+1 : ℕ).factorization 3 = 0 by decide +kernel,
          show (23+1 : ℕ).factorization 3 = 1 by decide +kernel] at br
      omega
    exact (hA a R h8 ha sieve primeR (pair_23_31 er) unusedR hb).trans
      ((le_max_left A B).trans (le_max_left _ C))
  · have hb : (∑ r ∈ R,(r+1).factorization 3) = 3 := by
      change (∑ r ∈ R,(r+1).factorization 3) + (47+1 : ℕ).factorization 3 + (23+1 : ℕ).factorization 3 = 5 at br
      rw [show (47+1 : ℕ).factorization 3 = 1 by decide +kernel,
          show (23+1 : ℕ).factorization 3 = 1 by decide +kernel] at br
      omega
    exact (hB a R h8 ha sieve primeR (pair_23_47 er) unusedR hb).trans
      ((le_max_right A B).trans (le_max_left _ C))
  · have hqset : q ∈ ({47,53,61} : Finset ℕ) := by simpa only [mem_insert,mem_singleton] using hq'
    have hb : (∑ r ∈ R,(r+1).factorization 3) + (q+1).factorization 3 = 5 := by
      simpa only [show (31+1 : ℕ).factorization 3 = 0 by decide +kernel,add_zero] using br
    have e31 : (2^a+1)*2^27*(q+1)*(∏ r ∈ R,(r+1)) =
        2^(a+1)*(3^5*257*37*31*q)*(∏ r ∈ R,r) := by
      convert er using 1
      ring
    exact (hC a q R hqset h8 ha sieve primeR e31 unusedR hb).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1

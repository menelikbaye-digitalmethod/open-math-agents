import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1
-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R3.H2.R1.H4.R1.H4.R1
-- Credit: @RGerhardt-Pressmind

/-!
The remaining q = 47 balance has prime index and precisely three possible
initial supports through 127. Each support has a unique incoming edge to
127. Cancelling the three small primes and the Fermat factor 257 leaves
three independent balances with ternary budgets two, four and two.
The exponent-eleven prime forest census is due to @kaleidoKurt.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1
open Finset

/-- Classify the three smallest ordinary primes and the supplier of 127. -/
def H1 : Prop :=
  ∀ (a p : ℕ) (R : Finset ℕ), p.Prime → 53 ≤ p →
    (a = 8*p ∨
      (a = 8*p^2 ∧ 1024 ≤ p ∧ p%3 = 2 ∧ (8*p+1).Prime ∧
        2^(8*p+1)-1 ∈ R ∧ (2^(8*p+1)-1).Prime)) →
    (∀ r : ℕ, r.Prime → r ∣ 2^a+1 → r = 257 ∨ 32*p ∣ r-1) →
    a % 16 = 8 → 262 ≤ a →
    (∀ d, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    (∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^27*(47+1)*(∏ r ∈ R, (r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R, r) →
    (∀ r ∈ R, ¬5 ∣ r+1 ∧ ¬19 ∣ r+1 ∧ ¬257 ∣ r+1) →
    (∑ r ∈ R, (r+1).factorization 3) + (47+1 : ℕ).factorization 3 = 5 →
    a=8*p ∧ ∃i j : ℕ, (i,j)∈({(61,71),(61,73),(71,73)}:Finset (ℕ×ℕ)) ∧
      R.filter (·≤127)=({i,j,127}:Finset ℕ) ∧ ∃q∈R, 127<q ∧ 127∣q+1 ∧
      (∀r∈R,127<r → 127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈(if i=71 then {761,1523,7873,18541} else if j=71 then
        {761,1523,9397,15493} else {761,1523,15493,18287,18541}:Finset ℕ))

/-- Bound the prime index after cancelling 61, 71 and 127. -/
def H2 : Prop :=
  ∃ P : ℕ, ∀ (p : ℕ) (S : Finset ℕ),
    let K := (2^(8*p)+1)/257
    p.Prime → 53≤p → (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) →
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) →
    K*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8608629087*(∏r∈S,r) →
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑r∈S,(r+1).factorization 3)=2 →
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,9397,15493}:Finset ℕ))) → p≤P

/-- Bound the prime index after cancelling 61, 73 and 127. -/
def H3 : Prop :=
  ∃ P : ℕ, ∀ (p : ℕ) (S : Finset ℕ),
    let K := (2^(8*p)+1)/257
    p.Prime → 53≤p → (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) →
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) →
    K*2^40*(∏r∈S,(r+1))=2^(8*p+1)*2152976517*(∏r∈S,r) →
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑r∈S,(r+1).factorization 3)=4 →
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,15493,18287,18541}:Finset ℕ))) → p≤P

/-- Bound the prime index after cancelling 71, 73 and 127. -/
def H4 : Prop :=
  ∃ P : ℕ, ∀ (p : ℕ) (S : Finset ℕ),
    let K := (2^(8*p)+1)/257
    p.Prime → 53≤p → (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) →
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) →
    K*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8631514233*(∏r∈S,r) →
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑r∈S,(r+1).factorization 3)=2 →
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,7873,18541}:Finset ℕ))) → p≤P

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

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1.H4 := by
  rintro shape ⟨P2,bound2⟩ ⟨P3,bound3⟩ ⟨P4,bound4⟩
  refine ⟨8*max P2 (max P3 P4),?_⟩
  intro a p R pp floor phase ord h8 ha sieve prime bal free cost
  obtain ⟨au,i,j,stem,small,q,qr,qbig,edge,unique,cat⟩ :=
    shape a p R pp floor phase ord h8 ha sieve prime bal free cost
  subst a
  let T := ({i,j,127}:Finset ℕ)
  let S := R\T
  have sub : T⊆R := by dsimp only [T]; rw [←small]; exact filter_subset _ _
  have high (r : ℕ) (m : r∈S) : 127<r := below_removed small m
  have primes (r : ℕ) (m : r∈S) : 127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ) := by
    obtain ⟨_,rp,_,off⟩ := prime r (mem_sdiff.mp m).1
    exact ⟨high r m,rp,fun b => off ((by decide : ({257,331,661}:Finset ℕ)⊆{3,5,7,11,17,19,37,43,67,83,257,331,661}) b)⟩
  have clean (r : ℕ) (m : r∈S) := free r (mem_sdiff.mp m).1
  have qs : q∈S := mem_sdiff.mpr ⟨qr,fun m => by
    change q∈({i,j,127}:Finset ℕ) at m
    rw [←small] at m
    exact (Nat.not_le_of_gt qbig) (mem_filter.mp m).2⟩
  have only (r : ℕ) (m : r∈S) (div : 127∣r+1) : r=q :=
    unique r (mem_sdiff.mp m).1 (high r m) div
  have odd : Odd p := pp.odd_of_ne_two (by omega)
  have dv : 257∣2^(8*p)+1 := by
    rw [pow_mul,show (2:ℕ)^8=256 by decide]
    change (256+1:ℕ)∣256^p+1
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 256 1
  have orders (t : ℕ) (tp : t.Prime) (ht : t∣(2^(8*p)+1)/257) : t=257 ∨ 32*p∣t-1 :=
    ord t tp (ht.trans (Nat.div_dvd_of_dvd dv))
  have b0 : (2^(8*p)+1)*(2^27*48)*(∏r∈R,(r+1))=2^(8*p+1)*(3^5*257*37*31*47)*(∏r∈R,r) := by
    simpa only [show 47+1=48 by decide,Nat.mul_assoc] using bal
  have normalized {l g c : ℕ} (pos : 0<c) (num : (2^27*48)*(∏r∈T,(r+1))=c*2^l)
      (den : (3^5*257*37*31*47)*(∏r∈T,r)=c*(257*g)) :
      ((2^(8*p)+1)/257)*2^l*(∏r∈S,(r+1))=2^(8*p+1)*g*(∏r∈S,r) := by
    have h := pass_balance sub pos num den b0
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<257)
    calc
      _ = (((2^(8*p)+1)/257)*257)*2^l*(∏r∈S,(r+1)) := by ring
      _ = (2^(8*p)+1)*2^l*(∏r∈S,(r+1)) := by rw [Nat.div_mul_cancel dv]
      _ = 2^(8*p+1)*(257*g)*(∏r∈S,r) := h
      _ = _ := by ring
  have full : (∑r∈R,(r+1).factorization 3)=4 := by
    rw [show (47+1 : ℕ).factorization 3=1 by decide +kernel] at cost
    omega
  have remaining {u v : ℕ} (ht : (∑r∈T,(r+1).factorization 3)=u) (tot : v+u=4) :
      (∑r∈S,(r+1).factorization 3)=v := by
    have h := full
    rw [←sum_sdiff (f:=fun r : ℕ => (r+1).factorization 3) sub,ht] at h
    exact Nat.add_right_cancel (h.trans tot.symm)
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at stem
  rcases stem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have mass := normalized (l:=42) (g:=8608629087) (c:=837) (by decide) (by decide +kernel) (by decide +kernel)
    have spent := remaining (u:=2) (v:=2) (by decide +kernel) (by decide)
    have hp := bound2 p S pp floor orders primes mass clean spent
      ⟨q,qs,edge,only,cat⟩
    exact Nat.mul_le_mul_left 8 (hp.trans (le_max_left _ _))
  · have mass := normalized (l:=40) (g:=2152976517) (c:=3441) (by decide) (by decide +kernel) (by decide +kernel)
    have spent := remaining (u:=0) (v:=4) (by decide +kernel) (by decide)
    have hp := bound3 p S pp floor orders primes mass clean spent
      ⟨q,qs,edge,only,cat⟩
    exact Nat.mul_le_mul_left 8 (hp.trans ((le_max_left _ _).trans (le_max_right _ _)))
  · have mass := normalized (l:=42) (g:=8631514233) (c:=999) (by decide) (by decide +kernel) (by decide +kernel)
    have spent := remaining (u:=2) (v:=2) (by decide +kernel) (by decide)
    have hp := bound4 p S pp floor orders primes mass clean spent
      ⟨q,qs,edge,only,cat⟩
    exact Nat.mul_le_mul_left 8 (hp.trans ((le_max_right _ _).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1


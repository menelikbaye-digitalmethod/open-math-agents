import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2

/-! High-jump exits reduce to Mersenne vertices and two short prime transitions.
The Mersenne bound is shared with the earlier R2.H2.R3.H1 step. -/

/- An odd prime pays for only boundedly many vertices or terminal edges for a fixed repeated part. -/
namespace TerminalEventCharge
open Finset

private theorem simple {S : Finset ℕ} (pr : ∀q∈S,q.Prime) (r : ℕ) :
    (∏q∈S,q).factorization r≤1 := by
  rw [Nat.factorization_prod_apply (fun q h => (pr q h).ne_zero)]
  calc
    _ = ∑q∈S, (if q=r then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro q h
      rw [(pr q h).factorization]
      by_cases eq : q=r <;> simp [eq,Finsupp.single_apply]
    _ ≤ 1 := by by_cases h : r∈S <;> simp [h]

theorem shifts {c a u : ℕ} {S : Finset ℕ} (cp : 0<c) (up : 0<u)
    (pr : ∀q∈S,q.Prime) (r : ℕ) (rp : r.Prime) (r2 : r≠2)
    (eq : u*(∏q∈S,(1+q))=2*(2^a*c)*(∏q∈S,q)) :
    (S.filter (fun q => r∣1+q)).card≤c.factorization r+1 := by
  classical
  let T:=S.filter (fun q => r∣1+q)
  have d : r^T.card∣∏q∈S,(1+q) := by
    have pay : r^T.card∣∏q∈T,(1+q) := by
      rw [←Finset.prod_const]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun q h => (Finset.mem_filter.mp h).2
    exact pay.trans (Finset.prod_dvd_prod_of_subset T S _ (Finset.filter_subset _ _))
  have rhs : r^T.card∣2*(2^a*c)*(∏q∈S,q) := eq ▸ dvd_mul_of_dvd_right d u
  have prodnz : (∏q∈S,q)≠0 := (Finset.prod_pos fun q h => (pr q h).pos).ne'
  have full : 2*(2^a*c)*(∏q∈S,q)≠0 := by positivity
  have v:=(rp.pow_dvd_iff_le_factorization full).mp rhs
  have two : (2:ℕ).factorization r=0 := by simp [Nat.prime_two.factorization,Finsupp.single_apply,r2.symm]
  rw [Nat.factorization_mul (by positivity) prodnz,Finsupp.add_apply,
      Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply,
      Nat.factorization_mul (by positivity) cp.ne',Finsupp.add_apply,
      Nat.factorization_pow,Finsupp.smul_apply,two] at v
  simp at v
  have small:=simple pr r
  change T.card≤_
  omega

theorem unique {c a u : ℕ} {S : Finset ℕ} (cp : 0<c) (up : 0<u)
    (pr : ∀q∈S,q.Prime) (r : ℕ) (rp : r.Prime) (r2 : r≠2) (rc : ¬r∣c)
    (eq : u*(∏q∈S,(1+q))=2*(2^a*c)*(∏q∈S,q))
    {p q : ℕ} (pm : p∈S) (qm : q∈S) (pd : r∣1+p) (qd : r∣1+q) : p=q := by
  have one:=shifts cp up pr r rp r2 eq
  rw [Nat.factorization_eq_zero_of_not_dvd rc] at one
  exact Finset.card_le_one.mp one p (Finset.mem_filter.mpr ⟨pm,pd⟩) q (Finset.mem_filter.mpr ⟨qm,qd⟩)
end TerminalEventCharge

namespace TerminalEventBudget
open Finset ArithmeticFunction
private theorem oddProd {S : Finset ℕ} (f : ℕ → ℕ) :
    ordCompl[2] (∏ q∈S,f q) = ∏ q∈S,ordCompl[2] (f q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s h ih => simp only [Finset.prod_insert h,Nat.ordCompl_mul,ih]

private theorem countProd {S : Finset ℕ} {f : ℕ → ℕ} (nz : ∀x∈S,f x≠0) :
    cardFactors (∏q∈S,f q) = ∑q∈S,cardFactors (f q) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x s h ih =>
    have n := fun y hy => nz y (Finset.mem_insert_of_mem hy)
    rw [Finset.prod_insert h,Finset.sum_insert h,
      cardFactors_mul (nz x (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr n),ih n]

theorem composite {c a u : ℕ} {S : Finset ℕ} (cp : 0<c) (up : 0<u)
    (pr : ∀q∈S,q.Prime ∧ q≠2)
    (bal : u*(∏q∈S,(1+q))=2*(2^a*c)*(∏q∈S,q)) :
    (S.filter (fun q => ¬(ordCompl[2] (1+q)).Prime ∧ ordCompl[2] (1+q)≠1)).card ≤
      (S.filter (fun q => ordCompl[2] (1+q)=1)).card + cardFactors (ordCompl[2] c) := by
  classical
  let d := fun q : ℕ => ordCompl[2] (1+q)
  have dn : ∀q, d q ≠ 0 := fun q => (Nat.ordCompl_pos 2 (by omega : 1+q≠0)).ne'
  have members : ∀q∈S,ordCompl[2] q=q := by
    intro q qm
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    exact Or.inr fun hd => (pr q qm).2 (((pr q qm).1.dvd_iff_eq (by decide : 2≠1)).mp hd)
  have expand := congrArg (fun n : ℕ => ordCompl[2] n) bal
  change ordCompl[2] (u*_) = ordCompl[2] ((2*(2^a*c))*_) at expand
  rw [Nat.ordCompl_mul,Nat.ordCompl_mul,show 2*(2^a*c)=2^(a+1)*c by ring,
      Nat.ordCompl_self_pow_mul _ _ Nat.prime_two,oddProd,oddProd,
      Finset.prod_congr rfl members] at expand
  have h := congrArg cardFactors expand
  rw [cardFactors_mul (Nat.ordCompl_pos 2 up.ne').ne' (Finset.prod_ne_zero_iff.mpr fun q _ => dn q),
      cardFactors_mul (Nat.ordCompl_pos 2 cp.ne').ne' (Finset.prod_ne_zero_iff.mpr fun q m => (pr q m).1.ne_zero),
      countProd (fun q _ => dn q),countProd (fun q m => (pr q m).1.ne_zero)] at h
  have primes : (∑q∈S,cardFactors q)=S.card :=
    (Finset.sum_congr rfl (fun q m => cardFactors_apply_prime (pr q m).1)).trans (by simp)
  rw [primes] at h
  have pt (q : ℕ) : 1+(if ¬(d q).Prime ∧ d q≠1 then 1 else 0) ≤
      cardFactors (d q) + (if d q=1 then 1 else 0) := by
    by_cases one : d q=1
    · simp [one]
    have pos := cardFactors_pos_iff_one_lt.mpr (show 1<d q by have := dn q; omega)
    by_cases prime : (d q).Prime
    · simp [one,prime]
    · have ne : cardFactors (d q)≠1 := fun e => prime (cardFactors_eq_one_iff_prime.mp e)
      simp [one,prime]
      omega
  have total := Finset.sum_le_sum (s:=S) fun q _ => pt q
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one,
    Finset.sum_boole,Nat.cast_id] at total
  change cardFactors _ + (∑q∈S,cardFactors (d q)) = _ at h
  change (S.filter (fun q => ¬(d q).Prime ∧ d q≠1)).card ≤
    (S.filter (fun q => d q=1)).card + _
  omega

end TerminalEventBudget

namespace TerminalEventSupport
open Finset


theorem outside {c a u : ℕ} {S : Finset ℕ} (cp : 0<c) (up : 0<u)
    (pr : ∀q∈S,q.Prime) (od : Odd c)
    (balance : u*(∏q∈S,(1+q))=2*(2^a*c)*(∏q∈S,q)) :
    (S.filter (fun q => (ordCompl[2] (1+q)).Prime ∧ ordCompl[2] (1+q) ∉ S)).card ≤ (∑ r ∈ c.primeFactors, (c.factorization r + 1)) := by
  classical
  let A := fun r => S.filter (fun q => r∣1+q)
  have sub : S.filter (fun q => (ordCompl[2] (1+q)).Prime ∧ ordCompl[2] (1+q) ∉ S) ⊆
      c.primeFactors.biUnion A := by
    intro q h
    obtain ⟨qm,rp,notS⟩:=Finset.mem_filter.mp h
    let r:=ordCompl[2] (1+q)
    have r2 : r ≠ 2 := by
      intro he
      have bad : 2 ∣ ordCompl[2] (1+q) := by change 2∣r; rw [he]
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+q≠0) bad
    have rd : r ∣ 1+q := Nat.ordCompl_dvd _ _
    have all : r ∣ 2*(2^a*c)*(∏q∈S,q) :=
      balance ▸ dvd_mul_of_dvd_right (rd.trans (Finset.dvd_prod_of_mem _ qm)) u
    have rc : r∣c := by
      rcases rp.dvd_mul.mp all with hb | hs
      · rcases rp.dvd_mul.mp hb with ht | hc
        · exact (r2 ((Nat.prime_two.dvd_iff_eq rp.ne_one).mp ht).symm).elim
        · rcases rp.dvd_mul.mp hc with ht | h
          · have t := rp.dvd_of_dvd_pow ht
            exact (r2 ((Nat.prime_two.dvd_iff_eq rp.ne_one).mp t).symm).elim
          · exact h
      · obtain ⟨s,sm,rs⟩:= (rp.prime.dvd_finsetProd_iff _).mp hs
        exact (notS (((pr s sm).dvd_iff_eq rp.ne_one).mp rs ▸ sm)).elim
    exact Finset.mem_biUnion.mpr ⟨r,Nat.mem_primeFactors.mpr ⟨rp,rc,cp.ne'⟩,
      Finset.mem_filter.mpr ⟨qm,rd⟩⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro r h
  obtain ⟨rp,rc,_⟩ := Nat.mem_primeFactors.mp h
  have r2 : r≠2 := by
    intro e
    obtain ⟨k,hk⟩ := od
    subst r
    omega
  exact TerminalEventCharge.shifts cp up pr r rp r2 balance

end TerminalEventSupport

namespace TerminalLowEdge
open Finset

theorem imageBound {c a u : ℕ} {S T V : Finset ℕ} (cp : 0<c) (up : 0<u)
    (large : ∀q∈S,3≤q) (hp : ∀q∈S,q.Prime ∧ ¬q∣2^a*c)
    (bal : u*(∏q∈S,(1+q))=2*(2^a*c)*(∏q∈S,q))
    (ts : T⊆S) (vs : V⊆S) (maps : ∀q∈T,ordCompl[2] (1+q)∈V) : T.card≤V.card := by
  apply Finset.card_le_card_of_injOn (fun q : ℕ => ordCompl[2] (1+q)) maps
  intro x hx y hy eq
  change ordCompl[2] (1+x)=ordCompl[2] (1+y) at eq
  have sm := vs (maps x hx)
  exact TerminalEventCharge.unique cp up (fun q m => (hp q m).1) (ordCompl[2] (1+x)) (hp _ sm).1
    (by have := large _ sm; omega) (fun h => (hp _ sm).2 (dvd_mul_of_dvd_right h _))
    bal (ts hx) (ts hy) (Nat.ordCompl_dvd _ _) (by rw [eq]; exact Nat.ordCompl_dvd _ _)

theorem badBound {c a u : ℕ} {S : Finset ℕ} (cp : 0<c) (up : 0<u)
    (hp : ∀q∈S,q.Prime)
    (bal : u*(∏q∈S,(1+q))=2*(2^a*c)*(∏q∈S,q)) : ((S.filter (fun q => q%3≠1))).card≤c.factorization 3+2 := by
  have sub : (S.filter (fun q => q%3≠1)) ⊆ (S.filter (fun q => 3∣1+q)) ∪ {3} := by
    intro q h
    obtain ⟨qm,hm⟩ := Finset.mem_filter.mp h
    by_cases zero : 3∣q
    · apply Finset.mem_union_right
      simpa using ((hp q qm).dvd_iff_eq (by decide : 3≠1)).mp zero
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨qm,by omega⟩
  have b := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have pay := TerminalEventCharge.shifts cp up hp 3 (by decide) (by decide) bal
  simp only [Finset.card_singleton] at b
  omega

theorem shape {S : Finset ℕ} {r : ℕ} (rm : r∈S) (sm : ordCompl[2] (1+r)∈S) (exitEdge : r∉(S.filter (fun q => ordCompl[2] (1+q)∈S ∧ 32∣1+q)))
    (r3 : r%3=1) (s3 : ordCompl[2] (1+r)%3=1) : 1+r=2*ordCompl[2] (1+r) ∨ 1+r=8*ordCompl[2] (1+r) := by
  let j := (1+r).factorization 2
  have exp : 2^j*ordCompl[2] (1+r)=1+r := Nat.ordProj_mul_ordCompl_eq_self _ _
  have small : j<5 := by
    by_contra! h
    apply exitEdge
    exact Finset.mem_filter.mpr ⟨rm,sm,exp ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 h) _⟩
  interval_cases j <;> norm_num at exp <;> omega

end TerminalLowEdge

namespace TerminalExitBound
open Finset TerminalLowEdge ArithmeticFunction

theorem count {c a u : ℕ} {S : Finset ℕ} (cp : 0<c) (od : Odd c) (up : 0<u)
    (large : ∀q∈S,3≤q) (hp : ∀q∈S,q.Prime ∧ ¬q∣2^a*c)
    (bal : u*(∏q∈S,(1+q))=2*(2^a*c)*(∏q∈S,q)) :
    (((S.filter (fun q => ordCompl[2] (1+q)∈S ∧ 32∣1+q))).filter (fun q => ordCompl[2] (1+q)∉(S.filter (fun q => ordCompl[2] (1+q)∈S ∧ 32∣1+q)))).card ≤
      2*((S.filter (fun q => ordCompl[2] (1+q)=1))).card+((S.filter (fun r => (∃ q ∈ (S.filter (fun q => ordCompl[2] (1+q)∈S ∧ 32∣1+q)), ordCompl[2] (1+q)=r) ∧ ordCompl[2] (1+r)∈S ∧ r%3=1 ∧ ordCompl[2] (1+r)%3=1 ∧ (1+r=2*ordCompl[2] (1+r) ∨ 1+r=8*ordCompl[2] (1+r))))).card+cardFactors (ordCompl[2] c)+
        (∑ r ∈ c.primeFactors, (c.factorization r + 1))+2*(c.factorization 3+2) := by
  classical
  let T := ((S.filter (fun q => ordCompl[2] (1+q)∈S ∧ 32∣1+q))).filter (fun q => ordCompl[2] (1+q)∉(S.filter (fun q => ordCompl[2] (1+q)∈S ∧ 32∣1+q)))
  let V := T.image (fun q : ℕ => ordCompl[2] (1+q))
  let C := S.filter (fun q => ¬(ordCompl[2] (1+q)).Prime ∧ ordCompl[2] (1+q)≠1)
  let O := S.filter (fun q => (ordCompl[2] (1+q)).Prime ∧ ordCompl[2] (1+q)∉S)
  let D := S.filter (fun q => ordCompl[2] (1+q)∈(S.filter (fun q => q%3≠1)))
  have ts : T⊆S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have vs : V⊆S := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
  have inject := imageBound cp up large hp bal ts vs (fun q h => Finset.mem_image_of_mem (fun q : ℕ => ordCompl[2] (1+q)) h)
  have cover : V ⊆ ((((((S.filter (fun q => ordCompl[2] (1+q)=1)) ∪ C) ∪ O) ∪ (S.filter (fun q => q%3≠1))) ∪ D) ∪ (S.filter (fun r => (∃ q ∈ (S.filter (fun q => ordCompl[2] (1+q)∈S ∧ 32∣1+q)), ordCompl[2] (1+q)=r) ∧ ordCompl[2] (1+r)∈S ∧ r%3=1 ∧ ordCompl[2] (1+r)%3=1 ∧ (1+r=2*ordCompl[2] (1+r) ∨ 1+r=8*ordCompl[2] (1+r))))) := by
    intro r h
    have rm:=vs h
    obtain ⟨q,qm,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨qh,exitEdge⟩:=Finset.mem_filter.mp qm
    simp only [Finset.mem_union]
    by_cases one : ordCompl[2] (1+(ordCompl[2] (1+q)))=1
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨rm,one⟩)))))
    by_cases prime : (ordCompl[2] (1+(ordCompl[2] (1+q)))).Prime
    swap
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨rm,prime,one⟩)))))
    by_cases sm : ordCompl[2] (1+(ordCompl[2] (1+q)))∈S
    swap
    · exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨rm,prime,sm⟩))))
    by_cases r3 : ordCompl[2] (1+q)%3=1
    swap
    · exact Or.inl (Or.inl (Or.inr (Finset.mem_filter.mpr ⟨rm,r3⟩)))
    by_cases s3 : ordCompl[2] (1+(ordCompl[2] (1+q)))%3=1
    swap
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨rm,Finset.mem_filter.mpr ⟨sm,s3⟩⟩))
    exact Or.inr (Finset.mem_filter.mpr ⟨rm,⟨q,qh,rfl⟩,sm,r3,s3,shape rm sm exitEdge r3 s3⟩)
  have cBound : C.card≤((S.filter (fun q => ordCompl[2] (1+q)=1))).card+cardFactors (ordCompl[2] c) :=
    TerminalEventBudget.composite cp up (fun q h => ⟨(hp q h).1,by have := large q h; omega⟩) bal
  have oBound : O.card≤(∑ r ∈ c.primeFactors, (c.factorization r + 1)) :=
    TerminalEventSupport.outside cp up (fun q h => (hp q h).1) od bal
  have badCap := badBound cp up (fun q h => (hp q h).1) bal
  have dBound : D.card≤((S.filter (fun q => q%3≠1))).card :=
    imageBound cp up large hp bal (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun q h => (Finset.mem_filter.mp h).2)
  have total := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have h4 := Finset.card_union_le ((((S.filter (fun q => ordCompl[2] (1+q)=1)) ∪ C) ∪ O) ∪ (S.filter (fun q => q%3≠1))) D
  have h3 := Finset.card_union_le (((S.filter (fun q => ordCompl[2] (1+q)=1)) ∪ C) ∪ O) ((S.filter (fun q => q%3≠1)))
  have h2 := Finset.card_union_le ((S.filter (fun q => ordCompl[2] (1+q)=1)) ∪ C) O
  have h1 := Finset.card_union_le ((S.filter (fun q => ordCompl[2] (1+q)=1))) C
  change T.card ≤ _
  omega

end TerminalExitBound

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R1

/-- Shared uniform bound for the simple Mersenne vertices. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun q => ordCompl[2] (1+q)=1)).card ≤ K

/-- Uniform bound for consecutive prime steps of multiplier two or eight after a high incoming jump. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      let d := fun q : ℕ => ordCompl[2] (1+q)
      let E := S.filter (fun q => d q ∈ S ∧ 32 ∣ 1+q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun r => (∃ q ∈ E, d q = r) ∧ d r ∈ S ∧
        r%3=1 ∧ d r%3=1 ∧ (1+r=2*d r ∨ 1+r=8*d r))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2.H2 := by
  classical
  intro first second c odd powerful
  obtain ⟨M,hm⟩ := first c odd powerful
  obtain ⟨L,hl⟩ := second c odd powerful
  refine ⟨2*M+L+ArithmeticFunction.cardFactors (ordCompl[2] c)+
    (∑ r ∈ c.primeFactors,(c.factorization r+1))+2*(c.factorization 3+2),?_⟩
  intro a S b u d E ha hs bounds primes balance
  have up : 0<u := Finset.prod_pos fun p _ => by omega
  have all := TerminalExitBound.count odd.pos odd up
    (fun q qm => (Finset.mem_Icc.mp (bounds qm)).1) primes balance
  have sub : E.filter (fun q => d q ∉ E ∧ 95≤q ∧ q%3≠0 ∧ q%5≠0 ∧
      (d q%3=1 → Odd ((1+q).factorization 2) ∧ q%3=1)) ⊆
      E.filter (fun q => d q ∉ E) :=
    fun q h => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩
  have exactBound := (Finset.card_le_card sub).trans all
  have m := hm a S ha hs bounds primes balance
  have l := hl a S ha hs bounds primes balance
  dsimp only at l
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R2_H2_R1

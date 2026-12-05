import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1

-- Credit: @witeg4. Uses @Mapika's half-successor excision in PR 45012
-- and @ubuwaits's prime-demand budget. Each surviving grandchild is
-- 1 modulo 3 and avoids -1 modulo 5. Unary grandchildren are 1 modulo 15.
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

theorem mono_eligible {c M L a : ℕ} {S : Finset ℕ} {q : ℕ} (hl : L≤M)
    (h : (let h := (1+q)/2;
      q ∣ 2^(2^a.factorization 2)+1 ∧ 1+q=2*h ∧ Squarefree h ∧
      (∀ p∈h.primeFactors, max c M < p ∧ p∈S ∧ ¬p∣2^a+1 ∧
        ∀ r∈S, r≠q → ¬p∣ordCompl[2] (1+r)) ∧ h.Prime)) : (let h := (1+q)/2;
      q ∣ 2^(2^a.factorization 2)+1 ∧ 1+q=2*h ∧ Squarefree h ∧
      (∀ p∈h.primeFactors, max c L < p ∧ p∈S ∧ ¬p∣2^a+1 ∧
        ∀ r∈S, r≠q → ¬p∣ordCompl[2] (1+r)) ∧ h.Prime) := by
  obtain ⟨f,eq,sf,all,pr⟩ := h
  refine ⟨f,eq,sf,?_,pr⟩
  intro p hp
  obtain ⟨big,rest⟩ := all p hp
  exact ⟨(max_le_max_left c hl).trans_lt big,rest⟩

theorem mono_clean {c M L a z : ℕ} {S : Finset ℕ} (hl : L≤M)
    (h : (Squarefree z ∧ 1<z ∧ ∀ r∈z.primeFactors,
       max c M < r ∧ r∈S ∧ ¬r∣2^a+1 ∧ r%3=1 ∧ ¬5∣1+r)) : (Squarefree z ∧ 1<z ∧ ∀ r∈z.primeFactors,
       max c L < r ∧ r∈S ∧ ¬r∣2^a+1 ∧ r%3=1 ∧ ¬5∣1+r) := by
  obtain ⟨sf,pos,all⟩ := h
  refine ⟨sf,pos,?_⟩
  intro r hr
  obtain ⟨big,rest⟩ := all r hr
  exact ⟨(max_le_max_left c hl).trans_lt big,rest⟩

/-- A large root has q=8j+1, and its prime half also has an odd half-successor. -/
theorem twice_half {q a : ℕ} (prime : q.Prime) (odd : q≠2)
    (index : 1≤a.factorization 2) (fermat : q∣2^(2^a.factorization 2)+1)
    (large : 5<((1+q)/2)) : 1+((1+q)/2)=2*(ordCompl[2] (1+((1+q)/2))) ∧ 1<(ordCompl[2] (1+((1+q)/2))) := by
  let half (q : ℕ) := (1+q)/2
  let shift (q : ℕ) := ordCompl[2] (1+q)
  change 5<half q at large
  change 1+half q=2*shift (half q) ∧ 1<shift (half q)
  have two : 2≤a.factorization 2 := by
    by_contra! low
    have eq : a.factorization 2=1 := by omega
    rw [eq] at fermat
    norm_num at fermat
    have := Nat.le_of_dvd (by decide : 0<5) fermat
    unfold half at large
    omega
  obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt prime odd fermat
  obtain ⟨t,ht⟩ : ∃ t,a.factorization 2=t+2 := ⟨a.factorization 2-2,by omega⟩
  rw [ht] at hj
  have form : q=8*(j*2^t)+1 := by rw [hj]; simp only [pow_succ]; ring
  have split : 1+half q=2^1*(2*(j*2^t)+1) := by unfold half; omega
  have simplify : shift (half q)=2*(j*2^t)+1 := by
    unfold shift
    rw [split,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
    apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    exact Or.inr (by omega)
  rw [simplify]
  constructor <;> omega

theorem unary_residue {q p z : ℕ} (qp : q.Prime) (pp : p.Prime) (zp : z.Prime)
    (large : 5<z) (parent : 1+q=2*p) (child : 1+p=2*z)
    (three : z%3=1) (five : ¬5∣1+z) : z%15=1 := by
  have no (n : ℕ) (pr : n.Prime) (big : 5<n) : ¬5∣n := by
    intro h
    rcases (Nat.dvd_prime pr).mp h with h|h <;> omega
  have nq:=no q qp (by omega)
  have np:=no p pp (by omega)
  have nz:=no z zp large
  have decomp := Nat.mod_add_div z 15
  have rbound := Nat.mod_lt z (by decide : 0<15)
  have remainder : (z%15)%3=1 := by
    rw [Nat.mod_mod_of_dvd z (by decide : 3∣15)]
    exact three
  have cases : z%15=1 ∨ z%15=4 ∨ z%15=7 ∨ z%15=10 ∨ z%15=13 := by omega
  rcases cases with h|h|h|h|h
  · exact h
  · exact (five ⟨3*(z/15)+1,by omega⟩).elim
  · exact (nq ⟨12*(z/15)+5,by omega⟩).elim
  · exact (nz ⟨3*(z/15)+2,by omega⟩).elim
  · exact (np ⟨6*(z/15)+5,by omega⟩).elim

theorem two_step {S : Finset ℕ} {d : ℕ → ℕ} {c l : ℕ}
    (primeS : ∀ r∈S,r.Prime) (primeL : l.Prime)
    (demand : ∀ r, r.Prime → (S.filter (fun p => r∣d p)).card ≤
      c.factorization r + (if r∈S then 1 else 0)) :
    (S.filter (fun p => ∃ r∈S, ¬r∣c ∧ l∣d r ∧ r∣d p)).card ≤ c.factorization l+1 := by
  classical
  let X := S.filter (fun r => ¬r∣c ∧ l∣d r)
  have sub : S.filter (fun p => ∃ r∈S, ¬r∣c ∧ l∣d r ∧ r∣d p) ⊆
      X.biUnion (fun r => S.filter (fun p => r∣d p)) := by
    intro p hp
    obtain ⟨ps,r,rs,off,hit,edge⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨rs,off,hit⟩,mem_filter.mpr ⟨ps,edge⟩⟩
  have count (r : ℕ) (hr : r∈X) : (S.filter (fun p => r∣d p)).card≤1 := by
    obtain ⟨rs,off,_⟩ := mem_filter.mp hr
    simpa [Nat.factorization_eq_zero_of_not_dvd off,rs] using demand r (primeS r rs)
  have subX : X ⊆ S.filter (fun r => l∣d r) := by
    intro r hr
    obtain ⟨rs,_,hit⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨rs,hit⟩
  calc _ ≤ _ := card_le_card sub
       _ ≤ _ := card_biUnion_le
       _ ≤ ∑ _r∈X,1 := sum_le_sum count
       _ = X.card := by simp
       _ ≤ _ := card_le_card subX
       _ ≤ _ := demand l primeL
       _ ≤ _ := by split <;> omega

theorem lift_half {S B : Finset ℕ} {P : ℕ → Prop} [DecidablePred P]
    (half : ∀ q∈S,P q → q+1=2*((q+1)/2)) :
    (S.filter (fun q => P q ∧ (q+1)/2∈B)).card≤B.card := by
  apply card_le_card_of_injOn (fun q => (q+1)/2)
  · intro q h
    exact (mem_filter.mp h).2.2
  · intro q h r g eq
    obtain ⟨qs,hq,_⟩ := mem_filter.mp h
    obtain ⟨rs,hr,_⟩ := mem_filter.mp g
    have qeven:=half q qs hq
    have reven:=half r rs hr
    change (q+1)/2=(r+1)/2 at eq
    omega

theorem all_one_mod_three {D : ℕ} (large : ∀ r∈D.primeFactors,3<r)
    (avoid : ∀ r∈D.primeFactors,¬3∣1+r) : ∀ r∈D.primeFactors,r%3=1 := by
  intro r hr
  have pr:=Nat.prime_of_mem_primeFactors hr
  have pos:=large r hr
  have no : ¬3∣r := fun h => by
    rcases (Nat.dvd_prime pr).mp h with bad|bad <;> omega
  have := avoid r hr
  omega


/-- Bound a prime grandchild on a length-three Cunningham chain. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        let h := (1+q)/2
        let z := ordCompl[2] (1+h)
        (q ∣ 2^(2^a.factorization 2)+1 ∧ 1+q=2*h ∧ Squarefree h ∧
          (∀ p∈h.primeFactors, max c M < p ∧ p∈S ∧ ¬p∣2^a+1 ∧
            ∀ r∈S, r≠q → ¬p∣ordCompl[2] (1+r)) ∧ h.Prime) ∧
        (Squarefree z ∧ 1<z ∧ ∀ r∈z.primeFactors,
          max c M < r ∧ r∈S ∧ ¬r∣2^a+1 ∧ r%3=1 ∧ ¬5∣1+r) ∧
        z.Prime ∧ z%15=1)).card ≤ K

/-- Bound a squarefree branching grandchild with sifted prime factors. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ M K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 ≤ a.factorization 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q =>
        let h := (1+q)/2
        let z := ordCompl[2] (1+h)
        (q ∣ 2^(2^a.factorization 2)+1 ∧ 1+q=2*h ∧ Squarefree h ∧
          (∀ p∈h.primeFactors, max c M < p ∧ p∈S ∧ ¬p∣2^a+1 ∧
            ∀ r∈S, r≠q → ¬p∣ordCompl[2] (1+r)) ∧ h.Prime) ∧
        (Squarefree z ∧ 1<z ∧ ∀ r∈z.primeFactors,
          max c M < r ∧ r∈S ∧ ¬r∣2^a+1 ∧ r%3=1 ∧ ¬5∣1+r) ∧
        2≤z.primeFactors.card)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  let half (q : ℕ) := (1+q)/2
  let shift (q : ℕ) := ordCompl[2] (1+q)

  let Eligible (c M a : ℕ) (S : Finset ℕ) (q : ℕ) : Prop :=
    let h := half q
    q ∣ 2^(2^a.factorization 2)+1 ∧ 1+q=2*h ∧ Squarefree h ∧
    (∀ p∈h.primeFactors, max c M < p ∧ p∈S ∧ ¬p∣2^a+1 ∧
      ∀ r∈S, r≠q → ¬p∣shift r) ∧ h.Prime

  let Clean (c M a : ℕ) (S : Finset ℕ) (z : ℕ) : Prop :=
    Squarefree z ∧ 1<z ∧ ∀ r∈z.primeFactors,
      max c M < r ∧ r∈S ∧ ¬r∣2^a+1 ∧ r%3=1 ∧ ¬5∣1+r
  intro unary branchingCase c hc hpower
  obtain ⟨L,U,hu⟩ := unary c hc hpower
  obtain ⟨T,V,hv⟩ := branchingCase c hc hpower
  let M := max 5 (max L T)
  let P := (range (max c M+1)).filter Nat.Prime
  let budget := ∑ l∈P,(c.factorization l+1)
  refine ⟨M,budget+(c.factorization 3+1)+(c.factorization 5+1)+(U+V),?_⟩
  intro a S
  dsimp only
  intro ha ht hcard hbox hp hbal
  specialize hu a S ha ht hcard hbox hp hbal
  specialize hv a S ha ht hcard hbox hp hbal
  have ml : L≤M := (le_max_left L T).trans (le_max_right ..)
  have mt : T≤M := (le_max_right L T).trans (le_max_right ..)
  have m5 : 5≤M := le_max_left ..
  have primeS (q) (hq : q∈S) := (hp q hq).1
  have oddS (q) (hq : q∈S) : q≠2 := by
    rintro rfl
    exact (hp _ hq).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c)
  have balance := odd_balance_eq (by omega : 0<a) hc (fun q h => ⟨primeS q h,oddS q h⟩) hbal
  let core := ordCompl[2] (∏ p∈c.primeFactors,(1+p^c.factorization p))
  change (2^a+1)*core*(∏ q∈S,shift q) = c*∏ q∈S,q at balance
  have hbalD : (∏ q∈S,shift q) ∣ c*∏ q∈S,q := balance ▸ dvd_mul_left _ _
  have dpos (q : ℕ) : shift q≠0 := (Nat.ordCompl_pos 2 (by omega : 1+q≠0)).ne'
  have demand := fun (r : ℕ) (pr : r.Prime) =>
    demand_budget hc.pos.ne' primeS (fun q _ => dpos q) hbalD pr
  let Small := P.biUnion (fun l => S.filter (fun p => l∣shift p))
  let Mark (l : ℕ) := S.filter (fun p => ∃ r∈S, ¬r∣c ∧ l∣shift r ∧ r∣shift p)
  let Bad := (Small ∪ Mark 3) ∪ Mark 5
  have small : Small.card≤budget := discard_small hc.pos.ne' primeS (fun q _ => dpos q)
    hbalD (fun p ph => (mem_filter.mp ph).2)
  have mark (l : ℕ) (pr : l.Prime) : (Mark l).card≤c.factorization l+1 :=
    two_step primeS pr demand
  have badcost : Bad.card≤budget+(c.factorization 3+1)+(c.factorization 5+1) := by
    exact (card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add small (mark 3 Nat.prime_three))) (mark 5 (by decide)))
  let Roots := S.filter (Eligible c M a S)
  let Lost := S.filter (fun q => Eligible c M a S q ∧ (q+1)/2∈Bad)
  have lost : Lost.card≤Bad.card := lift_half (fun q _ h => by
    simpa [half,Nat.add_comm] using h.2.1)
  let One := S.filter (fun q => Eligible c L a S q ∧ Clean c L a S (shift (half q)) ∧
    (shift (half q)).Prime ∧ shift (half q)%15=1)
  let Many := S.filter (fun q => Eligible c T a S q ∧ Clean c T a S (shift (half q)) ∧
    2≤(shift (half q)).primeFactors.card)
  have cover : Roots ⊆ Lost ∪ (One ∪ Many) := by
    intro q hq
    obtain ⟨qs,eligible⟩ := mem_filter.mp hq
    by_cases bad : half q∈Bad
    · exact mem_union_left _ (mem_filter.mpr ⟨qs,eligible,by simpa [half,Nat.add_comm] using bad⟩)
    apply mem_union_right
    obtain ⟨fermat,even,_,support,pr⟩ := eligible
    have data := support _ (Nat.mem_primeFactors.mpr ⟨pr,dvd_rfl,pr.ne_zero⟩)
    obtain ⟨big,hs,_,_⟩ := data
    have halfbig := lt_of_le_of_lt (m5.trans (le_max_right c M)) big
    obtain ⟨eq,zpos⟩ := twice_half (primeS q qs) (oddS q qs) ht fermat halfbig
    have avoidSmall : half q∉Small := fun h => bad (mem_union_left _ (mem_union_left _ h))
    have cleanSize (r) (rh : r∈(shift (half q)).primeFactors) : max c M<r := by
      by_contra! low
      exact avoidSmall (mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨mem_range.mpr (by omega),
        Nat.prime_of_mem_primeFactors rh⟩,mem_filter.mpr ⟨hs,Nat.dvd_of_mem_primeFactors rh⟩⟩)
    have hdiv : (2^a+1)*shift (half q) ∣ c*∏ p∈S,p := by
      rw [←balance,mul_assoc]
      exact Nat.mul_dvd_mul_left _ ((dvd_prod_of_mem shift hs).trans (dvd_mul_left _ _))
    obtain ⟨square,all⟩ := clean_support hc.pos.ne' (by positivity) (dpos _) primeS hdiv cleanSize
    have avoidMark (l r : ℕ) (rh : r∈(shift (half q)).primeFactors) (marked : l∣shift r) :
        half q∈Mark l := by
      obtain ⟨large,rs,_⟩ := all r rh
      have off : ¬r∣c := fun dv => (not_le_of_gt ((le_max_left c M).trans_lt large)) (Nat.le_of_dvd hc.pos dv)
      exact mem_filter.mpr ⟨hs,r,rs,off,marked,Nat.dvd_of_mem_primeFactors rh⟩
    have mod3 := all_one_mod_three (D:=shift (half q))
      (fun r rh => lt_of_le_of_lt (show 3 ≤ max c M from (show 3 ≤ M by omega).trans (le_max_right c M)) (cleanSize r rh))
      (fun r rh dv => bad (mem_union_left _ (mem_union_right _ (avoidMark 3 r rh
        (Nat.dvd_ordCompl_of_dvd_not_dvd dv (by decide : ¬2∣3))))))
    have clean : Clean c M a S (shift (half q)) := by
      refine ⟨square,zpos,?_⟩
      intro r rh
      obtain ⟨large,rs,nseed⟩ := all r rh
      refine ⟨large,rs,nseed,mod3 r rh,?_⟩
      intro dv
      exact bad (mem_union_right _ (avoidMark 5 r rh
        (Nat.dvd_ordCompl_of_dvd_not_dvd dv (by decide : ¬2∣5))))
    by_cases zp : (shift (half q)).Prime
    · have zr := clean.2.2 _ (Nat.mem_primeFactors.mpr ⟨zp,dvd_rfl,zp.ne_zero⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨qs,mono_eligible ml (mem_filter.mp hq).2,
        mono_clean ml clean,zp, unary_residue (primeS q qs) pr zp
          (lt_of_le_of_lt (m5.trans (le_max_right c M)) zr.1) even eq zr.2.2.2.1 zr.2.2.2.2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨qs,mono_eligible mt (mem_filter.mp hq).2,
        mono_clean mt clean,branching square zpos zp⟩)
  have oneBound : One.card≤U := by
    refine (card_le_card ?_).trans hu
    intro q h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have manyBound : Many.card≤V := by
    refine (card_le_card ?_).trans hv
    intro q h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have total : Roots.card≤budget+(c.factorization 3+1)+(c.factorization 5+1)+(U+V) :=
    (card_le_card cover).trans ((card_union_le ..).trans
      (Nat.add_le_add (lost.trans badcost) ((card_union_le ..).trans (Nat.add_le_add oneBound manyBound))))
  refine (card_le_card ?_).trans total
  intro q h
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2⟩
end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1

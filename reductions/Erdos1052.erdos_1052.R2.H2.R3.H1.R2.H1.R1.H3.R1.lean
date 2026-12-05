import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! The shifts of the simple primes in a unitary-perfect balance form an
increasing divisibility graph. Valuation at 3 and at the fixed core bounds
the number of exceptional vertices. A simple prime supplies at most one
larger vertex, so these exceptions have a uniformly bounded set of ancestors
at any fixed depth. The remaining Mersenne parents split by their odd part.
The multiplicative identity is due to M. V. Subbarao and L. J. Warren.
-/

-- uses note #245660
-- uses note #289685

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1

open Finset
open scoped Classical

/-- Odd prime valuation of the full right side, with the simple-prime
contribution separated from the fixed core. -/
theorem odd_ledger {a c u : ℕ} {S : Finset ℕ} (hc : c≠0) (hu : u≠0)
    (hp : ∀ p∈S, p.Prime)
    (bal : u*(∏ p∈S, (1+p))=(2*(2^a*c))*(∏ p∈S, p))
    {r : ℕ} (prime : r.Prime) (r2 : r≠2) :
    u.factorization r + ∑ p∈S,(1+p).factorization r =
        c.factorization r + (if r∈S then 1 else 0) := by
  classical
  let P := ∏ p∈S,p
  have P0 : P≠0 := prod_ne_zero_iff.mpr (fun q hq => (hp q hq).ne_zero)
  have pval : P.factorization r = if r∈S then 1 else 0 := by
    rw [show P=∏ p∈S,p from rfl, Nat.factorization_prod_apply (fun q hq => (hp q hq).ne_zero)]
    calc ∑ q∈S,q.factorization r = ∑ q∈S, (if q=r then 1 else 0) := by
           apply sum_congr rfl
           intro q hq
           rw [(hp q hq).factorization, Finsupp.single_apply]
         _ = _ := by simp
  have binary : ¬r∣2^(a+1) := fun h => r2
    ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow h))
  have pow0 : 2^(a+1)≠0 := by positivity
  have shifts : (∏ p∈S,(1+p))≠0 := prod_ne_zero_iff.mpr (fun q _ => by omega)
  rw [show 2*(2^a*c)=2^(a+1)*c by rw [pow_succ]; ring] at bal
  change u*(∏ p∈S,(1+p))=(2^(a+1)*c)*P at bal
  have e := congrArg (fun n : ℕ => n.factorization r) bal
  change (u*(∏ p∈S,(1+p))).factorization r = ((2^(a+1)*c)*P).factorization r at e
  rw [Nat.factorization_mul hu shifts, Finsupp.add_apply,
    Nat.factorization_prod_apply (fun q _ => by omega),
    Nat.factorization_mul (mul_ne_zero pow0 hc) P0, Finsupp.add_apply,
    Nat.factorization_mul pow0 hc, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd binary, zero_add, pval] at e
  exact e

/-- A positive valuation pays for each vertex whose shift is divisible by r. -/
theorem shift_frequency {S : Finset ℕ} {r : ℕ} (pr : r.Prime) :
    (S.filter (fun p => r∣1+p)).card ≤ ∑ p∈S,(1+p).factorization r := by
  rw [card_filter]
  apply sum_le_sum
  intro p _
  split_ifs with h
  · exact (pr.dvd_iff_one_le_factorization (by omega)).mp h
  · omega

/-- The exceptional vertices are the residue classes other than one, or
shifts containing an odd prime outside the residue-one simple support. -/
theorem exceptional_count {a c u : ℕ} {S : Finset ℕ} (hc : c≠0) (hu : u≠0)
    (hp : ∀ p∈S, p.Prime ∧ ¬p∣2^a*c)
    (bal : u*(∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) :
    let E := S.filter (fun p => p%3≠1 ∨
      ∃ r∈(1+p).primeFactors, r≠2 ∧ (r∉S ∨ r%3≠1))
    E.card ≤ (∑ r∈c.primeFactors,c.factorization r)+2*(c.factorization 3+1)+2 := by
  classical
  intro E
  let F := fun r : ℕ => S.filter (fun p => r∣1+p)
  let D := S.filter (fun p => p%3≠1)
  have ledger := fun {r : ℕ} (pr : r.Prime) (r2 : r≠2) =>
    odd_ledger hc hu (fun q hq => (hp q hq).1) bal pr r2
  have out {r : ℕ} (hr : r∈S) : ¬r∣c :=
    fun h => (hp r hr).2 (h.trans (dvd_mul_left c (2^a)))
  have freq {r : ℕ} (pr : r.Prime) (r2 : r≠2) :
      (F r).card ≤ c.factorization r+(if r∈S then 1 else 0) := by
    have h := @shift_frequency S r pr
    have e := ledger pr r2
    dsimp only [F]
    omega
  have one {r : ℕ} (hr : r∈S) (r2 : r≠2) : (F r).card ≤ 1 := by
    simpa only [Nat.factorization_eq_zero_of_not_dvd (out hr), if_pos hr, zero_add]
      using freq (hp r hr).1 r2
  have dsub : D ⊆ insert 3 (F 3) := by
    intro q hq
    obtain ⟨qs,res⟩ := mem_filter.mp hq
    by_cases eq : q=3
    · simp [eq]
    · apply mem_insert_of_mem
      apply mem_filter.mpr ⟨qs,?_⟩
      have non : ¬3∣q := fun h => eq ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp q qs).1).mp h).symm
      have nz : q%3≠0 := fun h => non (Nat.dvd_of_mod_eq_zero h)
      exact Nat.dvd_of_mod_eq_zero (by omega)
  have dcount : D.card ≤ c.factorization 3+2 := by
    have bound := (card_le_card dsub).trans (card_insert_le 3 (F 3))
    have three := freq Nat.prime_three (by decide)
    split_ifs at three <;> omega
  let C := c.primeFactors.erase 2
  have core : (C.biUnion F).card ≤ ∑ r∈c.primeFactors,c.factorization r := by
    apply card_biUnion_le.trans
    apply le_trans (sum_le_sum (g:=fun r => c.factorization r) ?_)
      (sum_le_sum_of_subset (erase_subset 2 c.primeFactors))
    intro r hr
    obtain ⟨r2,rc⟩ := mem_erase.mp hr
    have ns : r∉S := fun h => out h (Nat.dvd_of_mem_primeFactors rc)
    simpa only [if_neg ns, add_zero] using freq (Nat.prime_of_mem_primeFactors rc) r2
  have next : ((D.erase 2).biUnion F).card ≤ D.card := by
    apply card_biUnion_le.trans
    calc ∑ r∈D.erase 2,(F r).card ≤ ∑ _r∈D.erase 2, 1 := by
           apply sum_le_sum
           intro r hr
           obtain ⟨r2,rd⟩ := mem_erase.mp hr
           exact one (mem_filter.mp rd).1 r2
         _ ≤ D.card := by simpa using card_le_card (erase_subset 2 D)
  have cover : E ⊆ D ∪ ((D.erase 2).biUnion F ∪ C.biUnion F) := by
    intro p h
    obtain ⟨ps,hpbad⟩ := mem_filter.mp h
    rcases hpbad with bad | ⟨r,rf,r2,bad⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨ps,bad⟩)
    have div := Nat.dvd_of_mem_primeFactors rf
    have prime := Nat.prime_of_mem_primeFactors rf
    have mem : p∈F r := mem_filter.mpr ⟨ps,div⟩
    apply mem_union_right
    by_cases rs : r∈S
    · exact mem_union_left _ (mem_biUnion.mpr
        ⟨r,mem_erase.mpr ⟨r2,mem_filter.mpr ⟨rs,bad.resolve_left (not_not.mpr rs)⟩⟩,mem⟩)
    · have rc : r∣c := by
        by_contra no
        have zero := freq prime r2
        rw [if_neg rs,Nat.factorization_eq_zero_of_not_dvd no] at zero
        have positive := card_pos.mpr (show (F r).Nonempty from ⟨p,mem⟩)
        omega
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨r,mem_erase.mpr ⟨r2,Nat.mem_primeFactors.mpr ⟨prime,rc,hc⟩⟩,mem⟩)
  have size := (card_le_card cover).trans (card_union_le ..)
  have pieces := card_union_le ((D.erase 2).biUnion F) (C.biUnion F)
  omega

/-- At depth d, exceptional vertices remove at most (d+1) times the original
budget. This uses the single available copy of every simple prime. -/
theorem neighborhood_count {S E : Finset ℕ} (sub : E ⊆ S)
    (thin : ∀ r∈S, (S.filter (fun p => r∣1+p)).card ≤ 1) (d : ℕ) :
    let up := fun A : Finset ℕ => A.biUnion (fun r => S.filter (fun p => r∣1+p))
    ((range (d+1)).biUnion (fun i => up^[i] E)).card ≤ (d+1)*E.card := by
  classical
  intro up
  have step {A : Finset ℕ} (hA : A ⊆ S) : up A ⊆ S ∧ (up A).card ≤ A.card := by
    constructor
    · exact fun x hx => by
        obtain ⟨r,_,h⟩ := mem_biUnion.mp hx
        exact (mem_filter.mp h).1
    · apply card_biUnion_le.trans
      calc ∑ r∈A,(S.filter (fun p => r∣1+p)).card ≤ ∑ _r∈A,1 :=
              sum_le_sum fun r hr => thin r (hA hr)
           _ = A.card := by simp
  have levels (i : ℕ) : up^[i] E ⊆ S ∧ (up^[i] E).card ≤ E.card := by
    induction i with
    | zero => exact ⟨sub,le_rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(step ih.1).1,(step ih.1).2.trans ih.2⟩
  apply card_biUnion_le.trans
  calc ∑ i∈range (d+1),(up^[i] E).card ≤ ∑ _i∈range (d+1),E.card :=
         sum_le_sum fun i _ => (levels i).2
       _ = _ := by simp

/-- On a regular vertex, every odd factor of the shift lies in the support,
has residue one modulo three, and occurs to exponent exactly one. -/
theorem regular_factors {a c u p : ℕ} {S : Finset ℕ} (hc : c≠0) (hu : u≠0)
    (hp : ∀ r∈S, r.Prime ∧ ¬r∣2^a*c) (ps : p∈S)
    (bal : u*(∏ q∈S,(1+q))=(2*(2^a*c))*(∏ q∈S,q))
    (good : ¬(p%3≠1 ∨ ∃ r∈(1+p).primeFactors, r≠2 ∧ (r∉S ∨ r%3≠1))) :
    p%3=1 ∧ ∀ r∈(ordCompl[2] (1+p)).primeFactors,
      r∈S ∧ r%3=1 ∧ (ordCompl[2] (1+p)).factorization r=1 := by
  classical
  refine ⟨by by_contra bad; exact good (Or.inl bad),?_⟩
  intro r rd
  let d := ordCompl[2] (1+p)
  have pr := Nat.prime_of_mem_primeFactors rd
  have nz : 1+p≠0 := by omega
  have div := (Nat.dvd_of_mem_primeFactors rd).trans (Nat.ordCompl_dvd (1+p) 2)
  have r2 : r≠2 := by
    rintro rfl
    exact (Nat.not_dvd_ordCompl Nat.prime_two nz) (Nat.dvd_of_mem_primeFactors rd)
  have rf := Nat.mem_primeFactors.mpr ⟨pr,div,nz⟩
  have reg : r∈S ∧ r%3=1 := by
    by_contra! bad
    exact good (Or.inr ⟨r,rf,r2,or_iff_not_imp_left.mpr (by simpa using bad)⟩)
  have out : ¬r∣c := fun h => (hp r reg.1).2 (h.trans (dvd_mul_left c (2^a)))
  have ledger := odd_ledger hc hu (fun q hq => (hp q hq).1) bal pr r2
  rw [Nat.factorization_eq_zero_of_not_dvd out,if_pos reg.1,zero_add] at ledger
  have le := single_le_sum (f:=fun q : ℕ => (1+q).factorization r) (fun _ _ => Nat.zero_le _) ps
  have pos := (pr.dvd_iff_one_le_factorization nz).mp div
  refine ⟨reg.1,reg.2,?_⟩
  rw [Nat.factorization_ordCompl,Finsupp.erase_ne r2]
  omega

/-- Removing any finite odd-prime sieve discards at most a fixed quantity
depending only on the core and the sieve, independent of the binary exponent. -/
theorem sieve_loss {a c u : ℕ} {S X T : Finset ℕ} (hc : c≠0) (hu : u≠0)
    (hp : ∀ p∈S, p.Prime) (hX : X⊆S) (hT : ∀ r∈T, r.Prime ∧ r≠2)
    (bal : u*(∏ p∈S,(1+p))=(2*(2^a*c))*(∏ p∈S,p)) :
    X.card ≤ (X.filter (fun p => ∀ r∈T, ¬r∣1+p)).card +
      ∑ r∈T,(c.factorization r+1) := by
  classical
  let F := fun r : ℕ => S.filter (fun p => r∣1+p)
  let kept := X.filter (fun p => ∀ r∈T, ¬r∣1+p)
  have cover : X⊆kept ∪ T.biUnion F := by
    intro p px
    by_cases ok : ∀ r∈T, ¬r∣1+p
    · exact mem_union_left _ (mem_filter.mpr ⟨px,ok⟩)
    · push Not at ok
      obtain ⟨r,rt,div⟩ := ok
      exact mem_union_right _ (mem_biUnion.mpr ⟨r,rt,mem_filter.mpr ⟨hX px,div⟩⟩)
  have loss : (T.biUnion F).card ≤ ∑ r∈T,(c.factorization r+1) := by
    apply card_biUnion_le.trans (sum_le_sum ?_)
    intro r rt
    have e := odd_ledger hc hu hp bal (hT r rt).1 (hT r rt).2
    have n := @shift_frequency S r (hT r rt).1
    dsimp only [F]
    split_ifs at e <;> omega
  exact ((card_le_card cover).trans (card_union_le ..)).trans (Nat.add_le_add_left loss kept.card)

/-- A nonseed vertex either divides the fixed odd-core contribution or has
a strictly larger supplier in S. -/
theorem trace_vertex {a c σ u r : ℕ} {S : Finset ℕ}
    (hp : ∀ q∈S, q.Prime ∧ q≠2) (rs : r∈S)
    (shape : u=(2^a+1)*σ)
    (bal : u*(∏ q∈S,(1+q))=(2*(2^a*c))*(∏ q∈S,q)) (non : ¬r∣2^a+1) :
    r∣σ ∨ ∃ t∈S, r<t ∧ r∣1+t := by
  classical
  have pr := (hp _ rs).1
  have hit : r∣(2*(2^a*c))*(∏ q∈S,q) :=
    (dvd_prod_of_mem (fun q : ℕ => q) rs).trans (dvd_mul_left _ _)
  rw [←bal,shape] at hit
  rcases pr.dvd_mul.mp hit with h|h
  · exact Or.inl ((pr.dvd_mul.mp h).resolve_left non)
  · obtain ⟨t,ts,div⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp h
    have le := Nat.le_of_dvd (by omega : 0<1+t) div
    have hne : r≠t := by
      rintro rfl
      exact pr.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl r)).mpr div)
    obtain ⟨i,hi⟩ := pr.odd_of_ne_two (hp _ rs).2
    obtain ⟨j,hj⟩ := (hp _ ts).1.odd_of_ne_two (hp _ ts).2
    exact Or.inr ⟨t,ts,by omega,div⟩

/-- Above the fixed core, a shift whose other odd factors have product one
modulo five preserves the trapped residue, even at a branching vertex.
A maximal such path forces an outgoing shift with a different residue
or an even binary exponent. -/
theorem mod_five_exit {a σ p : ℕ} {S : Finset ℕ} (ps : p∈S)
    (big : 5<p) (res : p%5=3) (non : ¬p∣2^a+1) (σpos : 0<σ) (above : σ<p)
    (odd_support : ∀ s∈S, ¬2∣s)
    (trace : ∀ s∈S, ¬s∣2^a+1 → s∣σ ∨ ∃ t∈S, s<t ∧ s∣1+t)
    (advance : ∀ r t : ℕ, t∈S → 5<r → r<t → r%5=3 →
      r∣ordCompl[2](1+t) → (ordCompl[2](1+t)/r)%5=1 →
      Odd ((1+t).factorization 2) → t%5=3 ∧ ¬t∣2^a+1) :
    let U := fun r t : ℕ => t∈S ∧ r<t ∧ r∣ordCompl[2](1+t) ∧
      (ordCompl[2](1+t)/r)%5=1 ∧ Odd ((1+t).factorization 2)
    ∃ s∈S, Relation.ReflTransGen U p s ∧ p ≤ s ∧ s%5=3 ∧ ¬s∣2^a+1 ∧
      ∃ t∈S, s<t ∧ s∣1+t ∧
        ((ordCompl[2](1+t)/s)%5≠1 ∨ Even ((1+t).factorization 2)) := by
  classical
  intro U
  let V := S.filter (fun z => Relation.ReflTransGen U p z)
  have vp : p∈V := mem_filter.mpr ⟨ps,Relation.ReflTransGen.refl⟩
  let s := V.max' ⟨p,vp⟩
  have vs : s∈V := max'_mem _ _
  obtain ⟨ss,path⟩ := mem_filter.mp vs
  have invariant {z : ℕ} (path' : Relation.ReflTransGen U p z) :
      p≤z ∧ 5<z ∧ z%5=3 ∧ ¬z∣2^a+1 := by
    induction path' with
    | refl => exact ⟨le_rfl,big,res,non⟩
    | tail _ edge ih =>
      obtain ⟨ts,lt,div,residue,odd⟩ := edge
      exact ⟨ih.1.trans lt.le,ih.2.1.trans lt, advance _ _ ts ih.2.1 lt ih.2.2.1 div residue odd⟩
  obtain ⟨le,_,z5,nz⟩ := invariant path
  refine ⟨s,ss,path,le,z5,nz,?_⟩
  rcases trace s ss nz with fixed|⟨t,ts,lt,div⟩
  · exact ((not_lt_of_ge (Nat.le_of_dvd σpos fixed)) (above.trans_le le)).elim
  · refine ⟨t,ts,lt,div,?_⟩
    by_cases neutral : (ordCompl[2](1+t)/s)%5=1
    · apply Or.inr
      by_contra no
      have oddDiv := Nat.dvd_ordCompl_of_dvd_not_dvd div (odd_support s ss)
      have vt : t∈V := mem_filter.mpr
        ⟨ts,path.tail (show U s t from ⟨ts,lt,oddDiv,neutral,Nat.not_even_iff_odd.mp no⟩)⟩
      exact (not_lt_of_ge (le_max' V t vt)) lt
    · exact Or.inl neutral

private theorem interior_run_growth {q t L : ℕ} (x : ℕ → ℕ) (q2 : 1<q) (t2 : 2≤t)
    (first : x 0=q) (step : ∀ i, i<L → x (i+1)+1=t*x i) :
    ∀ i, i≤L → q+i ≤ x i := by
  intro i
  induction i with
  | zero => intro _; simp only [add_zero,first,le_refl]
  | succ i ih =>
    intro le
    have prev := ih (Nat.le_of_succ_le le)
    have edge := step i le
    have grow := Nat.mul_le_mul_right (x i) t2
    omega

/-- A fixed power of two cannot supply a Mersenne first term along an
arbitrarily long consecutive chain of prime shifts. -/
theorem interior_constant_run {q m j L : ℕ} (qp : q.Prime) (q3 : 3<q)
    (form : q+1=2^m) (jpos : 0<j) (x : ℕ → ℕ) (first : x 0=q)
    (step : ∀ i, i<L → x (i+1)+1=2^j*x i) (prime : ∀ i, i≤L → (x i).Prime) :
    L < if q ∣ 2^j-1 then q else m := by
  let : Fact q.Prime := ⟨qp⟩
  let t := (2 : ZMod q)^j
  have twoj : 2 ≤ (2:ℕ)^j := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0<2) jpos)
  have mpos : 0 < m := by
    by_contra! h
    have e : m=0 := by omega
    rw [e,pow_zero] at form
    omega
  have start : (x 0 : ZMod q)=0 := by rw [first,ZMod.natCast_self]
  have edge (i : ℕ) (h : i<L) : (x (i+1) : ZMod q)+1=t*(x i : ZMod q) := by
    have v := congrArg (fun z : ℕ => (z : ZMod q)) (step i h)
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,t] using v
  have obstruct (n : ℕ) (hn : n≤L) (nz : 0<n) (stop : (x n : ZMod q)=0) : False := by
    have d := (ZMod.natCast_eq_zero_iff _ q).mp stop
    have eq := (Nat.prime_dvd_prime_iff_eq qp (prime n hn)).mp d
    have g := interior_run_growth x (by omega : 1<q) twoj first step n hn
    omega
  have condition : q∣2^j-1 ↔ t=1 := by
    rw [←ZMod.natCast_eq_zero_iff]
    simp only [Nat.cast_sub (by omega : 1≤(2:ℕ)^j),Nat.cast_pow,Nat.cast_ofNat,
      Nat.cast_one,sub_eq_zero,t]
  by_cases split : q∣2^j-1
  · rw [if_pos split]
    by_contra! len
    have t1 := condition.mp split
    have reduce (i : ℕ) : i≤L → (x i : ZMod q) = -(i : ZMod q) := by
      induction i with
      | zero => intro _; simpa only [Nat.cast_zero,neg_zero] using start
      | succ i ih =>
        intro le
        have e := edge i le
        rw [t1,one_mul,ih (Nat.le_of_succ_le le)] at e
        push_cast
        linear_combination e
    apply obstruct q len qp.pos
    rw [reduce q len,ZMod.natCast_self,neg_zero]
  · rw [if_neg split]
    by_contra! len
    have t1 : t≠1 := fun e => split (condition.mpr e)
    have telescope (i : ℕ) : i≤L → (t-1)*(x i : ZMod q)=1-t^i := by
      induction i with
      | zero => intro _; rw [start,pow_zero,mul_zero,sub_self]
      | succ i ih =>
        intro le
        have e := edge i le
        have last := ih (Nat.le_of_succ_le le)
        rw [pow_succ]
        linear_combination (t-1)*e+t*last
    have root : (2 : ZMod q)^m=1 := by
      have v := congrArg (fun z : ℕ => (z : ZMod q)) form
      simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,ZMod.natCast_self,
        zero_add] using v.symm
    have tm : t^m=1 := by dsimp only [t]; rw [←pow_mul,Nat.mul_comm,pow_mul,root,one_pow]
    have stop := telescope m len
    rw [tm,sub_self] at stop
    exact obstruct m len mpos ((mul_eq_zero.mp stop).resolve_left (sub_ne_zero.mpr t1))

/-- When every multiplier is two, a prime endpoint in the binary seed
forces a corresponding lower bound on the length of the chain. -/
theorem interior_unit_seed {q m a L : ℕ} (q3 : 3<q) (form : q+1=2^m)
    (apos : 0<a) (x : ℕ → ℕ) (first : x 0=q)
    (step : ∀ i, i<L → x (i+1)+1=2*x i)
    (prime : (x L).Prime) (seed : x L ∣ 2^a+1) : a.factorization 2 ≤ L := by
  let : Fact (x L).Prime := ⟨prime⟩
  have m2 : 2 ≤ m := by
    by_contra! h
    interval_cases m <;> norm_num at form <;> omega
  obtain ⟨u,eu⟩ : 4∣(2:ℕ)^m := pow_dvd_pow 2 m2
  let w := 2*u-1
  have odd : Odd w := Nat.odd_iff.mpr (by dsimp [w]; omega)
  have fromQ : q=2*w+1 := by dsimp [w]; omega
  have val (i : ℕ) : i≤L → x i=2^(i+1)*w+1 := by
    induction i with
    | zero =>
      intro _
      simpa only [zero_add,pow_one,first] using fromQ
    | succ i ih =>
      intro le
      have e := step i le
      rw [ih (Nat.le_of_succ_le le)] at e
      rw [pow_succ (2:ℕ) (i+1)]
      nlinarith
  have v := val L le_rfl
  have g := interior_run_growth x (by omega : 1<q) (by decide : 2≤2) first step L le_rfl
  have nz : (2 : ZMod (x L)) ≠ 0 := by
    intro z
    have dv := (ZMod.natCast_eq_zero_iff 2 (x L)).mp (by simpa only [Nat.cast_ofNat] using z)
    have le := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  have ferm := ZMod.pow_card_sub_one_eq_one nz
  have sign : (2 : ZMod (x L))^a = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr seed
    push_cast at z
    linear_combination z
  by_contra! high
  obtain ⟨b,ab⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization apos.ne').mpr high
  have eq : (x L-1)*b=a*w := by
    have sub : x L-1=2^(L+1)*w := by omega
    rw [sub,ab]
    ac_rfl
  have bad : (2 : ZMod (x L))^(a*w)=1 := by rw [←eq,pow_mul,ferm,one_pow]
  rw [pow_mul,sign,odd.neg_one_pow] at bad
  apply nz
  linear_combination -bad

/-- The prime factors of the odd part are exactly the odd prime children. -/
theorem interior_children_eq {p : ℕ} {S : Finset ℕ}
    (hS : ∀ r ∈ S, r.Prime ∧ r ≠ 2)
    (cover : ∀ r ∈ (ordCompl[2] (1+p)).primeFactors, r ∈ S) :
    (ordCompl[2] (1+p)).primeFactors = S.filter (fun r => r ∣ 1+p) := by
  classical
  have nz : 1+p ≠ 0 := by omega
  ext r
  constructor
  · intro rd
    exact Finset.mem_filter.mpr ⟨cover r rd,(Nat.dvd_of_mem_primeFactors rd).trans (Nat.ordCompl_dvd _ _)⟩
  · intro hit
    obtain ⟨rs,rd⟩ := Finset.mem_filter.mp hit
    obtain ⟨rp,r2⟩ := hS r rs
    have odd : ¬2 ∣ r := fun h => r2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two rp).mp h).symm
    exact Nat.mem_primeFactors.mpr ⟨rp,Nat.dvd_ordCompl_of_dvd_not_dvd rd odd,(Nat.ordCompl_pos 2 nz).ne'⟩

/-- A regular shift has a squarefree odd part congruent to one modulo three.
The dyadic valuation of the shift is odd when the vertex is one modulo three. -/
theorem interior_regular_shape {p : ℕ} (p3 : p%3=1)
    (data : ∀ r ∈ (ordCompl[2] (1+p)).primeFactors,
      (ordCompl[2] (1+p)).factorization r=1 ∧ r%3=1) :
    let d := ordCompl[2] (1+p)
    d = (∏ r ∈ d.primeFactors, r) ∧ d%3=1 ∧ Odd ((1+p).factorization 2) := by
  classical
  intro d
  have pos : 0<d := Nat.ordCompl_pos 2 (by omega : 1+p ≠ 0)
  have squarefree : Squarefree d := Nat.squarefree_of_factorization_le_one pos.ne' (by
    intro r
    by_cases hit : r∈d.primeFactors
    · exact (data r hit).1.le
    · have no : d.factorization r=0 := by
        by_contra bad
        exact hit (by simpa only [← Nat.support_factorization, Finsupp.mem_support_iff] using bad)
      omega)
  have product := (Nat.prod_primeFactors_of_squarefree squarefree).symm
  have congruence : (d : ZMod 3)=1 := by
    calc (d : ZMod 3) = ∏ r ∈ d.primeFactors, (r : ZMod 3) := by
           rw [← Nat.cast_prod]
           exact congrArg (fun x : ℕ => (x : ZMod 3)) product
         _ = ∏ _r ∈ d.primeFactors, (1 : ZMod 3) := by
           apply Finset.prod_congr rfl
           intro r hr
           simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff r 1 3).mpr (data r hr).2
         _ = 1 := by simp
  have residue := (ZMod.natCast_eq_natCast_iff d 1 3).mp (by simpa only [Nat.cast_one] using congruence)
  refine ⟨product,residue,?_⟩
  rcases Nat.even_or_odd ((1+p).factorization 2) with even|odd
  · obtain ⟨k,hk⟩ := even
    have val : (1+p).factorization 2=2*k := by omega
    have pow : (2:ℕ)^((1+p).factorization 2) ≡ 1 [MOD 3] := by
      rw [val,pow_mul]
      simpa only [one_pow] using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k
    have total := pow.mul residue
    have eq : 2^((1+p).factorization 2)*d=1+p := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
    rw [eq,one_mul] at total
    change (1+p)%3=1%3 at total
    omega
  · exact odd

/-- A Mersenne prime above three has odd prime exponent. -/
theorem interior_mersenne {q : ℕ} (qp : q.Prime) (big : 3<q)
    (pure : ordCompl[2] (1+q)=1) :
    let m := (1+q).factorization 2
    1+q=2^m ∧ m.Prime ∧ Odd m ∧ 3 ≤ m ∧ q%3=1 := by
  intro m
  have eq := Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  rw [pure,mul_one] at eq
  change 2^m=1+q at eq
  have low : 3 ≤ m := by
    by_contra! small
    have cap : 2^m ≤ 4 := Nat.pow_le_pow_right (by decide) (show m≤2 by omega)
    omega
  have sub : (2^m-1).Prime := by simpa only [eq,Nat.add_sub_cancel_left] using qp
  have mp := (Nat.prime_of_pow_sub_one_prime (by omega : m≠1) sub).2
  have mo := mp.odd_of_ne_two (by omega)
  refine ⟨eq.symm,mp,mo,low,?_⟩
  obtain ⟨k,hk⟩ := mo
  have fm : m=2*k+1 := by omega
  have mod : 2^m ≡ 2 [MOD 3] := by
    rw [fm,pow_succ,pow_mul]
    simpa only [one_pow,one_mul] using ((show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow k).mul_right 2
  rw [eq] at mod
  change (1+q)%3=2%3 at mod
  omega

private theorem interior_exp_coprime {p q j m : ℕ} (pp : p.Prime) (qb : 3<q)
    (jp : 0<j) (mp : 0 < m) (factor : 1+p=2^j*q) (child : 1+q=2^m) :
    Nat.Coprime j (m-1) := by
  let A := 2^j
  let B := 2^(m-1)
  let u := (A-1).gcd (B-1)
  have af : 1+p=A*q := factor
  have posA : 0<A := pow_pos (by decide) _
  have posB : 0<B := pow_pos (by decide) _
  have qbpow : 1+q=B*2 := by
    have succ : m-1+1=m := by omega
    change 1+q=2^(m-1)*2
    rw [←pow_succ,succ,child]
  have qrep : q=2*(B-1)+1 := by omega
  have base : A-1+1=A := by omega
  have split : p=(A-1)*q+2*(B-1) := by
    calc p = (A-1)*q+(q-1) := by
           rw [←base,Nat.add_mul,one_mul] at af
           omega
         _ = _ := by omega
  have dvd : u∣p := by
    rw [split]
    exact dvd_add ((Nat.gcd_dvd_left _ _).mul_right q) ((Nat.gcd_dvd_right _ _).mul_left 2)
  have less : u<p := by
    have abig : 2≤A := Nat.le_self_pow jp.ne' 2
    have uf : u≤A-1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
    have lower := Nat.mul_le_mul_left A (show 2≤q by omega)
    omega
  have u1 := (pp.eq_one_or_self_of_dvd u dvd).resolve_right (Nat.ne_of_lt less)
  have h : 2^(j.gcd (m-1))-1=1 := (Nat.pow_sub_one_gcd_pow_sub_one 2 j (m-1)).symm.trans u1
  have pos := pow_pos (by decide : 0<(2:ℕ)) (j.gcd (m-1))
  exact Nat.pow_right_injective (by decide : 2≤2) (show 2^(j.gcd (m-1))=2^1 by omega)

private theorem interior_nonsquare_gap {p A X : ℕ} (pp : p.Prime) (large : 2≤A)
    (eq : X^2=1+p+A) (scale : 8*A≤X^2) : ¬IsSquare (A+1) := by
  rintro ⟨y,hy⟩
  have yp : 0<y := by
    by_contra! h
    have z : y=0 := Nat.le_zero.mp h
    simp [z] at hy
  have apart : y+1<X := by
    by_contra! small
    have twice : X≤2*y := by omega
    have squared := Nat.mul_le_mul twice twice
    nlinarith only [squared,hy,large,scale]
  have diff := Nat.pow_two_sub_pow_two X y
  have excess : X^2-y^2=p := by rw [eq,show y^2=A+1 by simpa [pow_two] using hy.symm]; omega
  have fac : p=(X+y)*(X-y) := by simpa only [excess] using diff
  have dv : X-y ∣ p := by rw [fac]; exact dvd_mul_left _ _
  have proper : X-y < p := by
    have mul := Nat.mul_le_mul_right (X-y) (show 2≤X+y by omega)
    omega
  have one := (pp.eq_one_or_self_of_dvd _ dv).resolve_right (Nat.ne_of_lt proper)
  omega

/-- When the sole child is Mersenne, its exponent and the shift valuation
give a square above the parent and two primality restrictions. -/
theorem interior_unary_shape {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (big : 3<q)
    (pure : ordCompl[2] (1+q)=1) (onlyChild : ordCompl[2] (1+p)=q)
    (odd : Odd ((1+p).factorization 2)) :
    let j := (1+p).factorization 2
    let m := (1+q).factorization 2
    1+q=2^m ∧ m.Prime ∧ Odd m ∧ 1+p+2^j=2^(j+m) ∧ IsSquare (1+p+2^j) ∧
      Nat.Coprime j (m-1) ∧ ¬IsSquare (2^j+1) ∧ j≠3 := by
  intro j m
  obtain ⟨child,mp,mo,mlow,_⟩ := interior_mersenne qp big pure
  have base := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  rw [onlyChild] at base
  change 2^j*q=1+p at base
  have form : 1+p+2^j=2^(j+m) := by
    rw [pow_add,←child,←base]
    ring
  obtain ⟨k,hk⟩ := odd.add_odd mo
  change j+m=k+k at hk
  have square : 1+p+2^j=2^k*2^k := by rw [form,hk,pow_add]
  have jp : 0<j := odd.pos
  have cop := interior_exp_coprime pp big jp (by omega : 0 < m) base.symm child
  have ap : 2≤2^j := Nat.le_self_pow jp.ne' 2
  have scale : 8*2^j≤(2^k)^2 := by
    have high : 8≤2^m := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) mlow
    calc 8*2^j ≤ 2^m*2^j := Nat.mul_le_mul_right _ high
         _ = 2^j*2^m := Nat.mul_comm _ _
         _ = 2^(j+m) := (pow_add _ _ _).symm
         _ = (2^k)^2 := by rw [hk,pow_add,pow_two]
  have ns := interior_nonsquare_gap pp ap (by simpa only [pow_two] using square.symm) scale
  refine ⟨child,mp,mo,form,⟨2^k,square⟩,cop,ns,?_⟩
  intro bad
  apply ns
  rw [bad]
  exact ⟨3,rfl⟩

private theorem interior_power_four (k : ℕ) : 2^k ≡ 2^(k%4) [MOD 5] := by
  have cycle : (2:ℕ)^4 ≡ 1 [MOD 5] := by decide
  have reduced := (cycle.pow (k/4)).mul_right (2^(k%4))
  have same : 4*(k/4)+k%4=k := by omega
  rwa [← pow_mul,← pow_add,same,one_pow,one_mul] at reduced

/-- In a unary prime chain with odd edge exponents, the residues
two and three modulo five force the next exponent and residue. -/
theorem interior_unary_mod_five {s p k : ℕ} (pp : p.Prime) (p5 : 5 < p)
    (ko : Odd k) (edge : p+1=2^k*s) :
    (s%5=2 → k%4=1 ∧ p%5=3) ∧ (s%5=3 → k%4=3 ∧ p%5=3) := by
  have free : ¬5 ∣ p := fun d =>
    (by have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pp).mp d; omega)
  have reduced := interior_power_four k
  change (2^k)%5=(2^(k%4))%5 at reduced
  have pv : (p+1)%5=((2^(k%4))%5*(s%5))%5 := by
    rw [edge,Nat.mul_mod,reduced]
  obtain ⟨j,h⟩ := ko
  have alt : k%4=1 ∨ k%4=3 := by omega
  constructor <;> intro st <;> rcases alt with a | a <;>
    rw [st,a] at pv <;> norm_num at pv <;> omega

/-- The supplement to quadratic reciprocity excludes every prime
seven modulo eight from the seed, and forces a two modulo four exponent
at any prime five modulo eight. -/
theorem interior_seed_classes {p a : ℕ} (pp : p.Prime) (p2 : p ≠ 2)
    (seed : p ∣ 2^a+1) : p%8 ≠ 7 ∧ (p%8=5 → a%4=2) := by
  let : Fact p.Prime := ⟨pp⟩
  have nz : (2:ZMod p) ≠ 0 := by
    intro z
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using z)))
  have neg : (-1:ZMod p) ≠ 1 := by
    intro eq
    apply nz
    linear_combination -eq
  have zero := (ZMod.natCast_eq_zero_iff (2^a+1) p).mpr seed
  push_cast at zero
  have minus : (2:ZMod p)^a = -1 := eq_neg_of_add_eq_zero_left zero
  constructor
  · intro seven
    have sq := (ZMod.exists_sq_eq_two_iff (p:=p) p2).mpr (Or.inr seven)
    have h := (ZMod.euler_criterion p nz).mp sq
    have odd : Odd (p/2) := ⟨2*(p/8)+1,by omega⟩
    apply neg
    calc (-1:ZMod p) = (-1)^(p/2) := odd.neg_one_pow.symm
         _ = ((2:ZMod p)^a)^(p/2) := by rw [minus]
         _ = ((2:ZMod p)^(p/2))^a := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
         _ = 1 := by rw [h,one_pow]
  · intro five
    have ns : ¬IsSquare (2:ZMod p) := by
      intro s
      have r := (ZMod.exists_sq_eq_two_iff (p:=p) p2).mp s
      omega
    have nh : (2:ZMod p)^(p/2) ≠ 1 := fun eq => ns ((ZMod.euler_criterion p nz).mpr eq)
    have half := (ZMod.pow_div_two_eq_neg_one_or_one p nz).resolve_left nh
    have ev : Even (p/2) := ⟨2*(p/8)+1,by omega⟩
    have na : ¬Odd a := by
      intro ao
      apply neg
      calc (-1:ZMod p) = (-1)^a := ao.neg_one_pow.symm
           _ = ((2:ZMod p)^(p/2))^a := by rw [half]
           _ = ((2:ZMod p)^a)^(p/2) := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
           _ = 1 := by rw [minus,ev.neg_one_pow]
    have nd : ¬4 ∣ a := by
      rintro ⟨j,hj⟩
      have odd : Odd ((p-1)/4) := ⟨p/8,by omega⟩
      have four : 4*((p-1)/4)=p-1 := by omega
      have ex : a*((p-1)/4)=(p-1)*j := by
        calc a*((p-1)/4) = (4*((p-1)/4))*j := by rw [hj]; ac_rfl
             _ = (p-1)*j := by rw [four]
      apply neg
      calc (-1:ZMod p) = (-1)^((p-1)/4) := odd.neg_one_pow.symm
           _ = ((2:ZMod p)^a)^((p-1)/4) := by rw [minus]
           _ = ((2:ZMod p)^(p-1))^j := by rw [←pow_mul,←pow_mul,ex]
           _ = 1 := by rw [ZMod.pow_card_sub_one_eq_one nz,one_pow]
    rw [Nat.odd_iff] at na
    omega

/-- A unary edge with exponent at least three cannot end at the
seed. With exponent one and child three modulo four the seed has
exponent two modulo four. -/
theorem interior_unary_seed {s p k a : ℕ} (pp : p.Prime) (p2 : p ≠ 2)
    (edge : p+1=2^k*s) (seed : p ∣ 2^a+1) :
    k < 3 ∧ (k=1 → s%4=3 → a%4=2) := by
  obtain ⟨seven,five⟩ := interior_seed_classes pp p2 seed
  constructor
  · by_contra! large
    have d : 8 ∣ 2^k := pow_dvd_pow 2 large
    have m : 8 ∣ p+1 := edge ▸ d.mul_right s
    omega
  · rintro rfl s3
    apply five
    norm_num at edge
    omega

theorem interior_mersenne_five {m q : ℕ} (mers : q+1=2^m) :
    (m%4=1 → q%5=1) ∧ (m%4=3 → q%5=2) := by
  have red := interior_power_four m
  change (2^m)%5=(2^(m%4))%5 at red
  rw [←mers] at red
  constructor <;> intro hm <;> rw [hm] at red <;> norm_num at red <;> omega

/-- Cofactors one modulo five leave the child's transition unchanged
even when its supplying prime has several other children. -/
theorem interior_neutral_mod_five {r d p k : ℕ} (pp : p.Prime) (p5 : 5 < p)
    (ko : Odd k) (edge : p+1=2^k*d) (rd : r ∣ d) (neutral : (d/r)%5=1) :
    (r%5=2 → k%4=1 ∧ p%5=3) ∧ (r%5=3 → k%4=3 ∧ p%5=3) := by
  have norm : d%5=r%5 := by
    calc d%5 = ((d/r)*r)%5 := congrArg (fun x : ℕ => x%5) (Nat.div_mul_cancel rd).symm
         _ = r%5 := by rw [Nat.mul_mod,neutral,one_mul,Nat.mod_mod]
  simpa only [norm] using interior_unary_mod_five pp p5 ko edge

/-- Once the child's residue is three, every neutral continuation is
again three and cannot be sourced by the binary seed at any exponent. -/
theorem interior_five_trap {r d p k : ℕ} (pp : p.Prime) (p5 : 5 < p)
    (ko : Odd k) (edge : p+1=2^k*d) (rd : r ∣ d) (neutral : (d/r)%5=1)
    (r3 : r%5=3) : p%5=3 ∧ k%4=3 ∧ ∀ a : ℕ, ¬p ∣ 2^a+1 := by
  obtain ⟨k3,p3⟩ := (interior_neutral_mod_five pp p5 ko edge rd neutral).2 r3
  refine ⟨p3,k3,?_⟩
  intro a seed
  have cap := (interior_unary_seed pp (by omega) edge seed).1
  omega

/-- A non-unary regular Mersenne parent has a second, distinct odd prime
child. Its shift is at least fourteen times the Mersenne child. -/
theorem branching_size {p q : ℕ} {S : Finset ℕ}
    (hp : ∀ r∈S, r.Prime ∧ 3≤r) (ps : p∈S)
    (qd : q∈(ordCompl[2](1+p)).primeFactors)
    (factors : ∀ r∈(ordCompl[2](1+p)).primeFactors, r∈S ∧ r%3=1)
    (product : ordCompl[2](1+p) = ∏ r∈(ordCompl[2](1+p)).primeFactors,r)
    (non : ordCompl[2](1+p)≠q) :
    let d := ordCompl[2](1+p)
    ∃ r∈S, r≠q ∧ r%3=1 ∧ q*r∣d ∧ 14*q≤1+p ∧ 2≤d.primeFactors.card := by
  classical
  intro d
  obtain ⟨r,rd,ne⟩ : ∃ r∈d.primeFactors, r≠q := by
    by_contra! h
    have only : d.primeFactors={q} := by
      ext r
      simp only [mem_singleton]
      exact ⟨fun hr => h r hr,fun eq => eq ▸ qd⟩
    change d=∏ r∈d.primeFactors,r at product
    rw [only,prod_singleton] at product
    exact non product
  have pr := Nat.prime_of_mem_primeFactors rd
  have qr := Nat.prime_of_mem_primeFactors qd
  obtain ⟨rs,r3⟩ := factors r rd
  have r7 : 7≤r := by
    have lo := (hp r rs).2
    have no : r≠4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ pr)
    omega
  have qrd := (qr.coprime_iff_not_dvd.mpr (fun h => ne
      ((Nat.prime_dvd_prime_iff_eq qr pr).mp h).symm)).mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors qd) (Nat.dvd_of_mem_primeFactors rd)
  have positive : 0<d := Nat.ordCompl_pos 2 (by omega : 1+p≠0)
  have min_d := Nat.le_of_dvd positive qrd
  have podd := (hp p ps).1.odd_of_ne_two (by have := (hp p ps).2; omega)
  have jp := (Nat.prime_two.dvd_iff_one_le_factorization (show 1+p≠0 by omega)).mp
    (show 2∣1+p from by have := Nat.odd_iff.mp podd; omega)
  have p2 : 2≤2^((1+p).factorization 2) := Nat.le_self_pow (by omega) 2
  have whole : 2^((1+p).factorization 2)*d=1+p := Nat.ordProj_mul_ordCompl_eq_self _ _
  have sz : 14*q≤1+p := calc
    14*q = 2*(q*7) := by ring
    _ ≤ 2*(q*r) := by gcongr
    _ ≤ 2^((1+p).factorization 2)*d := Nat.mul_le_mul p2 min_d
    _ = _ := whole
  exact ⟨r,rs,ne,r3,qrd,sz,one_lt_card.mpr ⟨r,rd,q,qd,ne⟩⟩

/-- Unary parents whose Mersenne child exponent is one modulo four, with bounded constant-shift runs. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r∈c.primeFactors, 2≤c.factorization r) →
    ∃ h K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let σ := ∏ v∈c.primeFactors,(1+v^c.factorization v)
    let u := ∏ v∈b.primeFactors,(1+v^b.factorization v)
    let d := fun v => ordCompl[2] (1+v)
    let j := fun v : ℕ => (1+v).factorization 2
    let E := S.filter (fun v => v%3≠1 ∨ ∃ r∈(1+v).primeFactors, r≠2 ∧ (r∉S ∨ r%3≠1))
    let up := fun A : Finset ℕ => A.biUnion (fun r => S.filter (fun v => r∣1+v))
    let N := (range (h+1)).biUnion (fun i => up^[i] E)
    let X := S.filter (fun p => ¬p∣2^a+1 ∧ ¬p∣σ ∧ ∃ t∈S, p<t ∧ p∣1+t)
    5≤a → 4≤S.card → S⊆Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p∣b) →
    u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p) →
    (X.filter (fun p => σ<p ∧ p∉N ∧ p%3=1 ∧ Odd (j p) ∧ ∃ q∈S, 3<q ∧ d q=1 ∧ q∣1+p ∧ d p=q ∧
      let m := j q
      let e := j p
      1+q=2^m ∧ m.Prime ∧ Odd m ∧ Nat.Coprime e (m-1) ∧ ¬IsSquare ((2:ℕ)^e+1) ∧ e≠3 ∧
      1+p+2^e=2^(e+m) ∧ IsSquare (1+p+2^e) ∧ m%4=1 ∧
      (∀ (l : ℕ) (x : ℕ → ℕ), x 0=q → (∀ i<l, x (i+1)+1=2^e*x i) →
        (∀ i≤l, (x i).Prime) → l < if q∣2^e-1 then q else m) ∧
      (∀ (l : ℕ) (x : ℕ → ℕ), x 0=q → (∀ i<l, x (i+1)+1=2*x i) →
        (x l).Prime → x l∣2^a+1 → a.factorization 2≤l))).card≤K

/-- Unary parents whose Mersenne child exponent is three modulo four, with a forced change along the increasing path. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r∈c.primeFactors, 2≤c.factorization r) →
    ∃ h K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let σ := ∏ v∈c.primeFactors,(1+v^c.factorization v)
    let u := ∏ v∈b.primeFactors,(1+v^b.factorization v)
    let d := fun v => ordCompl[2] (1+v)
    let j := fun v : ℕ => (1+v).factorization 2
    let E := S.filter (fun v => v%3≠1 ∨ ∃ r∈(1+v).primeFactors, r≠2 ∧ (r∉S ∨ r%3≠1))
    let up := fun A : Finset ℕ => A.biUnion (fun r => S.filter (fun v => r∣1+v))
    let N := (range (h+1)).biUnion (fun i => up^[i] E)
    let X := S.filter (fun p => ¬p∣2^a+1 ∧ ¬p∣σ ∧ ∃ t∈S, p<t ∧ p∣1+t)
    5≤a → 4≤S.card → S⊆Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p∣b) →
    u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p) →
    (X.filter (fun p => σ<p ∧ p∉N ∧ p%3=1 ∧ Odd (j p) ∧ ∃ q∈S, 3<q ∧ d q=1 ∧ q∣1+p ∧ d p=q ∧
      let m := j q
      let e := j p
      1+q=2^m ∧ m.Prime ∧ Odd m ∧ Nat.Coprime e (m-1) ∧ ¬IsSquare ((2:ℕ)^e+1) ∧ e≠3 ∧
      1+p+2^e=2^(e+m) ∧ IsSquare (1+p+2^e) ∧ m%4=3 ∧ p%5=3 ∧ e%4=1 ∧
      let U := fun r t : ℕ => t∈S ∧ r<t ∧ r∣d t ∧ (d t/r)%5=1 ∧ Odd (j t)
      ∃ s∈S, Relation.ReflTransGen U p s ∧ p ≤ s ∧ s%5=3 ∧ ¬s∣2^a+1 ∧
        ∃ t∈S, s<t ∧ s∣1+t ∧ ((d t/s)%5≠1 ∨ Even (j t)))).card≤K

/-- Branching Mersenne parents with distinct, simple residue-one prime factors in the odd part. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ r∈c.primeFactors, 2≤c.factorization r) →
    ∃ h K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let σ := ∏ v∈c.primeFactors,(1+v^c.factorization v)
    let u := ∏ v∈b.primeFactors,(1+v^b.factorization v)
    let d := fun v => ordCompl[2] (1+v)
    let j := fun v : ℕ => (1+v).factorization 2
    let E := S.filter (fun v => v%3≠1 ∨ ∃ r∈(1+v).primeFactors, r≠2 ∧ (r∉S ∨ r%3≠1))
    let up := fun A : Finset ℕ => A.biUnion (fun r => S.filter (fun v => r∣1+v))
    let N := (range (h+1)).biUnion (fun i => up^[i] E)
    let X := S.filter (fun p => ¬p∣2^a+1 ∧ ¬p∣σ ∧ ∃ t∈S, p<t ∧ p∣1+t)
    5≤a → 4≤S.card → S⊆Icc 3 u → (∀ p∈S, p.Prime ∧ ¬p∣b) →
    u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p) →
    (X.filter (fun p => σ<p ∧ p∉N ∧ p%3=1 ∧ Odd (j p) ∧ ∃ q∈S, 3<q ∧ d q=1 ∧ q∣1+p ∧
      ∃ r∈S, r≠q ∧ r%3=1 ∧ q*r∣d p ∧ 14*q≤1+p ∧
        2≤(d p).primeFactors.card ∧ (d p).primeFactors=S.filter (fun z => z∣1+p) ∧
        d p=∏ v∈(d p).primeFactors,v ∧
        ∀ z∈(d p).primeFactors, z∈S ∧ z%3=1 ∧ (d p).factorization z=1)).card≤K

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1.H3 := by
  classical
  intro first second third c hc powerful
  obtain ⟨h₁,K₁,H₁⟩ := first c hc powerful
  obtain ⟨h₂,K₂,H₂⟩ := second c hc powerful
  obtain ⟨h₃,K₃,H₃⟩ := third c hc powerful
  let H := max h₁ (max h₂ h₃)
  let σ := ∏ v∈c.primeFactors,(1+v^c.factorization v)
  let cost := (∑ r∈c.primeFactors,c.factorization r)+2*(c.factorization 3+1)+2
  refine ⟨∅,σ+1+(H+1)*cost+K₁+K₂+K₃,by simp,?_⟩
  intro a S b u ha size bounds hp bal
  let d := fun v : ℕ => ordCompl[2] (1+v)
  let j := fun v : ℕ => (1+v).factorization 2
  let E := S.filter (fun v => v%3≠1 ∨ ∃ r∈(1+v).primeFactors, r≠2 ∧ (r∉S ∨ r%3≠1))
  let up := fun A : Finset ℕ => A.biUnion (fun r => S.filter (fun v => r∣1+v))
  let N := fun h : ℕ => (range (h+1)).biUnion (fun i => up^[i] E)
  let X := S.filter (fun p => ¬p∣2^a+1 ∧ ¬p∣σ ∧ ∃ t∈S, p<t ∧ p∣1+t)
  let occupied := fun p : ℕ => (S.filter (fun q => 3<q ∧ d q=1 ∧ q∣1+p)).Nonempty
  let P := X.filter occupied
  let C₁ := fun p : ℕ => ∃ q∈S, 3<q ∧ d q=1 ∧ q∣1+p ∧ d p=q ∧
      let m := j q
      let e := j p
      1+q=2^m ∧ m.Prime ∧ Odd m ∧ Nat.Coprime e (m-1) ∧ ¬IsSquare ((2:ℕ)^e+1) ∧ e≠3 ∧
      1+p+2^e=2^(e+m) ∧ IsSquare (1+p+2^e) ∧ m%4=1 ∧
      (∀ (l : ℕ) (x : ℕ → ℕ), x 0=q → (∀ i<l, x (i+1)+1=2^e*x i) →
        (∀ i≤l, (x i).Prime) → l < if q∣2^e-1 then q else m) ∧
      (∀ (l : ℕ) (x : ℕ → ℕ), x 0=q → (∀ i<l, x (i+1)+1=2*x i) →
        (x l).Prime → x l∣2^a+1 → a.factorization 2≤l)
  let C₂ := fun p : ℕ => ∃ q∈S, 3<q ∧ d q=1 ∧ q∣1+p ∧ d p=q ∧
      let m := j q
      let e := j p
      1+q=2^m ∧ m.Prime ∧ Odd m ∧ Nat.Coprime e (m-1) ∧ ¬IsSquare ((2:ℕ)^e+1) ∧ e≠3 ∧
      1+p+2^e=2^(e+m) ∧ IsSquare (1+p+2^e) ∧ m%4=3 ∧ p%5=3 ∧ e%4=1 ∧
      let U := fun r t : ℕ => t∈S ∧ r<t ∧ r∣d t ∧ (d t/r)%5=1 ∧ Odd (j t)
      ∃ s∈S, Relation.ReflTransGen U p s ∧ p ≤ s ∧ s%5=3 ∧ ¬s∣2^a+1 ∧
        ∃ t∈S, s<t ∧ s∣1+t ∧ ((d t/s)%5≠1 ∨ Even (j t))
  let C₃ := fun p : ℕ => ∃ q∈S, 3<q ∧ d q=1 ∧ q∣1+p ∧
      ∃ r∈S, r≠q ∧ r%3=1 ∧ q*r∣d p ∧ 14*q≤1+p ∧
        2≤(d p).primeFactors.card ∧ (d p).primeFactors=S.filter (fun z => z∣1+p) ∧
        d p=∏ v∈(d p).primeFactors,v ∧
        ∀ z∈(d p).primeFactors, z∈S ∧ z%3=1 ∧ (d p).factorization z=1
  let A := fun (h : ℕ) (C : ℕ → Prop) =>
    @Finset.filter ℕ (fun p => σ<p ∧ p∉N h ∧ p%3=1 ∧ Odd (j p) ∧ C p)
      (fun _ => Classical.propDecidable _) X
  have inA (h : ℕ) (C : ℕ → Prop) (p : ℕ) :
      p∈A h C ↔ p∈X ∧ σ<p ∧ p∉N h ∧ p%3=1 ∧ Odd (j p) ∧ C p :=
    @Finset.mem_filter ℕ (fun v => σ<v ∧ v∉N h ∧ v%3=1 ∧ Odd (j v) ∧ C v)
      (fun _ => Classical.propDecidable _) X p
  have ca : (A h₁ C₁).card≤K₁ := by
    apply (card_le_card ?_).trans (H₁ a S ha size bounds hp bal)
    intro p hit
    obtain ⟨px,cert⟩ := (inA h₁ C₁ p).mp hit
    exact mem_filter.mpr ⟨mem_filter.mpr (mem_filter.mp px),cert⟩
  have cb : (A h₂ C₂).card≤K₂ := by
    apply (card_le_card ?_).trans (H₂ a S ha size bounds hp bal)
    intro p hit
    obtain ⟨px,cert⟩ := (inA h₂ C₂ p).mp hit
    exact mem_filter.mpr ⟨mem_filter.mpr (mem_filter.mp px),cert⟩
  have cc : (A h₃ C₃).card≤K₃ := by
    apply (card_le_card ?_).trans (H₃ a S ha size bounds hp bal)
    intro p hit
    obtain ⟨px,cert⟩ := (inA h₃ C₃ p).mp hit
    exact mem_filter.mpr ⟨mem_filter.mpr (mem_filter.mp px),cert⟩
  have σpos : 0<σ := prod_pos fun v _ => by omega
  have u0 : u≠0 := (prod_pos (fun v _ => by omega) : 0<u).ne'
  have base : u=(2^a+1)*σ :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2.sigma_power_two_times (by omega) hc
  have low (r : ℕ) (rs : r∈S) : 3≤r := (mem_Icc.mp (bounds rs)).1
  have rp (r : ℕ) (rs : r∈S) : r.Prime ∧ r≠2 := ⟨(hp r rs).1,by have := low r rs; omega⟩
  have oddS (r : ℕ) (rs : r∈S) : ¬2∣r :=
    fun h => (rp r rs).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (rp r rs).1).mp h).symm
  have recovers (r : ℕ) : 1+r=2^(j r)*d r := (Nat.ordProj_mul_ordCompl_eq_self (1+r) 2).symm
  have thin (r : ℕ) (rs : r∈S) : (S.filter (fun p => r∣1+p)).card ≤ 1 := by
    have no : ¬r∣c := fun h => (hp r rs).2 (h.trans (dvd_mul_left _ _))
    have l := odd_ledger hc.pos.ne' u0 (fun z zs => (hp z zs).1) bal (rp r rs).1 (rp r rs).2
    rw [Nat.factorization_eq_zero_of_not_dvd no,if_pos rs,zero_add] at l
    have f := @shift_frequency S r (rp r rs).1
    clear * - l f
    omega
  have total : (N H).card ≤ (H+1)*cost :=
    (neighborhood_count (E:=E) (filter_subset ..) thin H).trans
      (Nat.mul_le_mul_left _ (exceptional_count hc.pos.ne' u0 hp bal))
  have nest {i k : ℕ} (le : i≤k) : N i ⊆ N k := by
    intro p hit
    obtain ⟨v,vi,pv⟩ := mem_biUnion.mp hit
    exact mem_biUnion.mpr ⟨v,mem_range.mpr ((mem_range.mp vi).trans_le (by omega)),pv⟩
  have ground : E ⊆ N H := fun p pe =>
    mem_biUnion.mpr ⟨0,mem_range.mpr (Nat.succ_pos H),by simpa using pe⟩
  have cover : P ⊆ range (σ+1) ∪ N H ∪ A h₁ C₁ ∪ A h₂ C₂ ∪ A h₃ C₃ := by
    intro p hpP
    simp only [mem_union]
    obtain ⟨px,occ⟩ := mem_filter.mp hpP
    obtain ⟨ps,non,_,_⟩ := mem_filter.mp px
    by_cases small : p≤σ
    · exact Or.inl (Or.inl (Or.inl (Or.inl (mem_range.mpr (by omega)))))
    have above := Nat.lt_of_not_ge small
    by_cases bad : p∈N H
    · exact Or.inl (Or.inl (Or.inl (Or.inr bad)))
    have clean {i : ℕ} (le : i≤H) : p∉N i := fun h => bad (nest le h)
    have rg := regular_factors hc.pos.ne' u0 hp ps bal (fun h => bad (ground (mem_filter.mpr ⟨ps,h⟩)))
    obtain ⟨res,fac⟩ := rg
    obtain ⟨product,_,odd⟩ := interior_regular_shape res (fun r hr => ⟨(fac r hr).2.2,(fac r hr).2.1⟩)
    obtain ⟨q,qhit⟩ := occ
    obtain ⟨qs,big,pure,div⟩ := mem_filter.mp qhit
    have qp := (hp q qs).1
    have qd : q∈(d p).primeFactors := Nat.mem_primeFactors.mpr
      ⟨qp,Nat.dvd_ordCompl_of_dvd_not_dvd div (oddS q qs),(Nat.ordCompl_pos 2 (by omega : 1+p≠0)).ne'⟩
    by_cases unary : d p=q
    · obtain ⟨power,mp,mo,form,square,cop,ns,forbid⟩ :=
        interior_unary_shape (hp p ps).1 qp big pure unary odd
      change 1+q=2^(j q) at power
      have qpow : q+1=2^(j q) := (Nat.add_comm q 1).trans power
      have pform : p+1=2^(j p)*q := (Nat.add_comm p 1).trans ((recovers p).trans (by rw [unary]))
      have pbig : 5<p := by
        have two : 2≤(2:ℕ)^(j p) := Nat.le_self_pow odd.pos.ne' 2
        have cmp := Nat.mul_le_mul_right q two
        clear * - cmp big pform
        omega
      have residue : j q%4=1 ∨ j q%4=3 := by
        have parity := Nat.odd_iff.mp mo
        change j q%2=1 at parity
        omega
      rcases residue with m1|m3
      · apply Or.inl <| Or.inl <| Or.inr ?_
        refine (inA h₁ C₁ p).mpr ⟨px,above,clean (le_max_left ..),res,odd,?_⟩
        refine ⟨q,qs,big,pure,div,unary,power,mp,mo,cop,ns,forbid,form,square,m1,?_,?_⟩
        · exact fun l x x0 st pr => interior_constant_run qp big qpow odd.pos x x0 st pr
        · exact fun l x x0 st pr hit => interior_unit_seed big qpow (by omega) x x0 st pr hit
      · apply Or.inl <| Or.inr ?_
        refine (inA h₂ C₂ p).mpr ⟨px,above,clean ((le_max_left ..).trans (le_max_right ..)),res,odd,?_⟩
        have q5 := (interior_mersenne_five qpow).2 m3
        obtain ⟨e4,p5⟩ := (interior_unary_mod_five (hp p ps).1 pbig odd pform).1 q5
        refine ⟨q,qs,big,pure,div,unary,power,mp,mo,cop,ns,forbid,form,square,m3,p5,e4,?_⟩
        apply mod_five_exit ps pbig p5 non σpos above oddS
          (fun s ss no => trace_vertex rp ss base bal no)
        intro r t ts rbig lt r3 hit neutral ot
        have trap := interior_five_trap (hp t ts).1 (rbig.trans lt) ot
          ((Nat.add_comm t 1).trans (recovers t)) hit neutral r3
        exact ⟨trap.1,trap.2.2 a⟩
    · apply Or.inr
      refine (inA h₃ C₃ p).mpr ⟨px,above,clean ((le_max_right ..).trans (le_max_right ..)),res,odd,?_⟩
      obtain ⟨r,rs,rq,r3,qr,lower,count⟩ := branching_size
        (fun r hr => ⟨(hp r hr).1,low r hr⟩) ps qd (fun z hz => ⟨(fac z hz).1,(fac z hz).2.1⟩) product unary
      exact ⟨q,qs,big,pure,div,r,rs,rq,r3,qr,lower,count,
        interior_children_eq rp (fun z hz => (fac z hz).1),product,fac⟩
  have all : (S.filter (fun p =>
      (S.filter (fun q => 3<q ∧ d q=1 ∧ q∣1+p)).Nonempty ∧ ¬p∣2^a+1 ∧ ¬p∣σ ∧
      (∃ t∈S, p<t ∧ p∣1+t) ∧ ∀ r∈(∅ : Finset ℕ), ¬r∣1+p)) ⊆ P := by
    intro p hp'
    obtain ⟨ps,occ,non,fixed,edge,_⟩ := mem_filter.mp hp'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ps,non,fixed,edge⟩,occ⟩
  apply (card_le_card all).trans ((card_le_card cover).trans ?_)
  calc
    _ ≤ (((((range (σ+1)).card + (N H).card) + (A h₁ C₁).card) + (A h₂ C₂).card) + (A h₃ C₃).card) := by
      iterate 3 (apply (card_union_le ..).trans; apply Nat.add_le_add_right)
      exact card_union_le .. 
    _ ≤ _ := by
      rw [card_range]
      clear * - ca cb cc total
      omega



/-- The parent's finite sieve can be removed in both directions at a cost
depending only on c. This also checks that each residual bound is necessary. -/
theorem unsieved_count (parent : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1.H3)
    {c : ℕ} (hc : Odd c) (powerful : ∀ r∈c.primeFactors, 2≤c.factorization r) :
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let σ := ∏ v∈c.primeFactors,(1+v^c.factorization v)
      let u := ∏ v∈b.primeFactors,(1+v^b.factorization v)
      5≤a → 4≤S.card → S⊆Icc 3 u → (∀ p∈S,p.Prime ∧ ¬p∣b) →
      u*(∏ p∈S,(1+p))=(2*b)*(∏ p∈S,p) →
      (S.filter (fun p =>
        (S.filter (fun q => 3<q ∧ ordCompl[2](1+q)=1 ∧ q∣1+p)).Nonempty ∧
        ¬p∣2^a+1 ∧ ¬p∣σ ∧ ∃ t∈S, p<t ∧ p∣1+t)).card≤B := by
  classical
  obtain ⟨T,K,hT,bound⟩ := parent c hc powerful
  refine ⟨K+∑ r∈T,(c.factorization r+1),?_⟩
  intro a S b σ u ha hs range hp bal
  let occupied := fun p : ℕ =>
    (S.filter (fun q => 3<q ∧ ordCompl[2](1+q)=1 ∧ q∣1+p)).Nonempty
  let X := S.filter (fun p => occupied p ∧ ¬p∣2^a+1 ∧ ¬p∣σ ∧ ∃ t∈S, p<t ∧ p∣1+t)
  have u0 : u≠0 := (prod_pos (fun v _ => by omega) : 0<u).ne'
  apply (sieve_loss (X:=X) hc.pos.ne' u0 (fun r rs => (hp r rs).1)
    (filter_subset ..) hT bal).trans
  apply Nat.add_le_add_right
  apply (card_le_card ?_).trans (bound a S ha hs range hp bal)
  intro p hit
  obtain ⟨px,keep⟩ := mem_filter.mp hit
  obtain ⟨ps,occ,no,fixed,edge⟩ := mem_filter.mp px
  exact mem_filter.mpr ⟨ps,occ,no,fixed,edge,keep⟩

theorem converse (parent : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1.H3) :
    H1 ∧ H2 ∧ H3 := by
  classical
  refine ⟨?_,?_,?_⟩
  all_goals
    intro c hc powerful
    obtain ⟨B,bound⟩ := unsieved_count parent hc powerful
    refine ⟨0,B,?_⟩
    intro a S b σ u d j E up N X ha size bounds hp bal
    apply (card_le_card ?_).trans (bound a S ha size bounds hp bal)
    intro p hit
    obtain ⟨px,_,_,_,_,q,qs,big,pure,div,_⟩ := mem_filter.mp hit
    obtain ⟨ps,no,fixed,edge⟩ := mem_filter.mp px
    exact mem_filter.mpr ⟨ps,⟨q,mem_filter.mpr ⟨qs,big,pure,div⟩⟩,no,fixed,edge⟩


end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1

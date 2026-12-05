import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3
import Mathlib

/-!
On the 19423 branch, 3 and 5 already have suppliers. Neither a large simple
prime nor its shift is divisible by either of them.
If the cofactor of the only ordinary child lies in the subgroup generated
by 2 modulo 15, the residues can move only from 1 to 7 to 13. A constant
run must have residue 1 or 13. A multiplier can leave this subgroup only
through a repeated prime occurring to an odd power in the other coset.
-/
-- Credit: @romius
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3_H2_R2
open Finset
open scoped Classical

theorem residue_mul {x y : ℕ}
    (hx : x%15 ∈ ({1,2,4,8} : Finset ℕ)) (hy : y%15 ∈ ({1,2,4,8} : Finset ℕ)) :
    (x*y)%15 ∈ ({1,2,4,8} : Finset ℕ) := by
  rw [Nat.mul_mod]
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with h|h|h|h <;> rcases hy with g|g|g|g <;> rw [h,g] <;> decide

theorem residue_pow {x : ℕ} (hx : x%15 ∈ ({1,2,4,8} : Finset ℕ)) (e : ℕ) :
    (x^e)%15 ∈ ({1,2,4,8} : Finset ℕ) := by
  induction e with
  | zero => simp
  | succ e ih => rw [pow_succ]; exact residue_mul ih hx

theorem residue_cosets {x : ℕ} (h3 : ¬3 ∣ x) (h5 : ¬5 ∣ x) :
    x%15 ∈ ({1,2,4,8} : Finset ℕ) ∨ x%15 ∈ ({7,11,13,14} : Finset ℕ) := by
  simp only [mem_insert,mem_singleton]
  omega

theorem residue_square {x : ℕ} (h3 : ¬3 ∣ x) (h5 : ¬5 ∣ x) :
    (x^2)%15 ∈ ({1,2,4,8} : Finset ℕ) := by
  obtain pos|neg := residue_cosets h3 h5
  · exact residue_pow pos 2
  · simp only [mem_insert,mem_singleton] at neg
    rw [pow_two,Nat.mul_mod]
    rcases neg with hx|hx|hx|hx <;> rw [hx] <;> decide

theorem coset_witness {m : ℕ} (nz : m≠0) (h3 : ¬3 ∣ m) (h5 : ¬5 ∣ m)
    (out : m%15 ∉ ({1,2,4,8} : Finset ℕ)) :
    ∃ z ∈ m.primeFactors, z%15 ∈ ({7,11,13,14} : Finset ℕ) ∧ Odd (m.factorization z) := by
  classical
  by_contra no
  apply out
  have allFactors (z : ℕ) (hz : z ∈ m.primeFactors) :
      (z^m.factorization z)%15 ∈ ({1,2,4,8} : Finset ℕ) := by
    have zd := Nat.dvd_of_mem_primeFactors hz
    have z3 : ¬3 ∣ z := fun d => h3 (d.trans zd)
    have z5 : ¬5 ∣ z := fun d => h5 (d.trans zd)
    rcases residue_cosets z3 z5 with a|b
    · exact residue_pow a _
    · have even : Even (m.factorization z) := Nat.not_odd_iff_even.mp (fun odd => no ⟨z,hz,b,odd⟩)
      obtain ⟨u,hu⟩ := even
      rw [hu,←two_mul, pow_mul]
      exact residue_pow (residue_square z3 z5) u
  have product (T : Finset ℕ) (hT : T ⊆ m.primeFactors) :
      (∏ z ∈ T, z^m.factorization z)%15 ∈ ({1,2,4,8} : Finset ℕ) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert z T hz ih =>
      rw [prod_insert hz]
      exact residue_mul (allFactors z (hT (mem_insert_self ..))) (ih (fun w hw => hT (mem_insert_of_mem hw)))
  have eq : (∏ z ∈ m.primeFactors, z^m.factorization z)=m := Nat.prod_factorization_pow_eq_self nz
  exact eq ▸ product _ (Subset.rfl)

theorem four_edges {c p m : ℕ} (eq : p+1=c*m)
    (cs : c%15 ∈ ({1,7,13} : Finset ℕ)) (ps : p%15 ∈ ({1,7,13} : Finset ℕ))
    (ms : m%15 ∈ ({1,2,4,8} : Finset ℕ)) :
    (c%15=1 ∧ p%15=1 ∧ m%15=2) ∨ (c%15=1 ∧ p%15=7 ∧ m%15=8) ∨
    (c%15=7 ∧ p%15=13 ∧ m%15=2) ∨ (c%15=13 ∧ p%15=13 ∧ m%15=8) := by
  have mod := congrArg (· % 15) eq
  rw [Nat.add_mod,Nat.mul_mod] at mod
  simp only [mem_insert,mem_singleton] at cs ps ms
  rcases cs with c0|c0|c0 <;> rcases ps with p0|p0|p0 <;> rcases ms with m0|m0|m0|m0 <;>
    simp [c0,p0,m0] at mod ⊢

theorem exceptional_residues {c p m : ℕ} (eq : p+1=c*m)
    (cs : c%15 ∈ ({1,7,13} : Finset ℕ)) (ps : p%15 ∈ ({1,7,13} : Finset ℕ))
    (bad : m%15 ∉ ({1,2,4,8} : Finset ℕ)) : m%15=11 ∨ m%15=14 := by
  have mod := congrArg (· % 15) eq
  rw [Nat.add_mod,Nat.mul_mod] at mod
  simp only [mem_insert,mem_singleton] at cs ps bad
  rcases cs with c0|c0|c0 <;> rcases ps with p0|p0|p0 <;>
    rw [c0,p0] at mod <;> omega

/-- There are at most two changes even when the multipliers vary from step to step. -/
theorem number_of_changes (v m : ℕ → ℕ) (k : ℕ)
    (states : ∀ i ≤ k, v i%15 ∈ ({1,7,13} : Finset ℕ))
    (steps : ∀ i < k, v (i+1)+1 = v i*m i ∧ m i%15 ∈ ({1,2,4,8} : Finset ℕ)) :
    let changes := ((range k).filter (fun i => v i%15 ≠ v (i+1)%15)).card
    6*changes+v 0%15 = v k%15 ∧ changes≤2 := by
  classical
  let change := fun i => v i%15 ≠ v (i+1)%15
  have along (n : ℕ) (hn : n≤k) : 6*Nat.count change n+v 0%15=v n%15 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have before := ih (Nat.le_of_lt hn)
      obtain ⟨eq,good⟩ := steps n hn
      have shapes := four_edges eq (states n (Nat.le_of_lt hn)) (states (n+1) hn) good
      rw [Nat.count_succ]
      by_cases d : change n
      · rw [if_pos d,Nat.mul_add]
        change v n%15 ≠ v (n+1)%15 at d
        omega
      · rw [if_neg d]
        change ¬v n%15 ≠ v (n+1)%15 at d
        omega
  have total := along k le_rfl
  rw [Nat.count_eq_card_filter_range] at total
  dsimp only [change] at total
  exact ⟨total,by omega⟩

theorem dyadic_phase_exponents {j : ℕ} :
    (((2:ℕ)^j)%15=2 ↔ j%4=1) ∧ (((2:ℕ)^j)%15=8 ↔ j%4=3) := by
  have power (u : ℕ) : (16^u)%15=1 := by
    induction u with
    | zero => decide
    | succ u ih => rw [pow_succ,Nat.mul_mod,ih]
  have eq : 2^j = 2^(j%4)*16^(j/4) := by
    calc 2^j = 2^(j%4+4*(j/4)) := by rw [Nat.mod_add_div]
         _ = _ := by rw [pow_add,pow_mul]; rfl
  rw [eq,Nat.mul_mod,power,mul_one,Nat.mod_mod]
  have h := Nat.mod_lt j (by decide : 0<4)
  interval_cases j%4 <;> decide

/-- An injective downward step gives at most one starting vertex for each
endpoint and each first hitting time. Injectivity is needed only inside U. -/
theorem count_by_endpoints (U A : Finset ℕ) (down : ℕ → ℕ) (D : ℕ)
    (unique : Set.InjOn down (U : Set ℕ))
    (cover : ∀ p ∈ U, ∃ j ≤ D, (∀ i < j, (down^[i]) p ∈ U) ∧ (down^[j]) p ∈ A) :
    U.card ≤ (D+1)*A.card := by
  classical
  have inject (j : ℕ) {p q : ℕ} (pu : ∀ i < j, (down^[i]) p ∈ U)
      (qu : ∀ i < j, (down^[i]) q ∈ U) (equal : (down^[j]) p = (down^[j]) q) : p=q := by
    induction j generalizing p q with
    | zero => exact equal
    | succ j ih =>
      apply unique (pu 0 (Nat.succ_pos _)) (qu 0 (Nat.succ_pos _))
      apply ih (p:=down p) (q:=down q)
      · intro i hi
        simpa only [Function.iterate_succ_apply] using pu (i+1) (by omega)
      · intro i hi
        simpa only [Function.iterate_succ_apply] using qu (i+1) (by omega)
      · simpa only [Function.iterate_succ_apply] using equal
  let layer := fun j : ℕ => U.filter (fun p => (∀ i < j, (down^[i]) p ∈ U) ∧ (down^[j]) p ∈ A)
  have cap (j : ℕ) : (layer j).card ≤ A.card := by
    apply card_le_card_of_injOn (down^[j])
    · intro p hp
      exact (mem_filter.mp hp).2.2
    · intro p hp q hq same
      exact inject j (mem_filter.mp hp).2.1 (mem_filter.mp hq).2.1 same
  have sub : U ⊆ (range (D+1)).biUnion layer := by
    intro p hp
    obtain ⟨j,hj,within,last⟩ := cover p hp
    exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),mem_filter.mpr ⟨hp,within,last⟩⟩
  calc U.card ≤ ((range (D+1)).biUnion layer).card := card_le_card sub
       _ ≤ ∑ j ∈ range (D+1), (layer j).card := card_biUnion_le
       _ ≤ ∑ _j ∈ range (D+1), A.card := sum_le_sum (fun j _ => cap j)
       _ = (D+1)*A.card := by simp

/-- The residues decrease along the downward walk. Three blocks of length L
would force an entire block into one of the two constant residue classes. -/
theorem phase_capacity (U A : Finset ℕ) (down : ℕ → ℕ) {L : ℕ} (positive : 0<L)
    (unique : Set.InjOn down (U : Set ℕ))
    (states : ∀ p ∈ U, p%15 ∈ ({1,7,13} : Finset ℕ))
    (step : ∀ p ∈ U, p ∉ A → down p ∈ U ∧ (down p)%15 ≤ p%15 ∧
      ((down p)%15=p%15 → p%15=1 ∨ p%15=13))
    (short : ∀ (v : ℕ → ℕ) (k t : ℕ), (t=1 ∨ t=13) →
      (∀ i ≤ k, v i ∈ U ∧ v i%15=t) →
      (∀ i < k, v (i+1)=down (v i) ∧ v i∉A) → k<L) :
    U.card ≤ (3*L+1)*A.card := by
  classical
  apply count_by_endpoints U A down (3*L) unique
  intro p hp
  by_contra no
  let v := fun i : ℕ => (down^[i]) p
  have next (i : ℕ) : v (i+1)=down (v i) := Function.iterate_succ_apply' down i p
  have stay (i : ℕ) (hi : i≤3*L) : v i∈U ∧ v i∉A := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have inside : v i ∈ U := by
        cases i with
        | zero => exact hp
        | succ j =>
          obtain ⟨mem,na⟩ := ih j (by omega) (by omega)
          rw [next]
          exact (step _ mem na).1
      exact ⟨inside, fun ha => no ⟨i,hi,(fun j hj => (ih j hj (by omega)).1),ha⟩⟩
  have noninc (u t : ℕ) (ut : u≤t) (endBound : t≤3*L) : v t%15 ≤ v u%15 := by
    induction t,ut using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      obtain ⟨mem,na⟩ := stay j (by omega)
      rw [next]
      exact (step _ mem na).2.1.trans (ih (by omega))
  have block : ∃ s : ℕ, s+L≤3*L ∧ v (s+L)%15 = v s%15 := by
    have a := noninc 0 L (by omega) (by omega)
    have b := noninc L (2*L) (by omega) (by omega)
    have c := noninc (2*L) (3*L) (by omega) (by omega)
    have vals (i : ℕ) (hi : i≤3*L) : v i%15=1 ∨ v i%15=7 ∨ v i%15=13 := by
      simpa only [mem_insert,mem_singleton] using states _ (stay i hi).1
    by_cases x : v L%15=v 0%15
    · exact ⟨0,by omega,by simpa using x⟩
    by_cases y : v (2*L)%15=v L%15
    · exact ⟨L,by omega,by simpa [two_mul] using y⟩
    refine ⟨2*L,by omega,?_⟩
    rw [show 2*L+L=3*L by omega]
    have h0 := vals 0 (by omega)
    have h1 := vals L (by omega)
    have h2 := vals (2*L) (by omega)
    have h3 := vals (3*L) (by omega)
    omega
  obtain ⟨s,sl,ends⟩ := block
  have constant (i : ℕ) (hi : i≤L) : v (s+i)%15=v s%15 := by
    have lo := noninc s (s+i) (by omega) (by omega)
    have up := noninc (s+i) (s+L) (by omega) sl
    omega
  obtain ⟨mem,na⟩ := stay s (by omega)
  have eq := constant 1 positive
  rw [next s] at eq
  have col := (step _ mem na).2.2 eq
  exact (Nat.lt_irrefl L) (short (fun i => v (s+i)) L (v s%15) col
    (fun i hi => ⟨(stay _ (by omega)).1,constant i hi⟩)
    (fun i hi => ⟨by simpa only [Nat.add_assoc] using next (s+i),(stay _ (by omega)).2⟩))

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7)

set_option maxHeartbeats 1500000 in
/-- The seven occupied small primes have fixed suppliers. Only three of the
listed small ordinary primes can still be children of an outside vertex. -/
theorem outside_structure {n X : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n) (lb : ∀ z ∈ S, 25000≤z) (h2 : 2 ∣ n)
    (h5 : 5∣n) (h19 : 19∣n) (h223 : 223∣n) (h607 : 607∣n) (h3967 : 3967∣n)
    (h7933 : 7933∣n) (h19423 : 19423∣n)
    (small : ∀ q : ℕ, q.Prime → q∣n → ¬q^2∣n → q<49468 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607 ∨ q=3967 ∨ q=7933 ∨ q=19423) :
    let child := fun p : ℕ => (p+1).primeFactors.filter (fun c => c≠2 ∧ c∉S)
    let U := n.primeFactors.filter (fun p => 49468≤p ∧ n.factorization p=1 ∧ p<X ∧ (child p).card=1)
    ∃ down : ℕ → ℕ, Set.InjOn down (U : Set ℕ) ∧
      (∀ p ∈ U, down p ∈ child p ∧ p+1=down p*((p+1)/down p)) ∧
      (∀ p ∈ U, p%15 ∈ ({1,7,13} : Finset ℕ)) ∧
      (∀ p ∈ U, down p<49468 → down p ∈ ({223,7933,19423} : Finset ℕ)) ∧
      (∀ p ∈ U, ((p+1)/down p)%15 ∉ ({1,2,4,8} : Finset ℕ) →
        ∃ z ∈ S, z%15 ∈ ({7,11,13,14} : Finset ℕ) ∧ Odd (((p+1)/down p).factorization z)) := by
  classical
  intro child U
  obtain ⟨K,K',P,pP,hK,_,_,bal,hP⟩ := setup7 hn hS h2
  obtain ⟨closed,_,oneSource,_,_,noSquare,_,_⟩ := facts pP hK bal
  have inP (p : ℕ) (hp : p∈U) : p∈P := by
    obtain ⟨pf,large,exp,_,_⟩ := mem_filter.mp hp
    obtain ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp pf
    refine (hP p).mpr ⟨pp,(lt_of_lt_of_le (by decide : 2<49468) large).ne',pn,?_⟩
    intro ps
    have ge := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp ((hS p).mp ps).2.2
    rw [exp] at ge
    exact (by decide : ¬2≤1) ge
  have smallP (q : ℕ) (pp : q.Prime) (ne : q≠2) (qd : q∣n) (lt : q<25000) : q∈P :=
    (hP q).mpr ⟨pp,ne,qd,fun qs => (Nat.not_le_of_gt lt) (lb q qs)⟩
  let occupied : Finset ℕ := {3,5,7,19,31,607,3967}
  have used (q : ℕ) (hq : q∈occupied) : ∃ t ∈ P, t<49468 ∧ q∣t+1 := by
    simp only [occupied,mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨5,smallP _ (by norm_num) (by decide) h5 (by decide),by decide,by decide⟩
    · exact ⟨19,smallP _ (by norm_num) (by decide) h19 (by decide),by decide,by decide⟩
    · exact ⟨223,smallP _ (by norm_num) (by decide) h223 (by decide),by decide,by decide⟩
    · exact ⟨607,smallP _ (by norm_num) (by decide) h607 (by decide),by decide,by decide⟩
    · exact ⟨3967,smallP _ (by norm_num) (by decide) h3967 (by decide),by decide,by decide⟩
    · exact ⟨19423,smallP _ (by norm_num) (by decide) h19423 (by decide),by decide,by decide⟩
    · exact ⟨7933,smallP _ (by norm_num) (by decide) h7933 (by decide),by decide,by decide⟩
  have unavailable (p : ℕ) (hp : p∈U) (q : ℕ) (hq : q∈occupied) : ¬q ∣ p+1 := by
    intro hd
    obtain ⟨t,tm,low,td⟩ := used q hq
    have props : ∀ z ∈ occupied, z.Prime ∧ z≠2 ∧ z<25000 := by
      intro z hz
      simp only [occupied,mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
    obtain ⟨qp,q2,ql⟩ := props q hq
    have eq := oneSource q qp q2 (fun zs => (Nat.not_le_of_gt ql) (lb q zs)) p (inP p hp) t tm hd td
    have large := (mem_filter.mp hp).2.1
    exact (Nat.not_lt_of_ge large) (eq ▸ low)
  have residues (p : ℕ) (hp : p∈U) : p%15 ∈ ({1,7,13} : Finset ℕ) := by
    have pp := (pP p (inP p hp)).1
    have large := (mem_filter.mp hp).2.1
    have h3 : ¬3∣p := fun d => (show (3:ℕ)≠p by clear * - large; omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d)
    have h5' : ¬5∣p := fun d => (show (5:ℕ)≠p by clear * - large; omega) ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pp).mp d)
    have n3 := unavailable p hp 3 (by decide)
    have n5 := unavailable p hp 5 (by decide)
    simp only [mem_insert,mem_singleton]
    clear * - h3 h5' n3 n5
    omega
  have chooseChild (p : ℕ) (hp : p∈U) : ∃ c, c∈child p := by
    have card := (mem_filter.mp hp).2.2.2.2
    exact card_pos.mp (show 0<(child p).card by rw [card]; decide)
  choose! down dm using chooseChild
  have eq (p : ℕ) (hp : p∈U) : p+1=down p*((p+1)/down p) :=
    (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors (mem_filter.mp (dm p hp)).1)).symm
  refine ⟨down,?_,(fun p hp => ⟨dm p hp,eq p hp⟩),residues,?_,?_⟩
  · intro p hp q hq same
    obtain ⟨pf,ne,ns⟩ := mem_filter.mp (dm p hp)
    have cq := Nat.dvd_of_mem_primeFactors (mem_filter.mp (dm q hq)).1
    rw [←same] at cq
    exact oneSource _ (Nat.prime_of_mem_primeFactors pf) ne ns p (inP p hp) q (inP q hq)
      (Nat.dvd_of_mem_primeFactors pf) cq
  · intro p hp lt
    obtain ⟨pf,ne,ns⟩ := mem_filter.mp (dm p hp)
    have prime := Nat.prime_of_mem_primeFactors pf
    have cd := Nat.dvd_of_mem_primeFactors pf
    have cp := closed _ prime ne ns p (inP p hp) cd
    have listed := small _ prime ((hP _).mp cp).2.2.1 (fun sq => ns ((hS _).mpr ⟨prime,ne,sq⟩)) lt
    have free : down p ∉ occupied := fun occ => unavailable _ hp _ occ cd
    simp only [occupied,mem_insert,mem_singleton] at free
    simp only [mem_insert,mem_singleton]
    clear * - free ne listed
    omega
  · intro p hp out
    let m := (p+1)/down p
    have meq : p+1=down p*m := eq p hp
    have nz : m≠0 := by intro z; simp [z] at meq
    have lift (z : ℕ) (zd : z∣m) : z∣p+1 := meq ▸ zd.mul_left _
    obtain ⟨z,zm,bad,odd⟩ := coset_witness nz
      (fun d => unavailable p hp 3 (by decide) (lift _ d))
      (fun d => unavailable p hp 5 (by decide) (lift _ d)) out
    refine ⟨z,?_,bad,odd⟩
    by_contra zs
    have zp := Nat.prime_of_mem_primeFactors zm
    have zd := Nat.dvd_of_mem_primeFactors zm
    have z2 : z≠2 := by rintro rfl; exact (by decide : 2%15 ∉ ({7,11,13,14} : Finset ℕ)) bad
    have zc : z ∈ child p := mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨zp,lift z zd,Nat.succ_ne_zero p⟩,z2,zs⟩
    have card := (mem_filter.mp hp).2.2.2.2
    have equal := card_le_one.mp card.le z zc (down p) (dm p hp)
    have square : z*z ∣ p+1 := by
      rw [meq,←equal]
      exact Nat.mul_dvd_mul_left z zd
    exact noSquare z zp z2 zs p (inP p hp) square

/-- Count entries with a large child outside the set of one-child vertices. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    let child := fun p : ℕ => (p+1).primeFactors.filter (fun c => c≠2 ∧ c∉S)
    let U := n.primeFactors.filter (fun p => 49468≤p ∧ n.factorization p=1 ∧ p<(a+2)^2 ∧ (child p).card=1)
    (U.filter (fun p => ∃ c ∈ child p, 49468≤c ∧ c∉U)).card ≤ A

/-- Count edges that can leave the subgroup generated by 2 modulo 15. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    let child := fun p : ℕ => (p+1).primeFactors.filter (fun c => c≠2 ∧ c∉S)
    let U := n.primeFactors.filter (fun p => 49468≤p ∧ n.factorization p=1 ∧ p<(a+2)^2 ∧ (child p).card=1)
    (U.filter (fun p => ∃ c ∈ child p, c∈U ∧
      (((p+1)/c)%15=11 ∨ ((p+1)/c)%15=14) ∧ ∃ z ∈ S,
        z%15 ∈ ({7,11,13,14} : Finset ℕ) ∧ Odd (((p+1)/c).factorization z))).card ≤ A

/-- Bound the length of a single residue-1 chain of multipliers congruent to 2. -/
def H3 : Prop := ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    let child := fun p : ℕ => (p+1).primeFactors.filter (fun c => c≠2 ∧ c∉S)
    let U := n.primeFactors.filter (fun p => 49468≤p ∧ n.factorization p=1 ∧ p<(a+2)^2 ∧ (child p).card=1)
    ∀ (v : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, v i∈U ∧ v i%15=1) →
      (∀ i < k, v (i+1)∈child (v i) ∧ ((v i+1)/v (i+1))%15=2) → k≤A

/-- Bound the length of a single residue-13 chain of multipliers congruent to 8. -/
def H4 : Prop := ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    let child := fun p : ℕ => (p+1).primeFactors.filter (fun c => c≠2 ∧ c∉S)
    let U := n.primeFactors.filter (fun p => 49468≤p ∧ n.factorization p=1 ∧ p<(a+2)^2 ∧ (child p).card=1)
    ∀ (v : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, v i∈U ∧ v i%15=13) →
      (∀ i < k, v (i+1)∈child (v i) ∧ ((v i+1)/v (i+1))%15=8) → k≤A

theorem descending_path_size (U : Finset ℕ) (v : ℕ → ℕ) (k : ℕ)
    (inside : ∀ i ≤ k, v i∈U) (down : ∀ i < k, v (i+1)<v i) : k ≤ U.card := by
  have anti : StrictAntiOn v (Set.Iic k) := by
    apply strictAntiOn_Iic_of_succ_lt
    exact down
  rw [←card_range k]
  apply card_le_card_of_injOn v
  · intro i hi
    exact inside i (Nat.le_of_lt (mem_range.mp hi))
  · intro i hi j hj eq
    exact anti.injOn (Nat.le_of_lt (mem_range.mp hi)) (Nat.le_of_lt (mem_range.mp hj)) eq

/-- All four residual bounds also follow from the assigned bound. -/
theorem necessary (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3.H2) : H1 ∧ H2 ∧ H3 ∧ H4 := by
  classical
  obtain ⟨A,ha⟩ := parent
  refine ⟨⟨A,?_⟩,⟨A,?_⟩,⟨A,?_⟩,⟨A,?_⟩⟩
  all_goals
    intro n a hn ns S hs admissible product four h3 h5 h7 h19 universal h16 hmod h31 h223 h607 h3967 low thin lb h8191 h7933 h19423 small child U
    have bound : U.card ≤ A := ha n hn ns S hs admissible product four h3 h5 h7 h19 universal h16 hmod h31 h223 h607 h3967 low thin lb h8191 h7933 h19423 small
  · exact (card_filter_le ..).trans bound
  · exact (card_filter_le ..).trans bound
  all_goals
    intro v k region edge
    apply (descending_path_size U v k (fun i hi => (region i hi).1) ?_).trans bound
    intro i hi
    have upper := (region i (Nat.le_of_lt hi)).1
    have lower := (region (i+1) hi).1
    obtain ⟨up,big,_,_,_⟩ := mem_filter.mp upper
    obtain ⟨lo,large,_,_,_⟩ := mem_filter.mp lower
    have dvd := Nat.dvd_of_mem_primeFactors (mem_filter.mp (edge i hi).1).1
    have dbl := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le
      (Nat.prime_of_mem_primeFactors lo) ((lt_of_lt_of_le (by decide : 2<49468) large).ne')
      (Nat.prime_of_mem_primeFactors up) ((lt_of_lt_of_le (by decide : 2<49468) big).ne') dvd
    clear * - dbl large
    omega

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3.H2 := by
  classical
  rintro ⟨B,boundary⟩ ⟨C,marked⟩ ⟨D,first⟩ ⟨E,last⟩
  let L := max D E+1
  refine ⟨(3*L+1)*(3+B+C),?_⟩
  intro n hn ns S hs admissible product four h3 h5 h7 h19 universal h16 hmod h31 h223 h607 h3967 low thin lb h8191 h7933 h19423 small
  let a := padicValNat 2 n
  let child := fun p : ℕ => (p+1).primeFactors.filter (fun c => c≠2 ∧ c∉S)
  let U := n.primeFactors.filter (fun p => 49468≤p ∧ n.factorization p=1 ∧ p<(a+2)^2 ∧ (child p).card=1)
  let F := U.filter (fun p => ∃ c ∈ child p, 49468≤c ∧ c∉U)
  let Z := U.filter (fun p => ∃ c ∈ child p, c∈U ∧
    (((p+1)/c)%15=11 ∨ ((p+1)/c)%15=14) ∧ ∃ z ∈ S, z%15 ∈ ({7,11,13,14} : Finset ℕ) ∧
    Odd (((p+1)/c).factorization z))
  have fb : F.card≤B := boundary n hn ns S hs admissible product four h3 h5 h7 h19 universal h16 hmod h31 h223 h607 h3967 low thin lb h8191 h7933 h19423 small
  have zb : Z.card≤C := marked n hn ns S hs admissible product four h3 h5 h7 h19 universal h16 hmod h31 h223 h607 h3967 low thin lb h8191 h7933 h19423 small
  have firstBound := first n hn ns S hs admissible product four h3 h5 h7 h19 universal h16 hmod h31 h223 h607 h3967 low thin lb h8191 h7933 h19423 small
  have lastBound := last n hn ns S hs admissible product four h3 h5 h7 h19 universal h16 hmod h31 h223 h607 h3967 low thin lb h8191 h7933 h19423 small
  have h2 : 2 ∣ n := by
    have exp : 1≤n.factorization 2 := by rw [Nat.factorization_def n Nat.prime_two]; exact (by decide : 1≤48).trans low
    simpa only [pow_one] using (Nat.prime_two.pow_dvd_iff_le_factorization hn.2.ne').mpr exp
  obtain ⟨down,unique,childEdge,states,smallChild,witness⟩ :=
    outside_structure (X:=(a+2)^2) hn hs lb h2 h5 h19 h223 h607 h3967 h7933 h19423 small
  let lowChild := U.filter (fun p => down p<49468)
  let stops := (lowChild ∪ F) ∪ Z
  have lowCard : lowChild.card ≤ 3 := by
    have cap : lowChild.card ≤ ({223,7933,19423} : Finset ℕ).card := by
      apply card_le_card_of_injOn down
      · intro p hp
        exact smallChild p (mem_filter.mp hp).1 (mem_filter.mp hp).2
      · intro p hp q hq eq
        exact unique (mem_filter.mp hp).1 (mem_filter.mp hq).1 eq
    exact cap.trans (by decide)
  have size : stops.card ≤ 3+B+C := (card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add lowCard fb)) zb)
  have chart (p : ℕ) (hp : p∈U) (walk : p∉stops) :
      down p∈U ∧
      (((down p)%15=1 ∧ p%15=1 ∧ ((p+1)/down p)%15=2) ∨
       ((down p)%15=1 ∧ p%15=7 ∧ ((p+1)/down p)%15=8) ∨
       ((down p)%15=7 ∧ p%15=13 ∧ ((p+1)/down p)%15=2) ∨
       ((down p)%15=13 ∧ p%15=13 ∧ ((p+1)/down p)%15=8)) := by
    obtain ⟨hc,eq⟩ := childEdge p hp
    have big : 49468≤down p := Nat.le_of_not_gt fun lt => walk
      (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,lt⟩)))
    have du : down p∈U := by
      by_contra no
      exact walk (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,down p,hc,big,no⟩)))
    have good : ((p+1)/down p)%15 ∈ ({1,2,4,8} : Finset ℕ) := by
      by_contra bad
      obtain ⟨z,zs,coset,odd⟩ := witness p hp bad
      have residues := exceptional_residues eq (states _ du) (states p hp) bad
      exact walk (mem_union_right _ (mem_filter.mpr ⟨hp,down p,hc,du,residues,z,zs,coset,odd⟩))
    exact ⟨du,four_edges eq (states _ du) (states p hp) good⟩
  apply (phase_capacity U stops down (L:=L) (Nat.succ_pos _) unique states ?_ ?_).trans
    (Nat.mul_le_mul_left (3*L+1) size)
  · intro p hp run
    obtain ⟨du,types⟩ := chart p hp run
    refine ⟨du,?_⟩
    clear * - types
    omega
  · intro v k t color region edge
    have counted (i : ℕ) (hi : i<k) : v (i+1) ∈ child (v i) ∧
        ((t=1 → ((v i+1)/v (i+1))%15=2) ∧ (t=13 → ((v i+1)/v (i+1))%15=8)) := by
      obtain ⟨en,walk⟩ := edge i hi
      have curr := region i (Nat.le_of_lt hi)
      have after := region (i+1) hi
      have types := (chart _ curr.1 walk).2
      rw [en] at after ⊢
      refine ⟨(childEdge _ curr.1).1,?_⟩
      obtain ⟨_,here⟩ := curr
      obtain ⟨_,there⟩ := after
      clear * - types here there
      omega
    rcases color with rfl | rfl
    · have h := firstBound v k region (fun i hi => ⟨(counted i hi).1,(counted i hi).2.1 rfl⟩)
      exact h.trans_lt (Nat.lt_succ_of_le (le_max_left D E))
    · have h := lastBound v k region (fun i hi => ⟨(counted i hi).1,(counted i hi).2.2 rfl⟩)
      exact h.trans_lt (Nat.lt_succ_of_le (le_max_right D E))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3_H2_R2

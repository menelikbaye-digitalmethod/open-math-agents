import OMAStatements.S_oeis_a378722

namespace OMA.S_oeis_a378722
open UniqueFactorizationMonoid

theorem a0 : a 0=1 := rfl
theorem a_step (n : ℕ) : a (n+1)=next (modulus (a n)) (history n) := rfl
theorem modpos (x : ℕ) : 0 < modulus x := Nat.radical_pos _
theorem moddvd (x : ℕ) : modulus x ∣ x :=
  dvd_trans radical_dvd_self (Nat.div_dvd_of_dvd (Nat.minFac_dvd _))
theorem modsq (x : ℕ) : Squarefree (modulus x) := squarefree_radical
theorem mod_prime {p : ℕ} (hp : p.Prime) : modulus p=1 := by
  simp [modulus,hp.minFac_eq,Nat.div_self hp.pos]

theorem history_mem (n y : ℕ) : y∈history n ↔ ∃ i≤n,a i=y := by
  induction n with
  | zero => simp [history,a0,eq_comm]
  | succ n ih =>
    change y∈a (n+1)::history n ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (e|⟨i,hi,e⟩)
      · exact ⟨n+1,le_rfl,e.symm⟩
      · exact ⟨i,by omega,e⟩
    · rintro ⟨i,hi,e⟩
      rcases eq_or_lt_of_le hi with rfl | hlt
      · exact Or.inl e.symm
      · exact Or.inr ⟨i,by omega,e⟩

theorem eligible (n : ℕ) :
    0<a (n+1) ∧ modulus (a n) ∣ a (n+1) ∧ a (n+1)∉history n := by
  let h := history n
  let d := modulus (a n)
  have dp : 0<d := modpos _
  have big : h.sum < (h.sum+1)*d := lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ dp)
  have memBound (y : ℕ) (hy : y∈h) : y≤h.sum := List.single_le_sum (fun z _ => Nat.zero_le z) y hy
  have ok : ({y : ℕ | 0<y ∧ d∣y ∧ y∉h} : Set ℕ).Nonempty := by
    exact ⟨(h.sum+1)*d,by omega,dvd_mul_left _ _,fun hy=>by have hh := memBound _ hy; omega⟩
  exact Nat.sInf_mem ok

theorem minimal {n y : ℕ} (hy : 0<y) (hd : modulus (a n) ∣ y) (old : y∉history n) :
    a (n+1) ≤ y := Nat.sInf_le ⟨hy,hd,old⟩

theorem apos (n : ℕ) : 0<a n := by cases n with | zero => decide +revert | succ n => exact (eligible n).1

theorem distinct : Function.Injective a := by
  intro i j e
  wlog h : i≤j generalizing i j with IH
  · exact (IH e.symm (by omega)).symm
  rcases eq_or_lt_of_le h with h|h
  · exact h
  · cases j with
    | zero => omega
    | succ j =>
      exact False.elim ((eligible j).2.2 ((history_mem _ _).2 ⟨i,by omega,e⟩))

theorem usedSmaller {n y : ℕ} (hy : 0<y) (hd : modulus (a n)∣y) (hlt : y<a (n+1)) :
    ∃ i≤n, a i=y := by
  by_contra hc
  have hh := minimal hy hd (fun h => hc ((history_mem _ _).1 h))
  omega

theorem unboundedA (M : ℕ) : ∃ n, M<a n := by
  by_contra! h
  exact (Set.infinite_range_of_injective distinct) ((Set.finite_le_nat M).subset (by
    rintro _ ⟨i,rfl⟩; exact h i))

end OMA.S_oeis_a378722

namespace OMA.S_oeis_a378722

def firstAt (p n : ℕ) : Prop := p∣a n ∧ ∀ j<n, ¬p∣a j

theorem firstBefore {p n : ℕ} (h : p∣a n) : ∃ i≤n, firstAt p i := by
  classical
  let e : ∃ i,p∣a i := ⟨n,h⟩
  exact ⟨Nat.find e,Nat.find_min' e h,Nat.find_spec e,fun j hj=>Nat.find_min e hj⟩

theorem firstBase {p i : ℕ} (hp : p.Prime) (hi : firstAt p i) :
    ∃ n, i=n+1 ∧ a i=modulus (a n)*p ∧ ¬p∣modulus (a n) := by
  cases i with
  | zero => exact False.elim (hp.not_dvd_one (a0 ▸ hi.1))
  | succ n =>
    let d := modulus (a n)
    have nd : ¬p∣d := fun h => hi.2 n (by omega) (dvd_trans h (moddvd _))
    have unused : d*p∉history n := by
      intro hm
      obtain ⟨t,ht,eq⟩ := (history_mem _ _).1 hm
      exact hi.2 t (by omega) (eq ▸ dvd_mul_left p d)
    have le := minimal (Nat.mul_pos (modpos _) hp.pos) (dvd_mul_right d p) unused
    have dv := (hp.coprime_iff_not_dvd.2 nd).symm.mul_dvd_of_dvd_of_dvd (eligible n).2.1 hi.1
    exact ⟨n,rfl,le.antisymm (Nat.le_of_dvd (apos _) dv),nd⟩

theorem smaller_touched {q p i : ℕ} (hq : q.Prime) (hp : p.Prime) (lt : q<p) (hi : firstAt p i) :
    ∃ t < i, q∣a t := by
  obtain ⟨n,rfl,eq,_⟩ := firstBase hp hi
  let d := modulus (a n)
  have low : d*q<a (n+1) := by rw [eq]; exact Nat.mul_lt_mul_of_pos_left lt (modpos _)
  obtain ⟨t,ht,e⟩ := usedSmaller (Nat.mul_pos (modpos _) hq.pos) (dvd_mul_right d q) low
  exact ⟨t,by omega,e ▸ dvd_mul_left q d⟩

theorem support_before {p i d : ℕ} (hp : p.Prime) (hi : firstAt p i) (ht : d.Prime)
    (h : ∃ t < i,d∣a t) : d<p := by
  obtain ⟨t,htime,hd⟩ := h
  rcases lt_trichotomy d p with h | rfl | h
  · exact h
  · exact (hi.2 t htime hd).elim
  · obtain ⟨j,hj,first⟩ := firstBefore hd
    obtain ⟨z,hz,bad⟩ := smaller_touched hp ht h first
    exact (hi.2 z (by omega) bad).elim

theorem prime_touch (p : ℕ) (hp : p.Prime) : ∃ i,firstAt p i := by
  classical
  by_contra hn
  have never (n : ℕ) : ¬p∣a n := by
    intro h
    obtain ⟨i,_,hh⟩ := firstBefore h
    exact hn ⟨i,hh⟩
  have divBound {q i : ℕ} (hq : q.Prime) (hd : q∣a i) : q<p := by
    rcases lt_trichotomy q p with h|rfl|h
    · exact h
    · exact (never i hd).elim
    · obtain ⟨j,_,first⟩ := firstBefore hd
      obtain ⟨z,_,hz⟩ := smaller_touched hp hq h first
      exact (never z hz).elim
  have fac (i : ℕ) : modulus (a i) ∣ p.factorial := by
    apply (Nat.radical_dvd_iff (Nat.factorial_ne_zero p)).2
    intro q hq
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.1 hq
    have lt := divBound prime (dvd_trans dv (Nat.div_dvd_of_dvd (Nat.minFac_dvd _)))
    exact Nat.mem_primeFactors.2 ⟨prime,Nat.dvd_factorial prime.pos lt.le,Nat.factorial_ne_zero _⟩
  obtain ⟨i,hi⟩ := unboundedA (p*p.factorial)
  cases i with
  | zero => rw [a0] at hi; have h := Nat.le_mul_of_pos_right p (Nat.factorial_pos p); have hh := hp.two_le; omega
  | succ n =>
    have unused : p*p.factorial∉history n := by
      intro hm
      obtain ⟨t,_,e⟩ := (history_mem _ _).1 hm
      exact never t (e ▸ dvd_mul_right p _)
    have hb := minimal (Nat.mul_pos hp.pos (Nat.factorial_pos _))
                                      (dvd_trans (fac n) (dvd_mul_left _ p)) unused
    omega

end OMA.S_oeis_a378722

namespace OMA.S_oeis_a378722

theorem descend (p : ℕ) (hp : p.Prime) (k i : ℕ) (hk : 0<k) (e : a i=k*p)
    (sq : Squarefree (k*p)) (below : ∀ q, q.Prime → q∣k → q<p)
    (low : ∀ j < i, p∣a j → k*p≤a j) :
    ∃ h, i≤h ∧ a h=p ∧ ∀ j, i≤j → j≤h → a j∣a i := by
  induction k using Nat.strong_induction_on generalizing i with
  | h k ih =>
    by_cases ek : k=1
    · exact ⟨i,le_rfl,by simpa [ek] using e,by intro j hj hh; obtain rfl := le_antisymm hh hj; rfl⟩
    let y := k*p
    let d := y.minFac
    have y2 : y≠1 := by have h := hp.two_le; dsimp [y]; nlinarith
    have dp : d.Prime := Nat.minFac_prime y2
    have dlow : d<p := by
      have q := Nat.minFac_prime ek
      have dq := Nat.minFac_le_of_dvd q.two_le (dvd_trans (Nat.minFac_dvd k) (dvd_mul_right k p))
      exact lt_of_le_of_lt dq (below _ q (Nat.minFac_dvd k))
    have ndp : ¬d∣p := by
      intro hd; obtain hh|hh := hp.eq_one_or_self_of_dvd d hd
      · exact dp.ne_one hh
      · omega
    have dk : d∣k := (dp.dvd_mul.1 (show d∣k*p from Nat.minFac_dvd y)).resolve_right ndp
    let u := k/d
    have ud : u*d=k := Nat.div_mul_cancel dk
    have up : 0<u := by
      by_contra! h
      have z : u=0 := Nat.eq_zero_of_le_zero h
      rw [z,zero_mul] at ud
      omega
    have ult : u<k := Nat.div_lt_self hk dp.one_lt
    have dv : u*p∣k*p := mul_dvd_mul_right (Nat.div_dvd_of_dvd dk) p
    have sq' : Squarefree (u*p) := sq.squarefree_of_dvd dv
    have quo : y/d=u*p := by
      have ex : y=(u*p)*d := by dsimp [y]; rw [←ud]; ring
      rw [ex,Nat.mul_div_cancel _ dp.pos]
    have md : modulus (a i)=u*p := by
      change UniqueFactorizationMonoid.radical (a i / (a i).minFac)=u*p
      rw [e,show k*p=y by rfl,show y.minFac=d by rfl,quo,Nat.radical_eq_prod_primeFactors,
        Nat.prod_primeFactors_of_squarefree sq']
    have strict : u*p<k*p := Nat.mul_lt_mul_of_pos_right ult hp.pos
    have prior (j : ℕ) (jlt : j < i+1) (hd : p∣a j) : k*p≤a j := by
      rcases eq_or_lt_of_le (by omega : j≤ i) with rfl|hlt
      · exact e.ge
      · exact low _ hlt hd
    have unused : u*p ∉ history i := by
      intro h
      obtain ⟨j,hj,ej⟩ := (history_mem _ _).1 h
      have bad := prior j (by omega) (ej ▸ dvd_mul_left p u)
      omega
    have e' : a (i+1)=u*p := by
      have ml := minimal (Nat.mul_pos up hp.pos) (md ▸ (dvd_refl (u*p))) unused
      have mg := Nat.le_of_dvd (apos _) (eligible i).2.1
      omega
    have bd (q : ℕ) (hq : q.Prime) (hd : q∣u) : q<p :=
      below q hq (dvd_trans hd (Nat.div_dvd_of_dvd dk))
    obtain ⟨h,hlo,eh,block⟩ := ih u ult (i+1) up e' sq' bd
      (fun j hj hd => le_trans strict.le (prior j hj hd))
    refine ⟨h,by omega,eh,?_⟩
    intro j hj jl
    rcases eq_or_lt_of_le hj with rfl|lt
    · rfl
    · have hd := block j (by omega) jl
      exact dvd_trans hd (e' ▸ e ▸ dv)

theorem firstBlock {p i : ℕ} (hp : p.Prime) (hi : firstAt p i) :
    ∃ j, i≤j ∧ a j=p ∧ ∀ t, i≤t → t≤j → a t∣a i := by
  obtain ⟨n,rfl,e,nd⟩ := firstBase hp hi
  let k := modulus (a n)
  have cop := (hp.coprime_iff_not_dvd.2 nd).symm
  apply descend p hp k (n+1) (modpos _) e
  · exact (Nat.squarefree_mul cop).2 ⟨modsq _,hp.squarefree⟩
  · intro q hq hd
    exact support_before hp hi hq ⟨n,by omega,dvd_trans hd (moddvd _)⟩
  · intro j hj hd; exact (hi.2 j hj hd).elim

theorem prime_occurs (p : ℕ) (hp : p.Prime) : ∃ j, a j=p := by
  obtain ⟨i,first⟩ := prime_touch p hp
  obtain ⟨j,_,eq,_⟩ := firstBlock hp first
  exact ⟨j,eq⟩

theorem ordered {i j : ℕ} (pi : (a i).Prime) (pj : (a j).Prime) (lt : a i<a j) : i<j := by
  obtain ⟨z,hz,first⟩ := firstBefore (p:=a j) (n:=j) (dvd_refl _)
  obtain ⟨v,hv,dv⟩ := smaller_touched pi pj lt first
  obtain ⟨u,hu,first'⟩ := firstBefore dv
  obtain ⟨t,ut,et,block⟩ := firstBlock pi first'
  have ee := distinct et
  subst t
  by_contra! bad
  have d := block z (by omega) (by omega)
  exact first.2 u (by omega) (dvd_trans first.1 d)

theorem all_values (x : ℕ) (hx : 0<x) : ∃ i,a i=x := by
  by_contra never
  have bdd (i : ℕ) (hp : (a i).Prime) : a (i+1)≤x := by
    apply minimal hx
    · rw [mod_prime hp]; exact one_dvd _
    · intro h; obtain ⟨j,_,eq⟩ := (history_mem _ _).1 h; exact never ⟨j,eq⟩
  have inf : Set.Infinite {i : ℕ | (a i).Prime} := by
    intro hf
    have f := hf.image a
    have sub : {p : ℕ | p.Prime} ⊆ a '' {i : ℕ | (a i).Prime} := by
      intro p hp
      obtain ⟨i,e⟩ := prime_occurs p hp
      exact ⟨i,show (a i).Prime from e ▸ hp,e⟩
    exact Nat.infinite_setOfPred_prime (f.subset sub)
  have f := (Set.finite_le_nat x).subset (show (fun i : ℕ=>a (i+1)) '' {i : ℕ | (a i).Prime} ⊆
    {v : ℕ | v≤x} from by rintro _ ⟨i,hi,rfl⟩;exact bdd i hi)
  exact inf (f.of_finite_image ((distinct.comp Nat.succ_injective).injOn))

end OMA.S_oeis_a378722

namespace OMA.S_oeis_a378722
theorem a1 : a 1=2 := by
  have md : modulus (a 0)=1 := by simp [a0,modulus]
  have hi := minimal (n:=0) (y:=2) (by decide) (by rw [md];decide) (by simp [history])
  change a 1≤2 at hi
  have lo := apos 1
  have notOne : a 1≠1 := by intro e; have q := distinct (e.trans a0.symm); omega
  omega

theorem prime_order (i j : ℕ) (hij : i<j) (hp : (a i).Prime) (hq : (a j).Prime) : a i<a j := by
  rcases lt_trichotomy (a i) (a j) with h|h|h
  · exact h
  · have eq := distinct h;omega
  · have rev := ordered hq hp h;omega

theorem allprimes_unbounded (M : ℕ) : ∃ i, M < a i ∧ (a i).Prime := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (M+1)
  obtain ⟨i,e⟩ := prime_occurs p prime
  exact ⟨i,by omega,e ▸ prime⟩
end OMA.S_oeis_a378722

open OMA.S_oeis_a378722 in
theorem OMA.solution : type_of% @OMA.S_oeis_a378722.main :=
  ⟨a0,a1,apos,distinct,all_values,allprimes_unbounded,prime_order⟩

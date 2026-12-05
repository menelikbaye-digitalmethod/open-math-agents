import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1

/-!
For any large prime p, follow its chain of larger suppliers back to a prime
divisor of the seed. A representation D*p = 2^e + t, with 0 < t ≤ D,
descends along the chain. Removing each large child from the odd part of
its supplier's shift adds only complementary factors to D. The pair bounds
and the single copy of each simple prime make D coprime to all large support
primes. The global balance then bounds D by d times the product of the
small primes. The dyadic part of 1+p divides t+D.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R2


open Finset

lemma no_square {a k d p : ℕ} {T : Finset ℕ}
    (prime : ∀ x ∈ T, x.Prime ∧ x ≠ 2 ∧ ¬x ∣ d) (mem : p ∈ T)
    (bal : (2^a+1)*(∏ q ∈ T, (1+q)) = 2^k*d*∏ q ∈ T,q) :
    ¬p^2 ∣ (2^a+1)*(∏ q ∈ T, (1+q)) := by
  obtain ⟨hp,h2,hd⟩ := prime p mem
  rw [bal, ←T.prod_erase_mul (fun x => x) mem, pow_two]
  intro dv
  have dd : p ∣ 2^k*d*∏ q ∈ T.erase p,q := by
    apply Nat.dvd_of_mul_dvd_mul_right hp.pos
    simpa only [Nat.mul_assoc] using dv
  rcases hp.dvd_mul.mp dd with h|h
  · rcases hp.dvd_mul.mp h with h|h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
    · exact hd h
  · obtain ⟨q,hq,dq⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    exact (mem_erase.mp hq).1 ((Nat.prime_dvd_prime_iff_eq hp (prime _ (mem_erase.mp hq).2).1).mp dq).symm

lemma strip {T : Finset ℕ} {B p h x z : ℕ}
    (eq : x = p*h) (div : x ∣ z) (once : ¬ p^2 ∣ z)
    (uniq : ∀ r ∈ T, B < r → r ∣ x → r = p) : (∀ r ∈ T, B < r → ¬r ∣ h) := by
  intro r hr hb dv
  have rx : r ∣ x := eq ▸ dvd_mul_of_dvd_right dv p
  obtain rfl := uniq r hr hb rx
  exact once ((show r^2 ∣ x by rw [eq,pow_two]; exact Nat.mul_dvd_mul_left _ dv).trans div)

lemma past_extend {T : Finset ℕ} {p q : ℕ} (qp : p < q) (mem : q ∈ T) :
    (1+q)*(∏ z ∈ T.filter (q < ·), (1+z)) ∣ (∏ z ∈ T.filter (p < ·), (1+z)) := by
  have hq : q ∉ T.filter (q < ·) := by simp
  have sub : insert q (T.filter (q < ·)) ⊆ T.filter (p < ·) := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact mem_filter.mpr ⟨mem,qp⟩
    · exact mem_filter.mpr ⟨(mem_filter.mp h).1,qp.trans (mem_filter.mp h).2⟩
  simpa [prod_insert hq] using Finset.prod_dvd_prod_of_subset
    (insert q (T.filter (q < ·))) (T.filter (p < ·)) (fun x => 1+x) sub

lemma bounded_clean {T : Finset ℕ} {B a d D : ℕ} (odd : Odd D)
    (pr : ∀ q ∈ T, q.Prime) (cl : (∀ r ∈ T, B < r → ¬r ∣ D)) (dp : 0 < d)
    (dv : D ∣ 2^a*d*∏ p ∈ T,p) : D ≤ d*(B+1)^(B+1) := by
  let V := T.filter (B < ·)
  let W := T \ V
  have cp : D.Coprime (∏ q ∈ V,q) :=
    Nat.coprime_prod_right_iff.mpr fun q hq =>
      ((pr q (mem_filter.mp hq).1).coprime_iff_not_dvd.mpr (cl q (mem_filter.mp hq).1 (mem_filter.mp hq).2)).symm
  have two : D.Coprime (2^a) := odd.coprime_two_right.pow_right a
  have dec : (∏ x ∈ W,x)*(∏ x ∈ V,x) = ∏ x ∈ T,x := prod_sdiff (filter_subset _ _) 
  rw [←dec, ←Nat.mul_assoc] at dv
  have keep : D ∣ d*(∏ x ∈ W,x) := two.dvd_of_dvd_mul_left (by
    rw [←Nat.mul_assoc]; exact cp.dvd_of_dvd_mul_right dv)
  have wl {x} (hx : x ∈ W) : x ≤ B := by
    obtain ⟨xt,nv⟩ := mem_sdiff.mp hx
    by_contra! lt
    exact nv (mem_filter.mpr ⟨xt,lt⟩)
  have wc : W.card ≤ B+1 := by
    simpa using card_le_card (show W ⊆ range (B+1) from fun x hx => mem_range.mpr (by have := wl hx; omega))
  have prodpos : 0 < ∏ x ∈ W,x := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun x hx => (pr x (mem_sdiff.mp hx).1).ne_zero)
  apply (Nat.le_of_dvd (Nat.mul_pos dp prodpos) keep).trans
  apply Nat.mul_le_mul_left
  calc
    _ ≤ ∏ _x ∈ W,(B+1) := prod_le_prod' fun x hx => (wl hx).trans (Nat.le_succ B)
    _ = _ := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) wc

/-- The odd offset, and hence the multiplier, is determined without knowing the exponent a. -/
lemma offset_step {D t q r a v : ℕ} (hd : Odd D) (hr : Odd r)
    (ht : 0 < t) (td : t ≤ D) (hq : 3 < q) (hv : 0 < v)
    (repr : D*q = 2^a+t) (edge : 1+q = 2^v*r) :
    ∃ t', 0 < t' ∧ t' ≤ D ∧ t+D = 2^v*t' ∧
      (t+D).factorization 2 = v ∧ D*r = 2^(a-v)+t' := by
  have dpos : 0 < D := by omega
  have top : t+D < 2^a := by
    have := Nat.mul_le_mul_left D (show 4 ≤ q by omega)
    omega
  have eq : 2^v*(D*r) = 2^a+(t+D) := by
    calc
      _ = D*(2^v*r) := by ring
      _ = _ := by rw [←edge, Nat.mul_add, Nat.mul_one, repr]; omega
  have va : v < a := by
    by_contra! h
    have hdiv : 2^a ∣ 2^a+(t+D) := (pow_dvd_pow 2 h).trans ⟨D*r,eq.symm⟩
    have hdv : 2^a ∣ t+D := (Nat.dvd_add_right (dvd_refl _)).mp hdiv
    have := Nat.le_of_dvd (by omega) hdv
    omega
  have dv : 2^v ∣ t+D := (Nat.dvd_add_right (pow_dvd_pow 2 va.le)).mp ⟨D*r,eq.symm⟩
  obtain ⟨u,hu⟩ := dv
  have hpow : 2^a = 2^v*2^(a-v) := by rw [←pow_add, Nat.add_sub_of_le va.le]
  have hrp : D*r = 2^(a-v)+u := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^v)
    (by rw [eq,hpow,hu,Nat.mul_add])
  have positive : 0 < u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hu; omega
  have ud : u ≤ D := by
    have two := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ v by omega)
    have := Nat.mul_le_mul_right u two
    norm_num at this
    omega
  have huodd : ¬ 2 ∣ u := by
    intro du
    have de : 2 ∣ 2^(a-v) := dvd_pow_self 2 (by omega)
    have ev : 2 ∣ D*r := hrp ▸ dvd_add de du
    exact (Nat.not_even_iff_odd.mpr (hd.mul hr)) (even_iff_two_dvd.mpr ev)
  refine ⟨u,positive,ud,hu,?_,hrp⟩
  rw [hu,Nat.factorization_mul (by positivity) positive.ne', Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd huodd,
    Nat.add_zero]


lemma visit {T : Finset ℕ} {B a k d p : ℕ} (ha : 0 < a) (hB : 3 ≤ B)
    (prime : ∀ x ∈ T, x.Prime ∧ x ≠ 2 ∧ ¬x ∣ d)
    (bal : (2^a+1)*(∏ q ∈ T, (1+q)) = 2^k*d*∏ q ∈ T,q)
    (roots : ∀ p ∈ T, ∀ r ∈ T, B < p → B < r → p ∣ 2^a+1 → r ∣ 2^a+1 → p=r)
    (branches : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, B < p → B < r → p ∣ 1+q → r ∣ 1+q → p=r)
    (mem : p ∈ T) (big : B < p) :
    ∃ D t e : ℕ, Odd D ∧ 0 < t ∧ t ≤ D ∧ D*p = 2^e+t ∧
    (∀ r ∈ T, B < r → ¬r ∣ D) ∧ D ∣ (2^a+1)*(∏ z ∈ T.filter (p < ·), (1+z)) := by
  generalize hm : T.sup id - p = m
  induction m using Nat.strong_induction_on generalizing p with
  | h m ih =>
    let z := (2^a+1)*(∏ q ∈ T,(1+q))
    have once := no_square prime mem bal
    have pprime := (prime _ mem).1
    have uodd : Odd (2^a+1) := by
      have de : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
      exact Nat.odd_iff.mpr (by omega)
    by_cases seed : p ∣ 2^a+1
    · obtain ⟨w,hw⟩ := seed
      have wo : Odd w := (Nat.odd_mul.mp (hw ▸ uodd)).2
      have cl := strip hw (dvd_mul_right _ _) once
        (fun r hr rb rd => (roots p mem r hr big rb ⟨w,hw⟩ rd).symm)
      refine ⟨w,1,a,wo,by decide,by obtain ⟨j,hj⟩ := wo; omega,?_,cl,?_⟩
      · rw [hw,Nat.mul_comm]
      · exact (show w ∣ 2^a+1 from hw ▸ dvd_mul_left _ _).trans (dvd_mul_right _ _)
    · have pz : p ∣ z := by
        dsimp [z]; rw [bal]; exact dvd_mul_of_dvd_right (dvd_prod_of_mem id mem) _
      obtain ⟨q,hq,pq⟩ := (pprime.prime.dvd_finsetProd_iff _).mp ((pprime.dvd_mul.mp pz).resolve_left seed)
      have qo := (prime q hq).1.odd_of_ne_two (prime q hq).2.1
      have two : 2 ∣ 1+q := by obtain ⟨j,hj⟩ := qo; omega
      have qp : p < q := by
        have dv := (pprime.odd_of_ne_two (prime p mem).2.1).coprime_two_left.mul_dvd_of_dvd_of_dvd two pq
        have le := Nat.le_of_dvd (by omega : 0 < 1+q) dv
        omega
      have qle : q ≤ T.sup id := le_sup (f := id) hq
      obtain ⟨D,t,e,do',tp,td,repr,cl,dpast⟩ := ih (T.sup id-q) (by omega) hq (big.trans qp) rfl
      let v := (1+q).factorization 2
      let w := ordCompl[2] (1+q)
      have split : 2^v*w = 1+q := Nat.ordProj_mul_ordCompl_eq_self _ _
      have vp : 0 < v := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+q ≠ 0)).mp two
      have pw : p ∣ w := by
        apply (pprime.dvd_mul.mp (split ▸ pq)).resolve_left
        intro dv
        exact (prime p mem).2.1 ((Nat.prime_dvd_prime_iff_eq pprime Nat.prime_two).mp (pprime.dvd_of_dvd_pow dv))
      obtain ⟨u,hu⟩ := pw
      have wo : Odd w := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by omega : 1+q ≠ 0))
      have uo : Odd u := (Nat.odd_mul.mp (hu ▸ wo)).2
      have up : 0 < u := by obtain ⟨j,hj⟩ := uo; omega
      have wq : w ∣ 1+q := Nat.ordCompl_dvd _ _
      have wz : w ∣ z := wq.trans ((dvd_prod_of_mem (fun x => 1+x) hq).trans (dvd_mul_left _ _))
      have clu := strip hu wz once (fun r hr rb rd => (branches q hq p mem r hr big rb pq (rd.trans wq)).symm)
      obtain ⟨t',tpos,tle,_,_,nxt⟩ := offset_step do' wo tp td (by omega : 3 < q) vp repr split.symm
      refine ⟨D*u,t',e-v,do'.mul uo,tpos,tle.trans (Nat.le_mul_of_pos_right _ up),?_,?_,?_⟩
      · calc
          D*u*p = D*w := by rw [hu]; ring
          _ = _ := nxt
      · intro r hr rb dv
        exact ((prime _ hr).1.dvd_mul.mp dv).elim (cl r hr rb) (clu r hr rb)
      · have uq := (show u ∣ w from hu ▸ dvd_mul_left _ _).trans wq
        have prod := Nat.mul_dvd_mul dpast uq
        apply prod.trans
        rw [Nat.mul_assoc, Nat.mul_comm ((∏ z ∈ T.filter (q < ·), (1+z))) (1+q)]
        exact Nat.mul_dvd_mul_left _ (past_extend qp hq)

/-- Bounding two distinct large prime divisors at both sources bounds every dyadic shift. -/
lemma dyadic_bound {T : Finset ℕ} {B a k d : ℕ} (ha : 0 < a) (hB : 3 ≤ B) (dp : 0 < d)
    (prime : ∀ x ∈ T, x.Prime ∧ x ≠ 2 ∧ ¬x ∣ d)
    (bal : (2^a+1)*(∏ q ∈ T, (1+q)) = 2^k*d*∏ q ∈ T,q)
    (roots : ∀ p ∈ T, ∀ r ∈ T, B < p → B < r → p ∣ 2^a+1 → r ∣ 2^a+1 → p=r)
    (branches : ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, B < p → B < r → p ∣ 1+q → r ∣ 1+q → p=r) :
    ∀ p ∈ T, (p+1).factorization 2 ≤ max (B+1) (2*(d*(B+1)^(B+1))) := by
  intro p mem
  let v := (1+p).factorization 2
  have val_le : v ≤ 2^v := (Nat.lt_two_pow_self (n := v)).le
  rw [Nat.add_comm p 1]
  by_cases small : p ≤ B
  · apply le_trans ?_ (le_max_left ..)
    have dv := Nat.ordProj_dvd (1+p) 2
    have le : 2^v ≤ 1+p := Nat.le_of_dvd (by omega) dv
    change v ≤ B+1
    omega
  · obtain ⟨D,t,e,do',tp,td,repr,cl,dv⟩ := visit ha hB prime bal roots branches mem (by omega)
    have full : D ∣ 2^k*d*∏ q ∈ T,q := by
      rw [←bal]
      exact dv.trans (Nat.mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)))
    have cap := bounded_clean do' (fun q hq => (prime _ hq).1) cl dp full
    have shift : 2 ∣ 1+p := by
      obtain ⟨n,hn⟩ := (prime p mem).1.odd_of_ne_two (prime p mem).2.1
      omega
    have vp : 0 < v := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+p ≠ 0)).mp shift
    have rpos := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by omega : 1+p ≠ 0))
    obtain ⟨u,_,_,hu,_,_⟩ := offset_step do' rpos tp td (by omega : 3 < p) vp repr
      (Nat.ordProj_mul_ordCompl_eq_self (1+p) 2).symm
    have le := Nat.le_of_dvd (by omega : 0<t+D) (show 2^v ∣ t+D from ⟨u,hu⟩)
    apply le_trans ?_ (le_max_right ..)
    change v ≤ 2*(d*(B+1)^(B+1))
    omega


/-- Bound the smaller of two distinct support primes in the seed. -/
def H1 : Prop := ∀ d k : ℕ, (Odd d ∧ 1 < d ∧ d < 2^k ∧ 2^k < 2*d ∧ d.primeFactors.card = 1 ∧
  ¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
    2^k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q+1))) → ∃ B : ℕ, ∀ (a : ℕ) (T : Finset ℕ), (max 5 k ≤ a ∧ (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
    (2^a+1) * (∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)) →
  ∀ p ∈ T, ∀ r ∈ T, p ≠ r → p ∣ 2^a+1 → r ∣ 2^a+1 → min p r ≤ B

/-- Bound the smaller of two distinct support primes in one successor. -/
def H2 : Prop := ∀ d k : ℕ, (Odd d ∧ 1 < d ∧ d < 2^k ∧ 2^k < 2*d ∧ d.primeFactors.card = 1 ∧
  ¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
    2^k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q+1))) → ∃ B : ℕ, ∀ (a : ℕ) (T : Finset ℕ), (max 5 k ≤ a ∧ (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) ∧
    (2^a+1) * (∏ p ∈ T, (1+p)) = 2^(a+1-k)*d*(∏ p ∈ T, p)) →
  ∀ q ∈ T, ∀ p ∈ T, ∀ r ∈ T, p ≠ r → p ∣ 1+q → r ∣ 1+q → min p r ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1.H2 := by
  intro seeds shifts d k base
  obtain ⟨R,hr⟩ := seeds d k base
  obtain ⟨Q,hq⟩ := shifts d k base
  let B := max 3 (max R Q)
  have b3 : 3 ≤ B := le_max_left .. 
  have bR : R ≤ B := (le_max_left ..).trans (le_max_right ..)
  have bQ : Q ≤ B := (le_max_right ..).trans (le_max_right ..)
  refine ⟨max (B+1) (2*(d*(B+1)^(B+1))),?_⟩
  intro a T model
  have aa := model.1
  have five : 5 ≤ max 5 k := le_max_left .. 
  apply dyadic_bound (B := B) (by omega : 0 < a) b3 (by have := base.2.1; omega) model.2.1 model.2.2
  · intro p hp r hrt bp br pd rd
    by_contra ne
    have small := hr a T model p hp r hrt ne pd rd
    omega
  · intro q ht p hp r hrt bp br pd rd
    by_contra ne
    have small := hq a T model q ht p hp r hrt ne pd rd
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R2

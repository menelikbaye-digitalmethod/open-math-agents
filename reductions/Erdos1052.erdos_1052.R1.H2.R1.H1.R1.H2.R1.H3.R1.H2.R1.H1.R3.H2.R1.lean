import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3

/-! Reducing MacChan1203's binary-exponent bound to two arithmetic estimates.

Fix a supplier q of three and partition the ordinary prime divisors of n
into the components F and G of the factors 2^a+1 and 1+5^e. The second
child bounds the sum s of the five-adic valuations of p+1 for p in F.
At each fixed bound for s, the third bounds the primes dividing a/2.
The divisor-quotient argument proves that a/2 has at most 2s+2 prime
factors with multiplicity. Thus the two child estimates give a bound for a.

The first child is kaleidoKurt's five-supplier theorem (board note 243470).
The component and divisor-quotient arguments are by kaleidoKurt's research
team, using Graham's path estimates as formalized by adammcarter. The
modulo-eight restriction is due to RGerhardt-Pressmind, building on
aroth01, DPS0340 and npnelson. The immediate parent is by MacChan1203.
https://github.com/lefttosolve2/open-math-agents/pull/49842
https://github.com/kaleidoKurt/open-math-agents/blob/3154bf40ee6e4635c4e5d2bdb0cb24a2267c5e68/research/erdos1052-even-five/EvenFiveSupplier.lean
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1

def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    2 < n.factorization 5 → n.factorization 5 % 4 = 2 →
    ∃ q r : ℕ, q ∈ ([11,23,29,47,59] : List ℕ) ∧
      q.Prime ∧ q ∣ n ∧ 3 ∣ q+1 ∧ r.Prime ∧ r ∣ n ∧ ∃ j : ℕ, r+1 = (6*j+4)*q

def H2 : Prop := ∀ q ∈ ([11,23,29,47,59] : List ℕ), ∃ S : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 4 = 2 → 13 ∣ n → 7 ∣ n → padicValNat 2 n % 12 ≠ 6 →
    padicValNat 2 n % 4 = 2 →
    ¬ 3 ∣ padicValNat 2 n / 2 → ¬ 5 ∣ padicValNat 2 n / 2 →
    (∀ d : ℕ, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    n.factorization 5 % 668 ≠ 334 →
    q ∣ n →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ∃ j : ℕ, r+1 = (6*j+4)*q) → ∀ F G : Finset ℕ, Disjoint F G → F∪G = (n.primeFactors.erase 2).filter (fun p => p∉({5}:Finset ℕ)) →
    (∃ i j : ℕ, (2^(padicValNat 2 n)+1)*(∏ p∈F,(p+1)) = 2^i*5^j*(∏ p∈F,p)) →
    (∃ i j : ℕ, (1+5^(n.factorization 5))*(∏ p∈G,(p+1)) = 2^i*5^j*(∏ p∈G,p)) →
    (∑ p∈F,(p+1).factorization 5) ≤ S

def H3 : Prop := ∀ q ∈ ([11,23,29,47,59] : List ℕ), ∀ S : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 4 = 2 → 13 ∣ n → 7 ∣ n → padicValNat 2 n % 12 ≠ 6 →
    padicValNat 2 n % 4 = 2 →
    ¬ 3 ∣ padicValNat 2 n / 2 → ¬ 5 ∣ padicValNat 2 n / 2 →
    (∀ d : ℕ, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    n.factorization 5 % 668 ≠ 334 →
    q ∣ n →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ∃ j : ℕ, r+1 = (6*j+4)*q) → ∀ F G : Finset ℕ, Disjoint F G → F∪G = (n.primeFactors.erase 2).filter (fun p => p∉({5}:Finset ℕ)) →
    (∃ i j : ℕ, (2^(padicValNat 2 n)+1)*(∏ p∈F,(p+1)) = 2^i*5^j*(∏ p∈F,p)) →
    (∃ i j : ℕ, (1+5^(n.factorization 5))*(∏ p∈G,(p+1)) = 2^i*5^j*(∏ p∈G,p)) →
    (∑ p∈F,(p+1).factorization 5) ≤ S → ∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n / 2 → p ≤ B

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

theorem split :
    let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
    let down (F : Finset ℕ) : ℕ := ∏p∈F,p
    ∀ (P : Finset ℕ) (_hP : ∀p∈P,p.Prime ∧ p≠2) (U V K : ℕ) (_E : U*V*up P=K*down P),
          ∃ F G : Finset ℕ, ∃ X Y : ℕ, Disjoint F G ∧ F∪G=P ∧ U*up F=X*down F ∧
          V*up G=Y*down G ∧ X*Y=K := by
  intro up down P hP U V K E
  classical
  induction P using Finset.induction_on_max generalizing U V with
  | empty =>
    exact ⟨∅,∅,U,V,by simp,by simp,by simp [up,down],by simp [up,down],by simpa [up,down] using E⟩
  | insert p T hi ih =>
    have pn : p∉T := fun h => (Nat.lt_irrefl p) (hi p h)
    have tp := fun r (hr : r∈T) => hP r (Finset.mem_insert_of_mem hr)
    have pp := hP p (Finset.mem_insert_self p T)
    have po := Nat.odd_iff.mp (pp.1.odd_of_ne_two pp.2)
    have nod : ¬p∣up T := by
      intro h
      obtain ⟨t,ht,d⟩ := (Prime.dvd_finsetProd_iff pp.1.prime _).mp h
      have o := Nat.odd_iff.mp ((tp t ht).1.odd_of_ne_two (tp t ht).2)
      have lt := hi t ht
      have le := Nat.le_of_dvd (Nat.succ_pos t) d
      omega
    simp only [up,down,Finset.prod_insert pn] at E
    change U*V*((p+1)*up T)=K*(p*down T) at E
    have dv : p∣U*V*((p+1)*up T) := E ▸ (dvd_mul_right p (down T)).mul_left K
    have uv : p∣U*V := (pp.1.dvd_mul.mp dv).resolve_right fun h =>
      (pp.1.dvd_mul.mp h).elim (fun w => pp.1.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp w)) nod
    have advance (C D : ℕ) (eq : C*D*((p+1)*up T)=K*(p*down T)) (d : p∣C) :
        ∃ F G : Finset ℕ, ∃ X Y : ℕ, Disjoint F G ∧ F∪G=insert p T ∧ C*up F=X*down F ∧
          D*up G=Y*down G ∧ X*Y=K := by
      obtain ⟨c,rfl⟩ := d
      have newEq : (c*(p+1))*D*up T=K*down T := by
        apply Nat.eq_of_mul_eq_mul_left pp.1.pos
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using eq
      obtain ⟨F,G,X,Y,dis,un,cf,dg,xy⟩ := ih tp _ _ newEq
      have f : p∉F := fun h => pn (un ▸ Finset.mem_union_left G h)
      have g : p∉G := fun h => pn (un ▸ Finset.mem_union_right F h)
      refine ⟨insert p F,G,X,Y,Finset.disjoint_insert_left.mpr ⟨g,dis⟩,by simp [un],?_,dg,xy⟩
      simp only [up,down,Finset.prod_insert f]
      change (p*c)*((p+1)*up F)=X*(p*down F)
      simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using congrArg (p*·) cf
    rcases pp.1.dvd_mul.mp uv with du|dv
    · exact advance U V E du
    · obtain ⟨G,F,Y,X,d,u,g,f,k⟩ := advance V U (by simpa only [Nat.mul_comm V U] using E) dv
      exact ⟨F,G,X,Y,d.symm,by simpa [Finset.union_comm] using u,f,g,by simpa [Nat.mul_comm] using k⟩

theorem pow_period {b k m : ℕ} (h : b^k ≡ 1 [MOD m]) (a : ℕ) :
    b^a ≡ b^(a%k) [MOD m] := by
  calc
    _ = b^(a%k)*(b^k)^(a/k) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ ≡ b^(a%k)*1^(a/k) [MOD m] := (Nat.ModEq.refl _).mul (h.pow _)
    _ = _ := by simp

theorem no_five :
    let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
    let down (F : Finset ℕ) : ℕ := ∏p∈F,p
    let balance (a e : ℕ) (P : Finset ℕ) := (2^a+1)*(1+5^e)*up P=2^(a+1)*5^e*down P
    ∀ {a e : ℕ} {P : Finset ℕ} (_hP : ∀p∈P,p.Prime ∧ p≠2) (_E : balance a e P) (_hm : a%4=2) (_ev : e%4=2),
          ¬5∣a := by
  intro up down balance a e P hP E hm ev
  intro five
  have lift := one_add_pow_dvd_of_odd_mul (z:=2) (e0:=10) (e:=a) (by omega)
  have d41 : 41∣2^a+1 := (by decide : 41∣1+2^10).trans (by simpa [Nat.add_comm] using lift)
  have d13 : 13∣1+5^e := (by decide : 13∣1+5^2).trans (one_add_pow_dvd_of_odd_mul ev)
  obtain ⟨_,A,uniq,_,_,_,K,_⟩ := facts hP (hK5 e) E
  have p41 := A 41 (by decide) (by decide) (by decide) d41
  have p13 := K 13 (by decide) (by decide) (by decide) d13
  exact (by decide : 41≠13) (uniq 7 (by decide) (by decide) (by decide) 41 p41 13 p13 (by decide) (by decide))

theorem once {p x : ℕ} (pr : p.Prime) (pos : 0<x) (d : p∣x) (sq : ¬p^2∣x) :
    x.factorization p=1 := by
  have low := (pr.pow_dvd_iff_le_factorization pos.ne' (k:=1)).mp (by simpa using d)
  have high : ¬2≤x.factorization p := fun h => sq ((pr.pow_dvd_iff_le_factorization pos.ne').mpr h)
  omega

theorem seed_units :
    let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
    let down (F : Finset ℕ) : ℕ := ∏p∈F,p
    let balance (a e : ℕ) (P : Finset ℕ) := (2^a+1)*(1+5^e)*up P=2^(a+1)*5^e*down P
    ∀ {a e : ℕ} {P : Finset ℕ} (_hP : ∀p∈P,p.Prime ∧ p≠2) (_E : balance a e P) (_hm : a%4=2) (_ev : e%4=2),
          (2^a+1).factorization 5=1 ∧ (1+5^e).factorization 2=1 := by
  intro up down balance a e P hP E hm ev
  have a5 := no_five hP E hm ev
  have h5 := pow_period (show (2:ℕ)^4 ≡ 1 [MOD 5] by decide) a
  rw [hm] at h5
  change 2^a%5=4 at h5
  have h25 := pow_period (show (2:ℕ)^20 ≡ 1 [MOD 25] by decide) a
  change 2^a%25 = 2^(a%20)%25 at h25
  have cs : a%20=2 ∨ a%20=6 ∨ a%20=14 ∨ a%20=18 := by omega
  have ns : ¬25∣2^a+1 := by
    rcases cs with h|h|h|h <;> rw [h] at h25 <;> norm_num at h25 <;> omega
  have p4 := (show 5 ≡ 1 [MOD 4] by decide).pow e
  simp only [one_pow] at p4
  change 5^e%4=1 at p4
  exact ⟨once (by decide) (by positivity) (by omega) ns,once (by decide) (by positivity) (by omega) (by norm_num;omega)⟩

theorem smooth {X a e : ℕ} (h : X∣2^a*5^e) : ∃i j : ℕ, X=2^i*5^j := by
  obtain ⟨u,v,hu,hv,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hv
  exact ⟨i,j,rfl⟩

theorem v5 (i j : ℕ) : (2^i*5^j).factorization 5=j := by
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_pow_self (by decide : Nat.Prime 5)]
  have v : ¬5∣2^i := fun d => (by decide : ¬5∣2) ((by decide : Nat.Prime 5).dvd_of_dvd_pow d)
  rw [Nat.factorization_eq_zero_of_not_dvd v]
  omega

theorem value :
    let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
    let down (F : Finset ℕ) : ℕ := ∏p∈F,p
    let units (c : ℕ) (F : Finset ℕ) : ℕ := ∑p∈F,(p+1).factorization c
    ∀ {F : Finset ℕ} {c U X : ℕ} (_hF : ∀p∈F,p.Prime ∧ p≠c) (_pr : c.Prime) (_upos : 0<U) (_xpos : 0<X) (_E : U*up F=X*down F),
          X.factorization c=U.factorization c+units c F := by
  intro up down units F c U X hF pr upos xpos E
  have hp : ∀p∈F,0<p := fun p h => (hF p h).1.pos
  have dn : 0<down F := Finset.prod_pos hp
  have un : 0<up F := Finset.prod_pos (fun p _ => Nat.succ_pos p)
  have nh : ¬c∣down F := by
    intro d
    obtain ⟨p,pm,pd⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp d
    exact (hF p pm).2 ((Nat.prime_dvd_prime_iff_eq pr (hF p pm).1).mp pd).symm
  have eq := congrArg (fun z : ℕ => z.factorization c) E
  simp only [Nat.factorization_mul upos.ne' un.ne',Nat.factorization_mul xpos.ne' dn.ne',
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nh,Nat.add_zero] at eq
  rw [←eq]
  congr 1
  exact Nat.factorization_prod_apply (fun p _ => Nat.succ_ne_zero p)

theorem pos_down :
    let down (F : Finset ℕ) : ℕ := ∏p∈F,p
    ∀ {F : Finset ℕ} (_h : ∀p∈F,0<p),
          0<down F := by
  intro down F h
  exact Finset.prod_pos h

theorem down_le :
    let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
    let down (F : Finset ℕ) : ℕ := ∏p∈F,p
    ∀ (F : Finset ℕ),
          down F≤up F := by
  intro up down F
  exact Finset.prod_le_prod' (fun p _ => Nat.le_succ p)

theorem belongs :
    let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
    let down (F : Finset ℕ) : ℕ := ∏p∈F,p
    ∀ {F : Finset ℕ} {U c : ℕ} (_hP : ∀p∈F,p.Prime ∧ p≠2) (_ord : ∃i j : ℕ,U*up F=2^i*5^j*down F) (_pr : c.Prime) (_c2 : c≠2) (_c5 : c≠5),
          c∣U*up F ↔ c∈F := by
  intro up down F U c hP ord pr c2 c5
  obtain ⟨i,j,hi⟩ := ord
  rw [hi]
  constructor
  · intro hh
    obtain ⟨p,hp,dp⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp
      ((pr.dvd_mul.mp hh).resolve_left fun dd => (pr.dvd_mul.mp dd).elim
        (fun d => c2 ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp (pr.dvd_of_dvd_pow d)))
        (fun d => c5 ((Nat.prime_dvd_prime_iff_eq pr (by decide)).mp (pr.dvd_of_dvd_pow d))))
    exact (Nat.prime_dvd_prime_iff_eq pr (hP p hp).1).mp dp ▸ hp
  · exact fun h => (Finset.dvd_prod_of_mem id h).mul_left _

theorem mass_eq :
    let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
    let down (F : Finset ℕ) : ℕ := ∏p∈F,p
    let wt (p : ℕ) : ℚ := 1+1/(p:ℚ)
    let mass (F : Finset ℕ) : ℚ := ∏p∈F,wt p
    ∀ {F : Finset ℕ} (_pos : ∀p∈F,0<p),
          mass F=(up F : ℚ)/(down F:ℚ) := by
  intro up down wt mass F pos
  unfold mass up down
  push_cast
  rw [←Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have h : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
  unfold wt
  field_simp

theorem wt_one :
    let wt (p : ℕ) : ℚ := 1+1/(p:ℚ)
    ∀ (p : ℕ),
          1≤wt p := by
  intro wt p
  unfold wt; apply le_add_of_nonneg_right; positivity

theorem submass :
    let wt (p : ℕ) : ℚ := 1+1/(p:ℚ)
    let mass (F : Finset ℕ) : ℚ := ∏p∈F,wt p
    ∀ {F G : Finset ℕ} (_h : F⊆G),
          mass F ≤ mass G := by
  intro wt mass F G h
  unfold mass
  exact Finset.prod_le_prod_of_subset_of_one_le h (fun p _ => (wt_one p).trans' (by norm_num)) fun p _ _ => wt_one p

theorem factor_le :
    let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
    let down (F : Finset ℕ) : ℕ := ∏p∈F,p
    ∀ {F : Finset ℕ} {U K p : ℕ} (_hF : ∀ q ∈ F, 0 < q) (_E : U * up F = K * down F) (_hp : p ∈ F),
          U*(p+1) ≤ K*p := by
  intro up down F U K p hF E hp
  let T := F.erase p
  have pn : p ∉ T := Finset.notMem_erase p F
  have de : F = insert p T := (Finset.insert_erase hp).symm
  have un : up F = (p+1)*up T := by rw [de]; exact Finset.prod_insert pn
  have dn : down F = p*down T := by rw [de]; exact Finset.prod_insert pn
  rw [un,dn] at E
  apply Nat.le_of_mul_le_mul_right _
    (show 0 < down T from pos_down (fun x hx => hF x (Finset.mem_of_mem_erase hx)))
  calc U*(p+1)*down T ≤ U*(p+1)*up T := Nat.mul_le_mul_left _ (down_le T)
       _ = K*p*down T := by simpa [Nat.mul_assoc] using E

theorem owns :
    let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
    let down (F : Finset ℕ) : ℕ := ∏p∈F,p
    ∀ {U k c : ℕ} {F : Finset ℕ} (_ps : ∀q∈F,q.Prime) (_E : U*up F=2^k*down F) (_pr : c.Prime) (_odd : c≠2) (_d : c∣U*up F),
          c∈F := by
  intro up down U k c F ps E pr odd d
  rw [E] at d
  have not_two : ¬ c∣2^k := fun v => odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp
    (pr.dvd_of_dvd_pow v))
  obtain ⟨q,hq,dq⟩ := (Prime.dvd_finsetProd_iff pr.prime _).mp ((pr.dvd_mul.mp d).resolve_left not_two)
  exact (Nat.prime_dvd_prime_iff_eq pr (ps q hq)).mp dq ▸ hq

theorem pure_size :
    let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
    let down (F : Finset ℕ) : ℕ := ∏p∈F,p
    let wt (p : ℕ) : ℚ := 1+1/(p:ℚ)
    let mass (F : Finset ℕ) : ℚ := ∏p∈F,wt p
    ∀ {F : Finset ℕ} {U i : ℕ} (_ps : ∀p∈F,0<p) (_cap : mass F≤13/8) (_E : U*up F=2^i*down F),
          U≤2^i ∧ 8*2^i≤13*U := by
  intro up down wt mass F U i ps cap E
  have dn := pos_down ps
  have dlo := Nat.mul_le_mul_left U (down_le F)
  rw [E] at dlo
  refine ⟨Nat.le_of_mul_le_mul_right dlo dn,?_⟩
  rw [show mass F=(up F:ℚ)/(down F:ℚ) from mass_eq ps] at cap
  have cf := (div_le_div_iff₀ (by exact_mod_cast dn : (0:ℚ)<down F) (by norm_num : (0:ℚ)<8)).mp cap
  have cfn : up F*8≤13*down F := by exact_mod_cast cf
  have z := Nat.mul_le_mul_left U cfn
  rw [←Nat.mul_assoc,E] at z
  apply Nat.le_of_mul_le_mul_right _ dn
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using z

theorem charge :
    let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
    let down (F : Finset ℕ) : ℕ := ∏p∈F,p
    ∀ (L : List ℕ) {R a s : ℕ} {F : Finset ℕ} (_ps : ∀p∈F,p.Prime ∧ p≠2) (_D : L.prod∣R) (_E : R*up F=2^a*5^s*down F) (_blocked : ∀d∈L, ∀T ⊆ F, ∀ i : ℕ, d*up T≠2^i*down T),
          L.length ≤ s := by
  intro up down L R a s F ps D E blocked
  induction L generalizing R a s F with
  | nil => simp
  | cons d L ih =>
    obtain ⟨v,hv⟩ := D
    have ed : d*(L.prod*v)*up F=2^a*5^s*down F := by
      simpa only [hv,List.prod_cons,Nat.mul_assoc] using E
    obtain ⟨A,B,X,Y,_,cover,ex,ey,xy⟩ := split F ps d (L.prod*v) (2^a*5^s) ed
    have ax : X∣2^a*5^s := xy ▸ dvd_mul_right X Y
    have ay : Y∣2^a*5^s := xy ▸ dvd_mul_left Y X
    obtain ⟨i,j,rfl⟩ := smooth ax
    obtain ⟨u,w,rfl⟩ := smooth ay
    have eq : 2^(i+u)*5^(j+w)=2^a*5^s := by simpa [pow_add,mul_mul_mul_comm] using xy
    have v5eq := congrArg (fun t : ℕ => t.factorization 5) eq
    simp only [v5] at v5eq
    have sa : A⊆F := cover ▸ Finset.subset_union_left
    have sb : B⊆F := cover ▸ Finset.subset_union_right
    have jp : 0<j := by
      by_contra! zero
      have e0 : j=0 := by omega
      exact blocked d (by simp) A sa i (by simpa [e0] using ex)
    have next := ih (fun q hq => ps q (sb hq)) (dvd_mul_right L.prod v) ey
      (fun t ht S ss k => blocked t (by simp [ht]) S (ss.trans sb) k)
    simp only [List.length_cons]
    omega

theorem pure_tail :
    let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
    let down (F : Finset ℕ) : ℕ := ∏p∈F,p
    let wt (p : ℕ) : ℚ := 1+1/(p:ℚ)
    let mass (F : Finset ℕ) : ℚ := ∏p∈F,wt p
    let UniqueSource (F : Finset ℕ) : Prop :=
      ∀ p∈F,∀ q∈F,∀ c∈F, c∣p+1 → c∣q+1 → p=q
    ∀ {F : Finset ℕ} {U i M : ℕ} (_ps : ∀p∈F,p.Prime ∧ p≠2) (_E : U*up F=2^i*down F) (_uniq : UniqueSource F) (_ml : 4 ≤ M) (_terminal : ∀p∈F, (∃j : ℕ,p+1=2^j) → M ≤ p),
          mass F  ≤  ((M : ℚ)+1)/(M-3) := by
  intro up down wt mass UniqueSource F U i M ps E uniq ml terminal
  classical
  let β (p : ℕ) : ℚ := ((p : ℚ)+1)/(p-1)
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  have g1 (p : ℕ) (mem : g p∈F) : g p≠1 := (ps _ mem).1.ne_one
  have child (p : ℕ) (pm : p∈F) (non : g p≠1) : g p∈F := by
    obtain ⟨pr,g2,_⟩ := (hg p).2.2.1 non
    exact owns (fun q hq => (ps q hq).1) E pr g2
      (((hg p).1.trans (Finset.dvd_prod_of_mem (fun z => z+1) pm)).mul_left _)
  have dbl (p : ℕ) (pm : p∈F) (gm : g p∈F) : 2*g p ≤ p+1 :=
    two_mul_le (ps _ gm).1 (ps _ gm).2 (ps _ pm).1 (ps _ pm).2 (hg p).1
  have h := path_bound g β F.card F rfl (fun p hp => (ps p hp).1.pos)
    (fun p hp gm => by have z := dbl p hp gm;have m := (ps _ gm).1.two_le;omega)
    (fun p hp q hq gm eq => uniq _ hp _ hq _ gm (hg p).1 (eq ▸ (hg q).1))
    (fun p hp => one_add_le_B (ps p hp).1.two_le)
    (fun p hp gm => B_step (ps _ gm).1.two_le (dbl p hp gm))
  let L := F.filter (fun p => g p∉F)
  have leaf (p : ℕ) (hp : p∈L) : ∃j : ℕ,p+1=2^j := by
    obtain ⟨pm,ng⟩ := Finset.mem_filter.mp hp
    have g0 : g p=1 := by by_contra gc;exact ng (child p pm gc)
    exact two_pow_of_no_odd_prime (fun c cp c2 dd => by simpa using (hg p).2.1 g0 c cp c2 dd)
  apply h.trans (tail_bound L.card L M rfl ml (fun p hp => terminal _ (Finset.mem_filter.mp hp).1 (leaf p hp)) ?_)
  intro p hp q hq lq
  obtain ⟨u,pu⟩ := leaf p hp
  obtain ⟨v,qv⟩ := leaf q hq
  have exp : u<v := by
    by_contra! le
    have z := Nat.pow_le_pow_right (by decide : 0<2) le
    omega
  have z := Nat.pow_le_pow_right (by decide : 0<2) (show u+1 ≤ v by omega)
  rw [pow_succ] at z
  omega

theorem large_terminal {p d u : ℕ} (large : 1<d) (res : d%3=1)
    (pr : p.Prime) (above : 4^d < p) (eq : p+1=2^u) : 8*4^d-1 ≤ p := by
  let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
  have base : 2^(2*d)=4^d := by rw [pow_mul];norm_num
  have g : 2*d < u := by
    by_contra! le
    have z := Nat.pow_le_pow_right (by decide : 0<2) le
    rw [base] at z
    omega
  have up := (Nat.prime_of_pow_sub_one_prime (a:=2) (by omega : u≠1)
    (show (2^u-1).Prime from (show 2^u-1=p by omega) ▸ pr)).2
  have odd := Nat.odd_iff.mp (up.odd_of_ne_two (by omega))
  have ne : u≠2*d+1 := by
    intro e
    have z := up.eq_one_or_self_of_dvd 3 (by omega : 3∣u)
    omega
  have z := Nat.pow_le_pow_right (by decide : 0<2) (show 2*d+3 ≤ u by omega)
  rw [pow_add,base] at z
  norm_num at z
  omega

set_option maxHeartbeats 2000000 in
theorem interval_requires_five :
    let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
    let down (F : Finset ℕ) : ℕ := ∏p∈F,p
    let wt (p : ℕ) : ℚ := 1+1/(p:ℚ)
    let mass (F : Finset ℕ) : ℚ := ∏p∈F,wt p
    let UniqueSource (F : Finset ℕ) : Prop :=
      ∀ p∈F,∀ q∈F,∀ c∈F, c∣p+1 → c∣q+1 → p=q
    ∀ {F : Finset ℕ} {d q U i : ℕ} (_ps : ∀p∈F,p.Prime ∧ p≠2) (_uniq : UniqueSource F) (_cap : mass F ≤ 13/8) (_large : 1<d) (_res : d%3=1) (_ql : 3 ≤ q) (_equation : U*(4^d+1)=(4^d)^q+1),
          U*up F≠2^i*down F := by
  intro up down wt mass UniqueSource F d q U i ps uniq cap large res ql equation
  intro E
  let x := 4^d
  let t := 2*d*(q-1)
  let y := x^(q-1)
  have x4 : 4 ≤ x := Nat.pow_le_pow_right (by decide : 0<4) (show 1 ≤ d by omega)
  have ylb : x^2 ≤ y := Nat.pow_le_pow_right (by omega) (show 2 ≤ q-1 by omega)
  have yexp : 2^t=y := by simp only [t,y,x,pow_mul];norm_num
  have key : U*(x+1)=x*y+1 := by
    change U*(x+1)=x^q+1 at equation
    rw [show q=(q-1)+1 by omega,pow_succ] at equation
    simpa only [y,Nat.mul_comm] using equation
  obtain ⟨lo,hi⟩ := pure_size (fun p hp => (ps p hp).1.pos) cap E
  have Ul : y<2*U := by
    by_contra! opp
    have z := Nat.mul_le_mul_right (x+1) opp
    have xl := Nat.mul_le_mul_right y x4
    nlinarith only [z,key,xl]
  have Uu : U<y := by
    by_contra! opp
    have z := Nat.mul_le_mul_right (x+1) opp
    nlinarith only [z,key,ylb,x4]
  have it : i=t := by
    rcases lt_trichotomy i t with small|eq|big
    · have z := Nat.pow_le_pow_right (by decide : 0<2) (show i+1 ≤ t by omega)
      rw [pow_succ,yexp] at z;omega
    · exact eq
    · have z := Nat.pow_le_pow_right (by decide : 0<2) (show t+1 ≤ i by omega)
      rw [pow_succ,yexp] at z;omega
  rw [it,yexp] at E
  have above (p : ℕ) (pm : p∈F) : x<p := by
    have z := factor_le (fun p hp => (ps p hp).1.pos) E pm
    by_contra! small
    have z1 := Nat.mul_le_mul_left (y-U) small
    have diff := Nat.sub_add_cancel (Nat.le_of_lt Uu)
    nlinarith [show p*((y-U)+U)=p*y by rw [diff],show x*((y-U)+U)=x*y by rw [diff]]
  have baseE : U*up F=2^t*down F := by rw [yexp];exact E
  have tc := pure_tail ps baseE uniq (show 4 ≤ 8*x-1 by omega) (fun p pm w => by
    obtain ⟨j,eq⟩ := w
    exact large_terminal large res (ps p pm).1 (above p pm) eq)
  change mass F ≤ (((8*x-1:ℕ):ℚ)+1)/(((8*x-1:ℕ):ℚ)-3) at tc
  have dn := pos_down (fun p hp => (ps p hp).1.pos)
  rw [show mass F=(up F:ℚ)/(down F:ℚ) from mass_eq (fun p hp => (ps p hp).1.pos)] at tc
  have bottom : 1 ≤ 8*x := by omega
  push_cast [Nat.cast_sub bottom] at tc
  have cap' : up F*(8*x-4)  ≤  down F*(8*x) := by
    have big : 4  ≤  8*x := by omega
    have rr : (4:ℚ) ≤ x := by exact_mod_cast x4
    have z := (div_le_div_iff₀ (by exact_mod_cast dn : 0<(down F:ℚ)) (by linarith : 0 < 8*(x:ℚ)-1-3)).mp tc
    exact_mod_cast (show ((up F*(8*x-4):ℕ):ℚ)  ≤  ((down F*(8*x):ℕ):ℚ) by
      push_cast [Nat.cast_sub big];linarith)
  have sc := Nat.mul_le_mul_left U cap'
  rw [←Nat.mul_assoc,E] at sc
  have z : y*(8*x-4)  ≤  U*(8*x) := Nat.le_of_mul_le_mul_right (b := U*(8*x))
    (by simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using sc) dn
  have corr := Nat.mul_le_mul_right (x+1) z
  have sub := Nat.sub_add_cancel (by omega : 4 ≤ 8*x)
  have strong := Nat.mul_le_mul_left x ylb
  nlinarith [show y*(8*x-4+4)=y*(8*x) by rw [sub],
    show x*y*(8*x-4+4)=x*y*(8*x) by rw [sub],
    show 8*x*(U*(x+1))=8*x*(x*y+1) by rw [key]]

theorem pack :
    let Good (x : ℕ) := 1 < x ∧ Odd x ∧ x%3=1
    let Leftover (x : ℕ) := x=1 ∨ 1 < x ∧ Odd x ∧ x%3=2
    ∀ (L : List ℕ) (_ok : ∀x∈L,1 < x ∧ Odd x ∧ x%3≠0),
          ∃T : List ℕ, ∃r : ℕ, (∀x∈T,Good x) ∧ Leftover r ∧ T.prod*r=L.prod ∧
          L.length ≤ 2*T.length+(if r=1 then 0 else 1) := by
  intro Good Leftover L ok
  induction L with
  | nil => exact ⟨[],1,by simp,Or.inl rfl,by simp,by simp⟩
  | cons x L ih =>
    obtain ⟨T,r,good,left,prod,count⟩ := ih (fun y hy => ok y (by simp [hy]))
    obtain ⟨xl,xo,x3⟩ := ok x (by simp)
    by_cases one : x%3=1
    · exact ⟨x::T,r,by simpa using And.intro (show Good x from ⟨xl,xo,one⟩) good,
        left,by simpa [Nat.mul_assoc] using congrArg (x*·) prod,by simp;omega⟩
    have two : x%3=2 := by omega
    rcases left with rfl|⟨rl,ro,r3⟩
    · refine ⟨T,x,good,Or.inr ⟨xl,xo,two⟩,?_,?_⟩
      · simp only [mul_one] at prod
        simp [prod,Nat.mul_comm]
      · simp at count; simp [show x≠1 by omega];omega
    · refine ⟨(x*r)::T,1,?_,Or.inl rfl,?_,?_⟩
      · simp only [List.forall_mem_cons];refine ⟨⟨by nlinarith,xo.mul ro,?_⟩,good⟩
        rw [Nat.mul_mod,two,r3]
      · simp only [List.prod_cons,mul_one];rw [←prod];ring
      · simp [show r≠1 by omega] at count; simp;omega

theorem ratio_id :
    let ratio (d q : ℕ) := (4^(d*q)+1)/(4^d+1)
    ∀ {d q : ℕ} (_odd : Odd q),
          ratio d q*(4^d+1)=4^(d*q)+1 := by
  intro ratio d q odd
  apply Nat.div_mul_cancel
  simpa [pow_mul] using odd.nat_add_dvd_pow_add_pow (x:=4^d) (y:=1)

set_option maxHeartbeats 2000000 in
theorem ratios :
    let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
    let down (F : Finset ℕ) : ℕ := ∏p∈F,p
    let wt (p : ℕ) : ℚ := 1+1/(p:ℚ)
    let mass (F : Finset ℕ) : ℚ := ∏p∈F,wt p
    let UniqueSource (F : Finset ℕ) : Prop :=
      ∀ p∈F,∀ q∈F,∀ c∈F, c∣p+1 → c∣q+1 → p=q
    let Good (x : ℕ) := 1 < x ∧ Odd x ∧ x%3=1
    let Leftover (x : ℕ) := x=1 ∨ 1 < x ∧ Odd x ∧ x%3=2
    let blocked (F : Finset ℕ) (U : ℕ) :=
      ∀ T ⊆ F, ∀ i : ℕ, U*up T≠2^i*down T
    ∀ {F : Finset ℕ} (_ps : ∀p∈F,p.Prime ∧ p≠2) (_un : UniqueSource F) (_cap : mass F ≤ 13/8) (T : List ℕ) {r d : ℕ} (_dg : Good d) (_good : ∀x∈T,Good x) (_left : Leftover r),
          ∃Z : List ℕ, (∀u∈Z,blocked F u) ∧ Z.prod*(4^d+1)=4^(d*(T.prod*r))+1 ∧
          Z.length = T.length+(if r=1 then 0 else 1) := by
  intro up down wt mass UniqueSource Good Leftover blocked F ps un cap T r d dg good left
  let ratio (d q : ℕ) := (4^(d*q)+1)/(4^d+1)
  have step (d q : ℕ) (dg : Good d) (ql : 1 < q) (qo : Odd q) : blocked F (ratio d q) := by
    intro S ss i
    have uniqueS : UniqueSource S := fun x hx y hy c hc => un x (ss hx) y (ss hy) c (ss hc)
    have oddq := Nat.odd_iff.mp qo
    exact interval_requires_five (fun p hp => ps p (ss hp)) uniqueS ((submass ss).trans cap)
      dg.1 dg.2.2 (by omega : 3≤q) (by rw [←pow_mul];exact ratio_id (d:=d) qo)
  induction T generalizing d with
  | nil =>
    rcases left with rfl|⟨rl,ro,_⟩
    · exact ⟨[],by simp,by simp,by simp⟩
    · exact ⟨[ratio d r],by simpa using step d r dg rl ro,by simpa using ratio_id (d:=d) ro,
        by simp [show r≠1 by omega]⟩
  | cons x T ih =>
    obtain ⟨xl,xo,x3⟩ := good x (by simp)
    have combined : Good (d*x) := ⟨by have := dg.1;nlinarith,dg.2.1.mul xo,by rw [Nat.mul_mod,dg.2.2,x3]⟩
    obtain ⟨Z,b,prod,len⟩ := ih combined (fun y hy => good y (by simp [hy]))
    refine ⟨ratio d x::Z,by simpa using And.intro (step d x dg xl xo) b,?_,by simp [len];omega⟩
    simp only [List.prod_cons]
    calc ratio d x*Z.prod*(4^d+1) = Z.prod*(ratio d x*(4^d+1)) := by ring
         _ = 4^((d*x)*(T.prod*r))+1 := by rw [ratio_id xo,prod]
         _ = 4^(d*(x*T.prod*r))+1 := by ring_nf

set_option maxHeartbeats 2000000 in
theorem omega_of_balance :
    let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
    let down (F : Finset ℕ) : ℕ := ∏p∈F,p
    let wt (p : ℕ) : ℚ := 1+1/(p:ℚ)
    let mass (F : Finset ℕ) : ℚ := ∏p∈F,wt p
    let UniqueSource (F : Finset ℕ) : Prop :=
      ∀ p∈F,∀ q∈F,∀ c∈F, c∣p+1 → c∣q+1 → p=q
    ∀ {k u s : ℕ} {F : Finset ℕ} (_ko : Odd k) (_n3 : ¬3∣k) (_ps : ∀p∈F,p.Prime ∧ p≠2) (_n5 : 5∉F) (_un : UniqueSource F) (_cap : mass F ≤ 13/8) (_E : (4^k+1)*up F=2^u*5^(s+1)*down F),
          k.primeFactorsList.length ≤ 2*s+2 := by
  intro up down wt mass UniqueSource k u s F ko n3 ps n5 un cap E
  let blocked (F : Finset ℕ) (U : ℕ) :=
    ∀ T ⊆ F, ∀ i : ℕ, U*up T≠2^i*down T
  have oddk := Nat.odd_iff.mp ko
  have k0 : k≠0 := by omega
  have ok (p : ℕ) (hp : p∈k.primeFactorsList) : 1 < p ∧ Odd p ∧ p%3≠0 := by
    obtain ⟨pr,dv⟩ := (Nat.mem_primeFactorsList k0).mp hp
    exact ⟨pr.one_lt,pr.odd_of_ne_two (by rintro rfl;omega),
      fun eq => n3 ((Nat.dvd_of_mod_eq_zero eq).trans dv)⟩
  obtain ⟨T,r,good,left,prod,count⟩ := pack _ ok
  rw [Nat.prod_primeFactorsList k0] at prod
  cases T with
  | nil => simp only [List.length_nil] at count;split at count <;> omega
  | cons d T =>
    have dg := good d (by simp)
    obtain ⟨Z,b,zprod,zlen⟩ := ratios ps un cap T dg (fun q hq =>good q (by simp [hq])) left
    have prodk : d*(T.prod*r)=k := by simpa only [List.prod_cons,Nat.mul_assoc] using prod
    rw [prodk] at zprod
    have dv : 5∣4^d+1 := by simpa using dg.2.1.nat_add_dvd_pow_add_pow (x:=4) (y:=1)
    have dw : (5::Z).prod∣4^k+1 := by
      obtain ⟨v,hv⟩ := dv
      rw [←zprod,hv,List.prod_cons];exact ⟨v,by ring⟩
    have five : blocked F 5 := by
      intro S ss i eq
      have hit := owns (fun q hq => (ps q (ss hq)).1) eq (by decide : Nat.Prime 5)
        (by decide) (dvd_mul_right 5 _)
      exact n5 (ss hit)
    have charged := charge (5::Z) ps dw E (by simpa only [List.forall_mem_cons,blocked] using And.intro five b)
    simp only [List.length_cons] at count charged
    split at count <;> rename_i rh <;> simp [rh] at zlen <;> omega

theorem limited_product {Q : ℕ} (L : List ℕ) (h : ∀p∈L,p ≤ Q) :
    L.prod ≤ Q^L.length := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have first := h p (by simp)
    have rest := ih (fun q hq => h q (by simp [hq]))
    simpa only [List.prod_cons,List.length_cons,pow_succ,Nat.mul_comm Q] using Nat.mul_le_mul first rest

theorem component_witness {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (ha : padicValNat 2 n%4=2) (he : n.factorization 5%4=2) (n3 : ¬3∣padicValNat 2 n/2) :
    ∃ F G : Finset ℕ, Disjoint F G ∧ F∪G = (n.primeFactors.erase 2).filter (fun p => p∉({5}:Finset ℕ)) ∧
    (∃i j : ℕ, (2^(padicValNat 2 n)+1)*(∏p∈F,(p+1))=2^i*5^j*(∏p∈F,p)) ∧
    (∃i j : ℕ, (1+5^(n.factorization 5))*(∏p∈G,(p+1))=2^i*5^j*(∏p∈G,p)) ∧
    (padicValNat 2 n/2).primeFactorsList.length ≤ 2*(∑p∈F,(p+1).factorization 5)+2 := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({5}:Finset ℕ))
  let a := padicValNat 2 n
  let e := n.factorization 5
  let up (F : Finset ℕ) : ℕ := ∏p∈F,(p+1)
  let down (F : Finset ℕ) : ℕ := ∏p∈F,p
  let wt (p : ℕ) : ℚ := 1+1/(p:ℚ)
  let mass (F : Finset ℕ) : ℚ := ∏p∈F,wt p
  let units (c : ℕ) (F : Finset ℕ) : ℕ := ∑p∈F,(p+1).factorization c
  let UniqueSource (F : Finset ℕ) : Prop :=
    ∀ p∈F,∀ q∈F,∀ c∈F, c∣p+1 → c∣q+1 → p=q
  change a%4=2 at ha
  change e%4=2 at he
  obtain ⟨ps,no5,E⟩ := setup hn hs
  change (2^a+1)*(1+5^e)*up P=2^(a+1)*5^e*down P at E
  obtain ⟨F,G,X,Y,dis,cover,fx,gy,xy⟩ := split P ps _ _ _ E
  obtain ⟨i,j,rfl⟩ := smooth (xy ▸ dvd_mul_right X Y : X∣2^(a+1)*5^e)
  obtain ⟨u,v,rfl⟩ := smooth (xy ▸ dvd_mul_left Y (2^i*5^j) : Y∣2^(a+1)*5^e)
  refine ⟨F,G,dis,cover,⟨i,j,fx⟩,⟨u,v,gy⟩,?_⟩
  have subF : F⊆P := cover ▸ Finset.subset_union_left
  have subG : G⊆P := cover ▸ Finset.subset_union_right
  have PF := fun p (h : p∈F) => ps p (subF h)
  have PG := fun p (h : p∈G) => ps p (subG h)
  have ne5 (p : ℕ) (h : p∈F) : p≠5 := by rintro rfl; exact no5 (subF h)
  obtain ⟨_,_,same,_,_,_,_,_⟩ := facts ps (hK5 e) E
  have unique : UniqueSource F := fun p hp r hr c hc => same c (PF c hc).1 (PF c hc).2
    (by simpa using ne5 c hc) p (subF hp) r (subF hr)
  have seeds := seed_units ps E ha he
  have val := value (fun p hm => ⟨(PF p hm).1,ne5 p hm⟩) (by decide : Nat.Prime 5)
    (by positivity) (by positivity : 0<2^i*5^j) fx
  rw [v5,seeds.1] at val
  change j=1+units 5 F at val
  have d13 : 13∣1+5^e := (by decide : 13∣1+5^2).trans (one_add_pow_dvd_of_odd_mul he)
  have m13 := (belongs PG ⟨u,v,gy⟩ (by decide : Nat.Prime 13) (by decide) (by decide)).mp (d13.mul_right _)
  have d7 : 7∣up G := (by decide : (7:ℕ)∣13+1).trans (Finset.dvd_prod_of_mem (fun p=>p+1) m13)
  have m7 := (belongs PG ⟨u,v,gy⟩ (by decide : Nat.Prime 7) (by decide) (by decide)).mp (d7.mul_left _)
  have gf : ({7,13}:Finset ℕ)⊆G := by intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp; exact hp.elim (fun z=> z ▸ m7) (fun z=>z ▸ m13)
  have low := submass gf
  have fixedMass : mass {7,13}=16/13 := by norm_num [mass,wt,Finset.prod_insert]
  change mass {7,13} ≤ mass G at low
  rw [fixedMass] at low
  have positiveP (p : ℕ) (h : p∈P) : 0<p := (ps p h).1.pos
  have grow := Nat.mul_le_mul_right (up P) (Nat.mul_le_mul (Nat.le_succ (2^a)) (show 5^e≤1+5^e by omega))
  change 2^a*5^e*up P≤(2^a+1)*(1+5^e)*up P at grow
  rw [E] at grow
  have scale : 2^a*5^e*up P≤2^a*5^e*(2*down P) := by
    simpa only [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using grow
  have size := Nat.le_of_mul_le_mul_left scale (by positivity : 0<2^a*5^e)
  have total : mass P ≤ 2 := by
    rw [show mass P=(up P:ℚ)/(down P:ℚ) from mass_eq positiveP]
    apply (div_le_iff₀ (by exact_mod_cast pos_down positiveP : 0<(down P:ℚ))).mpr
    exact_mod_cast size
  have prod : mass F*mass G=mass P := by rw [←cover]; exact (Finset.prod_union dis).symm
  have pos : 0 ≤ mass F := Finset.prod_nonneg (fun p _ => (wt_one p).trans' (by norm_num))
  have cap : mass F≤13/8 := by
    have mul := mul_le_mul_of_nonneg_left low pos
    rw [prod] at mul
    linarith
  have exp : 4^(a/2)=2^a := by rw [show (4:ℕ)=2^2 by decide,←pow_mul,show 2*(a/2)=a by omega]
  apply omega_of_balance (Nat.odd_iff.mpr (by omega : (a/2)%2=1)) n3 PF (fun h=>no5 (subF h)) unique cap
  change (4^(a/2)+1)*up F=2^i*5^(units 5 F+1)*down F
  rw [exp,show units 5 F+1=j by omega]
  exact fx

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3.H2 := by
  classical
  intro cover fee largest
  have fixed : ∀ q ∈ ([11,23,29,47,59] : List ℕ), ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 4 = 2 → 13 ∣ n → 7 ∣ n → padicValNat 2 n % 12 ≠ 6 →
    padicValNat 2 n % 4 = 2 →
    ¬ 3 ∣ padicValNat 2 n / 2 → ¬ 5 ∣ padicValNat 2 n / 2 →
    (∀ d : ℕ, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    n.factorization 5 % 668 ≠ 334 →
    q ∣ n →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ ∃ j : ℕ, r+1 = (6*j+4)*q) → padicValNat 2 n ≤ A := by
    intro q hq
    obtain ⟨S,feeS⟩ := fee q hq
    obtain ⟨B,largestB⟩ := largest q hq S
    refine ⟨2*(B+1)^(2*S+2),?_⟩
    intro n hn hs he ev sieve ao a14 val seed e4 d13 d7 a12 a4 nd3 nd5 divs e334 qn edge
    obtain ⟨F,G,dis,cov,left,right,count⟩ := component_witness hn hs a4 e4 nd3
    have sc := feeS n hn hs he ev sieve ao a14 val seed e4 d13 d7 a12 a4 nd3 nd5 divs e334 qn edge F G dis cov left right
    have primes := largestB n hn hs he ev sieve ao a14 val seed e4 d13 d7 a12 a4 nd3 nd5 divs e334 qn edge F G dis cov left right sc
    let k := padicValNat 2 n/2
    have nz : k≠0 := by dsimp [k];omega
    have size := limited_product (Q:=B+1) k.primeFactorsList (fun p hp => by
      obtain ⟨pr,d⟩ := (Nat.mem_primeFactorsList nz).mp hp
      exact (primes p pr d).trans (Nat.le_succ B))
    rw [Nat.prod_primeFactorsList nz] at size
    change k.primeFactorsList.length ≤ _ at count
    have z := size.trans (Nat.pow_le_pow_right (Nat.succ_pos B)
      (show k.primeFactorsList.length ≤ 2*S+2 by omega))
    dsimp [k] at z;omega
  let Q := [11,23,29,47,59]
  let bound (q : ℕ) := if h : q∈Q then (fixed q h).choose else 0
  refine ⟨Q.toFinset.sup bound, ?_⟩
  intro n hn hs he ev sieve ao a14 val seed e4 d13 d7 a12 a4 nd3 nd5 divs e334
  obtain ⟨q,r,hq,_,qn,_,rp,rn,edge⟩ := cover n hn hs (by omega) e4
  have bq : padicValNat 2 n ≤ bound q := by
    dsimp only [bound]
    rw [dif_pos hq]
    exact (fixed q hq).choose_spec n hn hs he ev sieve ao a14 val seed e4 d13 d7 a12 a4 nd3 nd5 divs e334 qn ⟨r,rp,rn,edge⟩
  exact bq.trans (Finset.le_sup (List.mem_toFinset.mpr hq))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R3_H2_R1

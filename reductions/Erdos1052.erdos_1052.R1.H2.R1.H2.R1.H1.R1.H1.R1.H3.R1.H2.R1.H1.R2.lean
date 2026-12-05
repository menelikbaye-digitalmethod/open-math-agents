import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.Multiplicity

/-! A prime divisor of the sixth Fermat number forces a growing family of repeated primes. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

-- Only one copy of Q comes from the binary seed; at least seven come from odd components.
def H1 : Prop :=
  ∀ p ∈ (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089),
    ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let Q := 67280421310721
    let oddProduct := ∏ z ∈ n.primeFactors.erase 2, (1+z^n.factorization z)
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    a%128 = 64 →
    (a.Coprime 39 ∧ ¬ 713 ∣ a) →
    3 ≤ S.card → S.card ≤ 18 →
    (¬ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → S.card ≤ 8 ∧ p ≤ 36655) → p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (Q^8 ∣ n ∧ 8 ∣ n.factorization Q) →
    (274177 ^ 8 ∣ n ∧ 8 ∣ n.factorization 274177) →
    (S.card = 3 → (∀ r : ℕ, r.Prime → r ∣ a/64 → 41 ≤ r) ∧
      256 ∣ n.factorization Q ∧ 2048 ∣ n.factorization 274177 ∧ 3188 ≤ p ∧ (7927 ∣ n ∧ ¬7927^2 ∣ n) ∧
      (let q := if p % 3 = 1 then 2*p-1 else 4*p-1
       q.Prime ∧ q ∣ n ∧ ¬ q^2 ∣ n ∧ q+1 < 24073)) → (¬Q ∣ a/64) →
    padicValNat Q (2^a+1)=1 → Q^7 ∣ oddProduct → oddProduct.factorization Q+1=n.factorization Q → a ≤ A

-- A fixed positive valuation generates a separate even-multiplicity prime at every level.
def H2 : Prop :=
  ∀ p ∈ (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089),
    ∀ j : Fin 15, ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let Q := 67280421310721
    let k := j.val+1
    let oddProduct := ∏ z ∈ n.primeFactors.erase 2, (1+z^n.factorization z)
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097 →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - N.card)) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2^a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    (3 ∣ n ∧ 5 ∣ n ∧ 7 ∣ n ∧ 19 ∣ n ∧ 31 ∣ n ∧ 223 ∣ n ∧ 991 ∣ n ∧ 1783 ∣ n) →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    a%128 = 64 →
    (a.Coprime 39 ∧ ¬ 713 ∣ a) →
    3 ≤ S.card → S.card ≤ 18 →
    (¬ (7927 ∣ n ∧ ¬ 7927 ^ 2 ∣ n) → S.card ≤ 8 ∧ p ≤ 36655) → p ∈ S → (∀ z ∈ S, z ≠ 137089 → p ≤ z) →
    (Q^8 ∣ n ∧ 8 ∣ n.factorization Q) →
    (274177 ^ 8 ∣ n ∧ 8 ∣ n.factorization 274177) →
    padicValNat Q (a/64)=k → k+3 ≤ S.card →
    (∃ F : Fin k → ℕ, Function.Injective F ∧ ∀ i, F i ∈ S \ {p,274177,Q} ∧ F i%3=2 ∧
      F i ∣ 2^a+1 ∧ orderOf (2 : ZMod (F i))=128*Q^(i.val+1) ∧ 128*Q^(i.val+1) ∣ F i-1) →
    padicValNat Q (2^a+1)=1+k → oddProduct.factorization Q+(1+k)=n.factorization Q → a ≤ A

lemma odd_add_dvd {x k : ℕ} (h : Odd k) : x+1 ∣ x^k+1 := by
  simpa using h.nat_add_dvd_pow_add_pow x 1

lemma quotient_valuation {x k q c : ℕ} (hq : q.Prime) (hodd : Odd q) (hk : Odd k)
    (hd : q ∣ x+1) (hc : (x+1)*c=x^k+1) : padicValNat q c = padicValNat q k := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hx : ¬q ∣ x := fun h => hq.not_dvd_one ((Nat.dvd_add_right h).mp hd)
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have eq := padicValNat.pow_add_pow (p:=q) (x:=x) (y:=1) hodd hd hx hk
  rw [one_pow,←hc,padicValNat.mul (by omega) hc0] at eq
  omega

lemma new_prime {x Q : ℕ} (primeQ : Q.Prime) (oddQ : Odd Q) (modQ : Q%3=2)
    (evenX : Even x) (modX : x%3=1) (hd : Q ∣ x+1) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r%3=2 ∧ r ∣ x^Q+1 ∧ ¬ r ∣ x+1 := by
  haveI : Fact Q.Prime := ⟨primeQ⟩
  obtain ⟨c,hc⟩ := odd_add_dvd (x:=x) oddQ
  have hc0 : c≠0 := by rintro rfl; simp at hc
  have val := quotient_valuation primeQ oddQ oddQ hd hc.symm
  rw [padicValNat.self primeQ.one_lt] at val
  obtain ⟨d,hdc⟩ := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat Q c by omega)
  have d0 : d≠0 := by rintro rfl; simp_all
  have hQd : ¬ Q ∣ d := by
    intro h
    have le := one_le_padicValNat_of_dvd d0 h
    rw [hdc,padicValNat.mul primeQ.ne_zero d0,padicValNat.self primeQ.one_lt] at val
    omega
  have xpow : x^Q%3=1 := by simp [Nat.pow_mod x Q 3,modX]
  have eqmod := congrArg (fun n => n%3) hc
  change (x^Q+1)%3=((x+1)*c)%3 at eqmod
  rw [hdc,Nat.mul_mod (x+1),Nat.add_mod x,Nat.mul_mod Q,modQ,modX] at eqmod
  rw [Nat.add_mod (x^Q),xpow] at eqmod
  have dmod : d%3=2 := by
    by_contra bad
    have : d%3=0 ∨ d%3=1 := by omega
    rcases this with h|h <;> norm_num [h] at eqmod
  obtain ⟨r,pr,rd,rm⟩ := exists_prime_mod3 d dmod
  have rc : r ∣ c := hdc ▸ rd.trans (dvd_mul_left _ _)
  have rfull : r ∣ x^Q+1 := hc ▸ rc.trans (dvd_mul_left _ _)
  have r2 : r≠2 := by
    rintro rfl
    have h2x : 2 ∣ x := even_iff_two_dvd.mp evenX
    have h2p : 2 ∣ x^Q := h2x.trans (dvd_pow_self x primeQ.ne_zero)
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right h2p).mp rfull)
  refine ⟨r,pr,r2,rm,rfull,?_⟩
  intro hrx
  haveI : Fact r.Prime := ⟨pr⟩
  have vr := quotient_valuation pr (pr.odd_of_ne_two r2) oddQ hrx hc.symm
  have pn : ¬r ∣ Q := fun h => hQd ((Nat.prime_dvd_prime_iff_eq pr primeQ).mp h ▸ rd)
  rw [padicValNat.eq_zero_of_not_dvd pn] at vr
  have := one_le_padicValNat_of_dvd hc0 rc
  omega

lemma to_neg_one {r a : ℕ} : r ∣ 2^a+1 ↔ (2 : ZMod r)^a = -1 := by
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast
  exact eq_neg_iff_add_eq_zero.symm

lemma primitive_order {r Q i : ℕ} (pr : r.Prime) (r2 : r≠2) (primeQ : Q.Prime)
    (h : r ∣ 2^(64*Q^(i+1))+1) (prev : ¬r ∣ 2^(64*Q^i)+1) :
    orderOf (2 : ZMod r) = 128*Q^(i+1) := by
  haveI : Fact r.Prime := ⟨pr⟩
  have neg_ne : (-1 : ZMod r) ≠ 1 := by
    intro eq
    have zero : (2 : ZMod r) = 0 := by linear_combination -eq
    exact r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp zero))
  have hneg := to_neg_one.mp h
  have hprev := fun hh => prev (to_neg_one.mpr hh)
  have half : 128*Q^(i+1) = (64*Q^(i+1))*2 := by ring
  have drop : 128*Q^(i+1) = (128*Q^i)*Q := by ring
  apply orderOf_eq_of_pow_and_pow_div_prime (by have := primeQ.pos; positivity)
  · rw [half,pow_mul,hneg]
    norm_num
  intro p pp pd
  rcases pp.dvd_mul.mp pd with p128|pQ
  · have p2 := pp.dvd_of_dvd_pow (show p ∣ 2^7 from p128)
    rw [(Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp p2,half,Nat.mul_div_cancel _ (by decide)]
    exact hneg ▸ neg_ne
  · rw [(Nat.prime_dvd_prime_iff_eq pp primeQ).mp (pp.dvd_of_dvd_pow pQ),drop,Nat.mul_div_cancel _ primeQ.pos]
    intro eq
    rw [show 128*Q^i=(64*Q^i)*2 by ring,pow_mul] at eq
    rcases sq_eq_one_iff.mp eq with one|minus
    · rw [pow_succ,←Nat.mul_assoc,pow_mul,one,one_pow] at hneg
      exact neg_ne hneg.symm
    · exact hprev minus

lemma stage {Q i : ℕ} (primeQ : Q.Prime) (oddQ : Odd Q) (modQ : Q%3=2)
    (base : Q ∣ 2^64+1) :
    ∃ r : ℕ, r.Prime ∧ r%3=2 ∧ r ∣ 2^(64*Q^(i+1))+1 ∧
      orderOf (2 : ZMod r) = 128*Q^(i+1) ∧ 128*Q^(i+1) ∣ r-1 := by
  let x := 2^(64*Q^i)
  have xpos : 0 < 64*Q^i := by have := primeQ.pos; positivity
  have evenX : Even x := even_iff_two_dvd.mpr (dvd_pow_self 2 xpos.ne')
  have xmod : x%3=1 := by
    change (2^(64*Q^i))%3=1
    rw [pow_mul,Nat.pow_mod]
    norm_num
  have base' : Q ∣ x+1 := by
    dsimp [x]
    rw [pow_mul]
    exact base.trans (odd_add_dvd (oddQ.pow))
  obtain ⟨r,pr,r2,rm,rf,rp⟩ := new_prime primeQ oddQ modQ evenX xmod base'
  have rr : r ∣ 2^(64*Q^(i+1))+1 := by
    rwa [pow_succ,←Nat.mul_assoc,pow_mul]
  have ord := primitive_order pr r2 primeQ rr rp
  refine ⟨r,pr,rm,rr,ord,?_⟩
  have cop := ((Nat.coprime_primes pr Nat.prime_two).mpr r2).symm
  have m : 2^(r-1) ≡ 1 [MOD r] := by
    rw [←Nat.totient_prime pr]
    exact Nat.ModEq.pow_totient cop
  have z := (ZMod.natCast_eq_natCast_iff _ _ _).mpr m
  push_cast at z
  exact ord ▸ orderOf_dvd_of_pow_eq_one z

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1 (prime_67280421310721 repeated_of_seed_mod_three)



lemma stage_seed {a i : ℕ} (ha : a%128=64) (h : 67280421310721^(i+1) ∣ a/64) :
    ∃ r : ℕ, r.Prime ∧ r%3=2 ∧ r ∣ 2^a+1 ∧
      orderOf (2 : ZMod r) = 128*67280421310721^(i+1) ∧ 128*67280421310721^(i+1) ∣ r-1 := by
  have ao : Odd (a/64) := ⟨a/128,by omega⟩
  obtain ⟨u,hu⟩ := h
  have uo : Odd u := Odd.of_dvd_nat ao (hu ▸ dvd_mul_left _ _)
  obtain ⟨r,pr,rm,hd,order,cong⟩ := stage (i:=i) (Q:=67280421310721) prime_67280421310721
    (by decide) (by decide) (by norm_num)
  have ae : a = 64*(67280421310721^(i+1)*u) := by rw [←hu]; omega
  refine ⟨r,pr,rm,hd.trans ?_,order,cong⟩
  rw [ae,←Nat.mul_assoc,pow_mul 2 (64*67280421310721^(i+1)) u]
  exact odd_add_dvd uo

lemma family {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r≠2 ∧ r^2 ∣ n)
    (hz : ∀ r ∈ S, 128 ≤ r) (ha : padicValNat 2 n % 128 = 64) (h5 : 5 ∣ n)
    (hp : p ≤ 201259) (k : ℕ) (hk : 67280421310721^k ∣ padicValNat 2 n / 64) :
    ∃ F : Fin k → ℕ, Function.Injective F ∧ ∀ i,
      F i ∈ S \ {p,274177,67280421310721} ∧ F i % 3=2 ∧ F i ∣ 2^padicValNat 2 n + 1 ∧
      orderOf (2 : ZMod (F i)) = 128*67280421310721^(i.val+1) ∧ 128*67280421310721^(i.val+1) ∣ F i-1 := by
  classical
  have step (i : Fin k) := stage_seed (i:=i.val) ha ((pow_dvd_pow 67280421310721 (show i.val+1 ≤ k by omega)).trans hk)
  choose F primeF modF dvdF ordF congF using step
  have inj : Function.Injective F := by
    intro i j h
    have eq := congrArg (fun r : ℕ => orderOf (2 : ZMod r)) h
    change orderOf (2 : ZMod (F i)) = orderOf (2 : ZMod (F j)) at eq
    rw [ordF i,ordF j] at eq
    have poweq : 67280421310721^(i.val+1)=67280421310721^(j.val+1) := by omega
    have e := Nat.pow_right_injective (by decide : 2 ≤ 67280421310721) poweq
    exact Fin.ext (by omega)
  refine ⟨F,inj,fun i => ⟨Finset.mem_sdiff.mpr ⟨repeated_of_seed_mod_three hn hs hz ha h5 (primeF i) (dvdF i) (modF i),?_⟩,modF i,dvdF i,ordF i,congF i⟩⟩
  have fl := (primeF i).two_le
  have lo := Nat.le_of_dvd (show 0 < F i-1 by omega) (congF i)
  have qlo : 67280421310721 ≤ 67280421310721^(i.val+1) := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < 67280421310721) (show 1 ≤ i.val+1 by omega))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
  change 128*67280421310721^(i.val+1) ≤ F i-1 at lo
  omega

lemma count {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ r, r ∈ S ↔ r.Prime ∧ r≠2 ∧ r^2 ∣ n)
    (hz : ∀ r ∈ S, 128 ≤ r) (ha : padicValNat 2 n % 128 = 64) (h5 : 5 ∣ n)
    (hp : p ≤ 201259) (pm : p ∈ S) (am : 274177 ∈ S) (qm : 67280421310721 ∈ S) :
    padicValNat 67280421310721 (padicValNat 2 n / 64) + 3 ≤ S.card := by
  classical
  let k := padicValNat 67280421310721 (padicValNat 2 n /64)
  obtain ⟨F,inj,hF⟩ := family hn hs hz ha h5 hp k (pow_padicValNat_dvd)
  let T : Finset ℕ := {p,274177,67280421310721}
  have ST : T ⊆ S := by simpa [T,Finset.insert_subset_iff] using And.intro pm (And.intro am qm)
  have tc : T.card=3 := by
    have pA : p≠274177 := by omega
    have pQ : p≠67280421310721 := by omega
    simp [T,pA,pQ,show (274177:ℕ)≠67280421310721 by decide]
  have sub : Finset.univ.image F ⊆ S \ T := by
    intro r h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact (hF i).1
  have hle := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,Finset.card_sdiff_of_subset ST,tc] at hle
  have fin := Finset.card_le_card ST
  change k+3 ≤ S.card
  omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1 (prime_67280421310721)

lemma base_val : padicValNat 67280421310721 (2^64+1) = 1 := by
  letI : Fact (Nat.Prime 67280421310721) := ⟨prime_67280421310721⟩
  rw [show (2:ℕ)^64+1 = 67280421310721*274177 by norm_num,padicValNat.mul (by decide) (by decide),
    padicValNat.self (by decide),padicValNat.eq_zero_of_not_dvd (by decide : ¬67280421310721 ∣ 274177)]

lemma binary_val {a : ℕ} (ha : a%128=64) :
    padicValNat 67280421310721 (2^a+1) = 1 + padicValNat 67280421310721 (a/64) := by
  letI : Fact (Nat.Prime 67280421310721) := ⟨prime_67280421310721⟩
  have he : Odd (a/64) := ⟨a/128,by omega⟩
  have hv := padicValNat.pow_add_pow (p:=67280421310721) (x:=2^64) (y:=1) (by decide) (by decide) (by decide) he
  rw [one_pow,←pow_mul,show 64*(a/64)=a by omega,base_val] at hv
  exact hv

lemma ledger {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n%128=64) :
    (∏ z ∈ n.primeFactors.erase 2, (1+z^n.factorization z)).factorization 67280421310721 +
      (1+padicValNat 67280421310721 (padicValNat 2 n/64)) = n.factorization 67280421310721 := by
  letI : Fact (Nat.Prime 67280421310721) := ⟨prime_67280421310721⟩
  have h2 := dvd_of_one_le_padicValNat (show 1 ≤ padicValNat 2 n by omega)
  have two := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hn.2.ne'⟩
  have he := Finset.mul_prod_erase n.primeFactors (fun z => 1+z^n.factorization z) two
  rw [prod_eq_two_mul hn,Nat.factorization_def n Nat.prime_two] at he
  let T := ∏ z ∈ n.primeFactors.erase 2, (1+z^n.factorization z)
  have tpos : 0 < T := Finset.prod_pos (fun z _ => by positivity)
  have e : (1+2^padicValNat 2 n)*T=2*n := he
  have vf := congrArg (padicValNat 67280421310721) e
  change padicValNat 67280421310721 ((1+2^padicValNat 2 n)*T)=padicValNat 67280421310721 (2*n) at vf
  rw [padicValNat.mul (by positivity) tpos.ne',padicValNat.mul (by decide) hn.2.ne',
    padicValNat.eq_zero_of_not_dvd (by decide : ¬67280421310721 ∣ 2),zero_add,add_comm 1,
    binary_val ha] at vf
  change T.factorization 67280421310721 + (1+_) = n.factorization 67280421310721
  rw [Nat.factorization_def T (show (Nat.Prime 67280421310721) from prime_67280421310721),Nat.factorization_def n (show (Nat.Prime 67280421310721) from prime_67280421310721)]
  omega

lemma oddPart_ne_zero {a : ℕ} (ha : a%128=64) : a/64≠0 := by omega

lemma seven_le {v k e : ℕ} (hk : k=0) (he : 8 ≤ e) (sum : v+(1+k)=e) : 7 ≤ v := by omega

lemma index_lt {k c : ℕ} (h : k+3 ≤ c) (hc : c ≤ 18) : k-1 < 15 := by omega

lemma restore_index {k : ℕ} (h : k≠0) : k-1+1=k := by omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  intro h0 hpos p hp
  obtain ⟨A,hA⟩ := h0 p hp
  choose C hC using hpos p hp
  refine ⟨max A (Finset.univ.sup C),?_⟩
  intro n hn S hs hz up residues small known thick ha cop lo hi absent pm least q8 b8 triple
  let Q : ℕ := 67280421310721
  let a := padicValNat 2 n
  let k := padicValNat Q (a/64)
  let T := ∏ z ∈ n.primeFactors.erase 2,(1+z^n.factorization z)
  have qp : Q.Prime := prime_67280421310721
  haveI : Fact Q.Prime := ⟨qp⟩
  have qmem := (hs Q).mpr ⟨qp,by decide,(pow_dvd_pow Q (by decide : 2 ≤ 8)).trans q8.1⟩
  have bmem := (hs 274177).mpr ⟨by norm_num,by decide,(pow_dvd_pow 274177 (by decide : 2 ≤ 8)).trans b8.1⟩
  have h5 := known.2.1
  have pcap := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
  have price : k+3 ≤ S.card := count hn hs (fun z hz' => (hz z hz').1) ha h5 pcap pm bmem qmem
  have bin : padicValNat Q (2^a+1)=1+k := binary_val ha
  have led : T.factorization Q+(1+k)=n.factorization Q := ledger hn ha
  by_cases zero : k=0
  · have neq : ¬Q ∣ a/64 := by
      intro d
      have vv := one_le_padicValNat_of_dvd (oddPart_ne_zero ha) d
      change 1 ≤ k at vv
      rw [zero] at vv
      exact Nat.not_succ_le_zero 0 vv
    have e8 : 8 ≤ n.factorization Q := (qp.pow_dvd_iff_le_factorization hn.2.ne').mp q8.1
    have tpos : 0<T := Finset.prod_pos (fun x _ => Nat.add_pos_left Nat.zero_lt_one _)
    have qt : Q^7 ∣ T := (qp.pow_dvd_iff_le_factorization tpos.ne').mpr (seven_le zero e8 led)
    have h := hA n hn S hs hz up residues small known thick ha cop lo hi absent pm least q8 b8 triple
      neq (by simpa [zero] using bin) qt (by simpa [zero] using led)
    exact h.trans (le_max_left _ _)
  · let j : Fin 15 := ⟨k-1,index_lt price hi⟩
    have ej : j.val+1=k := restore_index zero
    have fam := family (p:=p) hn hs (fun z hz' => (hz z hz').1) ha h5 pcap k pow_padicValNat_dvd
    have H := hC j n hn S hs hz up residues small known thick ha cop lo hi absent pm least q8 b8
    rw [ej] at H
    have bound := H rfl price fam bin led
    exact bound.trans ((Finset.le_sup (f:=C) (Finset.mem_univ j)).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R2

import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R2
import Mathlib.Data.Fintype.BigOperators

/-! Remove a bounded part of the odd multiplier from the exponent in the
positive sixth-Fermat valuation branch of Erdős 1052. Write the exponent as
64 Q^k d, and set b = 2^(64 Q^k). Iterating the parent reduction's new-prime
lemma shows that all prime factors of d shared with b+1 and congruent to 2
modulo 3, counted with multiplicity, use distinct members of the repeated
support outside b+1. This bounds their product by (b+1)^18. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R2 (new_prime odd_add_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1 (repeated_of_seed_mod_three)

/-- Raising an even base to successive powers of a seed prime forces a prime
of order exactly twice the corresponding prime power. -/
lemma lift_stage {b t : ℕ} (ht : t.Prime) (htOdd : Odd t) (ht3 : t%3=2)
    (hb : Even b) (hb3 : b%3=1) (hd : t ∣ b+1) (j : ℕ) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r%3=2 ∧ r ∣ b^(t^(j+1))+1 ∧
      orderOf (b : ZMod r) = 2*t^(j+1) := by
  have stageOdd : Odd (t^j) := htOdd.pow
  have stageEven : Even (b^(t^j)) := hb.pow_of_ne_zero (pow_ne_zero j ht.ne_zero)
  have stageMod : b^(t^j)%3=1 := by rw [Nat.pow_mod]; simp [hb3]
  have baseDvd : t ∣ b^(t^j)+1 := hd.trans (odd_add_dvd stageOdd)
  obtain ⟨r,hr,hr2,hr3,full,prev⟩ := new_prime ht htOdd ht3 stageEven stageMod baseDvd
  have full' : r ∣ b^(t^(j+1))+1 := by rwa [pow_succ,pow_mul]
  have : Fact r.Prime := ⟨hr⟩
  have cast_neg (e : ℕ) : r ∣ b^e+1 ↔ (b : ZMod r)^e = -1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact eq_neg_iff_add_eq_zero.symm
  have neg_ne : (-1 : ZMod r) ≠ 1 := by
    intro he
    have z : (2 : ZMod r) = 0 := by linear_combination -he
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 r).mp z))
  have neg := (cast_neg _).mp full'
  refine ⟨r,hr,hr2,hr3,full',orderOf_eq_of_pow_and_pow_div_prime (by have := ht.pos; positivity) ?_ ?_⟩
  · rw [mul_comm,pow_mul,neg]; norm_num
  intro p hp hdiv
  rcases hp.dvd_mul.mp hdiv with h2 | ht'
  · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2,Nat.mul_div_cancel_left _ (by decide),neg]
    exact neg_ne
  · have pt := (Nat.prime_dvd_prime_iff_eq hp ht).mp (hp.dvd_of_dvd_pow ht')
    rw [pt,pow_succ,←Nat.mul_assoc,Nat.mul_div_cancel _ ht.pos,mul_comm,pow_mul]
    intro h
    rcases sq_eq_one_iff.mp h with one | minus
    · rw [pow_succ,pow_mul,one,one_pow] at neg
      exact neg_ne neg.symm
    · exact prev ((cast_neg _).mpr minus)

/-- All children of all seed primes are distinct. Their multiplicities in the
exponent multiplier are therefore charged against the same finite support. -/
lemma count_lifts {b d : ℕ} {S T : Finset ℕ}
    (parents : ∀ t ∈ T, t.Prime ∧ Odd t ∧ t%3=2 ∧ t ∣ b+1)
    (hb : Even b) (hb3 : b%3=1) (hodd : Odd d)
    (closed : ∀ r : ℕ, r.Prime → r%3=2 → r ∣ b^d+1 → r ∈ S) :
    (∑ t ∈ T, padicValNat t d) ≤ (S.filter (fun r => ¬ r ∣ b+1)).card := by
  classical
  let I := (t : T) × Fin (padicValNat t.val d)
  have step (x : I) := lift_stage (parents x.1 x.1.property).1
    (parents x.1 x.1.property).2.1 (parents x.1 x.1.property).2.2.1
    hb hb3 (parents x.1 x.1.property).2.2.2 x.2.val
  choose R primeR nonTwo modR divR ordR using step
  have inj : Function.Injective R := by
    rintro ⟨t,i⟩ ⟨u,j⟩ hij
    have same := congrArg (fun r : ℕ => orderOf (b : ZMod r)) hij
    change orderOf (b : ZMod (R ⟨t,i⟩)) = orderOf (b : ZMod (R ⟨u,j⟩)) at same
    rw [ordR,ordR] at same
    have eqp : t.val^(i.val+1) = u.val^(j.val+1) := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) same
    have ht := (parents t t.property).1
    have hu := (parents u u.property).1
    have td : t.val ∣ u.val^(j.val+1) := eqp ▸ dvd_pow_self t.val (by omega : i.val+1≠0)
    have tu : t = u := Subtype.ext ((Nat.prime_dvd_prime_iff_eq ht hu).mp (ht.dvd_of_dvd_pow td))
    subst u
    have e := Nat.pow_right_injective ht.two_le eqp
    have ij : i = j := Fin.ext (by omega)
    subst j
    rfl
  have sub : Finset.univ.image R ⊆ S.filter (fun r => ¬r ∣ b+1) := by
    intro r hr
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hr
    let t := x.1.val
    let i := x.2.val
    have height : i+1 ≤ padicValNat t d := x.2.isLt
    have div : t^(i+1) ∣ d := (pow_dvd_pow t height).trans pow_padicValNat_dvd
    obtain ⟨u,hu⟩ := div
    have uodd : Odd u := Odd.of_dvd_nat hodd (hu ▸ dvd_mul_left _ _)
    have toFull : b^(t^(i+1))+1 ∣ b^d+1 := by rw [hu,pow_mul]; exact odd_add_dvd uodd
    refine Finset.mem_filter.mpr ⟨closed _ (primeR x) (modR x) ((divR x).trans toFull),?_⟩
    intro hbase
    have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hbase
    push_cast at hcast
    have neg : (b : ZMod (R x)) = -1 := eq_neg_of_add_eq_zero_left hcast
    have pow2 : (b : ZMod (R x))^2 = 1 := by rw [neg]; norm_num
    have bound := Nat.le_of_dvd (by decide : 0 < 2) (orderOf_dvd_of_pow_eq_one pow2)
    rw [ordR x] at bound
    change 2*t^(i+1) ≤ 2 at bound
    have lo : t ≤ t^(i+1) := Nat.le_self_pow (by omega) t
    have ht : 2 ≤ t := (parents t x.1.property).1.two_le
    omega
  have lim := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ] at lim
  rw [← Finset.sum_attach T (fun t : ℕ => padicValNat t d)]
  simpa [I,Fintype.card_sigma] using lim

/-- Prime powers from the seed whose primes are 2 modulo 3 have a uniform
product bound. Only the two complementary parts still have to be bounded. -/
lemma bound_multiplier {b d U V : ℕ} {S : Finset ℕ}
    (hb : Even b) (hb3 : b%3=1) (hodd : Odd d)
    (closed : ∀ r : ℕ, r.Prime → r%3=2 → r ∣ b^d+1 → r ∈ S)
    (hsize : S.card ≤ 18)
    (shared : (∏ r ∈ (d.primeFactors.filter (fun r => r ∣ b+1)).filter
      (fun r => r%3≠2), r^d.factorization r) ≤ U)
    (outside : (∏ r ∈ d.primeFactors.filter (fun r => ¬r ∣ b+1), r^d.factorization r) ≤ V) :
    d ≤ ((b+1)^18*U)*V := by
  classical
  let common := d.primeFactors.filter (fun r => r ∣ b+1)
  let T := common.filter (fun r => r%3=2)
  have parents : ∀ r ∈ T, r.Prime ∧ Odd r ∧ r%3=2 ∧ r ∣ b+1 := by
    intro r hr
    obtain ⟨hc,hm⟩ := Finset.mem_filter.mp hr
    obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hc
    have pr := Nat.prime_of_mem_primeFactors hp
    have ne2 : r ≠ 2 := by rintro rfl; have := even_iff_two_dvd.mp hb; omega
    exact ⟨pr,pr.odd_of_ne_two ne2,hm,hd⟩
  have budget := (count_lifts parents hb hb3 hodd closed).trans
    ((Finset.card_filter_le _ _).trans hsize)
  have exponent : (∑ r ∈ T, d.factorization r) ≤ 18 := by
    have eq := Finset.sum_congr (s₁ := T) rfl (fun r hr => Nat.factorization_def d (parents r hr).1)
    exact eq.trans_le budget
  have controlled : (∏ r ∈ T,r^d.factorization r) ≤ (b+1)^18 := calc
    _ ≤ ∏ r ∈ T,(b+1)^d.factorization r := by
      apply Finset.prod_le_prod'
      intro r hr
      exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.succ_pos _) (parents r hr).2.2.2) _
    _ = (b+1)^(∑ r ∈ T,d.factorization r) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) exponent
  have dn : d ≠ 0 := by rintro rfl; simp at hodd
  have decomp := Nat.prod_primeFactors_pow_factorization dn
  rw [← Finset.prod_filter_mul_prod_filter_not d.primeFactors (fun r => r ∣ b+1),
      ← Finset.prod_filter_mul_prod_filter_not common (fun r => r%3=2)] at decomp
  calc
    d = _ := decomp
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul controlled shared) outside

/-- Bound the part shared with the fixed seed whose primes are 1 modulo 3. -/
def H1 : Prop :=
  ∀ p ∈ (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089),
    ∀ j : Fin 15, ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let Q := 67280421310721
    let k := j.val+1
    let d := a/64 / Q^k
    let b := 2^(64*Q^k)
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
    padicValNat Q (2^a+1)=1+k → oddProduct.factorization Q+(1+k)=n.factorization Q → (∏ r ∈ (d.primeFactors.filter (fun r => r ∣ b+1)).filter
      (fun r => r%3≠2), r^d.factorization r) ≤ A

/-- Bound the part supported outside the fixed seed. -/
def H2 : Prop :=
  ∀ p ∈ (Finset.Icc 3151 201259).filter (fun p : ℕ ↦ p.Prime ∧ p ≠ 137089),
    ∀ j : Fin 15, ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let Q := 67280421310721
    let k := j.val+1
    let d := a/64 / Q^k
    let b := 2^(64*Q^k)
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
    padicValNat Q (2^a+1)=1+k → oddProduct.factorization Q+(1+k)=n.factorization Q → (∏ r ∈ d.primeFactors.filter (fun r => ¬r ∣ b+1), r^d.factorization r) ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R2.H2 := by
  intro sharedBound outsideBound p hp j
  obtain ⟨U,hU⟩ := sharedBound p hp j
  obtain ⟨V,hV⟩ := outsideBound p hp j
  let Q : ℕ := 67280421310721
  let k := j.val+1
  let e := 64*Q^k
  let b := 2^e
  refine ⟨e*(((b+1)^18*U)*V), ?_⟩
  intro n a₀ q₀ k₀ oddProduct perfect S hS large ratio extended small factors thick ha cop minSize maxSize
    cut pm least powerQ powerP valQ count firstFamily seedVal balance
  let a := padicValNat 2 n
  let d := a/64 / Q^k
  have qval : padicValNat Q (a/64) = k := valQ
  have divides : Q^k ∣ a/64 := qval ▸ pow_padicValNat_dvd
  have mult : Q^k*d = a/64 := Nat.mul_div_cancel' divides
  have residue : a%128=64 := ha
  have split64 (w : ℕ) (hw : w%128=64) : w=64*(w/64) ∧ Odd (w/64) := by
    clear * - hw
    exact ⟨by omega,⟨w/128,by omega⟩⟩
  have ae : a=e*d := by
    change a=64*Q^k*d
    rw [Nat.mul_assoc,mult]
    exact (split64 a residue).1
  have od : Odd d := Odd.of_dvd_nat (split64 a residue).2
    (mult ▸ dvd_mul_left _ _)
  have ep : e ≠ 0 := by dsimp [e,Q]; positivity
  have evenB : Even b := even_iff_two_dvd.mpr (dvd_pow_self 2 ep)
  have modB : b%3=1 := by
    change 2^(64*Q^k)%3=1
    rw [pow_mul,Nat.pow_mod]
    norm_num
  have closed : ∀ r : ℕ, r.Prime → r%3=2 → r ∣ b^d+1 → r ∈ S := by
    intro r pr rm rd
    apply repeated_of_seed_mod_three perfect hS (fun z hz => (large z hz).1) ha factors.2.1 pr _ rm
    change r ∣ 2^a+1
    rwa [ae,pow_mul]
  have shared := hU n perfect S hS large ratio extended small factors thick ha cop minSize maxSize
    cut pm least powerQ powerP valQ count firstFamily seedVal balance
  have outside := hV n perfect S hS large ratio extended small factors thick ha cop minSize maxSize
    cut pm least powerQ powerP valQ count firstFamily seedVal balance
  have lim := bound_multiplier (b:=b) (d:=d) evenB modB od closed maxSize shared outside
  change a ≤ _
  rw [ae]
  exact Nat.mul_le_mul_left _ lim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R2_H2_R1

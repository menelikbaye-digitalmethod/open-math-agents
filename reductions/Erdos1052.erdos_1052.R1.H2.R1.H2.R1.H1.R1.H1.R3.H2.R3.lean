import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2.R3 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R3.H2
-- Credit: @bennybuoy

/-! Write a = v₂(n) and t = a/64. Every prime shared by t and the binary
component 2^a+1 occurs in the repeated-prime set. For shared primes equal to
two modulo three, each additional level of the prime power produces a new
residue-two divisor, bounding its multiplicity in t. Finally the largest
shared prime can be removed from the index while retaining every smaller
shared divisor. This bounds the entire index from the three hypotheses.

The lifting argument for residue-two factors adapts the argument for
67280421310721 in the earlier 223 and 991 branch. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3 facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (core_setup big_notMem)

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

lemma kernel_pointwise_budget {S : Finset ℕ} {p : ℕ} (hp : p ∈ S)
    (hz : ∀ z ∈ S, S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    2101 * S.card + 6299 ≤ 4 * p := by
  let f (w : ℕ) : ℚ := ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))
  have hden (w : ℕ) (hw : w ∈ S) : 0 < (w : ℚ) - 2 - S.card := by
    have ha : (S.card : ℚ) + 3 ≤ w := by exact_mod_cast hz w hw
    linarith
  have hOne (w : ℕ) (hw : w ∈ S) : 1 ≤ f w := by
    apply (le_div_iff₀ (hden w hw)).2
    have : (0 : ℚ) ≤ S.card := by positivity
    linarith
  have hsub : {p} ⊆ S := Finset.singleton_subset_iff.mpr hp
  have hle : f p ≤ ∏ w ∈ S, f w := by
    simpa using Finset.prod_le_prod_of_subset_of_one_le (f := f) hsub
      (fun w hw ↦ (by norm_num : (0 : ℚ) ≤ 1).trans (hOne w (hsub hw)))
      (fun w hw _ ↦ hOne w hw)
  have h := hle.trans hupper
  change ((p : ℚ) + 1) / ((p : ℚ) - 2 - S.card) ≤ 2101 / 2097 at h
  exact_mod_cast (show 2101 * (S.card : ℚ) + 6299 ≤ 4 * p by
    linarith only [(div_le_iff₀ (hden p hp)).mp h])


lemma residue_subset {x y : ℕ} (hd : x ∣ y) (hy : y ≠ 0) :
    (x.primeFactors.filter (fun r => r % 3 = 2)) ⊆ (y.primeFactors.filter (fun r => r % 3 = 2)) := by
  intro r hr
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors hm, (Nat.dvd_of_mem_primeFactors hm).trans hd, hy⟩, he⟩

/-- Each successive power of Q adds a new prime equal to two modulo three. -/
lemma levels {Q b : ℕ} (hQ : Q.Prime) (ho : Odd Q) (hm : Q % 3 = 2)
    (he : Even b) (hb : b % 3 = 1) (hd : Q ∣ b+1) (j : ℕ) :
    j+1 ≤ (((b^(Q^j)+1).primeFactors.filter (fun r => r % 3 = 2))).card := by
  induction j with
  | zero =>
    simp only [pow_zero,pow_one]
    exact Finset.card_pos.mpr ⟨Q, Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hQ,hd,by omega⟩,hm⟩⟩
  | succ i ih =>
    let x := b^(Q^i)
    have hh : Odd (Q^i) := ho.pow
    have xe : Even x := he.pow_of_ne_zero (pow_ne_zero _ hQ.ne_zero)
    have xm : x%3=1 := by simp [x,Nat.pow_mod b (Q^i) 3,hb]
    have xd : Q ∣ x+1 := hd.trans (odd_add_dvd hh)
    obtain ⟨r,pr,_,rm,rd,old⟩ := new_prime hQ ho hm xe xm xd
    have sub := residue_subset (odd_add_dvd (x:=x) ho) (by positivity)
    have strict : ((x+1).primeFactors.filter (fun r => r % 3 = 2)) ⊂ ((x^Q+1).primeFactors.filter (fun r => r % 3 = 2)) := by
      apply Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
      intro eq
      have mem : r ∈ ((x^Q+1).primeFactors.filter (fun r => r % 3 = 2)) := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨pr,rd,by positivity⟩,rm⟩
      rw [←eq] at mem
      exact old (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp mem).1)
    rw [pow_succ Q,pow_mul]
    exact Nat.succ_le_of_lt (ih.trans_lt (Finset.card_lt_card strict))

/-- Removing powers of p preserves all prime divisors r at most p of this form. -/
lemma strip_largest {p r e b : ℕ} (hp : p.Prime) (hr : r.Prime) (po : Odd p)
    (le : r ≤ p) (hd : r ∣ b^(p^e)+1) : r ∣ b+1 := by
  haveI : Fact r.Prime := ⟨hr⟩
  let x := (b : ZMod r)
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  have eq : x^(p^e) = -1 := eq_neg_of_add_eq_zero_left hcast
  have one : (-x)^(p^e) = 1 := by rw [po.pow.neg_pow,eq,neg_neg]
  have nz : -x ≠ 0 := by
    intro zero
    rw [zero,zero_pow (pow_ne_zero _ hp.ne_zero)] at one
    exact zero_ne_one one
  have cop : p.Coprime (r-1) := hp.coprime_iff_not_dvd.mpr (by
    intro dvd
    have gt := hr.one_lt
    have := Nat.le_of_dvd (show 0 < r-1 by omega) dvd
    omega)
  have ord := Nat.eq_one_of_dvd_coprimes (cop.pow_left e)
    (orderOf_dvd_of_pow_eq_one one) (ZMod.orderOf_dvd_card_sub_one nz)
  have minus := orderOf_eq_one_iff.mp ord
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  change x+1=0
  rw [←minus,add_neg_cancel]

/-- A bounded number of shared primes can be restored in increasing order. -/
lemma bounded_product (B : ℕ) (E : ℕ → ℕ) (k : ℕ) : ∃ U : ℕ, ∀ (c : ℕ) (T : Finset ℕ) (f : ℕ → ℕ),
    c ≤ B → T.card ≤ k → (∀ p ∈ T, p.Prime ∧ Odd p ∧ f p ≤ E p) →
    (∀ p ∈ T, p ∣ 2^(64*(c*∏ r ∈ T, r^f r))+1) → c*∏ r ∈ T, r^f r ≤ U := by
  induction k with
  | zero =>
    refine ⟨B,?_⟩
    intro c T f hc hk _ _
    have : T = ∅ := Finset.card_eq_zero.mp (by omega)
    simpa [this] using hc
  | succ k ih =>
    obtain ⟨V,hV⟩ := ih
    let D := 2^(64*V)+1
    let F := (Finset.range (D+1)).sup E
    refine ⟨max B (V*D^F),?_⟩
    intro c T f hc hk hpr hd
    rcases T.eq_empty_or_nonempty with rfl|hne
    · simpa using hc.trans (le_max_left B _)
    let p := T.max' hne
    let R := T.erase p
    let w := c*∏ r ∈ R, r^f r
    have pm : p ∈ T := T.max'_mem hne
    have pp := hpr p pm
    have split : c*∏ r ∈ T, r^f r = w*p^f p := by
      rw [←Finset.prod_erase_mul T (fun r => r^f r) pm]
      exact (mul_assoc ..).symm
    have root (r) (hr : r ∈ T) : r ∣ 2^(64*w)+1 := by
      have dr := hd r hr
      rw [split,←mul_assoc,pow_mul] at dr
      exact strip_largest pp.1 (hpr r hr).1 pp.2.1 (T.le_max' r hr) dr
    have kr : R.card ≤ k := by
      dsimp [R]; rw [Finset.card_erase_of_mem pm]; omega
    have wV : w ≤ V := hV c R f hc kr
      (fun r hr => hpr r (Finset.mem_of_mem_erase hr))
      (fun r hr => root r (Finset.mem_of_mem_erase hr))
    have pV : p ≤ 2^(64*V)+1 := (Nat.le_of_dvd (by positivity) (root p pm)).trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 64 wV)) 1)
    rw [split]
    apply le_trans _ (le_max_right ..)
    exact Nat.mul_le_mul wV ((Nat.pow_le_pow_left pV _).trans
      (Nat.pow_le_pow_right (by positivity) (pp.2.2.trans (Finset.le_sup (f:=E)
        (Finset.mem_range.mpr (show p < D+1 by omega))))))

lemma shared_factors {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hupper : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - S.card)) ≤ 2101 / 2097)
    (h5 : 5 ∣ n) (ha : padicValNat 2 n % 128 = 64)
    (hb : 274177 ∈ S ∨ 137089 ∈ S) :
    let a := padicValNat 2 n
    let t := a/64
    S.card ≤ 518 ∧ ∀ p ∈ t.primeFactors, p ∣ 2^a+1 →
      p ∈ S ∧ (p%3=2 → t.factorization p + 2 ≤ S.card) := by
  let a := padicValNat 2 n
  let t := a/64
  have eqA : a=64*t := by dsimp [a,t]; omega
  have to_odd : Odd t := ⟨a/128,by dsimp [t,a]; omega⟩
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  obtain ⟨_,minS,K,K',P,hP,hK,_,E,mem⟩ := core_setup h hS hz hupper h2
  obtain ⟨_,seed,uniqueP,_,nosq,_⟩ := facts hP hK E
  have p5 := (mem 5).mpr ⟨by decide,by decide,h5,big_notMem minS (by decide)⟩
  let R := (2^a+1).primeFactors.filter (fun r => r%3=2)
  have sub : R ⊆ S := by
    intro p hp
    obtain ⟨hpf,hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨pp,hd,_⟩ := Nat.mem_primeFactors.mp hpf
    have ne2 : p ≠ 2 := by
      rintro rfl
      have hpos : 0 < a := by dsimp [a]; omega
      exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right (dvd_pow_self 2 hpos.ne')).mp hd)
    by_contra miss
    have eq := uniqueP 3 (by decide) (by decide) (big_notMem minS (by decide))
      p (seed p pp ne2 miss hd) 5 p5 (by omega) (by decide)
    subst p
    have dr := Nat.mod_eq_zero_of_dvd hd
    rw [eqA,pow_mul,Nat.add_mod,Nat.pow_mod,show 2^64%5=1 by decide,one_pow] at dr
    norm_num at dr
  obtain ⟨b,bm,br,bb⟩ : ∃ b ∈ S, b%3=1 ∧ b≤274177 := by
    rcases hb with h1|h2
    · exact ⟨274177,h1,by decide,by decide⟩
    · exact ⟨137089,h2,by decide,by decide⟩
  have sc : R.card < S.card := by
    apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩)
    intro eq
    have bm' : b ∈ R := eq ▸ bm
    have := (Finset.mem_filter.mp bm').2
    omega
  have budget := kernel_pointwise_budget bm (fun z hzs => (hz z hzs).2) hupper
  refine ⟨by omega,?_⟩
  intro p pm hd
  change p ∈ t.primeFactors at pm
  change p ∣ 2^a+1 at hd
  obtain ⟨pp,pt,t0⟩ := Nat.mem_primeFactors.mp pm
  have po := Odd.of_dvd_nat to_odd pt
  haveI : Fact p.Prime := ⟨pp⟩
  let k := t.factorization p
  have pk : p^k ∣ t := by
    dsimp [k]; rw [Nat.factorization_def t pp]; exact pow_padicValNat_dvd
  obtain ⟨u,hu⟩ := pk
  have u0 : u ≠ 0 := by rintro rfl; exact t0 (hu.trans (Nat.mul_zero _))
  let x := 2^(64*u)
  have power : x^(p^k)=2^a := by
    change (2^(64*u))^(p^k) = 2^a
    rw [←pow_mul,eqA,hu]
    congr 1
    ring
  have div : p ∣ x^(p^k)+1 := power ▸ hd
  have dx := strip_largest pp pp po le_rfl div
  have kpos : 0 < k := pp.factorization_pos_of_dvd t0 pt
  have lift := padicValNat.pow_add_pow (p:=p) (x:=x) (y:=1) po dx
    (fun hpx => pp.not_dvd_one ((Nat.dvd_add_right hpx).mp dx)) (po.pow (n:=k))
  rw [one_pow,power,padicValNat.pow,padicValNat.self pp.one_lt,mul_one] at lift
  have val : 1 ≤ padicValNat p (x+1) := one_le_padicValNat_of_dvd (Nat.succ_ne_zero x) dx
  have square : p^2 ∣ 2^a+1 := (padicValNat_dvd_iff_le (by positivity)).mpr (by omega)
  have ne2 := pp.odd_iff.mp po
  refine ⟨by by_contra miss; exact nosq p pp (by omega) miss (by simpa [pow_two] using square),?_⟩
  intro hm
  have xe : Even x := even_iff_two_dvd.mpr (dvd_pow_self 2 (Nat.mul_ne_zero (by decide) u0))
  have xm : x%3=1 := by dsimp [x]; rw [pow_mul,Nat.pow_mod]; norm_num
  have lev := levels pp po hm xe xm dx k
  rw [power] at lev
  change k+1 ≤ R.card at lev
  change k+2 ≤ S.card
  omega

/-- Bound the primes of the odd index that do not divide the binary component. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    ∀ p ∈ (padicValNat 2 n / 64).primeFactors, ¬p ∣ 2^(padicValNat 2 n)+1 → p ≤ B

/-- Bound the multiplicity of each fixed prime when it is absent from the binary component. -/
def H2 : Prop :=
  ∀ p : ℕ, ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    p ∈ (padicValNat 2 n / 64).primeFactors → ¬p ∣ 2^(padicValNat 2 n)+1 →
    (padicValNat 2 n / 64).factorization p ≤ D

/-- Bound the multiplicity of a fixed shared prime in the residue-one class. -/
def H3 : Prop :=
  ∀ p : ℕ, ∃ E : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n → padicValNat 2 n % 128 = 64 →
    (274177 ∈ S ∨ 137089 ∈ S) →
    p ∈ (padicValNat 2 n / 64).primeFactors → p ∣ 2^(padicValNat 2 n)+1 → p%3=1 →
    (padicValNat 2 n / 64).factorization p ≤ E

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3.H2 := by
  classical
  rintro ⟨B,hB⟩ hAbsent hShared
  choose D hD using hAbsent
  choose E hE using hShared
  let C := ∏ p ∈ Finset.range (B+1), (p+1)^(D p)
  obtain ⟨U,hU⟩ := bounded_product C (fun p => max 518 (E p)) 518
  refine ⟨64*U,?_⟩
  intro n hn hs S mem size upper h4 h3 h5 h7 h19 res h16 h32 h31 low h223 mid fixed
  let a := padicValNat 2 n
  let t := a/64
  let T := t.primeFactors.filter (fun p => p ∣ 2^a+1)
  let V := t.primeFactors.filter (fun p => ¬p ∣ 2^a+1)
  let c := ∏ p ∈ V, p^t.factorization p
  have eqA : a=64*t := by dsimp [a,t]; omega
  have oddT : Odd t := ⟨a/128,by dsimp [t,a]; omega⟩
  have split : c*(∏ r ∈ T, r^t.factorization r)=t := by
    dsimp only [c,V,T]
    rw [mul_comm,Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_primeFactors_pow_factorization oddT.pos.ne').symm
  have support : V ⊆ Finset.range (B+1) := by
    intro p hp
    obtain ⟨pm,miss⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hB n hn hs S mem size upper h4 h3 h5 h7 h19
      res h16 h32 h31 low h223 mid fixed p pm miss))
  have cBound : c ≤ C := by
    calc
      c ≤ ∏ p ∈ V, (p+1)^(D p) := by
        apply Finset.prod_le_prod'
        intro p hp
        obtain ⟨pm,miss⟩ := Finset.mem_filter.mp hp
        have bound := hD p n hn hs S mem size upper h4 h3 h5 h7 h19 res h16 h32 h31 low
          h223 mid fixed pm miss
        exact (Nat.pow_le_pow_left (Nat.le_succ p) _).trans (Nat.pow_le_pow_right (by omega) bound)
      _ ≤ C := Finset.prod_le_prod_of_subset_of_one_le support (fun _ _ => Nat.zero_le _)
        (fun p _ _ => Nat.one_le_pow _ _ (by omega))
  obtain ⟨cap,shared⟩ := shared_factors hn mem size upper h5 mid fixed
  have ts : T ⊆ S := by
    intro p hp
    obtain ⟨pm,hit⟩ := Finset.mem_filter.mp hp
    exact (shared p pm hit).1
  have bound := hU c T t.factorization cBound ((Finset.card_le_card ts).trans cap)
  have fact (p) (hp : p ∈ T) : p.Prime ∧ Odd p ∧ t.factorization p ≤ max 518 (E p) := by
    obtain ⟨pm,hit⟩ := Finset.mem_filter.mp hp
    have pr := Nat.prime_of_mem_primeFactors pm
    refine ⟨pr, Odd.of_dvd_nat oddT (Nat.dvd_of_mem_primeFactors pm),?_⟩
    by_cases two : p%3=2
    · have price := (shared p pm hit).2 two
      change t.factorization p + 2 ≤ S.card at price
      exact le_trans (by omega : t.factorization p ≤ 518) (le_max_left ..)
    · have mod1 : p%3=1 := by
        by_contra fail
        have d : 3 ∣ p := by omega
        have ep := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp d
        have hd : 3 ∣ 2^a+1 := ep ▸ hit
        have dr := Nat.mod_eq_zero_of_dvd hd
        rw [eqA,pow_mul,Nat.add_mod,Nat.pow_mod,show 2^64%3=1 by decide,one_pow] at dr
        norm_num at dr
      exact (hE p n hn hs S mem size upper h4 h3 h5 h7 h19 res h16 h32 h31 low h223 mid fixed
        pm hit mod1).trans (le_max_right ..)
  have src (p) (hp : p ∈ T) : p ∣ 2^(64*(c*∏ r ∈ T, r^t.factorization r))+1 := by
    rw [split,←eqA]
    exact (Finset.mem_filter.mp hp).2
  have finalBound := bound fact src
  rw [split] at finalBound
  change a ≤ 64*U
  rw [eqA]
  exact Nat.mul_le_mul_left 64 finalBound

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H2_R3

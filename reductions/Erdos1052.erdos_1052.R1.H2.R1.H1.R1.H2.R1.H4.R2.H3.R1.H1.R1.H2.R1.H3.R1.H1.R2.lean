import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1

/-!
# Binary prime-power layers with a small odd divisor of a shifted prime

For a fixed index prime p, consecutive blocks of levels use distinct primitive
seed primes. An ordinary odd divisor d of a shifted seed prime r+1 can occur
at most once unless d=11, when its total multiplicity is at most e. Consequently
even one bounded odd divisor per block bounds the entire power of p in a/2.
For the largest index prime a single primitive seed with bounded prime factors
of its shift suffices. Its binary order records the index exactly.
-/

-- Credit: @e-zl

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow
  mod_four_of_dvd_one_add_pow_even)

private abbrev bal (a e : ℕ) (P : Finset ℕ) : Prop :=
  (2^a+1)*(1+11^e)*∏ p ∈ P, (p+1) = 2^(a+1)*11^e*∏ p ∈ P, p

private theorem noElevenOfEven {a : ℕ} (ha : a % 4 = 2) : ¬ 11 ∣ 2 ^ a + 1 := by
  intro h
  have ha2 : a = a/2 + a/2 := by omega
  have d := Nat.mod_eq_zero_of_dvd h
  conv at d => lhs; lhs; lhs; rw [ha2, pow_add]
  rw [Nat.add_mod, Nat.mul_mod] at d
  have check : ∀ u : Fin 11, (u.val * u.val % 11 + 1 % 11) % 11 ≠ 0 := by decide
  exact check ⟨2 ^ (a/2) % 11, Nat.mod_lt _ (by decide)⟩ d

private theorem squareComponent {a e : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≠ 2)
    (bal : (2^a+1)*(1+11^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*11^e*(∏ p ∈ P, p)) :
    Squarefree (2^a+1) := by
  have h2 : Nat.Coprime (2^a+1) 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro hd
    have po : 2 ∣ 2 ^ a := dvd_pow_self _ (by omega)
    have := (Nat.dvd_add_right po).mp hd
    omega
  have h11 : Nat.Coprime (2^a+1) 11 :=
    (((by decide : Nat.Prime 11).coprime_iff_not_dvd).mpr (noElevenOfEven ha)).symm
  have co : Nat.Coprime (2^a+1) (2^(a+1)*11^e) :=
    Nat.coprime_mul_iff_right.mpr ⟨h2.pow_right _, h11.pow_right _⟩
  have hd : (2^a+1) ∣ (∏ p ∈ P, p) := by
    apply co.dvd_of_dvd_mul_left
    rw [← bal]
    exact (dvd_mul_right _ _).trans (dvd_mul_right _ _)
  apply Squarefree.squarefree_of_dvd hd
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun _ hp _ hq hpq ↦ ?_)
    fun _ hp ↦ (hP _ hp).1.squarefree
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP _ hp).1 (hP _ hq).1).mpr hpq)

open Finset
private theorem layer_dvd {a d : ℕ} (ha : a % 4 = 2) (hd : d ∣ a/2) :
    2^(2*d)+1 ∣ 2^a+1 := by
  obtain ⟨k, hk⟩ := hd
  have hodd : Odd (d*k) := by rw [← hk]; exact ⟨a/4, by omega⟩
  have hko := (Nat.odd_mul.mp hodd).2
  have he : a = (2*d)*k := by rw [Nat.mul_assoc, ← hk]; omega
  simpa only [he, pow_mul, one_pow] using hko.nat_add_dvd_pow_add_pow (2^(2*d)) 1


private lemma eleven_budget {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (zP : 11 ∉ P) (E : bal a e P) : ∑ p ∈ P, (p+1).factorization 11 ≤ e := by
  have pn : ∀ p ∈ P, p≠0 := fun p hp => (hP p hp).1.ne_zero
  have sn : ∀ p ∈ P, p+1≠0 := fun _ _ => Nat.succ_ne_zero _
  have f := congrArg (fun x : ℕ => x.factorization 11) E
  have h : (2^a+1).factorization 11 + (1+11^e).factorization 11 + ∑ p ∈ P, (p+1).factorization 11 =
      (2^(a+1)).factorization 11 + (11^e).factorization 11 + ∑ p ∈ P, p.factorization 11 := by
    simpa only [Nat.factorization_mul (by positivity : (2^a+1)*(1+11^e)≠0) (prod_ne_zero_iff.mpr sn),
      Nat.factorization_mul (by positivity : 2^(a+1)*11^e≠0) (prod_ne_zero_iff.mpr pn),
      Nat.factorization_mul (by positivity : 2^a+1≠0) (by positivity : 1+11^e≠0),
      Nat.factorization_mul (by positivity : 2^(a+1)≠0) (by positivity : 11^e≠0),
      Finsupp.add_apply,Nat.factorization_prod_apply sn,Nat.factorization_prod_apply pn] using f
  have zero : (∑ p ∈ P, p.factorization 11)=0 := by
    apply sum_eq_zero
    intro p hp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dv
    exact zP (((Nat.prime_dvd_prime_iff_eq (by decide) (hP p hp).1).mp dv).symm ▸ hp)
  have binary : (2^(a+1)).factorization 11=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun h => (by decide : ¬11∣2) ((by decide : Nat.Prime 11).dvd_of_dvd_pow h))
  rw [zero,binary,Nat.factorization_pow_self (by decide : Nat.Prime 11)] at h
  omega

private abbrev visible (P : Finset ℕ) (B : ℕ) :=
  P.filter (fun r => ∃ d ∈ Icc 3 B, d.Prime ∧ d ∣ r+1)

/-- Counting small odd divisors uses the *number* of exceptional factors of 11;
the sizes of the other divisors of r+1 are unrestricted. -/
theorem visible_card {a e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p≠2)
    (zP : 11 ∉ P) (E : bal a e P) (B : ℕ) : (visible P B).card ≤ e+B+1 := by
  classical
  let Z := P.filter (fun r => 11 ∣ r+1)
  have zcard : Z.card ≤ e := by
    have one (r : ℕ) (hr : r∈Z) : 1≤(r+1).factorization 11 := by
      apply (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 11) (by omega : r+1≠0)).mp
      simpa using (mem_filter.mp hr).2
    calc
      Z.card = ∑ _ ∈ Z, 1 := by simp
      _ ≤ ∑ r ∈ Z, (r+1).factorization 11 := sum_le_sum one
      _ ≤ ∑ r ∈ P, (r+1).factorization 11 := sum_le_sum_of_subset (filter_subset ..)
      _ ≤ e := eleven_budget hP zP E
  let S := (Icc 3 B).filter (fun d => d.Prime ∧ d≠11)
  let supp (d : ℕ) := P.filter (fun r => d∣r+1)
  have unique := (facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E).2.2.1
  have each (d : ℕ) (hd : d∈S) : (supp d).card ≤ 1 := by
    obtain ⟨interval,pr,n11⟩ := mem_filter.mp hd
    obtain ⟨lo,_⟩ := mem_Icc.mp interval
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨xp,xd⟩ := mem_filter.mp hx
    obtain ⟨yp,yd⟩ := mem_filter.mp hy
    exact unique d pr (by omega) (by simpa using n11) x xp y yp xd yd
  have sub : visible P B ⊆ Z ∪ S.biUnion supp := by
    intro r hr
    obtain ⟨rp,d,hd,pr,dv⟩ := mem_filter.mp hr
    by_cases eq : d=11
    · exact mem_union_left _ (mem_filter.mpr ⟨rp,eq ▸ dv⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd,pr,eq⟩, mem_filter.mpr ⟨rp,dv⟩⟩)
  have size := (card_biUnion_le : (S.biUnion supp).card ≤ ∑ d ∈ S, (supp d).card).trans (sum_le_sum each)
  have cap : S.card ≤ B+1 := by
    calc S.card ≤ (range (B+1)).card := card_le_card (fun d hd =>
           mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hd).1).2))
         _ = _ := card_range _
  simp only [sum_const,smul_eq_mul,mul_one] at size
  have h := (card_le_card sub).trans (card_union_le ..)
  omega

private abbrev layer (p j : ℕ) := 2^(2*p^j)+1

private lemma primitive_order {p j r : ℕ} (pp : p.Prime) (rr : r.Prime) (r2 : r ≠ 2)
    (dv : r ∣ layer p (j+1)) (earlier : ¬r ∣ layer p j) :
    orderOf (2 : ZMod r)=4*p^(j+1) := by
  let : Fact r.Prime := ⟨rr⟩
  have neg : (2:ZMod r)^(2*p^(j+1)) = -1 := by
    have eq := (ZMod.natCast_eq_zero_iff _ _).mpr dv
    change ((2^(2*p^(j+1))+1 : ℕ):ZMod r)=0 at eq
    push_cast at eq
    linear_combination eq
  have nontrivial : (-1:ZMod r) ≠ 1 := by
    intro eq
    have zero : ((2:ℕ):ZMod r)=0 := by push_cast; linear_combination -eq
    have := Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff _ _).mp zero)
    have := rr.two_le
    omega
  have pp0 : 0<p := pp.pos
  apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
  · rw [show 4*p^(j+1)=(2*p^(j+1))*2 by ring,pow_mul,neg]; norm_num
  intro d dp dd
  rcases dp.dvd_mul.mp dd with two | index
  · have d2 := dp.dvd_of_dvd_pow (show d ∣ 2^2 by simpa using two)
    have := (Nat.prime_dvd_prime_iff_eq dp Nat.prime_two).mp d2
    subst d
    rw [show 4*p^(j+1)/2=2*p^(j+1) by omega,neg]
    exact nontrivial
  · have := (Nat.prime_dvd_prime_iff_eq dp pp).mp (dp.dvd_of_dvd_pow index)
    subst d
    have div : 4*p^(j+1)/p=4*p^j := by rw [pow_succ,← Nat.mul_assoc,Nat.mul_div_cancel _ pp.pos]
    rw [div,show 4*p^j=(2*p^j)*2 by ring,pow_mul]
    intro eq
    rcases sq_eq_one_iff.mp eq with plus | minus
    · rw [show 2*p^(j+1)=(2*p^j)*p by ring,pow_mul,plus,one_pow] at neg
      exact nontrivial neg.symm
    · apply earlier
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      change ((2^(2*p^j)+1 : ℕ):ZMod r)=0
      push_cast
      rw [minus]; ring

/-- Each new binary layer contains a prime of precisely the asserted order.
Squarefreeness keeps the old layer coprime to the new quotient. -/
theorem primitive_seed {a e p j : ℕ} {P : Finset ℕ} (ha : a%4=2)
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (E : bal a e P) (pp : p.Prime) (dv : p^(j+1) ∣ a/2) :
    ∃ r ∈ P, r ∣ layer p (j+1) ∧ orderOf (2:ZMod r)=4*p^(j+1) := by
  have oddm : Odd (a/2) := ⟨a/4,by omega⟩
  have pd : p ∣ a/2 := (dvd_pow_self p (Nat.succ_ne_zero _)).trans dv
  have po : Odd p := pp.odd_of_ne_two (fun h => (Nat.not_even_iff_odd.mpr oddm) (even_iff_two_dvd.mpr (h ▸ pd)))
  have step : layer p j ∣ layer p (j+1) := by
    change 2^(2*p^j)+1 ∣ 2^(2*p^(j+1))+1
    rw [show 2*p^(j+1)=(2*p^j)*p by ring, pow_mul 2 (2*p^j) p]
    simpa only [one_pow] using po.nat_add_dvd_pow_add_pow (2^(2*p^j)) 1
  obtain ⟨v,hv⟩ := step
  have growth : layer p j < layer p (j+1) := by
    have inc : p^j < p^(j+1) := Nat.pow_lt_pow_right pp.one_lt (Nat.lt_succ_self j)
    have larger : (2:ℕ)^(2*p^j) < 2^(2*p^(j+1)) := Nat.pow_lt_pow_right (by decide : 1<2) (Nat.mul_lt_mul_of_pos_left inc (by decide))
    dsimp [layer]; omega
  have big : 1<v := by
    by_contra! low
    have h := Nat.mul_le_mul_left (layer p j) low
    rw [←hv,mul_one] at h
    omega
  obtain ⟨r,rr,rv⟩ := Nat.exists_prime_and_dvd big.ne'
  have next := rv.trans (show v ∣ layer p (j+1) by rw [hv]; exact dvd_mul_left ..)
  have top := layer_dvd ha dv
  have seed := next.trans top
  have n2 : r≠2 := by
    rintro rfl
    have even : 2∣2^a := dvd_pow_self 2 (by omega)
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right even).mp seed)
  have n11 : r ∉ ({11}:Finset ℕ) := by
    intro h
    have eq := mem_singleton.mp h
    exact noElevenOfEven ha (eq ▸ seed)
  have inP := (facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E).2.1 r rr n2 n11 seed
  refine ⟨r,inP,next,primitive_order pp rr n2 next ?_⟩
  intro old
  have square : r*r ∣ layer p (j+1) := hv ▸ mul_dvd_mul old rv
  exact (Nat.squarefree_iff_prime_squarefree.mp (squareComponent ha hP E)) r rr (square.trans top)

private lemma bounded_product {n M t : ℕ} (hn : 0<n) (hm : 0<M)
    (support : ∀ q ∈ n.primeFactors, q<M)
    (mult : ∀ q ∈ n.primeFactors, n.factorization q ≤ t) : n ≤ (M^t)^M := by
  have sub : n.primeFactors ⊆ range M := fun q hq => mem_range.mpr (support q hq)
  calc
    n = ∏ q ∈ n.primeFactors, q^n.factorization q := (Nat.prod_factorization_pow_eq_self hn.ne').symm
    _ ≤ ∏ _ ∈ n.primeFactors, M^t := by
      apply prod_le_prod' 
      intro q hq
      exact (Nat.pow_le_pow_left (support q hq).le _).trans (Nat.pow_le_pow_right hm (mult q hq))
    _ = (M^t)^n.primeFactors.card := by simp
    _ ≤ (M^t)^M := Nat.pow_le_pow_right (pow_pos hm _) (by simpa using card_le_card sub)

private lemma shifted_size {a e p r B : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p≠2) (zP : 11∉P) (E : bal a e P) (he : 1≤e)
    (rp : r∈P) (ord : orderOf (2:ZMod r)=4*p)
    (sm : ∀ q : ℕ, q.Prime → q∣r+1 → q≤B) : p ≤ ((B+12)^e)^(B+12) := by
  obtain ⟨rr,n2⟩ := hP r rp
  let : Fact r.Prime := ⟨rr⟩
  have nz : (2:ZMod r)≠0 := by
    intro eq
    have dv := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast eq)
    exact n2 ((Nat.prime_dvd_prime_iff_eq rr Nat.prime_two).mp dv)
  have div := ZMod.orderOf_dvd_card_sub_one nz
  rw [ord] at div
  obtain ⟨m,mul⟩ := div
  have r2 := rr.two_le
  have rmod : r%4=1 := by rw [Nat.mul_assoc] at mul; omega
  have ple : p ≤ r+1 := by
    have dv : 4*p ∣ r-1 := ⟨m,mul⟩
    have cap := Nat.le_of_dvd (by omega : 0<r-1) dv
    omega
  have squ := (facts hP (prime_dvd_prime_pow (by decide : Nat.Prime 11)) E).2.2.2.2.2.1
  apply ple.trans
  apply bounded_product (Nat.succ_pos r) (by omega : 0<B+12)
  · intro q hq
    obtain ⟨pq,dv,_⟩ := Nat.mem_primeFactors.mp hq
    have := sm q pq dv
    omega
  · intro q hq
    have pq := Nat.prime_of_mem_primeFactors hq
    by_cases z : q=11
    · subst q
      exact (single_le_sum (f := fun r : ℕ => (r+1).factorization 11)
        (fun x _ => Nat.zero_le _) rp).trans (eleven_budget hP zP E)
    have ns : ¬ q*q ∣ r+1 := by
      by_cases two : q=2
      · subst q; intro d; omega
      · exact squ q pq two (by simpa using z) r rp
    by_contra! high
    change e < (r+1).factorization q at high
    have d := (pq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero r)).mpr
      (show 2≤(r+1).factorization q by omega)
    exact ns (by simpa only [pow_two] using d)

/-- Disjoint level intervals give an injection into the finite set of shifts
with at least one small odd divisor. -/
private lemma block_count {p L J a e B : ℕ} {P : Finset ℕ}
    (pp : p.Prime) (hP : ∀ r∈P, r.Prime ∧ r≠2) (zP : 11∉P) (E : bal a e P)
    (cover : ∀ b < J, ∃ i ∈ Ioc (b*L) ((b+1)*L), ∃ r ∈ P,
       orderOf (2:ZMod r)=4*p^i ∧ ∃ d ∈ Icc 3 B, d.Prime ∧ d∣r+1) :
    J ≤ e+B+1 := by
  classical
  choose! i hi r hr ord small using cover
  have inj : Set.InjOn r (range J : Finset ℕ) := by
    intro u hu v hv eq
    have lu := mem_range.mp (show u∈range J from hu)
    have lv := mem_range.mp (show v∈range J from hv)
    have orderEq := (ord u lu).symm.trans ((congrArg (fun x : ℕ => orderOf (2:ZMod x)) eq).trans (ord v lv))
    have same := (Nat.pow_right_inj pp.one_lt).mp (Nat.eq_of_mul_eq_mul_left (by decide : 0<4) orderEq)
    obtain ⟨u1,u2⟩ := mem_Ioc.mp (hi u lu)
    obtain ⟨v1,v2⟩ := mem_Ioc.mp (hi v lv)
    rcases lt_trichotomy u v with lt | equal | gt
    · have := Nat.mul_le_mul_right L (show u+1≤v by omega); omega
    · exact equal
    · have := Nat.mul_le_mul_right L (show v+1≤u by omega); omega
  have cnt : (range J).card ≤ (visible P B).card :=
    card_le_card_of_injOn r (fun b hb => mem_filter.mpr
      ⟨hr b (mem_range.mp hb), small b (mem_range.mp hb)⟩) inj
  simpa using cnt.trans (visible_card hP zP E B)

/-- For the largest prime dividing a/2, find one primitive seed whose shift
has bounded prime factors (the bound may depend on the fixed exponent e). -/
def H1 : Prop :=
  ∀ e : ℕ, 194≤e → (e%4=2 ∨ 8192∣e) → ∃ B : ℕ, ∀ (a : ℕ) (P : Finset ℕ),
    64≤a → a%4=2 → (∀ r∈P, r.Prime ∧ r≠2) → 11∉P →
    ({3,5,7,31,43,61,127,241}:Finset ℕ) ⊆ P → 13∉P →
    (2^a+1)*(1+11^e)*∏ r∈P,(r+1) = 2^(a+1)*11^e*∏ r∈P,r →
    ∀ p : ℕ, p.Prime → p∣a/2 → (∀ q : ℕ, q.Prime → q∣a/2 → q≤p) →
      ∃ r ∈ P, orderOf (2:ZMod r)=4*p ∧ ∀ d : ℕ, d.Prime → d∣r+1 → d≤B

/-- For fixed e,p, one bounded odd divisor anywhere in each block of levels
suffices. Both the block length and divisor bound can depend on e and p. -/
def H2 : Prop :=
  ∀ e : ℕ, 194≤e → (e%4=2 ∨ 8192∣e) → ∀ p : ℕ, p.Prime → ∃ B L : ℕ, 0<L ∧
    ∀ (a : ℕ) (P : Finset ℕ), 64≤a → a%4=2 → (∀ r∈P, r.Prime ∧ r≠2) → 11∉P →
    ({3,5,7,31,43,61,127,241}:Finset ℕ) ⊆ P → 13∉P →
    (2^a+1)*(1+11^e)*∏ r∈P,(r+1) = 2^(a+1)*11^e*∏ r∈P,r →
    ∀ b : ℕ, p^((b+1)*L)∣a/2 →
      ∃ i ∈ Ioc (b*L) ((b+1)*L), ∃ r ∈ P, orderOf (2:ZMod r)=4*p^i ∧
        ∃ d ∈ Icc 3 B, d.Prime ∧ d∣r+1

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  classical
  intro top blocks e he cls
  obtain ⟨B,hB⟩ := top e he cls
  let M := ((B+12)^e)^(B+12)+1
  have certificates (p : ℕ) : ∃ D L : ℕ, 0<L ∧ (p.Prime → ∀ (a : ℕ) (P : Finset ℕ),
      64≤a → a%4=2 → (∀ r∈P, r.Prime ∧ r≠2) → 11∉P →
      ({3,5,7,31,43,61,127,241}:Finset ℕ) ⊆ P → 13∉P → bal a e P →
      ∀ b : ℕ, p^((b+1)*L)∣a/2 → ∃ i ∈ Ioc (b*L) ((b+1)*L), ∃ r ∈ P,
        orderOf (2:ZMod r)=4*p^i ∧ ∃ d ∈ Icc 3 D, d.Prime ∧ d∣r+1) := by
    by_cases pr : p.Prime
    · obtain ⟨D,L,pos,c⟩ := blocks e he cls p pr
      exact ⟨D,L,pos,fun _ => c⟩
    · exact ⟨0,1,by decide,fun h => (pr h).elim⟩
  choose D L pos covers using certificates
  let A := (range M).sup (fun p => (e+D p+2)*L p)
  refine ⟨2^(2*((M^A)^M))+1,?_⟩
  intro a P ha ha4 hP zP incl excl E q qp qd
  let n := a/2
  have hn : 0<n := by dsimp [n]; omega
  have support (p : ℕ) (hp : p∈n.primeFactors) : p<M := by
    obtain ⟨t,ht,maximal⟩ := exists_max_image n.primeFactors id ⟨p,hp⟩
    obtain ⟨tp,td,_⟩ := Nat.mem_primeFactors.mp ht
    have maxp (v : ℕ) (pr : v.Prime) (dv : v ∣ a/2) : v≤t :=
      maximal v (Nat.mem_primeFactors.mpr ⟨pr,dv,hn.ne'⟩)
    obtain ⟨r,rp,ord,small⟩ := hB a P ha ha4 hP zP incl excl E t tp td maxp
    exact Nat.lt_succ_of_le ((maximal p hp).trans (shifted_size hP zP E (by omega) rp ord small))
  have multiplicity (p : ℕ) (hp : p∈n.primeFactors) : n.factorization p ≤ A := by
    have pp := Nat.prime_of_mem_primeFactors hp
    let j := n.factorization p
    have hblock : j/L p ≤ e+D p+1 := by
      apply block_count (p:=p) (L:=L p) pp hP zP E
      intro b hb
      have le := (Nat.mul_le_mul_right (L p) (show b+1≤j/L p by omega)).trans (Nat.div_mul_le_self j (L p))
      exact covers p pp a P ha ha4 hP zP incl excl E b ((pp.pow_dvd_iff_le_factorization hn.ne').mpr le)
    have remain := Nat.mod_lt j (pos p)
    have decomp := Nat.mod_add_div j (L p)
    have bound := Nat.mul_le_mul_right (L p) hblock
    rw [Nat.mul_comm (L p)] at decomp
    have hj : j≤(e+D p+2)*L p := by
      rw [show e+D p+2=e+D p+1+1 by omega, Nat.add_mul,one_mul]; omega
    exact hj.trans (le_sup (f:=fun p => (e+D p+2)*L p) (mem_range.mpr (support p hp)))
  have nbound := bounded_product hn (by dsimp [M]; omega : 0<M) support multiplicity
  have ab : a ≤ 2*((M^A)^M) := by
    have even : a=2*n := by dsimp [n]; omega
    rw [even]; exact Nat.mul_le_mul_left _ nbound
  exact (Nat.le_of_dvd (by positivity) qd).trans (Nat.add_le_add_right
    (Nat.pow_le_pow_right (by decide : 0<2) ab) 1)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R1_H1_R1_H2_R1_H3_R1_H1_R2

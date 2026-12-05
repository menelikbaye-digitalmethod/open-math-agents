import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H1_R1

/-!
# Ordinary branches below the binary source for Erdős 1052

For vertices with one ordinary child, factor the shift into its binary part,
its odd cofactor and its child. The product of the odd cofactors along the
entire path can be charged to the fixed core together with the cofactor at
the binary source and the cofactor at a fork child. Keeping the intercept
in the affine path equation gives the child-size restriction in H3.

Earlier related results include KevinBigham's exceptional-edge budget and
full-seed terminal bound (#59624), Pixelstorm44's partial-source and outside
budgets (#62515), and yuka30240's exact subtree balance (#61816). The normalized path identity
with bounded positive intercept is due to itsrainingmani (#78628). That work
also bounds Mersenne children through an off-path factor. Here the fork has
two ordinary primes and its child shifts are unrestricted.
-/

/- Mixed forks in the simple-prime supplier forest. The forest orientation follows
PR 62515 by @Pixelstorm44. We charge the odd cofactors along a unary path to the fixed core. -/

namespace OMA.ForkRootPath

open Finset Relation
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H1_R1

/-- Every genuine edge has a positive even cofactor and descends strictly. -/
theorem even_cofactor {x y : ℕ} (px : x.Prime) (ox : x≠2) (py : y.Prime) (oy : y≠2)
    (div : y ∣ x+1) : ∃ j : ℕ, 2≤j ∧ Even j ∧ x+1=j*y ∧ y<x := by
  obtain ⟨j,hj⟩ := div
  have xm := px.eq_two_or_odd.resolve_left ox
  have ym := py.eq_two_or_odd.resolve_left oy
  have two : 2 ∣ y*j := by rw [←hj]; omega
  have even := (Nat.prime_two.dvd_mul.mp two).resolve_left (by omega : ¬2∣y)
  have jpos : j≠0 := by rintro rfl; simp at hj
  have j2 : 2≤j := by omega
  have bound := Nat.mul_le_mul_left y j2
  have yp := py.two_le
  exact ⟨j,j2,even_iff_two_dvd.mpr even,hj.trans (Nat.mul_comm _ _),by omega⟩

theorem path_descends {S : Finset ℕ} {s q : ℕ}
    (hs : ∀x∈S, x.Prime ∧ x≠2)
    (path : TransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y∣x+1) s q) : q < s := by
  induction path with
  | single edge =>
    obtain ⟨hx,hy,div⟩ := edge
    obtain ⟨_,_,_,_,h⟩ := even_cofactor (hs _ hx).1 (hs _ hx).2 (hs _ hy).1 (hs _ hy).2 div
    exact h
  | tail _ edge ih =>
    obtain ⟨hx,hy,div⟩ := edge
    obtain ⟨_,_,_,_,h⟩ := even_cofactor (hs _ hx).1 (hs _ hx).2 (hs _ hy).1 (hs _ hy).2 div
    exact h.trans ih

/-- A simple prime either divides the full seed directly, or a prime dividing the seed
reaches it through at least one genuine edge in the finite simple support. -/
theorem seed_ancestor {a c : ℕ} {S : Finset ℕ} (ha : 1≤a)
    (hS : ∀x∈S, x.Prime ∧ ¬x∣2^a*c)
    (balance : (∏t∈(2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏x∈S,(1+x)) = (2*(2^a*c))*(∏x∈S,x)) {q : ℕ} (hq : q∈S) :
    let u := ∏t∈(2^a*c).primeFactors, (1+t^(2^a*c).factorization t)
    q ∣ u ∨ ∃ s∈S, s∣u ∧ TransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y∣x+1) s q := by
  intro u
  have odd (x : ℕ) (hx : x∈S) : x≠2 := by
    rintro rfl
    exact (hS 2 hx).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  suffices go : ∀ n : ℕ, ∀v∈S, S.sup id-v=n → v∣u ∨
      ∃s∈S, s∣u ∧ TransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y∣x+1) s v by
    exact go _ q hq rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro v hv rank
    by_cases base : v∣u
    · exact Or.inl base
    right
    obtain ⟨w,hw,_,div,_⟩ := unique_parent_of_not_dvd_u ha hS balance hv base
    have edge : w∈S ∧ v∈S ∧ v∣w+1 := ⟨hw,hv,by simpa only [Nat.add_comm 1] using div⟩
    obtain ⟨_,_,_,_,larger⟩ := even_cofactor (hS w hw).1 (odd w hw) (hS v hv).1
      (odd v hv) edge.2.2
    have ceiling : w ≤ S.sup id := Finset.le_sup (f:=id) hw
    have less : S.sup id-w<n := by omega
    rcases ih _ less w hw rfl with d | ⟨s,hs,root,path⟩
    · exact ⟨w,hw,d,TransGen.single edge⟩
    · exact ⟨s,hs,root,path.tail edge⟩

/-- Fixed-core ancestors bound the smaller fork child; every remaining fork has
a genuine nonempty path from a prime dividing the binary seed. -/
theorem fixed_or_binary {a c q p r : ℕ} {S : Finset ℕ} (ha : 1≤a) (hc : Odd c)
    (hS : ∀x∈S, x.Prime ∧ ¬x∣2^a*c)
    (balance : (∏t∈(2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏x∈S,(1+x)) = (2*(2^a*c))*(∏x∈S,x))
    (hq : q∈S) (hnot : ¬q∣∏t∈(2^a*c).primeFactors, (1+t^(2^a*c).factorization t))
    (hr : r.Prime) (fork : 1+q=2*p*r) :
    min p r ≤ ∏t∈c.primeFactors,(1+t^c.factorization t) ∨
      ∃s∈S, s∣2^a+1 ∧ TransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y∣x+1) s q := by
  obtain ⟨s,hs,root,path⟩ := (seed_ancestor ha hS balance hq).resolve_left hnot
  rw [u_split ha hc] at root
  rcases (hS s hs).1.dvd_mul.mp root with bin | fixed
  · exact Or.inr ⟨s,hs,by simpa only [Nat.add_comm 1] using bin,path⟩
  left
  have odd (x : ℕ) (hx : x∈S) : x.Prime ∧ x≠2 := by
    refine ⟨(hS x hx).1,?_⟩
    rintro rfl
    exact (hS 2 hx).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have qlt := path_descends odd path
  have spos : 0 < ∏t∈c.primeFactors,(1+t^c.factorization t) := prod_pos fun _ _ => by omega
  have sle := Nat.le_of_dvd spos fixed
  have pq : p≤q := by
    have := Nat.mul_le_mul_left (2*p) hr.one_le
    have positive := (hS q hq).1.two_le
    omega
  exact (min_le_left p r).trans (pq.trans (qlt.le.trans sle))

end OMA.ForkRootPath

namespace OMA.ForkCleanDyadic

/-- When neither child is three, the fork prime is one modulo three. -/
private theorem three_at_fork {p q r : ℕ} (hp : p.Prime) (hr : r.Prime) (hq : q.Prime)
    (pl : 3 < p) (rl : 3 < r) (split : 1+q=2*p*r) : 3 ∣ q-1 := by
  have hpr : 3 < p*r := by nlinarith
  have ql : 3 < q := by nlinarith
  have n3 {s : ℕ} (sp : s.Prime) (hs : 3 < s) : ¬3 ∣ s := fun d => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three sp).mp d
    omega
  have non : ¬3 ∣ 1+q := by
    rw [split]
    intro d
    rcases Nat.prime_three.dvd_mul.mp d with d | d
    · rcases Nat.prime_three.dvd_mul.mp d with d | d
      · exact (by decide : ¬3 ∣ 2) d
      · exact n3 hp pl d
    · exact n3 hr rl d
  have := n3 hq ql
  omega

/-- A fork reached from a binary seed along an affine ancestor chain.
The slope is `2^E*v`. With `L` initial doublings around one, the intercept
at one is at most `2^(E-L)*v`. The common dyadic exponent of the two
child shifts gives the strict bound, including arbitrary odd path factors. -/
theorem affine_charge_bound {a E L m v t p q r i d e c : ℕ} (mp : 0 < m)
    (vp : 0 < v) (tp : 0 < t) (leE : L ≤ E) (tub : t ≤ 2^(E-L)*v)
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (split : 1+q=2*p*r)
    (seed : m*(2^E*v*(q-1)+t)=2^a+1) (pform : p+1=2^i*d*e)
    (other : 2^i ∣ r+1) (cpos : 0 < c) (resource : m*v*d ∣ c) :
    min p r ≤ 3 ∨ 2^(L+1)*(p+1) < c*e := by
  by_cases small : min p r ≤ 3
  · exact Or.inl small
  right
  have pl : 3 < p := lt_of_lt_of_le (Nat.lt_of_not_ge small) (min_le_left p r)
  have rl : 3 < r := lt_of_lt_of_le (Nat.lt_of_not_ge small) (min_le_right p r)
  have ip : 2^i ∣ p+1 := ⟨d*e,by rw [pform,Nat.mul_assoc]⟩
  have dpr : 2^i ∣ p*r-1 := by
    have zw := Nat.dvd_sub (dvd_mul_of_dvd_right other p) ip
    have sub : p*(r+1)-(p+1)=p*r-1 := by rw [Nat.mul_add,Nat.mul_one]; omega
    rwa [sub] at zw
  obtain ⟨z, hz⟩ := dpr
  have qeq : q-1 = 2*(p*r-1) := by rw [Nat.mul_assoc] at split; omega
  have src : 2^(E+1+i) ∣ 2^E*v*(q-1) := by
    refine ⟨v*z, ?_⟩
    rw [qeq, hz, pow_add, pow_succ]
    ring
  have pos : 0 < 2^E*v*(q-1) := Nat.mul_pos (Nat.mul_pos (by positivity) vp)
    (Nat.sub_pos_of_lt hq.one_lt)
  have smallpow := Nat.le_of_dvd pos src
  have srcle := Nat.le_mul_of_pos_left (2^E*v*(q-1)+t) mp
  have ea : E+1+i ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by omega)
  have mtpos := Nat.mul_pos mp tp
  have hm : 1 < m*t := by
    by_contra! he
    rw [Nat.mul_add] at seed
    have eq : m*(2^E*v*(q-1))=2^a := by omega
    have dj : 3 ∣ 2^a := eq ▸ dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (three_at_fork hp hr hq pl rl split) _) _
    exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow dj)
  have diff := Nat.dvd_sub (pow_dvd_pow 2 ea) (dvd_mul_of_dvd_right src m)
  rw [Nat.mul_add] at seed
  have dt : 2^(E+1+i) ∣ m*t-1 := by convert diff using 1; omega
  have bnd := Nat.le_of_dvd (by omega : 0 < m*t-1) dt
  have pt : 2^(L+1+i) < m*v := by
    have major := Nat.mul_le_mul_left m tub
    have expadd : E+1+i = (E-L)+(L+1+i) := by omega
    rw [expadd,pow_add] at bnd
    have mt : m*(2^(E-L)*v)=2^(E-L)*(m*v) := by ring
    rw [mt] at major
    exact Nat.lt_of_mul_lt_mul_left (show 2^(E-L)*2^(L+1+i)<2^(E-L)*(m*v) by omega)
  have de : 0 < d*e := by
    rw [Nat.mul_assoc] at pform
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at pform
  calc 2^(L+1)*(p+1) = 2^(L+1+i)*(d*e) := by rw [pform,pow_add]; ring
       _ < m*v*(d*e) := Nat.mul_lt_mul_of_pos_right pt de
       _ ≤ c*e := by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right e (Nat.le_of_dvd cpos resource)

end OMA.ForkCleanDyadic

namespace OMA.ForkCoreMass

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H1_R1 (u_split)

/-- A divisor of the binary source and a divisor of the product of all shifted
simple primes occur in disjoint factors of the original balance. They can share
prime factors with each other, with the full multiplicity charged to the core. -/
theorem source_mass {a c m d : ℕ} {S : Finset ℕ} (hc : Odd c) (apos : 0 < a)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = 2*(2^a*c) * (∏ p ∈ S, p))
    (hm : m ∣ 2^a+1) (hd : d ∣ ∏ p ∈ S, (1+p)) (om : Odd m) (od : Odd d)
    (cm : m.Coprime (∏ p ∈ S, p)) (cd : d.Coprime (∏ p ∈ S, p)) : m*d ∣ c := by
  have mu : m ∣ ∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p) := by
    rw [u_split apos hc]
    exact dvd_mul_of_dvd_left (by simpa only [Nat.add_comm 1] using hm) _
  have both := Nat.mul_dvd_mul mu hd
  rw [bal] at both
  have cancel := (cm.mul_left cd).dvd_of_dvd_mul_right both
  have oddcop := Nat.coprime_two_right.mpr (om.mul od)
  exact (oddcop.pow_right a).dvd_of_dvd_mul_left (oddcop.dvd_of_dvd_mul_left cancel)

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1 (odd_sq_dvd_lhs_dvd_core)

theorem binary_quotient {a c s : ℕ} {S : Finset ℕ} (hc : Odd c) (apos : 0 < a)
    (ps : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * (∏ p ∈ S, p))
    (sm : s ∈ S) (sd : s ∣ 2^a+1) (uniq : ∀ p ∈ S, p ∣ 2^a+1 → p=s) :
    let m := (2^a+1)/s
    Odd m ∧ m.Coprime (∏ p ∈ S, p) ∧ 2^a+1=s*m := by
  let m := (2^a+1)/s
  have hm : 2^a+1=s*m := (Nat.mul_div_cancel' sd).symm
  have two : 2 ∣ 2^a := dvd_pow_self 2 apos.ne'
  have h2 : s ≠ 2 := fun h => (ps s sm).2 (h ▸ dvd_mul_of_dvd_left two c)
  have nc : ¬ s ∣ c := fun h => (ps s sm).2 (dvd_mul_of_dvd_right h (2^a))
  have du : 2^a+1 ∣ ∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p) := by
    rw [u_split apos hc, Nat.add_comm 1 (2^a)]
    exact dvd_mul_right _ _
  have ns : ¬ s ∣ m := by
    intro h
    have sq : s^2 ∣ 2^a+1 := by rw [hm, pow_two]; exact Nat.mul_dvd_mul_left s h
    exact nc (odd_sq_dvd_lhs_dvd_core ps bal (ps s sm).1 h2 (dvd_mul_of_dvd_left (sq.trans du) _))
  refine ⟨?_, ?_, hm⟩
  · change Odd m
    rw [Nat.odd_iff]
    by_contra! he
    have heven : 2 ∣ m := by omega
    have bad : 2 ∣ s*m := dvd_mul_of_dvd_right heven s
    omega
  · change m.Coprime (∏ p ∈ S, p)
    apply Nat.Coprime.prod_right
    intro p hp
    apply Nat.Coprime.symm
    apply (ps p hp).1.coprime_iff_not_dvd.mpr
    intro hd
    have hbin : p ∣ 2^a+1 := by rw [hm]; exact dvd_mul_of_dvd_right hd s
    exact ns ((uniq p hp hbin) ▸ hd)

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1 (sq_dvd_succ_dvd_core)

/-- The product of the ordinary primes dividing the shift removes every such
prime completely. What remains after removing its dyadic factor is odd and
coprime to the entire ordinary prime product. -/
theorem shift_complement {a c x : ℕ} {S : Finset ℕ} (apos : 0 < a)
    (ps : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2^a*c)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c)) * (∏ p ∈ S, p))
    (hx : x ∈ S) :
    ∃ i d : ℕ, x+1 = 2^i*d*(∏ t ∈ S.filter (fun t => t ∣ 1+x), t) ∧
      Odd d ∧ d.Coprime (∏ t ∈ S, t) ∧ d ∣ 1+x := by
  let E := S.filter (fun t => t ∣ 1+x)
  let e := ∏ t ∈ E, t
  have hE : E ⊆ (1+x).primeFactors := by
    intro p hp
    obtain ⟨hmem, hdiv⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(ps p hmem).1, hdiv, by omega⟩
  have he : e ∣ 1+x :=
    (Finset.prod_dvd_prod_of_subset E (1+x).primeFactors (fun t => t) hE).trans
      (Nat.prod_primeFactors_dvd _)
  obtain ⟨k, hk⟩ := he
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
  obtain ⟨i, d, hdodd, hkd⟩ := Nat.exists_eq_two_pow_mul_odd hk0
  have hdk : d ∣ k := ⟨2^i, hkd.trans (Nat.mul_comm ..)⟩
  have hkn : k ∣ 1+x := ⟨e, hk.trans (Nat.mul_comm ..)⟩
  have hdn := hdk.trans hkn
  refine ⟨i, d, ?_, hdodd, ?_, hdn⟩
  · change x+1 = 2^i*d*e
    calc
      x+1 = e*k := (Nat.add_comm x 1).trans hk
      _ = 2^i*d*e := by rw [hkd, Nat.mul_comm e]
  · apply Nat.Coprime.prod_right
    intro p hp
    apply Nat.Coprime.symm
    apply (ps p hp).1.coprime_iff_not_dvd.mpr
    intro hpd
    have hpE : p ∈ E := Finset.mem_filter.mpr ⟨hp, hpd.trans hdn⟩
    have hpe : p ∣ e := Finset.dvd_prod_of_mem (fun t => t) hpE
    have hsq : p^2 ∣ 1+x := by
      rw [hk, sq]
      exact mul_dvd_mul hpe (hpd.trans hdk)
    have hp2 : p ≠ 2 := fun h => (ps p hp).2
      (h ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 apos.ne') c)
    have hpc := sq_dvd_succ_dvd_core ps bal hx (ps p hp).1 hp2 hsq
    exact (ps p hp).2 (dvd_mul_of_dvd_right hpc (2^a))

end OMA.ForkCoreMass

namespace OMA.ForkFinsetCharge

open Finset

/-- Even when different shifts share a factor, their full product divides the core
provided each charge is odd and is coprime to the simple denominator. -/
theorem source_shift_product {a c m d p : ℕ} {S T : Finset ℕ} (g : ℕ → ℕ)
    (hc : Odd c) (apos : 0 < a)
    (bal : (∏ x ∈ (2^a*c).primeFactors, (1+x^(2^a*c).factorization x)) *
      (∏ x ∈ S, (1+x)) = 2*(2^a*c)*(∏ x ∈ S, x))
    (hm : m ∣ 2^a+1) (om : Odd m) (cm : m.Coprime (∏ x ∈ S, x))
    (sub : T ⊆ S) (hp : p ∈ S \ T)
    (hg : ∀ x ∈ T, g x ∣ 1+x ∧ Odd (g x) ∧ (g x).Coprime (∏ y ∈ S, y))
    (hd : d ∣ 1+p) (od : Odd d) (cd : d.Coprime (∏ y ∈ S, y)) :
    m*(∏ x ∈ T, g x)*d ∣ c := by
  obtain ⟨hpS, hpT⟩ := Finset.mem_sdiff.mp hp
  have kept : T ⊆ S.erase p := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hpT (h ▸ hx), sub hx⟩
  have shifts := (Finset.prod_dvd_prod_of_dvd g (fun x => 1+x)
    (fun x hx => (hg x hx).1)).trans
      (Finset.prod_dvd_prod_of_subset T (S.erase p) (fun x => 1+x) kept)
  have full : (∏ x ∈ T, g x)*d ∣ ∏ x ∈ S, (1+x) := by
    rw [← S.prod_erase_mul (fun x => 1+x) hpS]
    exact Nat.mul_dvd_mul shifts hd
  have oddProd : Odd (∏ x ∈ T, g x) := Nat.coprime_two_right.mp
    (Nat.Coprime.prod_left fun x hx => Nat.coprime_two_right.mpr (hg x hx).2.1)
  have copProd : (∏ x ∈ T, g x).Coprime (∏ y ∈ S, y) :=
    Nat.Coprime.prod_left fun x hx => (hg x hx).2.2
  rw [Nat.mul_assoc]
  exact OMA.ForkCoreMass.source_mass hc apos bal hm full om (oddProd.mul od) cm
    (copProd.mul_left cd)

end OMA.ForkFinsetCharge

namespace OMA.ForkUnaryPath

open Finset

/-- Every parent is above the terminal node and occurs only once. The affine slope uses
the product of the odd edge cofactors at exactly those parents. -/
theorem certificate {S : Finset ℕ} {s q : ℕ} (I D : ℕ → ℕ) (hq : 1≤q)
    (path : Relation.ReflTransGen (fun x y : ℕ => x∈S ∧ y<x ∧ x+1=2^(I x)*D x*y) s q) :
    ∃ (T : Finset ℕ) (E t : ℕ), T⊆S ∧ (∀ x ∈ T, q<x ∧ x ≤ s) ∧ 0<t ∧
      t≤2^E*(∏ x ∈ T, D x) ∧ s=2^E*(∏ x ∈ T, D x)*(q-1)+t := by
  suffices q ≤ s ∧ ∃ (T : Finset ℕ) (E t : ℕ), T⊆S ∧ (∀ x ∈ T, q<x ∧ x ≤ s) ∧ 0<t ∧
      t≤2^E*(∏ x ∈ T, D x) ∧ s=2^E*(∏ x ∈ T, D x)*(q-1)+t from this.2
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨le_rfl,∅,0,1,empty_subset _,by simp,by decide,by simp,?_⟩
    simp only [pow_zero, prod_empty, Nat.one_mul]
    omega
  | @head x y edge _ ih =>
    obtain ⟨hx,hyx,hedge⟩ := edge
    obtain ⟨hqy,T,E,t,hsub,hrange,ht,htb,hform⟩ := ih
    let A := 2^(I x)*D x
    change x+1=A*y at hedge
    have hA : 2≤A := by
      by_contra! h
      have hle := Nat.mul_le_mul_right y (show A≤1 by omega)
      rw [Nat.one_mul] at hle
      omega
    have hAt : 2≤A*t := by
      calc
        2 ≤ A := hA
        _ = A*1 := by simp
        _ ≤ A*t := Nat.mul_le_mul_left A ht
    have fresh : x∉T := fun h => hyx.not_ge (hrange x h).2
    have slope : 2^(I x+E)*(D x*(∏ z ∈ T, D z)) = A*(2^E*(∏ z ∈ T, D z)) := by
      dsimp only [A]
      rw [pow_add]
      ring
    refine ⟨by omega,insert x T,I x+E,A*t-1,insert_subset hx hsub,?_,by omega,?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|h
      · exact ⟨by omega,le_rfl⟩
      · exact ⟨(hrange z h).1, le_trans (hrange z h).2 hyx.le⟩
    · rw [prod_insert fresh, slope]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left A htb)
    · rw [prod_insert fresh, slope, Nat.mul_assoc A _ (q-1)]
      rw [hform, Nat.mul_add] at hedge
      omega

/-- The endpoint of a charged unary chain stays a bounded distance above a binary power after
multiplication by its source and edge cofactors. Both the common multiplier and the offset
are bounded by the fixed odd core. -/
theorem bounded_offset {a E v t m q c : ℕ} (hq : 2 ≤ q) (hm : 0 < m) (hv : 0 < v)
    (ht : 0 < t) (htb : t ≤ 2^E*v) (hc : 0 < c) (resource : m*v ∣ c)
    (seed : m*(2^E*v*(q-1)+t)=2^a+1) :
    ∃ H : ℕ, 0 < H ∧ H ≤ m*v ∧ m*v ≤ c ∧ m*v*q=2^(a-E)+H := by
  let M := m*v
  let P : ℕ := 2^E
  have hP : 0 < P := by dsimp [P]; positivity
  have hM : 0 < M := Nat.mul_pos hm hv
  have hmt : 0 < m*t := Nat.mul_pos hm ht
  have hs : P*(M*(q-1)) + m*t = 2^a+1 := by
    dsimp only [P,M]
    linear_combination seed
  have hMq : 0 < M*(q-1) := Nat.mul_pos hM (by omega)
  have hle := Nat.le_mul_of_pos_right P hMq
  have e_le : E ≤ a := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (by change P ≤ 2^a; omega)
  have hpow : 2^a=P*2^(a-E) := by
    dsimp only [P]
    rw [←pow_add, Nat.add_sub_of_le e_le]
  have hmul := Nat.mul_le_mul_left m htb
  have hadj : m*t  ≤  P*M := by exact hmul.trans (le_of_eq (by dsimp only [M,P];ring))
  have hd : P  ∣  m*t-1 := by
    have h : P  ∣  2^a-P*(M*(q-1)) :=
      Nat.dvd_sub (hpow ▸ dvd_mul_right _ _) (dvd_mul_right _ _)
    convert h using 1
    omega
  let j := (m*t-1)/P
  have hj : j*P=m*t-1 := Nat.div_mul_cancel hd
  have jlt : j < M := by
    have hjM : j*P < M*P := by
      rw [hj,Nat.mul_comm M P]
      omega
    exact Nat.lt_of_mul_lt_mul_right hjM
  have hn : M*(q-1)+j=2^(a-E) := by
    apply (Nat.mul_right_inj hP.ne').mp
    rw [Nat.mul_add, Nat.mul_comm P j, hj, ←hpow]
    omega
  have hq' : q-1+1=q := by omega
  have heq : M*(q-1)+M=M*q := by
    calc
      M*(q-1)+M = M*((q-1)+1) := by ring
      _ = M*q := congrArg (fun z => M*z) hq'
  refine ⟨M-j,by omega,Nat.sub_le _ _,Nat.le_of_dvd hc resource,?_⟩
  change M*q=2^(a-E)+(M-j)
  omega


end OMA.ForkUnaryPath

namespace OMA.ForkUnaryBound

open Finset Relation

/-- For a fork reached by unary support edges from the sole simple binary seed,
one child has enough simple descendants, in product, to cover the size of the fork. -/
theorem support_bound {a c s p q r : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 0 < a)
    (ps : ∀ x ∈ S, x.Prime ∧ ¬x ∣ 2^a*c)
    (bal : (∏ x ∈ (2^a*c).primeFactors, (1+x^(2^a*c).factorization x)) *
      (∏ x ∈ S, (1+x)) = 2*(2^a*c)*(∏ x ∈ S, x))
    (hs : s ∈ S) (hseed : s ∣ 2^a+1) (uniq : ∀ z ∈ S, z ∣ 2^a+1 → z=s)
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) (fork : 1+q=2*p*r)
    (path : ReflTransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y∣x+1 ∧
      ∀ z ∈ S, z∣x+1 → z=y) s q) :
    (∃ M B H : ℕ, M ∣ c ∧ 0 < H ∧ H ≤ M ∧ M ≤ c ∧ M*q=2^B+H) ∧
    (min p r ≤ 3 ∨ ∃ x ∈ ({p,r} : Finset ℕ),
      2*(x+1) < c*(∏ z ∈ S.filter (fun z => z ∣ 1+x), z)) := by
  classical
  let C := fun x : ℕ => ∏ z ∈ S.filter (fun z => z ∣ 1+x), z
  have factors : ∀ x : ℕ, ∃ i d : ℕ, x ∈ S →
      x+1=2^i*d*C x ∧ Odd d ∧ d.Coprime (∏ z ∈ S, z) ∧ d ∣ 1+x := by
    intro x
    by_cases h : x ∈ S
    · obtain ⟨i,d,hf⟩ := ForkCoreMass.shift_complement ha ps bal h
      exact ⟨i,d,fun _ => hf⟩
    · exact ⟨0,1,fun hx => (h hx).elim⟩
  choose I D facts using factors
  have neTwo (x : ℕ) (hx : x∈S) : x ≠ 2 := by
    rintro rfl
    exact (ps 2 hx).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have edge {x y : ℕ} (he : x∈S ∧ y∈S ∧ y∣x+1 ∧ ∀ z ∈ S, z∣x+1 → z=y) :
      x∈S ∧ y<x ∧ x+1=2^(I x)*D x*y := by
    obtain ⟨hx,hy,hd,hu⟩ := he
    obtain ⟨_,_,_,_,hlt⟩ := ForkRootPath.even_cofactor
      (ps x hx).1 (neTwo x hx) (ps y hy).1 (neTwo y hy) hd
    have filt : S.filter (fun z => z∣1+x) = {y} := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hz,hz'⟩
        exact hu z hz (by simpa only [Nat.add_comm] using hz')
      · rintro rfl
        exact ⟨hy,by simpa only [Nat.add_comm] using hd⟩
    exact ⟨hx,hlt,by simpa only [C,filt,Finset.prod_singleton] using (facts x hx).1⟩
  have numericPath : ReflTransGen
      (fun x y : ℕ => x∈S ∧ y<x ∧ x+1=2^(I x)*D x*y) s q := by
    clear hq fork
    induction path with
    | refl => exact .refl
    | tail _ he ih => exact ih.tail (edge he)
  have qpos := (ps q hq).1.two_le
  obtain ⟨T,E,t,sub,between,tpos,tle,aff⟩ := ForkUnaryPath.certificate I D
    (by omega : 1≤q) numericPath
  let m := (2^a+1)/s
  obtain ⟨om,cm,binary⟩ := ForkCoreMass.binary_quotient hc ha ps bal hs hseed uniq
  have mp : 0 < m := by obtain ⟨k,hk⟩ := om; dsimp [m]; omega
  have cp : 0 < c := by obtain ⟨k,hk⟩ := hc; omega
  have seed : m*(2^E*(∏ x ∈ T, D x)*(q-1)+t) = 2^a+1 := by
    rw [← aff, Nat.mul_comm]; exact binary.symm
  have vp : 0 < ∏ x ∈ T, D x := Finset.prod_pos fun x hx => by
    obtain ⟨k,hk⟩ := (facts x (sub hx)).2.1
    omega
  let Offset := (∃ M B H : ℕ, M ∣ c ∧ 0 < H ∧ H ≤ M ∧ M ≤ c ∧ M*q=2^B+H)
  have oriented (x y : ℕ) (hx : x∈S) (hy : y∈S) (eq : 1+q=2*x*y)
      (hI : I x ≤ I y) : Offset ∧ (min x y ≤ 3 ∨ 2*(x+1)<c*C x) := by
    have xl : x < q := by
      have A := (ps x hx).1.two_le
      have B := (ps y hy).1.two_le
      have H := Nat.mul_le_mul_left (2*x) B
      omega
    have outside : x∈S\T :=
      Finset.mem_sdiff.mpr ⟨hx,fun hxt => (Nat.lt_asymm xl (between x hxt).1)⟩
    have res := ForkFinsetCharge.source_shift_product D hc ha bal (Nat.div_dvd_of_dvd hseed)
      om cm sub outside (fun z hz =>
        ⟨(facts z (sub hz)).2.2.2, (facts z (sub hz)).2.1, (facts z (sub hz)).2.2.1⟩)
      (facts x hx).2.2.2 (facts x hx).2.1 (facts x hx).2.2.1
    have other : 2^(I x) ∣ y+1 := (pow_dvd_pow 2 hI).trans
      ⟨D y*C y,by simpa only [Nat.mul_assoc] using (facts y hy).1⟩
    have hmass : m*(∏ z ∈ T, D z) ∣ c := (dvd_mul_right _ (D x)).trans res
    obtain ⟨H,hH,hmul,hc',heq⟩ := ForkUnaryPath.bounded_offset qpos mp vp tpos tle cp hmass seed
    refine ⟨⟨_,a-E,H,hmass,hH,hmul,hc',heq⟩,?_⟩
    simpa only [Nat.zero_add, pow_one] using
      (ForkCleanDyadic.affine_charge_bound (L:=0) mp vp tpos (Nat.zero_le _) (by simpa using tle)
        (ps x hx).1 (ps y hy).1 (ps q hq).1 eq seed (facts x hx).1 other cp res)
  rcases le_total (I p) (I r) with h|h
  · obtain ⟨hoff,res⟩ := oriented p r hp hr fork h
    refine ⟨hoff,?_⟩
    rcases res with hsmall|hb
    · exact Or.inl hsmall
    · exact Or.inr ⟨p,by simp,hb⟩
  · have rev : 1+q=2*r*p := by simpa only [Nat.mul_right_comm] using fork
    obtain ⟨hoff,res⟩ := oriented r p hr hp rev h
    refine ⟨hoff,?_⟩
    rcases res with hsmall|hb
    · exact Or.inl ((min_comm p r) ▸ hsmall)
    · exact Or.inr ⟨r,by simp,hb⟩

end OMA.ForkUnaryBound

/- Splitting a given supplier path at a vertex with a second simple child. -/

namespace OMA.ForkRootPath

open Relation

/-- A given path either has a second child at some intermediate departure, or each
of its edges goes to the unique simple prime divisor of the departing vertex's shift. -/
theorem binary_or_unary {S : Finset ℕ} {s q : ℕ}
    (path : TransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y∣x+1) s q) :
    let edge := fun x y : ℕ => x∈S ∧ y∈S ∧ y∣x+1
    (∃ x y z : ℕ, ReflTransGen edge s x ∧ edge x y ∧ ReflTransGen edge y q ∧
      edge x z ∧ z≠y) ∨
    TransGen (fun x y : ℕ => edge x y ∧ ∀ v∈S, v∣x+1 → v=y) s q := by
  classical
  dsimp only
  induction path with
  | @single y e =>
    by_cases uniq : ∀v∈S, v∣s+1 → v=y
    · exact Or.inr (.single ⟨e,uniq⟩)
    · push Not at uniq
      obtain ⟨z,hz,div,ne⟩ := uniq
      exact Or.inl ⟨s,y,z,.refl,e,.refl,⟨e.1,hz,div⟩,ne⟩
  | @tail x y pre e ih =>
    rcases ih with ⟨u,v,z,entry,uv,exit,other,different⟩ | unary
    · exact Or.inl ⟨u,v,z,entry,uv,exit.tail e,other,different⟩
    by_cases uniq : ∀v∈S, v∣x+1 → v=y
    · exact Or.inr (unary.tail ⟨e,uniq⟩)
    · push Not at uniq
      obtain ⟨z,hz,div,ne⟩ := uniq
      exact Or.inl ⟨x,y,z,pre.to_reflTransGen,e,.refl,⟨e.1,hz,div⟩,ne⟩

end OMA.ForkRootPath

/- A two-generation restriction at a fork, obtained by counting odd prime
factors congruent to two modulo three in the shifts of its children. -/

namespace OMA.ForkTernary
open Nat
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H1_R1

private theorem neg_factor {n : ℕ} (hn : n % 3 = 2) :
    ∃ t : ℕ, t.Prime ∧ t ∣ n ∧ t % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have prime := Nat.minFac_prime (show n ≠ 1 by omega)
    obtain ⟨m, he⟩ := Nat.minFac_dvd n
    by_cases ha : n.minFac % 3 = 2
    · exact ⟨n.minFac, prime, Nat.minFac_dvd n, ha⟩
    have hr := congrArg (· % 3) he
    change n % 3 = (n.minFac*m)%3 at hr
    rw [Nat.mul_mod, hn] at hr
    have hm : m%3=2 := by
      rcases (show n.minFac%3=0 ∨ n.minFac%3=1 by omega) with h | h
      · simp [h] at hr
      · simpa [h] using hr.symm
    have hlt : m < n := by
      have := prime.two_le
      have : 0 < m := by omega
      nlinarith
    obtain ⟨t, ht, htm, htr⟩ := ih m hlt hm
    exact ⟨t, ht, htm.trans ⟨n.minFac, he.trans (Nat.mul_comm _ _)⟩, htr⟩

/-- An even two-adic exponent in the shift of a prime congruent to one
modulo three forces an odd factor congruent to two modulo three. -/
theorem negative_child {x : ℕ} (hx : x%3=1) (he : Even ((1+x).factorization 2)) :
    ∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t ∣ 1+x ∧ t%3=2 := by
  let m := ordCompl[2] (1+x)
  have fac : 2^((1+x).factorization 2)*m = 1+x := Nat.ordProj_mul_ordCompl_eq_self _ _
  obtain ⟨k, hk⟩ := he
  have hpow : 2^((1+x).factorization 2)%3=1 := by
    rw [hk, ← two_mul, pow_mul]
    simpa [Nat.ModEq] using (show (4 : ℕ) ≡ 1 [MOD 3] by decide).pow k
  have hmod := congrArg (· % 3) fac
  change (2^((1+x).factorization 2)*m)%3=(1+x)%3 at hmod
  rw [Nat.mul_mod, hpow] at hmod
  simp only [one_mul, Nat.mod_mod] at hmod
  obtain ⟨t, tp, td, tr⟩ := neg_factor (show m%3=2 by omega)
  have t2 : t ≠ 2 := by
    rintro rfl
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+x≠0) td
  exact ⟨t,tp,t2,td.trans ⟨_, by rw [←fac, Nat.mul_comm]⟩,tr⟩

private theorem shared {a c d x y : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime ∧ ¬s ∣ 2^a*c)
    (bal : (∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏ s ∈ S, (1+s)) = (2*(2^a*c))*(∏ s ∈ S, s))
    (dx : d.Prime) (d2 : d≠2) (xx : x∈S) (yy : y∈S) (xy : x≠y)
    (h1 : d ∣ 1+x) (h2 : d ∣ 1+y) : d∣c := by
  have sub : ({x,y} : Finset ℕ) ⊆ S := by simpa [Finset.insert_subset_iff] using And.intro xx yy
  have prod := Finset.prod_dvd_prod_of_subset ({x,y} : Finset ℕ) S (fun t => 1+t) sub
  rw [Finset.prod_pair xy] at prod
  apply odd_sq_dvd_lhs_dvd_core hS bal dx d2
  rw [pow_two]
  exact ((Nat.mul_dvd_mul h1 h2).trans prod).mul_left _

/-- Two distinct ordinary vertices congruent to one modulo three, both with
even two-adic shift exponent, force a negative-residue prime into the core
unless three already divides it. -/
theorem core_child {a c p r : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime ∧ ¬s ∣ 2^a*c)
    (bal : (∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏ s ∈ S, (1+s)) = (2*(2^a*c))*(∏ s ∈ S, s))
    (hp : p∈S) (hr : r∈S) (hne : p≠r) (hp3 : p%3=1) (hr3 : r%3=1)
    (ep : Even ((1+p).factorization 2)) (er : Even ((1+r).factorization 2)) :
    3∣c ∨ ∃ t : ℕ, t.Prime ∧ t≠2 ∧ t%3=2 ∧ t∣c ∧ (t∣1+p ∨ t∣1+r) := by
  obtain ⟨x,xp,x2,xd,xr⟩ := negative_child hp3 ep
  obtain ⟨y,yp,y2,yd,yr⟩ := negative_child hr3 er
  by_cases xc : x∣c
  · exact Or.inr ⟨x,xp,x2,xr,xc,Or.inl xd⟩
  by_cases yc : y∣c
  · exact Or.inr ⟨y,yp,y2,yr,yc,Or.inr yd⟩
  have xmem := mem_S_of_dvd_succ hS bal hp xp x2 xc xd
  have ymem := mem_S_of_dvd_succ hS bal hr yp y2 yc yd
  have ne : x≠y := by
    rintro rfl
    exact xc (shared hS bal xp x2 hp hr hne xd yd)
  exact Or.inl (shared hS bal (by decide : Nat.Prime 3) (by decide) xmem ymem ne
    (by omega) (by omega))

/-- At a prime fork with children greater than three, two even valuations
force a core divisor either immediately or one generation below the fork. -/
theorem fork_core {a c p r q : ℕ} {S : Finset ℕ}
    (hS : ∀ s ∈ S, s.Prime ∧ ¬s ∣ 2^a*c)
    (bal : (∏ t ∈ (2^a*c).primeFactors, (1+t^(2^a*c).factorization t)) *
      (∏ s ∈ S, (1+s)) = (2*(2^a*c))*(∏ s ∈ S, s))
    (hp : p∈S) (hr : r∈S) (hne : p≠r) (lp : 3<p) (lr : 3<r)
    (hq : q.Prime) (eq : 1+q=2*p*r)
    (ep : Even ((1+p).factorization 2)) (er : Even ((1+r).factorization 2)) :
    3∣c ∨ ∃ t : ℕ, t.Prime ∧ t≠2 ∧ t%3=2 ∧ t∣c ∧ (t∣1+p ∨ t∣1+r) := by
  have lq : 3<q := by
    have := Nat.mul_le_mul (show 3≤p by omega) (show 3≤r by omega)
    nlinarith
  have nr {t : ℕ} (pr : t.Prime) (ht : 3<t) : t%3≠0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have pn := nr (hS p hp).1 lp
  have rn := nr (hS r hr).1 lr
  have qn := nr hq lq
  have congr := congrArg (· % 3) eq
  change (1+q)%3=(2*p*r)%3 at congr
  rw [Nat.mul_mod (2*p) r, Nat.mul_mod 2 p] at congr
  rcases (show p%3=1 ∨ p%3=2 by omega) with hp3 | hp3 <;>
    rcases (show r%3=1 ∨ r%3=2 by omega) with hr3 | hr3
  · exact core_child hS bal hp hr hne hp3 hr3 ep er
  · rw [hp3,hr3] at congr
    norm_num at congr
    omega
  · rw [hp3,hr3] at congr
    norm_num at congr
    omega
  · exact Or.inl (shared hS bal (by decide : Nat.Prime 3) (by decide) hp hr hne
      (by omega) (by omega))

end OMA.ForkTernary

namespace OMA.ForkUnaryPath

theorem strict_offset {M H B q : ℕ} (hm : 0 < M) (hh : 0 < H) (hle : H ≤ M)
    (hq : 1 ≤ q) (h3 : 3 ∣ q-1) (heq : M*q=2^B+H) :
    H < M ∧ 1 < M ∧ q = 2^B/M+1 := by
  have hrec : M*(q-1)+M=M*q := by
    calc
      M*(q-1)+M = M*((q-1)+1) := by ring
      _ = M*q := congrArg (fun z => M*z) (by omega)
  have hlt : H < M := by
    by_contra! h
    have he : M*(q-1)=2^B := by omega
    have hd : 3 ∣ 2^B := he ▸ dvd_mul_of_dvd_right h3 M
    exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  refine ⟨hlt,by omega,?_⟩
  have h : 2^B=(M-H)+M*(q-1) := by omega
  rw [h, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (Nat.sub_lt hm hh)]
  omega

end OMA.ForkUnaryPath

/- The selected fork child has a dyadic part bounded by the fixed odd core. -/

namespace OMA.ForkChildDyadic

/-- The product of distinct odd support primes dividing a child shift is coprime to its
full dyadic part. The strict arm-size inequality therefore bounds that part by the core. -/
theorem bound {a c x : ℕ} {S : Finset ℕ} (ha : 0<a)
    (ps : ∀ z ∈ S, z.Prime ∧ ¬z ∣ 2^a*c)
    (hb : 2*(x+1) < c*(∏ z ∈ S.filter (fun z => z ∣ 1+x), z)) :
    2^((1+x).factorization 2+1) < c := by
  let F := S.filter (fun z => z ∣ 1+x)
  let v := ∏ z ∈ F, z
  let k := (1+x).factorization 2
  have sub : F ⊆ (1+x).primeFactors := by
    intro z hz
    obtain ⟨hzS,hzdiv⟩ := Finset.mem_filter.mp hz
    exact Nat.mem_primeFactors.mpr ⟨(ps z hzS).1,hzdiv,by omega⟩
  have hv : v ∣ 1+x :=
    (Finset.prod_dvd_prod_of_subset F (1+x).primeFactors (fun z => z) sub).trans
      (Nat.prod_primeFactors_dvd _)
  have cop : Nat.Coprime 2 v := by
    apply Nat.Coprime.prod_right
    intro z hz
    obtain ⟨hzS,_⟩ := Finset.mem_filter.mp hz
    apply (Nat.coprime_primes Nat.prime_two (ps z hzS).1).mpr
    rintro rfl
    exact (ps 2 hzS).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
  have both : 2^k*v ∣ 1+x :=
    (cop.pow_left k).mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd (1+x) 2) hv
  have le := Nat.le_of_dvd (by omega : 0<1+x) both
  apply Nat.lt_of_mul_lt_mul_right (a:=v)
  calc
    2^((1+x).factorization 2+1)*v = 2*(2^k*v) := by dsimp only [k]; rw [pow_succ]; ring
    _ ≤ 2*(1+x) := Nat.mul_le_mul_left 2 le
    _ = 2*(x+1) := by omega
    _ < c*v := hb

end OMA.ForkChildDyadic

/- Common child-shift powers of two in the bounded offset of an ordinary fork. -/

namespace OMA.ForkUnaryPath

/-- A binary power shared by both child shifts forces one additional factor of two in
the difference between the multiplier and offset at their parent. -/
theorem offset_dyadic {p q r M H B i : ℕ} (hq : 1 < q) (hm : 0 < M)
    (hle : H ≤ M) (fork : 1+q=2*p*r) (bound : M*q=2^B+H)
    (hp : 2^i ∣ p+1) (hr : 2^i ∣ r+1) : 2^(i+1) ∣ M-H := by
  have sub : p*(r+1)-(p+1)=p*r-1 := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hd : 2^i ∣ p*r-1 := sub ▸ Nat.dvd_sub (dvd_mul_of_dvd_right hr p) hp
  have hqeq : q-1=2*(p*r-1) := by rw [Nat.mul_assoc] at fork; omega
  have hqdiv : 2^(i+1) ∣ q-1 := by
    rw [hqeq, pow_succ, Nat.mul_comm (2^i) 2]
    exact Nat.mul_dvd_mul_left 2 hd
  have hmrec : M*(q-1)+M=M*q := by
    calc
      M*(q-1)+M = M*((q-1)+1) := by ring
      _ = M*q := congrArg (fun z => M*z) (by omega)
  have hlen := Nat.le_of_dvd (show 0 < q-1 by omega) hqdiv
  have hmul := Nat.le_mul_of_pos_left (q-1) hm
  have hB : i+1 ≤ B := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp (by omega)
  have diff : 2^B-M*(q-1)=M-H := by omega
  exact diff ▸ Nat.dvd_sub (pow_dvd_pow 2 hB) (dvd_mul_of_dvd_right hqdiv M)

/-- The intrinsic bound using the smaller of the two binary valuations. -/
theorem offset_child_valuations {p q r M H B : ℕ} (hq : 1 < q) (hm : 0 < M)
    (hle : H ≤ M) (fork : 1+q=2*p*r) (bound : M*q=2^B+H) :
    2^(min ((1+p).factorization 2) ((1+r).factorization 2)+1) ∣ M-H := by
  apply offset_dyadic hq hm hle fork bound
  · rw [Nat.add_comm p 1]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+p≠0)).mpr (min_le_left _ _)
  · rw [Nat.add_comm r 1]
    exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+r≠0)).mpr (min_le_right _ _)

end OMA.ForkUnaryPath

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H1_R1_H1_R1

/-- Two different ordinary primes divide the binary source. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ x ∈ b.primeFactors, (1+x^b.factorization x)
    let edge := fun x y : ℕ => x∈S ∧ y∈S ∧ y∣x+1
    5≤a → 4≤S.card → S⊆Finset.Icc 3 u →
    (∀ x∈S, x.Prime ∧ ¬x∣b) → u*(∏ x∈S,(1+x)) = 2*b*(∏ x∈S,x) →
    ∀ q p r : ℕ, q∈S → p∈S → r∈S → p≠r → 1+q=2*p*r →
    ¬q∣u → ¬p∣u → ¬r∣u → max c 3 < min p r →
    (Even ((1+p).factorization 2) → Even ((1+r).factorization 2) →
      3∣c ∨ ∃ t : ℕ, t.Prime ∧ t≠2 ∧ t%3=2 ∧ t∣c ∧ (t∣1+p ∨ t∣1+r)) →
    ∀ s ∈ S, s∣2^a+1 → Relation.TransGen edge s q →
    (∃ z ∈ S, z∣2^a+1 ∧ z≠s) → min p r ≤ B

/-- The unique binary seed has a second ordinary branch strictly above the given fork. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ x ∈ b.primeFactors, (1+x^b.factorization x)
    let edge := fun x y : ℕ => x∈S ∧ y∈S ∧ y∣x+1
    5≤a → 4≤S.card → S⊆Finset.Icc 3 u →
    (∀ x∈S, x.Prime ∧ ¬x∣b) → u*(∏ x∈S,(1+x)) = 2*b*(∏ x∈S,x) →
    ∀ q p r : ℕ, q∈S → p∈S → r∈S → p≠r → 1+q=2*p*r →
    ¬q∣u → ¬p∣u → ¬r∣u → max c 3 < min p r →
    (Even ((1+p).factorization 2) → Even ((1+r).factorization 2) →
      3∣c ∨ ∃ t : ℕ, t.Prime ∧ t≠2 ∧ t%3=2 ∧ t∣c ∧ (t∣1+p ∨ t∣1+r)) →
    ∀ s ∈ S, s∣2^a+1 → Relation.TransGen edge s q →
    (∀ z ∈ S, z∣2^a+1 → z=s) →
    (∃ x y z : ℕ, Relation.ReflTransGen edge s x ∧ edge x y ∧
      Relation.ReflTransGen edge y q ∧ edge x z ∧ z≠y) → min p r ≤ B

/-- Every step above the fork has a unique ordinary child. A child of the fork must still carry a sufficiently large product of ordinary primes. -/
def H3 : Prop := ∀ c : ℕ, Odd c → (∀ t ∈ c.primeFactors, 2 ≤ c.factorization t) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*c
    let u := ∏ x ∈ b.primeFactors, (1+x^b.factorization x)
    let edge := fun x y : ℕ => x∈S ∧ y∈S ∧ y∣x+1
    5≤a → 4≤S.card → S⊆Finset.Icc 3 u →
    (∀ x∈S, x.Prime ∧ ¬x∣b) → u*(∏ x∈S,(1+x)) = 2*b*(∏ x∈S,x) →
    ∀ q p r : ℕ, q∈S → p∈S → r∈S → p≠r → 1+q=2*p*r →
    ¬q∣u → ¬p∣u → ¬r∣u → max c 3 < min p r →
    (Even ((1+p).factorization 2) → Even ((1+r).factorization 2) →
      3∣c ∨ ∃ t : ℕ, t.Prime ∧ t≠2 ∧ t%3=2 ∧ t∣c ∧ (t∣1+p ∨ t∣1+r)) →
    ∀ s ∈ S, s∣2^a+1 → Relation.TransGen edge s q →
    (∀ z ∈ S, z∣2^a+1 → z=s) →
    Relation.TransGen (fun x y => edge x y ∧ ∀ z∈S, z∣x+1 → z=y) s q →
    (∃ M H B' : ℕ, M∣c ∧ 0<H ∧ H<M ∧ M*q=2^B'+H ∧ q=2^B'/M+1 ∧
      2^(min ((1+p).factorization 2) ((1+r).factorization 2)+1) ∣ M-H) →
    (∃ x ∈ ({p,r} : Finset ℕ), let U := S.filter (fun t => t ∣ 1+x)
      U.Nonempty ∧ 2*(x+1) < c*(∏ t ∈ U,t) ∧ 2^((1+x).factorization 2+1)<c) → min p r ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H1_R1.H1 := by
  classical
  intro Hmulti Hbranch Hsingle c hc core
  obtain ⟨B1, h1⟩ := Hmulti c hc core
  obtain ⟨B2, h2⟩ := Hbranch c hc core
  obtain ⟨B3, h3⟩ := Hsingle c hc core
  let C := ∏ x ∈ c.primeFactors, (1+x^c.factorization x)
  let bound := max (max C (max c 3)) (max B1 (max B2 B3))
  refine ⟨bound,?_⟩
  intro a S
  dsimp only
  intro a5 four sub ps bal q hq _ p r pp rp hp hr hne _ _ split qu pu ru _ _
  by_cases small : min p r ≤ max c 3
  · exact (small.trans (le_max_right C _)).trans (le_max_left _ _)
  have large : max c 3 < min p r := by omega
  have residue := OMA.ForkTernary.fork_core ps bal hp hr hne
    (by have := min_le_left p r; have := le_max_right c 3; omega)
    (by have := min_le_right p r; have := le_max_right c 3; omega) (ps q hq).1 split
  obtain fixed | ⟨s,hs,sd,path⟩ := OMA.ForkRootPath.fixed_or_binary (by omega) hc ps bal hq qu rp split
  · exact (fixed.trans (le_max_left _ _)).trans (le_max_left _ _)
  by_cases another : ∃ z ∈ S, z∣2^a+1 ∧ z≠s
  · exact ((h1 a S a5 four sub ps bal q p r hq hp hr hne split qu pu ru large residue
      s hs sd path another).trans (le_max_left _ _)).trans (le_max_right _ _)
  have onlyRoot (z : ℕ) (hz : z∈S) (zd : z∣2^a+1) : z=s := by
    by_contra different
    exact another ⟨z,hz,zd,different⟩
  obtain prior | unary := OMA.ForkRootPath.binary_or_unary path
  · exact (((h2 a S a5 four sub ps bal q p r hq hp hr hne split qu pu ru large residue
      s hs sd path onlyRoot prior).trans (le_max_left _ _)).trans
      (le_max_right _ _)).trans (le_max_right _ _)
  have raw : Relation.ReflTransGen (fun x y : ℕ => x∈S ∧ y∈S ∧ y∣x+1 ∧
      ∀ z∈S, z∣x+1 → z=y) s q :=
    by simpa only [and_assoc] using unary.to_reflTransGen
  have ⟨⟨M,B',H,dM,hH,hHM,_,eq⟩,charge⟩ :=
    OMA.ForkUnaryBound.support_bound hc (by omega) ps bal hs sd onlyRoot hp hq hr split raw
  have ht := OMA.ForkCleanDyadic.three_at_fork pp rp (ps q hq).1
    (by have := min_le_left p r; have := le_max_right c 3; omega)
    (by have := min_le_right p r; have := le_max_right c 3; omega) split
  obtain ⟨strict,_,norm⟩ := OMA.ForkUnaryPath.strict_offset (by omega) hH hHM
    (ps q hq).1.one_le ht eq
  have offset : ∃ M H B' : ℕ, M∣c ∧ 0<H ∧ H<M ∧ M*q=2^B'+H ∧ q=2^B'/M+1 ∧
      2^(min ((1+p).factorization 2) ((1+r).factorization 2)+1) ∣ M-H :=
    ⟨M,H,B',dM,hH,strict,eq,norm, OMA.ForkUnaryPath.offset_child_valuations
      (ps q hq).1.one_lt (by omega) hHM split eq⟩
  rcases charge with sm | witness
  · have cm := le_max_right c 3
    omega
  obtain ⟨x,hx,ineq⟩ := witness
  have inhabited : (S.filter fun z => z∣1+x).Nonempty := by
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty.mp empty, Finset.prod_empty, Nat.mul_one] at ineq
    have lower : min p r ≤ x := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    have cm := le_max_left c 3
    omega
  exact (((h3 a S a5 four sub ps bal q p r hq hp hr hne split qu pu ru large residue
    s hs sd path onlyRoot unary offset ⟨x,hx,inhabited,ineq,OMA.ForkChildDyadic.bound (by omega) ps ineq⟩).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H1_R1_H1_R1

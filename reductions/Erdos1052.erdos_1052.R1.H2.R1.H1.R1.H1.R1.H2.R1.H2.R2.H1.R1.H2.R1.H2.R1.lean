import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1

/-!
# Fixed dyadic orders in the two-path problem

For even exponents, a seed prime congruent to two modulo three can only lie
on a singleton path. Telescoping the other path bounds a seed factor unless
the singleton is the entire seed. In that event its removal lowers the
exponent by one and leaves a one-path balance.
-/
-- Credit: @UlteriorAI
-- The path product, one-path bound, and residual balance are from @sobrien032.
-- The prime-factor argument modulo three also appears in work by @archittyagi06.
-- uses note #299058
-- uses note #315126

namespace Forest31TwoPath
open Finset

private theorem prime_two_mod_three {N : ℕ} (residue : N % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ N ∧ p % 3 = 2 := by
  by_contra! none
  have ones : ∀ p ∈ N.primeFactorsList, p % 3 = 1 := by
    intro p hp
    have dvd := Nat.dvd_of_mem_primeFactorsList hp
    have two := none p (Nat.prime_of_mem_primeFactorsList hp) dvd
    have nz : p % 3 ≠ 0 := fun h => by
      have := (Nat.dvd_of_mod_eq_zero h).trans dvd
      omega
    omega
  have prod_one (l : List ℕ) (h : ∀ p ∈ l, p % 3 = 1) : l.prod % 3 = 1 := by
    induction l with
    | nil => decide
    | cons p l ih =>
      rw [List.prod_cons, Nat.mul_mod, h p (by simp), ih (fun q hq => h q (by simp [hq]))]
  have := prod_one _ ones
  rw [Nat.prod_primeFactorsList (by omega : N ≠ 0), residue] at this
  contradiction

private theorem seed_odd {a : ℕ} (ha : 0 < a) : Odd ((2:ℕ)^a+1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  exact ⟨2^j, by rw [pow_succ]; ring⟩

/-- Every odd prime dividing this seed has order constraint 2^(s+1) ∣ p-1. -/
private theorem seed_prime_shape {s t a p : ℕ} (shape : a = 2^s*t)
    (hp : p.Prime) (hp2 : p ≠ 2) (dvd : p ∣ 2^a+1) :
    ∃ h, p = h*2^(s+1)+1 := by
  apply Nat.pow_pow_add_primeFactors_one_lt (a := (2:ℕ)^t) hp hp2
  rwa [← pow_mul, Nat.mul_comm t, ← shape]

private theorem order_le_prime {s t a p : ℕ} (ha : 0<a) (shape : a=2^s*t)
    (hp : p.Prime) (dvd : p ∣ 2^a+1) : s ≤ p := by
  have hp2 : p ≠ 2 := fun e => (seed_odd ha).not_two_dvd_nat (e ▸ dvd)
  obtain ⟨j,eq⟩ := seed_prime_shape shape hp hp2 dvd
  have jp : 0<j := by
    by_contra! h
    have := hp.one_lt
    simp [Nat.eq_zero_of_le_zero h] at eq
    omega
  have := Nat.le_mul_of_pos_left (2^(s+1)) jp
  have := (s+1).lt_two_pow_self
  omega

private theorem seed_member_unused {a p : ℕ} {U : Finset ℕ}
    (pr : ∀ q∈U, q.Prime)
    (bal : (2^a+1)*2^21*(∏ q∈U,(q+1)) = 2^a*2237301*(∏ q∈U,q))
    (hpp : p.Prime) (big : 31 < p) (dvd : p ∣ 2^a+1) :
    p∈U ∧ ∀ q∈U, ¬p ∣ q+1 := by
  have no (n : ℕ) (hn : 0<n) (small : n<p) : ¬p∣n := fun h =>
    (Nat.le_of_dvd hn h).not_gt small
  have fixed : ¬p ∣ 2^a*2237301 := by
    rw [show (2237301:ℕ)=3^8*11*31 by decide]
    simp only [hpp.dvd_mul]
    intro h
    rcases h with h | (h | h) | h
    · exact no 2 (by decide) (by omega) (hpp.dvd_of_dvd_pow h)
    · have := hpp.dvd_of_dvd_pow h
      exact no 3 (by decide) (by omega) this
    · exact no 11 (by decide) (by omega) h
    · exact no 31 (by decide) big h
  have dv : p ∣ 2^a*2237301*(∏ q∈U,q) := bal ▸ (dvd.mul_right _ |>.mul_right _)
  obtain ⟨r,hr,dr⟩ := hpp.prime.exists_mem_finset_dvd ((hpp.dvd_mul.mp dv).resolve_left fixed)
  have mem : p∈U := ((Nat.prime_dvd_prime_iff_eq hpp (pr r hr)).mp dr) ▸ hr
  refine ⟨mem, ?_⟩
  obtain ⟨c,hc⟩ := dvd
  have erased : c*2^21*(∏ q∈U,(q+1)) = 2^a*2237301*(∏ q∈U.erase p,q) := by
    apply Nat.eq_of_mul_eq_mul_left hpp.pos
    rw [hc, ← U.mul_prod_erase (fun q : ℕ => q) mem] at bal
    linear_combination bal
  intro q hq divides
  have d : p ∣ 2^a*2237301*(∏ q∈U.erase p,q) := by
    rw [← erased]
    exact (divides.trans (dvd_prod_of_mem (fun x : ℕ => x+1) hq)).mul_left _
  obtain ⟨r,hr,dr⟩ := hpp.prime.exists_mem_finset_dvd ((hpp.dvd_mul.mp d).resolve_left fixed)
  exact (mem_erase.mp hr).1 ((Nat.prime_dvd_prime_iff_eq hpp (pr r (mem_of_mem_erase hr))).mp dr).symm

private theorem only_singleton {U V : Finset ℕ} {p : ℕ}
    (pr : ∀ q∈U, q.Prime ∧ q≠3) (res : p%3=2)
    (unused : ∀ q∈U, ¬p ∣ q+1) (pv : p∈V)
    (path : ∃ (n : ℕ) (v k : ℕ→ℕ), V=(range (n+1)).image v ∧
      (∀ i≤n,v i∈U) ∧ Set.InjOn v (range (n+1)) ∧
      ∀ i<n, 0<k i ∧ v (i+1)+1=2^(k i)*v i) : V={p} := by
  obtain ⟨n,v,k,rfl,mem,_,edge⟩ := path
  obtain ⟨i,hi,eq⟩ := mem_image.mp pv
  have lin := mem_range.mp hi
  have last : i=n := by
    by_contra ne
    have e := (edge i (by omega)).2
    apply unused _ (mem (i+1) (by omega))
    rw [e, eq]
    exact dvd_mul_left _ _
  subst i
  cases n with
  | zero => simp [eq]
  | succ j =>
    have e := (edge j (by omega)).2
    have div : 3 ∣ 2^(k j)*v j := by rw [← e, eq]; omega
    rcases Nat.prime_three.dvd_mul.mp div with dy | pred
    · have := Nat.prime_three.dvd_of_dvd_pow dy
      omega
    · have hz := pr _ (mem j (by omega))
      exact False.elim (hz.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hz.1).mp pred).symm)

/-- Cancelling a singleton seed prime and every internal edge of the other
path leaves just its terminal prime and the bounded complement on the right. -/
private theorem telescope_singleton {a p c B n : ℕ} {U : Finset ℕ} (v k : ℕ→ℕ)
    (hp : p∈U) (hp0 : 0<p) (hc : 2^a+1=p*c)
    (pr : ∀ q∈U, q.Prime)
    (bal : (2^a+1)*2^21*(∏ q∈U,(q+1)) = 2^a*2237301*(∏ q∈U,q))
    (mem : ∀ i≤n, v i∈U.erase p) (inj : Set.InjOn v (range (n+1)))
    (edge : ∀ i<n, v (i+1)+1=2^(k i)*v i)
    (cover : ∀ q∈U.erase p, q∉(range (n+1)).image v → q≤B) :
    ∃ D L : ℕ, 0<D ∧ D≤2237301*(B+1)^(B+1) ∧
      c*(p+1)*L=2^a*D*v n := by
  classical
  let R := range (n+1)
  let W := R.image v
  let J := (U.erase p) \ W
  let s (i : ℕ) := ∑ j∈range i, k j
  have inc (i : ℕ) : s (i+1) = s i+k i := sum_range_succ _ _
  have sub : W ⊆ U.erase p := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact mem i (Nat.lt_succ_iff.mp (mem_range.mp hi))
  have split (f : ℕ→ℕ) :
      (∏ q∈U,f q) = f p*((∏ q∈J,f q)*(∏ i∈R,f (v i))) := by
    rw [← U.mul_prod_erase f hp, ← prod_sdiff (f:=f) sub]
    dsimp only [W]
    rw [prod_image inj]
  have size (q) (hq : q∈J) : q≤B :=
    cover q (mem_sdiff.mp hq).1 (mem_sdiff.mp hq).2
  have small : J ⊆ range (B+1) := fun q hq => mem_range.mpr (Nat.lt_succ_of_le (size q hq))
  have card : J.card≤B+1 := (card_le_card small).trans_eq (card_range _)
  have jBound : (∏ q∈J,q) ≤ (B+1)^(B+1) := by
    calc
      _ ≤ ∏ _q∈J,(B+1) := prod_le_prod' fun q hq => (size q hq).trans (by omega)
      _ = (B+1)^J.card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) card
  let D := 2237301*(∏ q∈J,q)
  let L := 2^21*(∏ q∈J,(q+1))*((v 0+1)*2^(s n))
  have jpos : 0 < ∏ q∈J,q := prod_pos fun q hq =>
    (pr q (mem_of_mem_erase (mem_sdiff.mp hq).1)).pos
  refine ⟨D,L,by dsimp [D]; positivity, Nat.mul_le_mul_left _ jBound, ?_⟩
  have vpos : 0 < ∏ i∈R,v i := prod_pos fun i hi =>
    (pr _ (mem_of_mem_erase (mem i (Nat.lt_succ_iff.mp (mem_range.mp hi))))).pos
  have tel := Forest31Ref.path_product v k s (by simp [s]) (fun i _ => inc i) edge
  change (∏ i∈R,(v i+1))*v n = (v 0+1)*2^(s n)*(∏ i∈R,v i) at tel
  rw [split (fun q => q+1),split (fun q => q),hc] at bal
  apply Nat.eq_of_mul_eq_mul_left hp0
  apply Nat.eq_of_mul_eq_mul_right vpos
  calc
    _ = (p*c)*2^21*((p+1)*(∏ q∈J,(q+1))) * (((v 0+1)*2^(s n))*(∏ i∈R,v i)) := by
      dsimp only [L]; ring
    _ = ((p*c)*2^21*((p+1)*((∏ q∈J,(q+1))*(∏ i∈R,(v i+1))))) * v n := by
      rw [← tel]; ring
    _ = _ := by rw [bal]; dsimp only [D]; ring

/-- Either the singleton prime is the whole seed, or the seed has a prime
factor bounded solely in terms of the complement bound. -/
private theorem bounded_seed_factor {a p c D L q : ℕ} (ha : 0<a)
    (shape : ∃ h, p=4*h+1) (hp : p.Prime) (hq : q.Prime)
    (seed : 2^a+1=p*c) (hd : 0<D) (terminal : c*(p+1)*L=2^a*D*q) :
    p=2^a+1 ∨ ∃ r, r.Prime ∧ r∣2^a+1 ∧ r≤2*D := by
  by_cases one : c=1
  · exact Or.inl (by simpa [one] using seed.symm)
  right
  by_cases factor : q∣c
  · obtain ⟨j,hj⟩ := factor
    obtain ⟨h,hh⟩ := shape
    have cancelled : j*(p+1)*L=2^a*D := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rw [hj] at terminal
      linear_combination terminal
    let u := 2*h+1
    have odd : Odd u := ⟨h,rfl⟩
    have div : u∣2^a*D := by
      rw [←cancelled,show p+1=2*u by dsimp [u]; omega]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
    have bound := Nat.le_of_dvd hd ((odd.coprime_two_right.pow_right a).dvd_of_dvd_mul_left div)
    exact ⟨p,hp,seed ▸ dvd_mul_right _ _,by dsimp [u] at bound; omega⟩
  · have odd : Odd c := by
      have := seed_odd ha
      rw [seed, Nat.odd_mul] at this
      exact this.2
    have div : c ∣ 2^a*D*q := terminal ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have cd : c∣D := (odd.coprime_two_right.pow_right a).dvd_of_dvd_mul_left
      (((hq.coprime_iff_not_dvd.mpr factor).symm).dvd_of_dvd_mul_right div)
    obtain ⟨r,hr,rd⟩ := Nat.exists_prime_and_dvd one
    refine ⟨r,hr,rd.trans (seed ▸ dvd_mul_left _ _),?_⟩
    have bound := Nat.le_of_dvd hd (rd.trans cd)
    omega

/-- Removing the entire prime seed turns its successor p+1 into twice
the binary seed for the preceding exponent. -/
private theorem peel_seed {e p : ℕ} {U : Finset ℕ} (mem : p∈U)
    (seed : p=2^(e+1)+1)
    (bal : (2^(e+1)+1)*2^21*(∏ q∈U,(q+1)) = 2^(e+1)*2237301*(∏ q∈U,q)) :
    (2^e+1)*2^21*(∏ q∈U.erase p,(q+1)) = 2^e*2237301*(∏ q∈U.erase p,q) := by
  have pos : 0<p := by omega
  have eq : (p+1)*2^21*(∏ q∈U.erase p,(q+1))=2^(e+1)*2237301*(∏ q∈U.erase p,q) := by
    rw [←seed, ← U.mul_prod_erase (fun q : ℕ => q+1) mem,
      ← U.mul_prod_erase (fun q : ℕ => q) mem] at bal
    apply Nat.eq_of_mul_eq_mul_left pos
    linear_combination bal
  rw [show p+1=2^e*2+2 by rw [seed,pow_succ], pow_succ] at eq
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
  linear_combination eq

private theorem one_path_bound (B : ℕ) : ∃ M : ℕ, ∀ (a : ℕ) (U W : Finset ℕ), 0<a →
    (∀ q∈U, q.Prime ∧ q≠2) →
    (2^a+1)*2^21*(∏ q∈U,(q+1)) = 2^a*2237301*(∏ q∈U,q) →
    (∃ (n : ℕ) (v k : ℕ→ℕ), W=(range (n+1)).image v ∧
      (∀ i≤n,v i∈U) ∧ Set.InjOn v (range (n+1)) ∧
      ∀ i<n, 0<k i ∧ v (i+1)+1=2^(k i)*v i) →
    (∀ q∈U, q∉W → q≤B) → a≤M := by
  obtain ⟨M,bound⟩ := Forest31Ref.residual_one_path_free B
  refine ⟨M,?_⟩
  rintro a U W ha pr bal ⟨n,v,k,rfl,mem,inj,edge⟩ cover
  exact bound _ _ _ _ _ ha pr (Forest31Board.normalize.mpr bal) mem inj
    (fun q hq => cover q (mem_sdiff.mp hq).1 (mem_sdiff.mp hq).2) edge

/-- Two actual paths with B-bounded complement impose a uniform bound on
the dyadic order of the exponent, even if their odd cofactor is unbounded. -/
theorem bounded_dyadic_order (B : ℕ) :
    let path := fun (U V : Finset ℕ) =>
      ∃ (n : ℕ) (p k : ℕ→ℕ), V=(range (n+1)).image p ∧
        (∀ i≤n,p i∈U) ∧ Set.InjOn p (range (n+1)) ∧
        ∀ i<n, 0<k i ∧ p (i+1)+1=2^(k i)*p i
    ∃ S : ℕ, ∀ (a s t : ℕ) (U V W : Finset ℕ), 1<a → a=2^s*t →
      (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠3) →
      (2^a+1)*2^21*(∏ q∈U,(q+1)) = 2^a*2237301*(∏ q∈U,q) →
      path U V → path U W → (∀ p∈U, p∉V → p∉W → p≤B) → s≤S := by
  classical
  let path := fun (U V : Finset ℕ) =>
    ∃ (n : ℕ) (p k : ℕ→ℕ), V=(range (n+1)).image p ∧
      (∀ i≤n,p i∈U) ∧ Set.InjOn p (range (n+1)) ∧
      ∀ i<n, 0<k i ∧ p (i+1)+1=2^(k i)*p i
  obtain ⟨M,one⟩ := one_path_bound B
  let C := 2*(2237301*(B+1)^(B+1))
  refine ⟨max (max B 31) (max C (M+1)),?_⟩
  intro a s t U V W large shape pr bal pv pw cover
  change path U V at pv
  change path U W at pw
  cases s with
  | zero => exact Nat.zero_le _
  | succ j =>
    let s := j+1
    have ha : 0<a := by omega
    have spos : s≤a := by
      have tp : 0<t := by
        by_contra! h
        simp [Nat.eq_zero_of_le_zero h] at shape
        omega
      exact (s.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right (2^s) tp)).trans_eq shape.symm
    have even : Even a := ⟨2^j*t,by rw [shape,pow_succ]; ring⟩
    have seedResidue : (2^a+1)%3=2 := by
      obtain ⟨e,he⟩ := even
      rw [show a=2*e by omega,pow_mul]
      have eq : (2^2:ℕ) ≡ 1 [MOD 3] := by decide
      have raised := (eq.pow e).add_right 1
      simpa [Nat.ModEq] using raised
    obtain ⟨p,hp,dvd,residue⟩ := prime_two_mod_three seedResidue
    have ps := order_le_prime ha shape hp dvd
    by_cases small : p ≤ max B 31
    · exact ps.trans (small.trans (le_max_left _ _))
    have big : 31<p := lt_of_le_of_lt (le_max_right _ _) (lt_of_not_ge small)
    obtain ⟨member,unused⟩ := seed_member_unused (fun q hq => (pr q hq).1) bal hp big dvd
    have simple (q) (hq : q∈U) := And.intro (pr q hq).1 (pr q hq).2.1
    have atThree (q) (hq : q∈U) := And.intro (pr q hq).1 (pr q hq).2.2
    have oneIsSingleton (A : Finset ℕ) (pa : path U A) (hit : p∈A) : A={p} :=
      only_singleton atThree residue unused hit pa
    have analyze (A : Finset ℕ) (pa : path U A)
        (outside : ∀ q∈U, q≠p → q∉A → q≤B) : s ≤ max C (M+1) := by
      by_cases hit : p∈A
      · have cap := one a U A ha simple bal pa (fun q hq off =>
          outside q hq (fun e => off (e ▸ hit)) off)
        exact spos.trans (cap.trans (by omega))
      obtain ⟨n,v,k,img,mem,inj,edge⟩ := pa
      have erased (i) (hi : i≤n) : v i∈U.erase p := by
        apply mem_erase.mpr
        refine ⟨?_,mem i hi⟩
        intro e
        apply hit
        rw [img, ←e]
        exact mem_image_of_mem _ (mem_range.mpr (by omega))
      have cov (q) (hq : q∈U.erase p) (off : q∉A) :=
        outside q (mem_of_mem_erase hq) (mem_erase.mp hq).1 off
      obtain ⟨c,hc⟩ := dvd
      obtain ⟨D,L,hd,bound,tel⟩ := telescope_singleton v k member hp.pos hc
        (fun q hq => (pr q hq).1) bal erased inj (fun i hi => (edge i hi).2)
        (fun q hq off => cov q hq (img ▸ off))
      obtain ⟨h,ph⟩ := seed_prime_shape shape hp (by omega) ⟨c,hc⟩
      have four : ∃ u, p=4*u+1 := ⟨h*2^j, by rw [ph,pow_succ,pow_succ]; ring⟩
      rcases bounded_seed_factor ha four hp (pr _ (mem n le_rfl)).1 hc hd tel with primeSeed | ⟨r,hr,rd,rb⟩
      · obtain ⟨e,he⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
        rw [he] at primeSeed bal
        have epos : 0<e := by omega
        have cap := one e (U.erase p) A epos
          (fun q hq => simple q (mem_of_mem_erase hq)) (peel_seed member primeSeed bal)
          ⟨n,v,k,img,erased,inj,edge⟩ cov
        omega
      · have rcap : r ≤ C := rb.trans (Nat.mul_le_mul_left 2 bound)
        exact (order_le_prime ha shape hr rd).trans (rcap.trans (le_max_left _ _))
    have hit : p∈V ∨ p∈W := by
      by_contra! off
      exact small ((cover p member off.1 off.2).trans (le_max_left _ _))
    apply le_trans _ (le_max_right _ _)
    rcases hit with hv | hw
    · have eq := oneIsSingleton V pv hv
      exact analyze W pw (fun q hq ne off => cover q hq (by simpa [eq] using ne) off)
    · have eq := oneIsSingleton W pw hw
      exact analyze V pv (fun q hq ne off => cover q hq off (by simpa [eq] using ne))

end Forest31TwoPath

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
open Finset

/-- Uniformity for odd exponents. -/
def H1 : Prop :=
  let next := fun x y : ℕ × ℕ × Finset ℕ =>
    let b := x.1
    let D := x.2.1
    let S := x.2.2
    ∃ p ∈ S, ∃ k u : ℕ, p.Prime ∧ (∀ q ∈ S, p ≤ q) ∧
      p+1=2^k*u ∧ 0<k ∧ Odd u ∧ u∣D ∧ 2^b<D ∧ D<(p+1)*(D-2^b) ∧
      (p+1)*(2*D) ≤ (p+1)*(2^(b+1)+1)+4*D*(D.primeFactorsList.length+2) ∧
      y=(b+k,D/u*p,S.erase p)
  let good := fun (a : ℕ) (U : Finset ℕ) =>
    Relation.ReflTransGen next (21,2237301,U) (a,2^a+1,∅) ∧ 256<a ∧
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) ∧
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠31 ∧ p≠43 ∧
      p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
    (¬11∣2^a+1) ∧ (∃! q : ℕ, q∈U ∧ 11∣q+1) ∧
    (∀ d∈({7,8,23,31,43,47,53,61,71,79,93,101,103,109,127,128,129,139,151,163,167,179,191,193,197,199,211,223,229,251,256}:Finset ℕ), a%(2*d)≠d) ∧
    (∀ b t u : ℕ, 5≤b → Odd b → Odd t → Odd u → t%3≠1 → u%3≠1 → a≠b*t*u) ∧
    ∃ p∈U, (∀ q∈U, p≤q) ∧ p∈({23,47,53,61}:Finset ℕ)
  let path := fun (U V : Finset ℕ) =>
    ∃ (n : ℕ) (p k : ℕ→ℕ), V=(Finset.range (n+1)).image p ∧
      (∀ i≤n,p i∈U) ∧ Set.InjOn p (Finset.range (n+1)) ∧
      ∀ i<n, 0<k i ∧ p (i+1)+1=2^(k i)*p i
  let cover := fun (U V W : Finset ℕ) (B : ℕ) => ∀ p∈U, p∉V → p∉W → p≤B
  ∀ B : ℕ, ∃ K : ℕ, ∀ a U, Odd a → good a U → ∀ V W : Finset ℕ, path U V → path U W →
    cover U V W B → (∀ p∈V, p≤K) ∨ (∀ p∈W, p≤K)

/-- At each fixed dyadic order at least nine, bound the paths for odd cofactors greater than one. -/
def H2 : Prop :=
  let next := fun x y : ℕ × ℕ × Finset ℕ =>
    let b := x.1
    let D := x.2.1
    let S := x.2.2
    ∃ p ∈ S, ∃ k u : ℕ, p.Prime ∧ (∀ q ∈ S, p ≤ q) ∧
      p+1=2^k*u ∧ 0<k ∧ Odd u ∧ u∣D ∧ 2^b<D ∧ D<(p+1)*(D-2^b) ∧
      (p+1)*(2*D) ≤ (p+1)*(2^(b+1)+1)+4*D*(D.primeFactorsList.length+2) ∧
      y=(b+k,D/u*p,S.erase p)
  let good := fun (a : ℕ) (U : Finset ℕ) =>
    Relation.ReflTransGen next (21,2237301,U) (a,2^a+1,∅) ∧ 256<a ∧
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) ∧
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠31 ∧ p≠43 ∧
      p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
    (¬11∣2^a+1) ∧ (∃! q : ℕ, q∈U ∧ 11∣q+1) ∧
    (∀ d∈({7,8,23,31,43,47,53,61,71,79,93,101,103,109,127,128,129,139,151,163,167,179,191,193,197,199,211,223,229,251,256}:Finset ℕ), a%(2*d)≠d) ∧
    (∀ b t u : ℕ, 5≤b → Odd b → Odd t → Odd u → t%3≠1 → u%3≠1 → a≠b*t*u) ∧
    ∃ p∈U, (∀ q∈U, p≤q) ∧ p∈({23,47,53,61}:Finset ℕ)
  let path := fun (U V : Finset ℕ) =>
    ∃ (n : ℕ) (p k : ℕ→ℕ), V=(Finset.range (n+1)).image p ∧
      (∀ i≤n,p i∈U) ∧ Set.InjOn p (Finset.range (n+1)) ∧
      ∀ i<n, 0<k i ∧ p (i+1)+1=2^(k i)*p i
  let cover := fun (U V W : Finset ℕ) (B : ℕ) => ∀ p∈U, p∉V → p∉W → p≤B
  ∀ s : ℕ, 9 ≤ s → ∀ B : ℕ, ∃ K : ℕ, ∀ t U, Odd t → 1<t → good (2^s*t) U →
    ∀ V W : Finset ℕ, path U V → path U W → cover U V W B → (∀ p∈V, p≤K) ∨ (∀ p∈W, p≤K)

set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  classical
  let next := fun x y : ℕ × ℕ × Finset ℕ =>
    let b := x.1
    let D := x.2.1
    let S := x.2.2
    ∃ p ∈ S, ∃ k u : ℕ, p.Prime ∧ (∀ q ∈ S, p ≤ q) ∧
      p+1=2^k*u ∧ 0<k ∧ Odd u ∧ u∣D ∧ 2^b<D ∧ D<(p+1)*(D-2^b) ∧
      (p+1)*(2*D) ≤ (p+1)*(2^(b+1)+1)+4*D*(D.primeFactorsList.length+2) ∧
      y=(b+k,D/u*p,S.erase p)
  let good := fun (a : ℕ) (U : Finset ℕ) =>
    Relation.ReflTransGen next (21,2237301,U) (a,2^a+1,∅) ∧ 256<a ∧
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) ∧
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠31 ∧ p≠43 ∧
      p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
    (¬11∣2^a+1) ∧ (∃! q : ℕ, q∈U ∧ 11∣q+1) ∧
    (∀ d∈({7,8,23,31,43,47,53,61,71,79,93,101,103,109,127,128,129,139,151,163,167,179,191,193,197,199,211,223,229,251,256}:Finset ℕ), a%(2*d)≠d) ∧
    (∀ b t u : ℕ, 5≤b → Odd b → Odd t → Odd u → t%3≠1 → u%3≠1 → a≠b*t*u) ∧
    ∃ p∈U, (∀ q∈U, p≤q) ∧ p∈({23,47,53,61}:Finset ℕ)
  let path := fun (U V : Finset ℕ) =>
    ∃ (n : ℕ) (p k : ℕ→ℕ), V=(Finset.range (n+1)).image p ∧
      (∀ i≤n,p i∈U) ∧ Set.InjOn p (Finset.range (n+1)) ∧
      ∀ i<n, 0<k i ∧ p (i+1)+1=2^(k i)*p i
  let cover := fun (U V W : Finset ℕ) (B : ℕ) => ∀ p∈U, p∉V → p∉W → p≤B
  intro oddCase fixedOrder
  change ∀ B : ℕ, ∃ K : ℕ, ∀ a U, Odd a → good a U → ∀ V W : Finset ℕ, path U V → path U W →
    cover U V W B → (∀ p∈V, p≤K) ∨ (∀ p∈W, p≤K) at oddCase
  change ∀ s : ℕ, 9 ≤ s → ∀ B : ℕ, ∃ K : ℕ, ∀ t U, Odd t → 1<t → good (2^s*t) U →
    ∀ V W : Finset ℕ, path U V → path U W → cover U V W B → (∀ p∈V, p≤K) ∨ (∀ p∈W, p≤K) at fixedOrder
  intro B
  obtain ⟨S,orders⟩ := Forest31TwoPath.bounded_dyadic_order B
  obtain ⟨P,oddBound⟩ := oddCase B
  have fixed (i : ℕ) := fixedOrder (i+9) (by omega) B
  choose K bounds using fixed
  let F := (range (S+1)).sup K
  let L := max P (max F (2^(2^S)+1))
  refine ⟨L,?_⟩
  intro a U data V W pv pw coverVW
  change good a U at data
  change path U V at pv
  change path U W at pw
  change cover U V W B at coverVW
  have widen {k : ℕ} (le : k≤L)
      (h : (∀ p∈V,p≤k) ∨ (∀ p∈W,p≤k)) :
      (∀ p∈V,p≤L) ∨ (∀ p∈W,p≤L) :=
    h.imp (fun f p hp => (f p hp).trans le) (fun f p hp => (f p hp).trans le)
  by_cases oa : Odd a
  · exact widen (le_max_left _ _) (oddBound a U oa data V W pv pw coverVW)
  obtain ⟨run,large,sieve,pr,_,_,extra,_⟩ := (show good a U from data)
  have bal := Forest31LegalTree.run_to_balance run
  have prime (p) (hp : p∈U) : p.Prime ∧ p≠2 ∧ p≠3 :=
    ⟨(pr p hp).1,(pr p hp).2.1,fun e => (pr p hp).2.2.2.2.2 (by simp [e])⟩
  obtain ⟨s,t,ot,shape⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a≠0)
  have bounded := orders a s t U V W (by omega) shape prime bal pv pw coverVW
  by_cases trivialCofactor : t=1
  · have ab : a≤2^S := by
      rw [shape,trivialCofactor,mul_one]
      exact Nat.pow_le_pow_right (by decide) bounded
    have support := Forest31Board.support_le_seed (fun p hp => ⟨(prime p hp).1,(prime p hp).2.1⟩) bal
    apply Or.inl
    obtain ⟨n,v,k,rfl,mem,_,_⟩ := pv
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact ((support _ (mem i (Nat.lt_succ_iff.mp (mem_range.mp hi)))).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2) ab) 1)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have nine : 9 ≤ s := by
    have pos : 0<s := by
      by_contra! low
      have z := Nat.eq_zero_of_le_zero low
      exact oa (by simpa [shape,z] using ot)
    by_contra! small
    have dpos : 0<2^s := by positivity
    have residue : a%(2*2^s)=2^s := by
      obtain ⟨j,hj⟩ := ot
      rw [show a=2^s+(2*2^s)*j by rw [shape,hj]; ring, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega)]
    interval_cases s <;> first
      | exact sieve _ (by decide) residue
      | exact extra _ (by decide) residue
  let i := s-9
  have index : i+9=s := by dsimp [i]; omega
  have mem : i∈range (S+1) := mem_range.mpr (by dsimp [i]; omega)
  have phase := bounds i t U ot (by have := ot.pos; omega)
  rw [index, ←shape] at phase
  exact widen ((le_sup mem : K i≤F).trans ((le_max_left _ _).trans (le_max_right _ _)))
    (phase data V W pv pw coverVW)


/-- The two remaining uniformity statements also follow from the original bound. -/
theorem converse (original : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro B
    obtain ⟨K,bound⟩ := original B
    exact ⟨K,fun a U _ data => bound a U data⟩
  · intro s _ B
    obtain ⟨K,bound⟩ := original B
    exact ⟨K,fun t U _ _ data => bound (2^s*t) U data⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

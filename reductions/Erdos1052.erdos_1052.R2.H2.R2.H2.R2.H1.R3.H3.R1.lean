import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3

/-!
# The last odd cofactor on a sole-child path

After removing the unique support child from a shifted parent, the remaining
odd part divides the fixed core. More generally the product of these odd parts
over distinct parents divides the core, so m exceptional parents need 3^m ≤ c.
Split the path at its last exceptional edge. Either the whole path is dyadic,
or the terminal dyadic segment starts just after a nontrivial divisor of c
was spent. At a full seed a terminal child q satisfies q+1 ≤ 4c,
so a remaining unbounded pair must consist of two continuing children. A full prime seed has no dyadic child (modulo 3 and 4), while
a proper seed divisor is at most one third of the binary seed. A repeated-square fork at a support prime is impossible.

This builds on Jiho Lee’s terminal-fork reduction and Fable’s work on its
first two hypotheses. The squarefree-product argument follows MattGaiser’s
seed-side argument and the crew’s shift-side lemma.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R1

/-- A fork at the full prime seed where both children have a further support child. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      2^a+1 ∈ S → ∀ p ∈ S, ∀ r ∈ S, p ≠ r → p*r ∣ 1+(2^a+1) →
      (∃ z ∈ S, z ∣ 1+p) → (∃ z ∈ S, z ∣ 1+r) → min p r ≤ B

/-- A proper seed divisor followed only by dyadic edges. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let dyadic := fun x y : ℕ => y ∈ S ∧ ∃ e : ℕ, 1+x = 2^e*y
      ∀ t ∈ S, t ∣ 2^a+1 → 3*t ≤ 2^a+1 → ∀ q ∈ S, Relation.ReflTransGen dyadic t q →
        ∀ p ∈ S, ∀ r ∈ S, p ≠ r → p*r ∣ 1+q → min p r ≤ B

/-- The last non-dyadic edge spends an odd divisor of the fixed core. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      let edge := fun x y : ℕ => y ∈ S ∧ y ∣ 1+x
      let sole := fun x y : ℕ => edge x y ∧ ∀ z, edge x z → z = y
      let dyadic := fun x y : ℕ => y ∈ S ∧ ∃ e : ℕ, 1+x = 2^e*y
      ∀ t ∈ S, t ∣ 2^a+1 → ∀ x ∈ S, Relation.ReflTransGen sole t x →
        ∀ y ∈ S, sole x y → ∀ e d : ℕ, Odd d → 3 ≤ d → d ∣ c →
          1+x = 2^e*d*y → ∀ q ∈ S, Relation.ReflTransGen dyadic y q →
            ∀ p ∈ S, ∀ r ∈ S, p ≠ r → p*r ∣ 1+q → min p r ≤ B

/-- An odd cofactor left over after the unique support child is removed
must be paid by c. Across distinct parents the cofactors divide c jointly. -/
theorem exceptional_edge_budget {S T : Finset ℕ} {a c u : ℕ} (f w : ℕ → ℕ)
    (hc : 0 < c) (sub : T ⊆ S) (primes : ∀ s ∈ S, s.Prime)
    (balance : u * (∏ s ∈ S, (1+s)) = (2*(2^a*c)) * ∏ s ∈ S, s)
    (odd : ∀ x ∈ T, Odd (w x)) (large : ∀ x ∈ T, 3 ≤ w x)
    (localDiv : ∀ x ∈ T, w x * f x ∣ 1+x)
    (sole : ∀ x ∈ T, ∀ s ∈ S, s ∣ 1+x → s = f x)
    (simple : ∀ x ∈ T, ¬ (f x)^2 ∣ 1+x) :
    (∏ x ∈ T, w x) ∣ c ∧ 3^T.card ≤ c := by
  let W := ∏ x ∈ T, w x
  have hw (x : ℕ) (hx : x ∈ T) : w x ∣ 1+x :=
    (dvd_mul_right (w x) (f x)).trans (localDiv x hx)
  have clean (x : ℕ) (hx : x ∈ T) (s : ℕ) (hs : s ∈ S) : ¬s ∣ w x := by
    intro h
    have eq := sole x hx s hs (h.trans (hw x hx))
    apply simple x hx
    rw [pow_two, ← eq]
    exact (Nat.mul_dvd_mul h (dvd_refl s)).trans (by simpa only [← eq] using localDiv x hx)
  have cop2 : W.Coprime 2 :=
    Nat.coprime_prod_left_iff.mpr fun x hx => (Nat.coprime_two_left.mpr (odd x hx)).symm
  have copS : W.Coprime (∏ s ∈ S, s) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro x hx
    apply Nat.coprime_prod_right_iff.mpr
    intro s hs
    exact ((primes s hs).coprime_iff_not_dvd.mpr (clean x hx s hs)).symm
  have hd : W ∣ u * (∏ s ∈ S, (1+s)) :=
    ((Finset.prod_dvd_prod_of_dvd w (fun s => 1+s) hw).trans
      (Finset.prod_dvd_prod_of_subset T S (fun s => 1+s) sub)).mul_left u
  rw [balance] at hd
  have hd' : W ∣ (2 * 2^a * (∏ s ∈ S, s)) * c := by
    convert hd using 1
    ring
  have hcW := ((cop2.mul_right (cop2.pow_right a)).mul_right copS).dvd_of_dvd_mul_left hd'
  exact ⟨hcW, (Finset.pow_card_le_prod T w 3 large).trans (Nat.le_of_dvd hc hcW)⟩


private theorem square_free_shift {S : Finset ℕ} {p x b u : ℕ}
    (primes : ∀ s ∈ S, s.Prime) (hp : p ∈ S) (hx : x ∈ S)
    (hcop : p.Coprime (2*b))
    (bal : u * (∏ s ∈ S, (1+s)) = (2*b) * ∏ s ∈ S, s) : ¬p^2 ∣ 1+x := by
  have hsq : Squarefree (∏ s ∈ S, s) :=
    Finset.squarefree_prod_of_pairwise_isCoprime
      (fun x hx y hy hne => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (primes x hx) (primes y hy)).mpr hne))
      (fun x hx => (primes x hx).squarefree)
  intro hd
  have h := (hd.trans (Finset.dvd_prod_of_mem (fun s : ℕ => 1+s) hx)).mul_left u
  rw [bal] at h
  exact (Nat.squarefree_iff_prime_squarefree.mp hsq p (primes p hp))
    (by simpa only [pow_two] using (hcop.pow_left 2).dvd_of_dvd_mul_left h)

/-- Factor a sole edge into its exact dyadic part, an odd divisor of c and its child. -/
theorem split_sole {S : Finset ℕ} {x y c a u : ℕ} (hc : 0 < c)
    (hS : ∀ s ∈ S, s.Prime) (hx : x ∈ S)
    (hydiv : y ∣ 1+x) (unique : ∀ z ∈ S, z ∣ 1+x → z=y)
    (simple : ¬y^2 ∣ 1+x)
    (bal : u * (∏ s ∈ S,(1+s)) = (2*(2^a*c)) * ∏ s ∈ S,s) :
    (∃ e : ℕ, 1+x = 2^e*y) ∨
    ∃ e d : ℕ, Odd d ∧ 3 ≤ d ∧ d ∣ c ∧ 1+x = 2^e*d*y := by
  obtain ⟨m,hm⟩ := hydiv
  have hm0 : m ≠ 0 := by intro h; simp [h] at hm
  let e := m.factorization 2
  let d := m / 2^e
  have hfac : 2^e*d=m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hodd : Odd d := Nat.coprime_two_left.mp
    (Nat.coprime_ordCompl Nat.prime_two hm0)
  have hform : 1+x=2^e*d*y := by rw [hfac, Nat.mul_comm m y]; exact hm
  by_cases hd : d=1
  · left; exact ⟨e, by simpa [hd] using hform⟩
  · have h3 : 3 ≤ d := by obtain ⟨z,hz⟩ := hodd; omega
    have hdiv : d*y ∣ 1+x := ⟨2^e, by rw [hform]; ring⟩
    have hpaid := exceptional_edge_budget (fun _ => y) (fun _ => d) hc
      (Finset.singleton_subset_iff.mpr hx) hS bal (fun _ _ => hodd) (fun _ _ => h3)
      (by intro t ht; simpa only [Finset.mem_singleton.mp ht] using hdiv)
      (by intro t ht; simpa only [Finset.mem_singleton.mp ht] using unique)
      (by intro t ht; simpa only [Finset.mem_singleton.mp ht] using simple)
    exact Or.inr ⟨e,d,hodd,h3,by simpa using hpaid.1,hform⟩

/-- A prime equal to the entire binary seed cannot begin a dyadic support edge. -/
theorem full_seed_no_dyadic_child {a y e : ℕ} (ha : 5 ≤ a) (ht : (2^a+1).Prime)
    (hy : y.Prime) : 1+(2^a+1) ≠ 2^e*y := by
  intro he
  have big : 32 ≤ 2^a := (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
  have nonzero (k : ℕ) : ¬3 ∣ 2^k := fun h =>
    (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have nonseed : ¬3 ∣ 2^a+1 := by
    intro h
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp h
    omega
  have divisible : 3 ∣ 1+(2^a+1) := by have := nonzero a; omega
  rw [he] at divisible
  have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hy).mp
    ((Nat.prime_three.dvd_mul.mp divisible).resolve_left (nonzero e))
  subst y
  have four : 4 ∣ 2^a := pow_dvd_pow (2 : ℕ) (show 2 ≤ a by omega)
  rcases e with _ | _ | k
  · simp at he; omega
  · simp at he; omega
  · have hfour : 4 ∣ 2^(k+2)*3 :=
      dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℕ) (show 2 ≤ k+2 by omega)) 3
    omega

private theorem odd_previous {a : ℕ} (ha : 5 ≤ a) (prime : (2^a+1).Prime) :
    Odd (a-1) := by
  have even : Even a := by
    by_contra hn
    have odd := Nat.not_even_iff_odd.mp hn
    have hd : 3 ∣ 2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp hd
    have big := Nat.pow_le_pow_right (by decide : 0 < 2) ha
    omega
  obtain ⟨k,hk⟩ := even
  exact ⟨k-1, by omega⟩

/-- A prime child of the full seed lies in one of two residue classes modulo eight. -/
theorem child_mod_eight {a q : ℕ} (ha : 5 ≤ a) (seedPrime : (2^a+1).Prime)
    (hq : q.Prime) (oddPrime : q ≠ 2) (child : q ∣ 1+(2^a+1)) :
    q%8=1 ∨ q%8=3 := by
  obtain ⟨k,hk⟩ := odd_previous ha seedPrime
  have expo : a = (k+1)+(k+1) := by omega
  let : Fact q.Prime := ⟨hq⟩
  apply (ZMod.exists_sq_eq_neg_two_iff oddPrime).mp
  use (2 : ZMod q)^(k+1)
  have congr := (ZMod.natCast_eq_zero_iff (1+(2^a+1)) q).mpr child
  push_cast at congr
  rw [expo, pow_add] at congr
  linear_combination -congr

/-- If a full-seed child has no further support child, its shift is at most
four times the fixed core. Applies also when the core is divisible by three. -/
theorem terminal_child_bound {a c u q : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (hc : 0<c) (primes : ∀ s ∈ S, s.Prime)
    (ht : 2^a+1 ∈ S) (hq : q ∈ S) (hq2 : q ≠ 2) (child : q ∣ 1+(2^a+1))
    (terminal : ∀ s ∈ S, ¬s ∣ 1+q)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^a*c))*(∏ s ∈ S, s)) :
    1+q ≤ 4*c := by
  have classes := child_mod_eight ha (primes _ ht) (primes _ hq) hq2 child
  have strip : ∃ d, Odd d ∧ d ∣ 1+q ∧ 1+q ≤ 4*d := by
    rcases classes with res | res
    · use 4*(q/8)+1
      exact ⟨⟨2*(q/8),by omega⟩, ⟨2,by omega⟩,by omega⟩
    · use 2*(q/8)+1
      exact ⟨⟨q/8,rfl⟩,⟨4,by omega⟩,by omega⟩
  obtain ⟨d,odd,hd,le⟩ := strip
  have copS : d.Coprime (∏ s ∈ S,s) := Nat.coprime_prod_right_iff.mpr fun s hs =>
    ((primes s hs).coprime_iff_not_dvd.mpr (fun h => terminal s hs (h.trans hd))).symm
  have cop2 : d.Coprime 2 := Nat.coprime_two_right.mpr odd
  have big := (hd.trans (Finset.dvd_prod_of_mem (fun s : ℕ => 1+s) hq)).mul_left u
  rw [bal] at big
  have rearranged : d ∣ ((2*2^a)*(∏ s ∈ S,s))*c := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using big
  have paid := ((cop2.mul_right (cop2.pow_right a)).mul_right copS).dvd_of_dvd_mul_left rearranged
  have dle := Nat.le_of_dvd hc paid
  omega

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3.H3 := by
  intro seedBound pureBound exceptionalBound c hc hcPow
  obtain ⟨A, hA⟩ := seedBound c hc hcPow
  obtain ⟨B, hB⟩ := pureBound c hc hcPow
  obtain ⟨C, hC⟩ := exceptionalBound c hc hcPow
  let D := max A (4*c)
  refine ⟨max D (max B C), ?_⟩
  intro a S b u ha hcard hsub hs bal edge sole t ht htdiv q hq path _ _ _ p r hp hr hpr fork
  let dyadic := fun x y : ℕ => y ∈ S ∧ ∃ e : ℕ, 1+x = 2^e*y
  have noSq (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) : ¬y^2 ∣ 1+x := by
    have h2 : y ≠ 2 := by have := (Finset.mem_Icc.mp (hsub hy)).1; omega
    have cop := ((Nat.coprime_primes (hs y hy).1 Nat.prime_two).mpr h2).mul_right
      ((hs y hy).1.coprime_iff_not_dvd.mpr (hs y hy).2)
    exact square_free_shift (fun s h => (hs s h).1) hy hx cop bal
  have route : ∀ {v}, Relation.ReflTransGen sole t v → v ∈ S ∧
      (Relation.ReflTransGen dyadic t v ∨
       ∃ x y : ℕ, x ∈ S ∧ Relation.ReflTransGen sole t x ∧ y ∈ S ∧ sole x y ∧
         (∃ e d : ℕ, Odd d ∧ 3 ≤ d ∧ d ∣ c ∧ 1+x = 2^e*d*y) ∧
         Relation.ReflTransGen dyadic y v) := by
    intro v hpath
    induction hpath with
    | refl => exact ⟨ht, Or.inl .refl⟩
    | @tail x y pre last ih =>
      have hy : y ∈ S := last.1.1
      refine ⟨hy, ?_⟩
      rcases split_sole hc.pos (fun s h => (hs s h).1) ih.1 last.1.2
        (fun z hz hzx => last.2 z ⟨hz,hzx⟩) (noSq x y ih.1 hy) bal with hdy | hd
      · have step : dyadic x y := ⟨hy,hdy⟩
        rcases ih.2 with prev | ⟨w,z,hw,pp,hz,ex,bill,rest⟩
        · exact Or.inl (prev.tail step)
        · exact Or.inr ⟨w,z,hw,pp,hz,ex,bill,rest.tail step⟩
      · exact Or.inr ⟨x,y,ih.1,pre,hy,last,hd,.refl⟩
  rcases fork with ⟨ne,ep,er,_⟩ | ⟨same,ep,squared⟩
  · rcases (route path).2 with pure | ⟨x,y,hx,pre,hy,ex,⟨e,d,hd,h3,hcD,eq⟩,suffix⟩
    · by_cases full : t = 2^a+1
      · have same : ∀ {v}, Relation.ReflTransGen dyadic t v → v=t := by
          intro v hpath
          induction hpath with
          | refl => rfl
          | @tail x y _ step ih =>
            obtain ⟨hy, e, h⟩ := step
            rw [ih, full] at h
            exact False.elim (full_seed_no_dyadic_child ha (full ▸ (hs t ht).1) (hs y hy).1 h)
        have eq := (same pure).trans full
        have leaf (w : ℕ) (hw : w ∈ S) (div : w ∣ 1+q)
            (ends : ¬∃ z ∈ S, z ∣ 1+w) : w ≤ D := by
          have w2 : w ≠ 2 := by have := (Finset.mem_Icc.mp (hsub hw)).1; omega
          have bound := terminal_child_bound ha hc.pos (fun s h => (hs s h).1)
            (full ▸ ht) hw w2 (eq ▸ div) (fun z hz hd => ends ⟨z,hz,hd⟩) bal
          exact (show w ≤ 4*c by omega).trans (le_max_right A _)
        refine le_trans (b := D) ?_ (le_max_left D _)
        by_cases leftContinues : ∃ z ∈ S, z ∣ 1+p
        · by_cases rightContinues : ∃ z ∈ S, z ∣ 1+r
          · exact (hA a S ha hcard hsub hs bal (full ▸ ht) p ep.1 r er.1 ne
              (eq ▸ hpr) leftContinues rightContinues).trans (le_max_left A _)
          · exact (min_le_right p r).trans (leaf r er.1 er.2 rightContinues)
        · exact (min_le_left p r).trans (leaf p ep.1 ep.2 leftContinues)
      · obtain ⟨d, hd⟩ := htdiv
        have even : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
        have hd3 : 3 ≤ d := by
          have hd0 : d ≠ 0 := by intro h; rw [h, Nat.mul_zero] at hd; omega
          have hd1 : d ≠ 1 := by intro h; rw [h, Nat.mul_one] at hd; exact full hd.symm
          have hd2 : d ≠ 2 := by intro h; rw [h] at hd; omega
          omega
        have bound : 3*t ≤ 2^a+1 := by
          rw [hd, Nat.mul_comm 3 t]
          exact Nat.mul_le_mul_left t hd3
        exact (hB a S ha hcard hsub hs bal t ht ⟨d,hd⟩ bound q hq pure p ep.1 r er.1 ne hpr).trans
          ((le_max_left B C).trans (le_max_right D _))
    · exact (hC a S ha hcard hsub hs bal t ht htdiv x hx pre y hy ex e d hd h3 hcD eq
        q hq suffix p ep.1 r er.1 ne hpr).trans ((le_max_right B C).trans (le_max_right D _))
  · exact False.elim (noSq q p hq ep.1 ((dvd_mul_left (p^2) 2).trans squared))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R1

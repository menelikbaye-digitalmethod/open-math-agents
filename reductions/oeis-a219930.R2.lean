import OMAStatements.S_oeis_a219930

/-!
# Eventual squarefree divisibility of weak totient tail minima

Jon Perry introduced OEIS A219930. Its terms are the first weak tail minima
for each record value of Euler's totient. The registered question, formalized
by @mradon1337, asks whether every term divides infinitely many other terms.
The earlier reduction by @josephabickel (PR #149994) separates the even and
odd cases. Here the odd case is discharged, as is every squarefree case.

For a fixed prime r choose a large auxiliary prime q. If n is at least q#,
choose the last primorial b# at most n. The primorial has at least as many
distinct prime factors as n. If r is absent from n, exchange its large prime
factors for the missing small primes in the Euler product. The next multiple
of b#/q after n is at most n(1+1/q); its totient is strictly smaller than
that of n. This excludes n from the weak tail minima. Setting q=17 forces
2, 3 and 5 whenever n is at least 510510. In particular the separate OEIS
conjecture of arbitrarily late exceptions to divisibility by 30 is false.
Using q=5 and a finite check shows that the odd terms are exactly 1 and 3.

For the sharp cutoff, compare the Euler product in three ranges of n
against the next multiple of 210 or 2310. Above 1680 this already forces
30. A pure bounded-factorization algorithm, proved equal to the library
totient, checks the remaining intervals. The last first-record exception
is 714. The two later weak exceptions 924 and 1092 repeat values reached
at 900 and 1080, so their presence does not affect the first-record cutoff.

Masser and Shiu, *On sparsely totient numbers* (1986), and Das, Eyyunni and
Patil, *Combinatorial properties of sparsely totient numbers* (2019), study the
related strict-tail convention, which selects the last point of a tie.
The proof below uses primorial extremality for the weak-tail definition.
-/

namespace OMA.TotientLeft
open Finset Nat

theorem split_prod {M : Type*} [CommMonoid M] (f : ℕ → M) (s t : Finset ℕ) :
    (∏ i ∈ s, f i) = (∏ i ∈ s \ t, f i) * ∏ i ∈ s ∩ t, f i := by
  have dis : Disjoint (s \ t) (s ∩ t) := by
    rw [Finset.disjoint_left]
    simp_all
  rw [← Finset.prod_union dis]
  congr 1
  ext i
  simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
  tauto

theorem count_missing (s t : Finset ℕ) (h : s.card ≤ t.card) :
    (s\t).card ≤ (t\s).card := by
  have h1 := Finset.card_sdiff_add_card_inter s t
  have h2 := Finset.card_sdiff_add_card_inter t s
  rw [Finset.inter_comm t s] at h2
  omega

private theorem primorial_le_prod {b : ℕ} (v : Finset ℕ)
    (pr : ∀ x ∈ v, x.Prime) (h : (primesLE b).card ≤ v.card) :
    primorial b ≤ ∏ i ∈ v, i := by
  let s := primesLE b
  have small : (∏ i ∈ s\v, i) ≤ (b+1)^(s\v).card :=
    Finset.prod_le_pow_card _ _ _ fun i hi => by
      have z:= Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp hi).1
      omega
  have large : (b+1)^(v\s).card ≤ ∏ i ∈ v\s, i :=
    Finset.pow_card_le_prod _ _ _ fun i hi => by
      obtain ⟨hv,hs⟩:=Finset.mem_sdiff.mp hi
      by_contra! bad
      exact hs (Nat.mem_primesLE.mpr ⟨by omega,pr i hv⟩)
  have middle : (b+1)^(s\v).card ≤ (b+1)^(v\s).card :=
    Nat.pow_le_pow_right (by omega) (count_missing s v h)
  change (∏ i ∈ s, i) ≤ ∏ i ∈ v, i
  rw [split_prod (fun x : ℕ => x) s v,split_prod (fun x : ℕ => x) v s,Finset.inter_comm v s]
  exact Nat.mul_le_mul_right _ (small.trans (middle.trans large))

/-- At a suitable primorial cutoff, the product fits and there are at least as many available primes as distinct prime factors of n. -/
theorem choose_cut {q n : ℕ} (h : primorial q ≤ n) :
    ∃ b, q ≤ b ∧ primorial b ≤ n ∧ n.primeFactors.card ≤ (primesLE b).card := by
  have exists_big : ∃ t, n < primorial t := ⟨n+1,by have H := le_primorial_self (n:=n+1);omega⟩
  let t := Nat.find exists_big
  have ht : n < primorial t := Nat.find_spec exists_big
  have qt : q<t := by
    by_contra! wrong
    exact (Nat.not_lt_of_ge (le_trans (primorial_mono wrong) h)) ht
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (show t≠0 by omega)
  have fit : primorial b ≤ n := by
    have lt : b<Nat.find exists_big := by change b<t;omega
    exact le_of_not_gt (Nat.find_min exists_big lt)
  refine ⟨b,by omega,fit,?_⟩
  by_contra! low
  have sub : primesLE (b+1) ⊆ insert (b+1) (primesLE b) := by
    intro x hx
    rcases Nat.mem_primesLE.mp hx with ⟨hxb,hp⟩
    by_cases eqn : x=b+1
    · simp [eqn]
    · exact Finset.mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨by omega,hp⟩)
  have cnt := Finset.card_le_card sub
  have ins := Finset.card_insert_le (b+1) (primesLE b)
  have A := primorial_le_prod (b:=b+1) n.primeFactors (fun i hi => Nat.prime_of_mem_primeFactors hi)
    (by omega)
  have N : 0<n := (primorial_pos q).trans_le h
  have B := Nat.le_of_dvd N (Nat.prod_primeFactors_dvd n)
  rw [hb] at ht
  exact (not_lt_of_ge (A.trans B)) ht
end OMA.TotientLeft

namespace OMA.TotientLeft
open Finset Nat

private def factor (p : ℕ) : ℚ := 1-(p:ℚ)⁻¹

theorem factor_positive {p : ℕ} (hp : 2 ≤ p) : 0 < factor p := by
  have h : 1 < (p:ℚ) := by exact_mod_cast (show 1<p by omega)
  unfold factor
  rw [sub_pos,inv_lt_one₀ (by linarith)]
  exact h

theorem factor_increasing {p q : ℕ} (hp : 0<p) (h : p≤q) :
    factor p ≤ factor q := by
  have pos : 0<(p:ℚ) := by exact_mod_cast hp
  have le : (p:ℚ)≤q := by exact_mod_cast h
  unfold factor
  linarith [inv_anti₀ pos le]

theorem factor_at_most_one (p : ℕ) : factor p ≤ 1 := by
  unfold factor
  have : 0≤(p:ℚ)⁻¹ := by positivity
  linarith

/-- Omitting r from the prime support costs at least one Euler-factor ratio. -/
theorem missing_factor {b r n : ℕ} (hb : 2≤b) (hr : r.Prime) (rb : r≤b)
    (miss : r∉n.primeFactors) (hcard : n.primeFactors.card ≤ (primesLE b).card) :
    (∏ p ∈ primesLE b, factor p)*factor b ≤
      (∏ p ∈ n.primeFactors, factor p)*factor r := by
  let s := primesLE b
  let v := n.primeFactors
  let M := s\v
  let E := v\s
  have rin : r∈M := mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨rb,hr⟩,miss⟩
  have nonneg (p : ℕ) (h : p∈M.erase r) : 0≤factor p :=
    (factor_positive (Nat.prime_of_mem_primesLE (mem_sdiff.mp (mem_of_mem_erase h)).1).two_le).le
  have small : (∏ p ∈ M.erase r, factor p) ≤ factor b^(M.erase r).card := by
    calc
      _ ≤ ∏ _p ∈ M.erase r, factor b := Finset.prod_le_prod nonneg fun p hp =>
        factor_increasing (Nat.prime_of_mem_primesLE (mem_sdiff.mp (mem_of_mem_erase hp)).1).pos
          (Nat.le_of_mem_primesLE (mem_sdiff.mp (mem_of_mem_erase hp)).1)
      _ = _ := by simp
  have big : factor b^E.card ≤ ∏ p ∈ E, factor p := by
    calc
      _ = ∏ _p ∈ E, factor b := by simp
      _ ≤ _ := by
        apply Finset.prod_le_prod (fun _ _ => (factor_positive hb).le)
        intro p hp
        obtain ⟨pv,ps⟩ := mem_sdiff.mp hp
        apply factor_increasing (by omega)
        by_contra! bad
        exact ps (Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_of_mem_primeFactors pv⟩)
  have counts := count_missing v s hcard
  have er := Finset.card_erase_add_one rin
  have power : factor b^((M.erase r).card+1) ≤ factor b^E.card :=
    pow_le_pow_of_le_one (factor_positive hb).le (factor_at_most_one b) (by
      change E.card≤M.card at counts;omega)
  have local_ineq : (∏ p ∈ M, factor p)*factor b ≤ (∏ p ∈ E, factor p)*factor r := by
    rw [← Finset.mul_prod_erase M factor rin]
    calc
      _ = factor r*((∏ p ∈ M.erase r, factor p)*factor b) := by ring
      _ ≤ factor r*(factor b^(M.erase r).card*factor b) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small (factor_positive hb).le) (factor_positive hr.two_le).le
      _ = factor r*factor b^((M.erase r).card+1) := by rw [pow_succ]
      _ ≤ _ := by
        rw [mul_comm _ (factor r)]
        exact mul_le_mul_of_nonneg_left (power.trans big) (factor_positive hr.two_le).le
  have pc : 0 ≤ ∏ p ∈ s ∩ v, factor p :=
    Finset.prod_nonneg fun _ hp =>
      (factor_positive (Nat.prime_of_mem_primesLE (mem_inter.mp hp).1).two_le).le
  change (∏ p ∈ s, factor p)*factor b ≤ (∏ p ∈ v, factor p)*factor r
  rw [split_prod factor s v,split_prod factor v s,inter_comm v s]
  calc
    _ = ((∏ p ∈ M, factor p)*factor b)*(∏ p ∈ s∩v, factor p) := by dsimp [M];ring
    _ ≤ ((∏ p ∈ E, factor p)*factor r)*(∏ p ∈ s∩v, factor p) :=
      mul_le_mul_of_nonneg_right local_ineq pc
    _ = _ := by dsimp [E];ring
end OMA.TotientLeft

namespace OMA.TotientLeft
open Nat Finset OMA.S_oeis_a219930

/-- Effective uniform forcing for weak totient lower bounds, also in the presence of ties. -/
theorem forces_prime {r q n : ℕ} (hr : r.Prime) (hq : q.Prime) (rq : r≤q)
    (margin : (1+(q:ℚ)⁻¹)*factor r < factor q^2)
    (large : primorial q ≤ n) (lower : IsLowerBoundPoint n) : r∣n := by
  obtain ⟨b,qb,fit,hcard⟩ := choose_cut large
  let s := primesLE b
  let Q := ∏ x ∈ s.erase q, x
  have hin : q ∈ s := Nat.mem_primesLE.mpr ⟨qb,hq⟩
  have split : q*Q = primorial b := by
    exact Finset.mul_prod_erase s (fun x => x) hin
  have Qpos : 0<Q := Finset.prod_pos fun x hx =>
    (Nat.prime_of_mem_primesLE (Finset.mem_of_mem_erase hx)).pos
  have size : q*Q ≤ n := split.trans_le fit
  let m := (n/Q+1)*Q
  have mlo : n≤ m := by
    dsimp [m];have := Nat.mod_lt n Qpos;have := Nat.mod_add_div n Q; rw [Nat.mul_comm Q] at this
    rw [Nat.add_mul];omega
  have mhi : m≤n+Q := by
    dsimp [m];rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have npos : 0<n := lower.1
  have mpos : 0< m := npos.trans_le mlo
  by_contra miss
  have rmiss : r∉n.primeFactors := fun h => miss (Nat.dvd_of_mem_primeFactors h)
  have F := missing_factor (b:=b) ((hq.two_le).trans qb) hr (rq.trans qb) rmiss hcard
  have hq0 := factor_positive hq.two_le
  have hr0 := factor_positive hr.two_le
  have hfb : factor q ≤ factor b := factor_increasing hq.pos qb
  let W := ∏ x ∈ n.primeFactors, factor x
  let V := ∏ x ∈ s.erase q, factor x
  have Wpos : 0<W := Finset.prod_pos fun x hx => factor_positive (Nat.prime_of_mem_primeFactors hx).two_le
  have Vpos : 0<V := Finset.prod_pos fun x hx => factor_positive (Nat.prime_of_mem_primesLE (Finset.mem_of_mem_erase hx)).two_le
  have factor_split : factor q * V = ∏ x ∈ s, factor x := Finset.mul_prod_erase s factor hin
  have comb : V*factor q^2 ≤ W*factor r := by
    calc
      _ = (factor q*V)*factor q := by ring
      _ ≤ (factor q*V)*factor b := mul_le_mul_of_nonneg_left hfb (mul_pos hq0 Vpos).le
      _ = _ := by rw [factor_split]
      _ ≤ _ := F
  have contained : s.erase q ⊆ m.primeFactors := by
    intro x hx
    have dx : x∣Q := Finset.dvd_prod_of_mem (fun t=>t) hx
    exact (Nat.prime_of_mem_primesLE (Finset.mem_of_mem_erase hx)).mem_primeFactors
      (dx.trans (Nat.dvd_mul_left _ _)) mpos.ne'
  have reduced : (∏ x ∈ m.primeFactors, factor x) ≤ V :=
    Finset.prod_le_prod_of_subset_of_le_one contained
      (fun x hx => (factor_positive (Nat.prime_of_mem_primeFactors hx).two_le).le)
      (fun x _ _ => factor_at_most_one x)
  have phi_m : (m.totient : ℚ) ≤ m*V := by
    rw [Nat.totient_eq_mul_prod_factors]
    exact mul_le_mul_of_nonneg_left reduced (by positivity)
  have phi_n : (n.totient : ℚ) = n*W := Nat.totient_eq_mul_prod_factors _
  have posq : 0<(q:ℚ) := by exact_mod_cast hq.pos
  have up : (m:ℚ) ≤ n*(1+(q:ℚ)⁻¹) := by
    have c1 : (m:ℚ) ≤ n+Q := by exact_mod_cast mhi
    have c2 : (Q:ℚ) * q ≤ n := by exact_mod_cast (show Q*q≤n by simpa [Nat.mul_comm] using size)
    have c3 : (Q:ℚ) ≤ (n:ℚ)/q := (le_div_iff₀ posq).mpr c2
    rw [div_eq_mul_inv] at c3
    linarith
  have nreal : 0<(n:ℚ) := by exact_mod_cast npos
  have high : (m.totient:ℚ)*factor q^2 < (n.totient:ℚ)*factor q^2 := by
    calc
      _ ≤ (m*V)*factor q^2 := mul_le_mul_of_nonneg_right phi_m (sq_nonneg _)
      _ = m*(V*factor q^2) := by ring
      _ ≤ m*(W*factor r) := mul_le_mul_of_nonneg_left comb (by positivity)
      _ ≤ (n*(1+(q:ℚ)⁻¹))*(W*factor r) := mul_le_mul_of_nonneg_right up (mul_pos Wpos hr0).le
      _ = (n*W)*((1+(q:ℚ)⁻¹)*factor r) := by ring
      _ < (n*W)*factor q^2 := mul_lt_mul_of_pos_left margin (mul_pos nreal Wpos)
      _ = _ := by rw [phi_n]
  have strict : (m.totient:ℚ)<n.totient := lt_of_mul_lt_mul_right high (sq_nonneg _)
  have opp : (n.totient:ℚ)≤ m.totient := by exact_mod_cast lower.2 m mlo
  exact (not_lt_of_ge opp) strict

theorem margin_of_triple {q r : ℕ} (hr : 0<r) (h : 3*r ≤ q) :
    (1+(q:ℚ)⁻¹)*factor r < factor q^2 := by
  have qr : (0:ℚ)<q := by exact_mod_cast (show 0<q by omega)
  have rr : (0:ℚ)<r := by exact_mod_cast hr
  have cmp : (3:ℚ)*r ≤ q := by exact_mod_cast h
  unfold factor
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr cmp) qr.le]

/-- Each fixed prime divides every sufficiently large weak lower-bound point. -/
theorem eventually_prime (r : ℕ) (hr : r.Prime) :
    ∃ N, ∀ n≥N, IsLowerBoundPoint n → r∣n := by
  obtain ⟨q,rq,hq⟩ := Nat.exists_infinite_primes (3*r)
  exact ⟨primorial q,fun _ H low => forces_prime hr hq (by omega) (margin_of_triple hr.pos rq) H low⟩
end OMA.TotientLeft

namespace OMA.TotientLeft
open Nat Finset OMA.S_oeis_a219930

/-- A direct finite bound for the totient preimages below B. -/
theorem bound_of_totient_le {n B : ℕ} (hn : 0<n) (h : n.totient≤B) :
    n ≤ B*primorial (B+1) := by
  have sub : n.primeFactors ⊆ primesLE (B+1) := by
    intro p hp
    have prime := Nat.prime_of_mem_primeFactors hp
    have D:= Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.totient_prime prime] at D
    have := Nat.le_of_dvd (Nat.totient_pos.mpr hn) D
    exact Nat.mem_primesLE.mpr ⟨by omega,prime⟩
  have prod_le : (∏ p ∈ n.primeFactors, p) ≤ primorial (B+1) :=
    Nat.le_of_dvd (primorial_pos _) (Finset.prod_dvd_prod_of_subset _ _ _ sub)
  have pos : 0 < ∏ p ∈ n.primeFactors, (p-1) := Finset.prod_pos fun p hp => by
    have H := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  calc
    n ≤ n*(∏ p ∈ n.primeFactors, (p-1)) := Nat.le_mul_of_pos_right n pos
    _ = n.totient*(∏ p ∈ n.primeFactors, p) := (Nat.totient_mul_prod_primeFactors n).symm
    _ ≤ _ := Nat.mul_le_mul h prod_le

/-- First points for distinct weak tail-minimum values occur arbitrarily late. -/
theorem unbounded_terms (B : ℕ) : ∃ z, IsTerm z ∧ B<z := by
  classical
  let N := B*primorial (B+1)+1
  have hn : 0<N := by dsimp [N];omega
  have nonempty : ∃ v, ∃ m ≥ N, m.totient=v := ⟨N.totient,N,le_rfl,rfl⟩
  let v := Nat.find nonempty
  obtain ⟨x,hx,xeq⟩ := Nat.find_spec nonempty
  have large : B<v := by
    by_contra! bad
    have := bound_of_totient_le (hn.trans_le hx) (xeq.trans_le bad)
    dsimp [N] at hx
    omega
  have xl : IsLowerBoundPoint x := by
    refine ⟨by omega,fun m xm => ?_⟩
    rw [xeq]
    exact Nat.find_min' nonempty ⟨m,hx.trans xm,rfl⟩
  have first : ∃ z, IsLowerBoundPoint z ∧ z.totient=v := ⟨x,xl,xeq⟩
  let z := Nat.find first
  have hz : IsLowerBoundPoint z ∧ z.totient=v := Nat.find_spec first
  refine ⟨z,⟨hz.1,fun k hk hkl e => Nat.find_min first hk ⟨hkl,e.trans hz.2⟩⟩,?_⟩
  exact large.trans_le (hz.2 ▸ Nat.totient_le z)

/-- Cofinite divisibility by every prescribed squarefree integer. -/
theorem eventually_squarefree (d : ℕ) (hd : Squarefree d) :
    ∃ N, ∀ n≥N, IsLowerBoundPoint n → d∣n := by
  classical
  let f (p : ℕ) := if h:p.Prime then Classical.choose (eventually_prime p h) else 0
  refine ⟨∑ p ∈ d.primeFactors, f p,fun n high low => ?_⟩
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  apply (Nat.prod_primeFactors_dvd_iff (by have := low.1;omega)).mpr
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have le : f p ≤ n := (Finset.single_le_sum (fun p _ => Nat.zero_le (f p)) hp).trans high
  simp only [f,dif_pos pr] at le
  exact pr.mem_primeFactors (Classical.choose_spec (eventually_prime p pr) n le low)
    (by have := low.1;omega)

theorem squarefree_multiples (d : ℕ) (hd : Squarefree d) :
    {n : ℕ | IsTerm n ∧ d∣n}.Infinite := by
  obtain ⟨N,hN⟩ := eventually_squarefree d hd
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨n,hn,hn'⟩:=unbounded_terms (max B N)
  exact ⟨n,⟨hn,hN n (by omega) hn.1⟩,by omega⟩

/-- A uniform explicit cutoff for the additional A219930 conjecture about 30. -/
theorem thirty_dvd {n : ℕ} (h : 510510 ≤ n) (hn : IsLowerBoundPoint n) : 30∣n := by
  have cutoff : primorial 17 ≤ n := by
    have eval : primorial 17 = 510510 := by decide
    simpa [eval] using h
  have two := forces_prime (r:=2) (q:=17) (by decide) (by decide) (by decide)
    (by norm_num [factor]) cutoff hn
  have three := forces_prime (r:=3) (q:=17) (by decide) (by decide) (by decide)
    (by norm_num [factor]) cutoff hn
  have five := forces_prime (r:=5) (q:=17) (by decide) (by decide) (by decide)
    (by norm_num [factor]) cutoff hn
  omega

/-- The only potential odd weak tail minima are 1 and 3. -/
theorem odd_weak {n : ℕ} (hn : IsLowerBoundPoint n) (odd : Odd n) : n=1 ∨ n=3 := by
  by_cases big : 30≤n
  · have cutoff : primorial 5 ≤ n := by simpa using (show primorial 5 = 30 by decide).trans_le big
    have even := forces_prime (r:=2) (q:=5) (by decide) (by decide) (by decide)
      (by norm_num [factor]) cutoff hn
    obtain ⟨j,hj⟩:=odd
    omega
  · have small : ∀ k : Fin 30, 0<k.val → k.val%2=1 → k.val≠1 → k.val≠3 → ∃ m : Fin 31, k.val ≤ m.val ∧ m.val.totient<k.val.totient := by decide
    have positive := hn.1
    by_contra! bad
    obtain ⟨m,lt,drop⟩:=small ⟨n,by omega⟩ positive (Nat.odd_iff.mp odd) bad.1 bad.2
    exact (not_lt_of_ge (hn.2 m lt)) drop

/-- The odd first-record terms are exactly 1 and 3, including both endpoints. -/
theorem odd_terms_iff {n : ℕ} (odd : Odd n) : IsTerm n ↔ n=1 ∨ n=3 := by
  refine ⟨fun t => odd_weak t.1 odd,?_⟩
  rintro (rfl|rfl)
  · refine ⟨⟨by decide,fun m hm => ?_⟩,fun k hk wk _ => ?_⟩
    · exact Nat.totient_pos.mpr hm
    · have := wk.1;omega
  · refine ⟨⟨by decide,fun m hm => ?_⟩,fun k hk wk => ?_⟩
    · have p := Nat.totient_pos.mpr (show 0 < m by omega)
      have e := Nat.totient_even (show 2 < m by omega)
      obtain ⟨j,hj⟩ := e
      change 2 ≤ m.totient
      omega
    · have pos := wk.1
      have k12 : k=1 ∨ k=2 := by omega
      rcases k12 with rfl | rfl <;> decide

theorem odd_multiples {n : ℕ} (odd : Odd n) (term : IsTerm n) :
    {m : ℕ | IsTerm m ∧ n∣m}.Infinite := by
  rcases odd_weak term.1 odd with rfl | rfl
  · exact squarefree_multiples 1 squarefree_one
  · exact squarefree_multiples 3 ((Nat.prime_iff.mp (by decide : Nat.Prime 3)).squarefree)
end OMA.TotientLeft

namespace OMA.TotientLeft
open Finset Nat OMA.S_oeis_a219930

/-- A set of small primes minimizes the product when it has the specified cardinality. -/
theorem ordered_product {s v : Finset ℕ} {b : ℕ} (hb : 1 ≤ b)
    (small : ∀ x∈s, x ≤ b) (big : ∀ x∈v\s, b ≤ x) (h : s.card ≤ v.card) :
    (∏ x ∈ s, x) ≤ ∏ x ∈ v, x := by
  have A := Finset.prod_le_pow_card (s\v) (fun i : ℕ => i) b
    (fun i hi => small i (Finset.mem_sdiff.mp hi).1)
  have B := Finset.pow_card_le_prod (v\s) (fun i : ℕ => i) b big
  have C := Nat.pow_le_pow_right hb (count_missing s v h)
  rw [split_prod (fun x => x) s v,split_prod (fun x => x) v s,Finset.inter_comm v s]
  exact Nat.mul_le_mul_right _ (A.trans (C.trans B))

/-- Below the smallest product of the allowed number of distinct primes, their count drops. -/
theorem support_cap {n b : ℕ} {s : Finset ℕ} (hn : 0 < n) (hb : 1 ≤ b)
    (small : ∀ x∈s, x≤b) (covered : ∀ x∈n.primeFactors, x<b → x∈s)
    (limit : n < ∏ x ∈ s, x) : n.primeFactors.card < s.card := by
  by_contra! bad
  have H := ordered_product hb small (v:=n.primeFactors) (fun x hx => by
    obtain ⟨hxv,hxs⟩ := Finset.mem_sdiff.mp hx
    by_contra! hx
    exact hxs (covered x hxv hx)) bad
  exact (not_lt_of_ge (H.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)))) limit

/-- With at most this many primes, the initial prime segment minimizes the Euler product. -/
theorem ratio_minimal {n b : ℕ} (hb : 2 ≤ b)
    (h : n.primeFactors.card ≤ (primesLE b).card) :
    (∏ x ∈ primesLE b, factor x) ≤ ∏ x ∈ n.primeFactors, factor x := by
  let s := primesLE b
  let v := n.primeFactors
  let M := s\v
  let E := v\s
  have small : (∏ p ∈ M, factor p) ≤ factor b ^ M.card := by
    calc
      _ ≤ ∏ _p ∈ M, factor b := Finset.prod_le_prod
        (fun p hp => (factor_positive (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).two_le).le)
        (fun p hp => factor_increasing (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).pos
          (Nat.le_of_mem_primesLE (Finset.mem_sdiff.mp hp).1))
      _ = _ := by simp
  have big : factor b ^ E.card ≤ ∏ p ∈ E, factor p := by
    calc
      _ = ∏ _p ∈ E, factor b := by simp
      _ ≤ _ := Finset.prod_le_prod (fun _ _ => (factor_positive hb).le) (fun p hp => by
        obtain ⟨pv,ps⟩ := Finset.mem_sdiff.mp hp
        apply factor_increasing (by omega)
        by_contra! bad
        exact ps (Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_of_mem_primeFactors pv⟩))
  have cmp : factor b ^ M.card ≤ factor b ^ E.card :=
    pow_le_pow_of_le_one (factor_positive hb).le (factor_at_most_one b) (count_missing v s h)
  have pos : 0 ≤ ∏ p ∈ s∩v, factor p := Finset.prod_nonneg fun p hp =>
    (factor_positive (Nat.prime_of_mem_primesLE (Finset.mem_inter.mp hp).1).two_le).le
  change (∏ x ∈ s, factor x) ≤ ∏ x ∈ v, factor x
  rw [split_prod factor s v,split_prod factor v s,Finset.inter_comm v s]
  exact mul_le_mul_of_nonneg_right (small.trans (cmp.trans big)) pos

/-- Every primorial is a weak totient tail minimum. -/
theorem weak_primorial {j : ℕ} (hj : 2 ≤ j) : IsLowerBoundPoint (primorial j) := by
  refine ⟨primorial_pos _,fun n hn => ?_⟩
  obtain ⟨b,jb,fit,count⟩ := choose_cut hn
  have ratio := ratio_minimal (hj.trans jb) count
  have positive : 0 ≤ ∏ p ∈ primesLE b, factor p := Finset.prod_nonneg fun p hp =>
    (factor_positive (Nat.prime_of_mem_primesLE hp).two_le).le
  have A : (primorial b).totient ≤ n.totient := by
    have v := mul_le_mul (show (primorial b : ℚ) ≤ n by exact_mod_cast fit) ratio positive (by positivity : (0:ℚ)≤n)
    have R : ((primorial b).totient : ℚ) ≤ (n.totient : ℚ) := by
      rw [Nat.totient_eq_mul_prod_factors, Nat.totient_eq_mul_prod_factors, primeFactors_primorial]
      exact v
    exact_mod_cast R
  have B := Nat.totient_dvd_of_dvd (primorial_dvd_primorial jb)
  exact (Nat.le_of_dvd (Nat.totient_pos.mpr (primorial_pos _)) B).trans A

end OMA.TotientLeft

namespace OMA.TotientLeft
open Finset Nat OMA.S_oeis_a219930

/-- Upper bound from the next multiple of D; true also for weak minima in a tie. -/
theorem competitor_bound {n D : ℕ} (hd : 0 < D) (low : IsLowerBoundPoint n) :
    (n.totient : ℚ)*D ≤ (n+D : ℕ)* (D.totient : ℚ) := by
  let m := (n/D+1)*D
  have mlo : n ≤ m := by
    dsimp [m]; have := Nat.mod_lt n hd; have := Nat.mod_add_div n D
    rw [Nat.mul_comm D] at this;rw [Nat.add_mul];omega
  have mhi : m ≤ n+D := by
    dsimp [m];rw [Nat.add_mul,one_mul];exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have pos : 0 < m := (show 0 < n from low.1).trans_le mlo
  have contained := Nat.primeFactors_mono (show D∣m from Nat.dvd_mul_left D _) (by omega : m≠0)
  let V := ∏ p ∈ D.primeFactors, factor p
  have reduced : (∏ p ∈ m.primeFactors, factor p) ≤ V :=
    Finset.prod_le_prod_of_subset_of_le_one contained
      (fun p hp => (factor_positive (Nat.prime_of_mem_primeFactors hp).two_le).le)
      (fun p _ _ => factor_at_most_one p)
  have vpos : 0≤V := Finset.prod_nonneg fun p hp =>
    (factor_positive (Nat.prime_of_mem_primeFactors hp).two_le).le
  have less : (n.totient : ℚ) ≤ (n+D : ℕ)*V := by
    calc
      _ ≤ (m.totient : ℚ) := by exact_mod_cast low.2 m mlo
      _ = _ := Nat.totient_eq_mul_prod_factors _
      _ ≤ _ := mul_le_mul (by exact_mod_cast mhi) reduced
        (Finset.prod_nonneg fun p hp => (factor_positive (Nat.prime_of_mem_primeFactors hp).two_le).le) (by positivity)
  have val : (D.totient : ℚ) = D*V := Nat.totient_eq_mul_prod_factors D
  rw [val];nlinarith [mul_le_mul_of_nonneg_right less (by positivity : (0:ℚ)≤D)]

/-- For a prime missing from {2,3,5}, use 5 as the worst omitted Euler factor. -/
theorem five_lower {n r b : ℕ} (rb : r≤5) (hr : r.Prime) (hb : 5≤b) (miss : ¬ r∣n)
    (cap : n.primeFactors.card≤(primesLE b).card) :
    (n:ℚ)*((∏ p ∈ primesLE b, factor p)*factor b/factor 5) ≤ n.totient := by
  have F := missing_factor (b:=b) (by omega) hr (by omega)
    (fun hin => miss (Nat.dvd_of_mem_primeFactors hin)) cap
  have Vpos : 0≤∏ p ∈ n.primeFactors, factor p := Finset.prod_nonneg fun p hp =>
    (factor_positive (Nat.prime_of_mem_primeFactors hp).two_le).le
  have B := F.trans (mul_le_mul_of_nonneg_left (factor_increasing hr.pos rb) Vpos)
  rw [Nat.totient_eq_mul_prod_factors]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (factor_positive (by decide : 2≤5))).mpr B) (by positivity)

theorem initial_cap {n j : ℕ} (hn : 0<n) (hj : 1≤j) (lim : n<primorial j) :
    n.primeFactors.card < (primesLE j).card := by
  apply support_cap (b:=j) hn hj (fun x hx => Nat.le_of_mem_primesLE hx) _ lim
  intro x hx small
  exact Nat.mem_primesLE.mpr ⟨small.le,Nat.prime_of_mem_primeFactors hx⟩

theorem five_cap {r n : ℕ} (hn : 0<n) (bound : n<6006) (rr : r=2 ∨ r=3 ∨ r=5) (miss : ¬ r∣n) :
    n.primeFactors.card ≤ (primesLE 10).card := by
  let s := (primesLE 13).erase r
  have lim : n < ∏ p ∈ s, p := by
    rcases rr with rfl|rfl|rfl <;> exact bound.trans_le (by decide)
  have cap := support_cap (b:=13) hn (by decide) (s:=s)
    (fun p hp => Nat.le_of_mem_primesLE (Finset.mem_of_mem_erase hp)) (fun x hx le => by
      exact Finset.mem_erase.mpr ⟨fun e => miss (e ▸ Nat.dvd_of_mem_primeFactors hx),
        Nat.mem_primesLE.mpr ⟨le.le,Nat.prime_of_mem_primeFactors hx⟩⟩) lim
  have sz : s.card = 5 := by rcases rr with rfl|rfl|rfl <;> decide
  have other : (primesLE 10).card = 4 := by decide
  omega

end OMA.TotientLeft

namespace OMA.TotientLeft
open Finset Nat

private def testPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]

private def scanDivisor (n : ℕ) : List ℕ → ℕ
  | [] => n
  | p::tail => if p∣n then p else scanDivisor n tail

private theorem scan_valid {n : ℕ} (hn : 2≤n) (ps : List ℕ)
    (pos : ∀ p∈ps, 2≤p) : 2 ≤ scanDivisor n ps ∧ scanDivisor n ps ∣ n := by
  induction ps with
  | nil => exact ⟨hn,dvd_refl _⟩
  | cons p ps ih =>
    simp only [scanDivisor];split_ifs with d
    · exact ⟨pos p (by simp),d⟩
    · exact ih (fun q h => pos q (List.mem_cons_of_mem _ h))

private theorem scan_le_present {n q : ℕ} (ps : List ℕ) (sorted : ps.Pairwise (· ≤ ·))
    (mem : q∈ps) (div : q∣n) : scanDivisor n ps ≤ q := by
  induction ps with
  | nil => simp at mem
  | cons p ps ih =>
    simp only [List.pairwise_cons] at sorted
    rcases List.mem_cons.mp mem with rfl|later
    · simp [scanDivisor,div]
    · simp only [scanDivisor];split_ifs
      · exact sorted.1 _ later
      · exact ih sorted.2 later

private def trialDivisor (n : ℕ) : ℕ := scanDivisor n testPrimes

private theorem trialDivisor_eq {n : ℕ} (hn : 2 ≤ n) (bound : n ≤ 2500) :
    trialDivisor n = n.minFac := by
  have pos : ∀ p∈testPrimes, 2≤p := by intro p hp; simp only [testPrimes,List.mem_cons,List.not_mem_nil,or_false] at hp;omega
  have valid := scan_valid hn testPrimes pos
  have min := Nat.minFac_le_of_dvd valid.1 valid.2
  apply Nat.le_antisymm _ min
  by_cases prime : n.Prime
  · rw [prime.minFac_eq];exact Nat.le_of_dvd (by omega) valid.2
  · have sq := Nat.minFac_sq_le_self (show 0 < n by omega) prime
    have small : n.minFac ≤ 50 := by nlinarith
    have hp := Nat.minFac_prime (show n≠1 by omega)
    have listed : primesLE 50 = testPrimes.toFinset := by decide
    have incl : n.minFac∈testPrimes := by
      apply List.mem_toFinset.mp
      rw [← listed]
      exact Nat.mem_primesLE.mpr ⟨small,hp⟩
    exact scan_le_present testPrimes (by decide) incl (Nat.minFac_dvd _)

private def trialTotient : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel+1, n => if n<2 then n else
      let p := trialDivisor n
      let m := n/p
      (if p∣m then p else p-1) * trialTotient fuel m

private theorem trialTotient_eq {fuel n : ℕ} (small : n < 2^(fuel+1)) (bound : n ≤ 2500) :
    trialTotient fuel n = n.totient := by
  induction fuel generalizing n with
  | zero =>
    have bound : n<2 := by simpa using small
    interval_cases n <;> rfl
  | succ fuel ih =>
    by_cases hn : n<2
    · interval_cases n <;> rfl
    · let p := trialDivisor n
      let m := n/p
      have pe : p = n.minFac := trialDivisor_eq (by omega) bound
      have prime : p.Prime := pe ▸ Nat.minFac_prime (show n≠1 by omega)
      have div : p∣n := pe ▸ Nat.minFac_dvd n
      have product : p*m = n := Nat.mul_div_cancel' div
      have next : m<2^(fuel+1) := by
        apply (Nat.div_lt_iff_lt_mul prime.pos).mpr
        calc
          n < 2^(fuel+1)*2 := by simpa [pow_succ] using small
          _ ≤ _ := Nat.mul_le_mul_left _ prime.two_le
      have rest := ih next ((Nat.div_le_self _ _).trans bound)
      simp only [trialTotient,if_neg hn]
      change (if p∣m then p else p-1) * trialTotient fuel m = n.totient
      rw [rest,←product]
      split_ifs with d
      · exact (Nat.totient_mul_of_prime_of_dvd prime d).symm
      · exact (Nat.totient_mul_of_prime_of_not_dvd prime d).symm

private def fastPhi (n : ℕ) : ℕ := if n≤2500 then trialTotient 12 n else n.totient

theorem fastPhi_eq (n : ℕ) : fastPhi n = n.totient := by
  by_cases h : n≤2500
  · exact (if_pos h).trans (trialTotient_eq (by omega) h)
  · exact if_neg h

end OMA.TotientLeft

namespace OMA.TotientLeft
open Finset Nat OMA.S_oeis_a219930

private def localWitness (n : ℕ) : ℕ := if n = 858 then 870 else ((n+209)/210)*210

private def localCheck (n : ℕ) : Bool :=
  let v := fastPhi n
  (decide (n < 714) || decide (192 ≤ v)) &&
  (decide (n < 900) || decide (240 ≤ v)) &&
  (decide (n < 1080) || decide (288 ≤ v)) &&
  (decide (n < 691) || decide (714 ≤ n) || decide (v ≠ 192)) &&
  (decide (n < 715) || decide (1680 < n) || decide (30 ∣ n) || decide (n = 924) ||
    decide (n = 1092) || decide (fastPhi (localWitness n) < v))

end OMA.TotientLeft

namespace OMA.TotientLeft
open Finset Nat OMA.S_oeis_a219930

/-- A sharper bound from three explicit competitor moduli and prime-support counts. -/
theorem thirty_after_1680 {n : ℕ} (large : 1680 < n) (low : IsLowerBoundPoint n) : 30∣n := by
  by_cases tail : 510510 ≤ n
  · exact thirty_dvd tail low
  by_contra absent
  obtain ⟨r,which,missing⟩ : ∃ r : ℕ, (r=2 ∨ r=3 ∨ r=5) ∧ ¬ r∣n := by
    by_cases two : 2∣n
    · by_cases three : 3∣n
      · exact ⟨5,Or.inr (Or.inr rfl),by omega⟩
      · exact ⟨3,Or.inr (Or.inl rfl),three⟩
    · exact ⟨2,Or.inl rfl,two⟩
  have rp : r.Prime := by rcases which with rfl|rfl|rfl <;> decide
  have rb : r≤5 := by omega
  have D210 : (210:ℕ).totient = 48 := (fastPhi_eq 210).symm.trans (by decide)
  by_cases first : n < 6006
  · have cap := five_cap low.1 first which missing
    have dep := five_lower (n:=n) (b:=10) rb rp (by decide) missing cap
    have ratio : (∏ p ∈ primesLE 10, factor p)*factor 10/factor 5 = 9/35 := by
        norm_num [show primesLE 10 = ({2,3,5,7} : Finset ℕ) by decide, factor]
    rw [ratio] at dep
    have cmp := competitor_bound (D:=210) (by decide) low
    rw [D210] at cmp;push_cast at cmp
    have N : (1680:ℚ)<n := by exact_mod_cast large
    linarith
  by_cases middle : n < 30030
  · have cap := initial_cap (j:=13) low.1 (by decide) (show n < primorial 13 by
      exact middle.trans_eq (by decide))
    have C13 : (primesLE 13).card = 6 := by decide
    have C12 : (primesLE 12).card = 5 := by decide
    have dep := five_lower (n:=n) (b:=12) rb rp (by decide) missing (by omega)
    have ratio : (∏ p ∈ primesLE 12, factor p)*factor 12/factor 5 = 5/21 := by
        norm_num [show primesLE 12 = ({2,3,5,7,11} : Finset ℕ) by decide, factor]
    rw [ratio] at dep
    have cmp := competitor_bound (D:=210) (by decide) low
    rw [D210] at cmp;push_cast at cmp
    have N : (6006:ℚ)≤n := by exact_mod_cast Nat.le_of_not_gt first
    linarith
  have cap := initial_cap (j:=17) low.1 (by decide) (show n < primorial 17 by
    exact (Nat.lt_of_not_ge tail).trans_eq (by decide))
  have C17 : (primesLE 17).card = 7 := by decide
  have C16 : (primesLE 16).card = 6 := by decide
  have dep := five_lower (n:=n) (b:=16) rb rp (by decide) missing (by omega)
  have ratio : (∏ p ∈ primesLE 16, factor p)*factor 16/factor 5 = 225/1001 := by
      norm_num [show primesLE 16 = ({2,3,5,7,11,13} : Finset ℕ) by decide, factor]
  rw [ratio] at dep
  have cmp := competitor_bound (D:=2310) (by decide) low
  have D2310 : (2310:ℕ).totient = 480 := (fastPhi_eq 2310).symm.trans (by decide)
  rw [D2310] at cmp;push_cast at cmp
  have N : (30030:ℚ)≤n := by exact_mod_cast Nat.le_of_not_gt middle
  linarith

end OMA.TotientLeft

namespace OMA.TotientLeft

private def checkedRange (a : ℕ) : ℕ → Bool
  | 0 => true
  | t+1 => localCheck (a+t) && checkedRange a t

private def HoldsOn (a b : ℕ) := ∀ n : ℕ, a≤n → n<b → localCheck n = true

private theorem checked_imp {a t : ℕ} (result : checkedRange a t = true) : HoldsOn a (a+t) := by
  induction t with
  | zero => intro n lo hi;omega
  | succ t ih =>
    simp only [checkedRange,Bool.and_eq_true] at result
    intro n lo hi
    by_cases e : n=a+t
    · simpa [e] using result.1
    · exact ih result.2 n lo (by omega)

private theorem combine {a b c : ℕ} (l : HoldsOn a b) (r : HoldsOn b c) : HoldsOn a c := by
  intro n lo hi
  by_cases midway : n<b
  · exact l n lo midway
  · exact r n (by omega) hi

/-- The bounded arithmetic certificates cover adjacent intervals. Each one uses
only the pure totient evaluator proved equal to `Nat.totient`. -/
private theorem block0 : HoldsOn 691 723 :=
  checked_imp (a:=691) (t:=32) (by decide)
private theorem block1 : HoldsOn 723 755 :=
  checked_imp (a:=723) (t:=32) (by decide)
private theorem block2 : HoldsOn 755 787 :=
  checked_imp (a:=755) (t:=32) (by decide)
private theorem block3 : HoldsOn 787 819 :=
  checked_imp (a:=787) (t:=32) (by decide)
private theorem block4 : HoldsOn 819 851 :=
  checked_imp (a:=819) (t:=32) (by decide)
private theorem block5 : HoldsOn 851 883 :=
  checked_imp (a:=851) (t:=32) (by decide)
private theorem block6 : HoldsOn 883 915 :=
  checked_imp (a:=883) (t:=32) (by decide)
private theorem block7 : HoldsOn 915 947 :=
  checked_imp (a:=915) (t:=32) (by decide)
private theorem block8 : HoldsOn 947 979 :=
  checked_imp (a:=947) (t:=32) (by decide)
private theorem block9 : HoldsOn 979 1011 :=
  checked_imp (a:=979) (t:=32) (by decide)
private theorem block10 : HoldsOn 1011 1043 :=
  checked_imp (a:=1011) (t:=32) (by decide)
private theorem block11 : HoldsOn 1043 1075 :=
  checked_imp (a:=1043) (t:=32) (by decide)
private theorem block12 : HoldsOn 1075 1107 :=
  checked_imp (a:=1075) (t:=32) (by decide)
private theorem block13 : HoldsOn 1107 1139 :=
  checked_imp (a:=1107) (t:=32) (by decide)
private theorem block14 : HoldsOn 1139 1171 :=
  checked_imp (a:=1139) (t:=32) (by decide)
private theorem block15 : HoldsOn 1171 1203 :=
  checked_imp (a:=1171) (t:=32) (by decide)
private theorem block16 : HoldsOn 1203 1235 :=
  checked_imp (a:=1203) (t:=32) (by decide)
private theorem block17 : HoldsOn 1235 1267 :=
  checked_imp (a:=1235) (t:=32) (by decide)
private theorem block18 : HoldsOn 1267 1299 :=
  checked_imp (a:=1267) (t:=32) (by decide)
private theorem block19 : HoldsOn 1299 1331 :=
  checked_imp (a:=1299) (t:=32) (by decide)
private theorem block20 : HoldsOn 1331 1363 :=
  checked_imp (a:=1331) (t:=32) (by decide)
private theorem block21 : HoldsOn 1363 1395 :=
  checked_imp (a:=1363) (t:=32) (by decide)
private theorem block22 : HoldsOn 1395 1427 :=
  checked_imp (a:=1395) (t:=32) (by decide)
private theorem block23 : HoldsOn 1427 1459 :=
  checked_imp (a:=1427) (t:=32) (by decide)
private theorem block24 : HoldsOn 1459 1491 :=
  checked_imp (a:=1459) (t:=32) (by decide)
private theorem block25 : HoldsOn 1491 1523 :=
  checked_imp (a:=1491) (t:=32) (by decide)
private theorem block26 : HoldsOn 1523 1555 :=
  checked_imp (a:=1523) (t:=32) (by decide)
private theorem block27 : HoldsOn 1555 1587 :=
  checked_imp (a:=1555) (t:=32) (by decide)
private theorem block28 : HoldsOn 1587 1619 :=
  checked_imp (a:=1587) (t:=32) (by decide)
private theorem block29 : HoldsOn 1619 1651 :=
  checked_imp (a:=1619) (t:=32) (by decide)
private theorem block30 : HoldsOn 1651 1683 :=
  checked_imp (a:=1651) (t:=32) (by decide)
private theorem block31 : HoldsOn 1683 1715 :=
  checked_imp (a:=1683) (t:=32) (by decide)
private theorem block32 : HoldsOn 1715 1747 :=
  checked_imp (a:=1715) (t:=32) (by decide)
private theorem block33 : HoldsOn 1747 1779 :=
  checked_imp (a:=1747) (t:=32) (by decide)
private theorem block34 : HoldsOn 1779 1811 :=
  checked_imp (a:=1779) (t:=32) (by decide)
private theorem block35 : HoldsOn 1811 1843 :=
  checked_imp (a:=1811) (t:=32) (by decide)
private theorem block36 : HoldsOn 1843 1875 :=
  checked_imp (a:=1843) (t:=32) (by decide)
private theorem block37 : HoldsOn 1875 1907 :=
  checked_imp (a:=1875) (t:=32) (by decide)
private theorem block38 : HoldsOn 1907 1939 :=
  checked_imp (a:=1907) (t:=32) (by decide)
private theorem block39 : HoldsOn 1939 1971 :=
  checked_imp (a:=1939) (t:=32) (by decide)
private theorem block40 : HoldsOn 1971 2003 :=
  checked_imp (a:=1971) (t:=32) (by decide)
private theorem block41 : HoldsOn 2003 2035 :=
  checked_imp (a:=2003) (t:=32) (by decide)
private theorem block42 : HoldsOn 2035 2067 :=
  checked_imp (a:=2035) (t:=32) (by decide)
private theorem block43 : HoldsOn 2067 2099 :=
  checked_imp (a:=2067) (t:=32) (by decide)
private theorem block44 : HoldsOn 2099 2131 :=
  checked_imp (a:=2099) (t:=32) (by decide)
private theorem block45 : HoldsOn 2131 2163 :=
  checked_imp (a:=2131) (t:=32) (by decide)
private theorem block46 : HoldsOn 2163 2195 :=
  checked_imp (a:=2163) (t:=32) (by decide)
private theorem block47 : HoldsOn 2195 2227 :=
  checked_imp (a:=2195) (t:=32) (by decide)
private theorem block48 : HoldsOn 2227 2259 :=
  checked_imp (a:=2227) (t:=32) (by decide)
private theorem block49 : HoldsOn 2259 2291 :=
  checked_imp (a:=2259) (t:=32) (by decide)
private theorem block50 : HoldsOn 2291 2311 :=
  checked_imp (a:=2291) (t:=20) (by decide)
private theorem join0 : HoldsOn 691 755 := combine block0 block1
private theorem join1 : HoldsOn 755 819 := combine block2 block3
private theorem join2 : HoldsOn 819 883 := combine block4 block5
private theorem join3 : HoldsOn 883 947 := combine block6 block7
private theorem join4 : HoldsOn 947 1011 := combine block8 block9
private theorem join5 : HoldsOn 1011 1075 := combine block10 block11
private theorem join6 : HoldsOn 1075 1139 := combine block12 block13
private theorem join7 : HoldsOn 1139 1203 := combine block14 block15
private theorem join8 : HoldsOn 1203 1267 := combine block16 block17
private theorem join9 : HoldsOn 1267 1331 := combine block18 block19
private theorem join10 : HoldsOn 1331 1395 := combine block20 block21
private theorem join11 : HoldsOn 1395 1459 := combine block22 block23
private theorem join12 : HoldsOn 1459 1523 := combine block24 block25
private theorem join13 : HoldsOn 1523 1587 := combine block26 block27
private theorem join14 : HoldsOn 1587 1651 := combine block28 block29
private theorem join15 : HoldsOn 1651 1715 := combine block30 block31
private theorem join16 : HoldsOn 1715 1779 := combine block32 block33
private theorem join17 : HoldsOn 1779 1843 := combine block34 block35
private theorem join18 : HoldsOn 1843 1907 := combine block36 block37
private theorem join19 : HoldsOn 1907 1971 := combine block38 block39
private theorem join20 : HoldsOn 1971 2035 := combine block40 block41
private theorem join21 : HoldsOn 2035 2099 := combine block42 block43
private theorem join22 : HoldsOn 2099 2163 := combine block44 block45
private theorem join23 : HoldsOn 2163 2227 := combine block46 block47
private theorem join24 : HoldsOn 2227 2291 := combine block48 block49
private theorem join25 : HoldsOn 691 819 := combine join0 join1
private theorem join26 : HoldsOn 819 947 := combine join2 join3
private theorem join27 : HoldsOn 947 1075 := combine join4 join5
private theorem join28 : HoldsOn 1075 1203 := combine join6 join7
private theorem join29 : HoldsOn 1203 1331 := combine join8 join9
private theorem join30 : HoldsOn 1331 1459 := combine join10 join11
private theorem join31 : HoldsOn 1459 1587 := combine join12 join13
private theorem join32 : HoldsOn 1587 1715 := combine join14 join15
private theorem join33 : HoldsOn 1715 1843 := combine join16 join17
private theorem join34 : HoldsOn 1843 1971 := combine join18 join19
private theorem join35 : HoldsOn 1971 2099 := combine join20 join21
private theorem join36 : HoldsOn 2099 2227 := combine join22 join23
private theorem join37 : HoldsOn 2227 2311 := combine join24 block50
private theorem join38 : HoldsOn 691 947 := combine join25 join26
private theorem join39 : HoldsOn 947 1203 := combine join27 join28
private theorem join40 : HoldsOn 1203 1459 := combine join29 join30
private theorem join41 : HoldsOn 1459 1715 := combine join31 join32
private theorem join42 : HoldsOn 1715 1971 := combine join33 join34
private theorem join43 : HoldsOn 1971 2227 := combine join35 join36
private theorem join44 : HoldsOn 691 1203 := combine join38 join39
private theorem join45 : HoldsOn 1203 1715 := combine join40 join41
private theorem join46 : HoldsOn 1715 2227 := combine join42 join43
private theorem join47 : HoldsOn 691 1715 := combine join44 join45
private theorem join48 : HoldsOn 1715 2311 := combine join46 join37
private theorem join49 : HoldsOn 691 2311 := combine join47 join48

theorem local_check_all (n : ℕ) (lo : 691≤n) (hi : n≤2310) : localCheck n = true :=
  join49 n lo (by omega)

end OMA.TotientLeft

namespace OMA.TotientLeft
open Nat Finset OMA.S_oeis_a219930

private theorem local_check_spec {n : ℕ} (lo : 691≤n) (hi : n≤2310) :
    (714≤n → 192≤n.totient) ∧ (900≤n → 240≤n.totient) ∧ (1080≤n → 288≤n.totient) ∧
    (n<714 → n.totient≠192) ∧ (715≤n → n≤1680 → ¬30∣n → n≠924 → n≠1092 →
      (localWitness n).totient < n.totient) := by
  have checked := local_check_all n lo hi
  simp only [localCheck, Bool.and_eq_true, Bool.or_eq_true,decide_eq_true_eq,fastPhi_eq] at checked
  omega

private theorem large_totient {n : ℕ} (h : 2310≤n) : 480≤n.totient := by
  have P : primorial 11 = 2310 := by decide
  have H := (weak_primorial (j:=11) (by decide)).2 n (P.trans_le h)
  rw [P] at H
  have e : (2310:ℕ).totient = 480 := (fastPhi_eq _).symm.trans (by decide)
  simpa [e] using H

private theorem four_weak : IsLowerBoundPoint 714 ∧ IsLowerBoundPoint 900 ∧
    IsLowerBoundPoint 1080 ∧ IsLowerBoundPoint 1092 := by
  have lb (n : ℕ) (hn : 714≤n) :
      192≤n.totient ∧ (900≤n → 240≤n.totient) ∧ (1080≤n → 288≤n.totient) := by
    by_cases big : 2310≤n
    · have := large_totient big;omega
    · have h := local_check_spec (n:=n) (by omega) (by omega);omega
  have v714 : (714:ℕ).totient = 192 := (fastPhi_eq _).symm.trans (by decide)
  have v900 : (900:ℕ).totient = 240 := (fastPhi_eq _).symm.trans (by decide)
  have v1080 : (1080:ℕ).totient = 288 := (fastPhi_eq _).symm.trans (by decide)
  have v1092 : (1092:ℕ).totient = 288 := (fastPhi_eq _).symm.trans (by decide)
  refine ⟨⟨by decide,fun n hn => ?_⟩,⟨by decide,fun n hn => ?_⟩,
    ⟨by decide,fun n hn => ?_⟩,⟨by decide,fun n hn => ?_⟩⟩
  · rw [v714];exact (lb n hn).1
  · rw [v900];exact (lb n (by omega)).2.1 hn
  · rw [v1080];exact (lb n (by omega)).2.2 hn
  · rw [v1092];exact (lb n (by omega)).2.2 (by omega)

private theorem term_714 : IsTerm 714 := by
  refine ⟨four_weak.1,fun k hk low eqn => ?_⟩
  have p : (714:ℕ).totient = 192 := (fastPhi_eq _).symm.trans (by decide)
  by_cases ahead : 691≤k
  · exact (local_check_spec ahead (by omega)).2.2.2.1 hk (eqn.trans p)
  · have witness := low.2 690 (by omega)
    have v : (690:ℕ).totient = 176 := (fastPhi_eq _).symm.trans (by decide)
    omega

/-- Above 714, the only weak minima that are exceptions to divisibility by 30 are 924 and 1092. -/
theorem exceptional_weak_above_714 {n : ℕ} (hn : 714<n) (low : IsLowerBoundPoint n)
    (miss : ¬30∣n) : n=924 ∨ n=1092 := by
  by_contra! both
  by_cases big : 1680<n
  · exact miss (thirty_after_1680 big low)
  have drop := (local_check_spec (n:=n) (by omega) (by omega)).2.2.2.2 hn (by omega) miss both.1 both.2
  have ahead : n≤localWitness n := by
    unfold localWitness
    split_ifs with h
    · omega
    · omega
  exact (not_lt_of_ge (low.2 _ ahead)) drop

/-- Both exceptional weak points above 714 are attained. -/
theorem weak_exception_iff {n : ℕ} (hn : 714<n) :
    (IsLowerBoundPoint n ∧ ¬30∣n) ↔ n=924 ∨ n=1092 := by
  refine ⟨fun h => exceptional_weak_above_714 hn h.1 h.2,?_⟩
  rintro (rfl|rfl)
  · have eqn : (924:ℕ).totient = (900:ℕ).totient := by
      rw [←fastPhi_eq,←fastPhi_eq];decide
    refine ⟨⟨by decide,fun m hm => ?_⟩,by decide⟩
    rw [eqn];exact four_weak.2.1.2 m (by omega)
  · exact ⟨four_weak.2.2.2,by decide⟩

/-- 1092 is the last weak tail minimum not divisible by 30. -/
theorem greatest_weak_exception : IsGreatest {n : ℕ | IsLowerBoundPoint n ∧ ¬30∣n} 1092 := by
  refine ⟨⟨four_weak.2.2.2,by decide⟩,?_⟩
  rintro n ⟨lower,miss⟩
  by_cases e : n≤714
  · omega
  · have := exceptional_weak_above_714 (by omega) lower miss;omega

/-- 714 is the last first-record term of A219930 not divisible by 30. -/
theorem greatest_term_exception : IsGreatest {n : ℕ | IsTerm n ∧ ¬30∣n} 714 := by
  refine ⟨⟨term_714,by decide⟩,?_⟩
  rintro n ⟨term,miss⟩
  by_contra! large
  rcases exceptional_weak_above_714 large term.1 miss with rfl|rfl
  · apply term.2 900 (by decide) four_weak.2.1
    rw [←fastPhi_eq,←fastPhi_eq];decide
  · apply term.2 1080 (by decide) four_weak.2.2.1
    rw [←fastPhi_eq,←fastPhi_eq];decide

end OMA.TotientLeft

namespace OMA.R_oeis_a219930_R2

open OMA.TotientLeft OMA.S_oeis_a219930

/-- The residual even terms having exactly one factor of two and a repeated odd prime. -/
def H1 : Prop := ∀ n : ℕ, IsTerm n → Even n → ¬ 4∣n → ¬ Squarefree n →
    {m : ℕ | IsTerm m ∧ n∣m}.Infinite

/-- The residual terms divisible by four. -/
def H2 : Prop := ∀ n : ℕ, IsTerm n → 4∣n → {m : ℕ | IsTerm m ∧ n∣m}.Infinite

/-- A refutation of the OEIS entry's separate conjecture of arbitrarily late exceptions. -/
theorem no_unbounded_exceptions : ¬ (∀ B : ℕ, ∃ n ≥ B, IsTerm n ∧ ¬ 30∣n) := by
  intro h
  obtain ⟨n,hn,term,exception⟩ := h 510510
  exact exception (thirty_dvd hn term.1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219930.main := by
  intro single four n hn
  by_cases sq : Squarefree n
  · exact squarefree_multiples n sq
  rcases Nat.even_or_odd n with e | o
  · by_cases h : 4∣n
    · exact four n hn h
    · exact single n hn e h sq
  · exact odd_multiples o hn

end OMA.R_oeis_a219930_R2

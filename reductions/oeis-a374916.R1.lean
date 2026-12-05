import OMAStatements.S_oeis_a374916

/-!
# Prime recurrence and primorial milestones in the greedy coprime-triple sequence

The greedy rule is always defined. The terms are distinct and the least
prime factors cycle through 2,3,5 starting at position 2. This formally
establishes the range inclusion observed by David James Sycamore and
Michael De Vlieger in OEIS A374916.

Every prime divides infinitely many terms. Otherwise all sufficiently
late triple supports would lie below an omitted prime. A fresh larger
prime would give an unused bounded candidate for every later pair,
contradicting injectivity. At the very first appearance of a prime p≥3,
the greedy choice equals the squarefree product of the primes ≤p
missing from the preceding pair. Thus every primorial from 6 onward is
the radical of some consecutive triple, answering the additional question
recorded in the OEIS comments over the possible range.

Within each fixed prime support, all smaller values occur before a
larger one. The remaining catalogue question is equivalent to seeing
all admissible squarefree representatives and obtaining unbounded values
in each support that appears. Full surjectivity remains open.

Source: Sycamore and De Vlieger, OEIS A374916. Registered formalization
by @SudharsanAnimations. The earlier desk note by @perturbedmuffin
suggested using unused primes to construct arbitrarily large candidates.

For every fixed prime p, the proportion of the first N terms divisible by p
tends to one third. More precisely, if E counts the triples starting at
positions 1 through N whose product is not divisible by p, then for every
positive integer d there is a constant C(p,d) with E^d ≤ C(p,d)(N+2).
A triple missing p has no prime factor as large as p. Varying the exponents
of fresh primes in an admissible competitor bounds its greedy third term.
Counting the possible exponent vectors for that third term gives the
estimate. More sharply, E is bounded by a constant times (log N · log log N)
raised to the number of primes strictly less than p. Pairwise coprimality then converts the estimate into the limit.

-/

namespace PrimorialTriples
open OMA.S_oeis_a374916

/-- A fresh primorial support can be completed above any prescribed bound. -/
theorem supply (i j B : ℕ) (hi : 0 < i) (hj : 0 < j) :
    ∃ k, B<k ∧ k.Coprime i ∧ k.Coprime j ∧ IsPrimorial (rad (j*i*k)) := by
  classical
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max B (j*i)+1)
  have gt : j*i<p := by have := Nat.le_max_right B (j*i); omega
  have gtB : B<p := by have := Nat.le_max_left B (j*i); omega
  let P := Nat.primesLE p
  let F := (j*i).primeFactors
  let Q := P \ F
  let k := ∏ q ∈ Q, q
  have non0 : j*i≠0 := Nat.mul_ne_zero hj.ne' hi.ne'
  have sup : F⊆P := by
    intro q hq
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega : 0 < j*i) (Nat.dvd_of_mem_primeFactors hq)).trans gt.le,
      Nat.prime_of_mem_primeFactors hq⟩
  have primeQ (q : ℕ) (hq : q ∈ Q) : Nat.Prime q := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hq).1
  have pos : 0<k := Finset.prod_pos (fun q hq => (primeQ q hq).pos)
  have fac : k.primeFactors=Q := Nat.primeFactors_prod primeQ
  have pm : p∈Q := Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le_rfl,hprime⟩,fun h =>
    (Nat.not_le_of_lt gt) (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors h))⟩
  have pk : p≤k := Nat.le_of_dvd pos (Nat.dvd_of_mem_primeFactors (fac ▸ pm))
  have cop : k.Coprime (j*i) := by
    apply (Nat.disjoint_primeFactors pos.ne' non0).mp
    rw [fac]; exact Finset.sdiff_disjoint
  refine ⟨k,gtB.trans_le pk,(Nat.coprime_mul_iff_right.mp cop).2,(Nat.coprime_mul_iff_right.mp cop).1,p,?_⟩
  unfold rad
  rw [Nat.primeFactors_mul non0 pos.ne',fac,primorial_eq_prod_primesLE]
  have all : F ∪ Q=P := by dsimp [Q]; exact Finset.union_sdiff_of_subset sup
  rw [show (j*i).primeFactors ∪ Q = Nat.primesLE p from all]

theorem next_least (l : List ℕ) (hi : 0<l.getD 0 0) (hj : 0<l.getD 1 0) :
    IsLeast {k | (fun (l : List ℕ) (k : ℕ) => 0<k ∧ k∉l ∧ k.Coprime (l.getD 0 0) ∧ k.Coprime (l.getD 1 0) ∧ IsPrimorial (rad (l.getD 1 0*l.getD 0 0*k))) l k} (next l) := by
  let eligible : List ℕ → ℕ → Prop := fun (l : List ℕ) (k : ℕ) => 0<k ∧ k∉l ∧ k.Coprime (l.getD 0 0) ∧ k.Coprime (l.getD 1 0) ∧ IsPrimorial (rad (l.getD 1 0*l.getD 0 0*k))
  let B := l.toFinset.sup id
  obtain ⟨k,hk,h1,h2,h3⟩ := supply _ _ B hi hj
  have hn : k∉l := by
    intro h
    have le : k≤B := Finset.le_sup (f:=id) (List.mem_toFinset.mpr h)
    omega
  have ex : ({k | eligible l k}:Set ℕ).Nonempty := ⟨k,by omega,hn,h1,h2,h3⟩
  exact ⟨Nat.sInf_mem ex,fun _ h => Nat.sInf_le h⟩

end PrimorialTriples

namespace PrimorialTriples
open OMA.S_oeis_a374916

theorem catalogue (n : ℕ) :
    a (n+1) = (match n with | 0 => 1 | 1 => 2 | j+2 => next (terms j)) := by
  let f : ℕ → ℕ := fun n => match n with | 0 => 1 | 1 => 2 | j+2 => next (terms j)
  have hist (j : ℕ) : terms j = ((List.range (j+2)).map f).reverse := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change f (j+2) :: terms j = ((List.range ((j+2)+1)).map f).reverse
      rw [List.range_succ,List.map_append,List.reverse_append,ih]
      rfl
  change (terms (n+1)).reverse.getD ((n+1)-1) 0=f n
  rw [hist,List.reverse_reverse,Nat.add_sub_cancel]
  rw [List.getD_eq_getElem _ _ (by simp;omega)]
  simp

private theorem catalogue_next (n : ℕ) : a (n+2+1)=next (terms n) := catalogue (n+2)

theorem first_two (n : ℕ) : (terms n).getD 0 0 = OMA.S_oeis_a374916.a ((n+1)+1) ∧ (terms n).getD 1 0 = OMA.S_oeis_a374916.a (n+1) := by
  rw [catalogue (n+1),catalogue n]
  cases n with
  | zero => decide
  | succ n =>
    constructor
    · rfl
    · cases n <;> rfl

theorem term_list (n : ℕ) : terms n = ((List.range (n+2)).map (fun (n : ℕ) => OMA.S_oeis_a374916.a (n+1))).reverse := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change next (terms n) :: terms n = ((List.range ((n+2)+1)).map (fun (n : ℕ) => OMA.S_oeis_a374916.a (n+1))).reverse
    rw [← catalogue_next n]
    rw [(show List.range ((n+2)+1)=List.range (n+2)++[n+2] from List.range_succ),List.map_append,List.reverse_append,ih]
    rfl

theorem in_prefix (n x : ℕ) : x ∈ terms n ↔ ∃ j, j < n+2 ∧ OMA.S_oeis_a374916.a (j+1)=x := by
  simp [term_list]

theorem consecutive_positive (n : ℕ) : 0<OMA.S_oeis_a374916.a (n+1) ∧ 0<OMA.S_oeis_a374916.a ((n+1)+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := first_two n
    change 0 < OMA.S_oeis_a374916.a ((n+1)+1) ∧ 0 < OMA.S_oeis_a374916.a (n+2+1)
    rw [catalogue_next n]
    exact ⟨ih.2,(next_least (terms n) (h.1 ▸ ih.2) (h.2 ▸ ih.1)).1.1⟩

theorem chosen (n : ℕ) : IsLeast {k | (fun (l : List ℕ) (k : ℕ) => 0<k ∧ k∉l ∧ k.Coprime (l.getD 0 0) ∧ k.Coprime (l.getD 1 0) ∧ IsPrimorial (rad (l.getD 1 0*l.getD 0 0*k))) (terms n) k} (OMA.S_oeis_a374916.a ((n+2)+1)) := by
  rw [catalogue_next n];exact next_least _ ((first_two n).1 ▸ (consecutive_positive n).2) ((first_two n).2 ▸ (consecutive_positive n).1)

theorem stream_injective : Function.Injective (fun (n : ℕ) => OMA.S_oeis_a374916.a (n+1)) := by
  have diff (i j : ℕ) (h : i<j) : OMA.S_oeis_a374916.a (i+1)≠OMA.S_oeis_a374916.a (j+1) := by
    cases j with
    | zero => omega
    | succ j =>
      cases j with
      | zero =>
        have eq : i=0 := by omega
        subst i; decide
      | succ j =>
        intro eq
        exact (chosen j).1.2.1 ((in_prefix j _).mpr ⟨i,h,eq⟩)
  intro i j eq
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (diff i j h eq)
  · exact h
  · exact False.elim (diff j i h eq.symm)

theorem apart (n : ℕ) : (OMA.S_oeis_a374916.a (n+1)).Coprime (OMA.S_oeis_a374916.a ((n+1)+1)) := by
  cases n with
  | zero => decide
  | succ n =>
    have h := (chosen n).1.2.2.1
    rw [(first_two n).1] at h
    exact h.symm

theorem triple (n : ℕ) : (OMA.S_oeis_a374916.a ((n+2)+1)).Coprime (OMA.S_oeis_a374916.a (n+1)) ∧ (OMA.S_oeis_a374916.a ((n+2)+1)).Coprime (OMA.S_oeis_a374916.a ((n+1)+1)) ∧
    IsPrimorial (rad (OMA.S_oeis_a374916.a (n+1)*OMA.S_oeis_a374916.a ((n+1)+1)*OMA.S_oeis_a374916.a ((n+2)+1))) := by
  have h := (chosen n).1.2.2
  rw [(first_two n).1,(first_two n).2] at h
  exact ⟨h.2.1,h.1,h.2.2⟩

end PrimorialTriples

namespace PrimorialTriples
open OMA.S_oeis_a374916

private theorem fac_rad (x : ℕ) : (rad x).primeFactors = x.primeFactors :=
  Nat.primeFactors_prod (fun _ h => Nat.prime_of_mem_primeFactors h)

private theorem exclusive {x y p : ℕ} (cop : x.Coprime y) (hp : p.Prime) (hx : p∣x) (hy : p∣y) :
    False := (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hx hy) cop

private theorem above_one (n : ℕ) (hn : 1≤n) : 1<OMA.S_oeis_a374916.a (n+1) := by
  have h : OMA.S_oeis_a374916.a (n+1)≠1 := fun E => (by omega : n≠0) (stream_injective (show OMA.S_oeis_a374916.a (n+1)=OMA.S_oeis_a374916.a (0+1) from E))
  have := (consecutive_positive n).1
  omega

theorem small_primes_cover {a b c : ℕ} (ha : 1<a) (hb : 1<b) (hc : 1<c)
    (ab : a.Coprime b) (bc : b.Coprime c) (ac : a.Coprime c)
    (all : IsPrimorial (rad (a*b*c))) (p : ℕ) (hp : p.Prime) (hle : p≤5) :
    p∣a ∨ p∣b ∨ p∣c := by
  obtain ⟨t,ht⟩ := all
  have npos : a*b*c≠0 := by positivity
  have same : (a*b*c).primeFactors = Nat.primesLE t := by rw [←fac_rad,ht,primeFactors_primorial]
  have bound {q : ℕ} (hq : q.Prime) (div : q∣a*b*c) : q≤t := by
    have hmem : q∈(a*b*c).primeFactors := Nat.mem_primeFactors.mpr ⟨hq,div,npos⟩
    exact (Nat.mem_primesLE.mp (same ▸ hmem)).1
  have floor : 5≤t := by
    by_contra! h
    have casesP {q : ℕ} (hq : q.Prime) (d : q∣a*b*c) : q=2 ∨ q=3 := by
      have upper := bound hq d; have lower := hq.two_le
      have ne : q≠4 := by intro eq; subst q; norm_num at hq
      omega
    have left := casesP (Nat.minFac_prime ha.ne') ((Nat.minFac_dvd a).trans ((dvd_mul_right a b).trans (dvd_mul_right (a*b) c)))
    have mid := casesP (Nat.minFac_prime hb.ne') ((Nat.minFac_dvd b).trans ((dvd_mul_left b a).trans (dvd_mul_right (a*b) c)))
    have right := casesP (Nat.minFac_prime hc.ne') ((Nat.minFac_dvd c).trans (dvd_mul_left c (a*b)))
    have neq {x y : ℕ} (x1 : 1<x) (cop : x.Coprime y) : x.minFac≠y.minFac := by
      intro E
      exact exclusive cop (Nat.minFac_prime x1.ne') (Nat.minFac_dvd x) (E ▸ Nat.minFac_dvd y)
    have A := neq ha ab; have B := neq hb bc; have C := neq ha ac; omega
  have H : p∈(a*b*c).primeFactors := same ▸ Nat.mem_primesLE.mpr ⟨hle.trans floor,hp⟩
  have divided := Nat.dvd_of_mem_primeFactors H
  rcases hp.dvd_mul.mp divided with d|d
  · rcases hp.dvd_mul.mp d with d|d
    · exact Or.inl d
    · exact Or.inr (Or.inl d)
  · exact Or.inr (Or.inr d)

theorem class_period (p : ℕ) (hp : p.Prime) (hle : p≤5) (n : ℕ) (hn : 1≤n) :
    p∣OMA.S_oeis_a374916.a (n+1) ↔ p∣OMA.S_oeis_a374916.a ((n+3)+1) := by
  have hits (k : ℕ) (hk : 1≤k) : p∣OMA.S_oeis_a374916.a (k+1) ∨ p∣OMA.S_oeis_a374916.a ((k+1)+1) ∨ p∣OMA.S_oeis_a374916.a ((k+2)+1) :=
    small_primes_cover (above_one k hk) (above_one _ (by omega)) (above_one _ (by omega))
      (apart k) (apart (k+1)) (triple k).1.symm (triple k).2.2 p hp hle
  have a := hits n hn
  have b := hits (n+1) (by omega)
  constructor
  · intro d
    rcases b with d'|d'|d'
    · exact False.elim (exclusive (apart n) hp d d')
    · exact False.elim (exclusive (triple n).1 hp d' d)
    · exact d'
  · intro d
    rcases a with d'|d'|d'
    · exact d'
    · exact False.elim (exclusive (triple (n+1)).1 hp d d')
    · exact False.elim (exclusive (apart (n+2)) hp d' d)

end PrimorialTriples

namespace PrimorialTriples
open OMA.S_oeis_a374916

private theorem rad_primorial (t : ℕ) : rad (primorial t) = primorial t := by rw [rad,primeFactors_primorial,primorial_eq_prod_primesLE]

private theorem three : OMA.S_oeis_a374916.a (2+1)=3 := by
  let eligible : List ℕ → ℕ → Prop := fun (l : List ℕ) (k : ℕ) => 0<k ∧ k∉l ∧ k.Coprime (l.getD 0 0) ∧ k.Coprime (l.getD 1 0) ∧ IsPrimorial (rad (l.getD 1 0*l.getD 0 0*k))
  have c : eligible [2,1] 3 := ⟨by decide,by decide,by decide,by decide,3,by change rad 6=primorial 3; rw [show 6=primorial 3 by decide,rad_primorial]⟩
  have upper := (chosen 0).2 c
  have fresh : OMA.S_oeis_a374916.a (2+1)∉[2,1] := (chosen 0).1.2.1
  have pos := (consecutive_positive 2).1
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at fresh
  change OMA.S_oeis_a374916.a (2+1) ≤ 3 at upper
  omega

private theorem five : OMA.S_oeis_a374916.a (3+1)=5 := by
  let eligible : List ℕ → ℕ → Prop := fun (l : List ℕ) (k : ℕ) => 0<k ∧ k∉l ∧ k.Coprime (l.getD 0 0) ∧ k.Coprime (l.getD 1 0) ∧ IsPrimorial (rad (l.getD 1 0*l.getD 0 0*k))
  have base : terms 1=[3,2,1] := by change OMA.S_oeis_a374916.a (2+1)::[2,1]=_;rw [three]
  have c : eligible (terms 1) 5 := by rw [base];exact ⟨by decide,by decide,by decide,by decide,5,by change rad 30=primorial 5; rw [show 30=primorial 5 by decide,rad_primorial]⟩
  have upper : OMA.S_oeis_a374916.a (3+1)≤5 := (chosen 1).2 c
  have fresh : OMA.S_oeis_a374916.a (3+1)∉[3,2,1] := base ▸ (chosen 1).1.2.1
  have pos := (consecutive_positive 3).1
  have cop : (OMA.S_oeis_a374916.a (3+1)).Coprime 2 := (triple 1).1
  have neq : OMA.S_oeis_a374916.a (3+1)≠4 := by intro E; rw [E] at cop; exact (by decide : ¬Nat.Coprime 4 2) cop
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at fresh
  omega

theorem index_classes (n : ℕ) (hn : 1≤n) :
    (2∣OMA.S_oeis_a374916.a (n+1) ↔ n%3=1) ∧ (3∣OMA.S_oeis_a374916.a (n+1) ↔ n%3=2) ∧ (5∣OMA.S_oeis_a374916.a (n+1) ↔ n%3=0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n≤3
    · interval_cases n <;> norm_num [show OMA.S_oeis_a374916.a (1+1)=2 from rfl,three,five]
    · let k := n-3
      have pos : 1≤k := by dsimp [k];omega
      have low : k<n := by dsimp [k];omega
      have E : n=k+3 := by dsimp [k];omega
      have M : n%3=k%3 := by omega
      obtain ⟨two,three',five'⟩ := ih k low pos
      rw [M,E,←class_period 2 (by decide) (by decide) k pos,←class_period 3 (by decide) (by decide) k pos,
        ←class_period 5 (by decide) (by decide) k pos]
      exact ⟨two,three',five'⟩

theorem residues_iff (x : ℕ) : x%30 ∈ residues ↔
    ((2∣x ∧ ¬3∣x ∧ ¬5∣x) ∨ (¬2∣x ∧ 3∣x ∧ ¬5∣x) ∨ (¬2∣x ∧ ¬3∣x ∧ 5∣x)) := by
  let r := x%30
  have mod (p : ℕ) (hp : p∣30) : p∣r ↔ p∣x := (Nat.mod_modEq x 30).dvd_iff hp
  rw [←mod 2 (by decide),←mod 3 (by decide),←mod 5 (by decide)]
  change r ∈ residues ↔ _
  have lb : r<30 := Nat.mod_lt _ (by decide)
  interval_cases r <;> decide

theorem member (n : ℕ) (hn : 1≤n) : 0<OMA.S_oeis_a374916.a (n+1) ∧ OMA.S_oeis_a374916.a (n+1) % 30 ∈ residues := by
  refine ⟨(consecutive_positive n).1,(residues_iff _).mpr ?_⟩
  obtain ⟨tw,th,fi⟩ := index_classes n hn
  rw [tw,th,fi]
  omega

theorem maps_catalogue : Set.MapsTo a {n : ℕ | 1≤n}
    {x : ℕ | x=1 ∨ (0<x ∧ x%30∈residues)} := by
  intro k hk
  change 1≤k at hk
  obtain ⟨n,E⟩ := Nat.exists_eq_add_of_le' hk
  rw [E]
  by_cases h : n=0
  · subst n;exact Or.inl rfl
  · exact Or.inr (member n (by omega))

end PrimorialTriples

namespace PrimorialTriples
open OMA.S_oeis_a374916

private theorem transfer {i j x y : ℕ} (hi : 0 < i) (hj : 0 < j) (hx : 0<x) (hy : 0<y)
    (same : x.primeFactors=y.primeFactors) (c1 : y.Coprime i) (c2 : y.Coprime j)
    (full : IsPrimorial (rad (j*i*y))) :
    x.Coprime i ∧ x.Coprime j ∧ IsPrimorial (rad (j*i*x)) := by
  have cop {z : ℕ} (hz : 0<z) (h : y.Coprime z) : x.Coprime z := by
    apply (Nat.disjoint_primeFactors hx.ne' hz.ne').mp
    rw [same]
    exact h.disjoint_primeFactors
  refine ⟨cop hi c1,cop hj c2,?_⟩
  have eq : (j*i*x).primeFactors=(j*i*y).primeFactors := by
    rw [Nat.primeFactors_mul (by positivity) hx.ne',Nat.primeFactors_mul (by positivity) hy.ne',same]
  simpa only [rad,eq] using full

/-- The algorithm exhausts smaller numbers of the same prime support before choosing a larger one. -/
theorem earlier_of_support (k x : ℕ) (hx : 0<x) (lt : x<OMA.S_oeis_a374916.a (k+1))
    (same : x.primeFactors=(OMA.S_oeis_a374916.a (k+1)).primeFactors) : ∃ j < k, OMA.S_oeis_a374916.a (j+1)=x := by
  cases k with
  | zero => change x<1 at lt;omega
  | succ k =>
    cases k with
    | zero => exact ⟨0,by decide,by change 1=x;change x<2 at lt;omega⟩
    | succ k =>
      by_contra fail
      have fresh : x∉terms k := fun h => fail ((in_prefix k x).mp h)
      have Y := (chosen k).1
      have pair := first_two k
      have C := transfer (i:=(terms k).getD 0 0) (j:=(terms k).getD 1 0)
        (pair.1 ▸ (consecutive_positive k).2) (pair.2 ▸ (consecutive_positive k).1) hx Y.1 same
        Y.2.2.1 Y.2.2.2.1 Y.2.2.2.2
      exact (Nat.not_le_of_lt lt) ((chosen k).2 ⟨hx,fresh,C.1,C.2.1,C.2.2⟩)

theorem catalogue_earlier (k x : ℕ) (hk : 1≤k) (hx : 0<x) (lt : x<a k)
    (same : x.primeFactors=(a k).primeFactors) : ∃ j, 1≤j ∧ j<k ∧ a j=x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨j,hj,E⟩ := earlier_of_support n x hx lt same
  exact ⟨j+1,by omega,by omega,E⟩

theorem catalogue_injective : Set.InjOn a {n : ℕ | 1≤n} := by
  intro i hi j hj same
  obtain ⟨ix,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i from hi)
  obtain ⟨jx,rfl⟩ := Nat.exists_eq_add_of_le' (show 1≤j from hj)
  exact congrArg (·+1) (stream_injective same)

theorem classes_unchanged {x y : ℕ} (hx : 0<x) (hy : 0<y) (s : x.primeFactors=y.primeFactors) :
    x%30∈residues ↔ y%30∈residues := by
  have eq {p : ℕ} (hp : p.Prime) : p∣x ↔ p∣y := by
    have eqm : p∈x.primeFactors ↔ p∈y.primeFactors := by rw [s]
    simpa only [Nat.mem_primeFactors_of_ne_zero hx.ne',Nat.mem_primeFactors_of_ne_zero hy.ne',hp,true_and] using eqm
  rw [residues_iff,residues_iff,eq (by decide : Nat.Prime 2),eq (by decide : Nat.Prime 3),eq (by decide : Nat.Prime 5)]

end PrimorialTriples

namespace PrimorialTriples
open OMA.S_oeis_a374916

theorem fill_pos (i j p : ℕ) : 0<(fun (i j p : ℕ) => ∏ q ∈ (fun (i j p : ℕ) => Nat.primesLE p \ (j*i).primeFactors) i j p, q) i j p := by
  exact Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hq).1).pos)

theorem fill_factors (i j p : ℕ) : ((fun (i j p : ℕ) => ∏ q ∈ (fun (i j p : ℕ) => Nat.primesLE p \ (j*i).primeFactors) i j p, q) i j p).primeFactors = (fun (i j p : ℕ) => Nat.primesLE p \ (j*i).primeFactors) i j p := by
  exact Nat.primeFactors_prod (fun q hq => Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hq).1)

theorem fill_dvd (i j p : ℕ) : (fun (i j p : ℕ) => ∏ q ∈ (fun (i j p : ℕ) => Nat.primesLE p \ (j*i).primeFactors) i j p, q) i j p ∣ primorial p := by
  rw [primorial_eq_prod_primesLE]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset

theorem fill_works (i j p : ℕ) (hi : 0 < i) (hj : 0 < j) (bound : (j*i).primeFactors ⊆ Nat.primesLE p) :
    ((fun (i j p : ℕ) => ∏ q ∈ (fun (i j p : ℕ) => Nat.primesLE p \ (j*i).primeFactors) i j p, q) i j p).Coprime i ∧ ((fun (i j p : ℕ) => ∏ q ∈ (fun (i j p : ℕ) => Nat.primesLE p \ (j*i).primeFactors) i j p, q) i j p).Coprime j ∧ rad (j*i*(fun (i j p : ℕ) => ∏ q ∈ (fun (i j p : ℕ) => Nat.primesLE p \ (j*i).primeFactors) i j p, q) i j p) = primorial p := by
  let holes : ℕ → ℕ → ℕ → Finset ℕ := fun (i j p : ℕ) => Nat.primesLE p \ (j*i).primeFactors
  let fill : ℕ → ℕ → ℕ → ℕ := fun (i j p : ℕ) => ∏ q ∈ holes i j p, q
  have non0 := Nat.mul_ne_zero hj.ne' hi.ne'
  have cop : (fill i j p).Coprime (j*i) := by
    apply (Nat.disjoint_primeFactors (fill_pos _ _ _).ne' non0).mp
    rw [fill_factors];exact Finset.sdiff_disjoint
  refine ⟨(Nat.coprime_mul_iff_right.mp cop).2,(Nat.coprime_mul_iff_right.mp cop).1,?_⟩
  rw [rad,Nat.primeFactors_mul non0 (fill_pos _ _ _).ne',fill_factors,
    Finset.union_sdiff_of_subset bound,primorial_eq_prod_primesLE]

theorem present {p i j : ℕ} (hp : p.Prime) (miss : ¬p∣j*i) : p∣(fun (i j p : ℕ) => ∏ q ∈ (fun (i j p : ℕ) => Nat.primesLE p \ (j*i).primeFactors) i j p, q) i j p := by
  apply Nat.dvd_of_mem_primeFactors
  rw [fill_factors]
  exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le_rfl,hp⟩,fun h => miss (Nat.dvd_of_mem_primeFactors h)⟩

theorem support_of_absence {x p : ℕ} (_hx : 0<x) (hp : p.Prime)
    (prim : IsPrimorial (rad x)) (miss : ¬p∣x) :
    ∀ q ∈ x.primeFactors, q<p := by
  obtain ⟨t,ht⟩ := prim
  have E : x.primeFactors=Nat.primesLE t := by
    rw [←Nat.primeFactors_prod_primeFactors x,show ∏ q ∈ x.primeFactors, q = rad x from rfl,ht,primeFactors_primorial]
  have lt : t<p := by
    by_contra! le
    exact miss (Nat.dvd_of_mem_primeFactors (E ▸ Nat.mem_primesLE.mpr ⟨le,hp⟩))
  intro q h
  exact (Nat.mem_primesLE.mp (E ▸ h)).1.trans_lt lt

private theorem triple_pos (n : ℕ) : 0<OMA.S_oeis_a374916.a (n+1)*OMA.S_oeis_a374916.a ((n+1)+1)*OMA.S_oeis_a374916.a ((n+2)+1) := by
  exact Nat.mul_pos (Nat.mul_pos (consecutive_positive n).1 (consecutive_positive n).2) (consecutive_positive (n+1)).2

theorem pair_bound (p n : ℕ) (hp : p.Prime) (miss : ∀ j, n≤j → ¬p∣OMA.S_oeis_a374916.a (j+1)) :
    ∀ q ∈ (OMA.S_oeis_a374916.a (n+1)*OMA.S_oeis_a374916.a ((n+1)+1)).primeFactors, q<p := by
  have none : ¬p∣OMA.S_oeis_a374916.a (n+1)*OMA.S_oeis_a374916.a ((n+1)+1)*OMA.S_oeis_a374916.a ((n+2)+1) := by
    rw [hp.dvd_mul,hp.dvd_mul];exact fun h => h.elim (fun z => z.elim (miss n le_rfl) (miss _ (by omega))) (miss _ (by omega))
  intro q h
  have H : q ∣ OMA.S_oeis_a374916.a (n+1)*OMA.S_oeis_a374916.a ((n+1)+1)*OMA.S_oeis_a374916.a ((n+2)+1) := (Nat.dvd_of_mem_primeFactors h).trans (dvd_mul_right _ _)
  exact support_of_absence (triple_pos n) hp (triple n).2.2 none q
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,H,(triple_pos n).ne'⟩)

theorem stream_unbounded : ∀ B, ∃ n, B<OMA.S_oeis_a374916.a (n+1) := by
  intro B
  by_contra! ub
  let g : ℕ → Fin (B+1) := fun n => ⟨OMA.S_oeis_a374916.a (n+1),Nat.lt_succ_of_le (ub n)⟩
  have inj : Function.Injective g := fun _ _ h => stream_injective (congrArg Fin.val h)
  exact (Infinite.not_finite (α:=ℕ)) (Finite.of_injective g inj)

theorem every_prime_repeats (p : ℕ) (hp : p.Prime) (N : ℕ) : ∃ n, N≤n ∧ p∣OMA.S_oeis_a374916.a (n+1) := by
  let eligible : List ℕ → ℕ → Prop := fun (l : List ℕ) (k : ℕ) => 0<k ∧ k∉l ∧ k.Coprime (l.getD 0 0) ∧ k.Coprime (l.getD 1 0) ∧ IsPrimorial (rad (l.getD 1 0*l.getD 0 0*k))
  let holes : ℕ → ℕ → ℕ → Finset ℕ := fun (i j p : ℕ) => Nat.primesLE p \ (j*i).primeFactors
  let fill : ℕ → ℕ → ℕ → ℕ := fun (i j p : ℕ) => ∏ q ∈ holes i j p, q
  classical
  by_contra! miss
  let B := (Finset.range (N+2)).sup (fun (n : ℕ) => OMA.S_oeis_a374916.a (n+1))
  obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (max B p+1)
  have qB : B<q := by have := Nat.le_max_left B p;omega
  have qp : p<q := by have := Nat.le_max_right B p;omega
  have early {j : ℕ} (hj : j<N+2) : OMA.S_oeis_a374916.a (j+1)≤B := Finset.le_sup (f:=(fun (n : ℕ) => OMA.S_oeis_a374916.a (n+1))) (Finset.mem_range.mpr hj)
  have never (j : ℕ) : ¬q∣OMA.S_oeis_a374916.a (j+1) := by
    by_cases hj : j<N+2
    · intro h
      exact (Nat.not_le_of_lt qB) ((Nat.le_of_dvd (consecutive_positive j).1 h).trans (early hj))
    · intro h
      have dv : q∣OMA.S_oeis_a374916.a (j+1)*OMA.S_oeis_a374916.a ((j+1)+1) := h.trans (dvd_mul_right _ _)
      have lt := pair_bound p j hp (fun t ht => miss t (by omega)) q
        (Nat.mem_primeFactors.mpr ⟨hprime,dv,Nat.mul_ne_zero (consecutive_positive j).1.ne' (consecutive_positive j).2.ne'⟩)
      omega
  obtain ⟨t,ht⟩ := stream_unbounded (max B (primorial q))
  have big : N+2≤t := by by_contra! hj; exact (Nat.not_le_of_lt ht) ((early hj).trans (Nat.le_max_left _ _))
  let n:=t-2
  have en : n+2=t := by dsimp [n];omega
  have lower : N≤n := by dsimp [n];omega
  let i:=OMA.S_oeis_a374916.a ((n+1)+1)
  let j:=OMA.S_oeis_a374916.a (n+1)
  have bound : (j*i).primeFactors ⊆ Nat.primesLE q := by
    intro s hs
    exact Nat.mem_primesLE.mpr ⟨(pair_bound p n hp (fun t ht => miss t (by omega)) s hs).le.trans qp.le,Nat.prime_of_mem_primeFactors hs⟩
  have cand := fill_works i j q (consecutive_positive n).2 (consecutive_positive n).1 bound
  have dv := present (i:=i) (j:=j) hprime (fun h => (hprime.dvd_mul.mp h).elim (never n) (never (n+1)))
  have fresh : fill i j q ∉ terms n := by
    intro h
    obtain ⟨k,_,eq⟩ := (in_prefix n _).mp h
    exact never k (eq ▸ dv)
  have ok : eligible (terms n) (fill i j q) := by
    unfold eligible
    rw [(first_two n).1,(first_two n).2]
    exact ⟨fill_pos _ _ _,fresh,cand.1,cand.2.1,q,cand.2.2⟩
  have le := (chosen n).2 ok
  rw [en] at le
  have small := Nat.le_of_dvd (primorial_pos q) (fill_dvd i j q)
  exact (Nat.not_le_of_lt ht) ((le.trans small).trans (Nat.le_max_right _ _))

end PrimorialTriples

namespace PrimorialTriples
open OMA.S_oeis_a374916

private theorem fac_of_primorial {z t : ℕ} (h : rad z=primorial t) :
    z.primeFactors=Nat.primesLE t := by
  rw [←Nat.primeFactors_prod_primeFactors z,show ∏ q ∈ z.primeFactors, q = rad z from rfl,h,primeFactors_primorial]

/-- All primorials from 6 onward occur at the first appearance of the corresponding largest prime. -/
theorem first_new_prime (p : ℕ) (hp : p.Prime) (p3 : 3≤p) :
    ∃ n : ℕ, (∀ k<n+2, ¬p∣OMA.S_oeis_a374916.a (k+1)) ∧ p∣OMA.S_oeis_a374916.a ((n+2)+1) ∧
      OMA.S_oeis_a374916.a ((n+2)+1)=(fun (i j p : ℕ) => ∏ q ∈ (fun (i j p : ℕ) => Nat.primesLE p \ (j*i).primeFactors) i j p, q) (OMA.S_oeis_a374916.a ((n+1)+1)) (OMA.S_oeis_a374916.a (n+1)) p ∧ rad (OMA.S_oeis_a374916.a (n+1)*OMA.S_oeis_a374916.a ((n+1)+1)*OMA.S_oeis_a374916.a ((n+2)+1))=primorial p := by
  let eligible : List ℕ → ℕ → Prop := fun (l : List ℕ) (k : ℕ) => 0<k ∧ k∉l ∧ k.Coprime (l.getD 0 0) ∧ k.Coprime (l.getD 1 0) ∧ IsPrimorial (rad (l.getD 1 0*l.getD 0 0*k))
  let holes : ℕ → ℕ → ℕ → Finset ℕ := fun (i j p : ℕ) => Nat.primesLE p \ (j*i).primeFactors
  let fill : ℕ → ℕ → ℕ → ℕ := fun (i j p : ℕ) => ∏ q ∈ holes i j p, q
  have ex : ∃ k, p∣OMA.S_oeis_a374916.a (k+1) := by obtain ⟨k,_,h⟩ := every_prime_repeats p hp 0;exact ⟨k,h⟩
  let k:=Nat.find ex
  have hit : p∣OMA.S_oeis_a374916.a (k+1) := Nat.find_spec ex
  have prior (i : ℕ) (hi : i<k) : ¬p∣OMA.S_oeis_a374916.a (i+1) := Nat.find_min ex hi
  have two : 2≤k := by
    by_contra! h
    interval_cases k <;> first | (change p∣1 at hit;have := Nat.le_of_dvd (by decide : 0<1) hit;omega)
                                | (change p∣2 at hit;have := Nat.le_of_dvd (by decide : 0<2) hit;omega)
  let n:=k-2
  have en : n+2=k := by dsimp [n];omega
  have old : ∀ j<n+2, ¬p∣OMA.S_oeis_a374916.a (j+1) := fun j hj => prior j (en ▸ hj)
  let a:=OMA.S_oeis_a374916.a (n+1)
  let b:=OMA.S_oeis_a374916.a ((n+1)+1)
  let c:=OMA.S_oeis_a374916.a ((n+2)+1)
  have cp : p∣c := by change p∣OMA.S_oeis_a374916.a ((n+2)+1); rwa [en]
  have abpos : 0<a*b := Nat.mul_pos (consecutive_positive n).1 (consecutive_positive n).2
  have cpos : 0<c := (consecutive_positive (n+1)).2
  have zpos := Nat.mul_pos abpos cpos
  have none : ¬p∣a*b := fun d => (hp.dvd_mul.mp d).elim (old n (by omega)) (old (n+1) (by omega))
  have bound : (a*b).primeFactors ⊆ Nat.primesLE p := by
    intro q h
    have prime := Nat.prime_of_mem_primeFactors h
    apply Nat.mem_primesLE.mpr
    refine ⟨?_,prime⟩
    by_cases eq : n=0
    · have E : a*b=2 := by dsimp [a,b];rw [eq];rfl
      rw [E] at h
      exact (Nat.le_of_dvd (by decide : 0<2) (Nat.dvd_of_mem_primeFactors h)).trans (by omega)
    · let d:=n-1
      have ed : d+1=n := by dsimp [d];omega
      have ea : OMA.S_oeis_a374916.a ((d+1)+1)=a := congrArg (fun j => OMA.S_oeis_a374916.a (j+1)) ed
      have eb : OMA.S_oeis_a374916.a ((d+2)+1)=b := congrArg (fun j => OMA.S_oeis_a374916.a (j+1)) (show d+2=n+1 by omega)
      have T := (triple d).2.2
      rw [ea,eb,mul_assoc] at T
      have non : ¬p∣OMA.S_oeis_a374916.a (d+1)*(a*b) := fun x => (hp.dvd_mul.mp x).elim (old d (by omega)) none
      have D : q∣OMA.S_oeis_a374916.a (d+1)*(a*b) := (Nat.dvd_of_mem_primeFactors h).trans (dvd_mul_left _ _)
      have pos := Nat.mul_pos (consecutive_positive d).1 abpos
      exact (support_of_absence pos hp T non q (Nat.mem_primeFactors.mpr ⟨prime,D,pos.ne'⟩)).le
  obtain ⟨t,H⟩ := (triple n).2.2
  change rad (a*b*c)=primorial t at H
  have F := fac_of_primorial H
  have pd : p∣a*b*c := cp.trans (dvd_mul_left _ _)
  have pt : p≤t := (Nat.mem_primesLE.mp (F ▸ Nat.mem_primeFactors.mpr ⟨hp,pd,zpos.ne'⟩)).1
  have work := fill_works b a p (consecutive_positive n).2 (consecutive_positive n).1 bound
  have has := present (i:=b) (j:=a) hp none
  have fresh : fill b a p∉terms n := by
    intro h
    obtain ⟨j,hj,eq⟩ := (in_prefix n _).mp h
    exact old j hj (eq ▸ has)
  have ok : eligible (terms n) (fill b a p) := by
    unfold eligible;rw [(first_two n).1,(first_two n).2];exact ⟨fill_pos _ _ _,fresh,work.1,work.2.1,p,work.2.2⟩
  have upper : c≤fill b a p := (chosen n).2 ok
  have sub : (fill b a p).primeFactors ⊆ c.primeFactors := by
    rw [fill_factors]
    intro q hq
    obtain ⟨small,missing⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp small
    have mem : q∈(a*b*c).primeFactors := F ▸ Nat.mem_primesLE.mpr ⟨le.trans pt,prime⟩
    have m := prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors mem)
    exact prime.mem_primeFactors (m.resolve_left (fun h => missing (prime.mem_primeFactors h abpos.ne'))) cpos.ne'
  have div := (Nat.prod_primeFactors_dvd_iff cpos.ne').mpr sub
  rw [fill_factors] at div
  have eq : c=fill b a p := Nat.le_antisymm upper (Nat.le_of_dvd cpos div)
  refine ⟨n,old,cp,eq,?_⟩
  change rad (a*b*c)=primorial p
  rw [eq];exact work.2.2

theorem every_primorial (p : ℕ) (hp : p.Prime) (p3 : 3≤p) :
    ∃ j : ℕ, 1≤j ∧ rad (a j*a (j+1)*a (j+2))=primorial p := by
  obtain ⟨n,_,_,_,H⟩ := first_new_prime p hp p3
  refine ⟨n+1,by omega,?_⟩
  exact H

private theorem prime_power_words {D t : ℕ} {F : ℕ} (fp : 0 < F)
    (r : Fin D → ℕ) (pr : ∀ i, (r i).Prime) (inj : Function.Injective r)
    (fac : ∀ i, r i ∣ F) :
    let word := fun e : Fin D → Fin t => F * ∏ i, (r i)^(e i).val
    Function.Injective word ∧ ∀ e, 0 < word e ∧ (word e).primeFactors=F.primeFactors ∧
      word e ≤ F * (∏ i, r i)^t := by
  classical
  let w (e : Fin D → Fin t) := ∏ i, (r i)^(e i).val
  have wp (e) : 0 < w e := Finset.prod_pos fun i _ => Nat.pow_pos (pr i).pos
  have digits (e : Fin D → Fin t) (j : Fin D) : (w e).factorization (r j) = (e j).val := by
    dsimp [w]
    rw [Nat.factorization_prod (fun i _ => pow_ne_zero _ (pr i).ne_zero)]
    simp only [Finsupp.finsetSum_apply]
    simp_rw [show ∀ i, ((r i)^(e i).val).factorization = Finsupp.single (r i) (e i).val
      from fun i => (pr i).factorization_pow]
    simp [Finsupp.single_apply,inj.eq_iff]
  constructor
  · intro e g h
    change F*w e = F*w g at h
    have he := Nat.eq_of_mul_eq_mul_left fp h
    funext j
    exact Fin.ext ((digits e j).symm.trans ((congrArg (fun x : ℕ => x.factorization (r j)) he).trans (digits g j)))
  · intro e
    change 0 < F*w e ∧ (F*w e).primeFactors=F.primeFactors ∧ F*w e ≤ _
    refine ⟨Nat.mul_pos fp (wp e),?_,Nat.mul_le_mul_left F ?_⟩
    · rw [Nat.primeFactors_mul fp.ne' (wp e).ne',Finset.union_eq_left]
      intro q mem
      have pq := Nat.prime_of_mem_primeFactors mem
      obtain ⟨j,_,div⟩ := (pq.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors mem)
      exact pq.mem_primeFactors ((pq.dvd_of_dvd_pow div).trans (fac j)) fp.ne'
    · rw [← Finset.prod_pow]
      exact Finset.prod_le_prod' fun i _ => Nat.pow_le_pow_right (pr i).pos (e i).isLt.le

private theorem smooth_digits {p T N b : ℕ}
    (x : Fin N → ℕ) (inj : Function.Injective x) (S : Finset (Fin N))
    (pos : ∀ i ∈ S, 0 < x i) (small : ∀ i ∈ S, x i ≤ b^T)
    (smooth : ∀ i ∈ S, ∀ q ∈ (x i).primeFactors, q<p) :
    S.card ≤ (b*T+1)^p := by
  classical
  have dig (i : S) (q : ℕ) : (x i.val).factorization q < b*T+1 := by
    by_cases h : q ∈ (x i.val).primeFactors
    · have pq := Nat.prime_of_mem_primeFactors h
      have le := Nat.le_of_dvd (pos _ i.property) (Nat.ordProj_dvd (x i.val) q)
      have bound : 2^((x i.val).factorization q) ≤ (2^b)^T :=
        (Nat.pow_le_pow_left pq.two_le _).trans (le.trans ((small _ i.property).trans
          (Nat.pow_le_pow_left b.lt_two_pow_self.le _)))
      rw [← pow_mul] at bound
      exact Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound)
    · have z : (x i.val).factorization q = 0 := by
        simpa [Nat.support_factorization] using (Finsupp.notMem_support_iff.mp (by simpa using h) :
          (x i.val).factorization q=0)
      omega
  let g (i : S) (q : Fin p) : Fin (b*T+1) := ⟨(x i.val).factorization q.val,dig i _⟩
  have gi : Function.Injective g := by
    intro i j eq
    apply Subtype.ext
    apply inj
    apply Nat.factorization_inj (pos _ i.property).ne' (pos _ j.property).ne'
    ext q
    by_cases lt : q < p
    · exact congrArg Fin.val (congrFun eq ⟨q,lt⟩)
    · have zz (h : S) : (x h.val).factorization q = 0 := by
        apply Finsupp.notMem_support_iff.mp
        simpa using (fun mem => lt (smooth h.val h.property q mem))
      rw [zz i,zz j]
  simpa using Fintype.card_le_of_injective g gi

/-- A quadratic upper bound for the prime with zero-based index k. -/
private theorem prime_index_quadratic (k : ℕ) : Nat.nth Nat.Prime k ≤ (16*(k+1))^2 := by
  let m := (16*(k+1))^2
  have cm : (m:ℝ) = (16*((k:ℝ)+1))^2 := by dsimp [m];push_cast;rfl
  have mp : (1:ℝ) < m := by rw [cm];nlinarith [sq_nonneg (k:ℝ),Nat.cast_nonneg (α := ℝ) k]
  have base : (0:ℝ)<16*((k:ℝ)+1) := by positivity
  have lg : Real.log (m:ℝ) ≤ 32*((k:ℝ)+1) := by
    rw [cm,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos base]
  have lg' : Real.log ((m:ℝ)+1) ≤ 1+32*((k:ℝ)+1) := by
    have le := Real.log_le_log (by positivity : 0 < (m:ℝ)+1) (by linarith : (m:ℝ)+1 ≤ 2*m)
    rw [Real.log_mul (by norm_num) (by linarith : (m:ℝ)≠0)] at le
    linarith [Real.log_two_lt_d9]
  have cnt : (k:ℝ) < Nat.primeCounting m := by
    refine lt_of_lt_of_le ?_ (Chebyshev.pi_ge m)
    apply (lt_div_iff₀ (Real.log_pos mp)).mpr
    have lo : (1/2:ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have big := mul_lt_mul_of_pos_left lo (lt_trans zero_lt_one mp)
    have small := mul_le_mul_of_nonneg_left lg (show 0 ≤ (k:ℝ) by positivity)
    have half : (k:ℝ)*(32*(k+1)) + (1+32*(k+1)) ≤ (m:ℝ)/2 := by
      rw [cm];nlinarith [sq_nonneg (k:ℝ),Nat.cast_nonneg (α := ℝ) k]
    linarith
  have bound : k < Nat.count Nat.Prime (m+1) := by exact_mod_cast cnt
  exact Nat.le_of_lt_succ (Nat.nth_lt_of_lt_count bound)

private theorem bounded_smooth_card {N p T : ℕ}
    (x : Fin N → ℕ) (inj : Function.Injective x) (S : Finset (Fin N))
    (pos : ∀ i ∈ S, 0 < x i) (small : ∀ i ∈ S, x i ≤ 2^T)
    (smooth : ∀ i ∈ S, ∀ q ∈ (x i).primeFactors, q<p) :
    S.card ≤ (T+1)^Nat.primeCounting' p := by
  classical
  let P := Nat.primesLE (p-1)
  have card : P.card = Nat.primeCounting' p := by
    dsimp [P]
    rw [Nat.primesLE_card_eq_primeCounting,Nat.primeCounting_sub_one]
  have digits (i : S) (q : ℕ) (prime : q.Prime) : (x i.val).factorization q < T+1 := by
    have bound : 2^((x i.val).factorization q) ≤ 2^T :=
      (Nat.pow_le_pow_left prime.two_le _).trans ((Nat.le_of_dvd (pos _ i.property)
        (Nat.ordProj_dvd (x i.val) q)).trans (small _ i.property))
    exact Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp bound)
  let f (i : S) (q : P) : Fin (T+1) := ⟨(x i.val).factorization q.val,
    digits i q.val (Nat.prime_of_mem_primesLE q.property)⟩
  have fi : Function.Injective f := by
    intro i j eq
    apply Subtype.ext
    apply inj
    apply Nat.factorization_inj (pos _ i.property).ne' (pos _ j.property).ne'
    ext q
    by_cases h : q ∈ P
    · exact congrArg Fin.val (congrFun eq ⟨q,h⟩)
    · have zz (u : S) : (x u.val).factorization q = 0 := by
        apply Finsupp.notMem_support_iff.mp
        rw [Nat.support_factorization]
        intro hq
        have lt := smooth u.val u.property q hq
        exact h (Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_of_mem_primeFactors hq⟩)
      rw [zz i,zz j]
  simpa [card] using Fintype.card_le_of_injective f fi

private theorem marker_budget (p D : ℕ) :
    let k := p+D
    let Q := Nat.nth Nat.Prime k
    let r := fun i : Fin D => Nat.nth Nat.Prime (p+i.val)
    let L := 2*(k+1)*(Nat.log 2 (16*(k+1))+1)
    primorial Q + (∏ i, r i) + 1 ≤ 2^(L+2) := by
  classical
  dsimp only
  let k := p+D
  let Q := Nat.nth Nat.Prime k
  let n := 16*(k+1)
  let l := Nat.log 2 n + 1
  let L := 2*(k+1)*l
  let r (i : Fin D) := Nat.nth Nat.Prime (p+i.val)
  change primorial Q + (∏ i,r i) + 1 ≤ 2^(L+2)
  have qlo : 1 ≤ Q := (Nat.prime_nth_prime k).one_le
  have qhi : Q ≤ (2^l)^2 := (prime_index_quadratic k).trans
    (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) n).le 2)
  have card : (Nat.primesLE Q).card = k+1 := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime k
  have pp : primorial Q ≤ Q^(k+1) := by
    rw [primorial_eq_prod_primesLE,← card,← Finset.prod_const]
    exact Finset.prod_le_prod' fun i hi => (Nat.mem_primesLE.mp hi).1
  have rr : (∏ i,r i) ≤ Q^(k+1) := calc
    _ ≤ ∏ _ : Fin D,Q := Finset.prod_le_prod' fun i _ =>
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by dsimp [k];omega : p+i.val ≤ k)
    _ = Q^D := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by dsimp [k];omega)
  have top : Q^(k+1) ≤ 2^L := calc
    _ ≤ ((2^l)^2)^(k+1) := Nat.pow_le_pow_left qhi _
    _ = _ := by rw [← pow_mul,← pow_mul];dsimp [L];congr 1;ring
  have one : 1 ≤ 2^L := Nat.one_le_pow _ _ (by decide)
  rw [pow_add]
  norm_num
  omega

/-- Before a triple can omit p, the greedy rule has passed over a family of admissible
competitors having arbitrarily many independent prime exponents. -/
private theorem missed_triple_bound (p D : ℕ) (hp : p.Prime) :
    ∃ B : ℕ, 1 ≤ B ∧ B ≤ 2^(2*(p+D+1)*(Nat.log 2 (16*(p+D+1))+1)+2) ∧
    ∀ n t : ℕ, n+2 < t^D →
      ¬p ∣ OMA.S_oeis_a374916.a (n+1)*OMA.S_oeis_a374916.a ((n+1)+1)*OMA.S_oeis_a374916.a ((n+2)+1) →
      OMA.S_oeis_a374916.a ((n+2)+1) ≤ B^(t+1) ∧ ∀ q ∈ (OMA.S_oeis_a374916.a ((n+2)+1)).primeFactors, q<p := by
  let eligible : List ℕ → ℕ → Prop := fun (l : List ℕ) (k : ℕ) => 0<k ∧ k∉l ∧ k.Coprime (l.getD 0 0) ∧ k.Coprime (l.getD 1 0) ∧ IsPrimorial (rad (l.getD 1 0*l.getD 0 0*k))
  let holes : ℕ → ℕ → ℕ → Finset ℕ := fun (i j p : ℕ) => Nat.primesLE p \ (j*i).primeFactors
  let fill : ℕ → ℕ → ℕ → ℕ := fun (i j p : ℕ) => ∏ q ∈ holes i j p, q
  classical
  let r (i : Fin D) := Nat.nth Nat.Prime (p+i.val)
  let Q := Nat.nth Nat.Prime (p+D)
  let B := primorial Q + (∏ i, r i) + 1
  have prime (i) : (r i).Prime := Nat.prime_nth_prime _
  have inj : Function.Injective r := fun i j h => Fin.ext (by
    have e := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    omega)
  have lr (i) : p < r i := by dsimp [r];have := Nat.add_two_le_nth_prime (p+i.val);omega
  have rq (i) : r i ≤ Q := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : p+i.val ≤ p+D)
  have pq : p ≤ Q := by dsimp [Q];have := Nat.add_two_le_nth_prime (p+D);omega
  refine ⟨B,by dsimp [B];omega,marker_budget p D,?_⟩
  intro n t nt miss
  let x := OMA.S_oeis_a374916.a ((n+1)+1)
  let y := OMA.S_oeis_a374916.a (n+1)
  let z := OMA.S_oeis_a374916.a ((n+2)+1)
  have yp : 0 < y := (consecutive_positive n).1
  have xp : 0 < x := (consecutive_positive n).2
  have zp : 0 < z := (consecutive_positive (n+1)).2
  have pairpos := Nat.mul_pos yp xp
  have totpos := Nat.mul_pos pairpos zp
  have below := support_of_absence totpos hp (triple n).2.2 miss
  have sub (q : ℕ) (hq : q ∈ (y*x).primeFactors) : q < p :=
    below q ((Nat.prime_of_mem_primeFactors hq).mem_primeFactors
      ((Nat.dvd_of_mem_primeFactors hq).trans (dvd_mul_right (y*x) z)) totpos.ne')
  have subQ : (y*x).primeFactors ⊆ Nat.primesLE Q := fun q h => Nat.mem_primesLE.mpr
    ⟨(sub q h).le.trans pq,Nat.prime_of_mem_primeFactors h⟩
  let F := fill x y Q
  have fp : 0 < F := fill_pos _ _ _
  have fm (i) : r i ∣ F := by
    apply Nat.dvd_of_mem_primeFactors
    change r i ∈ (fill x y Q).primeFactors
    rw [fill_factors]
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨rq i,prime i⟩,fun h => (lr i).asymm (sub _ h)⟩
  obtain ⟨wi,ws⟩ := prime_power_words fp r prime inj fm (t := t)
  let word (e : Fin D → Fin t) := F*∏ i, (r i)^(e i).val
  let words := Finset.univ.image word
  have card : words.card=t^D := by dsimp [words];rw [Finset.card_image_of_injective _ wi];simp
  have old : (terms n).toFinset.card ≤ n+2 := (List.toFinset_card_le _).trans_eq (by rw [term_list];simp)
  obtain ⟨k,hk,unused⟩ := Finset.not_subset.mp (show ¬words ⊆ (terms n).toFinset from
    fun h => (by have := (Finset.card_le_card h).trans old;omega : False))
  obtain ⟨e,_,eq⟩ := Finset.mem_image.mp hk
  subst k
  obtain ⟨pos,same,upper⟩ := ws e
  have works := fill_works x y Q xp yp subQ
  have elig := transfer xp yp pos fp same works.1 works.2.1 ⟨Q,works.2.2⟩
  have usable : eligible (terms n) (word e) := by
    dsimp only [eligible];rw [(first_two n).1,(first_two n).2]
    exact ⟨pos,fun h => unused (List.mem_toFinset.mpr h),elig⟩
  have cmp := (chosen n).2 usable
  have fb : F ≤ B := (Nat.le_of_dvd (primorial_pos Q) (fill_dvd x y Q)).trans
    (by dsimp [B];omega)
  have rb : (∏ i, r i) ≤ B := by dsimp [B];omega
  refine ⟨cmp.trans (upper.trans ?_),?_⟩
  · rw [pow_succ']
    exact Nat.mul_le_mul fb (Nat.pow_le_pow_left rb t)
  · intro q h
    exact below q ((Nat.prime_of_mem_primeFactors h).mem_primeFactors
      ((Nat.dvd_of_mem_primeFactors h).trans (dvd_mul_left z (y*x))) totpos.ne')

/-- For any fixed prime and for each positive d, the dth power of the number of
triples missing that prime is bounded by a constant times the prefix length. -/
theorem exceptional_triples_all_powers (p d : ℕ) (hp : p.Prime) (hd : 0 < d) :
    ∃ C : ℕ, ∀ N : ℕ,
      (Nat.card {i : Fin N // ¬p ∣ a (i.val+1)*a (i.val+2)*a (i.val+3)})^d ≤ C*(N+2) := by
  classical
  let D := p*d
  have dp : 0 < D := Nat.mul_pos hp.pos hd
  obtain ⟨B,_,_,control⟩ := missed_triple_bound p D hp
  refine ⟨(3*B+1)^D,?_⟩
  intro N
  have ex : ∃ t : ℕ, N+2 < t^D :=
    ⟨N+3,(Nat.lt_succ_self (N+2)).trans_le (Nat.le_self_pow dp.ne' _)⟩
  let t := Nat.find ex
  have high : N+2 < t^D := Nat.find_spec ex
  have tt : 2 ≤ t := by
    by_contra! l
    interval_cases t <;> simp_all [zero_pow dp.ne']
  have low : (t-1)^D ≤ N+2 := le_of_not_gt (Nat.find_min ex (show t-1<t by omega))
  let S := Finset.univ.filter (fun i : Fin N => ¬p ∣ a (i.val+1)*a (i.val+2)*a (i.val+3))
  have result (i : Fin N) (hi : i ∈ S) := control i.val t
    (by have := i.isLt;omega) (Finset.mem_filter.mp hi).2
  have c := smooth_digits (p := p) (T := t+1) (N := N) (b := B)
    (fun i => a (i.val+3)) (fun i j e => Fin.ext (by
      have h : i.val+2=j.val+2 := @stream_injective (i.val+2) (j.val+2) e
      omega)) S (fun i _ => (consecutive_positive (i.val+1)).2)
    (fun i hi => (result i hi).1) (fun i hi => (result i hi).2)
  have one : 1 ≤ t-1 := by omega
  have base : B*(t+1)+1 ≤ (3*B+1)*(t-1) := by
    have h := Nat.mul_le_mul_left B (show t+1 ≤ 3*(t-1) by omega)
    nlinarith
  have bnd : S.card^d ≤ (3*B+1)^D*(N+2) := calc
    _ ≤ ((B*(t+1)+1)^p)^d := Nat.pow_le_pow_left c d
    _ = (B*(t+1)+1)^D := (pow_mul _ _ _).symm
    _ ≤ ((3*B+1)*(t-1))^D := Nat.pow_le_pow_left base D
    _ = (3*B+1)^D*(t-1)^D := mul_pow _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ low
  simpa only [S,Finset.card_filter,Nat.card_eq_fintype_card,Fintype.card_subtype] using bnd

/-- A bound in terms of two binary logarithms. For fixed p its order is at
most (log N · log log N) raised to the number of primes strictly below p. -/
theorem exceptional_triples_logarithmic (p N : ℕ) (hp : p.Prime) :
    let D := Nat.log 2 (N+2)+1
    let k := p+D
    let L := 2*(k+1)*(Nat.log 2 (16*(k+1))+1)
    Nat.card {i : Fin N // ¬p ∣ a (i.val+1)*a (i.val+2)*a (i.val+3)} ≤
      (3*(L+2)+1)^Nat.primeCounting' p := by
  classical
  dsimp only
  let D := Nat.log 2 (N+2)+1
  let k := p+D
  let L := 2*(k+1)*(Nat.log 2 (16*(k+1))+1)
  let S := Finset.univ.filter (fun i : Fin N => ¬p ∣ a (i.val+1)*a (i.val+2)*a (i.val+3))
  obtain ⟨B,_,budget,control⟩ := missed_triple_bound p D hp
  have hB : B ≤ 2^(L+2) := budget
  have high : N+2 < 2^D := Nat.lt_pow_succ_log_self (by decide) _
  have result (i : Fin N) (hi : i ∈ S) := control i.val 2
    (by have := i.isLt;omega) (Finset.mem_filter.mp hi).2
  have inj (i j : Fin N) (h : a (i.val+3)=a (j.val+3)) : i=j := Fin.ext (by
    have e : i.val+2=j.val+2 := @stream_injective (i.val+2) (j.val+2) h
    omega)
  have top (i : Fin N) (h : i ∈ S) : a (i.val+3) ≤ 2^(3*(L+2)) := calc
    _ ≤ B^3 := (result i h).1
    _ ≤ (2^(L+2))^3 := Nat.pow_le_pow_left hB 3
    _ = _ := by rw [←pow_mul,Nat.mul_comm]
  have bnd := bounded_smooth_card (p := p) (fun i : Fin N => a (i.val+3)) (fun _ _ e => inj _ _ e) S
    (fun i _ => (consecutive_positive (i.val+1)).2) top (fun i h => (result i h).2)
  simpa only [S,Finset.card_filter,Nat.card_eq_fintype_card,Fintype.card_subtype] using bnd

private theorem block_tally (p : ℕ) (hp : p.Prime) (h : ℕ) :
    Nat.count (fun n => p ∣ a (n+1)) (3*h) +
      Nat.count (fun j => ¬p ∣ a (3*j+1)*a (3*j+2)*a (3*j+3)) h = h := by
  induction h with
  | zero => simp
  | succ h ih =>
    let k := 3*h
    have h01 (u : p ∣ a (k+1)) (other : p ∣ a (k+2)) := Nat.not_coprime_of_dvd_of_dvd hp.one_lt u other (apart k)
    have h02 (u : p ∣ a (k+1)) (other : p ∣ a (k+3)) := Nat.not_coprime_of_dvd_of_dvd hp.one_lt other u (triple k).1
    have h12 (u : p ∣ a (k+2)) (other : p ∣ a (k+3)) := Nat.not_coprime_of_dvd_of_dvd hp.one_lt other u (triple k).2.1
    change Nat.count _ k + Nat.count _ h = h at ih
    change Nat.count _ (3*(h+1)) + Nat.count _ (h+1) = h+1
    rw [show 3*(h+1)=k+1+1+1 by dsimp [k];omega,Nat.count_succ,Nat.count_succ,Nat.count_succ,Nat.count_succ]
    simp only [hp.dvd_mul] at ih ⊢
    change Nat.count _ k + (if p ∣ a (k+1) then 1 else 0) + (if p ∣ a (k+2) then 1 else 0) +
      (if p ∣ a (k+3) then 1 else 0) + (Nat.count _ h +
      (if ¬((p ∣ a (k+1) ∨ p ∣ a (k+2)) ∨ p ∣ a (k+3)) then 1 else 0)) = h+1
    by_cases x : p ∣ a (k+1) <;> by_cases y : p ∣ a (k+2) <;> by_cases z : p ∣ a (k+3) <;>
      simp_all <;> omega

/-- The count of multiples of p differs from N/3 only through triples missing p
and the final one or two positions in the prefix. -/
theorem prime_count_discrepancy (p N : ℕ) (hp : p.Prime) :
    |3*(Nat.count (fun n => p ∣ a (n+1)) N : ℤ) - N| ≤
      3*(Nat.card {i : Fin N // ¬p ∣ a (i.val+1)*a (i.val+2)*a (i.val+3)} : ℤ)+6 := by
  classical
  let h := N/3
  let P (n : ℕ) := p ∣ a (n+1)
  let Q (j : ℕ) := ¬p ∣ a (3*j+1)*a (3*j+2)*a (3*j+3)
  have bal : Nat.count P (3*h) + Nat.count Q h = h := block_tally p hp h
  have split : N=3*h+(N%3) := by dsimp [h];omega
  have bottom : Nat.count P (3*h) ≤ Nat.count P N := Nat.count_monotone _ (by omega)
  have top : Nat.count P N ≤ Nat.count P (3*h)+2 := by
    calc
      _ = Nat.count P (3*h)+Nat.count (fun i => P (3*h+i)) (N%3) := by
        conv_lhs => rw [split];rw [Nat.count_add]
      _ ≤ _ := Nat.add_le_add_left ((Nat.count_le (p := fun i => P (3*h+i))).trans (by omega : N%3 ≤ 2)) _
  let T := {i : Fin N // ¬p ∣ a (i.val+1)*a (i.val+2)*a (i.val+3)}
  let S := (Finset.range h).filter Q
  let f (j : S) : T := ⟨⟨3*j.val,by have := Finset.mem_range.mp (Finset.mem_filter.mp j.property).1;omega⟩,
    (Finset.mem_filter.mp j.property).2⟩
  have inj : Function.Injective f := by
    intro i j e
    have H : 3*i.val=3*j.val := congrArg (fun z : T => z.val.val) e
    exact Subtype.ext (by omega)
  have le : Nat.count Q h ≤ Nat.card T := by
    rw [Nat.count_eq_card_filter_range]
    change S.card ≤ Nat.card T
    have bound := Nat.card_le_card_of_injective f inj
    rwa [Nat.card_eq_fintype_card (α := ↥S),Fintype.card_coe] at bound
  change |3*(Nat.count P N : ℤ)-N| ≤ 3*(Nat.card T : ℤ)+6
  apply abs_le.mpr
  constructor <;> omega

/-- If any prime up to p changes its divisibility pattern after three positions,
at least one of the two overlapping triples misses p. Thus the same exceptional
triples control all the primes up to the cutoff simultaneously. -/
private theorem phase_change_requires_gap (n p q : ℕ) (hp : p.Prime) (hq : q.Prime) (qp : q ≤ p)
    (changePhase : ¬(q ∣ a (n+1) ↔ q ∣ a (n+4))) :
    ¬p ∣ a (n+1)*a (n+2)*a (n+3) ∨ ¬p ∣ a (n+2)*a (n+3)*a (n+4) := by
  by_contra! both
  have lower (j : ℕ) (h : p ∣ a (j+1)*a (j+2)*a (j+3)) :
      q ∣ a (j+1)*a (j+2)*a (j+3) := by
    by_contra miss
    have pos := Nat.mul_pos (Nat.mul_pos (consecutive_positive j).1 (consecutive_positive j).2)
      (consecutive_positive (j+1)).2
    have small := support_of_absence pos hq (triple j).2.2 miss p (hp.mem_primeFactors h pos.ne')
    omega
  have left := lower n both.1
  have right := lower (n+1) both.2
  have c₀₁ (u : q ∣ a (n+1)) (v : q ∣ a (n+2)) : False :=
    Nat.not_coprime_of_dvd_of_dvd hq.one_lt u v (apart n)
  have c₀₂ (u : q ∣ a (n+1)) (v : q ∣ a (n+3)) : False :=
    Nat.not_coprime_of_dvd_of_dvd hq.one_lt v u (triple n).1
  have c₁₃ (u : q ∣ a (n+4)) (v : q ∣ a (n+2)) : False :=
    Nat.not_coprime_of_dvd_of_dvd hq.one_lt u v (triple (n+1)).1
  have c₂₃ (u : q ∣ a (n+4)) (v : q ∣ a (n+3)) : False :=
    Nat.not_coprime_of_dvd_of_dvd hq.one_lt u v (triple (n+1)).2.1
  change q ∣ a (n+2)*a (n+3)*a (n+4) at right
  simp only [hq.dvd_mul] at left right
  tauto

/-- Counts every index at which *any* of the primes up to p breaks its
three-step repetition. There are at most two such indices per missed triple. -/
theorem simultaneous_three_step_defects (p N : ℕ) (hp : p.Prime) :
    Nat.card {i : Fin N // ∃ q : ℕ, q.Prime ∧ q ≤ p ∧ ¬(q ∣ a (i.val+1) ↔ q ∣ a (i.val+4))} ≤
      2*Nat.card {j : Fin (N+1) // ¬p ∣ a (j.val+1)*a (j.val+2)*a (j.val+3)} := by
  classical
  let S := {i : Fin N // ∃ q : ℕ, q.Prime ∧ q ≤ p ∧ ¬(q ∣ a (i.val+1) ↔ q ∣ a (i.val+4))}
  let miss (i : ℕ) := ¬p ∣ a (i+1)*a (i+2)*a (i+3)
  let T := {j : Fin (N+1) // miss j.val}
  have gap (i : S) : miss i.val.val ∨ miss (i.val.val+1) := by
    obtain ⟨q,hq,le,h⟩ := i.property
    exact phase_change_requires_gap _ _ _ hp hq le h
  let f (i : S) : Bool × T := if h : miss i.val.val
    then (true,⟨⟨i.val.val,by have := i.val.isLt;omega⟩,h⟩)
    else (false,⟨⟨i.val.val+1,by have := i.val.isLt;omega⟩,(gap i).resolve_left h⟩)
  have inj : Function.Injective f := by
    intro i j eq
    apply Subtype.ext
    apply Fin.ext
    have tag := congrArg Prod.fst eq
    have ix := congrArg (fun z : Bool × T => z.2.val.val) eq
    by_cases u : miss i.val.val <;> by_cases v : miss j.val.val <;>
      simp [f,u,v] at tag ix <;> omega
  change Nat.card S ≤ 2*Nat.card T
  simpa only [Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool] using Nat.card_le_card_of_injective f inj

open Filter Topology in
/-- Every fixed prime divides a set of terms of natural density one third. -/
theorem prime_frequency (p : ℕ) (hp : p.Prime) :
    Tendsto (fun N : ℕ => (Nat.count (fun n => p ∣ a (n+1)) N : ℝ)/N)
      atTop (𝓝 (1/3 : ℝ)) := by
  let bad (N : ℕ) := Nat.card {i : Fin N // ¬p ∣ a (i.val+1)*a (i.val+2)*a (i.val+3)}
  obtain ⟨C,rate⟩ := exceptional_triples_all_powers p 2 hp (by decide)
  have van : Tendsto (fun N : ℕ => (bad N : ℝ)/N) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      exact Eventually.of_forall fun _ => lt_of_lt_of_le hl (by positivity)
    · intro ε hε
      have zero : Tendsto (fun N : ℕ => (3*(C:ℝ))/N) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      filter_upwards [zero.eventually_lt_const (sq_pos_of_pos hε),eventually_ge_atTop 1] with N z large
      have np : 0 < (N:ℝ) := by exact_mod_cast large
      have r : (bad N : ℝ)^2 ≤ (C:ℝ)*((N:ℝ)+2) := by exact_mod_cast rate N
      have big : (1:ℝ) ≤ N := by exact_mod_cast large
      have r' : (bad N : ℝ)^2 ≤ (3*(C:ℝ))*N :=
        r.trans (by nlinarith [mul_le_mul_of_nonneg_left big (show 0≤(C:ℝ) by positivity)])
      have sq : ((bad N : ℝ)/N)^2 ≤ 3*C/N := by
        rw [div_pow,div_le_div_iff₀ (by positivity) np]
        nlinarith [mul_le_mul_of_nonneg_right r' np.le]
      nlinarith [sq.trans_lt z,div_nonneg (show (0:ℝ)≤bad N by positivity) np.le]
  have err : Tendsto (fun N : ℕ => 3*((bad N:ℝ)/N)+6/N) atTop (𝓝 0) := by
    simpa using (van.const_mul 3).add (show Tendsto (fun N : ℕ => (6:ℝ)/N) atTop (𝓝 0)
      from tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [err.eventually_lt_const (show 0 < 3*ε by positivity),eventually_ge_atTop 1] with N bound large
  have np : 0 < (N:ℝ) := by exact_mod_cast large
  let w := Nat.count (fun n => p ∣ a (n+1)) N
  have disc : |3*(w:ℝ)-N| ≤ 3*(bad N:ℝ)+6 := by exact_mod_cast prime_count_discrepancy p N hp
  have er : |3*(w:ℝ)-N|/N < 3*ε := lt_of_le_of_lt (div_le_div_of_nonneg_right disc np.le)
    (by rwa [add_div,mul_div_assoc])
  rw [Real.dist_eq]
  change |(w:ℝ)/N - 1/3| < ε
  rw [show (w:ℝ)/N - 1/3=(3*w-N)/(3*(N:ℝ)) by field_simp,abs_div,abs_of_pos (show 0 < 3*(N:ℝ) by positivity)]
  apply (div_lt_iff₀ (by positivity)).mpr
  have := (div_lt_iff₀ np).mp er
  nlinarith

end PrimorialTriples

namespace OMA.R_oeis_a374916_R1
open OMA.S_oeis_a374916 PrimorialTriples

private theorem rad_pos (x : ℕ) : 0<rad x := Finset.prod_pos (fun _ h => (Nat.prime_of_mem_primeFactors h).pos)
private theorem rad_factors (x : ℕ) : (rad x).primeFactors = x.primeFactors := Nat.primeFactors_prod_primeFactors x
private theorem first_one : a 1=1 := rfl

private theorem lift_member {x : ℕ} (hx : 0<x) (mod : x%30∈residues)
    (claim : type_of% @OMA.S_oeis_a374916.main) : ∃ j, 2≤j ∧ a j=x := by
  obtain ⟨j,hj,eq⟩ := claim.2.2 (show x ∈ {m : ℕ | m = 1 ∨ 0 < m ∧ m%30∈residues} from Or.inr ⟨hx,mod⟩)
  have ne : j≠1 := by intro h;subst j;rw [first_one] at eq;rw [←eq] at mod;exact (by decide : ¬1%30∈residues) mod
  exact ⟨j,by change 1≤j at hj;omega,eq⟩

/-- Each admissible prime support makes a first appearance at its squarefree representative. -/
def H1 : Prop := ∀ x : ℕ, 0<x → x%30∈residues → ∃ j : ℕ, 2≤j ∧ a j = rad x

/-- Among terms in each support class that already occurs, the values are unbounded. -/
def H2 : Prop := ∀ i B : ℕ, 2 ≤ i → ∃ j : ℕ, 2≤j ∧ B<a j ∧ (a j).primeFactors=(a i).primeFactors

theorem necessary (claim : type_of% @OMA.S_oeis_a374916.main) : H1 ∧ H2 := by
  constructor
  · intro x hx mod
    exact lift_member (rad_pos x) ((classes_unchanged (rad_pos x) hx (rad_factors x)).mpr mod) claim
  · intro i B hi
    have H := maps_catalogue (show 1 ≤ i by omega)
    have ne : a i≠1 := fun eq => (by omega : i≠1) (catalogue_injective (show 1 ≤ i by omega) (show 1≤1 by decide) (eq.trans first_one.symm))
    obtain ⟨pos,res⟩ := H.resolve_left ne
    let y := (a i)^(B+1)
    have same : y.primeFactors=(a i).primeFactors := Nat.primeFactors_pow_succ _ _
    have yp : 0<y := pow_pos pos _
    obtain ⟨j,hj,eq⟩ := lift_member yp ((classes_unchanged yp pos same).mpr res) claim
    have larger : B<y := calc
      B < B+1 := by omega
      _ < 2^(B+1) := (B+1).lt_two_pow_self
      _ ≤ _ := Nat.pow_le_pow_left (by omega : 2≤a i) _
    exact ⟨j,hj,eq ▸ larger,eq ▸ same⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a374916.main := by
  intro h1 h2
  refine ⟨maps_catalogue,catalogue_injective,?_⟩
  intro x hx
  rcases hx with eq|⟨xp,mod⟩
  · exact ⟨1,by decide,first_one.trans eq.symm⟩
  · obtain ⟨i,hi,eq⟩ := h1 x xp mod
    obtain ⟨j,hj,gt,same⟩ := h2 i x hi
    rw [eq,rad_factors] at same
    obtain ⟨k,hk,_,hit⟩ := catalogue_earlier j x (by omega) xp gt same.symm
    exact ⟨k,hk,hit⟩

end OMA.R_oeis_a374916_R1

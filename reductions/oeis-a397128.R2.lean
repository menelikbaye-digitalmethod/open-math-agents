import OMAStatements.S_oeis_a397128

/-!
# Finite-prefix completion and prime-factor supports in De Vlieger's A397128

The allowed integers are positive, neither squarefree nor powerful.
Each prime must occur in runs of exactly two consecutive multiples.
Michael De Vlieger asks whether the lexicographically first valid sequence
contains every allowed integer. See https://oeis.org/A397128.

Every finite prefix of every valid sequence extends to a genuine
permutation of all allowed integers, retaining the run condition. To
close a prefix, keep the primes that divide both its last entry and
the next entry of the original sequence. Multiply their product by
u²v for two fresh primes, then append u³v. This finishes the outstanding
runs and leaves a coprime boundary. Subsequently insert each missing
target in a pair with a larger entry having exactly its prime divisors;
pairs involving fresh primes separate successive target pairs. This
constructs a full permutation after any prescribed finite prefix.

For an unused eligible next value, checking the prime divisors of the
last two entries suffices. A prime starting a run must divide the new
value, and a prime completing its pair must not divide it. Every
locally admissible choice extends to a full permutation. This proves
the local greedy rule used in De Vlieger's OEIS program.
An entire prime-support class is covered exactly when these local
conditions admit a member at arbitrarily late steps.

In the lexicographically first sequence, values with any given set of
prime divisors occur in increasing order with no gaps. Swapping two
eligible values with identical prime divisors changes no divisibility
run. An otherwise missing smaller value would therefore contradict
lexicographic minimality. The position rank within a fixed support
equals the count of smaller eligible integers with that same support.
The first entry with a given support equals its least prime times the
product of all primes in the support. Every finite set of at least
two primes is the support of an eligible integer.

Consequently the conjecture is equivalent to unbounded occurrences of
each exact prime support. It is also equivalent to the existence of a
lexicographic minimum among valid permutations, since such permutations
approximate every valid sequence on every finite prefix.

The earlier project reduction by @perturbedmuffin separates existence
of a least valid sequence and its coverage, https://github.com/lefttosolve2/open-math-agents/pull/121502.
Its PR description reports a checked existence proof. We include an
independent coordinatewise minimum construction, and do not count that
existence assertion as new.
-/

namespace ParallelPrimeRuns
open OMA.S_oeis_a397128 Nat Finset
open scoped Classical

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4500000 in
theorem prefix_and_support :
    (∀a:ℕ→ℕ,Valid a → ∀K z:ℕ,(∃g:ℕ→ℕ,Valid g ∧ Set.range g={m|S m} ∧ g K=z ∧ ∀j< K,g j=a j) ↔ S z ∧ (∀j< K,a j≠z) ∧ (∀p:ℕ,p.Prime → 0< K → p∣a (K-1) → (p∣z ↔ K=1 ∨ ¬p∣a (K-2)))) ∧
    (∀a:ℕ→ℕ,IsLexLeast a → ∀K z:ℕ,S z → (∀j< K,a j≠z) → (∀p:ℕ,p.Prime → 0< K → p∣a (K-1) → (p∣z ↔ K=1 ∨ ¬p∣a (K-2))) → a K≤ z) ∧
    (∀a:ℕ→ℕ,IsLexLeast a → ∀m:ℕ,S m → ((∀x:ℕ,S x → x.primeFactors=m.primeFactors → ∃i,a i=x) ↔ (∀N:ℕ,∃K:ℕ,N< K ∧ (∀p:ℕ,p.Prime → 0< K → p∣a (K-1) → (p∣m ↔ K=1 ∨ ¬p∣a (K-2)))))) ∧
    ((type_of% @OMA.S_oeis_a397128.main) ↔ (∀a:ℕ→ℕ,IsLexLeast a → ∀m:ℕ,S m → ∀N:ℕ,∃K:ℕ,N< K ∧ (∀p:ℕ,p.Prime → 0< K → p∣a (K-1) → (p∣m ↔ K=1 ∨ ¬p∣a (K-2))))) ∧
    (∀a:ℕ→ℕ,IsLexLeast a → ∀i m:ℕ,S m → (∀p:ℕ,p.Prime → (p∣m ↔ p∣a i)) → m< a i → ∃j< i,a j=m) ∧
    (∀a:ℕ→ℕ,IsLexLeast a → ∀i:ℕ,((range i).filter (fun j => (a j).primeFactors=(a i).primeFactors)).card = ((range (a i)).filter (fun x => S x ∧ x.primeFactors=(a i).primeFactors)).card) ∧
    (∀T:Finset ℕ,(∃m:ℕ,S m ∧ m.primeFactors=T) ↔ 2≤ T.card ∧ ∀p∈T,p.Prime) ∧
    (∀a:ℕ→ℕ,IsLexLeast a → ∀i u:ℕ,u∈(a i).primeFactors → (∀p∈(a i).primeFactors,u≤ p) → (∀j< i,(a j).primeFactors≠(a i).primeFactors) → a i=u*(a i).primeFactors.prod id) ∧
    (∃a:ℕ→ℕ,Valid a ∧ Set.range a={m|S m}) ∧
    (∀a:ℕ→ℕ,Valid a → ∀K:ℕ,∃g:ℕ→ℕ,Valid g ∧ Set.range g={m|S m} ∧ ∀j< K,g j=a j) ∧
    (∃a:ℕ→ℕ,IsLexLeast a) ∧
    (∀a:ℕ→ℕ,IsLexLeast a → ∀m:ℕ,S m → ((∀x:ℕ,S x → x.primeFactors=m.primeFactors → ∃i,a i=x) ↔ (∀B:ℕ,∃i:ℕ,B< a i ∧ (a i).primeFactors=m.primeFactors))) ∧
    ((type_of% @OMA.S_oeis_a397128.main) ↔ (∃a:ℕ→ℕ,Valid a ∧ Set.range a={m|S m} ∧ ∀b:ℕ→ℕ,Valid b → Set.range b={m|S m} → b=a ∨ ∃i,(∀j< i,a j=b j) ∧ a i< b i)) ∧
    ((type_of% @OMA.S_oeis_a397128.main) ↔ (∀a:ℕ→ℕ,IsLexLeast a → ∀T:Finset ℕ,T.card=2 → (∀p∈T,p.Prime) → ∀B:ℕ,∃i:ℕ,B< a i ∧ (a i).primeFactors=T) ∧ (∀a:ℕ→ℕ,IsLexLeast a → ∀T:Finset ℕ,3≤ T.card → (∀p∈T,p.Prime) → ∀B:ℕ,∃i:ℕ,B< a i ∧ (a i).primeFactors=T)) := by
  let same (x y:ℕ) : Prop := ∀p:ℕ,p.Prime → (p∣x ↔ p∣y)

  have support_iff {x y:ℕ} (hx:0< x) (hy:0< y) :
      x.primeFactors=y.primeFactors ↔ same x y := by
    constructor
    · intro eq p hp
      have : p∈x.primeFactors ↔ p∈y.primeFactors := by rw [eq]
      simpa [Nat.mem_primeFactors,hp,hx.ne',hy.ne'] using this
    · intro h;ext p
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp,hd,_⟩;exact ⟨hp,(h p hp).mp hd,hy.ne'⟩
      · rintro ⟨hp,hd,_⟩;exact ⟨hp,(h p hp).mpr hd,hx.ne'⟩

  have rigid (a:ℕ→ℕ) (least:IsLexLeast a) (i m:ℕ) (hm:S m) (rel:same m (a i)) (lt:m< a i) :
      ∃j< i,a j=m := by
    classical
    obtain ⟨valid,minimum⟩ := least
    obtain ⟨inj,spec,runs⟩ := valid
    by_contra! absent
    let perm := Equiv.swap (a i) m
    let b (j:ℕ) := perm (a j)
    have diff (j:ℕ) (hi:a j≠a i) (hm':a j≠m) : b j=a j := Equiv.swap_apply_of_ne_of_ne hi hm'
    have send (j:ℕ) : S (b j) ∧ same (b j) (a j) := by
      by_cases hi:a j=a i
      · have e : b j=m := by simp [b,perm,hi]
        exact ⟨e ▸ hm,by rw [e,hi];exact rel⟩
      by_cases h:a j=m
      · have e : b j=a i := by simp [b,perm,h]
        refine ⟨e ▸ (spec i),?_⟩
        rw [e,h];exact fun p hp => (rel p hp).symm
      · rw [diff j hi h]
        exact ⟨spec j,fun _ _ => Iff.rfl⟩
    have vb : Valid b := by
      refine ⟨perm.injective.comp inj,fun j => (send j).1,?_⟩
      intro p hp j hit begin
      have loc (t:ℕ) := (send t).2 p hp
      obtain ⟨yes,no⟩ := runs p hp j ((loc j).mp hit) (begin.imp_right (fun h q => h ((loc _).mpr q)))
      exact ⟨(loc _).mpr yes,fun h => no ((loc _).mp h)⟩
    have start : b i=m := by simp [b,perm]
    have unchanged (j:ℕ) (hj:j< i) : b j=a j := diff j (fun eq => (Nat.ne_of_lt hj) (inj eq)) (absent j hj)
    rcases minimum b vb with eq|⟨k,pr,smaller⟩
    · have := congrFun eq i;omega
    · rcases lt_trichotomy k i with h|h|h
      · rw [unchanged k h] at smaller;omega
      · subst k;omega
      · have := pr i h;omega

  have fibre_strict (a:ℕ→ℕ) (h:IsLexLeast a) {i j:ℕ} (ij:i< j) (rel:same (a j) (a i)) : a i< a j := by
    by_contra! le
    have different : a i≠a j := fun eq => ij.ne (h.1.1 eq)
    obtain ⟨t,ti,eq⟩ := rigid a h i (a j) (h.1.2.1 j) rel (by omega)
    have := h.1.1 eq;omega

  have fibre_rank (a:ℕ→ℕ) (h:IsLexLeast a) (i:ℕ) :
      ((range i).filter (fun j => (a j).primeFactors=(a i).primeFactors)).card =
      ((range (a i)).filter (fun x => S x ∧ x.primeFactors=(a i).primeFactors)).card := by
    classical
    let earlier := (range i).filter (fun j => (a j).primeFactors=(a i).primeFactors)
    let lower := (range (a i)).filter (fun x => S x ∧ x.primeFactors=(a i).primeFactors)
    have eq : earlier.image a=lower := by
      ext x
      constructor
      · intro hx;obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        obtain ⟨ji,sup⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨mem_range.mpr (fibre_strict a h (mem_range.mp ji)
          (fun p hp => ((support_iff (h.1.2.1 j).1 (h.1.2.1 i).1).mp sup p hp).symm)),h.1.2.1 j,sup⟩
      · intro hx
        obtain ⟨low,ok,sup⟩ := mem_filter.mp hx
        obtain ⟨j,ji,eq⟩ := rigid a h i x ok ((support_iff ok.1 (h.1.2.1 i).1).mp sup) (mem_range.mp low)
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr ji,by rwa [eq]⟩,eq⟩
    change earlier.card=lower.card
    rw [←eq,Finset.card_image_of_injective _ h.1.1]

  have boost {m:ℕ} (hm:S m) (B:ℕ) : ∃w:ℕ,B< w ∧ S w ∧ same w m := by
    obtain ⟨mp,notfree,notpower⟩ := hm
    rw [Nat.squarefree_iff_prime_squarefree] at notfree
    push Not at notfree notpower
    obtain ⟨p,hp,psq⟩ := notfree
    obtain ⟨q,hq,qd,qn⟩ := notpower
    have pq : q≠p := by intro eq;subst q;exact qn (by simpa [pow_two] using psq)
    have pd : p∣m := (dvd_mul_right p p).trans psq
    have cop : Nat.Coprime (q^2) (p^B) := ((Nat.coprime_primes hq hp).mpr pq).pow 2 B
    refine ⟨m*p^B,?_,⟨Nat.mul_pos mp (pow_pos hp.pos _),?_,?_⟩,?_⟩
    · have big : B< p^B := Nat.lt_pow_self hp.one_lt
      nlinarith
    · intro square
      exact (Nat.squarefree_iff_prime_squarefree.mp square p hp) (dvd_mul_of_dvd_left psq _)
    · intro powerful
      exact qn (cop.dvd_of_dvd_mul_right (powerful q hq (dvd_mul_of_dvd_left qd _)))
    · intro r hr
      constructor
      · intro e
        rcases hr.dvd_mul.mp e with h|h
        · exact h
        · exact (hr.dvd_of_dvd_pow h).trans pd
      · exact fun h => dvd_mul_of_dvd_left h _

  have pair_ok {u v e:ℕ} (hu:u.Prime) (hv:v.Prime) (uv:u≠v) (he:2≤ e) : S (u^e*v) := by
    refine ⟨Nat.mul_pos (pow_pos hu.pos _) hv.pos,?_,?_⟩
    · intro square
      apply (Nat.squarefree_iff_prime_squarefree.mp square u hu)
      rw [←pow_two]
      exact dvd_mul_of_dvd_left (pow_dvd_pow u he) _
    · intro powerful
      have bad := powerful v hv (dvd_mul_left v (u^e))
      rw [pow_two,mul_comm (u^e) v] at bad
      have vd := Nat.dvd_of_mul_dvd_mul_left hv.pos bad
      exact uv ((Nat.prime_dvd_prime_iff_eq hv hu).mp (hv.dvd_of_dvd_pow vd)).symm

  have pair_support {u v r e:ℕ} (hu:u.Prime) (hv:v.Prime) (hr:r.Prime) (pos:0< e) :
      r∣u^e*v ↔ r=u ∨ r=v := by
    rw [hr.dvd_mul]
    constructor
    · rintro (h|h)
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hu).mp (hr.dvd_of_dvd_pow h))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hr hv).mp h)
    · rintro (rfl|rfl)
      · exact Or.inl (dvd_pow_self _ pos.ne')
      · exact Or.inr dvd_rfl

  have at_least_two {m:ℕ} (hm:S m) : 2≤ m.primeFactors.card := by
    obtain ⟨mp,sq,power⟩ := hm
    rw [Nat.squarefree_iff_prime_squarefree] at sq
    push Not at sq power
    obtain ⟨p,hp,hp2⟩ := sq
    obtain ⟨q,hq,qd,qn⟩ := power
    apply Finset.one_lt_card.mpr
    refine ⟨p,Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_right p p).trans hp2,mp.ne'⟩,
      q,Nat.mem_primeFactors.mpr ⟨hq,qd,mp.ne'⟩,?_⟩
    intro e;subst q;exact qn (by simpa [pow_two] using hp2)

  have explicit_value (T:Finset ℕ) (size:2≤ T.card) (primes:∀p∈T,p.Prime) {u:ℕ} (hu:u∈T) :
      S (u*T.prod id) ∧ (u*T.prod id).primeFactors=T := by
    classical
    have pu:=primes u hu
    have prodpos : 0< T.prod id := Finset.prod_pos (fun p hp => (primes p hp).pos)
    have mpos : 0< u*T.prod id := Nat.mul_pos pu.pos prodpos
    have ps (p:ℕ) (hp:p.Prime) : p∣T.prod id ↔ p∈T := by
      constructor
      · intro h;obtain ⟨q,hq,div⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
        rwa [(Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp div]
      · exact fun h => Finset.dvd_prod_of_mem id h
    have extra : ∃v∈T,v≠u := by
      obtain ⟨j,hj,k,hk,ne⟩ := Finset.one_lt_card.mp size
      by_cases e:j=u
      · exact ⟨k,hk,by omega⟩
      · exact ⟨j,hj,e⟩
    obtain ⟨v,hv,vu⟩ := extra
    have pv:=primes v hv
    refine ⟨⟨mpos,?_,?_⟩,?_⟩
    · intro sq
      exact (Nat.squarefree_iff_prime_squarefree.mp sq u pu) (Nat.mul_dvd_mul_left u ((ps u pu).mpr hu))
    · intro power
      have bad := power v pv (dvd_mul_of_dvd_right ((ps v pv).mpr hv) u)
      have prod_e := T.mul_prod_erase id hv
      change v*(T.erase v).prod id=T.prod id at prod_e
      have form : u*T.prod id=v*(u*(T.erase v).prod id) := by rw [←prod_e];ring
      rw [form,pow_two] at bad
      have dv := Nat.dvd_of_mul_dvd_mul_left pv.pos bad
      rcases pv.dvd_mul.mp dv with du|rest
      · exact vu ((Nat.prime_dvd_prime_iff_eq pv pu).mp du)
      · obtain ⟨q,hq,d⟩ := (pv.prime.dvd_finsetProd_iff id).mp rest
        have eq := (Nat.prime_dvd_prime_iff_eq pv (primes q (mem_erase.mp hq).2)).mp d
        exact (mem_erase.mp hq).1 eq.symm
    · ext p
      constructor
      · intro h
        obtain ⟨hp,d,_⟩ := Nat.mem_primeFactors.mp h
        rcases hp.dvd_mul.mp d with du|rest
        · rwa [(Nat.prime_dvd_prime_iff_eq hp pu).mp du]
        · exact (ps p hp).mp rest
      · intro h
        exact Nat.mem_primeFactors.mpr ⟨primes p h,dvd_mul_of_dvd_right ((ps p (primes p h)).mpr h) u,mpos.ne'⟩

  have minimum_bound {m u:ℕ} (hm:S m) (minimum:∀p∈m.primeFactors,u≤ p) : u*m.primeFactors.prod id≤ m := by
    classical
    let T:=m.primeFactors
    obtain ⟨mp,notfree,_⟩ := hm
    rw [Nat.squarefree_iff_prime_squarefree] at notfree;push Not at notfree
    obtain ⟨p,hp,sq⟩ := notfree
    have inT : p∈T := Nat.mem_primeFactors.mpr ⟨hp,(dvd_mul_right p p).trans sq,mp.ne'⟩
    obtain ⟨k,eq⟩ := sq
    have kp:0< k := by
      by_contra! z
      have h:k=0 := by omega
      rw [h,Nat.mul_zero] at eq
      omega
    have sub : T.erase p⊆k.primeFactors := by
      intro q hq
      obtain ⟨diff,h⟩ := mem_erase.mp hq
      obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp h
      rw [eq] at div
      rcases prime.dvd_mul.mp div with left|right
      · rcases prime.dvd_mul.mp left with e|e <;> exact (diff ((Nat.prime_dvd_prime_iff_eq prime hp).mp e)).elim
      · exact Nat.mem_primeFactors.mpr ⟨prime,right,kp.ne'⟩
    have divides : (T.erase p).prod id∣k :=
      (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd k)
    obtain ⟨z,hz⟩ := divides
    have prod_e := T.mul_prod_erase id inT
    change p*(T.erase p).prod id=T.prod id at prod_e
    have divisor : p*T.prod id∣m := ⟨z,by rw [eq,hz,←prod_e];ring⟩
    exact (Nat.mul_le_mul_right _ (minimum p inT)).trans (Nat.le_of_dvd mp divisor)

  have first_value (a:ℕ→ℕ) (least:IsLexLeast a) (i u:ℕ) (inT:u∈(a i).primeFactors)
      (minimum:∀p∈(a i).primeFactors,u≤ p)
      (first:∀j< i,(a j).primeFactors≠(a i).primeFactors) : a i=u*(a i).primeFactors.prod id := by
    let T:=(a i).primeFactors
    have ok:=least.1.2.1 i
    obtain ⟨candidate,equiv⟩ := explicit_value T (at_least_two ok) (fun _ hp => Nat.prime_of_mem_primeFactors hp) inT
    have le := minimum_bound ok minimum
    by_contra ne
    change a i≠u*T.prod id at ne
    have lt : u*T.prod id< a i := lt_of_le_of_ne le ne.symm
    obtain ⟨j,ji,sameval⟩ := rigid a least i _ candidate ((support_iff candidate.1 ok.1).mp equiv) lt
    exact first j ji (by rw [sameval];exact equiv)

  have all_supports (T:Finset ℕ) :
      (∃m:ℕ,S m ∧ m.primeFactors=T) ↔ 2≤ T.card ∧ ∀p∈T,p.Prime := by
    constructor
    · rintro ⟨m,hm,rfl⟩
      exact ⟨at_least_two hm,fun _ h => Nat.prime_of_mem_primeFactors h⟩
    · rintro ⟨size,primes⟩
      obtain ⟨u,hu⟩ := Finset.card_pos.mp (by omega : 0< T.card)
      exact ⟨u*T.prod id,explicit_value T size primes hu⟩

  let block (U:Finset ℕ) (m:ℕ) (b:ℕ→ℕ) : Prop :=
    (∀j<4,S (b j) ∧ b j∉U) ∧
    (∀i<4,∀j<4,b i=b j → i=j) ∧
    same (b 0) (b 1) ∧ same (b 2) (b 3) ∧
    (b 0).Coprime (b 2) ∧ (∀x∈U,0< x → x.Coprime (b 0)) ∧
    (S m → m∉U → b 2=m)

  have make_block (U:Finset ℕ) (m:ℕ) : ∃b:ℕ→ℕ,block U m b := by
    classical
    let M := U.sup id
    have cap (x:ℕ) (hx:x∈U) : x≤ M := Finset.le_sup (f:=id) hx
    obtain ⟨z,sz,zu,target⟩ : ∃z:ℕ,S z ∧ z∉U ∧ (S m → m∉U → z=m) := by
      by_cases desired:S m ∧ m∉U
      · exact ⟨m,desired.1,desired.2,fun _ _ => rfl⟩
      · have twelve : S 12 := pair_ok (u:=2) (v:=3) (e:=2) (by decide) (by decide) (by decide) le_rfl
        obtain ⟨z,big,ok,_⟩ := boost twelve M
        exact ⟨z,ok,fun hz => big.not_ge (cap z hz),fun sm mu => (desired ⟨sm,mu⟩).elim⟩
    obtain ⟨w,large,sw,ws⟩ := boost sz (max M z)
    obtain ⟨u,hu,pu⟩ := Nat.exists_infinite_primes (w+1)
    obtain ⟨v,hv,pv⟩ := Nat.exists_infinite_primes (u+1)
    have uw : w< u := by omega
    have uv : u< v := by omega
    have wM : M< w := lt_of_le_of_lt (le_max_left _ _) large
    have zw : z< w := lt_of_le_of_lt (le_max_right _ _) large
    let X := u^2*v
    let Y := u^3*v
    have ux : u≤ X := by
      apply le_trans (show u≤ u^2 by nlinarith [pu.two_le])
      exact Nat.le_mul_of_pos_right _ pv.pos
    have xy : X< Y := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right pu.one_lt (by decide : 2<3)) pv.pos
    have sx : S X := pair_ok pu pv uv.ne (by decide)
    have sy : S Y := pair_ok pu pv uv.ne (by decide)
    have rel : same X Y := by
      intro r hr
      exact (pair_support pu pv hr (by decide : 0<2)).trans (pair_support pu pv hr (by decide : 0<3)).symm
    have cp (t:ℕ) (ht:0< t) (tu:t< u) : t.Coprime X := by
      apply Nat.coprime_of_dvd
      intro r hr rt rx
      have rle := Nat.le_of_dvd ht rt
      rcases (pair_support pu pv hr (by decide : 0<2)).mp rx with h|h <;> omega
    let b (j:ℕ) := if j=0 then X else if j=1 then Y else if j=2 then z else w
    refine ⟨b,?_,?_,rel,fun p hp => (ws p hp).symm,(cp z sz.1 (by omega)).symm,?_,target⟩
    · intro j hj
      have xu:X∉U := fun h => (show M< X by omega).not_ge (cap X h)
      have yu:Y∉U := fun h => (show M< Y by omega).not_ge (cap Y h)
      have wu:w∉U := fun h => wM.not_ge (cap w h)
      interval_cases j <;> simp [b,sx,sy,sz,sw,xu,yu,zu,wu]
    · intro i hi j hj eq
      interval_cases i <;> interval_cases j <;> simp [b] at eq ⊢ <;> omega
    · intro x hx hp;exact cp x hp (by have h:=cap x hx;omega)

  have tail_completion (F:Finset ℕ) :
      ∃a:ℕ→ℕ,Valid a ∧ Set.range a={m|S m ∧ m∉F} ∧
        ∀x∈F,0< x → x.Coprime (a 0) := by
    classical
    let pick (U:Finset ℕ) (n:ℕ) := Classical.choose (make_block U n)
    have good (U:Finset ℕ) (n:ℕ) : block U n (pick U n) := Classical.choose_spec (make_block U n)
    let history : ℕ→Finset ℕ := Nat.rec F (fun n U => U∪(range 4).image (pick U n))
    let row (n:ℕ) := pick (history n) n
    let a (j:ℕ) := row (j/4) (j%4)
    have grow (n:ℕ) : history n⊆history (n+1) := Finset.subset_union_left
    have mono : Monotone history := monotone_nat_of_le_succ grow
    have atpos (n r:ℕ) (hr:r<4) : a (4*n+r)=row n r := by
      dsimp only [a]
      rw [show (4*n+r)/4=n by omega,show (4*n+r)%4=r by omega]
    have indexed (n:ℕ) : ∀x∈history n,x∉F → ∃j<4*n,a j=x := by
      induction n with
      | zero => simp [history]
      | succ n ih =>
        intro x hx outside
        change x∈history n∪(range 4).image (row n) at hx
        rcases mem_union.mp hx with old|new
        · obtain ⟨j,hj,e⟩ := ih x old outside
          exact ⟨j,by omega,e⟩
        · obtain ⟨r,h,e⟩ := mem_image.mp new
          have hr:=mem_range.mp h
          exact ⟨4*n+r,by omega,(atpos n r hr).trans e⟩
    have insert (j n:ℕ) (h:j/4< n) : a j∈history n := by
      apply mono (show j/4+1≤ n by omega)
      apply mem_union_right
      exact mem_image.mpr ⟨j%4,mem_range.mpr (by omega),rfl⟩
    have row_good (i:ℕ) := good (history i) i
    have nok (j:ℕ) : S (a j) := ((row_good (j/4)).1 (j%4) (by omega)).1
    have fresh (j:ℕ) : a j∉history (j/4) := ((row_good (j/4)).1 (j%4) (by omega)).2
    have inj : Function.Injective a := by
      intro i j eq
      rcases lt_trichotomy (i/4) (j/4) with h|h|h
      · exact (fresh j (eq ▸ insert i (j/4) h)).elim
      · have sameval : row (j/4) (i%4)=row (j/4) (j%4) := by
          dsimp only [a] at eq
          rwa [h] at eq
        have := (row_good (j/4)).2.1 (i%4) (by omega) (j%4) (by omega) sameval
        omega
      · exact (fresh i (eq.symm ▸ insert j (i/4) h)).elim
    have samepair (n:ℕ) : same (a (2*n)) (a (2*n+1)) := by
      let k:=n/2
      rcases show n=2*k ∨ n=2*k+1 by dsimp [k];omega with e|e
      · rw [show 2*n+1=4*k+1 by omega,show 2*n=4*k+0 by omega,atpos k 0 (by decide),atpos k 1 (by decide)]
        exact (row_good k).2.2.1
      · rw [show 2*n+1=4*k+3 by omega,show 2*n=4*k+2 by omega,atpos k 2 (by decide),atpos k 3 (by decide)]
        exact (row_good k).2.2.2.1
    have next (n p:ℕ) (hp:p.Prime) : p∣a (2*n) → ¬p∣a (2*n+2) := by
      let k:=n/2
      rcases show n=2*k ∨ n=2*k+1 by dsimp [k];omega with e|e
      · rw [show 2*n+2=4*k+2 by omega,show 2*n=4*k+0 by omega,atpos k 0 (by decide),atpos k 2 (by decide)]
        intro h₀ h₂
        exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,h₀,h₂⟩) (row_good k).2.2.2.2.1
      · have step : 2*n+2=4*(k+1)+0 := by omega
        rw [step,atpos (k+1) 0 (by decide)]
        have old := insert (2*n) (k+1) (by omega)
        have cp := (row_good (k+1)).2.2.2.2.2.1 (a (2*n)) old (nok _).1
        intro h₀ h₂
        exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,h₀,h₂⟩) cp
    have va : Valid a := by
      refine ⟨inj,nok,?_⟩
      intro p hp j hj start
      let k:=j/2
      rcases show j=2*k ∨ j=2*k+1 by dsimp [k];omega with e|e
      · have first : p∣a (2*k) := by rwa [←e]
        rw [e]
        exact ⟨(samepair k p hp).mp first,next k p hp first⟩
      · have second : p∣a (2*k+1) := by rwa [←e]
        have first := (samepair k p hp).mpr second
        have absent : ¬p∣a (j-1) := start.resolve_left (by omega)
        exact (absent (by rwa [show j-1=2*k by omega])).elim
    have initial (n:ℕ) : F⊆history n := mono (Nat.zero_le n)
    refine ⟨a,va,?_,?_⟩
    swap
    · intro x hx px
      exact (row_good 0).2.2.2.2.2.1 x hx px
    ext m
    constructor
    · rintro ⟨i,rfl⟩;exact ⟨nok i,fun h => fresh i (initial _ h)⟩
    · rintro ⟨sm,outside⟩
      rcases Classical.em (m∈history m) with old|old
      · obtain ⟨j,_,e⟩ := indexed m m old outside
        exact ⟨j,e⟩
      · exact ⟨4*m+2,(atpos m 2 (by decide)).trans ((row_good m).2.2.2.2.2.2 sm old)⟩


  have realizable_permutation : ∃a:ℕ→ℕ,Valid a ∧ Set.range a={m|S m} := by
    obtain ⟨a,valid,ran,_⟩ := tail_completion ∅
    exact ⟨a,valid,by simpa using ran⟩

  have canonical_exists : ∃a:ℕ→ℕ,IsLexLeast a := by
    classical
    obtain ⟨v₀,vok,_⟩ := realizable_permutation
    let improves (v b:ℕ→ℕ) (n:ℕ) : Prop := Valid b ∧ (∀j< n,b j=v j) ∧
      ∀w:ℕ→ℕ,Valid w → (∀j< n,w j=v j) → b n≤ w n
    have better (v:ℕ→ℕ) (n:ℕ) (hv:Valid v) : ∃b,improves v b n := by
      let P (k:ℕ) := ∃b:ℕ→ℕ,Valid b ∧ (∀j< n,b j=v j) ∧ b n=k
      have nonempty : ∃k,P k := ⟨v n,v,hv,fun _ _ => rfl,rfl⟩
      obtain ⟨b,hb,pre,last⟩ := Nat.find_spec nonempty
      refine ⟨b,hb,pre,?_⟩
      intro w hw eq;rw [last]
      exact Nat.find_min' nonempty ⟨w,hw,eq,rfl⟩
    let update (v:ℕ→ℕ) (n:ℕ) := if h:Valid v then Classical.choose (better v n h) else v
    have updated (v:ℕ→ℕ) (n:ℕ) (hv:Valid v) : improves v (update v n) n := by
      simpa [update,hv] using Classical.choose_spec (better v n hv)
    let path : ℕ→ℕ→ℕ := Nat.rec v₀ (fun n v => update v n)
    have allvalid (n:ℕ) : Valid (path n) := by
      induction n with
      | zero => exact vok
      | succ n h => exact (updated (path n) n h).1
    have improve (n:ℕ) : improves (path n) (path (n+1)) n := updated (path n) n (allvalid n)
    let a (j:ℕ) := path (j+1) j
    have stable (n j:ℕ) (hj:j< n) : path n j=a j := by
      induction n with
      | zero => omega
      | succ n ih =>
        rcases lt_or_eq_of_le (by omega : j≤ n) with h|rfl
        · exact ((improve n).2.1 j h).trans (ih h)
        · rfl
    have valid : Valid a := by
      constructor
      · intro i j eq
        let K:=max i j+1
        apply (allvalid K).1
        rwa [stable K i (by dsimp [K];omega),stable K j (by dsimp [K];omega)]
      constructor
      · intro i;exact (allvalid (i+1)).2.1 i
      · intro p hp j hit start
        have good := (allvalid (j+3)).2.2 p hp j
        rw [stable (j+3) j (by omega),stable (j+3) (j-1) (by omega),
          stable (j+3) (j+1) (by omega),stable (j+3) (j+2) (by omega)] at good
        exact good hit start
    refine ⟨a,valid,?_⟩
    intro b hb
    by_cases eq:b=a
    · exact Or.inl eq
    · right
      have diff : ∃k,a k≠b k := by
        by_contra! equal
        exact eq (funext (fun j => (equal j).symm))
      let i:=Nat.find diff
      have at_i : a i≠b i := Nat.find_spec diff
      have before (j:ℕ) (hj:j< i) : a j=b j := not_not.mp (Nat.find_min diff hj)
      have minval := (improve i).2.2 b hb (fun j hj => (before j hj).symm.trans (stable i j hj).symm)
      change a i≤ b i at minval
      exact ⟨i,before,by omega⟩

  let frequent (a:ℕ→ℕ) (m:ℕ) : Prop := ∀B:ℕ,∃i:ℕ,B< a i ∧ (a i).primeFactors=m.primeFactors

  have family_iff (a:ℕ→ℕ) (least:IsLexLeast a) (m:ℕ) (hm:S m) :
      (∀x:ℕ,S x → x.primeFactors=m.primeFactors → ∃i,a i=x) ↔ frequent a m := by
    constructor
    · intro covers B
      obtain ⟨w,wide,sw,rel⟩ := boost hm B
      have eq := (support_iff sw.1 hm.1).mpr rel
      obtain ⟨i,h⟩ := covers w sw eq
      exact ⟨i,h ▸ wide,h ▸ eq⟩
    · intro freq x sx eq
      obtain ⟨i,big,support⟩ := freq x
      have rel := (support_iff sx.1 (least.1.2.1 i).1).mp (eq.trans support.symm)
      obtain ⟨j,_,found⟩ := rigid a least i x sx rel big
      exact ⟨j,found⟩

  have unique_least {a b:ℕ→ℕ} (ha:IsLexLeast a) (hb:IsLexLeast b) : a=b := by
    rcases ha.2 b hb.1 with eq|⟨i,prei,lt⟩
    · exact eq.symm
    rcases hb.2 a ha.1 with eq|⟨j,prej,gt⟩
    · exact eq
    rcases lt_trichotomy i j with h|h|h
    · have := prej i h;omega
    · subst j;omega
    · have := prei j h;omega

  have split_iff : (type_of% @OMA.S_oeis_a397128.main) ↔
      (∀a:ℕ→ℕ,IsLexLeast a → ∀T:Finset ℕ,T.card=2 → (∀p∈T,p.Prime) →
        ∀B:ℕ,∃i:ℕ,B< a i ∧ (a i).primeFactors=T) ∧
      (∀a:ℕ→ℕ,IsLexLeast a → ∀T:Finset ℕ,3≤ T.card → (∀p∈T,p.Prime) →
        ∀B:ℕ,∃i:ℕ,B< a i ∧ (a i).primeFactors=T) := by
    constructor
    · rintro ⟨a,ha,perm⟩
      have recur (b:ℕ→ℕ) (hb:IsLexLeast b) (T:Finset ℕ) (size:2≤ T.card) (pr:∀p∈T,p.Prime) :
          ∀B:ℕ,∃i:ℕ,B< b i ∧ (b i).primeFactors=T := by
        have eq := unique_least ha hb;subst b
        obtain ⟨m,hm,rfl⟩ := (all_supports T).mpr ⟨size,pr⟩
        apply (family_iff a ha m hm).mp
        intro x sx _;exact (show x∈Set.range a by rw [perm];exact sx)
      exact ⟨fun b hb T h => recur b hb T (by omega),fun b hb T h => recur b hb T (by omega)⟩
    · rintro ⟨small,large⟩
      obtain ⟨a,ha⟩ := canonical_exists
      refine ⟨a,ha,?_⟩
      ext m
      constructor
      · rintro ⟨i,rfl⟩;exact ha.1.2.1 i
      · intro hm
        have size:=at_least_two hm
        have pr (p:ℕ) (hp:p∈m.primeFactors) := Nat.prime_of_mem_primeFactors hp
        have freq : frequent a m := by
          rcases Nat.eq_or_lt_of_le size with eq|lt
          · exact small a ha _ eq.symm pr
          · exact large a ha _ lt pr
        exact (family_iff a ha m hm).mpr freq m hm rfl

  have closing_pair (U:Finset ℕ) (last next:ℕ) (hl:0< last) (hn:0< next) :
      ∃X Y:ℕ,S X ∧ S Y ∧ X∉U ∧ Y∉U ∧ X≠Y ∧
        (∀p:ℕ,p.Prime → (p∣X ↔ (p∣last ∧ p∣next) ∨ p∣Y)) ∧
        (∀p:ℕ,p.Prime → p∣Y → ∀x∈U,0< x → ¬p∣x) := by
    classical
    let F := last.primeFactors∩next.primeFactors
    let D := ∏p∈F,p
    have inF (p:ℕ) (hp:p.Prime) : p∈F ↔ p∣last ∧ p∣next := by
      simp [F,Nat.mem_primeFactors,hp,hl.ne',hn.ne']
    have pd (p:ℕ) (hp:p.Prime) : p∣D ↔ p∈F := by
      constructor
      · intro h
        obtain ⟨q,hq,div⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
        have qp := Nat.prime_of_mem_primeFactors (mem_inter.mp hq).1
        rwa [(Nat.prime_dvd_prime_iff_eq hp qp).mp div]
      · exact fun h => Finset.dvd_prod_of_mem id h
    have posD : 0< D := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).1).pos)
    let M := U.sup id
    obtain ⟨u,ub,pu⟩ := Nat.exists_infinite_primes (max M D+1)
    obtain ⟨v,vb,pv⟩ := Nat.exists_infinite_primes (u+1)
    have Mu : M< u := lt_of_le_of_lt (le_max_left M D) (Nat.lt_of_succ_le ub)
    have Du : D< u := lt_of_le_of_lt (le_max_right M D) (Nat.lt_of_succ_le ub)
    have uv : u< v := by omega
    let X:=D*(u^2*v)
    let Y:=u^3*v
    have sp : S Y := pair_ok pu pv uv.ne (by decide)
    have xp : 0< X := Nat.mul_pos posD (Nat.mul_pos (pow_pos pu.pos _) pv.pos)
    have ux : u≤ X := by
      calc
        u ≤ u^2 := by nlinarith [pu.two_le]
        _ ≤ u^2*v := Nat.le_mul_of_pos_right _ pv.pos
        _ ≤ _ := Nat.le_mul_of_pos_left _ posD
    have uy : u≤ Y := by
      calc
        u ≤ u^3 := by simpa using Nat.pow_le_pow_right pu.pos (by decide : 1≤3)
        _ ≤ _ := Nat.le_mul_of_pos_right _ pv.pos
    have unique : X≠Y := by
      intro eq
      have cancel : D*(u^2*v)=u*(u^2*v) := by simpa [X,Y,pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using eq
      exact Du.ne (Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (pow_pos pu.pos _) pv.pos) cancel)
    have sx : S X := by
      refine ⟨xp,?_,?_⟩
      · intro sq
        apply (Nat.squarefree_iff_prime_squarefree.mp sq u pu)
        simpa only [X,pow_two] using (dvd_mul_of_dvd_right (dvd_mul_right (u*u) v) D)
      · intro powerful
        have vd : v∣X := dvd_mul_of_dvd_right (dvd_mul_left v (u^2)) D
        have bad := powerful v pv vd
        have form : X=v*(D*u^2) := by dsimp [X];ring
        rw [form,pow_two] at bad
        have dv := Nat.dvd_of_mul_dvd_mul_left pv.pos bad
        rcases pv.dvd_mul.mp dv with e|e
        · have le:=Nat.le_of_dvd posD e;omega
        · exact uv.ne ((Nat.prime_dvd_prime_iff_eq pv pu).mp (pv.dvd_of_dvd_pow e)).symm
    have outside {z:ℕ} (uz:u≤ z) : z∉U := fun hz => (show M< z by omega).not_ge (Finset.le_sup (f:=id) hz)
    refine ⟨X,Y,sx,sp,outside ux,outside uy,unique,?_,?_⟩
    · intro p hp
      change p∣D*(u^2*v) ↔ _ ∨ p∣u^3*v
      rw [hp.dvd_mul,pd p hp,inF p hp,pair_support pu pv hp (by decide : 0<2),
        pair_support pu pv hp (by decide : 0<3)]
    · intro p hp div x hx px d
      have lim : x≤ M := Finset.le_sup (f:=id) hx
      have le := Nat.le_of_dvd px d
      rcases (pair_support pu pv hp (by decide : 0<3)).mp div with h|h <;> omega

  have local_completion (a:ℕ→ℕ) (K:ℕ)
      (distinct:∀i< K,∀j< K,a i=a j → i=j) (terms:∀i< K,S (a i))
      (nextPositive:0< a K)
      (runs:∀p:ℕ,p.Prime → ∀j< K,p∣a j → (j=0 ∨ ¬p∣a (j-1)) →
        p∣a (j+1) ∧ ¬p∣a (j+2)) :
      ∃g:ℕ→ℕ,Valid g ∧ Set.range g={m|S m} ∧ ∀j< K,g j=a j := by
    classical
    by_cases empty:K=0
    · obtain ⟨g,h,s⟩ := realizable_permutation
      exact ⟨g,h,s,by omega⟩
    let U := (range K).image a
    have oldUsed (j:ℕ) (hj:j< K) : a j∈U := mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩
    let last:=a (K-1)
    obtain ⟨X,Y,sx,sy,nx,ny,ne,joined,newPrime⟩ :=
      closing_pair U last (a K) (terms _ (by omega)).1 nextPositive
    let G:=insert X (insert Y U)
    obtain ⟨b,vb,rangeB,first⟩ := tail_completion G
    have tailNew (i:ℕ) : b i∉G := by
      have h : b i∈Set.range b := ⟨i,rfl⟩
      rw [rangeB] at h;exact h.2
    let g (i:ℕ) := if i< K then a i else if i=K then X else if i=K+1 then Y else b (i-(K+2))
    have oldAt {i:ℕ} (hi:i< K) : g i=a i := by simp [g,hi]
    have locX : g K=X := by simp [g]
    have locY : g (K+1)=Y := by simp [g]
    have tailAt {i:ℕ} (hi:K+2≤ i) : g i=b (i-(K+2)) := by
      simp [g,show ¬i< K by omega,show i≠K by omega,show i≠K+1 by omega]
    have used {i:ℕ} (hi:i< K+2) : g i∈G := by
      rcases lt_trichotomy i K with h|rfl|h
      · rw [oldAt h];simp [G,oldUsed i h]
      · rw [locX];simp [G]
      · rw [show i=K+1 by omega,locY];simp [G]
    have ordered {i j:ℕ} (ij:i< j) : g i≠g j := by
      intro sameval
      by_cases old:j< K
      · rw [oldAt (by omega),oldAt old] at sameval
        exact ij.ne (distinct i (by omega) j old sameval)
      rcases Nat.eq_or_lt_of_le (show K≤ j by omega) with h|after
      · subst j;rw [oldAt ij,locX] at sameval;exact nx (sameval ▸ oldUsed i ij)
      by_cases close:j=K+1
      · rw [close,locY] at sameval
        rcases Nat.lt_or_eq_of_le (by omega : i≤ K) with hi|rfl
        · rw [oldAt hi] at sameval;exact ny (sameval ▸ oldUsed i hi)
        · exact ne (locX.symm.trans sameval)
      have later : K+2≤ j := by omega
      rw [tailAt later] at sameval
      by_cases early:i< K+2
      · exact tailNew _ (sameval ▸ used early)
      · rw [tailAt (by omega)] at sameval
        have := vb.1 sameval;omega
    have inj : Function.Injective g := by
      intro i j eq
      rcases lt_trichotomy i j with h|h|h
      · exact (ordered h eq).elim
      · exact h
      · exact (ordered h eq.symm).elim
    have allS (i:ℕ) : S (g i) := by
      rcases lt_trichotomy i K with h|rfl|h
      · rw [oldAt h];exact terms _ h
      · rwa [locX]
      · by_cases e:i=K+1
        · rwa [e,locY]
        · rw [tailAt (by omega)];exact vb.2.1 _
    have adjacent {p:ℕ} (hp:p.Prime) (py:p∣Y) {j:ℕ} (hj:j< K) : ¬p∣a j :=
      newPrime p hp py (a j) (oldUsed j hj) (terms j hj).1
    have startX {p:ℕ} (hp:p.Prime) (px:p∣X) : ¬p∣b 0 := by
      have cp := first X (by simp [G]) sx.1
      exact fun pb => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,px,pb⟩) cp
    have real : Valid g := by
      refine ⟨inj,allS,?_⟩
      intro p hp j hit beginRun
      by_cases interior:j+2< K
      · rw [oldAt (by omega),oldAt interior]
        apply runs p hp j (by omega)
        · rwa [←oldAt (by omega)]
        · simpa only [oldAt (show j-1< K by omega)] using beginRun
      by_cases boundary:j+2=K
      · have hj:j< K := by omega
        have oldStart : j=0 ∨ ¬p∣a (j-1) := by
          simpa only [oldAt (show j-1< K by omega)] using beginRun
        have oldHit : p∣a j := by simpa [oldAt hj] using hit
        obtain ⟨nextYes,nextNo⟩ := runs p hp j hj oldHit oldStart
        rw [oldAt (show j+1< K by omega),boundary,locX]
        refine ⟨nextYes,?_⟩
        intro px
        rcases (joined p hp).mp px with continued|fresh
        · exact nextNo (by simpa only [boundary] using continued.2)
        · exact adjacent hp fresh hj oldHit
      by_cases ending:j+1=K
      · have hj:j< K := by omega
        have oldHit : p∣a j := by simpa [oldAt hj] using hit
        have oldStart : j=0 ∨ ¬p∣a (j-1) := by
          simpa only [oldAt (show j-1< K by omega)] using beginRun
        have nextYes := (runs p hp j hj oldHit oldStart).1
        rw [show j+2=K+1 by omega,ending,locX,locY]
        refine ⟨(joined p hp).mpr (Or.inl ⟨?_,by simpa only [ending] using nextYes⟩),fun py => adjacent hp py hj oldHit⟩
        change p∣a (K-1);rwa [show K-1=j by omega]
      by_cases firstBridge:j=K
      · subst j
        have oldLast : g (K-1)=last := oldAt (by omega)
        have noLast := beginRun.resolve_left empty
        rw [oldLast] at noLast
        rw [locX] at hit
        have py : p∣Y := ((joined p hp).mp hit).resolve_left (fun conj => noLast conj.1)
        rw [locY,tailAt (by omega),Nat.sub_self]
        exact ⟨py,startX hp hit⟩
      by_cases lastBridge:j=K+1
      · subst j
        have noX := beginRun.resolve_left (by omega)
        rw [Nat.add_sub_cancel,locX] at noX
        rw [locY] at hit
        exact (noX ((joined p hp).mpr (Or.inr hit))).elim
      have tail : K+2≤ j := by omega
      let t:=j-(K+2)
      have localHit : p∣b t := by simpa only [tailAt tail] using hit
      have localStart : t=0 ∨ ¬p∣b (t-1) := by
        by_cases zero:t=0
        · exact Or.inl zero
        · right
          have pos:t>0 := Nat.pos_of_ne_zero zero
          have prev : K+2≤ j-1 := by dsimp [t] at pos;omega
          have no := beginRun.resolve_left (by omega)
          rw [tailAt prev] at no
          rwa [show j-1-(K+2)=t-1 by dsimp [t];omega] at no
      obtain ⟨yes,no⟩ := vb.2.2 p hp t localHit localStart
      rw [tailAt (show K+2≤ j+1 by omega),tailAt (show K+2≤ j+2 by omega),
        show j+1-(K+2)=t+1 by dsimp [t];omega,show j+2-(K+2)=t+2 by dsimp [t];omega]
      exact ⟨yes,no⟩
    refine ⟨g,real,?_,fun _ hj => oldAt hj⟩
    ext m
    constructor
    · rintro ⟨i,rfl⟩;exact allS i
    · intro sm
      rcases Classical.em (m∈G) with inside|outside
      · simp only [G,mem_insert] at inside
        rcases inside with rfl|rfl|old
        · exact ⟨K,locX⟩
        · exact ⟨K+1,locY⟩
        · obtain ⟨j,hj,h⟩ := mem_image.mp old
          exact ⟨j,(oldAt (mem_range.mp hj)).trans h⟩
      · have found : m∈Set.range b := by rw [rangeB];exact ⟨sm,outside⟩
        obtain ⟨j,hj⟩ := found
        exact ⟨K+2+j,by rw [tailAt (by omega),Nat.add_sub_cancel_left,hj]⟩


  have complete_prefix (a:ℕ→ℕ) (va:Valid a) (K:ℕ) :
      ∃g:ℕ→ℕ,Valid g ∧ Set.range g={m|S m} ∧ ∀j< K,g j=a j :=
    local_completion a K (fun _ _ _ _ eq=> va.1 eq) (fun i _=> va.2.1 i)
      (va.2.1 _).1 (fun p hp j _=> va.2.2 p hp j)

  have no_triple (a:ℕ→ℕ) (va:Valid a) {p:ℕ} (hp:p.Prime) (j:ℕ) :
      ¬(p∣a j ∧ p∣a (j+1) ∧ p∣a (j+2)) := by
    induction j with
    | zero =>
      rintro ⟨h,_,last⟩
      exact (va.2.2 p hp 0 h (Or.inl rfl)).2 last
    | succ j ih =>
      rintro ⟨h,yes,late⟩
      by_cases old:p∣a j
      · exact ih ⟨old,h,yes⟩
      · exact (va.2.2 p hp (j+1) h (Or.inr (by simpa using old))).2 late

  have replace_next (a:ℕ→ℕ) (va:Valid a) (K z:ℕ) (sz:S z)
      (newZ:∀j< K,a j≠z)
      (ready:∀p:ℕ,p.Prime → 0< K → p∣a (K-1) → (p∣z ↔ K=1 ∨ ¬p∣a (K-2))) :
      ∃g:ℕ→ℕ,Valid g ∧ Set.range g={m|S m} ∧ g K=z ∧ ∀j< K,g j=a j := by
    classical
    let F:=z.primeFactors.filter (fun p=> K=0 ∨ ¬p∣a (K-1))
    let D:=F.prod id
    have posD:0< D := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos)
    have fac (p:ℕ) (hp:p.Prime) : p∣D ↔ p∣z ∧ (K=0 ∨ ¬p∣a (K-1)) := by
      have test:p∈F ↔ p∣z ∧ (K=0 ∨ ¬p∣a (K-1)) := by simp [F,Nat.mem_primeFactors,hp,sz.1.ne']
      constructor
      · intro h
        obtain ⟨q,hq,d⟩:=(hp.prime.dvd_finsetProd_iff id).mp h
        have eq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mp d
        exact test.mp (eq ▸ hq)
      · exact fun h=> Finset.dvd_prod_of_mem id (test.mpr h)
    let b (i:ℕ) := if i< K then a i else if i=K then z else if i=K+1 then D else 1
    have old {i:ℕ} (hi:i< K):b i=a i := by simp [b,hi]
    have mark : b K=z := by simp [b]
    have after : b (K+1)=D := by simp [b]
    have later : b (K+2)=1 := by simp [b]
    have distinct (i:ℕ) (hi:i< K+1) (j:ℕ) (hj:j< K+1) (eq:b i=b j) : i=j := by
      rcases Nat.lt_or_eq_of_le (show i≤ K by omega) with ei|rfl
      · rcases Nat.lt_or_eq_of_le (show j≤ K by omega) with ej|rfl
        · exact va.1 ((old ei).symm.trans (eq.trans (old ej)))
        · exact (newZ _ ei ((old ei).symm.trans (eq.trans mark))).elim
      · rcases Nat.lt_or_eq_of_le (show j≤ i by omega) with ej|rfl
        · exact (newZ _ ej ((old ej).symm.trans (eq.symm.trans mark))).elim
        · rfl
    have terms (i:ℕ) (hi:i< K+1):S (b i) := by
      rcases Nat.lt_or_eq_of_le (show i≤ K by omega) with e|rfl
      · rw [old e];exact va.2.1 _
      · rwa [mark]
    have runs (p:ℕ) (hp:p.Prime) (j:ℕ) (hj:j< K+1)
        (hit:p∣b j) (st:j=0 ∨ ¬p∣b (j-1)) : p∣b (j+1) ∧ ¬p∣b (j+2) := by
      rcases Nat.lt_or_eq_of_le (show j≤ K by omega) with before|rfl
      · have orig:p∣a j := by rwa [←old before]
        have begin:j=0 ∨ ¬p∣a (j-1) := by simpa only [old (show j-1< K by omega)] using st
        obtain ⟨y,n⟩:=va.2.2 p hp j orig begin
        by_cases e:j+1=K
        · rw [e,mark,show j+2=K+1 by omega,after]
          have previous:p∣a (K-1) := by rwa [show K-1=j by omega]
          have start:K=1 ∨ ¬p∣a (K-2) := by
            rcases begin with zero|b
            · left;omega
            · right;rwa [show K-2=j-1 by omega]
          exact ⟨(ready p hp (by omega) previous).mpr start,
            fun d=>((fac p hp).mp d).2.elim (by omega) (fun no=> no previous)⟩
        have small : j+1< K := by omega
        rw [old small]
        refine ⟨y,?_⟩
        by_cases e2:j+2=K
        · rw [e2,mark]
          have previous:p∣a (K-1) := by rwa [show K-1=j+1 by omega]
          intro yes
          rcases (ready p hp (by omega) previous).mp yes with one|none
          · omega
          · exact none (by rwa [show K-2=j by omega])
        · rwa [old (show j+2< K by omega)]
      · rw [after,later]
        rw [mark] at hit
        refine ⟨(fac p hp).mpr ⟨hit,?_⟩,hp.not_dvd_one⟩
        by_cases zero:j=0
        · exact Or.inl zero
        · exact Or.inr (by simpa only [old (show j-1< j by omega)] using st.resolve_left zero)
    obtain ⟨g,vg,all,matchTerms⟩ := local_completion b (K+1) distinct terms (after ▸ posD) runs
    exact ⟨g,vg,all,(matchTerms _ (by omega)).trans mark,
      fun j hj=>(matchTerms _ (by omega)).trans (old hj)⟩

  have greedy_rule (a:ℕ→ℕ) (least:IsLexLeast a) (K z:ℕ) (sz:S z)
      (newZ:∀j< K,a j≠z)
      (ready:∀p:ℕ,p.Prime → 0< K → p∣a (K-1) → (p∣z ↔ K=1 ∨ ¬p∣a (K-2))) : a K≤ z := by
    obtain ⟨g,vg,_,endval,pre⟩:=replace_next a least.1 K z sz newZ ready
    rcases least.2 g vg with same|⟨i,agree,lt⟩
    · simpa [same] using endval.le
    · rcases lt_trichotomy i K with earlier|rfl|later
      · exact (lt.ne (pre i earlier).symm).elim
      · simpa only [endval] using lt.le
      · exact (agree K later).le.trans endval.le

  have actual_ready (a:ℕ→ℕ) (va:Valid a) (K p:ℕ) (hp:p.Prime)
      (pos:0< K) (hit:p∣a (K-1)) : p∣a K ↔ K=1 ∨ ¬p∣a (K-2) := by
    by_cases first:K=1
    · have yes: p∣a K := by
        subst K;exact (va.2.2 p hp 0 hit (Or.inl rfl)).1
      simp [first,show p∣a 1 by simpa only [←first] using yes]
    · constructor
      · intro yes;right;intro old
        apply no_triple a va hp (K-2)
        simpa only [show K-2+1=K-1 by omega,show K-2+2=K by omega] using And.intro old (And.intro hit yes)
      · rintro (one|no)
        · exact (first one).elim
        · have yes:=(va.2.2 p hp (K-1) hit (Or.inr (by simpa only [show K-1-1=K-2 by omega] using no))).1
          simpa only [show K-1+1=K by omega] using yes

  have local_iff (a:ℕ→ℕ) (va:Valid a) (K z:ℕ) :
      (∃g:ℕ→ℕ,Valid g ∧ Set.range g={m|S m} ∧ g K=z ∧ ∀j< K,g j=a j) ↔
      S z ∧ (∀j< K,a j≠z) ∧ ∀p:ℕ,p.Prime → 0< K → p∣a (K-1) → (p∣z ↔ K=1 ∨ ¬p∣a (K-2)) := by
    constructor
    · rintro ⟨g,vg,_,endval,pre⟩
      refine ⟨endval ▸ vg.2.1 _,?_,?_⟩
      · intro j hj eq
        exact hj.ne (vg.1 ((pre j hj).trans (eq.trans endval.symm)))
      · intro p hp positive hit
        have last:=pre (K-1) (by omega)
        have prev:=pre (K-2) (by omega)
        have ok:=actual_ready g vg K p hp positive (last ▸ hit)
        simpa only [endval,prev] using ok
    · rintro ⟨sz,unused,good⟩;exact replace_next a va K z sz unused good

  have local_coverage (a:ℕ→ℕ) (ha:IsLexLeast a) (m:ℕ) (hm:S m) :
      (∀x:ℕ,S x → x.primeFactors=m.primeFactors → ∃i,a i=x) ↔
      ∀N:ℕ,∃K:ℕ,N< K ∧ ∀p:ℕ,p.Prime → 0< K → p∣a (K-1) → (p∣m ↔ K=1 ∨ ¬p∣a (K-2)) := by
    classical
    constructor
    · intro covers N
      let B:=((range (N+1)).image a).sup id
      obtain ⟨K,beyond,eq⟩ := (family_iff a ha m hm).mp covers B
      have large:N< K := by
        by_contra! h
        have mem:a K∈(range (N+1)).image a:=mem_image.mpr ⟨K,mem_range.mpr (by omega),rfl⟩
        exact beyond.not_ge (Finset.le_sup (f:=id) mem)
      refine ⟨K,large,?_⟩
      intro p hp pos hit
      exact (((support_iff (ha.1.2.1 K).1 hm.1).mp eq p hp).symm).trans (actual_ready a ha.1 K p hp pos hit)
    · intro often x sx eq
      by_contra! absent
      let inv (v:ℕ):ℕ:=if h:∃i,a i=v then h.choose else 0
      have inv_at (i:ℕ):inv (a i)=i := by
        have occ:∃j,a j=a i:=⟨i,rfl⟩
        simpa [inv,occ] using ha.1.1 occ.choose_spec
      let N:=((range (x+1)).image inv).sup id
      obtain ⟨K,large,good⟩:=often N
      have small:a K≤ x := greedy_rule a ha K x sx (fun j _=> absent j)
        (fun p hp pos hit=>((support_iff sx.1 hm.1).mp eq p hp).trans (good p hp pos hit))
      have mem:inv (a K)∈(range (x+1)).image inv:=mem_image.mpr ⟨a K,mem_range.mpr (by omega),rfl⟩
      have bound:inv (a K)≤ N:=Finset.le_sup (f:=id) mem
      rw [inv_at] at bound;omega

  have local_reduction : (type_of% @OMA.S_oeis_a397128.main) ↔
      (∀a:ℕ→ℕ,IsLexLeast a → ∀m:ℕ,S m → ∀N:ℕ,∃K:ℕ,N< K ∧
        ∀p:ℕ,p.Prime → 0< K → p∣a (K-1) → (p∣m ↔ K=1 ∨ ¬p∣a (K-2))) := by
    constructor
    · rintro ⟨b,hb,perm⟩ a ha m hm
      obtain rfl:=unique_least hb ha
      apply (local_coverage b hb m hm).mp
      intro x sx _
      exact (show x∈Set.range b by rw [perm];exact sx)
    · intro everywhere
      obtain ⟨a,ha⟩:=canonical_exists
      refine ⟨a,ha,?_⟩
      ext m;constructor
      · rintro ⟨i,rfl⟩;exact ha.1.2.1 i
      · intro hm
        exact (local_coverage a ha m hm).mpr (everywhere a ha m hm) m hm rfl

  have least_among_permutations :
      (type_of% @OMA.S_oeis_a397128.main) ↔
      ∃a:ℕ→ℕ,Valid a ∧ Set.range a={m|S m} ∧ ∀b:ℕ→ℕ,Valid b → Set.range b={m|S m} →
        b=a ∨ ∃i, (∀j< i,a j=b j) ∧ a i< b i := by
    classical
    constructor
    · rintro ⟨a,h,full⟩;exact ⟨a,h.1,full,fun b hb _ => h.2 b hb⟩
    · rintro ⟨a,ha,full,minimize⟩
      refine ⟨a,⟨ha,?_⟩,full⟩
      intro b hb
      rcases Classical.em (b=a) with eq|different
      · exact Or.inl eq
      · right
        have witness : ∃i,a i≠b i := by
          by_contra! none;exact different (funext (fun i => (none i).symm))
        let i:=Nat.find witness
        have vi : a i≠b i := Nat.find_spec witness
        have equal (j:ℕ) (hj:j< i) : a j=b j := not_not.mp (Nat.find_min witness hj)
        obtain ⟨g,hg,perm,pre⟩ := complete_prefix b hb (i+1)
        have match_i := pre i (by omega)
        rcases minimize g hg perm with ga|⟨k,match_k,lt⟩
        · exact (vi ((congrFun ga i).symm.trans match_i)).elim
        · rcases lt_trichotomy k i with h|rfl|h
          · have c := pre k (by omega);have d := equal k h;omega
          · exact ⟨i,equal,by omega⟩
          · have c:=match_k i h
            exact (vi (c.trans match_i)).elim

  exact ⟨local_iff,greedy_rule,local_coverage,local_reduction,rigid,fibre_rank,all_supports,first_value,realizable_permutation,complete_prefix,canonical_exists,family_iff,least_among_permutations,split_iff⟩

theorem admissible_next_iff : ∀a:ℕ→ℕ,Valid a → ∀K z:ℕ,(∃g:ℕ→ℕ,Valid g ∧ Set.range g={m|S m} ∧ g K=z ∧ ∀j< K,g j=a j) ↔ S z ∧ (∀j< K,a j≠z) ∧ (∀p:ℕ,p.Prime → 0< K → p∣a (K-1) → (p∣z ↔ K=1 ∨ ¬p∣a (K-2))) :=
  prefix_and_support.1

theorem local_greedy_minimum : ∀a:ℕ→ℕ,IsLexLeast a → ∀K z:ℕ,S z → (∀j< K,a j≠z) → (∀p:ℕ,p.Prime → 0< K → p∣a (K-1) → (p∣z ↔ K=1 ∨ ¬p∣a (K-2))) → a K≤ z :=
  prefix_and_support.2.1

theorem local_support_criterion : ∀a:ℕ→ℕ,IsLexLeast a → ∀m:ℕ,S m → ((∀x:ℕ,S x → x.primeFactors=m.primeFactors → ∃i,a i=x) ↔ (∀N:ℕ,∃K:ℕ,N< K ∧ (∀p:ℕ,p.Prime → 0< K → p∣a (K-1) → (p∣m ↔ K=1 ∨ ¬p∣a (K-2))))) :=
  prefix_and_support.2.2.1

theorem local_permutation_criterion : (type_of% @OMA.S_oeis_a397128.main) ↔ (∀a:ℕ→ℕ,IsLexLeast a → ∀m:ℕ,S m → ∀N:ℕ,∃K:ℕ,N< K ∧ (∀p:ℕ,p.Prime → 0< K → p∣a (K-1) → (p∣m ↔ K=1 ∨ ¬p∣a (K-2)))) :=
  prefix_and_support.2.2.2.1

theorem smaller_values_already_occur : ∀a:ℕ→ℕ,IsLexLeast a → ∀i m:ℕ,S m → (∀p:ℕ,p.Prime → (p∣m ↔ p∣a i)) → m< a i → ∃j< i,a j=m :=
  prefix_and_support.2.2.2.2.1

theorem rank_within_prime_support : ∀a:ℕ→ℕ,IsLexLeast a → ∀i:ℕ,((range i).filter (fun j => (a j).primeFactors=(a i).primeFactors)).card = ((range (a i)).filter (fun x => S x ∧ x.primeFactors=(a i).primeFactors)).card :=
  prefix_and_support.2.2.2.2.2.1

theorem possible_prime_supports : ∀T:Finset ℕ,(∃m:ℕ,S m ∧ m.primeFactors=T) ↔ 2≤ T.card ∧ ∀p∈T,p.Prime :=
  prefix_and_support.2.2.2.2.2.2.1

theorem first_value_on_support : ∀a:ℕ→ℕ,IsLexLeast a → ∀i u:ℕ,u∈(a i).primeFactors → (∀p∈(a i).primeFactors,u≤ p) → (∀j< i,(a j).primeFactors≠(a i).primeFactors) → a i=u*(a i).primeFactors.prod id :=
  prefix_and_support.2.2.2.2.2.2.2.1

theorem full_valid_permutation : ∃a:ℕ→ℕ,Valid a ∧ Set.range a={m|S m} :=
  prefix_and_support.2.2.2.2.2.2.2.2.1

theorem finite_prefix_completion : ∀a:ℕ→ℕ,Valid a → ∀K:ℕ,∃g:ℕ→ℕ,Valid g ∧ Set.range g={m|S m} ∧ ∀j< K,g j=a j :=
  prefix_and_support.2.2.2.2.2.2.2.2.2.1

theorem lexicographic_minimum_exists : ∃a:ℕ→ℕ,IsLexLeast a :=
  prefix_and_support.2.2.2.2.2.2.2.2.2.2.1

theorem coverage_of_each_prime_support : ∀a:ℕ→ℕ,IsLexLeast a → ∀m:ℕ,S m → ((∀x:ℕ,S x → x.primeFactors=m.primeFactors → ∃i,a i=x) ↔ (∀B:ℕ,∃i:ℕ,B< a i ∧ (a i).primeFactors=m.primeFactors)) :=
  prefix_and_support.2.2.2.2.2.2.2.2.2.2.2.1

theorem least_permutation_criterion : (type_of% @OMA.S_oeis_a397128.main) ↔ (∃a:ℕ→ℕ,Valid a ∧ Set.range a={m|S m} ∧ ∀b:ℕ→ℕ,Valid b → Set.range b={m|S m} → b=a ∨ ∃i,(∀j< i,a j=b j) ∧ a i< b i) :=
  prefix_and_support.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem exact_reduction : (type_of% @OMA.S_oeis_a397128.main) ↔ (∀a:ℕ→ℕ,IsLexLeast a → ∀T:Finset ℕ,T.card=2 → (∀p∈T,p.Prime) → ∀B:ℕ,∃i:ℕ,B< a i ∧ (a i).primeFactors=T) ∧ (∀a:ℕ→ℕ,IsLexLeast a → ∀T:Finset ℕ,3≤ T.card → (∀p∈T,p.Prime) → ∀B:ℕ,∃i:ℕ,B< a i ∧ (a i).primeFactors=T) :=
  prefix_and_support.2.2.2.2.2.2.2.2.2.2.2.2.2

end ParallelPrimeRuns

namespace OMA.R_oeis_a397128_R2
open OMA.S_oeis_a397128

/-- Every pair of primes occurs as an exact support at unbounded values. -/
def H1 : Prop := ∀a:ℕ→ℕ,IsLexLeast a → ∀T:Finset ℕ,T.card=2 → (∀p∈T,p.Prime) → ∀B:ℕ,∃i:ℕ,B< a i ∧ (a i).primeFactors=T

/-- Every finite set of at least three primes occurs as an exact support at unbounded values. -/
def H2 : Prop := ∀a:ℕ→ℕ,IsLexLeast a → ∀T:Finset ℕ,3≤ T.card → (∀p∈T,p.Prime) → ∀B:ℕ,∃i:ℕ,B< a i ∧ (a i).primeFactors=T

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a397128.main := fun h₁ h₂ => ParallelPrimeRuns.exact_reduction.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a397128_R2

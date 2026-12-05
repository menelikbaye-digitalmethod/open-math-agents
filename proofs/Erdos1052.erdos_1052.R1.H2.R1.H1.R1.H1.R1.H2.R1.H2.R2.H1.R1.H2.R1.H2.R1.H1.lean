import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

/-!
# Odd exponents in the two-path balance

A large prime divisor of the exponent forces a seed prime that is three
modulo eight. Any covering path through that prime has at most two vertices,
both large. Telescoping the other path gives an integer recurrence whose
positive defects remain bounded up to the smaller exceptional vertex.
Finite-state separation bounds that vertex and hence the prime divisors
of the exponent. The inventory in a legal run bounds their multiplicity.

Credit to @sobrien032 for the residual equation, path product, and
finite-state separation in #56116. The two-path formulation and the
uniqueness of a seed occurrence are from @UlteriorAI in #92799.
-/

namespace OddTwoPaths
open Finset

private abbrev edges (n : ℕ) (p k : ℕ → ℕ) :=
  ∀ i < n, 0 < k i ∧ p (i+1)+1 = 2^(k i)*p i

private abbrev path (U V : Finset ℕ) :=
  ∃ (n : ℕ) (p k : ℕ → ℕ), V = (range (n+1)).image p ∧
    (∀ i ≤ n, p i ∈ U) ∧ Set.InjOn p (range (n+1)) ∧ edges n p k

private abbrev step (x y : ℕ × ℕ × Finset ℕ) :=
  let b := x.1
  let D := x.2.1
  let S := x.2.2
  ∃ p ∈ S, ∃ k u : ℕ, p.Prime ∧ (∀ q ∈ S, p ≤ q) ∧
    p+1=2^k*u ∧ 0<k ∧ Odd u ∧ u∣D ∧ 2^b<D ∧ D<(p+1)*(D-2^b) ∧
    (p+1)*(2*D) ≤ (p+1)*(2^(b+1)+1)+4*D*(D.primeFactorsList.length+2) ∧
    y=(b+k,D/u*p,S.erase p)

private abbrev balance (a : ℕ) (U : Finset ℕ) :=
  (2^a+1)*2^21*(∏ p∈U,(p+1)) = 2^a*2237301*(∏ p∈U,p)

private theorem path_sub {U V : Finset ℕ} (h : path U V) : V ⊆ U := by
  obtain ⟨n,p,k,rfl,mem,_,_⟩ := h
  intro q hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  exact mem _ (Nat.lt_succ_iff.mp (mem_range.mp hi))

/-- Only a path's first vertex can have a pure power of two as its successor. -/
private theorem path_charge {U V : Finset ℕ} (pr : ∀ p∈U, p.Prime ∧ p≠2)
    (h : path U V) : ∃ x, ∀ q∈V, q≠x → ∀ k, q+1≠2^k := by
  obtain ⟨n,p,j,rfl,mem,_,edge⟩ := h
  refine ⟨p 0,?_⟩
  intro q hq ne k pure
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  cases i with
  | zero => exact ne rfl
  | succ i =>
    have idx : i<n := by have := mem_range.mp hi; omega
    have pp := pr _ (mem i idx.le)
    have dv : p i ∣ 2^k := pure ▸ (edge i idx).2 ▸ dvd_mul_left _ _
    exact pp.2 ((Nat.prime_dvd_prime_iff_eq pp.1 Nat.prime_two).mp (pp.1.dvd_of_dvd_pow dv))

/-- Along a legal run the odd inventory gains a prime factor only at a
pure dyadic successor. Each such vertex is removed once. -/
private theorem inventory {a b D : ℕ} {S T : Finset ℕ}
    (run : Relation.ReflTransGen step (b,D,S) (a,2^a+1,∅))
    (pure : ∀ p∈S, p∉T → ∀ k, p+1≠2^k) :
    (2^a+1).primeFactorsList.length ≤ D.primeFactorsList.length+(S∩T).card := by
  let P := fun x : ℕ × ℕ × Finset ℕ =>
    (∀ p∈x.2.2, p∉T → ∀ k, p+1≠2^k) →
    (2^a+1).primeFactorsList.length ≤ x.2.1.primeFactorsList.length+(x.2.2∩T).card
  suffices P (b,D,S) from this pure
  refine Relation.ReflTransGen.head_induction_on (motive := fun x _ => P x) run ?_ ?_
  · simp [P]
  · rintro ⟨b,D,S⟩ y ⟨p,hp,k,u,pp,_,sh,_,ou,ud,hd,_,_,rfl⟩ _ ih avoid
    dsimp only at hp sh ud hd
    have next := ih (fun q hq => avoid q (mem_of_mem_erase hq))
    change (2^a+1).primeFactorsList.length ≤ (D/u*p).primeFactorsList.length+
      (S.erase p∩T).card at next
    rw [Forest31Prefix.updated_length (D:=D) (u:=u) (p:=p) ((Nat.zero_le _).trans_lt hd) ud pp] at next
    change (2^a+1).primeFactorsList.length ≤ D.primeFactorsList.length+(S∩T).card
    have eq : S.erase p∩T = (S∩T).erase p := by ext; simp
    rw [eq] at next
    by_cases ht : p∈T
    · rw [card_erase_of_mem (mem_inter.mpr ⟨hp,ht⟩)] at next
      have := card_pos.mpr (show (S∩T).Nonempty from ⟨p,mem_inter.mpr ⟨hp,ht⟩⟩)
      omega
    · have un : 1<u := by
        have := ou.pos
        by_contra! low
        exact avoid _ hp ht k (by simpa [show u=1 by omega] using sh)
      have pos := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr un)
      have card := card_le_card (erase_subset p (S∩T))
      omega

private theorem two_path_inventory (B : ℕ) {a : ℕ} {U V W : Finset ℕ}
    (run : Relation.ReflTransGen step (21,2237301,U) (a,2^a+1,∅))
    (pr : ∀ p∈U, p.Prime ∧ p≠2) (hv : path U V) (hw : path U W)
    (cover : ∀ p∈U, p∉V → p∉W → p≤B) :
    (2^a+1).primeFactorsList.length ≤ (2237301:ℕ).primeFactorsList.length+(B+3) := by
  obtain ⟨v,cv⟩ := path_charge pr hv
  obtain ⟨w,cw⟩ := path_charge pr hw
  let T := insert v (insert w (range (B+1)))
  have cap := inventory (T:=T) run (by
    intro p hp off
    have ex : p≠v ∧ p≠w ∧ B<p := by simpa [T] using off
    by_cases pv : p∈V
    · exact cv p pv ex.1
    by_cases pw : p∈W
    · exact cw p pw ex.2.1
    have := cover p hp pv pw
    omega)
  have h₁ := card_le_card (inter_subset_right (s₁:=U) (s₂:=T))
  have h₂ := card_insert_le v (insert w (range (B+1)))
  have h₃ := card_insert_le w (range (B+1))
  rw [card_range] at h₃
  dsimp [T] at h₁ cap
  omega

/-- Each odd prime factor of the exponent, with multiplicity, contributes
a nontrivial factor in the chain of binary seeds. -/
private theorem exponent_length (a : ℕ) (ha : Odd a) :
    a.primeFactorsList.length ≤ (2^a+1).primeFactorsList.length := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases unit : a=1
    · simp [unit]
    let t := a.minFac
    have pt : t.Prime := Nat.minFac_prime unit
    obtain ⟨b,hb⟩ := Nat.minFac_dvd a
    have odds := Nat.odd_mul.mp (hb ▸ ha)
    have bp := odds.2.pos
    have small : b<a := by rw [hb]; nlinarith only [pt.two_le,bp]
    have H := ih b small odds.2
    have cut : 2^b+1 ∣ 2^a+1 := by
      rw [hb,mul_comm,pow_mul]
      simpa only [one_pow] using odds.1.nat_add_dvd_pow_add_pow (2^b) 1
    obtain ⟨z,hz⟩ := cut
    have larger := Nat.pow_lt_pow_right (by decide : 1<2) small
    have zp : 1<z := by
      by_contra! low
      have le := Nat.mul_le_mul_left (2^b+1) low
      omega
    have zn := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil z).mpr zp)
    have e₁ := (Nat.perm_primeFactorsList_mul pt.ne_zero bp.ne').length_eq
    have e₂ := (Nat.perm_primeFactorsList_mul (by positivity : 2^b+1≠0) (by omega : z≠0)).length_eq
    simp only [List.length_append,Nat.primeFactorsList_prime pt,List.length_singleton] at e₁ e₂
    change _ = t*b at hb
    rw [←hb] at e₁
    rw [←hz] at e₂
    omega

private theorem bounded_factors (a T : ℕ) (ha : 0<a)
    (h : ∀ p, p.Prime → p∣a → p≤T) : a≤T^a.primeFactorsList.length := by
  have aux (l : List ℕ) (hle : ∀ q∈l, q≤T) : l.prod≤T^l.length := by
    induction l with
    | nil => simp
    | cons q l ih =>
      simpa only [List.prod_cons,List.length_cons,pow_succ'] using
        Nat.mul_le_mul (hle q (by simp)) (ih (fun r hr => hle r (by simp [hr])))
  simpa [Nat.prod_primeFactorsList ha.ne'] using aux a.primeFactorsList
    (fun p hp => h p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp))

/-- A growing prime divisor of an odd exponent produces a growing seed
prime of residue three modulo eight. -/
private theorem marked_prime {t : ℕ} (pt : t.Prime) (big : 3<t) :
    ∃ r, r.Prime ∧ t≤r ∧ r∣2^t+1 ∧ r%8=3 := by
  have ot := pt.odd_of_ne_two (by omega)
  have div : 3 ∣ 2^t+1 := by simpa using ot.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨c,hc⟩ := div
  have eight : 8∣2^t := (show 8=2^3 by decide) ▸ pow_dvd_pow 2 (by omega)
  have residue : c%8=3 := by omega
  have h3 : ¬3∣c := by
    intro d
    have nine : 9∣2^t+1 := hc ▸ (Nat.mul_dvd_mul_left 3 d)
    have x : (2:ZMod 9)^t = -1 := by
      have eq := (ZMod.natCast_eq_zero_iff _ _).mpr nine
      push_cast at eq
      exact eq_neg_of_add_eq_zero_left eq
    have neg : (-2:ZMod 9)^t=1 := by rw [ot.neg_pow, x]; ring
    have ord : orderOf (-2:ZMod 9)=3 := by
      let : Fact (Nat.Prime 3) := ⟨by decide⟩
      apply orderOf_eq_prime <;> decide
    have divides := orderOf_dvd_of_pow_eq_one neg
    rw [ord] at divides
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pt).mp divides
    omega
  have prime_shape (r : ℕ) (pr : r.Prime) (d : r∣c) :
      t≤r ∧ (r%8=1 ∨ r%8=3) := by
    have ds : r∣2^t+1 := d.trans (hc ▸ dvd_mul_left _ _)
    have r2 : r≠2 := by rintro rfl; omega
    have r3 : r≠3 := fun eq => h3 (eq ▸ d)
    let : Fact r.Prime := ⟨pr⟩
    have x : (2:ZMod r)^t = -1 := by
      have eq := (ZMod.natCast_eq_zero_iff _ _).mpr ds
      push_cast at eq
      exact eq_neg_of_add_eq_zero_left eq
    have neg : (-2:ZMod r)^t=1 := by rw [ot.neg_pow,x]; ring
    have notone : (-2:ZMod r)≠1 := by
      intro h
      have z : ((3:ℕ):ZMod r)=0 := by push_cast; linear_combination -h
      exact r3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp
        ((ZMod.natCast_eq_zero_iff _ _).mp z))
    let : Fact t.Prime := ⟨pt⟩
    have ord := orderOf_eq_prime neg notone
    have nz : (-2:ZMod r)≠0 := by
      intro h
      simp [h,pt.ne_zero] at neg
    have divisor := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
    rw [ord] at divisor
    have le := Nat.le_of_dvd (by have := pr.two_le; omega : 0<r-1) divisor
    refine ⟨by omega,(ZMod.exists_sq_eq_neg_two_iff r2).mp ?_⟩
    obtain ⟨m,hm⟩ := ot
    refine ⟨(2:ZMod r)^(m+1),?_⟩
    rw [←pow_add,show m+1+(m+1)=t+1 by omega,pow_succ,x]
    ring
  by_contra! no
  have allone (r : ℕ) (mem : r∈c.primeFactorsList) : r%8=1 := by
    have pr := Nat.prime_of_mem_primeFactorsList mem
    have dc := Nat.dvd_of_mem_primeFactorsList mem
    have shape := prime_shape r pr dc
    exact shape.2.resolve_right (no r pr shape.1 (dc.trans (hc ▸ dvd_mul_left _ _)))
  have prodone (l : List ℕ) (h : ∀ r∈l,r%8=1) : l.prod%8=1 := by
    induction l with
    | nil => decide
    | cons r l ih =>
      rw [List.prod_cons,Nat.mul_mod,h r (by simp),ih (fun q hq => h q (by simp [hq]))]
  have := prodone _ allone
  rw [Nat.prod_primeFactorsList (by omega : c≠0),residue] at this
  contradiction

-- The seed occurrence and its uniqueness are from #92799.
private theorem seed_member {a p : ℕ} {U : Finset ℕ}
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

/-- A marked seed vertex is terminal. Its only possible predecessor is
(r+1)/4, which is two modulo three and consequently has no predecessor. -/
private theorem short_path {r : ℕ} {U V : Finset ℕ} (pr : ∀ q∈U, q.Prime ∧ q≠2 ∧ q≠3)
    (res : r%8=3) (unused : ∀ q∈U, ¬r∣q+1) (memr : r∈V) (h : path U V) :
    V.card≤2 ∧ ∀ q∈V, (r+1)/4≤q ∧ q≤r := by
  obtain ⟨n,v,k,rfl,mem,_,edge⟩ := h
  obtain ⟨i,hi,eq⟩ := mem_image.mp memr
  have last : i=n := by
    have li := mem_range.mp hi
    by_contra ne
    apply unused _ (mem (i+1) (by omega))
    rw [(edge i (by omega)).2,eq]
    exact dvd_mul_left _ _
  subst i
  cases n with
  | zero =>
    simpa [eq] using (show 1≤2 ∧ (r+1)/4≤r ∧ r≤r by omega)
  | succ j =>
    have near := edge j (by omega)
    rw [eq] at near
    have kj : k j = 2 := by
      have odd := (pr _ (mem j (by omega))).1.odd_of_ne_two (pr _ (mem j (by omega))).2.1
      have upper : k j < 3 := by
        by_contra! high
        have d : 8∣r+1 := near.2 ▸ dvd_mul_of_dvd_left (pow_dvd_pow 2 high) _
        omega
      have ne : k j ≠ 1 := by
        intro e
        have z := near.2
        rw [e,pow_one] at z
        have := Nat.odd_iff.mp odd
        omega
      omega
    have pred : r+1=4*v j := by simpa [kj] using near.2
    have rprime := pr _ (mem (j+1) le_rfl)
    rw [eq] at rprime
    have rnot : ¬3∣r := fun d => rprime.2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three rprime.1).mp d).symm
    have jzero : j=0 := by
      cases j with
      | zero => rfl
      | succ j =>
        have e := (edge j (by omega)).2
        have th : 3∣v (j+1)+1 := by
          have vp := pr _ (mem (j+1) (by omega))
          have off : ¬3∣v (j+1) := fun d => vp.2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three vp.1).mp d).symm
          have modEq := congrArg (· % 3) pred
          simp only [Nat.add_mod r 1, Nat.mul_mod 4 _, Nat.reduceMod, one_mul, Nat.mod_mod] at modEq
          have rm : r%3=1 ∨ r%3=2 := by omega
          have vm : v (j+1)%3=1 ∨ v (j+1)%3=2 := by omega
          rcases rm with rm|rm <;> rcases vm with vm|vm <;> simp [rm,vm] at modEq
          omega
        rw [e] at th
        rcases Nat.prime_three.dvd_mul.mp th with two | prev
        · have := Nat.prime_three.dvd_of_dvd_pow two
          omega
        · exact False.elim ((pr _ (mem j (by omega))).2.2
            ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr _ (mem j (by omega))).1).mp prev).symm)
    subst j
    refine ⟨card_image_le.trans (by simp),?_⟩
    rintro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    have : i=0 ∨ i=1 := by have := mem_range.mp hi; omega
    rcases this with rfl | rfl
    · omega
    · change v 1 = r at eq
      rw [eq]
      omega

/-- The loss from a collection of large single vertices is at most one
unit per vertex after multiplication by their common lower bound. -/
private theorem inverse_loss (O : Finset ℕ) (L : ℕ) (lo : ∀ q∈O, L≤q+1) :
    let I := ∏ q∈O, (q:ℚ)/(q+1)
    0≤I ∧ I≤1 ∧ (L:ℚ)*(1-I)≤O.card := by
  induction O using Finset.induction_on with
  | empty => simp
  | @insert q S off ih =>
    obtain ⟨pos,one,loss⟩ := ih (fun r hr => lo r (mem_insert_of_mem hr))
    let J := ∏ r∈S, (r:ℚ)/(r+1)
    change 0≤J at pos
    change J≤1 at one
    change (L:ℚ)*(1-J)≤S.card at loss
    dsimp only
    rw [prod_insert off,card_insert_of_notMem off]
    change 0≤(q:ℚ)/(q+1)*J ∧ (q:ℚ)/(q+1)*J≤1 ∧ (L:ℚ)*(1-(q:ℚ)/(q+1)*J)≤_
    have den : (0:ℚ)<q+1 := by positivity
    have ratio : (q:ℚ)/(q+1)≤1 := (div_le_one den).mpr (by linarith)
    have part : (L:ℚ)/(q+1)≤1 := (div_le_one den).mpr (by exact_mod_cast lo q (mem_insert_self ..))
    refine ⟨mul_nonneg (by positivity) pos,mul_le_one₀ ratio pos one,?_⟩
    push_cast
    calc
      _ = (L:ℚ)*(1-J)+((L:ℚ)/(q+1))*J := by field_simp; ring
      _ ≤ _ := add_le_add loss (mul_le_one₀ part pos one)

private theorem terminal_loss {a L D P C z : ℕ} {O : Finset ℕ}
    (hd : 0<D) (pp : 0<P) (lo : ∀ q∈O, L≤q+1)
    (sz : O.card≤2) (seed : L≤2^a+1)
    (bal : (2^a+1)*(C*z)*(∏ q∈O,(q+1)) = 2^a*(D*P)*(∏ q∈O,q)) :
    C*z < D*P ∧ L*(D*P-C*z) ≤ 3*(D*P) := by
  let I := ∏ q∈O, (q:ℚ)/(q+1)
  let X : ℚ := 2^a
  let Y : ℚ := D*P
  let Z : ℚ := C*z
  have x : 0<X := by dsimp [X]; positivity
  have y : 0<Y := by dsimp [Y]; positivity
  have eq : Z = (X/(X+1)*I)*Y := by
    have raw : (X+1)*Z*(∏ q∈O,((q:ℚ)+1))=X*Y*(∏ q∈O,(q:ℚ)) := by
      dsimp [X,Y,Z]
      have alg := congrArg (fun t : ℕ => (t:ℚ)) bal
      push_cast at alg
      exact alg
    have den : (∏ q∈O,((q:ℚ)+1))≠0 := prod_ne_zero_iff.mpr (fun q _ => by positivity)
    dsimp [I]
    rw [prod_div_distrib]
    field_simp [den, (show X+1≠0 by linarith)]
    linear_combination raw
  obtain ⟨ip,io,il⟩ := inverse_loss O L lo
  change 0≤I at ip
  change I≤1 at io
  change (L:ℚ)*(1-I)≤O.card at il
  have xp : 0<X+1 := by linarith
  have ls : (L:ℚ)/(X+1)≤1 := (div_le_one xp).mpr (by dsimp [X]; exact_mod_cast seed)
  have fac : X/(X+1)*I < 1 := lt_of_le_of_lt
    (by simpa using mul_le_mul_of_nonneg_left io (show 0≤X/(X+1) by positivity))
    ((div_lt_one xp).mpr (by linarith))
  have strict : Z<Y := eq ▸ (by simpa using mul_lt_mul_of_pos_right fac y)
  dsimp [Z,Y] at strict
  have smaller : C*z<D*P := by exact_mod_cast strict
  refine ⟨smaller,?_⟩
  have upper : (L:ℚ)*(1-X/(X+1)*I)≤3 := calc
    _ = (L:ℚ)*(1-I)+((L:ℚ)/(X+1))*I := by field_simp; ring
    _ ≤ (O.card:ℚ)+1 := add_le_add il (mul_le_one₀ ls ip io)
    _ ≤ 3 := by exact_mod_cast (show O.card+1≤3 by omega)
  have res : (L:ℚ)*(Y-Z)≤3*Y := by
    rw [eq]
    calc
      _ = ((L:ℚ)*(1-X/(X+1)*I))*Y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right upper y.le
  dsimp [Y,Z] at res
  exact_mod_cast (by simpa only [Nat.cast_mul, Nat.cast_sub smaller.le, Nat.cast_ofNat]
    using res : ((L*(D*P-C*z):ℕ):ℚ) ≤ ((3*(D*P):ℕ):ℚ))

/-- A terminal equation with error at most 3DP/L still bounds L. Below
scale L the integer defects satisfy the same finite-state recurrence as an
exact one-path balance. -/
private theorem stable_path (H : ℕ) : ∃ K : ℕ, ∀ (L D A n : ℕ) (p k s : ℕ→ℕ),
    Odd D → Even A → D≤H → A≤H → s 0=0 →
    (∀ i≤n, (p i).Prime ∧ p i≠2) → edges n p k →
    (∀ i<n, s (i+1)=s i+k i) →
    let C := A*(p 0+1)
    C*2^(s n)<D*p n → L*(D*p n-C*2^(s n))≤3*(D*p n) → L≤K := by
  let T := 8*(H+1)
  let h := (4*H+1)*T
  refine ⟨T^(h+2),?_⟩
  intro L D A n p k s od ea hd ha zero prime edge cost C last loss
  change C*2^(s n)<D*p n at last
  let r (i : ℕ) := D*p i-C*2^(s i)
  change L*r n≤3*(D*p n) at loss
  by_contra! escape
  have tp : 1≤T := by dsimp [T]; omega
  have power (i) (hi : i≤h) : 6*D*(T^(i+1)) < L := by
    apply lt_of_le_of_lt _ escape
    calc
      _ ≤ T*(T^(i+1)) := Nat.mul_le_mul_right _ (by dsimp [T]; omega)
      _ = T^(i+2) := by rw [pow_succ' T (i+1)]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have tiny := power 0 (Nat.zero_le _)
  simp only [zero_add,pow_one] at tiny
  have lbig : 6*D<L := (Nat.le_mul_of_pos_right _ tp).trans_lt tiny
  have lp : 0<L := by omega
  have twice (i) (hi : i<n) : 2≤2^(k i) := by
    simpa using Nat.pow_le_pow_right (by decide : 0<2) (edge i hi).1
  have nextD (i) (hi : i<n) : 2^(k i)*(D*p i)=D*p (i+1)+D := by
    calc _ = D*(2^(k i)*p i) := by ring
         _ = _ := by rw [←(edge i hi).2]; ring
  have nextC (i) (hi : i<n) : 2^(k i)*(C*2^(s i))=C*2^(s (i+1)) := by
    rw [cost i hi,pow_add]; ring
  have pos (i) (hi : i≤n) : C*2^(s i)<D*p i := by
    induction hi using Nat.decreasingInduction with
    | self => exact last
    | of_succ i hi ih =>
      apply Nat.lt_of_mul_lt_mul_left (a:=2^(k i))
      rw [nextD i hi,nextC i hi]
      omega
  have eqr (i) (hi : i≤n) : C*2^(s i)+r i = D*p i :=
    Nat.add_sub_of_le (pos i hi).le
  have rp (i) (hi : i≤n) : 0<r i := Nat.sub_pos_of_lt (pos i hi)
  have transfer (i) (hi : i<n) : r (i+1)+D=2^(k i)*r i := by
    have eq := congrArg (2^(k i)*·) (eqr i hi.le)
    rw [Nat.mul_add,nextC i hi,nextD i hi,←eqr (i+1) hi] at eq
    omega
  have general (i) (hi : i≤n) : L*r i ≤ L*D + 3*D*p i := by
    induction hi using Nat.decreasingInduction with
    | self => nlinarith only [loss]
    | of_succ i hi ih =>
      apply Nat.le_of_mul_le_mul_left (c:=2^(k i)) _ (by positivity)
      have lin := congrArg (L*·) (transfer i hi)
      have bound := Nat.mul_le_mul_right (L*D) (twice i hi)
      have prod := congrArg (3*D*·) (edge i hi).2
      nlinarith only [ih,lin,bound,prod]
  have start : p 0≤T := by
    have e := eqr 0 (Nat.zero_le n)
    dsimp only [C] at e
    rw [zero,pow_zero,mul_one] at e
    have ap : A<D := by
      by_contra! d
      have le := Nat.mul_le_mul_right (p 0) d
      have p := rp 0 (Nat.zero_le n)
      nlinarith only [le,e,p]
    have low : p 0≤r 0+A := by
      have le := Nat.mul_le_mul_right (p 0) ap
      nlinarith only [le,e]
    have startBound : p 0≤2*(D+A) := by
      by_contra! no
      have b₁ := Nat.mul_lt_mul_of_pos_left no lp
      have b₂ := Nat.mul_lt_mul_of_pos_right lbig (prime 0 (Nat.zero_le n)).1.pos
      have b₃ := Nat.mul_le_mul_left L low
      nlinarith only [general 0 (Nat.zero_le n),b₁,b₂,b₃]
    dsimp [T]
    omega
  have growth (i) (hi : i<n) (small : 6*D*p i<L) : p (i+1) ≤ T*p i := by
    have factor : 2^(k i)≤4*D := by
      by_contra! bad
      have b₁ := Nat.mul_lt_mul_of_pos_right bad lp
      have b₂ := Nat.mul_lt_mul_of_pos_left small (by positivity : 0<2^(k i))
      have b₃ := Nat.mul_le_mul_left (L*2^(k i)) (rp i hi.le)
      have b₄ := congrArg (L*·) (transfer i hi)
      have b₅ := congrArg (3*D*·) (edge i hi).2
      nlinarith only [b₁,b₂,b₃,b₄,b₅,general (i+1) hi]
    have le := Nat.mul_le_mul_right (p i) (factor.trans (show 4*D≤T by dsimp [T]; omega))
    rw [←(edge i hi).2] at le
    omega
  have vertex (i) (hi : i≤n) (len : i≤h) : p i≤T^(i+1) := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      have prev := ih (by omega) (by omega)
      have loc := (Nat.mul_le_mul_left (6*D) prev).trans_lt (power i (by omega))
      exact (growth i hi loc).trans (by rw [pow_succ' T (i+1)]; exact Nat.mul_le_mul_left _ prev)
  have small (i) (hi : i≤n) (len : i≤h) : p i≤L := by
    have dp := od.pos
    have cap := vertex i hi len
    have := Nat.le_mul_of_pos_left (T^(i+1)) (by omega : 0<6*D)
    exact cap.trans (this.trans (power i len).le)
  have dBound (i) (hi : i≤n) (len : i≤h) : r i≤4*H := by
    have le := Nat.mul_le_mul_left (3*D) (small i hi len)
    have loc : L*r i ≤ L*(4*D) := by nlinarith only [general i hi,le]
    exact (Nat.le_of_mul_le_mul_left loc lp).trans (Nat.mul_le_mul_left 4 hd)
  have oddr (i) (hi : i≤n) : Odd (r i) := by
    have o := od.mul ((prime i hi).1.odd_of_ne_two (prime i hi).2)
    have ev := (ea.mul_right (p 0+1)).mul_right (2^(s i))
    change Even (C*2^(s i)) at ev
    rw [←eqr i hi] at o
    obtain ⟨j,hj⟩ := ev
    obtain ⟨v,hv⟩ := o
    apply Nat.odd_iff.mpr
    omega
  by_cases long : h≤n
  · have inc (i) (hi : i<h) : p i < p (i+1) := by
      have j : i<n := lt_of_lt_of_le hi long
      have ge := Nat.mul_le_mul_right (p i) (twice i j)
      have e := (edge i j).2
      have pp := (prime i j.le).1.two_le
      omega
    have stop := Forest31Ref.path_states (n:=h) p k r
      (fun i hi => prime i (hi.trans long)) inc (fun i hi => (edge i (hi.trans_le long)).2)
      (fun i hi => oddr i (hi.trans long)) (fun i hi => dBound i (hi.trans long) hi)
      (fun i hi => transfer i (hi.trans_le long))
    have le := Nat.mul_le_mul_left (4*H+1) start
    change _≤h at le
    omega
  · have top := vertex n le_rfl (by omega)
    have lim := (Nat.mul_le_mul_left (6*D) top).trans_lt (power n (by omega))
    have startLoss := Nat.mul_le_mul_left L (rp n le_rfl)
    nlinarith only [lim,loss,startLoss]

/-- Separate a bounded set and at most two vertices above L from an actual
prime path. Telescoping leaves a terminal equation with controlled error. -/
private theorem isolated_bound (B : ℕ) : ∃ M : ℕ, ∀ (a L : ℕ) (U W : Finset ℕ),
    (∀ q∈U, q.Prime ∧ q≠2) → balance a U → path U W → L≤2^a+1 →
    let O := (U\W).filter (fun q => B<q)
    O.card≤2 → (∀ q∈O, L≤q) → L≤M := by
  let F := (B+1)^(B+1)
  let H := 2237301*F
  obtain ⟨M,bound⟩ := stable_path H
  refine ⟨M,?_⟩
  intro a L U W prime bal wp seed O size lower
  let A := (U\W)\O
  have sub := path_sub wp
  have osub : O⊆U\W := filter_subset _ _
  have small (q) (hq : q∈A) : q≤B := by
    obtain ⟨mem,off⟩ := mem_sdiff.mp hq
    by_contra! large
    exact off (mem_filter.mpr ⟨mem,large⟩)
  have asub : A⊆U := sdiff_subset.trans sdiff_subset
  have vp (q) (hq : q∈A) := prime q (asub hq)
  have ar : A⊆range (B+1) := fun q hq => mem_range.mpr (by have := small q hq; omega)
  have ac : A.card≤B+1 := (card_le_card ar).trans_eq (card_range _)
  have prodBound (f : ℕ→ℕ) (le : ∀ q∈A,f q≤B+1) : (∏ q∈A,f q)≤F := by
    calc
      _ ≤ ∏ _q∈A,(B+1) := prod_le_prod' le
      _ = (B+1)^A.card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) ac
  let D := 2237301*(∏ q∈A,q)
  let A₀ := 2^21*(∏ q∈A,(q+1))
  have hd : D≤H := Nat.mul_le_mul_left _ (prodBound id (fun q hq => (small q hq).trans (by omega)))
  have ha : A₀≤H := Nat.mul_le_mul (by decide : 2^21≤2237301) (prodBound _ (fun q hq => Nat.succ_le_succ (small q hq)))
  have odd : Odd D := (by decide : Odd (2237301:ℕ)).mul
    (prod_induction _ Odd (fun _ _ x y => x.mul y) (by decide)
      (fun q hq => (vp q hq).1.odd_of_ne_two (vp q hq).2))
  have even : Even A₀ := (by decide : Even ((2:ℕ)^21)).mul_right _
  obtain ⟨n,p,k,img,mem,inj,edge⟩ := wp
  let R := range (n+1)
  let s (i : ℕ) := ∑ j∈range i,k j
  have zero : s 0=0 := by simp [s]
  have inc (i : ℕ) : s (i+1)=s i+k i := sum_range_succ _ _
  have split (f : ℕ→ℕ) :
      (∏ q∈U,f q)=((∏ q∈A,f q)*(∏ q∈O,f q))*(∏ i∈R,f (p i)) := by
    rw [←prod_sdiff (f:=f) sub, ←prod_sdiff (f:=f) osub]
    change ((∏ q∈A,f q)*(∏ q∈O,f q))*(∏ q∈W,f q) = _
    congr 1
    rw [img,prod_image inj]
  let C := A₀*(p 0+1)
  have pr (i) (hi : i≤n) := prime _ (mem i hi)
  have vpos : 0<∏ i∈R,p i := prod_pos fun i hi => (pr i (by have := mem_range.mp hi; omega)).1.pos
  have tel := Forest31Ref.path_product p k s zero (fun i _ => inc i) (fun i hi => (edge i hi).2)
  change (∏ i∈R,(p i+1))*p n=(p 0+1)*2^(s n)*(∏ i∈R,p i) at tel
  change (2^a+1)*2^21*(∏ q∈U,(q+1))=2^a*2237301*(∏ q∈U,q) at bal
  rw [split (fun q => q+1),split (fun q => q)] at bal
  have norm : (2^a+1)*(C*2^(s n))*(∏ q∈O,(q+1)) =
      2^a*(D*p n)*(∏ q∈O,q) := by
    apply Nat.eq_of_mul_eq_mul_right vpos
    calc
      _ = ((2^a+1)*2^21*((∏ q∈A,(q+1))*(∏ q∈O,(q+1))))*
          ((p 0+1)*2^(s n)*(∏ i∈R,p i)) := by dsimp only [C,A₀]; ring
      _ = ((2^a+1)*2^21*(((∏ q∈A,(q+1))*(∏ q∈O,(q+1)))*(∏ i∈R,(p i+1))))*p n := by
        rw [←tel]; ring
      _ = _ := by rw [bal]; dsimp only [D]; ring
  have dp := odd.pos
  obtain ⟨strict,loss⟩ := terminal_loss dp (pr n le_rfl).1.pos
    (fun q hq => (lower q hq).trans (Nat.le_succ _))
    size seed norm
  exact bound L D A₀ n p k s odd even hd ha zero pr edge (fun i _ => inc i) strict loss

private theorem odd_uniform (B : ℕ) : ∃ K : ℕ, ∀ a (U V W : Finset ℕ),
    Odd a → Relation.ReflTransGen step (21,2237301,U) (a,2^a+1,∅) →
    (∀ q∈U,q.Prime ∧ q≠2 ∧ q≠3) → path U V → path U W →
    (∀ q∈U, q∉V → q∉W → q≤B) → ∀ q∈U,q≤K := by
  obtain ⟨M,isolated⟩ := isolated_bound B
  let T := max (max (B+32) 5) (4*M+4)
  let J := (2237301:ℕ).primeFactorsList.length + (B+3)
  refine ⟨2^(T^J)+1,?_⟩
  intro a U V W oa run pr pv pw cover
  have simples (q) (hq : q∈U) := And.intro (pr q hq).1 (pr q hq).2.1
  have bal := Forest31LegalTree.run_to_balance run
  have support := Forest31Board.support_le_seed simples bal
  have factors (t) (pt : Nat.Prime t) (dt : t∣a) : t≤T := by
    by_contra! large
    have high : max (B+32) 5 < t := lt_of_le_of_lt (le_max_left _ _) large
    obtain ⟨r,hr,tr,ds,res⟩ := marked_prime pt (by omega)
    obtain ⟨b,hb⟩ := dt
    have ob := (Nat.odd_mul.mp (hb ▸ oa)).2
    have cut : 2^t+1 ∣ 2^a+1 := by
      rw [hb,pow_mul]
      simpa only [one_pow] using ob.nat_add_dvd_pow_add_pow (2^t) 1
    obtain ⟨mem,unused⟩ := seed_member (fun q hq => (pr q hq).1) bal hr (by omega) (ds.trans cut)
    let L := (r+1)/4
    have ls : L≤2^a+1 := (show L≤r by dsimp [L]; omega).trans (support r mem)
    have usePaths (P Q : Finset ℕ) (pP : path U P) (pQ : path U Q)
        (hit : r∈P) (cov : ∀ p∈U, p∉P → p∉Q → p≤B) : L≤M := by
      obtain ⟨card,low⟩ := short_path pr res unused hit pP
      let O := (U\Q).filter (fun q => B<q)
      have sub : O⊆P := by
        intro q hq
        obtain ⟨m,gt⟩ := mem_filter.mp hq
        obtain ⟨inU,offQ⟩ := mem_sdiff.mp m
        by_contra h
        exact (cov q inU h offQ).not_gt gt
      exact isolated a L U Q simples bal pQ ls ((card_le_card sub).trans card)
        (fun q hq => (low q (sub hq)).1)
    have bound : L≤M := by
      by_cases hit : r∈V
      · exact usePaths V W pv pw hit cover
      have hitW : r∈W := by by_contra off; have := cover r mem hit off; omega
      exact usePaths W V pw pv hitW (fun q hq offW offV => cover q hq offV offW)
    have tmax : 4*M+4<t := lt_of_le_of_lt (le_max_right _ _) large
    dsimp [L] at bound
    omega
  have alen := (exponent_length a oa).trans (two_path_inventory B run simples pv pw cover)
  have tp : 0<T := by dsimp [T]; omega
  have ab : a≤T^J := (bounded_factors a T oa.pos factors).trans (Nat.pow_le_pow_right tp alen)
  exact fun q hq => (support q hq).trans (Nat.succ_le_succ (Nat.pow_le_pow_right (by decide : 0<2) ab))

end OddTwoPaths

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro B
  obtain ⟨K,cap⟩ := OddTwoPaths.odd_uniform B
  refine ⟨K,?_⟩
  intro a U odd good V W pv pw cover
  obtain ⟨run,_,_,pr,_⟩ := good
  have primes (q) (hq : q∈U) : q.Prime ∧ q≠2 ∧ q≠3 :=
    ⟨(pr q hq).1,(pr q hq).2.1,fun eq => (pr q hq).2.2.2.2.2 (by simp [eq])⟩
  have all := cap a U V W odd run primes pv pw cover
  exact Or.inl fun q hq => all q (OddTwoPaths.path_sub pv hq)

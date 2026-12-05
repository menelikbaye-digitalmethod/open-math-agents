import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1
import Mathlib

/-!
Starting from the repeated endpoint supplied by the parent, follow primes contributing
odd valuation to its exponent in the unitary divisor product. A supplier of a
prime equal to 7 modulo 12 must occur to odd exponent. It is therefore equal
to 1 or 7 modulo 12. The first case can be reached along a finite path, or
the entire reachable family closes inside the second class.

Reciprocity excludes a returning edge. A linear supplier of an internal
prime p satisfies 1+q=p(12j+8); on the first edge leaving the class the
corresponding multiplier is 12j+2. Every nonlinear edge uses a prime
cube whose exponent shares a factor with (p-1)/2. The closed family has
at least three members. Its largest prime on a directed cycle has a decreasing
nonlinear edge on that cycle.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R2


open Finset

/-- The reciprocal obstruction on two 3 mod 4 primes uses the same sign as
@btrinos's no-return lemma, in commit 4a5f209cccb11c70dd20794d81b015d111b070d7.
Here nonsquareness follows directly by taking powers of a square. -/
theorem supply_nonsquare {p q f : ℕ} (pp : p.Prime) (p4 : p%4 = 3)
    (dv : p ∣ 1+q^f) : ¬ IsSquare (q : ZMod p) ∧ Odd f := by
  let : Fact p.Prime := ⟨pp⟩
  have cast := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at cast
  have pow : (q : ZMod p)^f = -1 := by linear_combination cast
  have bad : ¬IsSquare (-1 : ZMod p) := fun h ↦ ZMod.exists_sq_eq_neg_one_iff.mp h p4
  refine ⟨fun h ↦ bad (pow ▸ h.pow f), ?_⟩
  by_contra odd
  obtain ⟨j, eq⟩ := Nat.not_odd_iff_even.mp odd
  apply bad
  exact ⟨(q : ZMod p)^j, by rw [← pow, eq, pow_add]⟩

theorem no_mutual {p q e f : ℕ} (pp : p.Prime) (qp : q.Prime)
    (p4 : p%4 = 3) (q4 : q%4 = 3) (ne : p ≠ q) (forward : p ∣ 1+q^f) :
    ¬ q ∣ 1+p^e := by
  let : Fact p.Prime := ⟨pp⟩
  let : Fact q.Prime := ⟨qp⟩
  intro back
  exact (supply_nonsquare pp p4 forward).1
    ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three p4 q4 ne).mpr
      (supply_nonsquare qp q4 back).1)

theorem supplier_gcd {p q f : ℕ} (pp : p.Prime) (p4 : p % 4 = 3)
    (nonlinear : ¬p ∣ 1+q) (dv : p ∣ 1+q^f) :
    1 < Nat.gcd f ((p-1)/2) := by
  let : Fact p.Prime := ⟨pp⟩
  have cast := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at cast
  have pow : (q : ZMod p)^f = -1 := by linear_combination cast
  have odd := (supply_nonsquare pp p4 dv).2
  let a : ZMod p := -(q : ZMod p)
  have hpow : a^f = 1 := by dsimp [a]; rw [odd.neg_pow,pow,neg_neg]
  have ord := orderOf_dvd_of_pow_eq_one hpow
  have ordpos := Nat.pos_of_dvd_of_pos ord odd.pos
  have nz : a ≠ 0 := by
    intro eq
    rw [eq,zero_pow odd.pos.ne'] at hpow
    exact zero_ne_one hpow
  have ordodd : Odd (orderOf a) := by
    by_contra no
    have even := Nat.not_odd_iff_even.mp no
    exact (Nat.not_even_iff_odd.mpr odd) (even.trans_dvd ord)
  have ordp := ZMod.orderOf_dvd_card_sub_one nz
  have odd_half : orderOf a ∣ (p-1)/2 := by
    have eq : p-1 = 2*((p-1)/2) := by omega
    rw [eq] at ordp
    exact (Nat.Coprime.dvd_mul_left (Nat.coprime_two_right.mpr ordodd)).mp ordp
  have notone : orderOf a ≠ 1 := by
    intro o
    have h1 : a = 1 := orderOf_eq_one_iff.mp o
    have z : ((1+q : ℕ) : ZMod p) = 0 := by
      push_cast
      dsimp [a] at h1
      linear_combination -h1
    exact nonlinear ((ZMod.natCast_eq_zero_iff _ _).mp z)
  have bound := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ odd.pos) (Nat.dvd_gcd ord odd_half)
  omega

theorem odd_supplier {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p∈n.primeFactors) (p4 : p%4=3) (oe : Odd (n.factorization p)) :
    ∃ q ∈ n.primeFactors, Odd (n.factorization q) ∧
      Odd ((1+q^n.factorization q).factorization p) := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have nd : ¬p∣2 := fun d ↦ (by omega : p≠2) ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)
  have total : ∑ q∈n.primeFactors, (1+q^n.factorization q).factorization p = n.factorization p := by
    rw [← Nat.factorization_prod_apply (fun q _ ↦ by positivity : ∀q∈n.primeFactors, 1+q^n.factorization q ≠ 0)]
    rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd nd, zero_add]
  obtain ⟨q, hq, odd⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.odd_term_of_odd_sum
      (total.symm ▸ oe)
  exact ⟨q,hq,(supply_nonsquare pp p4 (Nat.dvd_of_factorization_pos odd.pos.ne')).2,odd⟩

theorem edge_form {n p q tag : ℕ} (pp : p.Prime) (hq : q∈n.primeFactors)
    (p7 : p%12=7) (spec : (q%12=1 ∧ tag=2) ∨ (q%12=7 ∧ tag=8))
    (dv : p∣1+q^n.factorization q) :
    (∃ j : ℕ, 1+q = p*(12*j+tag)) ∨
    (¬p∣1+q ∧ q^3∣n ∧ 1<Nat.gcd (n.factorization q) ((p-1)/2)) := by
  by_cases lin : p∣1+q
  · obtain ⟨k,eq⟩ := lin
    have residue := congrArg (fun x : ℕ ↦ x%12) eq
    change (1+q)%12=(p*k)%12 at residue
    rw [Nat.add_mod,Nat.mul_mod,p7] at residue
    have low : k%12=tag := by rcases spec with ⟨h,rfl⟩ | ⟨h,rfl⟩ <;> omega
    have form : k = 12*(k/12)+tag := by omega
    exact Or.inl ⟨k/12,by conv_lhs => rw [eq,form]⟩
  · have gd := supplier_gcd pp (by omega) lin dv
    have odd := (supply_nonsquare pp (by omega) dv).2
    have high := Nat.gcd_le_left ((p-1)/2) odd.pos
    have parity := Nat.odd_iff.mp odd
    have cube := (Nat.prime_of_mem_primeFactors hq).pow_dvd_iff_le_factorization (k:=3)
      (Nat.mem_primeFactors.mp hq).2.2
    exact Or.inr ⟨lin,cube.mpr (by omega),gd⟩

theorem finite_cycle {W : Finset ℕ} {D : ℕ → ℕ → Prop} (nonempty : W.Nonempty)
    (step : ∀ p∈W, ∃ q∈W, D p q) : ∃ c∈W, Relation.TransGen D c c := by
  classical
  let f (x : W) : W := ⟨(step x x.2).choose,(step x x.2).choose_spec.1⟩
  have next (x : W) : D x (f x) := (step x x.2).choose_spec.2
  let g (i : ℕ) := (f^[i]) ⟨nonempty.choose,nonempty.choose_spec⟩
  have edge (i : ℕ) : D (g i) (g (i+1)) := by
    simpa [g,Function.iterate_succ_apply'] using next (g i)
  have chain (i k : ℕ) : Relation.TransGen D (g i) (g (i+k+1)) := by
    induction k with
    | zero => simpa using Relation.TransGen.single (edge i)
    | succ k ih => simpa [Nat.add_assoc] using ih.tail (edge (i+k+1))
  have forward (i j : ℕ) (le : i<j) : Relation.TransGen D (g i) (g j) := by
    simpa [show i+(j-i-1)+1=j by omega] using chain i (j-i-1)
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite g
  rcases lt_or_gt_of_ne ne with le | le
  · exact ⟨g j,(g j).2,eq ▸ forward i j le⟩
  · exact ⟨g i,(g i).2,eq.symm ▸ forward j i le⟩

/-- Odd valuation suppliers either leave the residue class of the initial prime, or
form a closed finite family admitting a strictly decreasing edge of nontrivial odd order. -/
theorem alternatives {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (no3 : ¬3∣n)
    (even₂ : ∀ q∈n.primeFactors, q%3=2 → n.factorization q % 2=0)
    (hr : r∈n.primeFactors) (r7 : r%12=7) (ro : Odd (n.factorization r)) :
    let P := n.primeFactors
    let e := n.factorization
    let D := fun p q : ℕ ↦ q∈P ∧ p%12=7 ∧ Odd (e q) ∧ Odd ((1+q^e q).factorization p)
    let nonlinear (p q : ℕ) := ¬p∣1+q ∧ q^3∣n ∧ 1<Nat.gcd (e q) ((p-1)/2)
    (∃ p∈P, Relation.ReflTransGen D r p ∧ p%12=7 ∧ Odd (e p) ∧
      ∃ q∈P, q%12=1 ∧ D p q ∧ ((∃ j : ℕ, 1+q=p*(12*j+2)) ∨ nonlinear p q)) ∨
      ∃ W ⊆ P, r∈W ∧ 3≤W.card ∧
        (∀ p∈W, Relation.ReflTransGen D r p ∧ p%12=7 ∧ Odd (e p) ∧
          ∃ q∈W, D p q ∧ ((∃ j : ℕ, 1+q=p*(12*j+8)) ∨ nonlinear p q)) ∧
        (∀ p∈W, ∀ q, D p q → q∈W) ∧
        ∃ p∈W, ∃ q∈W, (∀ x∈W, Relation.TransGen D x x → x≤p) ∧
          Relation.ReflTransGen D q p ∧ q<p ∧ q^3∣n ∧ 1<Nat.gcd (e q) ((p-1)/2) ∧ D p q := by
  classical
  intro P e D nonlinear
  by_cases exit : ∃ p∈P, Relation.ReflTransGen D r p ∧ p%12=7 ∧ Odd (e p) ∧
      ∃ q∈P, q%12=1 ∧ D p q ∧ ((∃ j : ℕ, 1+q=p*(12*j+2)) ∨ nonlinear p q)
  · exact Or.inl exit
  right
  let W := P.filter fun p ↦ Relation.ReflTransGen D r p ∧ p%12=7 ∧ Odd (e p)
  have sub : W ⊆ P := filter_subset _ _
  have root : r∈W := mem_filter.mpr ⟨hr,.refl,r7,ro⟩
  have shape (q) (hq : q∈P) (ho : Odd (e q)) : q%12=1 ∨ q%12=7 := by
    have neq : q≠2 := by
      rintro rfl
      have e0 := even₂ 2 hq (by decide)
      have e1 := Nat.odd_iff.mp ho
      change n.factorization 2 % 2 = 1 at e1
      omega
    have odd := Nat.odd_iff.mp ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two neq)
    have no0 : q%3≠0 := fun zero ↦ no3 ((Nat.dvd_of_mod_eq_zero zero).trans (Nat.dvd_of_mem_primeFactors hq))
    have no2 : q%3≠2 := by
      intro two
      have h := even₂ q hq two
      have o := Nat.odd_iff.mp ho
      change n.factorization q % 2 = 1 at o
      omega
    omega
  have closed (p) (hp : p∈W) (q) (edge : D p q) : q∈W := by
    obtain ⟨_, path, cls, o⟩ := mem_filter.mp hp
    obtain ⟨hq,_,oq,link⟩ := edge
    have edge : D p q := ⟨hq,cls,oq,link⟩
    have reached := path.tail edge
    rcases shape q hq oq with one | seven
    · exact (exit ⟨p,sub hp,path,cls,o,q,hq,one,edge,edge_form (Nat.prime_of_mem_primeFactors (sub hp))
        hq cls (Or.inl ⟨one,rfl⟩) (Nat.dvd_of_factorization_pos link.pos.ne')⟩).elim
    · exact mem_filter.mpr ⟨hq,reached,seven,oq⟩
  have step (p) (hp : p∈W) : ∃ q∈W, D p q := by
    obtain ⟨_, _, cls, o⟩ := mem_filter.mp hp
    obtain ⟨q,hq,oq,link⟩ := odd_supplier hn (sub hp) (by omega) o
    have edge : D p q := ⟨hq,cls,oq,link⟩
    exact ⟨q,closed p hp q edge,edge⟩
  have ne (p q) (hp : p∈W) (edge : D p q) : p ≠ q := by
    rintro rfl
    have prime := Nat.prime_of_mem_primeFactors (sub hp)
    let : Fact p.Prime := ⟨prime⟩
    have h4 : p%4=3 := by have := edge.2.1; omega
    have ns := (supply_nonsquare prime h4 (Nat.dvd_of_factorization_pos edge.2.2.2.pos.ne')).1
    exact ns (by simp)
  obtain ⟨s,hs,rs⟩ := step r root
  obtain ⟨t,ht,st⟩ := step s hs
  have nrs := ne _ _ root rs
  have nst := ne _ _ hs st
  have nrt : r≠t := by
    rintro rfl
    have s7 := st.2.1
    exact no_mutual (Nat.prime_of_mem_primeFactors hr) (Nat.prime_of_mem_primeFactors (sub hs))
      (by omega) (by omega) nrs (Nat.dvd_of_factorization_pos rs.2.2.2.pos.ne')
      (Nat.dvd_of_factorization_pos st.2.2.2.pos.ne')
  have triple : ({r,s,t} : Finset ℕ) ⊆ W := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> assumption
  have card : 3≤W.card := by
    simpa [nrs,nrt,Finset.card_pair nst] using card_le_card triple
  let V := W.filter (fun x ↦ Relation.TransGen D x x)
  obtain ⟨c,hc,cycle⟩ := finite_cycle ⟨r,root⟩ step
  have nv : V.Nonempty := ⟨c,mem_filter.mpr ⟨hc,cycle⟩⟩
  let m := V.max' nv
  have hmV : m∈V := V.max'_mem _
  have hm : m∈W := (mem_filter.mp hmV).1
  have maxed (x) (hx : x∈W) (loop : Relation.TransGen D x x) : x ≤ m :=
    le_max' V x (mem_filter.mpr ⟨hx,loop⟩)
  obtain ⟨q,edge,back⟩ := Relation.TransGen.head'_iff.mp (mem_filter.mp hmV).2
  have hq := closed m hm q edge
  have lt := lt_of_le_of_ne (maxed q hq (Relation.TransGen.tail' back edge)) (ne _ _ hm edge).symm
  have mq := Nat.prime_of_mem_primeFactors (sub hq)
  have q7 : q%12=7 := (mem_filter.mp hq).2.2.1
  have m7 := edge.2.1
  have noLin : ¬m∣1+q := fun h ↦ by have := Nat.le_of_dvd (show 0<1+q by omega) h; omega
  have gd := supplier_gcd (Nat.prime_of_mem_primeFactors (sub hm)) (by omega) noLin
    (Nat.dvd_of_factorization_pos edge.2.2.2.pos.ne')
  have high := Nat.gcd_le_left ((m-1)/2) edge.2.2.1.pos
  have eo := Nat.odd_iff.mp edge.2.2.1
  have cubed : q^3∣n := (mq.pow_dvd_iff_le_factorization hn.2.ne').mpr (by change 3 ≤ e q; omega)
  refine ⟨W,sub,root,card,?_,closed,m,hm,q,hq,maxed,back,lt,cubed,gd,edge⟩
  intro p hp
  obtain ⟨_,path,cls,o⟩ := mem_filter.mp hp
  obtain ⟨s,hs,link⟩ := step p hp
  have s7 : s%12=7 := (mem_filter.mp hs).2.2.1
  exact ⟨path,cls,o,s,hs,link,edge_form (Nat.prime_of_mem_primeFactors (sub hp)) (sub hs)
    cls (Or.inr ⟨s7,rfl⟩) (Nat.dvd_of_factorization_pos link.2.2.2.pos.ne')⟩


/-- An odd-valuation supply path reaches a prime equal to 1 modulo 12. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors
    let e := n.factorization
    let a := padicValNat 2 n
    let F (p : ℕ) := 1+p^e p
    let E (r s : ℕ) := r∈P ∧ s∈P ∧ ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p%3=2 ∧
      Odd ((F r).factorization p) ∧ Odd ((F s).factorization p)
    let endpoint (r : ℕ) := Relation.ReflTransGen E 2 r ∧ 19≤r ∧ r%12=7 ∧
      r%16≠7 ∧ Even ((F r).factorization 2)
    let D (p q : ℕ) := q∈P ∧ p%12=7 ∧ Odd (e q) ∧ Odd ((F q).factorization p)
    let nonlinear (p q : ℕ) := ¬p∣1+q ∧ q^3∣n ∧ 1<Nat.gcd (e q) ((p-1)/2)
    ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 2≤S.card →
    ¬ ((∀ z∈S, 128≤z ∧ S.card+3≤z) ∧
      ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) →
    ¬3∣n → 128≤a → (∀ p∈P, p≠2 → e p=1 → p%3=1) →
    (∀ q∈P, q%3=2 → e q%2=0) → (∃ z∈S, z%3=2 ∧ z∣2^a+1) →
    P.card%2=1 → (∀ z∈S, z^2∣2^a+1 ∨ ∃ q∈P, q≠2 ∧ q≠z ∧ z∣F q) →
    32∣a → (a%64=32 → 641∈S ∧ 6700417∣n) →
    (a%128=64 → 67280421310721∈S ∧ 274177∣n) →
    ¬ (∃ r∈P, e r=1 ∧ endpoint r) →
    (∃ r∈S, endpoint r ∧ 3≤e r ∧ Odd (e r) ∧ ∃ p∈P,
      Relation.ReflTransGen D r p ∧ p%12=7 ∧ Odd (e p) ∧ ∃ q∈P, q%12=1 ∧ D p q ∧
      ((∃ j : ℕ, 1+q=p*(12*j+2)) ∨ nonlinear p q)) → a≤A

/-- The suppliers close in the class 7 modulo 12, with a decreasing cubic supplier. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors
    let e := n.factorization
    let a := padicValNat 2 n
    let F (p : ℕ) := 1+p^e p
    let E (r s : ℕ) := r∈P ∧ s∈P ∧ ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p%3=2 ∧
      Odd ((F r).factorization p) ∧ Odd ((F s).factorization p)
    let endpoint (r : ℕ) := Relation.ReflTransGen E 2 r ∧ 19≤r ∧ r%12=7 ∧
      r%16≠7 ∧ Even ((F r).factorization 2)
    let D (p q : ℕ) := q∈P ∧ p%12=7 ∧ Odd (e q) ∧ Odd ((F q).factorization p)
    let nonlinear (p q : ℕ) := ¬p∣1+q ∧ q^3∣n ∧ 1<Nat.gcd (e q) ((p-1)/2)
    ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 2≤S.card →
    ¬ ((∀ z∈S, 128≤z ∧ S.card+3≤z) ∧
      ∏ z∈S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) →
    ¬3∣n → 128≤a → (∀ p∈P, p≠2 → e p=1 → p%3=1) →
    (∀ q∈P, q%3=2 → e q%2=0) → (∃ z∈S, z%3=2 ∧ z∣2^a+1) →
    P.card%2=1 → (∀ z∈S, z^2∣2^a+1 ∨ ∃ q∈P, q≠2 ∧ q≠z ∧ z∣F q) →
    32∣a → (a%64=32 → 641∈S ∧ 6700417∣n) →
    (a%128=64 → 67280421310721∈S ∧ 274177∣n) →
    ¬ (∃ r∈P, e r=1 ∧ endpoint r) →
    (∃ r∈S, endpoint r ∧ 3≤e r ∧ Odd (e r) ∧ ∃ W ⊆ P, r∈W ∧ 3≤W.card ∧
      (∀ p∈W, Relation.ReflTransGen D r p ∧ p%12=7 ∧ Odd (e p) ∧
        ∃ q∈W, D p q ∧ ((∃ j : ℕ, 1+q=p*(12*j+8)) ∨ nonlinear p q)) ∧
      (∀ p∈W, ∀ q, D p q → q∈W) ∧
      ∃ p∈W, ∃ q∈W, (∀ x∈W, Relation.TransGen D x x → x≤p) ∧ Relation.ReflTransGen D q p ∧
        q<p ∧ q^3∣n ∧ 1<Nat.gcd (e q) ((p-1)/2) ∧ D p q) → a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn S hS size fail no3 large simple even₂ seed parity supply a32 mark5 mark6 F E none endpt
  obtain ⟨r,hr,path,high,odd,ge,seven,m16,evenRow⟩ := endpt
  have hpr := (hS r).mp hr
  have hrn := hpr.1.mem_primeFactors
    ((dvd_pow_self r (by decide : 2≠0)).trans hpr.2.2) hn.2.ne'
  have noSimple : ¬ ∃ r ∈ n.primeFactors, n.factorization r=1 ∧
      Relation.ReflTransGen E 2 r ∧ 19≤r ∧ r%12=7 ∧ r%16≠7 ∧ Even ((F r).factorization 2) := by
    rintro ⟨p,hp,one,reachable,props⟩
    exact none ⟨p,hp,reachable,one,props⟩
  rcases alternatives hn no3 even₂ hrn seven odd with external | internal
  · exact (hA n hn S hS size fail no3 large simple even₂ seed parity supply a32 mark5 mark6 noSimple
      ⟨r,hr,⟨path,ge,seven,m16,evenRow⟩,high,odd,external⟩).trans (le_max_left _ _)
  · exact (hB n hn S hS size fail no3 large simple even₂ seed parity supply a32 mark5 mark6 noSimple
      ⟨r,hr,⟨path,ge,seven,m16,evenRow⟩,high,odd,internal⟩).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R2
